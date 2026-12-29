module

public import CycleProofs.C12Common
public import CycleProofs.C12HostAugStrict
public import CycleProofs.C12HostAugTies

@[expose] public section

/-!
# C12HostAugC12: Unconditional Augmented Host Theorem (Section 11)

Assembles the Strict-Majority Exclusion Theorem (`C12HostAugStrict`, Paper §§11.1-11.3) and
the Mixed/Ties Branch (`C12HostAugTies`, Paper §11.4) into the complete unconditional
Augmented Host Theorem `C1.host_AugC12`:

Given a red/blue coloring of the complete bipartite graph `Labs × Rows` (`|Labs| = 8`,
`|Rows| = 15`) and a 10-row subset `C ⊆ Rows` with a distinguished vertex `v ∈ C` such that
`C.erase v` is a red/blue 9-clique and `v` misses at most 2 rows of `C.erase v` in `R ∪ B`,
either `R` or `B` contains a 12-cycle.
-/

open SimpleGraph Finset

namespace C1

/-- **Unconditional Augmented Host Theorem (Paper §11, Theorem `Aug-C12`):**
    If `Labs` (`|Labs| = 8`) and `Rows` (`|Rows| = 15`) are disjoint and complete in `R ∪ B`,
    `C ⊆ Rows` has size 10 with `v ∈ C`, `C.erase v` is complete in `R ∪ B`, and at most 2 rows
    of `C.erase v` are non-adjacent to `v` in `R ∪ B`, then `R` or `B` contains `C_{12}`. -/
theorem host_AugC12 {V : Type*} [Fintype V] [DecidableEq V]
    {R B : SimpleGraph V} [DecidableRel R.Adj] [DecidableRel B.Adj]
    (hRB : Disjoint R B)
    {Labs Rows C : Finset V} {v : V}
    (hLabs : Labs.card = 8) (hRows : Rows.card = 15) (hdisj : Disjoint Labs Rows)
    (hCRows : C ⊆ Rows) (hC : C.card = 10) (hv : v ∈ C)
    (hcross : ∀ a ∈ Labs, ∀ r ∈ Rows, R.Adj a r ∨ B.Adj a r)
    (hK : ∀ x ∈ C.erase v, ∀ y ∈ C.erase v, x ≠ y → R.Adj x y ∨ B.Adj x y)
    (hholes : ((C.erase v).filter fun x => ¬ (R.Adj v x ∨ B.Adj v x)).card ≤ 2) :
    cycleGraph 12 ⊑ R ∨ cycleGraph 12 ⊑ B := by
  by_contra hno
  have hnoR : ¬ (cycleGraph 12 ⊑ R) := fun h => hno (Or.inl h)
  have hnoB : ¬ (cycleGraph 12 ⊑ B) := fun h => hno (Or.inr h)
  have hKRows : C.erase v ⊆ Rows := (erase_subset v C).trans hCRows
  have hKcard : (C.erase v).card = 9 := by rw [card_erase_of_mem hv, hC]
  have hstrR : (Rows.filter fun r => 5 ≤ (Labs.filter (R.Adj r)).card).card ≤ 4 :=
    aug_strict_le_four hRB hLabs hRows hdisj hKRows hKcard hcross hK hnoR hnoB
  have hstrB : (Rows.filter fun r => 5 ≤ (Labs.filter (B.Adj r)).card).card ≤ 4 :=
    aug_strict_le_four hRB.symm hLabs hRows hdisj hKRows hKcard
      (fun a ha r hr => (hcross a ha r hr).symm)
      (fun x hx y hy hxy => (hK x hx y hy hxy).symm) hnoB hnoR
  have hC_holes : ((C ×ˢ C).filter fun p => p.1 ≠ p.2 ∧ ¬ R.Adj p.1 p.2 ∧ ¬ B.Adj p.1 p.2).card ≤ 4 := by
    let H := (C.erase v).filter fun x => ¬ (R.Adj v x ∨ B.Adj v x)
    have hsub : ((C ×ˢ C).filter fun p => p.1 ≠ p.2 ∧ ¬ R.Adj p.1 p.2 ∧ ¬ B.Adj p.1 p.2) ⊆
        (H.image fun x => (v, x)) ∪ (H.image fun x => (x, v)) := by
      intro p hp
      obtain ⟨hpC, hne, hnR, hnB⟩ := mem_filter.mp hp
      obtain ⟨hp1, hp2⟩ := mem_product.mp hpC
      by_cases h1 : p.1 = v
      · refine mem_union_left _ (mem_image.mpr ⟨p.2, mem_filter.mpr
          ⟨mem_erase.mpr ⟨fun h => hne (h1.trans h.symm), hp2⟩, fun h => by
            rcases h with hR | hB
            · exact hnR (h1.symm ▸ hR)
            · exact hnB (h1.symm ▸ hB)⟩, Prod.ext h1.symm rfl⟩)
      · by_cases h2 : p.2 = v
        · refine mem_union_right _ (mem_image.mpr ⟨p.1, mem_filter.mpr
            ⟨mem_erase.mpr ⟨h1, hp1⟩, fun h => by
              rcases h with hR | hB
              · exact hnR (h2.symm ▸ hR.symm)
              · exact hnB (h2.symm ▸ hB.symm)⟩, Prod.ext rfl h2.symm⟩)
        · exfalso
          rcases hK p.1 (mem_erase.mpr ⟨h1, hp1⟩) p.2 (mem_erase.mpr ⟨h2, hp2⟩) hne with hR | hB
          · exact hnR hR
          · exact hnB hB
    have hle := (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le))
    change H.card ≤ 2 at hholes
    omega
  exact hno (aug_mixed_ties hRB hLabs hRows hdisj hCRows hC hcross hC_holes hstrR hstrB)

end C1
