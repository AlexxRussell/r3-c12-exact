module

public import CycleProofs.C12Common
public import CycleProofs.C12HostR9
public import CycleProofs.C12HostR10Base

@[expose] public section

/-!
# C12HostTwoHole14: Distinct-Root Two-Hole Theorem at Order 14 (§7 and §7.6)

Proves `C1.host_TwoHole14` completely analytically (zero finite profiles, zero certificates),
formalizing Section 7 and the audited weak-row repair of Section 7.6 in
the Section 7 distinct-root two-hole analysis.
-/

open SimpleGraph Finset

namespace C1

/-! ## Section 1: Elementary Counting, Star, and Cycle Primitives -/

section TwoHoleBase

noncomputable section
open scoped Classical

variable {V : Type*} [DecidableEq V]

omit [DecidableEq V] in
private lemma cycle12_of_list {G : SimpleGraph V} (L : List V)
    (hlen : L.length = 12) (hnd : L.Nodup) (hch : L.IsChain G.Adj)
    (hwrap : G.Adj (L.getLast (by intro h; rw [h] at hlen; simp at hlen))
      (L.head (by intro h; rw [h] at hlen; simp at hlen))) :
    cycleGraph 12 ⊑ G := by
  refine (cycle_copy_iff_mod (L := 12) (by decide) G).mpr ?_
  let f : Fin 12 → V := fun i => L[i.val]'(by omega)
  refine ⟨f, ?_, ?_⟩
  · intro a b hEq
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hEq)
  · intro i
    dsimp only [f]
    by_cases hlt : i.val + 1 < 12
    · have hmod : (i.val + 1) % 12 = i.val + 1 := Nat.mod_eq_of_lt hlt
      have hrel := List.isChain_iff_getElem.mp hch i.val (by omega)
      convert hrel using 2
    · have hi11 : i.val = 11 := by have := i.isLt; omega
      have hmod : (i.val + 1) % 12 = 0 := by rw [show i.val + 1 = 12 by omega, Nat.mod_self]
      have hlast : L[i.val]'(by omega) = L.getLast (by intro h; rw [h] at hlen; simp at hlen) := by
        rw [List.getLast_eq_getElem]; congr 1; omega
      have hhead : L[(i.val + 1) % 12]'(by omega) = L.head (by intro h; rw [h] at hlen; simp at hlen) := by
        rw [List.head_eq_getElem_zero]; congr 1
      rw [hlast, hhead]; exact hwrap

omit [DecidableEq V] in
private lemma cycle12_of_12 {G : SimpleGraph V}
    (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 : V)
    (hnd : ([v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11] : List V).Nodup)
    (e0 : G.Adj v0 v1) (e1 : G.Adj v1 v2) (e2 : G.Adj v2 v3) (e3 : G.Adj v3 v4)
    (e4 : G.Adj v4 v5) (e5 : G.Adj v5 v6) (e6 : G.Adj v6 v7) (e7 : G.Adj v7 v8)
    (e8 : G.Adj v8 v9) (e9 : G.Adj v9 v10) (e10 : G.Adj v10 v11) (e11 : G.Adj v11 v0) :
    cycleGraph 12 ⊑ G := by
  refine cycle12_of_list [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11] rfl hnd ?_ e11
  simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
  exact ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩

omit [DecidableEq V] in
private lemma rb_adj_compl {R B : SimpleGraph V} (hRB : Disjoint R B)
    {u v : V} (hcov : R.Adj u v ∨ B.Adj u v) :
    ¬ R.Adj u v ↔ B.Adj u v :=
  ⟨fun h => hcov.resolve_left h, fun hB hR => SimpleGraph.disjoint_left.mp hRB u v hR hB⟩

private lemma card_filter_R_add_B {R B : SimpleGraph V} (hRB : Disjoint R B)
    {S : Finset V} {u : V} (hcov : ∀ s ∈ S, R.Adj u s ∨ B.Adj u s) :
    (S.filter (R.Adj u)).card + (S.filter (B.Adj u)).card = S.card := by
  classical
  have hdisj : Disjoint (S.filter (R.Adj u)) (S.filter (B.Adj u)) :=
    Finset.disjoint_left.mpr fun s h1 h2 =>
      SimpleGraph.disjoint_left.mp hRB u s (mem_filter.mp h1).2 (mem_filter.mp h2).2
  have hun : S.filter (R.Adj u) ∪ S.filter (B.Adj u) = S := by
    ext s; simp only [mem_union, mem_filter]
    exact ⟨fun h => h.elim And.left And.left, fun hs => (hcov s hs).imp (fun h => ⟨hs, h⟩) (fun h => ⟨hs, h⟩)⟩
  rw [← card_union_of_disjoint hdisj, hun]

omit [DecidableEq V] in
private lemma filter_not_R_eq_B {R B : SimpleGraph V} (hRB : Disjoint R B)
    {S : Finset V} {u : V} (hcov : ∀ s ∈ S, R.Adj u s ∨ B.Adj u s) :
    S.filter (fun s => ¬ R.Adj u s) = S.filter (B.Adj u) := by
  ext s; simp only [mem_filter]
  exact ⟨fun ⟨hs, hn⟩ => ⟨hs, (hcov s hs).resolve_left hn⟩,
    fun ⟨hs, hB⟩ => ⟨hs, fun hR => SimpleGraph.disjoint_left.mp hRB u s hR hB⟩⟩

private lemma rb_edge_sum_ge_24 {R B G : SimpleGraph V}
    [DecidableRel R.Adj] [DecidableRel B.Adj] [DecidableRel G.Adj]
    (hcov : ∀ u v : V, u ≠ v → R.Adj u v ∨ B.Adj u v ∨ G.Adj u v)
    {S : Finset V} (hS : S.card = 13) (hG54 : edgeCountIn G S ≤ 54) :
    24 ≤ edgeCountIn R S + edgeCountIn B S := by
  have hsub : S.offDiag ⊆
      ((S ×ˢ S).filter fun p => R.Adj p.1 p.2) ∪
      ((S ×ˢ S).filter fun p => B.Adj p.1 p.2) ∪
      ((S ×ˢ S).filter fun p => G.Adj p.1 p.2) := by
    intro ⟨u, v⟩ hp
    obtain ⟨hu, hv, hne⟩ := mem_offDiag.mp hp
    rcases hcov u v hne with hR | hB | hG
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_product.mpr ⟨hu, hv⟩, hR⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_product.mpr ⟨hu, hv⟩, hB⟩))
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_product.mpr ⟨hu, hv⟩, hG⟩)
  have hle := card_le_card hsub
  have hu1 := card_union_le
    (((S ×ˢ S).filter fun p => R.Adj p.1 p.2) ∪ ((S ×ˢ S).filter fun p => B.Adj p.1 p.2))
    ((S ×ˢ S).filter fun p => G.Adj p.1 p.2)
  have hu2 := card_union_le
    ((S ×ˢ S).filter fun p => R.Adj p.1 p.2)
    ((S ×ˢ S).filter fun p => B.Adj p.1 p.2)
  have hoff : S.offDiag.card = 156 := by rw [offDiag_card, hS]
  have h2R := two_mul_edgeCountIn R S
  have h2B := two_mul_edgeCountIn B S
  have h2G := two_mul_edgeCountIn G S
  unfold orderedEdgesIn at h2R h2B h2G
  omega

private lemma rb_edge_sum_le_choose_two {R B : SimpleGraph V}
    [DecidableRel R.Adj] [DecidableRel B.Adj]
    (hRB : Disjoint R B) (S : Finset V) :
    2 * (edgeCountIn R S + edgeCountIn B S) ≤ S.card * (S.card - 1) := by
  have hdisj : Disjoint
      ((S ×ˢ S).filter fun p => R.Adj p.1 p.2)
      ((S ×ˢ S).filter fun p => B.Adj p.1 p.2) :=
    Finset.disjoint_left.mpr fun p h1 h2 =>
      SimpleGraph.disjoint_left.mp hRB p.1 p.2 (mem_filter.mp h1).2 (mem_filter.mp h2).2
  have hsub : ((S ×ˢ S).filter fun p => R.Adj p.1 p.2) ∪
      ((S ×ˢ S).filter fun p => B.Adj p.1 p.2) ⊆ S.offDiag := by
    intro p hp
    rcases mem_union.mp hp with h | h
    · obtain ⟨hm, hR⟩ := mem_filter.mp h; obtain ⟨h1, h2⟩ := mem_product.mp hm
      exact mem_offDiag.mpr ⟨h1, h2, hR.ne⟩
    · obtain ⟨hm, hB⟩ := mem_filter.mp h; obtain ⟨h1, h2⟩ := mem_product.mp hm
      exact mem_offDiag.mpr ⟨h1, h2, hB.ne⟩
  have hle := card_le_card hsub
  rw [card_union_of_disjoint hdisj, offDiag_card, ← Nat.mul_sub_one] at hle
  have h2R := two_mul_edgeCountIn R S
  have h2B := two_mul_edgeCountIn B S
  unfold orderedEdgesIn at h2R h2B
  omega

/-- Any bipartite relation on `X × Y` with no 2-edge matching is a row star or a column star. -/
private lemma bip_star_of_no_matching {α β : Type*} [DecidableEq α] [DecidableEq β]
    {X : Finset α} {Y : Finset β} {E : α → β → Prop}
    (hno : ∀ a1 ∈ X, ∀ a2 ∈ X, ∀ b1 ∈ Y, ∀ b2 ∈ Y, a1 ≠ a2 → b1 ≠ b2 → ¬ (E a1 b1 ∧ E a2 b2)) :
    (∀ a ∈ X, ∀ b ∈ Y, ¬ E a b) ∨
    (∃ a0 ∈ X, ∀ a ∈ X, ∀ b ∈ Y, E a b → a = a0) ∨
    (∃ b0 ∈ Y, ∀ a ∈ X, ∀ b ∈ Y, E a b → b = b0) := by
  by_cases hemp : ∀ a ∈ X, ∀ b ∈ Y, ¬ E a b
  · exact Or.inl hemp
  · push Not at hemp
    obtain ⟨a1, ha1, b1, hb1, hE1⟩ := hemp
    by_cases hrow : ∀ a ∈ X, ∀ b ∈ Y, E a b → a = a1
    · exact Or.inr (Or.inl ⟨a1, ha1, hrow⟩)
    · push Not at hrow
      obtain ⟨a2, ha2, b2, hb2, hE2, ha21⟩ := hrow
      have hb21 : b2 = b1 := by
        by_contra hne
        exact hno a1 ha1 a2 ha2 b1 hb1 b2 hb2 ha21.symm (Ne.symm hne) ⟨hE1, hE2⟩
      subst hb21
      refine Or.inr (Or.inr ⟨b2, hb2, fun a ha b hb hE => ?_⟩)
      by_contra hne
      by_cases ha1' : a = a1
      · exact hno a2 ha2 a ha b2 hb2 b hb (ha1' ▸ ha21) (Ne.symm hne) ⟨hE2, hE⟩
      · exact hno a1 ha1 a ha b2 hb2 b hb (Ne.symm ha1') (Ne.symm hne) ⟨hE1, hE⟩

/-- `6 × 6` green closure from at most `4` red-or-blue cross pairs. -/
private lemma green_c12_of_6x6_le4 {R B G : SimpleGraph V}
    (hcov : ∀ u v : V, u ≠ v → R.Adj u v ∨ B.Adj u v ∨ G.Adj u v)
    {X Y : Finset V} (hX : X.card = 6) (hY : Y.card = 6) (hD : Disjoint X Y)
    (hmiss : ((X ×ˢ Y).filter fun p : V × V => R.Adj p.1 p.2 ∨ B.Adj p.1 p.2).card ≤ 4) :
    cycleGraph 12 ⊑ G := by
  classical
  have hcyc : HasBipCycle (fun (a : X) (b : Y) => G.Adj a.1 b.1) 6 := by
    refine bip_ham_6x6_le4_missing (by rw [Fintype.card_coe, hX]) (by rw [Fintype.card_coe, hY]) _ ?_
    refine (card_le_card_of_injOn (fun p : X × Y => (p.1.1, p.2.1)) ?_ ?_).trans hmiss
    · intro p hp
      obtain ⟨_, hnG⟩ := mem_filter.mp (mem_coe.mp hp)
      have hne : p.1.1 ≠ p.2.1 := fun h => Finset.disjoint_left.mp hD p.1.2 (h ▸ p.2.2)
      have hRB : R.Adj p.1.1 p.2.1 ∨ B.Adj p.1.1 p.2.1 := by
        rcases hcov p.1.1 p.2.1 hne with hR | hB | hG
        · exact Or.inl hR
        · exact Or.inr hB
        · exact (hnG hG).elim
      exact mem_coe.mpr (mem_filter.mpr ⟨mem_product.mpr ⟨p.1.2, p.2.2⟩, hRB⟩)
    · intro p1 _ p2 _ hEq
      have h := Prod.mk.inj hEq
      exact Prod.ext (Subtype.ext h.1) (Subtype.ext h.2)
  exact bip_cycle_to_cycleGraph (by decide) hD hcyc

/-- `6 × 6` green closure when every vertex loses at most `2` green cross edges. -/
private lemma green_c12_of_6x6_deg4 {R B G : SimpleGraph V}
    (hcov : ∀ u v : V, u ≠ v → R.Adj u v ∨ B.Adj u v ∨ G.Adj u v)
    {X Y : Finset V} (hX : X.card = 6) (hY : Y.card = 6) (hD : Disjoint X Y)
    (hXdeg : ∀ x ∈ X, (Y.filter fun y => R.Adj x y ∨ B.Adj x y).card ≤ 2)
    (hYdeg : ∀ y ∈ Y, (X.filter fun x => R.Adj x y ∨ B.Adj x y).card ≤ 2) :
    cycleGraph 12 ⊑ G := by
  classical
  have hcyc : HasBipCycle (fun (a : X) (b : Y) => G.Adj a.1 b.1) 6 := by
    refine bip_ham_of_all_ge_k_sub_2 (k := 6) (by decide)
      (by rw [Fintype.card_coe, hX]) (by rw [Fintype.card_coe, hY]) ?_ ?_
    · intro x
      have htot := Finset.card_filter_add_card_filter_not (s := (univ : Finset Y)) (p := fun y => G.Adj x.1 y.1)
      rw [card_univ, Fintype.card_coe, hY] at htot
      have hle : ((univ : Finset Y).filter fun y => ¬ G.Adj x.1 y.1).card ≤
          (Y.filter fun y => R.Adj x.1 y ∨ B.Adj x.1 y).card := by
        refine card_le_card_of_injOn Subtype.val ?_ (fun _ _ _ _ h => Subtype.ext h)
        intro y hy
        have hnG : ¬ G.Adj x.1 y.1 := (mem_filter.mp (mem_coe.mp hy)).2
        have hne : x.1 ≠ y.1 := fun h => Finset.disjoint_left.mp hD x.2 (h ▸ y.2)
        have hRB : R.Adj x.1 y.1 ∨ B.Adj x.1 y.1 := by
          rcases hcov x.1 y.1 hne with hR | hB | hG
          · exact Or.inl hR
          · exact Or.inr hB
          · exact (hnG hG).elim
        exact mem_coe.mpr (mem_filter.mpr ⟨y.2, hRB⟩)
      have := hXdeg x.1 x.2; omega
    · intro y
      have htot := Finset.card_filter_add_card_filter_not (s := (univ : Finset X)) (p := fun x => G.Adj x.1 y.1)
      rw [card_univ, Fintype.card_coe, hX] at htot
      have hle : ((univ : Finset X).filter fun x => ¬ G.Adj x.1 y.1).card ≤
          (X.filter fun x => R.Adj x y.1 ∨ B.Adj x y.1).card := by
        refine card_le_card_of_injOn Subtype.val ?_ (fun _ _ _ _ h => Subtype.ext h)
        intro x hx
        have hnG : ¬ G.Adj x.1 y.1 := (mem_filter.mp (mem_coe.mp hx)).2
        have hne : x.1 ≠ y.1 := fun h => Finset.disjoint_left.mp hD x.2 (h ▸ y.2)
        have hRB : R.Adj x.1 y.1 ∨ B.Adj x.1 y.1 := by
          rcases hcov x.1 y.1 hne with hR | hB | hG
          · exact Or.inl hR
          · exact Or.inr hB
          · exact (hnG hG).elim
        exact mem_coe.mpr (mem_filter.mpr ⟨x.2, hRB⟩)
      have := hYdeg y.1 y.2; omega
  exact bip_cycle_to_cycleGraph (by decide) hD hcyc

/-- `7 × 6` green closure (§7.4.1): at most `9` nongreen pairs and at most `2` per `W`-vertex
    forces a green `C_{12}` after deleting the highest-loss `H`-vertex. -/
private lemma green_c12_of_7x6_le9 {R B G : SimpleGraph V}
    (hcov : ∀ u v : V, u ≠ v → R.Adj u v ∨ B.Adj u v ∨ G.Adj u v)
    {H W : Finset V} (hH : H.card = 7) (hW : W.card = 6) (hD : Disjoint H W)
    (hWdeg : ∀ w ∈ W, (H.filter fun h => R.Adj h w ∨ B.Adj h w).card ≤ 2)
    (htot : ((H ×ˢ W).filter fun p : V × V => R.Adj p.1 p.2 ∨ B.Adj p.1 p.2).card ≤ 9) :
    cycleGraph 12 ⊑ G := by
  classical
  let lossH (h : V) : ℕ := (W.filter fun w => ¬ G.Adj h w).card
  have hHne : H.Nonempty := card_pos.mp (by omega)
  obtain ⟨hstar, hhstar, hmax⟩ := exists_max_image H lossH hHne
  have hsum_loss : ∑ h ∈ H, lossH h ≤ 9 := by
    have hEq : ∑ h ∈ H, lossH h = ((H ×ˢ W).filter fun p => ¬ G.Adj p.1 p.2).card := by
      simp_rw [lossH, card_filter]
      rw [← sum_product (f := fun p : V × V => if ¬ G.Adj p.1 p.2 then 1 else 0), ← card_filter]
    rw [hEq]
    refine (card_le_card ?_).trans htot
    intro ⟨h, w⟩ hp
    obtain ⟨hm, hnG⟩ := mem_filter.mp hp
    obtain ⟨hh, hw⟩ := mem_product.mp hm
    have hne : h ≠ w := fun hEq => Finset.disjoint_left.mp hD hh (hEq ▸ hw)
    rcases hcov h w hne with hR | hB | hG
    · exact mem_filter.mpr ⟨hm, Or.inl hR⟩
    · exact mem_filter.mpr ⟨hm, Or.inr hB⟩
    · exact (hnG hG).elim
  let H' := H.erase hstar
  have hH'6 : H'.card = 6 := by rw [card_erase_of_mem hhstar, hH]
  have hD' : Disjoint H' W := hD.mono_left (erase_subset _ _)
  have hcyc : HasBipCycle (fun (a : H') (b : W) => G.Adj a.1 b.1) 6 := by
    by_contra hno
    obtain ⟨K, hGK, hnoK, hcl⟩ := exists_maximal_bip_no_cycle (k := 6) (by decide)
      (by rw [Fintype.card_coe, hH'6]) (by rw [Fintype.card_coe, hW]) _ hno
    have hall : ∀ (a : H') (b : W), K a b := by
      intro a0 b0; by_contra hn0
      have hmissW_le2 : ((univ : Finset H').filter fun a => ¬ K a b0).card ≤ 2 := by
        refine (card_le_card_of_injOn (fun a : H' => a.1) ?_ (fun _ _ _ _ h => Subtype.ext h)).trans (hWdeg b0.1 b0.2)
        intro a ha
        have hnK : ¬ K a b0 := (mem_filter.mp (mem_coe.mp ha)).2
        have hnG : ¬ G.Adj a.1 b0.1 := fun hG => hnK (hGK a b0 hG)
        have hne : a.1 ≠ b0.1 := fun hEq => Finset.disjoint_left.mp hD' a.2 (hEq ▸ b0.2)
        have hRB : R.Adj a.1 b0.1 ∨ B.Adj a.1 b0.1 := by
          rcases hcov a.1 b0.1 hne with hR | hB | hG
          · exact Or.inl hR
          · exact Or.inr hB
          · exact (hnG hG).elim
        exact mem_coe.mpr (mem_filter.mpr ⟨erase_subset _ _ a.2, hRB⟩)
      have hmissH_le : ∀ a : H', ((univ : Finset W).filter fun b => ¬ K a b).card ≤ lossH a.1 := fun a => by
        refine card_le_card_of_injOn (fun b : W => b.1) ?_ (fun _ _ _ _ h => Subtype.ext h)
        intro b hb
        exact mem_coe.mpr (mem_filter.mpr ⟨b.2, fun hG => (mem_filter.mp (mem_coe.mp hb)).2 (hGK a b hG)⟩)
      have hdeg_miss_a : ∀ a : H', (univ.filter (K a)).card + ((univ : Finset W).filter fun b => ¬ K a b).card = 6 := fun a => by
        have h := Finset.card_filter_add_card_filter_not (s := (univ : Finset W)) (p := K a)
        rwa [card_univ, Fintype.card_coe, hW] at h
      have hdeg_miss_b : (univ.filter fun a : H' => K a b0).card + ((univ : Finset H').filter fun a => ¬ K a b0).card = 6 := by
        have h := Finset.card_filter_add_card_filter_not (s := (univ : Finset H')) (p := fun a => K a b0)
        rwa [card_univ, Fintype.card_coe, hH'6] at h
      have ha0_ge1 : 1 ≤ ((univ : Finset H').filter fun a => ¬ K a b0).card :=
        card_pos.mpr ⟨a0, mem_filter.mpr ⟨mem_univ _, hn0⟩⟩
      by_cases hm1 : ((univ : Finset H').filter fun a => ¬ K a b0).card = 1
      · have hcl0 := hcl a0 b0 hn0
        have hma0 := hdeg_miss_a a0
        have hl0 : 5 ≤ lossH a0.1 := by have := hmissH_le a0; omega
        have hlstar : 5 ≤ lossH hstar := hl0.trans (hmax a0.1 (erase_subset _ _ a0.2))
        have hpair : lossH hstar + lossH a0.1 ≤ ∑ h ∈ H, lossH h := by
          have hsub : ({hstar, a0.1} : Finset V) ⊆ H := insert_subset hhstar (singleton_subset_iff.mpr (erase_subset _ _ a0.2))
          have hle := sum_le_sum_of_subset (f := lossH) hsub
          rw [sum_pair (mem_erase.mp a0.2).1.symm] at hle; exact hle
        omega
      · have hm2 : ((univ : Finset H').filter fun a => ¬ K a b0).card = 2 := by omega
        obtain ⟨x1, x2, hx12, hEq⟩ := card_eq_two.mp hm2
        have hx1m : x1 ∈ (univ : Finset H').filter fun a => ¬ K a b0 := hEq ▸ mem_insert_self _ _
        have hx2m : x2 ∈ (univ : Finset H').filter fun a => ¬ K a b0 := hEq ▸ mem_insert_of_mem (mem_singleton_self _)
        have hn1 : ¬ K x1 b0 := (mem_filter.mp hx1m).2
        have hn2 : ¬ K x2 b0 := (mem_filter.mp hx2m).2
        have hcl1 := hcl x1 b0 hn1
        have hcl2 := hcl x2 b0 hn2
        have hm_a1 := hdeg_miss_a x1
        have hm_a2 := hdeg_miss_a x2
        have hl1 : 4 ≤ lossH x1.1 := by have := hmissH_le x1; omega
        have hl2 : 4 ≤ lossH x2.1 := by have := hmissH_le x2; omega
        have hlstar : 4 ≤ lossH hstar := hl1.trans (hmax x1.1 (erase_subset _ _ x1.2))
        have hne1 : hstar ≠ x1.1 := (mem_erase.mp x1.2).1.symm
        have hne2 : hstar ≠ x2.1 := (mem_erase.mp x2.2).1.symm
        have hne12 : x1.1 ≠ x2.1 := fun h => hx12 (Subtype.ext h)
        have htri : lossH hstar + lossH x1.1 + lossH x2.1 ≤ ∑ h ∈ H, lossH h := by
          have hsub : ({hstar, x1.1, x2.1} : Finset V) ⊆ H :=
            insert_subset hhstar (insert_subset (erase_subset _ _ x1.2) (singleton_subset_iff.mpr (erase_subset _ _ x2.2)))
          have hle := sum_le_sum_of_subset (f := lossH) hsub
          rw [sum_insert (by simp [hne1, hne2]), sum_pair hne12] at hle; omega
        omega
    exact hnoK (bip_ham_complete (by decide) (by rw [Fintype.card_coe, hH'6]) (by rw [Fintype.card_coe, hW]) hall)
  exact bip_cycle_to_cycleGraph (by decide) hD' hcyc

end
end TwoHoleBase

/-! ## Section 2: Regular Rectangles, Ten-Paths, and Two-Dummy Closure -/

section TwoHoleBip

noncomputable section
open scoped Classical

variable {V : Type*} [DecidableEq V]

/-- Regular rectangle `(X, Y)` in colour `C`: every row misses at most `1` label,
    and every label sees at least `2` rows. -/
private def RegRect (C : SimpleGraph V) (X Y : Finset V) : Prop :=
  (∀ x ∈ X, (Y.filter fun y => ¬ C.Adj x y).card ≤ 1) ∧
  (∀ y ∈ Y, 2 ≤ (X.filter fun x => C.Adj x y).card)

/-- Build a Hamiltonian cycle on `Option P × D` when `K` is complete on `(some P) × D`
    and `K none y0`, `K none y1` for distinct `y0, y1 ∈ D`. -/
private lemma opt_complete_has_cycle5 {P D : Finset V}
    (hP : P.card = 5) (hD : D.card = 6)
    {y0 y1 : V} (hy0 : y0 ∈ D) (hy1 : y1 ∈ D) (hy01 : y0 ≠ y1)
    {K : Option P → D → Prop}
    (hall : ∀ (p : P) (y : D), K (some p) y)
    (hn0 : K none ⟨y0, hy0⟩) (hn1 : K none ⟨y1, hy1⟩) :
    HasBipCycle K 6 := by
  let eP : Fin 5 ≃ P := (P.equivFinOfCardEq hP).symm
  let Drest := (D.erase y0).erase y1
  have hy1Er : y1 ∈ D.erase y0 := mem_erase.mpr ⟨hy01.symm, hy1⟩
  have hDrest : Drest.card = 4 := by rw [card_erase_of_mem hy1Er, card_erase_of_mem hy0, hD]
  let eD : Fin 4 ≃ Drest := (Drest.equivFinOfCardEq hDrest).symm
  let xs : Fin 6 → Option P := fun i => if hi : i.val < 5 then some (eP ⟨i.val, hi⟩) else none
  let ys : Fin 6 → D := fun i =>
    if h4 : i.val = 4 then ⟨y1, hy1⟩
    else if h5 : i.val = 5 then ⟨y0, hy0⟩
    else ⟨(eD ⟨i.val, by omega⟩).1, erase_subset _ _ (erase_subset _ _ (eD ⟨i.val, by omega⟩).2)⟩
  refine ⟨xs, ys, ?_, ?_, ?_⟩
  · intro a b hab; dsimp only [xs] at hab
    by_cases ha : a.val < 5 <;> by_cases hb : b.val < 5
    · rw [dite_eq_left ha, dite_eq_left hb] at hab
      exact Fin.ext (by have := congrArg Fin.val (eP.injective (Option.some.inj hab)); dsimp only at this; exact this)
    · rw [dite_eq_left ha, dite_eq_right hb] at hab; cases hab
    · rw [dite_eq_right ha, dite_eq_left hb] at hab; cases hab
    · have := a.isLt; have := b.isLt; exact Fin.ext (by omega)
  · intro a b hab; dsimp only [ys] at hab
    split_ifs at hab with ha4 hb4 hb5 hb4 hb5 ha5 hb4 hb5
    · exact Fin.ext (by omega)
    · exact (hy01 (congrArg Subtype.val hab).symm).elim
    · exact ((mem_erase.mp (eD _).2).1 (congrArg Subtype.val hab).symm).elim
    · exact (hy01 (congrArg Subtype.val hab)).elim
    · exact Fin.ext (by omega)
    · exact ((mem_erase.mp (erase_subset _ _ (eD _).2)).1 (congrArg Subtype.val hab).symm).elim
    · exact ((mem_erase.mp (eD _).2).1 (congrArg Subtype.val hab)).elim
    · exact ((mem_erase.mp (erase_subset _ _ (eD _).2)).1 (congrArg Subtype.val hab)).elim
    · have hv : (eD ⟨a.val, by omega⟩).1 = (eD ⟨b.val, by omega⟩).1 := congrArg (Subtype.val : D → V) hab
      exact Fin.ext (by have := congrArg Fin.val (eD.injective (Subtype.ext hv)); dsimp only at this; exact this)
  · intro i
    fin_cases i <;>
    (dsimp only [xs, ys]; split_ifs <;> first | omega | exact ⟨hall _ _, hall _ _⟩ | exact ⟨hall _ _, hn1⟩ | exact ⟨hn0, hall _ _⟩)

/-- Ten-paths on `5 × 6` when every row has degree `≥ 4` and every label has degree `≥ 3`. -/
private lemma bipPath5_of_deg_4_and_3 {C : SimpleGraph V}
    {P D : Finset V} (hP : P.card = 5) (hD : D.card = 6)
    (hdegP : ∀ p ∈ P, 4 ≤ (D.filter (C.Adj p)).card)
    (hdegD : ∀ y ∈ D, 3 ≤ (P.filter (C.Adj y)).card)
    {y0 y1 : V} (hy0 : y0 ∈ D) (hy1 : y1 ∈ D) (hy01 : y0 ≠ y1) :
    HasBipPath (fun (a : P) (b : D) => C.Adj a.1 b.1) 5 ⟨y0, hy0⟩ ⟨y1, hy1⟩ := by
  classical
  let R' : Option P → D → Prop := fun a b =>
    match a with
    | none => b.1 = y0 ∨ b.1 = y1
    | some p => C.Adj p.1 b.1
  have hcyc : HasBipCycle R' 6 := by
    by_contra hno
    obtain ⟨K, hRK, hnoK, hcl⟩ := exists_maximal_bip_no_cycle (k := 6) (by decide)
      (by rw [Fintype.card_option, Fintype.card_coe, hP]) (by rw [Fintype.card_coe, hD]) R' hno
    have hall : ∀ (p : P) (y : D), K (some p) y := by
      intro p y; by_contra hn
      have hdp : 4 ≤ (univ.filter (K (some p))).card := by
        refine (hdegP p.1 p.2).trans (card_le_card_of_injOn
          (fun z => if hz : z ∈ D then ⟨z, hz⟩ else ⟨y0, hy0⟩) ?_ ?_)
        · intro z hz; obtain ⟨hzD, hC⟩ := mem_filter.mp (mem_coe.mp hz)
          rw [mem_coe]; dsimp only; rw [dite_eq_left hzD]; exact mem_filter.mpr ⟨mem_univ _, hRK (some p) ⟨z, hzD⟩ hC⟩
        · intro z1 hz1 z2 hz2 hEq; dsimp only at hEq
          rw [dite_eq_left (mem_filter.mp (mem_coe.mp hz1)).1, dite_eq_left (mem_filter.mp (mem_coe.mp hz2)).1] at hEq
          exact congrArg Subtype.val hEq
      have hdy : 3 ≤ (univ.filter fun a : Option P => K a y).card := by
        refine (hdegD y.1 y.2).trans (card_le_card_of_injOn
          (fun q => if hq : q ∈ P then some ⟨q, hq⟩ else none) ?_ ?_)
        · intro q hq; obtain ⟨hqP, hC⟩ := mem_filter.mp (mem_coe.mp hq)
          rw [mem_coe]; dsimp only; rw [dite_eq_left hqP]; exact mem_filter.mpr ⟨mem_univ _, hRK (some ⟨q, hqP⟩) y hC.symm⟩
        · intro q1 hq1 q2 hq2 hEq; dsimp only at hEq
          rw [dite_eq_left (mem_filter.mp (mem_coe.mp hq1)).1, dite_eq_left (mem_filter.mp (mem_coe.mp hq2)).1] at hEq
          exact congrArg Subtype.val (Option.some.inj hEq)
      have := hcl (some p) y hn; omega
    exact hnoK (opt_complete_has_cycle5 hP hD hy0 hy1 hy01 hall
      (hRK none ⟨y0, hy0⟩ (Or.inl rfl)) (hRK none ⟨y1, hy1⟩ (Or.inr rfl)))
  exact bipPath_of_dummy_cycle (by omega) hP hD hy0 hy1 hy01 hcyc

/-- Lemma 7.2a: Five regular labels `H5` plus one new label `ynew` of degree `≥ 2` give
    10-paths from `ynew` to ANY `h1 ∈ H5` through `P`. -/
private lemma bipPath5_five_reg_plus_one {C : SimpleGraph V}
    {P H5 : Finset V} {ynew h1 : V}
    (hP : P.card = 5) (hH5 : H5.card = 5) (hynew : ynew ∉ H5) (hh1 : h1 ∈ H5)
    (hPmiss : ∀ p ∈ P, (H5.filter fun h => ¬ C.Adj p h).card ≤ 1)
    (hHdeg : ∀ h ∈ H5, 2 ≤ (P.filter fun p => C.Adj p h).card)
    (hydeg : 2 ≤ (P.filter fun p => C.Adj p ynew).card) :
    HasBipPath (fun (a : P) (b : ↥(insert ynew H5)) => C.Adj a.1 b.1) 5
      ⟨ynew, mem_insert_self _ _⟩ ⟨h1, mem_insert_of_mem hh1⟩ := by
  classical
  let D := insert ynew H5
  have hD6 : D.card = 6 := by rw [card_insert_of_notMem hynew, hH5]
  have hy01 : ynew ≠ h1 := fun h => hynew (h ▸ hh1)
  let R' : Option P → D → Prop := fun a b =>
    match a with
    | none => b.1 = ynew ∨ b.1 = h1
    | some p => C.Adj p.1 b.1
  have hcyc : HasBipCycle R' 6 := by
    by_contra hno
    obtain ⟨K, hRK, hnoK, hcl⟩ := exists_maximal_bip_no_cycle (k := 6) (by decide)
      (by rw [Fintype.card_option, Fintype.card_coe, hP]) (by rw [Fintype.card_coe, hD6]) R' hno
    -- Every `p ∈ P` has `deg_K(some p) ≥ 4` already from `H5`.
    have hdp4 : ∀ p : P, 4 ≤ (univ.filter (K (some p))).card := fun p => by
      have htot := Finset.card_filter_add_card_filter_not (s := H5) (p := C.Adj p.1)
      have hge4 : 4 ≤ (H5.filter (C.Adj p.1)).card := by have := hPmiss p.1 p.2; omega
      refine hge4.trans (card_le_card_of_injOn (fun z => if hz : z ∈ D then ⟨z, hz⟩ else ⟨ynew, mem_insert_self _ _⟩) ?_ ?_)
      · intro z hz; obtain ⟨hzH, hC⟩ := mem_filter.mp (mem_coe.mp hz)
        have hzD : z ∈ D := mem_insert_of_mem hzH
        rw [mem_coe]; dsimp only; rw [dite_eq_left hzD]; exact mem_filter.mpr ⟨mem_univ _, hRK (some p) ⟨z, hzD⟩ hC⟩
      · intro z1 hz1 z2 hz2 hEq; dsimp only at hEq
        rw [dite_eq_left (mem_insert_of_mem (mem_filter.mp (mem_coe.mp hz1)).1),
            dite_eq_left (mem_insert_of_mem (mem_filter.mp (mem_coe.mp hz2)).1)] at hEq
        exact congrArg Subtype.val hEq
    -- Any `y : D` with `3 ≤ deg_K(y)` is filled against ALL `p : P`!
    have hfill3 : ∀ (y : D), 3 ≤ (univ.filter fun a : Option P => K a y).card → ∀ p : P, K (some p) y := by
      intro y h3 p; by_contra hn; have := hdp4 p; have := hcl (some p) y hn; omega
    obtain ⟨p_dummy, hp_dummy⟩ := card_pos.mp (by omega : 0 < P.card)
    -- `ynew` has `deg_K(ynew) ≥ 3` (2 from `P` + 1 from `none`)!
    have hdy_new : 3 ≤ (univ.filter fun a : Option P => K a ⟨ynew, mem_insert_self _ _⟩).card := by
      have hP2 : 2 ≤ ((univ : Finset P).filter fun p => K (some p) ⟨ynew, mem_insert_self _ _⟩).card := by
        refine hydeg.trans (card_le_card_of_injOn (fun q => if hq : q ∈ P then ⟨q, hq⟩ else ⟨p_dummy, hp_dummy⟩) ?_ ?_)
        · intro q hq; obtain ⟨hqP, hC⟩ := mem_filter.mp (mem_coe.mp hq)
          rw [mem_coe]; dsimp only; rw [dite_eq_left hqP]
          exact mem_filter.mpr ⟨mem_univ _, hRK (some ⟨q, hqP⟩) ⟨ynew, mem_insert_self _ _⟩ hC⟩
        · intro q1 hq1 q2 hq2 hEq; dsimp only at hEq
          rw [dite_eq_left (mem_filter.mp (mem_coe.mp hq1)).1, dite_eq_left (mem_filter.mp (mem_coe.mp hq2)).1] at hEq
          exact congrArg Subtype.val hEq
      have hinj : (insert (none : Option P) (((univ : Finset P).filter fun p => K (some p) ⟨ynew, mem_insert_self _ _⟩).image some)) ⊆
          univ.filter fun a : Option P => K a ⟨ynew, mem_insert_self _ _⟩ := by
        intro a ha; rcases mem_insert.mp ha with rfl | him
        · exact mem_filter.mpr ⟨mem_univ _, hRK none ⟨ynew, mem_insert_self _ _⟩ (Or.inl rfl)⟩
        · obtain ⟨p, hp, rfl⟩ := mem_image.mp him
          exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hp).2⟩
      have hcard := card_le_card hinj
      rw [card_insert_of_notMem (by simp), card_image_of_injective _ (Option.some_injective P)] at hcard
      omega
    -- Every `y : D` has `deg_K(y) ≥ (P.filter fun p => C.Adj p y.1).card`.
    have hdy_geP : ∀ y : D, (P.filter fun p => C.Adj p y.1).card ≤ (univ.filter fun a : Option P => K a y).card := fun y => by
      refine card_le_card_of_injOn (fun q => if hq : q ∈ P then some ⟨q, hq⟩ else none) ?_ ?_
      · intro q hq; obtain ⟨hqP, hC⟩ := mem_filter.mp (mem_coe.mp hq)
        rw [mem_coe]; dsimp only; rw [dite_eq_left hqP]; exact mem_filter.mpr ⟨mem_univ _, hRK (some ⟨q, hqP⟩) y hC⟩
      · intro q1 hq1 q2 hq2 hEq; dsimp only at hEq
        rw [dite_eq_left (mem_filter.mp (mem_coe.mp hq1)).1, dite_eq_left (mem_filter.mp (mem_coe.mp hq2)).1] at hEq
        exact congrArg Subtype.val (Option.some.inj hEq)
    -- At most ONE `h ∈ H5` has `(P.filter fun p => C.Adj p h).card ≤ 2`!
    have hlow_uniq : ∀ a ∈ H5, ∀ b ∈ H5, (P.filter fun p => C.Adj p a).card ≤ 2 →
        (P.filter fun p => C.Adj p b).card ≤ 2 → a = b := by
      intro a ha b hb hda hdb; by_contra hab
      have hsum : ∑ h ∈ H5, (P.filter fun p => ¬ C.Adj p h).card ≤ 5 := by
        have hEq : ∑ h ∈ H5, (P.filter fun p => ¬ C.Adj p h).card =
            ∑ p ∈ P, (H5.filter fun h => ¬ C.Adj p h).card := by
          simp_rw [card_filter]; rw [sum_comm]
        rw [hEq]
        exact (sum_le_sum fun p hp => hPmiss p hp).trans (by simp [hP])
      have ha3 : 3 ≤ (P.filter fun p => ¬ C.Adj p a).card := by
        have := Finset.card_filter_add_card_filter_not (s := P) (p := fun p => C.Adj p a); omega
      have hb3 : 3 ≤ (P.filter fun p => ¬ C.Adj p b).card := by
        have := Finset.card_filter_add_card_filter_not (s := P) (p := fun p => C.Adj p b); omega
      have hpair := sum_le_sum_of_subset (f := fun h => (P.filter fun p => ¬ C.Adj p h).card)
        (insert_subset ha (singleton_subset_iff.mpr hb))
      rw [sum_pair hab] at hpair; omega
    -- Now fill ALL `(some p, y)` in two stages!
    have hall : ∀ (p : P) (y : D), K (some p) y := by
      intro p y
      by_cases hy3 : 3 ≤ (univ.filter fun a : Option P => K a y).card
      · exact hfill3 y hy3 p
      · -- `y ≠ ynew`, so `y ∈ H5` and `y` is the UNIQUE low label in `H5`!
        have hy_ne_new : y.1 ≠ ynew := fun h => hy3 (by
          have hEq : y = ⟨ynew, mem_insert_self _ _⟩ := Subtype.ext h
          rw [hEq]; exact hdy_new)
        have hyH5 : y.1 ∈ H5 := (mem_insert.mp y.2).resolve_left hy_ne_new
        have hy_le2 : (P.filter fun q => C.Adj q y.1).card ≤ 2 := by have := hdy_geP y; omega
        -- Every `z : D` with `z ≠ y` has `K (some p) z`, so `deg_K(some p) ≥ 5`!
        have hdp5 : 5 ≤ (univ.filter (K (some p))).card := by
          have hsub : (univ : Finset D).erase y ⊆ univ.filter (K (some p)) := by
            intro z hz
            have hzy : z ≠ y := (mem_erase.mp hz).1
            refine mem_filter.mpr ⟨mem_univ _, ?_⟩
            by_cases hznew : z.1 = ynew
            · exact hfill3 z (by have hEq : z = ⟨ynew, mem_insert_self _ _⟩ := Subtype.ext hznew; rw [hEq]; exact hdy_new) p
            · have hzH5 : z.1 ∈ H5 := (mem_insert.mp z.2).resolve_left hznew
              have hz_ge3 : 3 ≤ (P.filter fun q => C.Adj q z.1).card := by
                by_contra hlt; exact hzy (Subtype.ext (hlow_uniq z.1 hzH5 y.1 hyH5 (by omega) hy_le2))
              exact hfill3 z (hz_ge3.trans (hdy_geP z)) p
          have hle := card_le_card hsub
          rw [card_erase_of_mem (mem_univ y), card_univ, Fintype.card_coe, hD6] at hle; exact hle
        by_contra hn
        have hdy2 : 2 ≤ (univ.filter fun a : Option P => K a y).card := (hHdeg y.1 hyH5).trans (hdy_geP y)
        have := hcl (some p) y hn; omega
    exact hnoK (opt_complete_has_cycle5 hP hD6 (mem_insert_self _ _) (mem_insert_of_mem hh1) hy01 hall
      (hRK none ⟨ynew, mem_insert_self _ _⟩ (Or.inl rfl)) (hRK none ⟨h1, mem_insert_of_mem hh1⟩ (Or.inr rfl)))
  exact bipPath_of_dummy_cycle (by omega) hP hD6 (mem_insert_self _ _) (mem_insert_of_mem hh1) hy01 hcyc

omit [DecidableEq V] in
/-- Helper to build a `HasBipPath` of length 10 (`m = 5`) directly from 5 distinct rows and 6 distinct labels. -/
private lemma bipPath5_of_explicit {C : SimpleGraph V} {P D : Finset V}
    (p0 p1 p2 p3 p4 : P) (d0 d1 d2 d3 d4 d5 : D)
    (hp : ([p0, p1, p2, p3, p4] : List P).Nodup)
    (hd : ([d0, d1, d2, d3, d4, d5] : List D).Nodup)
    (h0 : C.Adj p0.1 d0.1 ∧ C.Adj p0.1 d1.1)
    (h1 : C.Adj p1.1 d1.1 ∧ C.Adj p1.1 d2.1)
    (h2 : C.Adj p2.1 d2.1 ∧ C.Adj p2.1 d3.1)
    (h3 : C.Adj p3.1 d3.1 ∧ C.Adj p3.1 d4.1)
    (h4 : C.Adj p4.1 d4.1 ∧ C.Adj p4.1 d5.1) :
    HasBipPath (fun (a : P) (b : D) => C.Adj a.1 b.1) 5 d0 d5 := by
  let lp : List P := [p0, p1, p2, p3, p4]
  let ld : List D := [d0, d1, d2, d3, d4, d5]
  refine ⟨fun i => lp[i.val]'(by simp [lp]),
    fun j => ld[j.val]'(by simp [ld]),
    fun a b hEq => Fin.ext ((List.Nodup.getElem_inj_iff hp).mp hEq),
    fun a b hEq => Fin.ext ((List.Nodup.getElem_inj_iff hd).mp hEq),
    rfl, rfl, fun i => ?_⟩
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4

/-- Four full rows on `H5` plus one row `p0` seeing `≥ 2` of `H5`, plus a new label `ynew`
    seeing `≥ 2` of `P`, give 10-paths from `ynew` to ANY `h1 ∈ H5` in `insert ynew H5`. -/
private lemma bipPath5_of_four_full_and_deg2 {C : SimpleGraph V}
    {P H5 : Finset V} {p0 ynew h1 : V}
    (hP : P.card = 5) (hH5 : H5.card = 5) (hp0 : p0 ∈ P) (hynew : ynew ∉ H5) (hh1 : h1 ∈ H5)
    (hfull : ∀ p ∈ P, p ≠ p0 → ∀ h ∈ H5, C.Adj p h)
    (hp0_deg : 2 ≤ (H5.filter (C.Adj p0)).card)
    (hydeg : 2 ≤ (P.filter fun p => C.Adj p ynew).card) :
    HasBipPath (fun (a : P) (b : ↥(insert ynew H5)) => C.Adj a.1 b.1) 5
      ⟨ynew, mem_insert_self _ _⟩ ⟨h1, mem_insert_of_mem hh1⟩ := by
  classical
  let D := insert ynew H5
  let P4 := P.erase p0
  have hP4 : P4.card = 4 := by rw [card_erase_of_mem hp0, hP]
  have hp0_not4 : p0 ∉ P4 := notMem_erase p0 P
  have hfull4 : ∀ p ∈ P4, ∀ h ∈ H5, C.Adj p h := fun p hp => hfull p (erase_subset _ _ hp) (mem_erase.mp hp).1
  by_cases hp0y : C.Adj p0 ynew
  · -- Put `p0` first: `ynew - p0 - ha - p1 - hb - p2 - hc - p3 - hd - p4 - h1`.
    have hha_pos : 0 < ((H5.filter (C.Adj p0)).erase h1).card := by
      by_cases hm : h1 ∈ H5.filter (C.Adj p0)
      · rw [card_erase_of_mem hm]; omega
      · rw [erase_eq_of_notMem hm]; omega
    obtain ⟨ha, hha⟩ := card_pos.mp hha_pos
    have hha1 : ha ≠ h1 := (mem_erase.mp hha).1
    have hhaH : ha ∈ H5 := (mem_filter.mp (mem_erase.mp hha).2).1
    have hp0a : C.Adj p0 ha := (mem_filter.mp (mem_erase.mp hha).2).2
    let H3 := (H5.erase h1).erase ha
    have hH3 : H3.card = 3 := by rw [card_erase_of_mem (mem_erase.mpr ⟨hha1, hhaH⟩), card_erase_of_mem hh1, hH5]
    obtain ⟨hb, hc, hd, hbc, hbd, hcd, hH3eq⟩ := card_eq_three.mp hH3
    have hmem3 : ∀ x ∈ ({hb, hc, hd} : Finset V), x ∈ H5 ∧ x ≠ ha ∧ x ≠ h1 := fun x hx => by
      have hx' : x ∈ H3 := hH3eq ▸ hx
      exact ⟨erase_subset _ _ (erase_subset _ _ hx'), (mem_erase.mp hx').1, (mem_erase.mp (erase_subset _ _ hx')).1⟩
    have ⟨hhbH, hhba, hhb1⟩ := hmem3 hb (by simp)
    have ⟨hhcH, hhca, hhc1⟩ := hmem3 hc (by simp)
    have ⟨hhdH, hhda, hhd1⟩ := hmem3 hd (by simp)
    obtain ⟨p1, hp14⟩ := card_pos.mp (by omega : 0 < P4.card)
    have hP3 : (P4.erase p1).card = 3 := by rw [card_erase_of_mem hp14, hP4]
    obtain ⟨p2, p3, p4, hp23, hp24, hp34, hP3eq⟩ := card_eq_three.mp hP3
    have hmemP : ∀ x ∈ ({p2, p3, p4} : Finset V), x ∈ P4 ∧ x ≠ p1 := fun x hx => by
      have hx' : x ∈ P4.erase p1 := hP3eq ▸ hx; exact ⟨erase_subset _ _ hx', (mem_erase.mp hx').1⟩
    have ⟨hp24', hp21⟩ := hmemP p2 (by simp)
    have ⟨hp34', hp31⟩ := hmemP p3 (by simp)
    have ⟨hp44', hp41⟩ := hmemP p4 (by simp)
    refine bipPath5_of_explicit
      ⟨p0, hp0⟩ ⟨p1, erase_subset _ _ hp14⟩ ⟨p2, erase_subset _ _ hp24'⟩
      ⟨p3, erase_subset _ _ hp34'⟩ ⟨p4, erase_subset _ _ hp44'⟩
      ⟨ynew, mem_insert_self _ _⟩ ⟨ha, mem_insert_of_mem hhaH⟩ ⟨hb, mem_insert_of_mem hhbH⟩
      ⟨hc, mem_insert_of_mem hhcH⟩ ⟨hd, mem_insert_of_mem hhdH⟩ ⟨h1, mem_insert_of_mem hh1⟩
      ?_ ?_
      ⟨hp0y, hp0a⟩ ⟨hfull4 p1 hp14 ha hhaH, hfull4 p1 hp14 hb hhbH⟩
      ⟨hfull4 p2 hp24' hb hhbH, hfull4 p2 hp24' hc hhcH⟩
      ⟨hfull4 p3 hp34' hc hhcH, hfull4 p3 hp34' hd hhdH⟩
      ⟨hfull4 p4 hp44' hd hhdH, hfull4 p4 hp44' h1 hh1⟩
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, Subtype.mk.injEq, List.nodup_nil, not_false_eq_true, and_true]
      refine ⟨⟨(mem_erase.mp hp14).1.symm, (mem_erase.mp hp24').1.symm, (mem_erase.mp hp34').1.symm, (mem_erase.mp hp44').1.symm⟩,
        ⟨hp21.symm, hp31.symm, hp41.symm⟩, ⟨hp23, hp24⟩, hp34⟩
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, Subtype.mk.injEq, List.nodup_nil, not_false_eq_true, and_true]
      refine ⟨⟨fun h => hynew (h ▸ hhaH), fun h => hynew (h ▸ hhbH), fun h => hynew (h ▸ hhcH),
          fun h => hynew (h ▸ hhdH), fun h => hynew (h ▸ hh1)⟩,
        ⟨hhba.symm, hhca.symm, hhda.symm, hha1⟩, ⟨hbc, hbd, hhb1⟩, ⟨hcd, hhc1⟩, hhd1⟩
  · -- `¬ C.Adj p0 ynew`, so `ynew` sees some `p1 ∈ P4`!
    have hp1_ex : ∃ p1 ∈ P4, C.Adj p1 ynew := by
      have hpos : 0 < ((P.filter fun p => C.Adj p ynew).erase p0).card := by
        rw [erase_eq_of_notMem (a := p0) (fun h => hp0y (mem_filter.mp h).2)]; omega
      obtain ⟨p1, hp1⟩ := card_pos.mp hpos
      exact ⟨p1, mem_erase.mpr ⟨(mem_erase.mp hp1).1, (mem_filter.mp (mem_erase.mp hp1).2).1⟩,
        (mem_filter.mp (mem_erase.mp hp1).2).2⟩
    obtain ⟨p1, hp14, hp1y⟩ := hp1_ex
    have hP3 : (P4.erase p1).card = 3 := by rw [card_erase_of_mem hp14, hP4]
    obtain ⟨p2, p3, p4, hp23, hp24, hp34, hP3eq⟩ := card_eq_three.mp hP3
    have hmemP : ∀ x ∈ ({p2, p3, p4} : Finset V), x ∈ P4 ∧ x ≠ p1 := fun x hx => by
      have hx' : x ∈ P4.erase p1 := hP3eq ▸ hx; exact ⟨erase_subset _ _ hx', (mem_erase.mp hx').1⟩
    have ⟨hp24', hp21⟩ := hmemP p2 (by simp)
    have ⟨hp34', hp31⟩ := hmemP p3 (by simp)
    have ⟨hp44', hp41⟩ := hmemP p4 (by simp)
    by_cases hp01 : C.Adj p0 h1
    · -- Place `p0` last: `ynew - p1 - hc - p2 - hd - p3 - he - p4 - ha - p0 - h1`.
      have hha_pos : 0 < ((H5.filter (C.Adj p0)).erase h1).card := by
        rw [card_erase_of_mem (mem_filter.mpr ⟨hh1, hp01⟩)]; omega
      obtain ⟨ha, hha⟩ := card_pos.mp hha_pos
      have hha1 : ha ≠ h1 := (mem_erase.mp hha).1
      have hhaH : ha ∈ H5 := (mem_filter.mp (mem_erase.mp hha).2).1
      have hp0a : C.Adj p0 ha := (mem_filter.mp (mem_erase.mp hha).2).2
      let H3 := (H5.erase h1).erase ha
      have hH3 : H3.card = 3 := by rw [card_erase_of_mem (mem_erase.mpr ⟨hha1, hhaH⟩), card_erase_of_mem hh1, hH5]
      obtain ⟨hc, hd, he, hcd, hce, hde, hH3eq⟩ := card_eq_three.mp hH3
      have hmem3 : ∀ x ∈ ({hc, hd, he} : Finset V), x ∈ H5 ∧ x ≠ ha ∧ x ≠ h1 := fun x hx => by
        have hx' : x ∈ H3 := hH3eq ▸ hx
        exact ⟨erase_subset _ _ (erase_subset _ _ hx'), (mem_erase.mp hx').1, (mem_erase.mp (erase_subset _ _ hx')).1⟩
      have ⟨hhcH, hhca, hhc1⟩ := hmem3 hc (by simp)
      have ⟨hhdH, hhda, hhd1⟩ := hmem3 hd (by simp)
      have ⟨hheH, hhea, hhe1⟩ := hmem3 he (by simp)
      refine bipPath5_of_explicit
        ⟨p1, erase_subset _ _ hp14⟩ ⟨p2, erase_subset _ _ hp24'⟩ ⟨p3, erase_subset _ _ hp34'⟩
        ⟨p4, erase_subset _ _ hp44'⟩ ⟨p0, hp0⟩
        ⟨ynew, mem_insert_self _ _⟩ ⟨hc, mem_insert_of_mem hhcH⟩ ⟨hd, mem_insert_of_mem hhdH⟩
        ⟨he, mem_insert_of_mem hheH⟩ ⟨ha, mem_insert_of_mem hhaH⟩ ⟨h1, mem_insert_of_mem hh1⟩
        ?_ ?_
        ⟨hp1y, hfull4 p1 hp14 hc hhcH⟩ ⟨hfull4 p2 hp24' hc hhcH, hfull4 p2 hp24' hd hhdH⟩
        ⟨hfull4 p3 hp34' hd hhdH, hfull4 p3 hp34' he hheH⟩
        ⟨hfull4 p4 hp44' he hheH, hfull4 p4 hp44' ha hhaH⟩ ⟨hp0a, hp01⟩
      · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, Subtype.mk.injEq, List.nodup_nil, not_false_eq_true, and_true]
        refine ⟨⟨hp21.symm, hp31.symm, hp41.symm, (mem_erase.mp hp14).1⟩,
          ⟨hp23, hp24, (mem_erase.mp hp24').1⟩, ⟨hp34, (mem_erase.mp hp34').1⟩, (mem_erase.mp hp44').1⟩
      · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, Subtype.mk.injEq, List.nodup_nil, not_false_eq_true, and_true]
        refine ⟨⟨fun h => hynew (h ▸ hhcH), fun h => hynew (h ▸ hhdH), fun h => hynew (h ▸ hheH),
            fun h => hynew (h ▸ hhaH), fun h => hynew (h ▸ hh1)⟩,
          ⟨hcd, hce, hhca, hhc1⟩, ⟨hde, hhda, hhd1⟩, ⟨hhea, hhe1⟩, hha1⟩
    · -- `¬ C.Adj p0 h1`, so `p0` sees two distinct `ha, hb ∈ H5.erase h1`!
      obtain ⟨ha, hha, hb, hhb, hhab⟩ := one_lt_card.mp (by omega : 1 < (H5.filter (C.Adj p0)).card)
      have hhaH : ha ∈ H5 := (mem_filter.mp hha).1; have hp0a : C.Adj p0 ha := (mem_filter.mp hha).2
      have hhbH : hb ∈ H5 := (mem_filter.mp hhb).1; have hp0b : C.Adj p0 hb := (mem_filter.mp hhb).2
      have hha1 : ha ≠ h1 := fun h => hp01 (h ▸ hp0a)
      have hhb1 : hb ≠ h1 := fun h => hp01 (h ▸ hp0b)
      let H2 := ((H5.erase h1).erase ha).erase hb
      have hH2 : H2.card = 2 := by
        rw [card_erase_of_mem (mem_erase.mpr ⟨hhab.symm, mem_erase.mpr ⟨hhb1, hhbH⟩⟩),
            card_erase_of_mem (mem_erase.mpr ⟨hha1, hhaH⟩), card_erase_of_mem hh1, hH5]
      obtain ⟨hc, hd, hcd, hH2eq⟩ := card_eq_two.mp hH2
      have hmem2 : ∀ x ∈ ({hc, hd} : Finset V), x ∈ H5 ∧ x ≠ hb ∧ x ≠ ha ∧ x ≠ h1 := fun x hx => by
        have hx' : x ∈ H2 := hH2eq ▸ hx
        exact ⟨erase_subset _ _ (erase_subset _ _ (erase_subset _ _ hx')), (mem_erase.mp hx').1,
          (mem_erase.mp (erase_subset _ _ hx')).1, (mem_erase.mp (erase_subset _ _ (erase_subset _ _ hx'))).1⟩
      have ⟨hhcH, hhcb, hhca, hhc1⟩ := hmem2 hc (by simp)
      have ⟨hhdH, hhdb, hhda, hhd1⟩ := hmem2 hd (by simp)
      -- Path: `ynew - p1 - hc - p2 - hd - p3 - ha - p0 - hb - p4 - h1`.
      refine bipPath5_of_explicit
        ⟨p1, erase_subset _ _ hp14⟩ ⟨p2, erase_subset _ _ hp24'⟩ ⟨p3, erase_subset _ _ hp34'⟩
        ⟨p0, hp0⟩ ⟨p4, erase_subset _ _ hp44'⟩
        ⟨ynew, mem_insert_self _ _⟩ ⟨hc, mem_insert_of_mem hhcH⟩ ⟨hd, mem_insert_of_mem hhdH⟩
        ⟨ha, mem_insert_of_mem hhaH⟩ ⟨hb, mem_insert_of_mem hhbH⟩ ⟨h1, mem_insert_of_mem hh1⟩
        ?_ ?_
        ⟨hp1y, hfull4 p1 hp14 hc hhcH⟩ ⟨hfull4 p2 hp24' hc hhcH, hfull4 p2 hp24' hd hhdH⟩
        ⟨hfull4 p3 hp34' hd hhdH, hfull4 p3 hp34' ha hhaH⟩
        ⟨hp0a, hp0b⟩ ⟨hfull4 p4 hp44' hb hhbH, hfull4 p4 hp44' h1 hh1⟩
      · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, Subtype.mk.injEq, List.nodup_nil, not_false_eq_true, and_true]
        refine ⟨⟨hp21.symm, hp31.symm, (mem_erase.mp hp14).1, hp41.symm⟩,
          ⟨hp23, (mem_erase.mp hp24').1, hp24⟩, ⟨(mem_erase.mp hp34').1, hp34⟩, (mem_erase.mp hp44').1.symm⟩
      · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, Subtype.mk.injEq, List.nodup_nil, not_false_eq_true, and_true]
        refine ⟨⟨fun h => hynew (h ▸ hhcH), fun h => hynew (h ▸ hhdH), fun h => hynew (h ▸ hhaH),
            fun h => hynew (h ▸ hhbH), fun h => hynew (h ▸ hh1)⟩,
          ⟨hcd, hhca, hhcb, hhc1⟩, ⟨hhda, hhdb, hhd1⟩, ⟨hhab, hha1⟩, hhb1⟩

/-- If `5 × 6` has at most `4` missing edges and every label sees `≥ 2` rows, then either
    ALL 10-paths exist between pairs of `D`, or all `4` missing edges lie at a single row `pstar ∈ P`. -/
private lemma bipPath5_of_le4_omissions {C : SimpleGraph V}
    {P D : Finset V} (hP : P.card = 5) (hD : D.card = 6)
    (hom : ((P ×ˢ D).filter fun e => ¬ C.Adj e.1 e.2).card ≤ 4)
    (hdegD : ∀ y ∈ D, 2 ≤ (P.filter fun p => C.Adj p y).card) :
    (∀ (y0 : V) (hy0 : y0 ∈ D) (y1 : V) (hy1 : y1 ∈ D), y0 ≠ y1 →
      HasBipPath (fun (a : P) (b : D) => C.Adj a.1 b.1) 5 ⟨y0, hy0⟩ ⟨y1, hy1⟩) ∨
    (∃ pstar ∈ P, (D.filter fun y => ¬ C.Adj pstar y).card = 4 ∧
      ∀ p ∈ P, p ≠ pstar → ∀ y ∈ D, C.Adj p y) := by
  classical
  by_cases hall : ∀ (y0 : V) (hy0 : y0 ∈ D) (y1 : V) (hy1 : y1 ∈ D), y0 ≠ y1 →
      HasBipPath (fun (a : P) (b : D) => C.Adj a.1 b.1) 5 ⟨y0, hy0⟩ ⟨y1, hy1⟩
  · exact Or.inl hall
  · right
    push Not at hall
    obtain ⟨y0, hy0, y1, hy1, hy01, hnoP⟩ := hall
    let R' : Option P → D → Prop := fun a b =>
      match a with
      | none => b.1 = y0 ∨ b.1 = y1
      | some p => C.Adj p.1 b.1
    have hnoCyc : ¬ HasBipCycle R' 6 := fun h => hnoP (bipPath_of_dummy_cycle (by omega) hP hD hy0 hy1 hy01 h)
    obtain ⟨K, hRK, hnoK, hcl⟩ := exists_maximal_bip_no_cycle (k := 6) (by decide)
      (by rw [Fintype.card_option, Fintype.card_coe, hP]) (by rw [Fintype.card_coe, hD]) R' hnoCyc
    -- `K` cannot be complete on `(some P) × D`.
    have hex_miss : ∃ p0 : P, ∃ d0 : D, ¬ K (some p0) d0 := by
      by_contra hcomp; push Not at hcomp
      exact hnoK (opt_complete_has_cycle5 hP hD hy0 hy1 hy01 hcomp
        (hRK none ⟨y0, hy0⟩ (Or.inl rfl)) (hRK none ⟨y1, hy1⟩ (Or.inr rfl)))
    obtain ⟨p0, d0, hn0⟩ := hex_miss
    -- Missing pairs of `K` in `P × D` are a subset of missing pairs of `C` in `P × D`.
    let MK := (P ×ˢ D).filter fun e => ∃ hp : e.1 ∈ P, ∃ hd : e.2 ∈ D, ¬ K (some ⟨e.1, hp⟩) ⟨e.2, hd⟩
    let MC := (P ×ˢ D).filter fun e => ¬ C.Adj e.1 e.2
    have hMK_sub : MK ⊆ MC := by
      intro e he; obtain ⟨hm, hp, hd, hnK⟩ := mem_filter.mp he
      exact mem_filter.mpr ⟨hm, fun hC => hnK (hRK (some ⟨e.1, hp⟩) ⟨e.2, hd⟩ hC)⟩
    have hMK_le4 : MK.card ≤ 4 := (card_le_card hMK_sub).trans hom
    -- Any missing `(p, d)` in `K` has `miss_row(p) + miss_col(d) ≥ 5`!
    have hpair_ge5 : ∀ (p : P) (d : D), ¬ K (some p) d →
        (D.filter fun z => ∃ hz : z ∈ D, ¬ K (some p) ⟨z, hz⟩).card +
        (P.filter fun q => ∃ hq : q ∈ P, ¬ K (some ⟨q, hq⟩) d).card ≥ 5 := by
      intro p d hnpd
      have hdp : (univ.filter (K (some p))).card +
          (D.filter fun z => ∃ hz : z ∈ D, ¬ K (some p) ⟨z, hz⟩).card = 6 := by
        have htot := Finset.card_filter_add_card_filter_not (s := (univ : Finset D)) (p := K (some p))
        rw [card_univ, Fintype.card_coe, hD] at htot
        have hbij : ((univ : Finset D).filter fun z => ¬ K (some p) z).card =
            (D.filter fun z => ∃ hz : z ∈ D, ¬ K (some p) ⟨z, hz⟩).card :=
          card_bij (fun z _ => z.1)
            (fun z hz => mem_filter.mpr ⟨z.2, z.2, (mem_filter.mp hz).2⟩)
            (fun _ _ _ _ h => Subtype.ext h)
            (fun z hz => by obtain ⟨hzD, _, hn⟩ := mem_filter.mp hz; exact ⟨⟨z, hzD⟩, mem_filter.mpr ⟨mem_univ _, hn⟩, rfl⟩)
        omega
      have hdd : (univ.filter fun a : Option P => K a d).card +
          (P.filter fun q => ∃ hq : q ∈ P, ¬ K (some ⟨q, hq⟩) d).card ≥ 5 := by
        have htot := Finset.card_filter_add_card_filter_not (s := (univ : Finset P)) (p := fun q => K (some q) d)
        rw [card_univ, Fintype.card_coe, hP] at htot
        have hle1 : ((univ : Finset P).filter fun q => K (some q) d).card ≤
            (univ.filter fun a : Option P => K a d).card :=
          card_le_card_of_injOn some (fun q hq => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hq).2⟩)
            (fun _ _ _ _ h => Option.some.inj h)
        have hbij : ((univ : Finset P).filter fun q => ¬ K (some q) d).card =
            (P.filter fun q => ∃ hq : q ∈ P, ¬ K (some ⟨q, hq⟩) d).card :=
          card_bij (fun q _ => q.1)
            (fun q hq => mem_filter.mpr ⟨q.2, q.2, (mem_filter.mp hq).2⟩)
            (fun _ _ _ _ h => Subtype.ext h)
            (fun q hq => by obtain ⟨hqP, _, hn⟩ := mem_filter.mp hq; exact ⟨⟨q, hqP⟩, mem_filter.mpr ⟨mem_univ _, hn⟩, rfl⟩)
        omega
      have hcl' := hcl (some p) d hnpd; omega
    -- Hence `MK.card = 4` (so `MK = MC`) and EVERY two edges in `MK` share a vertex!
    have hmeet : ∀ (p : P) (d : D), ¬ K (some p) d →
        MK.card = 4 ∧ ∀ e ∈ MK, e.1 = p.1 ∨ e.2 = d.1 := by
      intro p d hnpd
      let Srow := (D.filter fun z => ∃ hz : z ∈ D, ¬ K (some p) ⟨z, hz⟩).image fun z => (p.1, z)
      let Scol := (P.filter fun q => ∃ hq : q ∈ P, ¬ K (some ⟨q, hq⟩) d).image fun q => (q, d.1)
      have hSr_sub : Srow ⊆ MK := by
        intro e he; obtain ⟨z, hz, rfl⟩ := mem_image.mp he
        obtain ⟨hzD, _, hn⟩ := mem_filter.mp hz
        exact mem_filter.mpr ⟨mem_product.mpr ⟨p.2, hzD⟩, p.2, hzD, hn⟩
      have hSc_sub : Scol ⊆ MK := by
        intro e he; obtain ⟨q, hq, rfl⟩ := mem_image.mp he
        obtain ⟨hqP, _, hn⟩ := mem_filter.mp hq
        exact mem_filter.mpr ⟨mem_product.mpr ⟨hqP, d.2⟩, hqP, d.2, hn⟩
      have hinter : Srow ∩ Scol = {(p.1, d.1)} := by
        ext ⟨a, b⟩; simp only [mem_inter, mem_image, mem_filter, mem_singleton, Prod.mk.injEq, Srow, Scol]
        constructor
        · rintro ⟨⟨z, _, rfl, rfl⟩, ⟨q, _, rfl, rfl⟩⟩; exact ⟨rfl, rfl⟩
        · rintro ⟨rfl, rfl⟩; exact ⟨⟨d.1, ⟨d.2, d.2, hnpd⟩, rfl, rfl⟩, ⟨p.1, ⟨p.2, p.2, hnpd⟩, rfl, rfl⟩⟩
      have hcu := card_union_add_card_inter Srow Scol
      rw [hinter, card_singleton,
          card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
          card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)] at hcu
      have hge5 := hpair_ge5 p d hnpd
      have hun_sub : Srow ∪ Scol ⊆ MK := union_subset hSr_sub hSc_sub
      have hun_le : (Srow ∪ Scol).card ≤ MK.card := card_le_card hun_sub
      have hMK4 : MK.card = 4 := by omega
      have hun_eq : Srow ∪ Scol = MK := eq_of_subset_of_card_le hun_sub (by omega)
      refine ⟨hMK4, fun e he => ?_⟩
      rw [← hun_eq] at he
      rcases mem_union.mp he with h | h
      · obtain ⟨_, _, rfl⟩ := mem_image.mp h; exact Or.inl rfl
      · obtain ⟨_, _, rfl⟩ := mem_image.mp h; exact Or.inr rfl
    have hMK_eq_MC : MK = MC := eq_of_subset_of_card_le hMK_sub (by have := (hmeet p0 d0 hn0).1; dsimp only [MC]; omega)
    have hno_match : ∀ a1 ∈ P, ∀ a2 ∈ P, ∀ b1 ∈ D, ∀ b2 ∈ D, a1 ≠ a2 → b1 ≠ b2 →
        ¬ (¬ C.Adj a1 b1 ∧ ¬ C.Adj a2 b2) := by
      intro a1 ha1 a2 ha2 b1 hb1 b2 hb2 ha12 hb12 ⟨hn1, hn2⟩
      have he1 : (a1, b1) ∈ MK := hMK_eq_MC ▸ mem_filter.mpr ⟨mem_product.mpr ⟨ha1, hb1⟩, hn1⟩
      have he2 : (a2, b2) ∈ MK := hMK_eq_MC ▸ mem_filter.mpr ⟨mem_product.mpr ⟨ha2, hb2⟩, hn2⟩
      obtain ⟨_, _, _, hK1⟩ := mem_filter.mp he1
      rcases (hmeet ⟨a1, ha1⟩ ⟨b1, hb1⟩ hK1).2 (a2, b2) he2 with h | h
      · exact ha12 h.symm
      · exact hb12 h.symm
    rcases bip_star_of_no_matching hno_match with hemp | ⟨pstar, hpstar, hrow⟩ | ⟨dstar, hdstar, hcol⟩
    · exfalso; have : (p0.1, d0.1) ∈ MC := hMK_sub (mem_filter.mpr ⟨mem_product.mpr ⟨p0.2, d0.2⟩, p0.2, d0.2, hn0⟩)
      exact hemp p0.1 p0.2 d0.1 d0.2 (mem_filter.mp this).2
    · refine ⟨pstar, hpstar, ?_, fun p hp hne y hy => by
        by_contra hn; exact hne (hrow p hp y hy hn)⟩
      have hMC_eq : MC = (D.filter fun y => ¬ C.Adj pstar y).image fun y => (pstar, y) := by
        ext ⟨a, b⟩; simp only [MC, mem_filter, mem_product, mem_image, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨ha, hb⟩, hn⟩; exact ⟨b, ⟨hb, (hrow a ha b hb hn) ▸ hn⟩, (hrow a ha b hb hn).symm, rfl⟩
        · rintro ⟨y, ⟨hy, hn⟩, rfl, rfl⟩; exact ⟨⟨hpstar, hy⟩, hn⟩
      have hcard := congrArg Finset.card hMC_eq
      rw [card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2), ← hMK_eq_MC, (hmeet p0 d0 hn0).1] at hcard
      exact hcard.symm
    · exfalso
      have hMC_eq : MC = (P.filter fun p => ¬ C.Adj p dstar).image fun p => (p, dstar) := by
        ext ⟨a, b⟩; simp only [MC, mem_filter, mem_product, mem_image, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨ha, hb⟩, hn⟩; exact ⟨a, ⟨ha, (hcol a ha b hb hn) ▸ hn⟩, rfl, (hcol a ha b hb hn).symm⟩
        · rintro ⟨p, ⟨hp, hn⟩, rfl, rfl⟩; exact ⟨⟨hp, hdstar⟩, hn⟩
      have hcard := congrArg Finset.card hMC_eq
      rw [card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1), ← hMK_eq_MC, (hmeet p0 d0 hn0).1] at hcard
      have htot := Finset.card_filter_add_card_filter_not (s := P) (p := fun p => C.Adj p dstar)
      have := hdegD dstar hdstar; omega

/-- In the row-star case (`pstar` sees `{a, b}`, other 4 rows full on `D`), every pair
    `{y0, y1} ≠ {a, b}` in `D` has a 10-path through `P`. -/
private lemma bipPath5_of_row_star_ne_pair {C : SimpleGraph V}
    {P D : Finset V} {pstar a b y0 y1 : V}
    (hP : P.card = 5) (hD : D.card = 6) (hpstar : pstar ∈ P)
    (haD : a ∈ D) (hbD : b ∈ D) (hab : a ≠ b)
    (hpa : C.Adj pstar a) (hpb : C.Adj pstar b)
    (hfull : ∀ p ∈ P, p ≠ pstar → ∀ y ∈ D, C.Adj p y)
    (hy0 : y0 ∈ D) (hy1 : y1 ∈ D) (hy01 : y0 ≠ y1)
    (hnePair : ¬ ((y0 = a ∧ y1 = b) ∨ (y0 = b ∧ y1 = a))) :
    HasBipPath (fun (p : P) (y : D) => C.Adj p.1 y.1) 5 ⟨y0, hy0⟩ ⟨y1, hy1⟩ := by
  classical
  let P4 := P.erase pstar
  have hP4 : P4.card = 4 := by rw [card_erase_of_mem hpstar, hP]
  obtain ⟨p1, hp14⟩ := card_pos.mp (by omega : 0 < P4.card)
  obtain ⟨p2, p3, p4, hp23, hp24, hp34, hP3eq⟩ := card_eq_three.mp (by rw [card_erase_of_mem hp14, hP4] : (P4.erase p1).card = 3)
  have hmemP : ∀ x ∈ ({p2, p3, p4} : Finset V), x ∈ P4 ∧ x ≠ p1 := fun x hx => by
    have hx' : x ∈ P4.erase p1 := hP3eq ▸ hx; exact ⟨erase_subset _ _ hx', (mem_erase.mp hx').1⟩
  have ⟨hp24', hp21⟩ := hmemP p2 (by simp)
  have ⟨hp34', hp31⟩ := hmemP p3 (by simp)
  have ⟨hp44', hp41⟩ := hmemP p4 (by simp)
  have hfull4 : ∀ p ∈ P4, ∀ y ∈ D, C.Adj p y := fun p hp => hfull p (erase_subset _ _ hp) (mem_erase.mp hp).1
  -- Case split on how `{y0, y1}` meets `{a, b}`: size 0 or size 1!
  by_cases h0ab : y0 = a ∨ y0 = b
  · -- `y0 ∈ {a, b}`, so `y1 ∉ {a, b}`!
    have hbuild : ∀ x y : V, x ∈ D → y ∈ D → x ≠ y → C.Adj pstar x → C.Adj pstar y →
        y0 = x → y1 ≠ x → y1 ≠ y →
        HasBipPath (fun (p : P) (z : D) => C.Adj p.1 z.1) 5 ⟨y0, hy0⟩ ⟨y1, hy1⟩ := by
      intro x y hxD hyD hxy hpx hpy hy0x h1x h1y
      subst hy0x
      let D3 := ((D.erase y0).erase y).erase y1
      have hD3 : D3.card = 3 := by
        rw [card_erase_of_mem (mem_erase.mpr ⟨h1y, mem_erase.mpr ⟨h1x, hy1⟩⟩),
            card_erase_of_mem (mem_erase.mpr ⟨hxy.symm, hyD⟩), card_erase_of_mem hy0, hD]
      obtain ⟨d2, d3, d4, hd23, hd24, hd34, hD3eq⟩ := card_eq_three.mp hD3
      have hmemD : ∀ z ∈ ({d2, d3, d4} : Finset V), z ∈ D ∧ z ≠ y1 ∧ z ≠ y ∧ z ≠ y0 := fun z hz => by
        have hz' : z ∈ D3 := hD3eq ▸ hz
        exact ⟨erase_subset _ _ (erase_subset _ _ (erase_subset _ _ hz')), (mem_erase.mp hz').1,
          (mem_erase.mp (erase_subset _ _ hz')).1, (mem_erase.mp (erase_subset _ _ (erase_subset _ _ hz'))).1⟩
      have ⟨hd2D, hd21, hd2y, hd20⟩ := hmemD d2 (by simp)
      have ⟨hd3D, hd31, hd3y, hd30⟩ := hmemD d3 (by simp)
      have ⟨hd4D, hd41, hd4y, hd40⟩ := hmemD d4 (by simp)
      refine bipPath5_of_explicit
        ⟨pstar, hpstar⟩ ⟨p1, erase_subset _ _ hp14⟩ ⟨p2, erase_subset _ _ hp24'⟩
        ⟨p3, erase_subset _ _ hp34'⟩ ⟨p4, erase_subset _ _ hp44'⟩
        ⟨y0, hy0⟩ ⟨y, hyD⟩ ⟨d2, hd2D⟩ ⟨d3, hd3D⟩ ⟨d4, hd4D⟩ ⟨y1, hy1⟩
        ?_ ?_
        ⟨hpx, hpy⟩ ⟨hfull4 p1 hp14 y hyD, hfull4 p1 hp14 d2 hd2D⟩
        ⟨hfull4 p2 hp24' d2 hd2D, hfull4 p2 hp24' d3 hd3D⟩
        ⟨hfull4 p3 hp34' d3 hd3D, hfull4 p3 hp34' d4 hd4D⟩
        ⟨hfull4 p4 hp44' d4 hd4D, hfull4 p4 hp44' y1 hy1⟩
      · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, Subtype.mk.injEq, List.nodup_nil, not_false_eq_true, and_true]
        refine ⟨⟨(mem_erase.mp hp14).1.symm, (mem_erase.mp hp24').1.symm, (mem_erase.mp hp34').1.symm, (mem_erase.mp hp44').1.symm⟩,
          ⟨hp21.symm, hp31.symm, hp41.symm⟩, ⟨hp23, hp24⟩, hp34⟩
      · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, Subtype.mk.injEq, List.nodup_nil, not_false_eq_true, and_true]
        refine ⟨⟨hxy, hd20.symm, hd30.symm, hd40.symm, h1x.symm⟩,
          ⟨hd2y.symm, hd3y.symm, hd4y.symm, h1y.symm⟩, ⟨hd23, hd24, hd21⟩, ⟨hd34, hd31⟩, hd41⟩
    rcases h0ab with h | h
    · exact hbuild a b haD hbD hab hpa hpb h (h ▸ hy01.symm) (fun h1 => hnePair (Or.inl ⟨h, h1⟩))
    · exact hbuild b a hbD haD hab.symm hpb hpa h (h ▸ hy01.symm) (fun h1 => hnePair (Or.inr ⟨h, h1⟩))
  · push Not at h0ab
    by_cases h1ab : y1 = a ∨ y1 = b
    · -- Symmetric to above: reverse path from `y1` to `y0`!
      have hbuild_rev : ∀ x y : V, x ∈ D → y ∈ D → x ≠ y → C.Adj pstar x → C.Adj pstar y →
          y1 = x → y0 ≠ x → y0 ≠ y →
          HasBipPath (fun (p : P) (z : D) => C.Adj p.1 z.1) 5 ⟨y0, hy0⟩ ⟨y1, hy1⟩ := by
        intro x y hxD hyD hxy hpx hpy hy1x h0x h0y
        subst hy1x
        let D3 := ((D.erase y1).erase y).erase y0
        have hD3 : D3.card = 3 := by
          rw [card_erase_of_mem (mem_erase.mpr ⟨h0y, mem_erase.mpr ⟨h0x, hy0⟩⟩),
              card_erase_of_mem (mem_erase.mpr ⟨hxy.symm, hyD⟩), card_erase_of_mem hy1, hD]
        obtain ⟨d2, d3, d4, hd23, hd24, hd34, hD3eq⟩ := card_eq_three.mp hD3
        have hmemD : ∀ z ∈ ({d2, d3, d4} : Finset V), z ∈ D ∧ z ≠ y0 ∧ z ≠ y ∧ z ≠ y1 := fun z hz => by
          have hz' : z ∈ D3 := hD3eq ▸ hz
          exact ⟨erase_subset _ _ (erase_subset _ _ (erase_subset _ _ hz')), (mem_erase.mp hz').1,
            (mem_erase.mp (erase_subset _ _ hz')).1, (mem_erase.mp (erase_subset _ _ (erase_subset _ _ hz'))).1⟩
        have ⟨hd2D, hd20, hd2y, hd21⟩ := hmemD d2 (by simp)
        have ⟨hd3D, hd30, hd3y, hd31⟩ := hmemD d3 (by simp)
        have ⟨hd4D, hd40, hd4y, hd41⟩ := hmemD d4 (by simp)
        exact HasBipPath.symm (bipPath5_of_explicit
          ⟨pstar, hpstar⟩ ⟨p1, erase_subset _ _ hp14⟩ ⟨p2, erase_subset _ _ hp24'⟩
          ⟨p3, erase_subset _ _ hp34'⟩ ⟨p4, erase_subset _ _ hp44'⟩
          ⟨y1, hy1⟩ ⟨y, hyD⟩ ⟨d2, hd2D⟩ ⟨d3, hd3D⟩ ⟨d4, hd4D⟩ ⟨y0, hy0⟩
          (by
            simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, Subtype.mk.injEq, List.nodup_nil, not_false_eq_true, and_true]
            refine ⟨⟨(mem_erase.mp hp14).1.symm, (mem_erase.mp hp24').1.symm, (mem_erase.mp hp34').1.symm, (mem_erase.mp hp44').1.symm⟩,
              ⟨hp21.symm, hp31.symm, hp41.symm⟩, ⟨hp23, hp24⟩, hp34⟩)
          (by
            simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, Subtype.mk.injEq, List.nodup_nil, not_false_eq_true, and_true]
            refine ⟨⟨hxy, hd21.symm, hd31.symm, hd41.symm, h0x.symm⟩,
              ⟨hd2y.symm, hd3y.symm, hd4y.symm, h0y.symm⟩, ⟨hd23, hd24, hd20⟩, ⟨hd34, hd30⟩, hd40⟩)
          ⟨hpx, hpy⟩ ⟨hfull4 p1 hp14 y hyD, hfull4 p1 hp14 d2 hd2D⟩
          ⟨hfull4 p2 hp24' d2 hd2D, hfull4 p2 hp24' d3 hd3D⟩
          ⟨hfull4 p3 hp34' d3 hd3D, hfull4 p3 hp34' d4 hd4D⟩
          ⟨hfull4 p4 hp44' d4 hd4D, hfull4 p4 hp44' y0 hy0⟩)
      rcases h1ab with h | h
      · exact hbuild_rev a b haD hbD hab hpa hpb h h0ab.1 h0ab.2
      · exact hbuild_rev b a hbD haD hab.symm hpb hpa h h0ab.2 h0ab.1
    · -- Disjoint: `y0, y1, a, b` are 4 distinct vertices of `D`!
      push Not at h1ab
      let D2 := (((D.erase y0).erase y1).erase a).erase b
      have hD2 : D2.card = 2 := by
        rw [card_erase_of_mem (mem_erase.mpr ⟨hab.symm, mem_erase.mpr ⟨h1ab.2.symm, mem_erase.mpr ⟨h0ab.2.symm, hbD⟩⟩⟩),
            card_erase_of_mem (mem_erase.mpr ⟨h1ab.1.symm, mem_erase.mpr ⟨h0ab.1.symm, haD⟩⟩),
            card_erase_of_mem (mem_erase.mpr ⟨hy01.symm, hy1⟩), card_erase_of_mem hy0, hD]
      obtain ⟨d3, d4, hd34, hD2eq⟩ := card_eq_two.mp hD2
      have hmem2 : ∀ z ∈ ({d3, d4} : Finset V), z ∈ D ∧ z ≠ b ∧ z ≠ a ∧ z ≠ y1 ∧ z ≠ y0 := fun z hz => by
        have hz' : z ∈ D2 := hD2eq ▸ hz
        exact ⟨erase_subset _ _ (erase_subset _ _ (erase_subset _ _ (erase_subset _ _ hz'))),
          (mem_erase.mp hz').1, (mem_erase.mp (erase_subset _ _ hz')).1,
          (mem_erase.mp (erase_subset _ _ (erase_subset _ _ hz'))).1,
          (mem_erase.mp (erase_subset _ _ (erase_subset _ _ (erase_subset _ _ hz')))).1⟩
      have ⟨hd3D, hd3b, hd3a, hd31, hd30⟩ := hmem2 d3 (by simp)
      have ⟨hd4D, hd4b, hd4a, hd41, hd40⟩ := hmem2 d4 (by simp)
      -- Path: `y0 - p1 - a - pstar - b - p2 - d3 - p3 - d4 - p4 - y1`.
      refine bipPath5_of_explicit
        ⟨p1, erase_subset _ _ hp14⟩ ⟨pstar, hpstar⟩ ⟨p2, erase_subset _ _ hp24'⟩
        ⟨p3, erase_subset _ _ hp34'⟩ ⟨p4, erase_subset _ _ hp44'⟩
        ⟨y0, hy0⟩ ⟨a, haD⟩ ⟨b, hbD⟩ ⟨d3, hd3D⟩ ⟨d4, hd4D⟩ ⟨y1, hy1⟩
        ?_ ?_
        ⟨hfull4 p1 hp14 y0 hy0, hfull4 p1 hp14 a haD⟩ ⟨hpa, hpb⟩
        ⟨hfull4 p2 hp24' b hbD, hfull4 p2 hp24' d3 hd3D⟩
        ⟨hfull4 p3 hp34' d3 hd3D, hfull4 p3 hp34' d4 hd4D⟩
        ⟨hfull4 p4 hp44' d4 hd4D, hfull4 p4 hp44' y1 hy1⟩
      · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, Subtype.mk.injEq, List.nodup_nil, not_false_eq_true, and_true]
        refine ⟨⟨(mem_erase.mp hp14).1, hp21.symm, hp31.symm, hp41.symm⟩,
          ⟨(mem_erase.mp hp24').1.symm, (mem_erase.mp hp34').1.symm, (mem_erase.mp hp44').1.symm⟩,
          ⟨hp23, hp24⟩, hp34⟩
      · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, Subtype.mk.injEq, List.nodup_nil, not_false_eq_true, and_true]
        refine ⟨⟨h0ab.1, h0ab.2, hd30.symm, hd40.symm, hy01⟩,
          ⟨hab, hd3a.symm, hd4a.symm, h1ab.1.symm⟩, ⟨hd3b.symm, hd4b.symm, h1ab.2.symm⟩, ⟨hd34, hd31⟩, hd41⟩

/-- **General Ten-Path Lemma from a Regular `5 × 6` Rectangle (§7.3):**
    For ANY distinct `y1, y2` each seeing `≥ 2` rows of `P`, there is a `10`-path from `y1` to `y2`
    through `P` with internal labels in `D`! -/
private lemma reg_all_ten_paths {C : SimpleGraph V}
    {P D : Finset V} (hP : P.card = 5) (hD : D.card = 6) (hreg : RegRect C P D)
    {y1 y2 : V} (hy12 : y1 ≠ y2)
    (hd1 : 2 ≤ (P.filter fun p => C.Adj p y1).card)
    (hd2 : 2 ≤ (P.filter fun p => C.Adj p y2).card) :
    HasBipPath (fun (a : P) (b : ↥(insert y1 (insert y2 D))) => C.Adj a.1 b.1) 5
      ⟨y1, mem_insert_self _ _⟩ ⟨y2, mem_insert_of_mem (mem_insert_self _ _)⟩ := by
  classical
  let L := insert y1 (insert y2 D)
  have lift : ∀ (S : Finset V) (hS : S ⊆ L) (h1 : y1 ∈ S) (h2 : y2 ∈ S),
      HasBipPath (fun (a : P) (b : S) => C.Adj a.1 b.1) 5 ⟨y1, h1⟩ ⟨y2, h2⟩ →
      HasBipPath (fun (a : P) (b : L) => C.Adj a.1 b.1) 5
        ⟨y1, mem_insert_self _ _⟩ ⟨y2, mem_insert_of_mem (mem_insert_self _ _)⟩ := by
    intro S hS h1 h2 ⟨xs, ys, hxs, hys, hy0, hy5, hadj⟩
    exact ⟨xs, fun j => ⟨(ys j).1, hS (ys j).2⟩, hxs,
      fun a b hEq => hys (Subtype.ext (congrArg (Subtype.val : L → V) hEq)),
      Subtype.ext (by dsimp only; exact congrArg (Subtype.val : S → V) hy0),
      Subtype.ext (by dsimp only; exact congrArg (Subtype.val : S → V) hy5), hadj⟩
  by_cases h1D : y1 ∈ D
  · by_cases h2D : y2 ∈ D
    · refine lift D (fun z hz => mem_insert_of_mem (mem_insert_of_mem hz)) h1D h2D ?_
      refine bipPath_of_deg_ge_m_and_2 (m := 5) (by decide) hP hD ?_ hreg.2 h1D h2D hy12
      intro p hp
      have htot := Finset.card_filter_add_card_filter_not (s := D) (p := fun y => C.Adj p y)
      have := hreg.1 p hp; omega
    · -- `y1 ∈ D`, `y2 ∉ D`: drop one label of `D \ {y1}` to get `H5` and apply Lemma 7.2a!
      obtain ⟨d_drop, hd_drop⟩ := card_pos.mp (by rw [card_erase_of_mem h1D, hD]; omega : 0 < (D.erase y1).card)
      let H5 := D.erase d_drop
      have hH5 : H5.card = 5 := by rw [card_erase_of_mem (erase_subset _ _ hd_drop), hD]
      have h1H5 : y1 ∈ H5 := mem_erase.mpr ⟨(mem_erase.mp hd_drop).1.symm, h1D⟩
      have h2NotH5 : y2 ∉ H5 := fun h => h2D (erase_subset _ _ h)
      have hpath := (bipPath5_five_reg_plus_one hP hH5 h2NotH5 h1H5
        (fun p hp => (card_le_card fun z hz => mem_filter.mpr ⟨erase_subset _ _ (mem_filter.mp hz).1, (mem_filter.mp hz).2⟩).trans (hreg.1 p hp))
        (fun h hh => hreg.2 h (erase_subset _ _ hh)) hd2).symm
      refine lift (insert y2 H5) (fun z hz => ?_) (mem_insert_of_mem h1H5) (mem_insert_self _ _) hpath
      rcases mem_insert.mp hz with rfl | hzH
      · exact mem_insert_of_mem (mem_insert_self _ _)
      · exact mem_insert_of_mem (mem_insert_of_mem (erase_subset _ _ hzH))
  · by_cases h2D : y2 ∈ D
    · -- `y1 ∉ D`, `y2 ∈ D`: Lemma 7.2a directly!
      obtain ⟨d_drop, hd_drop⟩ := card_pos.mp (by rw [card_erase_of_mem h2D, hD]; omega : 0 < (D.erase y2).card)
      let H5 := D.erase d_drop
      have hH5 : H5.card = 5 := by rw [card_erase_of_mem (erase_subset _ _ hd_drop), hD]
      have h2H5 : y2 ∈ H5 := mem_erase.mpr ⟨(mem_erase.mp hd_drop).1.symm, h2D⟩
      have h1NotH5 : y1 ∉ H5 := fun h => h1D (erase_subset _ _ h)
      have hpath := bipPath5_five_reg_plus_one hP hH5 h1NotH5 h2H5
        (fun p hp => (card_le_card fun z hz => mem_filter.mpr ⟨erase_subset _ _ (mem_filter.mp hz).1, (mem_filter.mp hz).2⟩).trans (hreg.1 p hp))
        (fun h hh => hreg.2 h (erase_subset _ _ hh)) hd1
      refine lift (insert y1 H5) (fun z hz => ?_) (mem_insert_self _ _) (mem_insert_of_mem h2H5) hpath
      rcases mem_insert.mp hz with rfl | hzH
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_insert_of_mem (erase_subset _ _ hzH))
    · -- Both `y1, y2 ∉ D`: distinct end rows `p0 ≠ p4 ∈ P`, greedy 4 gaps in `D`!
      obtain ⟨p0, hp0⟩ := card_pos.mp (by omega : 0 < (P.filter fun p => C.Adj p y1).card)
      have hp0P : p0 ∈ P := (mem_filter.mp hp0).1; have hp01 : C.Adj p0 y1 := (mem_filter.mp hp0).2
      have hp4_pos : 0 < ((P.filter fun p => C.Adj p y2).erase p0).card := by
        by_cases hm : p0 ∈ P.filter fun p => C.Adj p y2
        · rw [card_erase_of_mem hm]; omega
        · rw [erase_eq_of_notMem hm]; omega
      obtain ⟨p4, hp4⟩ := card_pos.mp hp4_pos
      have hp40 : p4 ≠ p0 := (mem_erase.mp hp4).1
      have hp4P : p4 ∈ P := (mem_filter.mp (mem_erase.mp hp4).2).1
      have hp42 : C.Adj p4 y2 := (mem_filter.mp (mem_erase.mp hp4).2).2
      let P3 := (P.erase p0).erase p4
      have hP3 : P3.card = 3 := by rw [card_erase_of_mem (mem_erase.mpr ⟨hp40, hp4P⟩), card_erase_of_mem hp0P, hP]
      obtain ⟨p1, p2, p3, hp12, hp13, hp23, hP3eq⟩ := card_eq_three.mp hP3
      have hmemP : ∀ x ∈ ({p1, p2, p3} : Finset V), x ∈ P ∧ x ≠ p4 ∧ x ≠ p0 := fun x hx => by
        have hx' : x ∈ P3 := hP3eq ▸ hx
        exact ⟨erase_subset _ _ (erase_subset _ _ hx'), (mem_erase.mp hx').1, (mem_erase.mp (erase_subset _ _ hx')).1⟩
      have ⟨hp1P, hp14, hp10⟩ := hmemP p1 (by simp)
      have ⟨hp2P, hp24, hp20⟩ := hmemP p2 (by simp)
      have ⟨hp3P, hp34, hp30⟩ := hmemP p3 (by simp)
      have hgap4 : ∀ a ∈ P, ∀ b ∈ P, 4 ≤ (D.filter fun d => C.Adj a d ∧ C.Adj b d).card := fun a ha b hb => by
        have htot := Finset.card_filter_add_card_filter_not (s := D) (p := fun d => C.Adj a d ∧ C.Adj b d)
        have hsub : D.filter (fun d => ¬ (C.Adj a d ∧ C.Adj b d)) ⊆
            D.filter (fun d => ¬ C.Adj a d) ∪ D.filter (fun d => ¬ C.Adj b d) := by
          intro d hd; obtain ⟨hdD, hn⟩ := mem_filter.mp hd
          by_cases hA : C.Adj a d
          · exact mem_union_right _ (mem_filter.mpr ⟨hdD, fun hB => hn ⟨hA, hB⟩⟩)
          · exact mem_union_left _ (mem_filter.mpr ⟨hdD, hA⟩)
        have hle := (card_le_card hsub).trans (card_union_le _ _)
        have := hreg.1 a ha; have := hreg.1 b hb; omega
      obtain ⟨d0, hd0⟩ := card_pos.mp (by have := hgap4 p0 hp0P p1 hp1P; omega : 0 < (D.filter fun d => C.Adj p0 d ∧ C.Adj p1 d).card)
      obtain ⟨d1, hd1'⟩ := card_pos.mp (by
        have h := hgap4 p1 hp1P p2 hp2P
        have h1 : (D.filter fun d => C.Adj p1 d ∧ C.Adj p2 d).card - 1 ≤ ((D.filter fun d => C.Adj p1 d ∧ C.Adj p2 d).erase d0).card := by
          by_cases hm : d0 ∈ D.filter fun d => C.Adj p1 d ∧ C.Adj p2 d; rw [card_erase_of_mem hm]; rw [erase_eq_of_notMem hm]; omega
        omega : 0 < ((D.filter fun d => C.Adj p1 d ∧ C.Adj p2 d).erase d0).card)
      obtain ⟨d2, hd2'⟩ := card_pos.mp (by
        have h := hgap4 p2 hp2P p3 hp3P
        have hle := card_sdiff_add_card_inter (D.filter fun d => C.Adj p2 d ∧ C.Adj p3 d) ({d0, d1} : Finset V)
        have hi : ((D.filter fun d => C.Adj p2 d ∧ C.Adj p3 d) ∩ ({d0, d1} : Finset V)).card ≤ 2 :=
          (card_le_card inter_subset_right).trans (card_le_two)
        omega : 0 < ((D.filter fun d => C.Adj p2 d ∧ C.Adj p3 d) \ ({d0, d1} : Finset V)).card)
      obtain ⟨d3, hd3'⟩ := card_pos.mp (by
        have h := hgap4 p3 hp3P p4 hp4P
        have hle := card_sdiff_add_card_inter (D.filter fun d => C.Adj p3 d ∧ C.Adj p4 d) ({d0, d1, d2} : Finset V)
        have hi : ((D.filter fun d => C.Adj p3 d ∧ C.Adj p4 d) ∩ ({d0, d1, d2} : Finset V)).card ≤ 3 :=
          (card_le_card inter_subset_right).trans (by
            calc ({d0, d1, d2} : Finset V).card ≤ ({d1, d2} : Finset V).card + 1 := card_insert_le _ _
              _ ≤ 2 + 1 := Nat.add_le_add_right card_le_two 1)
        omega : 0 < ((D.filter fun d => C.Adj p3 d ∧ C.Adj p4 d) \ ({d0, d1, d2} : Finset V)).card)
      have hd0D : d0 ∈ D := (mem_filter.mp hd0).1; have hd0A := (mem_filter.mp hd0).2
      have hd10 : d1 ≠ d0 := (mem_erase.mp hd1').1
      have hd1D : d1 ∈ D := (mem_filter.mp (mem_erase.mp hd1').2).1; have hd1A := (mem_filter.mp (mem_erase.mp hd1').2).2
      have hd2D : d2 ∈ D := (mem_filter.mp (mem_sdiff.mp hd2').1).1; have hd2A := (mem_filter.mp (mem_sdiff.mp hd2').1).2
      have hd2_not : d2 ≠ d0 ∧ d2 ≠ d1 := by
        have h := (mem_sdiff.mp hd2').2; simp only [mem_insert, mem_singleton, not_or] at h; exact h
      have hd3D : d3 ∈ D := (mem_filter.mp (mem_sdiff.mp hd3').1).1; have hd3A := (mem_filter.mp (mem_sdiff.mp hd3').1).2
      have hd3_not : d3 ≠ d0 ∧ d3 ≠ d1 ∧ d3 ≠ d2 := by
        have h := (mem_sdiff.mp hd3').2; simp only [mem_insert, mem_singleton, not_or] at h; exact h
      refine bipPath5_of_explicit
        ⟨p0, hp0P⟩ ⟨p1, hp1P⟩ ⟨p2, hp2P⟩ ⟨p3, hp3P⟩ ⟨p4, hp4P⟩
        ⟨y1, mem_insert_self _ _⟩ ⟨d0, mem_insert_of_mem (mem_insert_of_mem hd0D)⟩
        ⟨d1, mem_insert_of_mem (mem_insert_of_mem hd1D)⟩ ⟨d2, mem_insert_of_mem (mem_insert_of_mem hd2D)⟩
        ⟨d3, mem_insert_of_mem (mem_insert_of_mem hd3D)⟩ ⟨y2, mem_insert_of_mem (mem_insert_self _ _)⟩
        ?_ ?_
        ⟨hp01, hd0A.1⟩ ⟨hd0A.2, hd1A.1⟩ ⟨hd1A.2, hd2A.1⟩ ⟨hd2A.2, hd3A.1⟩ ⟨hd3A.2, hp42⟩
      · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, Subtype.mk.injEq, List.nodup_nil, not_false_eq_true, and_true]
        refine ⟨⟨hp10.symm, hp20.symm, hp30.symm, hp40.symm⟩, ⟨hp12, hp13, hp14⟩, ⟨hp23, hp24⟩, hp34⟩
      · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, Subtype.mk.injEq, List.nodup_nil, not_false_eq_true, and_true]
        refine ⟨⟨fun h => h1D (h ▸ hd0D), fun h => h1D (h ▸ hd1D), fun h => h1D (h ▸ hd2D), fun h => h1D (h ▸ hd3D), hy12⟩,
          ⟨hd10.symm, hd2_not.1.symm, hd3_not.1.symm, fun h => h2D (h ▸ hd0D)⟩,
          ⟨hd2_not.2.symm, hd3_not.2.1.symm, fun h => h2D (h ▸ hd1D)⟩,
          ⟨hd3_not.2.2.symm, fun h => h2D (h ▸ hd2D)⟩, fun h => h2D (h ▸ hd3D)⟩

/-- An outside vertex `z ∉ P ∪ H` has degree `≤ 1` into a regular `5 × h` rectangle (`h ≥ 6`). -/
private lemma reg_outside_deg_le_1 {C : SimpleGraph V}
    {P H : Finset V} (hP : P.card = 5) (hH : 6 ≤ H.card) (hD : Disjoint P H)
    (hreg : RegRect C P H) (hnoC : ¬ (cycleGraph 12 ⊑ C))
    {z : V} (hzP : z ∉ P) (hzH : z ∉ H) :
    degIn C H z ≤ 1 := by
  classical
  by_contra hgt
  have hge2 : 2 ≤ (H.filter (C.Adj z)).card := by unfold degIn at hgt; omega
  obtain ⟨y1, hy1, y2, hy2, hy12⟩ := one_lt_card.mp (by omega : 1 < (H.filter (C.Adj z)).card)
  have hy1H : y1 ∈ H := (mem_filter.mp hy1).1; have hzy1 : C.Adj z y1 := (mem_filter.mp hy1).2
  have hy2H : y2 ∈ H := (mem_filter.mp hy2).1; have hzy2 : C.Adj z y2 := (mem_filter.mp hy2).2
  -- Pick a 6-subset `H6 ⊆ H` containing `y1, y2`!
  obtain ⟨H4, hH4sub, hH4c⟩ := exists_subset_card_eq (s := (H.erase y1).erase y2) (n := 4)
    (by rw [card_erase_of_mem (mem_erase.mpr ⟨hy12.symm, hy2H⟩), card_erase_of_mem hy1H]; omega)
  let H6 := insert y1 (insert y2 H4)
  have hy2_not4 : y2 ∉ H4 := fun h => (mem_erase.mp (hH4sub h)).1 rfl
  have hy1_not4 : y1 ∉ H4 := fun h => (mem_erase.mp (erase_subset _ _ (hH4sub h))).1 rfl
  have hH6_sub : H6 ⊆ H := insert_subset hy1H (insert_subset hy2H (hH4sub.trans ((erase_subset _ _).trans (erase_subset _ _))))
  have hH6_card : H6.card = 6 := by
    rw [card_insert_of_notMem (by simp [hy12, hy1_not4]), card_insert_of_notMem hy2_not4, hH4c]
  have hpath : HasBipPath (fun (a : P) (b : H6) => C.Adj a.1 b.1) 5
      ⟨y1, mem_insert_self _ _⟩ ⟨y2, mem_insert_of_mem (mem_insert_self _ _)⟩ := by
    refine bipPath_of_deg_ge_m_and_2 (m := 5) (by decide) hP hH6_card ?_
      (fun y hy => hreg.2 y (hH6_sub hy)) (mem_insert_self _ _) (mem_insert_of_mem (mem_insert_self _ _)) hy12
    intro p hp
    have hmiss : (H6.filter fun y => ¬ C.Adj p y).card ≤ 1 :=
      (card_le_card fun y hy => mem_filter.mpr ⟨hH6_sub (mem_filter.mp hy).1, (mem_filter.mp hy).2⟩).trans (hreg.1 p hp)
    have htot := Finset.card_filter_add_card_filter_not (s := H6) (p := fun y => C.Adj p y)
    omega
  exact hnoC (bipPath5_with_apex_c12 (mem_insert_self _ _) (mem_insert_of_mem (mem_insert_self _ _))
    (hD.mono_right hH6_sub) hzP (fun h => hzH (hH6_sub h)) hpath hzy1 hzy2)

/-- Two-dummy closure on `7 × 7` (`(P ⊕ Fin 2) × H7`): in a regular `5 × h` rectangle (`h ≥ 7`),
    there is at most ONE internal edge of colour `C` inside `H`! -/
private lemma no_two_edges_in_reg7 {C : SimpleGraph V}
    {P H : Finset V} (hP : P.card = 5) (hH : 7 ≤ H.card) (hD : Disjoint P H)
    (hreg : RegRect C P H) (hnoC : ¬ (cycleGraph 12 ⊑ C)) :
    edgeCountIn C H ≤ 1 := by
  classical
  by_contra hgt1
  have hord4 : 4 ≤ orderedEdgesIn C H := by have := two_mul_edgeCountIn C H; omega
  unfold orderedEdgesIn at hord4
  -- Extract two distinct undirected edges `{a1, b1} ≠ {a2, b2}` in `H`.
  obtain ⟨e1, he1⟩ := card_pos.mp (by omega : 0 < ((H ×ˢ H).filter fun p => C.Adj p.1 p.2).card)
  obtain ⟨h1m, hC1⟩ := mem_filter.mp he1
  obtain ⟨ha1, hb1⟩ := mem_product.mp h1m
  have hab1 : e1.1 ≠ e1.2 := hC1.ne
  have hrem_pos : 0 < (((H ×ˢ H).filter fun p => C.Adj p.1 p.2) \ {(e1.1, e1.2), (e1.2, e1.1)}).card := by
    have hle := card_sdiff_add_card_inter ((H ×ˢ H).filter fun p => C.Adj p.1 p.2) {(e1.1, e1.2), (e1.2, e1.1)}
    have hi : (((H ×ˢ H).filter fun p => C.Adj p.1 p.2) ∩ {(e1.1, e1.2), (e1.2, e1.1)}).card ≤ 2 :=
      (card_le_card inter_subset_right).trans card_le_two
    change 4 ≤ ((H ×ˢ H).filter fun p => C.Adj p.1 p.2).card at hord4
    omega
  obtain ⟨e2, he2⟩ := card_pos.mp hrem_pos
  have he2_not : e2 ≠ (e1.1, e1.2) ∧ e2 ≠ (e1.2, e1.1) := by
    have h := (mem_sdiff.mp he2).2; simp only [mem_insert, mem_singleton, not_or] at h; exact h
  obtain ⟨h2m, hC2⟩ := mem_filter.mp (mem_sdiff.mp he2).1
  obtain ⟨ha2, hb2⟩ := mem_product.mp h2m
  have hab2 : e2.1 ≠ e2.2 := hC2.ne
  -- Collect the endpoints `Everts = {e1.1, e1.2, e2.1, e2.2} ⊆ H` (size 3 or 4), extend to `H7 ⊆ H` of size 7.
  let Everts : Finset V := {e1.1, e1.2, e2.1, e2.2}
  have hEsub : Everts ⊆ H := insert_subset ha1 (insert_subset hb1 (insert_subset ha2 (singleton_subset_iff.mpr hb2)))
  have hE_le4 : Everts.card ≤ 4 := by
    calc Everts.card ≤ ({e1.2, e2.1, e2.2} : Finset V).card + 1 := card_insert_le _ _
      _ ≤ ({e2.1, e2.2} : Finset V).card + 1 + 1 := Nat.add_le_add_right (card_insert_le _ _) 1
      _ ≤ 2 + 1 + 1 := Nat.add_le_add_right (Nat.add_le_add_right card_le_two 1) 1
  obtain ⟨Hrest, hHrest_sub, hHrest_c⟩ := exists_subset_card_eq (s := H \ Everts) (n := 7 - Everts.card)
    (by rw [card_sdiff_of_subset hEsub]; omega)
  let H7 := Everts ∪ Hrest
  have hD_ER : Disjoint Everts Hrest := disjoint_sdiff.mono_right hHrest_sub
  have hH7_sub : H7 ⊆ H := union_subset hEsub (hHrest_sub.trans sdiff_subset)
  have hH7_card : H7.card = 7 := by rw [card_union_of_disjoint hD_ER, hHrest_c]; omega
  let a1 : H7 := ⟨e1.1, mem_union_left _ (by simp [Everts])⟩
  let b1 : H7 := ⟨e1.2, mem_union_left _ (by simp [Everts])⟩
  let a2 : H7 := ⟨e2.1, mem_union_left _ (by simp [Everts])⟩
  let b2 : H7 := ⟨e2.2, mem_union_left _ (by simp [Everts])⟩
  -- Define the 2-dummy bipartite relation on `(P ⊕ Fin 2) × H7`.
  let R2 : (P ⊕ Fin 2) → H7 → Prop := fun x y =>
    match x with
    | Sum.inl p => C.Adj p.1 y.1
    | Sum.inr ⟨0, _⟩ => y = a1 ∨ y = b1
    | Sum.inr ⟨1, _⟩ => y = a2 ∨ y = b2
  -- Prove `HasBipCycle R2 7` via maximal closure at `k = 7` (`6 + 2 = 8 > 7`)!
  have hcyc : HasBipCycle R2 7 := by
    by_contra hno
    have hcardL : Fintype.card (P ⊕ Fin 2) = 7 := by rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_fin, hP]
    have hcardR : Fintype.card H7 = 7 := by rw [Fintype.card_coe, hH7_card]
    obtain ⟨K, hRK, hnoK, hcl⟩ := exists_maximal_bip_no_cycle (k := 7) (by decide) hcardL hcardR R2 hno
    have hall : ∀ (p : P) (y : H7), K (Sum.inl p) y := by
      intro p y; by_contra hn
      have hdp : 6 ≤ (univ.filter (K (Sum.inl p))).card := by
        have hmiss : (H7.filter fun z => ¬ C.Adj p.1 z).card ≤ 1 :=
          (card_le_card fun z hz => mem_filter.mpr ⟨hH7_sub (mem_filter.mp hz).1, (mem_filter.mp hz).2⟩).trans (hreg.1 p.1 p.2)
        have htot := Finset.card_filter_add_card_filter_not (s := H7) (p := C.Adj p.1)
        have h6 : 6 ≤ (H7.filter (C.Adj p.1)).card := by omega
        refine h6.trans (card_le_card_of_injOn (fun z => if hz : z ∈ H7 then ⟨z, hz⟩ else a1) ?_ ?_)
        · intro z hz; obtain ⟨hz7, hC⟩ := mem_filter.mp (mem_coe.mp hz)
          rw [mem_coe]; dsimp only; rw [dite_eq_left hz7]; exact mem_filter.mpr ⟨mem_univ _, hRK (Sum.inl p) ⟨z, hz7⟩ hC⟩
        · intro z1 hz1 z2 hz2 hEq; dsimp only at hEq
          rw [dite_eq_left (mem_filter.mp (mem_coe.mp hz1)).1, dite_eq_left (mem_filter.mp (mem_coe.mp hz2)).1] at hEq
          exact congrArg Subtype.val hEq
      have hdy : 2 ≤ (univ.filter fun x : P ⊕ Fin 2 => K x y).card := by
        refine (hreg.2 y.1 (hH7_sub y.2)).trans (card_le_card_of_injOn
          (fun q => if hq : q ∈ P then Sum.inl ⟨q, hq⟩ else Sum.inr 0) ?_ ?_)
        · intro q hq; obtain ⟨hqP, hC⟩ := mem_filter.mp (mem_coe.mp hq)
          rw [mem_coe]; dsimp only; rw [dite_eq_left hqP]; exact mem_filter.mpr ⟨mem_univ _, hRK (Sum.inl ⟨q, hqP⟩) y hC⟩
        · intro q1 hq1 q2 hq2 hEq; dsimp only at hEq
          rw [dite_eq_left (mem_filter.mp (mem_coe.mp hq1)).1, dite_eq_left (mem_filter.mp (mem_coe.mp hq2)).1] at hEq
          exact congrArg Subtype.val (Sum.inl.inj hEq)
      have := hcl (Sum.inl p) y hn; omega
    -- Construct a 7-cycle in `K` directly depending on whether `{a1, b1}` and `{a2, b2}` are disjoint or share a vertex!
    have hK0a : K (Sum.inr 0) a1 := hRK (Sum.inr 0) a1 (Or.inl rfl)
    have hK0b : K (Sum.inr 0) b1 := hRK (Sum.inr 0) b1 (Or.inr rfl)
    have hK1a : K (Sum.inr 1) a2 := hRK (Sum.inr 1) a2 (Or.inl rfl)
    have hK1b : K (Sum.inr 1) b2 := hRK (Sum.inr 1) b2 (Or.inr rfl)
    let eP : Fin 5 ≃ P := (P.equivFinOfCardEq hP).symm
    have hmk_cyc : ∀ (xs : Fin 7 → P ⊕ Fin 2) (ys : Fin 7 → H7),
        Function.Injective xs → Function.Injective ys →
        (∀ i : Fin 7, K (xs i) (ys i) ∧ K (xs ⟨(i.val + 1) % 7, Nat.mod_lt _ (by decide)⟩) (ys i)) →
        False := fun xs ys hxs hys hadj => hnoK ⟨xs, ys, hxs, hys, hadj⟩
    have ha1b1 : a1 ≠ b1 := fun h => hab1 (congrArg Subtype.val h)
    have ha2b2 : a2 ≠ b2 := fun h => hab2 (congrArg Subtype.val h)
    have hpair_ne : ¬ ((a2 = a1 ∧ b2 = b1) ∨ (a2 = b1 ∧ b2 = a1)) := by
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact he2_not.1 (Prod.ext (congrArg Subtype.val h1) (congrArg Subtype.val h2))
      · exact he2_not.2 (Prod.ext (congrArg Subtype.val h1) (congrArg Subtype.val h2))
    -- Helper when two edges share a middle vertex `m`: `u - inr0 - m - inr1 - v`!
    have hshared : ∀ (u m v : H7), u ≠ m → m ≠ v → u ≠ v →
        K (Sum.inr 0) u → K (Sum.inr 0) m → K (Sum.inr 1) m → K (Sum.inr 1) v → False := by
      intro u m v hum hmv huv h0u h0m h1m h1v
      let S4 : Finset H7 := (((univ : Finset H7).erase u).erase m).erase v
      have hS4 : S4.card = 4 := by
        rw [card_erase_of_mem (mem_erase.mpr ⟨hmv.symm, mem_erase.mpr ⟨huv.symm, mem_univ v⟩⟩),
            card_erase_of_mem (mem_erase.mpr ⟨hum.symm, mem_univ m⟩),
            card_erase_of_mem (mem_univ u), card_univ, Fintype.card_coe, hH7_card]
      let eS : Fin 4 ≃ S4 := (S4.equivFinOfCardEq hS4).symm
      let ly : List H7 := [u, m, v, (eS 0).1, (eS 1).1, (eS 2).1, (eS 3).1]
      let lx : List (P ⊕ Fin 2) := [Sum.inl (eP 0), Sum.inr 0, Sum.inr 1, Sum.inl (eP 1), Sum.inl (eP 2), Sum.inl (eP 3), Sum.inl (eP 4)]
      have hnd_x : lx.Nodup := by
        simp only [lx, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, eP.injective.eq_iff, List.nodup_nil, and_true]
        decide
      have hnd_y : ly.Nodup := by
        have hnot : ∀ j : Fin 4, (eS j).1 ≠ v ∧ (eS j).1 ≠ m ∧ (eS j).1 ≠ u := fun j =>
          ⟨(mem_erase.mp (eS j).2).1, (mem_erase.mp (erase_subset _ _ (eS j).2)).1,
            (mem_erase.mp (erase_subset _ _ (erase_subset _ _ (eS j).2))).1⟩
        have hinj : ∀ i j : Fin 4, i ≠ j → (eS i).1 ≠ (eS j).1 := fun i j hij h =>
          hij (eS.injective (Subtype.ext h))
        simp only [ly, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
        exact ⟨⟨hum, huv, (hnot 0).2.2.symm, (hnot 1).2.2.symm, (hnot 2).2.2.symm, (hnot 3).2.2.symm⟩,
          ⟨hmv, (hnot 0).2.1.symm, (hnot 1).2.1.symm, (hnot 2).2.1.symm, (hnot 3).2.1.symm⟩,
          ⟨(hnot 0).1.symm, (hnot 1).1.symm, (hnot 2).1.symm, (hnot 3).1.symm⟩,
          ⟨hinj 0 1 (by decide), hinj 0 2 (by decide), hinj 0 3 (by decide)⟩,
          ⟨hinj 1 2 (by decide), hinj 1 3 (by decide)⟩, hinj 2 3 (by decide)⟩
      refine hmk_cyc (fun i => lx[i.val]'(by simp [lx]))
        (fun i => ly[i.val]'(by simp [ly]))
        (fun a b h => Fin.ext ((List.Nodup.getElem_inj_iff hnd_x).mp h))
        (fun a b h => Fin.ext ((List.Nodup.getElem_inj_iff hnd_y).mp h))
        (fun i => ?_)
      fin_cases i <;> dsimp only [lx, ly]
      · exact ⟨hall _ _, h0u⟩
      · exact ⟨h0m, h1m⟩
      · exact ⟨h1v, hall _ _⟩
      · exact ⟨hall _ _, hall _ _⟩
      · exact ⟨hall _ _, hall _ _⟩
      · exact ⟨hall _ _, hall _ _⟩
      · exact ⟨hall _ _, hall _ _⟩
    by_cases h1 : a2 = a1
    · exact hshared b1 a1 b2 ha1b1.symm (h1 ▸ ha2b2) (fun h => hpair_ne (Or.inl ⟨h1, h.symm⟩)) hK0b hK0a (h1 ▸ hK1a) hK1b
    · by_cases h2 : a2 = b1
      · exact hshared a1 b1 b2 ha1b1 (h2 ▸ ha2b2) (fun h => hpair_ne (Or.inr ⟨h2, h.symm⟩)) hK0a hK0b (h2 ▸ hK1a) hK1b
      · by_cases h3 : b2 = a1
        · exact hshared b1 a1 a2 ha1b1.symm (h3 ▸ ha2b2.symm) (fun h => h2 h.symm) hK0b hK0a (h3 ▸ hK1b) hK1a
        · by_cases h4 : b2 = b1
          · exact hshared a1 b1 a2 ha1b1 (h4 ▸ ha2b2.symm) (fun h => h1 h.symm) hK0a hK0b (h4 ▸ hK1b) hK1a
          · -- All four `a1, b1, a2, b2` are distinct!
            let S3 : Finset H7 := ((((univ : Finset H7).erase a1).erase b1).erase a2).erase b2
            have hS3 : S3.card = 3 := by
              rw [card_erase_of_mem (mem_erase.mpr ⟨ha2b2.symm, mem_erase.mpr ⟨h4, mem_erase.mpr ⟨h3, mem_univ b2⟩⟩⟩),
                  card_erase_of_mem (mem_erase.mpr ⟨h2, mem_erase.mpr ⟨h1, mem_univ a2⟩⟩),
                  card_erase_of_mem (mem_erase.mpr ⟨ha1b1.symm, mem_univ b1⟩),
                  card_erase_of_mem (mem_univ a1), card_univ, Fintype.card_coe, hH7_card]
            let eS : Fin 3 ≃ S3 := (S3.equivFinOfCardEq hS3).symm
            let ly : List H7 := [a1, b1, a2, b2, (eS 0).1, (eS 1).1, (eS 2).1]
            let lx : List (P ⊕ Fin 2) := [Sum.inl (eP 0), Sum.inr 0, Sum.inl (eP 1), Sum.inr 1, Sum.inl (eP 2), Sum.inl (eP 3), Sum.inl (eP 4)]
            have hnd_x : lx.Nodup := by
              simp only [lx, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
                Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, eP.injective.eq_iff, List.nodup_nil, and_true]
              decide
            have hnd_y : ly.Nodup := by
              have hnot : ∀ j : Fin 3, (eS j).1 ≠ b2 ∧ (eS j).1 ≠ a2 ∧ (eS j).1 ≠ b1 ∧ (eS j).1 ≠ a1 := fun j =>
                ⟨(mem_erase.mp (eS j).2).1, (mem_erase.mp (erase_subset _ _ (eS j).2)).1,
                  (mem_erase.mp (erase_subset _ _ (erase_subset _ _ (eS j).2))).1,
                  (mem_erase.mp (erase_subset _ _ (erase_subset _ _ (erase_subset _ _ (eS j).2)))).1⟩
              have hinj : ∀ i j : Fin 3, i ≠ j → (eS i).1 ≠ (eS j).1 := fun i j hij h =>
                hij (eS.injective (Subtype.ext h))
              simp only [ly, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
              exact ⟨⟨ha1b1, Ne.symm h1, Ne.symm h3, (hnot 0).2.2.2.symm, (hnot 1).2.2.2.symm, (hnot 2).2.2.2.symm⟩,
                ⟨Ne.symm h2, Ne.symm h4, (hnot 0).2.2.1.symm, (hnot 1).2.2.1.symm, (hnot 2).2.2.1.symm⟩,
                ⟨ha2b2, (hnot 0).2.1.symm, (hnot 1).2.1.symm, (hnot 2).2.1.symm⟩,
                ⟨(hnot 0).1.symm, (hnot 1).1.symm, (hnot 2).1.symm⟩,
                ⟨hinj 0 1 (by decide), hinj 0 2 (by decide)⟩, hinj 1 2 (by decide)⟩
            refine hmk_cyc (fun i => lx[i.val]'(by simp [lx]))
              (fun i => ly[i.val]'(by simp [ly]))
              (fun a b h => Fin.ext ((List.Nodup.getElem_inj_iff hnd_x).mp h))
              (fun a b h => Fin.ext ((List.Nodup.getElem_inj_iff hnd_y).mp h))
              (fun i => ?_)
            fin_cases i <;> dsimp only [lx, ly]
            · exact ⟨hall _ _, hK0a⟩
            · exact ⟨hK0b, hall _ _⟩
            · exact ⟨hall _ _, hK1a⟩
            · exact ⟨hK1b, hall _ _⟩
            · exact ⟨hall _ _, hall _ _⟩
            · exact ⟨hall _ _, hall _ _⟩
            · exact ⟨hall _ _, hall _ _⟩
  -- Contract the two dummy rows in `hcyc` into the direct edges `a1 - b1` and `a2 - b2`!
  apply hnoC
  obtain ⟨xs, ys, hxs, hys, hadj⟩ := hcyc
  have hcardSum : Fintype.card (P ⊕ Fin 2) = 7 := by rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_fin, hP]
  have hbij : Function.Bijective xs := (Fintype.bijective_iff_injective_and_card xs).mpr ⟨hxs, by rw [Fintype.card_fin, hcardSum]⟩
  have hD7 : Disjoint P H7 := hD.mono_right hH7_sub
  let mkBlk (x : P ⊕ Fin 2) (y : H7) : List V := match x with | Sum.inl p => [p.1, y.1] | Sum.inr _ => [y.1]
  let blk (i : Fin 7) : List V := mkBlk (xs i) (ys i)
  let Cyc : List V := blk 0 ++ blk 1 ++ blk 2 ++ blk 3 ++ blk 4 ++ blk 5 ++ blk 6
  have hmk_ne : ∀ (x : P ⊕ Fin 2) (y : H7), mkBlk x y ≠ [] := fun x y => by cases x <;> simp [mkBlk]
  have hblk_ne : ∀ i : Fin 7, blk i ≠ [] := fun i => hmk_ne (xs i) (ys i)
  have hmk_last : ∀ (x : P ⊕ Fin 2) (y : H7), (mkBlk x y).getLast (hmk_ne x y) = y.1 := fun x y => by cases x <;> rfl
  have hblk_last : ∀ i : Fin 7, (blk i).getLast (hblk_ne i) = (ys i).1 := fun i => hmk_last (xs i) (ys i)
  have hblk_len_sum : ∑ i : Fin 7, (blk i).length = 12 := by
    have hsplit : ∑ i : Fin 7, (blk i).length = ∑ i : Fin 7, (1 + if (xs i).isLeft then 1 else 0) :=
      sum_congr rfl fun i _ => by dsimp only [blk, mkBlk]; cases xs i <;> simp
    rw [hsplit, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one, ← card_filter]
    have hcardL : (univ.filter fun i : Fin 7 => (xs i).isLeft = true).card = 5 := by
      have hbijL : (univ : Finset P).card = (univ.filter fun i : Fin 7 => (xs i).isLeft = true).card :=
        card_bij (fun p _ => Function.surjInv hbij.2 (Sum.inl p))
          (fun p _ => mem_filter.mpr ⟨mem_univ _, by rw [Function.surjInv_eq hbij.2]; rfl⟩)
          (fun _ _ _ _ hEq => Sum.inl.inj (by have h := congrArg xs hEq; rwa [Function.surjInv_eq hbij.2, Function.surjInv_eq hbij.2] at h))
          (fun i hi => by
            cases hx : xs i with
            | inr _ => exfalso; have := (mem_filter.mp hi).2; rw [hx] at this; exact Bool.noConfusion this
            | inl p => exact ⟨p, mem_univ _, hxs (by rw [Function.surjInv_eq hbij.2, hx])⟩)
      rw [← hbijL, card_univ, Fintype.card_coe, hP]
    have hcardL' : (univ.filter fun i : Fin 7 => (xs i).isLeft).card = 5 := hcardL
    omega
  have hCyc_len : Cyc.length = 12 := by
    have hsum' := hblk_len_sum
    rw [show (univ : Finset (Fin 7)) = {0, 1, 2, 3, 4, 5, 6} by decide] at hsum'
    simp only [sum_insert, mem_insert, mem_singleton, Fin.reduceEq, or_self, not_false_eq_true, sum_singleton] at hsum'
    simp only [Cyc, List.length_append]; omega
  have hblk_nd : ∀ i : Fin 7, (blk i).Nodup := fun i => by
    dsimp only [blk, mkBlk]; cases xs i with
    | inr _ => exact List.nodup_singleton _
    | inl p =>
      rw [List.nodup_cons, List.mem_singleton]
      exact ⟨fun h => Finset.disjoint_left.mp hD7 p.2 (h ▸ (ys i).2), List.nodup_singleton _⟩
  have hblk_disj : ∀ i j : Fin 7, i ≠ j → ∀ x ∈ blk i, x ∉ blk j := by
    intro i j hij x hxi hxj; dsimp only [blk, mkBlk] at hxi hxj
    cases hi : xs i with
    | inr _ =>
      rw [hi] at hxi; rw [List.mem_singleton.mp hxi] at hxj
      cases hj : xs j with
      | inr _ => rw [hj] at hxj; exact hij (hys (Subtype.ext (List.mem_singleton.mp hxj)))
      | inl pj =>
        rw [hj] at hxj; simp only [List.mem_cons, List.not_mem_nil, or_false] at hxj
        rcases hxj with h | h
        · exact Finset.disjoint_right.mp hD7 (ys i).2 (h ▸ pj.2)
        · exact hij (hys (Subtype.ext h))
    | inl pi =>
      rw [hi] at hxi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hxi
      cases hj : xs j with
      | inr _ =>
        rw [hj] at hxj; rw [List.mem_singleton.mp hxj] at hxi
        rcases hxi with h | h
        · exact Finset.disjoint_left.mp hD7 pi.2 (h.symm ▸ (ys j).2)
        · exact hij (hys (Subtype.ext h.symm))
      | inl pj =>
        rw [hj] at hxj; simp only [List.mem_cons, List.not_mem_nil, or_false] at hxj
        rcases hxi with rfl | rfl <;> rcases hxj with h | h
        · exact hij (hxs (hi.trans ((congrArg Sum.inl (Subtype.ext h)).trans hj.symm)))
        · exact Finset.disjoint_left.mp hD7 pi.2 (h ▸ (ys j).2)
        · exact Finset.disjoint_right.mp hD7 (ys i).2 (h ▸ pj.2)
        · exact hij (hys (Subtype.ext h))
  have hCyc_nd : Cyc.Nodup := by
    have hstep : ∀ (L : List V) (S : Finset (Fin 7)) (k : Fin 7),
        L.Nodup → (∀ x ∈ L, ∃ i ∈ S, x ∈ blk i) → k ∉ S → (L ++ blk k).Nodup := fun L S k hL hmem hkS =>
      List.nodup_append.mpr ⟨hL, hblk_nd k, fun x hx y hy hEq => by
        obtain ⟨i, hiS, hxi⟩ := hmem x hx
        exact hblk_disj i k (fun h => hkS (h ▸ hiS)) x hxi (hEq ▸ hy)⟩
    have h01 := hstep (blk 0) {0} 1 (hblk_nd 0) (fun x hx => ⟨0, by simp, hx⟩) (by decide)
    have h02 := hstep _ {0, 1} 2 h01 (fun x hx => by rcases List.mem_append.mp hx with h | h; exact ⟨0, by simp, h⟩; exact ⟨1, by simp, h⟩) (by decide)
    have h03 := hstep _ {0, 1, 2} 3 h02 (fun x hx => by
      rcases List.mem_append.mp hx with h | h
      · rcases List.mem_append.mp h with h' | h'; exact ⟨0, by simp, h'⟩; exact ⟨1, by simp, h'⟩
      · exact ⟨2, by simp, h⟩) (by decide)
    have h04 := hstep _ {0, 1, 2, 3} 4 h03 (fun x hx => by
      rcases List.mem_append.mp hx with h | h
      · rcases List.mem_append.mp h with h1 | h1
        · rcases List.mem_append.mp h1 with h2 | h2; exact ⟨0, by simp, h2⟩; exact ⟨1, by simp, h2⟩
        · exact ⟨2, by simp, h1⟩
      · exact ⟨3, by simp, h⟩) (by decide)
    have h05 := hstep _ {0, 1, 2, 3, 4} 5 h04 (fun x hx => by
      rcases List.mem_append.mp hx with h | h
      · rcases List.mem_append.mp h with h1 | h1
        · rcases List.mem_append.mp h1 with h2 | h2
          · rcases List.mem_append.mp h2 with h3 | h3; exact ⟨0, by simp, h3⟩; exact ⟨1, by simp, h3⟩
          · exact ⟨2, by simp, h2⟩
        · exact ⟨3, by simp, h1⟩
      · exact ⟨4, by simp, h⟩) (by decide)
    exact hstep _ {0, 1, 2, 3, 4, 5} 6 h05 (fun x hx => by
      rcases List.mem_append.mp hx with h | h
      · rcases List.mem_append.mp h with h1 | h1
        · rcases List.mem_append.mp h1 with h2 | h2
          · rcases List.mem_append.mp h2 with h3 | h3
            · rcases List.mem_append.mp h3 with h4 | h4; exact ⟨0, by simp, h4⟩; exact ⟨1, by simp, h4⟩
            · exact ⟨2, by simp, h3⟩
          · exact ⟨3, by simp, h2⟩
        · exact ⟨4, by simp, h1⟩
      · exact ⟨5, by simp, h⟩) (by decide)
  have hblk_ch : ∀ i : Fin 7, (blk i).IsChain C.Adj := fun i => by
    dsimp only [blk, mkBlk]
    cases hx : xs i with
    | inr _ => exact List.isChain_singleton _
    | inl p =>
      rw [List.isChain_cons_cons]
      have h1 := (hadj i).1; rw [hx] at h1
      exact ⟨h1, List.isChain_singleton _⟩
  have hmk_head : ∀ (x : P ⊕ Fin 2) (y : H7),
      (mkBlk x y).head (hmk_ne x y) = match x with | Sum.inl p => p.1 | Sum.inr _ => y.1 := fun x y => by
    cases x <;> rfl
  have hblk_join : ∀ i : Fin 7,
      C.Adj ((blk i).getLast (hblk_ne i))
        ((blk ⟨(i.val + 1) % 7, Nat.mod_lt _ (by decide)⟩).head (hblk_ne _)) := by
    intro i; rw [hblk_last i]
    set j : Fin 7 := ⟨(i.val + 1) % 7, Nat.mod_lt _ (by decide)⟩
    have h2 := (hadj i).2
    have h1 := (hadj j).1
    change C.Adj (ys i).1 ((mkBlk (xs j) (ys j)).head (hmk_ne (xs j) (ys j)))
    rw [hmk_head (xs j) (ys j)]
    cases hj : xs j with
    | inl p =>
      rw [hj] at h2; exact h2.symm
    | inr k =>
      rw [hj] at h1 h2
      have hne_y : ys i ≠ ys j := fun h => by
        have hv := congrArg Fin.val (hys h); dsimp only [j] at hv; have := i.isLt; omega
      fin_cases k
      · rcases h2 with h2' | h2' <;> rcases h1 with h1' | h1'
        · exact (hne_y (h2'.trans h1'.symm)).elim
        · rw [h2', h1']; exact hC1
        · rw [h2', h1']; exact hC1.symm
        · exact (hne_y (h2'.trans h1'.symm)).elim
      · rcases h2 with h2' | h2' <;> rcases h1 with h1' | h1'
        · exact (hne_y (h2'.trans h1'.symm)).elim
        · rw [h2', h1']; exact hC2
        · rw [h2', h1']; exact hC2.symm
        · exact (hne_y (h2'.trans h1'.symm)).elim
  have happ_ch : ∀ (L1 L2 : List V) (h1 : L1 ≠ []) (h2 : L2 ≠ []),
      L1.IsChain C.Adj → L2.IsChain C.Adj → C.Adj (L1.getLast h1) (L2.head h2) →
      (L1 ++ L2).IsChain C.Adj := fun L1 L2 h1 h2 hc1 hc2 hj =>
    List.isChain_append.mpr ⟨hc1, hc2, fun x hx y hy => by
      rw [List.getLast?_eq_some_getLast h1] at hx
      rw [List.head?_eq_some_head h2] at hy
      cases hx; cases hy; exact hj⟩
  have hne01 : blk 0 ++ blk 1 ≠ [] := List.append_ne_nil_of_right_ne_nil _ (hblk_ne 1)
  have hne02 : blk 0 ++ blk 1 ++ blk 2 ≠ [] := List.append_ne_nil_of_right_ne_nil _ (hblk_ne 2)
  have hne03 : blk 0 ++ blk 1 ++ blk 2 ++ blk 3 ≠ [] := List.append_ne_nil_of_right_ne_nil _ (hblk_ne 3)
  have hne04 : blk 0 ++ blk 1 ++ blk 2 ++ blk 3 ++ blk 4 ≠ [] := List.append_ne_nil_of_right_ne_nil _ (hblk_ne 4)
  have hne05 : blk 0 ++ blk 1 ++ blk 2 ++ blk 3 ++ blk 4 ++ blk 5 ≠ [] := List.append_ne_nil_of_right_ne_nil _ (hblk_ne 5)
  have hCyc_ch : Cyc.IsChain C.Adj := by
    have c1 := happ_ch (blk 0) (blk 1) (hblk_ne 0) (hblk_ne 1) (hblk_ch 0) (hblk_ch 1) (hblk_join 0)
    have c2 := happ_ch _ (blk 2) hne01 (hblk_ne 2) c1 (hblk_ch 2) (by rw [List.getLast_append_of_ne_nil _ (hblk_ne 1)]; exact hblk_join 1)
    have c3 := happ_ch _ (blk 3) hne02 (hblk_ne 3) c2 (hblk_ch 3) (by rw [List.getLast_append_of_ne_nil _ (hblk_ne 2)]; exact hblk_join 2)
    have c4 := happ_ch _ (blk 4) hne03 (hblk_ne 4) c3 (hblk_ch 4) (by rw [List.getLast_append_of_ne_nil _ (hblk_ne 3)]; exact hblk_join 3)
    have c5 := happ_ch _ (blk 5) hne04 (hblk_ne 5) c4 (hblk_ch 5) (by rw [List.getLast_append_of_ne_nil _ (hblk_ne 4)]; exact hblk_join 4)
    exact happ_ch _ (blk 6) hne05 (hblk_ne 6) c5 (hblk_ch 6) (by rw [List.getLast_append_of_ne_nil _ (hblk_ne 5)]; exact hblk_join 5)
  have hCyc_wrap : C.Adj (Cyc.getLast (by intro h; rw [h] at hCyc_len; simp at hCyc_len))
      (Cyc.head (by intro h; rw [h] at hCyc_len; simp at hCyc_len)) := by
    have hL : Cyc.getLast (by intro h; rw [h] at hCyc_len; simp at hCyc_len) = (blk 6).getLast (hblk_ne 6) :=
      List.getLast_append_of_ne_nil _ (hblk_ne 6)
    have hH' : Cyc.head (by intro h; rw [h] at hCyc_len; simp at hCyc_len) = (blk 0).head (hblk_ne 0) := by
      dsimp only [Cyc]
      rw [List.head_append_of_ne_nil hne05, List.head_append_of_ne_nil hne04,
          List.head_append_of_ne_nil hne03, List.head_append_of_ne_nil hne02,
          List.head_append_of_ne_nil hne01, List.head_append_of_ne_nil (hblk_ne 0)]
    rw [hL, hH']; exact hblk_join 6
  exact cycle12_of_list Cyc hCyc_len hCyc_nd hCyc_ch hCyc_wrap

/-- Unified `H`-side property covering regular `h ≥ 6`, `h = 5` with `≤ 1` total miss,
    and `h = 5` with 4 full rows and 5th row seeing `≥ 2`. -/
private def GoodHRect (C : SimpleGraph V) (P H : Finset V) : Prop :=
  (6 ≤ H.card ∧ RegRect C P H) ∨
  (H.card = 5 ∧ ((P ×ˢ H).filter fun e : V × V => ¬ C.Adj e.1 e.2).card ≤ 1) ∨
  (H.card = 5 ∧ ∃ p0 ∈ P, (∀ p ∈ P, p ≠ p0 → ∀ h ∈ H, C.Adj p h) ∧ 2 ≤ (H.filter (C.Adj p0)).card)

/-- Build a 6-edge alternating path `p1 - h0 - p3 - h1 - p4 - h2 - p2` inside `P × H`
    between ANY two distinct `p1 ≠ p2 ∈ P` under `GoodHRect C P H`. -/
private lemma row_path_6_in_H {C : SimpleGraph V} {P H : Finset V}
    (hP : P.card = 5) (hgood : GoodHRect C P H)
    {p1 p2 : V} (hp1 : p1 ∈ P) (hp2 : p2 ∈ P) (hp12 : p1 ≠ p2) :
    ∃ p3 p4 h0 h1 h2 : V,
      p3 ∈ P ∧ p4 ∈ P ∧ ([p1, p3, p4, p2] : List V).Nodup ∧
      h0 ∈ H ∧ h1 ∈ H ∧ h2 ∈ H ∧ ([h0, h1, h2] : List V).Nodup ∧
      C.Adj p1 h0 ∧ C.Adj p3 h0 ∧ C.Adj p3 h1 ∧ C.Adj p4 h1 ∧ C.Adj p4 h2 ∧ C.Adj p2 h2 := by
  classical
  have hP3 : ((P.erase p1).erase p2).card = 3 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hp12.symm, hp2⟩), card_erase_of_mem hp1, hP]
  obtain ⟨p3, hp3', p4, hp4', hp34⟩ := one_lt_card.mp (by omega : 1 < ((P.erase p1).erase p2).card)
  have hp3P : p3 ∈ P := erase_subset _ _ (erase_subset _ _ hp3')
  have hp4P : p4 ∈ P := erase_subset _ _ (erase_subset _ _ hp4')
  have hp32 : p3 ≠ p2 := (mem_erase.mp hp3').1; have hp31 : p3 ≠ p1 := (mem_erase.mp (erase_subset _ _ hp3')).1
  have hp42 : p4 ≠ p2 := (mem_erase.mp hp4').1; have hp41 : p4 ≠ p1 := (mem_erase.mp (erase_subset _ _ hp4')).1
  have hndP : ([p1, p3, p4, p2] : List V).Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
    exact ⟨⟨hp31.symm, hp41.symm, hp12⟩, ⟨hp34, hp32⟩, hp42⟩
  -- Helper when every pair of rows in `P` shares `≥ 4` labels in `H`.
  have hgreedy : (∀ a ∈ P, ∀ b ∈ P, 3 ≤ (H.filter fun h => C.Adj a h ∧ C.Adj b h).card) →
      ∃ h0 h1 h2 : V, h0 ∈ H ∧ h1 ∈ H ∧ h2 ∈ H ∧ ([h0, h1, h2] : List V).Nodup ∧
        C.Adj p1 h0 ∧ C.Adj p3 h0 ∧ C.Adj p3 h1 ∧ C.Adj p4 h1 ∧ C.Adj p4 h2 ∧ C.Adj p2 h2 := by
    intro hgap
    obtain ⟨h0, hh0⟩ := card_pos.mp (by have := hgap p1 hp1 p3 hp3P; omega : 0 < (H.filter fun h => C.Adj p1 h ∧ C.Adj p3 h).card)
    obtain ⟨h1, hh1⟩ := card_pos.mp (by
      have h := hgap p3 hp3P p4 hp4P
      have hle := card_sdiff_add_card_inter (H.filter fun h => C.Adj p3 h ∧ C.Adj p4 h) ({h0} : Finset V)
      have hi : ((H.filter fun h => C.Adj p3 h ∧ C.Adj p4 h) ∩ ({h0} : Finset V)).card ≤ 1 :=
        (card_le_card inter_subset_right).trans (by simp)
      omega : 0 < ((H.filter fun h => C.Adj p3 h ∧ C.Adj p4 h) \ ({h0} : Finset V)).card)
    obtain ⟨h2, hh2⟩ := card_pos.mp (by
      have h := hgap p4 hp4P p2 hp2
      have hle := card_sdiff_add_card_inter (H.filter fun h => C.Adj p4 h ∧ C.Adj p2 h) ({h0, h1} : Finset V)
      have hi : ((H.filter fun h => C.Adj p4 h ∧ C.Adj p2 h) ∩ ({h0, h1} : Finset V)).card ≤ 2 :=
        (card_le_card inter_subset_right).trans card_le_two
      omega : 0 < ((H.filter fun h => C.Adj p4 h ∧ C.Adj p2 h) \ ({h0, h1} : Finset V)).card)
    have h10 : h1 ≠ h0 := by have := (mem_sdiff.mp hh1).2; simp only [mem_singleton] at this; exact this
    have h2_not : h2 ≠ h0 ∧ h2 ≠ h1 := by have := (mem_sdiff.mp hh2).2; simp only [mem_insert, mem_singleton, not_or] at this; exact this
    exact ⟨h0, h1, h2, (mem_filter.mp hh0).1, (mem_filter.mp (mem_sdiff.mp hh1).1).1,
      (mem_filter.mp (mem_sdiff.mp hh2).1).1,
      by simp [h10.symm, h2_not.1.symm, h2_not.2.symm],
      (mem_filter.mp hh0).2.1, (mem_filter.mp hh0).2.2,
      (mem_filter.mp (mem_sdiff.mp hh1).1).2.1, (mem_filter.mp (mem_sdiff.mp hh1).1).2.2,
      (mem_filter.mp (mem_sdiff.mp hh2).1).2.1, (mem_filter.mp (mem_sdiff.mp hh2).1).2.2⟩
  rcases hgood with ⟨hH6, hreg⟩ | ⟨hH5, hmiss1⟩ | ⟨hH5, pdef, hpdefP, hfull, hpdef_deg⟩
  · obtain ⟨h0, h1, h2, hh⟩ := hgreedy (fun a ha b hb => by
      have htot := Finset.card_filter_add_card_filter_not (s := H) (p := fun h => C.Adj a h ∧ C.Adj b h)
      have hsub : H.filter (fun h => ¬ (C.Adj a h ∧ C.Adj b h)) ⊆
          H.filter (fun h => ¬ C.Adj a h) ∪ H.filter (fun h => ¬ C.Adj b h) := by
        intro h hh; obtain ⟨hhH, hn⟩ := mem_filter.mp hh
        by_cases hA : C.Adj a h
        · exact mem_union_right _ (mem_filter.mpr ⟨hhH, fun hB => hn ⟨hA, hB⟩⟩)
        · exact mem_union_left _ (mem_filter.mpr ⟨hhH, hA⟩)
      have := (card_le_card hsub).trans (card_union_le _ _)
      have := hreg.1 a ha; have := hreg.1 b hb; omega)
    exact ⟨p3, p4, h0, h1, h2, hp3P, hp4P, hndP, hh⟩
  · obtain ⟨h0, h1, h2, hh⟩ := hgreedy (fun a ha b hb => by
      have htot := Finset.card_filter_add_card_filter_not (s := H) (p := fun h => C.Adj a h ∧ C.Adj b h)
      have hle : (H.filter fun h => ¬ (C.Adj a h ∧ C.Adj b h)).card ≤
          ((P ×ˢ H).filter fun e => ¬ C.Adj e.1 e.2).card := by
        refine card_le_card_of_injOn (fun h => if C.Adj a h then (b, h) else (a, h)) ?_ ?_
        · intro h hh; obtain ⟨hhH, hn⟩ := mem_filter.mp (mem_coe.mp hh)
          rw [mem_coe]; dsimp only
          by_cases hA : C.Adj a h
          · rw [ite_eq_left hA]; exact mem_filter.mpr ⟨mem_product.mpr ⟨hb, hhH⟩, fun hB => hn ⟨hA, hB⟩⟩
          · rw [ite_eq_right hA]; exact mem_filter.mpr ⟨mem_product.mpr ⟨ha, hhH⟩, hA⟩
        · intro x1 _ x2 _ hEq; dsimp only at hEq
          have h2 := congrArg Prod.snd hEq; split_ifs at h2 <;> exact h2
      omega)
    exact ⟨p3, p4, h0, h1, h2, hp3P, hp4P, hndP, hh⟩
  · -- Pick 2 distinct red neighbours `ha, hb ∈ H` of `pdef` (seen by ALL of `P`!), plus any 3rd `hc ∈ H`!
    obtain ⟨ha, hha, hb, hhb, hhab⟩ := one_lt_card.mp (by omega : 1 < (H.filter (C.Adj pdef)).card)
    have hhaH : ha ∈ H := (mem_filter.mp hha).1; have hda : C.Adj pdef ha := (mem_filter.mp hha).2
    have hhbH : hb ∈ H := (mem_filter.mp hhb).1; have hdb : C.Adj pdef hb := (mem_filter.mp hhb).2
    have hall_a : ∀ p ∈ P, C.Adj p ha := fun p hp => by by_cases h : p = pdef; exact h ▸ hda; exact hfull p hp h ha hhaH
    have hall_b : ∀ p ∈ P, C.Adj p hb := fun p hp => by by_cases h : p = pdef; exact h ▸ hdb; exact hfull p hp h hb hhbH
    obtain ⟨hc, hhc⟩ := card_pos.mp (by rw [card_erase_of_mem (mem_erase.mpr ⟨hhab.symm, hhbH⟩), card_erase_of_mem hhaH, hH5]; omega : 0 < ((H.erase ha).erase hb).card)
    have hhcH : hc ∈ H := erase_subset _ _ (erase_subset _ _ hhc)
    have hcb : hc ≠ hb := (mem_erase.mp hhc).1; have hca : hc ≠ ha := (mem_erase.mp (erase_subset _ _ hhc)).1
    -- Choose 2 rows `q3, q4 ∈ (P.erase p1).erase p2` so `pdef` is NOT in at least one of the 3 gaps!
    -- Even better: `pdef` touches at most 2 of the 3 gaps `(p1, p3), (p3, p4), (p4, p2)`!
    -- Put `ha, hb` on the gaps touching `pdef` and `hc` on the third gap!
    by_cases h1d : p1 = pdef ∨ p3 = pdef
    · -- `(p4, p2)` does NOT contain `pdef`, so put `hc` at `h2`, `ha` at `h0`, `hb` at `h1`!
      have h4nd : p4 ≠ pdef := by rcases h1d with rfl | rfl; exact hp41; exact hp34.symm
      have h2nd : p2 ≠ pdef := by rcases h1d with rfl | rfl; exact hp12.symm; exact hp32.symm
      exact ⟨p3, p4, ha, hb, hc, hp3P, hp4P, hndP, hhaH, hhbH, hhcH, by simp [hhab, hca.symm, hcb.symm],
        hall_a p1 hp1, hall_a p3 hp3P, hall_b p3 hp3P, hall_b p4 hp4P, hfull p4 hp4P h4nd hc hhcH, hfull p2 hp2 h2nd hc hhcH⟩
    · -- `(p1, p3)` does NOT contain `pdef`, so put `hc` at `h0`, `ha` at `h1`, `hb` at `h2`!
      push Not at h1d
      exact ⟨p3, p4, hc, ha, hb, hp3P, hp4P, hndP, hhcH, hhaH, hhbH, by simp [hca, hcb, hhab],
        hfull p1 hp1 h1d.1 hc hhcH, hfull p3 hp3P h1d.2 hc hhcH, hall_a p3 hp3P, hall_a p4 hp4P, hall_b p4 hp4P, hall_b p2 hp2⟩

/-- Build a 5-edge alternating path `p0 - h1 - p1 - h2 - p2 - hstar` inside `P × H`
    from `p0 ∈ P` to `hstar ∈ H` under `GoodHRect C P H`. -/
private lemma row_to_label_path_5_in_H {C : SimpleGraph V} {P H : Finset V}
    (hP : P.card = 5) (hgood : GoodHRect C P H)
    {p0 hstar : V} (hp0 : p0 ∈ P) (hhstar : hstar ∈ H) :
    ∃ p1 p2 h1 h2 : V,
      p1 ∈ P ∧ p2 ∈ P ∧ ([p0, p1, p2] : List V).Nodup ∧
      h1 ∈ H ∧ h2 ∈ H ∧ ([h1, h2, hstar] : List V).Nodup ∧
      C.Adj p0 h1 ∧ C.Adj p1 h1 ∧ C.Adj p1 h2 ∧ C.Adj p2 h2 ∧ C.Adj p2 hstar := by
  classical
  rcases hgood with ⟨hH6, hreg⟩ | ⟨hH5, hmiss1⟩ | ⟨hH5, pdef, hpdefP, hfull, hpdef_deg⟩
  · -- Regular `h ≥ 6`: pick `p2 ∈ P.erase p0` seeing `hstar`, `p1 ∈ (P.erase p0).erase p2`, greedy in `H.erase hstar`.
    have hp2_pos : 0 < ((P.filter fun p => C.Adj p hstar).erase p0).card := by
      have h2 := hreg.2 hstar hhstar
      by_cases hm : p0 ∈ P.filter fun p => C.Adj p hstar
      · rw [card_erase_of_mem hm]; omega
      · rw [erase_eq_of_notMem hm]; omega
    obtain ⟨p2, hp2⟩ := card_pos.mp hp2_pos
    have hp20 : p2 ≠ p0 := (mem_erase.mp hp2).1
    have hp2P : p2 ∈ P := (mem_filter.mp (mem_erase.mp hp2).2).1
    have hp2h : C.Adj p2 hstar := (mem_filter.mp (mem_erase.mp hp2).2).2
    obtain ⟨p1, hp1⟩ := card_pos.mp (by rw [card_erase_of_mem (mem_erase.mpr ⟨hp20, hp2P⟩), card_erase_of_mem hp0, hP]; omega : 0 < ((P.erase p0).erase p2).card)
    have hp12 : p1 ≠ p2 := (mem_erase.mp hp1).1
    have hp10 : p1 ≠ p0 := (mem_erase.mp (erase_subset _ _ hp1)).1
    have hp1P : p1 ∈ P := erase_subset _ _ (erase_subset _ _ hp1)
    have hgap3 : ∀ a ∈ P, ∀ b ∈ P, 3 ≤ ((H.erase hstar).filter fun h => C.Adj a h ∧ C.Adj b h).card := fun a ha b hb => by
      have htot := Finset.card_filter_add_card_filter_not (s := H.erase hstar) (p := fun h => C.Adj a h ∧ C.Adj b h)
      have hsub : (H.erase hstar).filter (fun h => ¬ (C.Adj a h ∧ C.Adj b h)) ⊆
          H.filter (fun h => ¬ C.Adj a h) ∪ H.filter (fun h => ¬ C.Adj b h) := by
        intro h hh; obtain ⟨hh', hn⟩ := mem_filter.mp hh; have hhH := erase_subset _ _ hh'
        by_cases hA : C.Adj a h
        · exact mem_union_right _ (mem_filter.mpr ⟨hhH, fun hB => hn ⟨hA, hB⟩⟩)
        · exact mem_union_left _ (mem_filter.mpr ⟨hhH, hA⟩)
      have := (card_le_card hsub).trans (card_union_le _ _)
      have := card_erase_of_mem hhstar
      have := hreg.1 a ha; have := hreg.1 b hb; omega
    obtain ⟨h1, hh1⟩ := card_pos.mp (by have := hgap3 p0 hp0 p1 hp1P; omega : 0 < ((H.erase hstar).filter fun h => C.Adj p0 h ∧ C.Adj p1 h).card)
    obtain ⟨h2, hh2⟩ := card_pos.mp (by
      have h := hgap3 p1 hp1P p2 hp2P
      have hle := card_sdiff_add_card_inter ((H.erase hstar).filter fun h => C.Adj p1 h ∧ C.Adj p2 h) ({h1} : Finset V)
      have hi : (((H.erase hstar).filter fun h => C.Adj p1 h ∧ C.Adj p2 h) ∩ ({h1} : Finset V)).card ≤ 1 :=
        (card_le_card inter_subset_right).trans (by simp)
      omega : 0 < (((H.erase hstar).filter fun h => C.Adj p1 h ∧ C.Adj p2 h) \ ({h1} : Finset V)).card)
    have hh1s : h1 ≠ hstar := (mem_erase.mp (mem_filter.mp hh1).1).1
    have hh1H : h1 ∈ H := erase_subset _ _ (mem_filter.mp hh1).1
    have hh2s : h2 ≠ hstar := (mem_erase.mp (mem_filter.mp (mem_sdiff.mp hh2).1).1).1
    have hh2H : h2 ∈ H := erase_subset _ _ (mem_filter.mp (mem_sdiff.mp hh2).1).1
    have hh21 : h2 ≠ h1 := by have := (mem_sdiff.mp hh2).2; simp only [mem_singleton] at this; exact this
    exact ⟨p1, p2, h1, h2, hp1P, hp2P, by simp [hp10.symm, hp20.symm, hp12], hh1H, hh2H, by simp [hh21.symm, hh1s, hh2s],
      (mem_filter.mp hh1).2.1, (mem_filter.mp hh1).2.2,
      (mem_filter.mp (mem_sdiff.mp hh2).1).2.1, (mem_filter.mp (mem_sdiff.mp hh2).1).2.2, hp2h⟩
  · -- `h = 5`, `≤ 1` total miss: `hstar` sees `≥ 4` of `P`, each gap in `H.erase hstar` has `≥ 3` choices!
    have hdeg_hs : 4 ≤ (P.filter fun p => C.Adj p hstar).card := by
      have htot := Finset.card_filter_add_card_filter_not (s := P) (p := fun p => C.Adj p hstar)
      have hle : (P.filter fun p => ¬ C.Adj p hstar).card ≤ ((P ×ˢ H).filter fun e => ¬ C.Adj e.1 e.2).card :=
        card_le_card_of_injOn (fun p => (p, hstar))
          (fun p hp => mem_coe.mpr (mem_filter.mpr ⟨mem_product.mpr ⟨(mem_filter.mp (mem_coe.mp hp)).1, hhstar⟩, (mem_filter.mp (mem_coe.mp hp)).2⟩))
          (fun _ _ _ _ h => (Prod.mk.inj h).1)
      omega
    have hp2_pos : 0 < ((P.filter fun p => C.Adj p hstar).erase p0).card := by
      by_cases hm : p0 ∈ P.filter fun p => C.Adj p hstar
      · rw [card_erase_of_mem hm]; omega
      · rw [erase_eq_of_notMem hm]; omega
    obtain ⟨p2, hp2⟩ := card_pos.mp hp2_pos
    have hp20 : p2 ≠ p0 := (mem_erase.mp hp2).1
    have hp2P : p2 ∈ P := (mem_filter.mp (mem_erase.mp hp2).2).1
    have hp2h : C.Adj p2 hstar := (mem_filter.mp (mem_erase.mp hp2).2).2
    obtain ⟨p1, hp1⟩ := card_pos.mp (by rw [card_erase_of_mem (mem_erase.mpr ⟨hp20, hp2P⟩), card_erase_of_mem hp0, hP]; omega : 0 < ((P.erase p0).erase p2).card)
    have hp12 : p1 ≠ p2 := (mem_erase.mp hp1).1
    have hp10 : p1 ≠ p0 := (mem_erase.mp (erase_subset _ _ hp1)).1
    have hp1P : p1 ∈ P := erase_subset _ _ (erase_subset _ _ hp1)
    have hgap3 : ∀ a ∈ P, ∀ b ∈ P, 3 ≤ ((H.erase hstar).filter fun h => C.Adj a h ∧ C.Adj b h).card := fun a ha b hb => by
      have htot := Finset.card_filter_add_card_filter_not (s := H.erase hstar) (p := fun h => C.Adj a h ∧ C.Adj b h)
      have hle : ((H.erase hstar).filter fun h => ¬ (C.Adj a h ∧ C.Adj b h)).card ≤
          ((P ×ˢ H).filter fun e => ¬ C.Adj e.1 e.2).card := by
        refine card_le_card_of_injOn (fun h => if C.Adj a h then (b, h) else (a, h)) ?_ ?_
        · intro h hh; obtain ⟨hh', hn⟩ := mem_filter.mp (mem_coe.mp hh); have hhH := erase_subset _ _ hh'
          rw [mem_coe]; dsimp only
          by_cases hA : C.Adj a h
          · rw [ite_eq_left hA]; exact mem_filter.mpr ⟨mem_product.mpr ⟨hb, hhH⟩, fun hB => hn ⟨hA, hB⟩⟩
          · rw [ite_eq_right hA]; exact mem_filter.mpr ⟨mem_product.mpr ⟨ha, hhH⟩, hA⟩
        · intro x1 _ x2 _ hEq; dsimp only at hEq
          have h2 := congrArg Prod.snd hEq; split_ifs at h2 <;> exact h2
      have := card_erase_of_mem hhstar; omega
    obtain ⟨h1, hh1⟩ := card_pos.mp (by have := hgap3 p0 hp0 p1 hp1P; omega : 0 < ((H.erase hstar).filter fun h => C.Adj p0 h ∧ C.Adj p1 h).card)
    obtain ⟨h2, hh2⟩ := card_pos.mp (by
      have h := hgap3 p1 hp1P p2 hp2P
      have hle := card_sdiff_add_card_inter ((H.erase hstar).filter fun h => C.Adj p1 h ∧ C.Adj p2 h) ({h1} : Finset V)
      have hi : (((H.erase hstar).filter fun h => C.Adj p1 h ∧ C.Adj p2 h) ∩ ({h1} : Finset V)).card ≤ 1 :=
        (card_le_card inter_subset_right).trans (by simp)
      omega : 0 < (((H.erase hstar).filter fun h => C.Adj p1 h ∧ C.Adj p2 h) \ ({h1} : Finset V)).card)
    have hh1s : h1 ≠ hstar := (mem_erase.mp (mem_filter.mp hh1).1).1
    have hh1H : h1 ∈ H := erase_subset _ _ (mem_filter.mp hh1).1
    have hh2s : h2 ≠ hstar := (mem_erase.mp (mem_filter.mp (mem_sdiff.mp hh2).1).1).1
    have hh2H : h2 ∈ H := erase_subset _ _ (mem_filter.mp (mem_sdiff.mp hh2).1).1
    have hh21 : h2 ≠ h1 := by have := (mem_sdiff.mp hh2).2; simp only [mem_singleton] at this; exact this
    exact ⟨p1, p2, h1, h2, hp1P, hp2P, by simp [hp10.symm, hp20.symm, hp12], hh1H, hh2H, by simp [hh21.symm, hh1s, hh2s],
      (mem_filter.mp hh1).2.1, (mem_filter.mp hh1).2.2,
      (mem_filter.mp (mem_sdiff.mp hh2).1).2.1, (mem_filter.mp (mem_sdiff.mp hh2).1).2.2, hp2h⟩
  · -- `h = 5`, 4 full rows `P.erase pdef` + `pdef` sees `≥ 2` of `H`: choose BOTH `p1, p2` full!
    have hfull_rem : 3 ≤ ((P.erase pdef).erase p0).card := by
      have h4 : (P.erase pdef).card = 4 := by rw [card_erase_of_mem hpdefP, hP]
      by_cases hm : p0 ∈ P.erase pdef
      · rw [card_erase_of_mem hm, h4]
      · rw [erase_eq_of_notMem hm, h4]; omega
    obtain ⟨p1, hp1, p2, hp2, hp12⟩ := one_lt_card.mp (by omega : 1 < ((P.erase pdef).erase p0).card)
    have hp10 : p1 ≠ p0 := (mem_erase.mp hp1).1
    have hp1d : p1 ≠ pdef := (mem_erase.mp (erase_subset _ _ hp1)).1
    have hp1P : p1 ∈ P := erase_subset _ _ (erase_subset _ _ hp1)
    have hp20 : p2 ≠ p0 := (mem_erase.mp hp2).1
    have hp2d : p2 ≠ pdef := (mem_erase.mp (erase_subset _ _ hp2)).1
    have hp2P : p2 ∈ P := erase_subset _ _ (erase_subset _ _ hp2)
    -- `p0` sees `≥ 2` of `H` (either `p0 = pdef` or `p0` is full!), so `p0` sees some `h1 ∈ H.erase hstar`!
    have hp0_deg2 : 2 ≤ (H.filter (C.Adj p0)).card := by
      by_cases h : p0 = pdef
      · exact h ▸ hpdef_deg
      · rw [filter_true_of_mem (fun z hz => hfull p0 hp0 h z hz), hH5]; omega
    have hh1_pos : 0 < ((H.filter (C.Adj p0)).erase hstar).card := by
      by_cases hm : hstar ∈ H.filter (C.Adj p0)
      · rw [card_erase_of_mem hm]; omega
      · rw [erase_eq_of_notMem hm]; omega
    obtain ⟨h1, hh1⟩ := card_pos.mp hh1_pos
    have hh1s : h1 ≠ hstar := (mem_erase.mp hh1).1
    have hh1H : h1 ∈ H := (mem_filter.mp (mem_erase.mp hh1).2).1
    have hp0h1 : C.Adj p0 h1 := (mem_filter.mp (mem_erase.mp hh1).2).2
    obtain ⟨h2, hh2⟩ := card_pos.mp (by rw [card_erase_of_mem (mem_erase.mpr ⟨hh1s, hh1H⟩), card_erase_of_mem hhstar, hH5]; omega : 0 < ((H.erase hstar).erase h1).card)
    have hh21 : h2 ≠ h1 := (mem_erase.mp hh2).1
    have hh2s : h2 ≠ hstar := (mem_erase.mp (erase_subset _ _ hh2)).1
    have hh2H : h2 ∈ H := erase_subset _ _ (erase_subset _ _ hh2)
    exact ⟨p1, p2, h1, h2, hp1P, hp2P, by simp [hp10.symm, hp20.symm, hp12], hh1H, hh2H, by simp [hh21.symm, hh1s, hh2s],
      hp0h1, hfull p1 hp1P hp1d h1 hh1H, hfull p1 hp1P hp1d h2 hh2H, hfull p2 hp2P hp2d h2 hh2H, hfull p2 hp2P hp2d hstar hhstar⟩

/-- Build a 4-edge alternating path `q1 - l1 - q3 - l2 - q2` in `Q × L` between two distinct
    non-weak rows `q1 ≠ q2 ∈ Q` (each seeing `≥ 2` of `L` in `C`, each `l ∈ L` missing `≤ 1` row of `Q`). -/
private lemma row_path_4_in_L {C : SimpleGraph V} {Q L : Finset V}
    (hQ : Q.card = 5)
    (hLmiss : ∀ l ∈ L, (Q.filter fun q => ¬ C.Adj q l).card ≤ 1)
    {q1 q2 : V} (hq1 : q1 ∈ Q) (hq2 : q2 ∈ Q) (hq12 : q1 ≠ q2)
    (hd1 : 2 ≤ (L.filter (C.Adj q1)).card) (hd2 : 2 ≤ (L.filter (C.Adj q2)).card) :
    ∃ q3 l1 l2 : V, q3 ∈ Q ∧ ([q1, q3, q2] : List V).Nodup ∧
      l1 ∈ L ∧ l2 ∈ L ∧ l1 ≠ l2 ∧
      C.Adj q1 l1 ∧ C.Adj q3 l1 ∧ C.Adj q3 l2 ∧ C.Adj q2 l2 := by
  classical
  obtain ⟨l1, hl1⟩ := card_pos.mp (by omega : 0 < (L.filter (C.Adj q1)).card)
  have hl1L : l1 ∈ L := (mem_filter.mp hl1).1; have hq1l1 : C.Adj q1 l1 := (mem_filter.mp hl1).2
  have hl2_pos : 0 < ((L.filter (C.Adj q2)).erase l1).card := by
    by_cases hm : l1 ∈ L.filter (C.Adj q2)
    · rw [card_erase_of_mem hm]; omega
    · rw [erase_eq_of_notMem hm]; omega
  obtain ⟨l2, hl2⟩ := card_pos.mp hl2_pos
  have hl21 : l2 ≠ l1 := (mem_erase.mp hl2).1
  have hl2L : l2 ∈ L := (mem_filter.mp (mem_erase.mp hl2).2).1
  have hq2l2 : C.Adj q2 l2 := (mem_filter.mp (mem_erase.mp hl2).2).2
  let Q3 := (Q.erase q1).erase q2
  have hQ3 : Q3.card = 3 := by rw [card_erase_of_mem (mem_erase.mpr ⟨hq12.symm, hq2⟩), card_erase_of_mem hq1, hQ]
  have hq3_pos : 0 < (Q3.filter fun q => C.Adj q l1 ∧ C.Adj q l2).card := by
    have htot := Finset.card_filter_add_card_filter_not (s := Q3) (p := fun q => C.Adj q l1 ∧ C.Adj q l2)
    have hsub : Q3.filter (fun q => ¬ (C.Adj q l1 ∧ C.Adj q l2)) ⊆
        Q.filter (fun q => ¬ C.Adj q l1) ∪ Q.filter (fun q => ¬ C.Adj q l2) := by
      intro q hq; obtain ⟨hq3, hn⟩ := mem_filter.mp hq
      have hqQ : q ∈ Q := erase_subset _ _ (erase_subset _ _ hq3)
      by_cases h1 : C.Adj q l1
      · exact mem_union_right _ (mem_filter.mpr ⟨hqQ, fun h2 => hn ⟨h1, h2⟩⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨hqQ, h1⟩)
    have := (card_le_card hsub).trans (card_union_le _ _)
    have := hLmiss l1 hl1L; have := hLmiss l2 hl2L; omega
  obtain ⟨q3, hq3⟩ := card_pos.mp hq3_pos
  have hq3' := (mem_filter.mp hq3).1
  have hq3Q : q3 ∈ Q := erase_subset _ _ (erase_subset _ _ hq3')
  have hq32 : q3 ≠ q2 := (mem_erase.mp hq3').1
  have hq31 : q3 ≠ q1 := (mem_erase.mp (erase_subset _ _ hq3')).1
  exact ⟨q3, l1, l2, hq3Q, by simp [hq31.symm, hq12, hq32], hl1L, hl2L, hl21.symm,
    hq1l1, (mem_filter.mp hq3).2.1, (mem_filter.mp hq3).2.2, hq2l2⟩

/-- Build a 5-edge alternating path `q0 - l1 - q1 - l2 - q2 - lstar` in `Q × L` from a non-weak
    `q0 ∈ Q` to `lstar ∈ L` (assuming `|Q| = 5`, `|L| ≥ 3`, each `l ∈ L` misses `≤ 1` row of `Q`). -/
private lemma row_to_label_path_5_in_L {C : SimpleGraph V} {Q L : Finset V}
    (hQ : Q.card = 5) (hL3 : 3 ≤ L.card)
    (hLmiss : ∀ l ∈ L, (Q.filter fun q => ¬ C.Adj q l).card ≤ 1)
    {q0 lstar : V} (hq0 : q0 ∈ Q) (hlstar : lstar ∈ L)
    (hd0 : 2 ≤ (L.filter (C.Adj q0)).card) :
    ∃ q1 q2 l1 l2 : V, q1 ∈ Q ∧ q2 ∈ Q ∧ ([q0, q1, q2] : List V).Nodup ∧
      l1 ∈ L ∧ l2 ∈ L ∧ ([l1, l2, lstar] : List V).Nodup ∧
      C.Adj q0 l1 ∧ C.Adj q1 l1 ∧ C.Adj q1 l2 ∧ C.Adj q2 l2 ∧ C.Adj q2 lstar := by
  classical
  have hl1_pos : 0 < ((L.filter (C.Adj q0)).erase lstar).card := by
    by_cases hm : lstar ∈ L.filter (C.Adj q0)
    · rw [card_erase_of_mem hm]; omega
    · rw [erase_eq_of_notMem hm]; omega
  obtain ⟨l1, hl1⟩ := card_pos.mp hl1_pos
  have hl1s : l1 ≠ lstar := (mem_erase.mp hl1).1
  have hl1L : l1 ∈ L := (mem_filter.mp (mem_erase.mp hl1).2).1
  have hq0l1 : C.Adj q0 l1 := (mem_filter.mp (mem_erase.mp hl1).2).2
  obtain ⟨l2, hl2⟩ := card_pos.mp (by rw [card_erase_of_mem (mem_erase.mpr ⟨hl1s, hl1L⟩), card_erase_of_mem hlstar]; omega : 0 < ((L.erase lstar).erase l1).card)
  have hl21 : l2 ≠ l1 := (mem_erase.mp hl2).1
  have hl2s : l2 ≠ lstar := (mem_erase.mp (erase_subset _ _ hl2)).1
  have hl2L : l2 ∈ L := erase_subset _ _ (erase_subset _ _ hl2)
  let Q4 := Q.erase q0
  have hQ4 : Q4.card = 4 := by rw [card_erase_of_mem hq0, hQ]
  have hgap2 : ∀ a ∈ L, ∀ b ∈ L, 2 ≤ (Q4.filter fun q => C.Adj q a ∧ C.Adj q b).card := fun a ha b hb => by
    have htot := Finset.card_filter_add_card_filter_not (s := Q4) (p := fun q => C.Adj q a ∧ C.Adj q b)
    have hsub : Q4.filter (fun q => ¬ (C.Adj q a ∧ C.Adj q b)) ⊆
        Q.filter (fun q => ¬ C.Adj q a) ∪ Q.filter (fun q => ¬ C.Adj q b) := by
      intro q hq; obtain ⟨hq4, hn⟩ := mem_filter.mp hq
      have hqQ := erase_subset _ _ hq4
      by_cases h1 : C.Adj q a
      · exact mem_union_right _ (mem_filter.mpr ⟨hqQ, fun h2 => hn ⟨h1, h2⟩⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨hqQ, h1⟩)
    have := (card_le_card hsub).trans (card_union_le _ _)
    have := hLmiss a ha; have := hLmiss b hb; omega
  obtain ⟨q1, hq1⟩ := card_pos.mp (by have := hgap2 l1 hl1L l2 hl2L; omega : 0 < (Q4.filter fun q => C.Adj q l1 ∧ C.Adj q l2).card)
  obtain ⟨q2, hq2⟩ := card_pos.mp (by
    have h := hgap2 l2 hl2L lstar hlstar
    have hle := card_sdiff_add_card_inter (Q4.filter fun q => C.Adj q l2 ∧ C.Adj q lstar) ({q1} : Finset V)
    have hi : ((Q4.filter fun q => C.Adj q l2 ∧ C.Adj q lstar) ∩ ({q1} : Finset V)).card ≤ 1 :=
      (card_le_card inter_subset_right).trans (by simp)
    omega : 0 < ((Q4.filter fun q => C.Adj q l2 ∧ C.Adj q lstar) \ ({q1} : Finset V)).card)
  have hq10 : q1 ≠ q0 := (mem_erase.mp (mem_filter.mp hq1).1).1
  have hq1Q : q1 ∈ Q := erase_subset _ _ (mem_filter.mp hq1).1
  have hq20 : q2 ≠ q0 := (mem_erase.mp (mem_filter.mp (mem_sdiff.mp hq2).1).1).1
  have hq2Q : q2 ∈ Q := erase_subset _ _ (mem_filter.mp (mem_sdiff.mp hq2).1).1
  have hq21 : q2 ≠ q1 := by have := (mem_sdiff.mp hq2).2; simp only [mem_singleton] at this; exact this
  exact ⟨q1, q2, l1, l2, hq1Q, hq2Q, by simp [hq10.symm, hq20.symm, hq21.symm],
    hl1L, hl2L, by simp [hl21.symm, hl1s, hl2s],
    hq0l1, (mem_filter.mp hq1).2.1, (mem_filter.mp hq1).2.2,
    (mem_filter.mp (mem_sdiff.mp hq2).1).2.1, (mem_filter.mp (mem_sdiff.mp hq2).1).2.2⟩

end
end TwoHoleBip

/-! ## Section 3: Selection Lemma (§7.2, Six Labels and Five Rows) -/

section TwoHoleSelection

noncomputable section
open scoped Classical

variable {V : Type*} [DecidableEq V]

/-- Output of the Section 7.2 selection lemma for an ordered colour pair `(R, B)`. -/
private def SelectionOutcome (R B : SimpleGraph V) (Rows U : Finset V) : Prop :=
  ∃ P Q D : Finset V,
    P.card = 5 ∧ Q.card = 5 ∧ Disjoint P Q ∧ P ∪ Q = Rows ∧
    D ⊆ U ∧ D.card = 6 ∧
    (∀ (y1 : V) (hy1 : y1 ∈ D) (y2 : V) (hy2 : y2 ∈ D), y1 ≠ y2 →
      HasBipPath (fun (p : P) (y : D) => R.Adj p.1 y.1) 5 ⟨y1, hy1⟩ ⟨y2, hy2⟩) ∧
    ((RegRect R P D ∧ RegRect B Q D) ∨
      ∃ u ∈ D, (Q.filter (B.Adj u)).card ≤ 1 ∧ 2 ≤ (P.filter (R.Adj u)).card ∧
        ((Q ×ˢ D.erase u).filter fun e : V × V => ¬ B.Adj e.1 e.2).card ≤ 1 ∧
        (((P ×ˢ D.erase u).filter fun e : V × V => ¬ R.Adj e.1 e.2).card ≤ 1 ∨
          ∃ p0 ∈ P, (∀ p ∈ P, p ≠ p0 → ∀ h ∈ D.erase u, R.Adj p h) ∧
            2 ≤ ((D.erase u).filter (R.Adj p0)).card))

/-- Common finish once all red 10-paths exist on `P × D` and every `y ∈ D` has `r(y) ≥ 2`. -/
private lemma selection_of_all_red_paths {R B : SimpleGraph V}
    (hRB : Disjoint R B) {Rows U P Q D : Finset V}
    (hdisj : Disjoint Rows U)
    (hcross : ∀ r ∈ Rows, ∀ y ∈ U, R.Adj r y ∨ B.Adj r y)
    (hnoR : ¬ (cycleGraph 12 ⊑ R)) (hnoB : ¬ (cycleGraph 12 ⊑ B))
    (hP5 : P.card = 5) (hQ5 : Q.card = 5) (hDPQ : Disjoint P Q) (hPQ : P ∪ Q = Rows)
    (hDU : D ⊆ U) (hD6 : D.card = 6)
    (hpaths : ∀ (y1 : V) (hy1 : y1 ∈ D) (y2 : V) (hy2 : y2 ∈ D), y1 ≠ y2 →
      HasBipPath (fun (p : P) (y : D) => R.Adj p.1 y.1) 5 ⟨y1, hy1⟩ ⟨y2, hy2⟩)
    (hdegP : ∀ y ∈ D, 2 ≤ (P.filter (R.Adj y)).card)
    (hU_case : ∀ u ∈ D, (Q.filter (B.Adj u)).card ≤ 1 →
      ((P ×ˢ D.erase u).filter fun e : V × V => ¬ R.Adj e.1 e.2).card ≤ 1 ∨
      ∃ p0 ∈ P, (∀ p ∈ P, p ≠ p0 → ∀ h ∈ D.erase u, R.Adj p h) ∧
        2 ≤ ((D.erase u).filter (R.Adj p0)).card) :
    SelectionOutcome R B Rows U := by
  have hPsub : P ⊆ Rows := hPQ ▸ subset_union_left
  have hQsub : Q ⊆ Rows := hPQ ▸ subset_union_right
  have hDPD : Disjoint P D := (hdisj.mono hPsub hDU)
  have hDQD : Disjoint Q D := (hdisj.mono hQsub hDU)
  -- Every `q ∈ Q` has `≤ 1` red contact in `D`, hence `≤ 1` blue omission in `D`.
  have hQred1 : ∀ q ∈ Q, (D.filter (R.Adj q)).card ≤ 1 := by
    intro q hq; by_contra hgt
    obtain ⟨y1, hy1, y2, hy2, hy12⟩ := one_lt_card.mp (by omega : 1 < (D.filter (R.Adj q)).card)
    exact hnoR (bipPath5_with_apex_c12 (mem_filter.mp hy1).1 (mem_filter.mp hy2).1 hDPD
      (Finset.disjoint_right.mp hDPQ hq) (Finset.disjoint_left.mp hDQD hq)
      (hpaths y1 (mem_filter.mp hy1).1 y2 (mem_filter.mp hy2).1 hy12)
      (mem_filter.mp hy1).2 (mem_filter.mp hy2).2)
  have hQmissB : ∀ q ∈ Q, (D.filter fun y => ¬ B.Adj q y).card ≤ 1 := fun q hq => by
    rw [filter_not_R_eq_B hRB.symm (fun y hy => (hcross q (hQsub hq) y (hDU hy)).symm)]
    exact hQred1 q hq
  refine ⟨P, Q, D, hP5, hQ5, hDPQ, hPQ, hDU, hD6, hpaths, ?_⟩
  by_cases hallB : ∀ y ∈ D, 2 ≤ (Q.filter fun q => B.Adj q y).card
  · left
    have hregB : RegRect B Q D := ⟨hQmissB, hallB⟩
    have hPmissR : ∀ p ∈ P, (D.filter fun y => ¬ R.Adj p y).card ≤ 1 := by
      intro p hp
      rw [filter_not_R_eq_B hRB (fun y hy => hcross p (hPsub hp) y (hDU hy))]
      by_contra hgt
      obtain ⟨y1, hy1, y2, hy2, hy12⟩ := one_lt_card.mp (by omega : 1 < (D.filter (B.Adj p)).card)
      have hbpath : HasBipPath (fun (q : Q) (y : D) => B.Adj q.1 y.1) 5
          ⟨y1, (mem_filter.mp hy1).1⟩ ⟨y2, (mem_filter.mp hy2).1⟩ := by
        refine bipPath_of_deg_ge_m_and_2 (m := 5) (by decide) hQ5 hD6 ?_ hallB
          (mem_filter.mp hy1).1 (mem_filter.mp hy2).1 hy12
        intro q hq
        have htot := Finset.card_filter_add_card_filter_not (s := D) (p := fun y => B.Adj q y)
        have := hQmissB q hq; omega
      exact hnoB (bipPath5_with_apex_c12 (mem_filter.mp hy1).1 (mem_filter.mp hy2).1 hDQD
        (Finset.disjoint_left.mp hDPQ hp) (Finset.disjoint_left.mp hDPD hp)
        hbpath (mem_filter.mp hy1).2 (mem_filter.mp hy2).2)
    exact ⟨⟨hPmissR, fun y hy => by
      have hEq : P.filter (fun p => R.Adj p y) = P.filter (R.Adj y) := by
        ext p; simp only [mem_filter]; exact ⟨fun ⟨hp, h⟩ => ⟨hp, h.symm⟩, fun ⟨hp, h⟩ => ⟨hp, h.symm⟩⟩
      rw [hEq]; exact hdegP y hy⟩, hregB⟩
  · right
    push Not at hallB
    obtain ⟨u, huD, hbu⟩ := hallB
    have hbu' : (Q.filter (B.Adj u)).card ≤ 1 := by
      have hEq : Q.filter (B.Adj u) = Q.filter fun q => B.Adj q u := by
        ext q; simp only [mem_filter]; exact ⟨fun ⟨hq, h⟩ => ⟨hq, h.symm⟩, fun ⟨hq, h⟩ => ⟨hq, h.symm⟩⟩
      rw [hEq]; omega
    have hruQ : 4 ≤ (Q.filter (R.Adj u)).card := by
      have := card_filter_R_add_B hRB (S := Q) (u := u) fun q hq =>
        (hcross q (hQsub hq) u (hDU huD)).imp (fun h => h.symm) (fun h => h.symm)
      omega
    -- Total blue omissions (= red edges) on `Q × D` is `≤ 5`, and `u` takes `≥ 4`, so `Q × D.erase u` has `≤ 1`!
    have hQmissH : ((Q ×ˢ D.erase u).filter fun e : V × V => ¬ B.Adj e.1 e.2).card ≤ 1 := by
      have htot5 : ((Q ×ˢ D).filter fun e : V × V => ¬ B.Adj e.1 e.2).card ≤ 5 := by
        rw [card_filter, sum_product]
        have hEq : ∑ q ∈ Q, ∑ y ∈ D, (if ¬ B.Adj q y then 1 else 0) =
            ∑ q ∈ Q, (D.filter fun y => ¬ B.Adj q y).card :=
          sum_congr rfl fun q _ => (card_filter _ _).symm
        rw [hEq]
        exact (sum_le_sum hQmissB).trans (by simp [hQ5])
      have hdisj_e : Disjoint
          ((Q ×ˢ D.erase u).filter fun e : V × V => ¬ B.Adj e.1 e.2)
          ((Q.filter (R.Adj u)).image fun q => (q, u)) := by
        rw [Finset.disjoint_left]; intro ⟨q, y⟩ h1 h2
        obtain ⟨q', _, hEq⟩ := mem_image.mp h2
        have hyu : y = u := (Prod.mk.inj hEq).2.symm
        exact (mem_erase.mp (mem_product.mp (mem_filter.mp h1).1).2).1 hyu
      have hun_sub : ((Q ×ˢ D.erase u).filter fun e : V × V => ¬ B.Adj e.1 e.2) ∪
          ((Q.filter (R.Adj u)).image fun q => (q, u)) ⊆
          (Q ×ˢ D).filter fun e : V × V => ¬ B.Adj e.1 e.2 := by
        refine union_subset (fun e he => ?_) (fun e he => ?_)
        · obtain ⟨hm, hn⟩ := mem_filter.mp he; obtain ⟨hq, hy⟩ := mem_product.mp hm
          exact mem_filter.mpr ⟨mem_product.mpr ⟨hq, erase_subset _ _ hy⟩, hn⟩
        · obtain ⟨q, hq, rfl⟩ := mem_image.mp he; obtain ⟨hqQ, hR⟩ := mem_filter.mp hq
          exact mem_filter.mpr ⟨mem_product.mpr ⟨hqQ, huD⟩, fun hB => SimpleGraph.disjoint_left.mp hRB q u hR.symm hB⟩
      have hle := card_le_card hun_sub
      rw [card_union_of_disjoint hdisj_e, card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)] at hle
      omega
    exact ⟨u, huD, hbu', hdegP u huD, hQmissH, hU_case u huD hbu'⟩

/-- **Ordinary Case Part A (§7.2, lines 1859-1861):**
    `Rows9 = Rows.erase r_omit`, `P ⊆ Rows9` (`|P| = 5`), `D ⊆ U` (`|D| = 6`), every `y ∈ D`
    is red-majority on `Rows9` and has `r_P(y) ≥ 2`, and every `q ∈ Rows9 \ P` sees `≤ 1` of `D` in red. -/
private lemma selection_ordinary_deg2 {R B : SimpleGraph V}
    (hRB : Disjoint R B) {Rows U P D : Finset V} {r_omit : V}
    (hRows : Rows.card = 10) (hdisj : Disjoint Rows U)
    (hcross : ∀ r ∈ Rows, ∀ y ∈ U, R.Adj r y ∨ B.Adj r y)
    (hnoR : ¬ (cycleGraph 12 ⊑ R)) (hnoB : ¬ (cycleGraph 12 ⊑ B))
    (hr_omit : r_omit ∈ Rows)
    (hPsub9 : P ⊆ Rows.erase r_omit) (hP5 : P.card = 5)
    (hDU : D ⊆ U) (hD6 : D.card = 6)
    (hmaj : ∀ y ∈ D, 5 ≤ ((Rows.erase r_omit).filter (R.Adj y)).card)
    (hQ9_1 : ∀ q ∈ (Rows.erase r_omit) \ P, (D.filter (R.Adj q)).card ≤ 1)
    (hdegP : ∀ y ∈ D, 2 ≤ (P.filter (R.Adj y)).card) :
    SelectionOutcome R B Rows U := by
  let Rows9 := Rows.erase r_omit
  let Q9 := Rows9 \ P
  let Q := insert r_omit Q9
  have hR9 : Rows9.card = 9 := by rw [card_erase_of_mem hr_omit, hRows]
  have hQ9 : Q9.card = 4 := by rw [card_sdiff_of_subset hPsub9, hR9, hP5]
  have hr_notQ9 : r_omit ∉ Q9 := fun h => (mem_erase.mp (mem_sdiff.mp h).1).1 rfl
  have hr_notP : r_omit ∉ P := fun h => (mem_erase.mp (hPsub9 h)).1 rfl
  have hQ5 : Q.card = 5 := by rw [card_insert_of_notMem hr_notQ9, hQ9]
  have hDPQ : Disjoint P Q := disjoint_insert_right.mpr ⟨hr_notP, disjoint_sdiff⟩
  have hPQ : P ∪ Q = Rows := by
    ext r; simp only [Q, Q9, Rows9, mem_union, mem_insert, mem_sdiff, mem_erase]
    constructor
    · rintro (hrP | rfl | ⟨⟨_, hrR⟩, _⟩)
      · exact erase_subset _ _ (hPsub9 hrP)
      · exact hr_omit
      · exact hrR
    · intro hrR
      by_cases hre : r = r_omit
      · exact Or.inr (Or.inl hre)
      · by_cases hrP : r ∈ P
        · exact Or.inl hrP
        · exact Or.inr (Or.inr ⟨⟨hre, hrR⟩, hrP⟩)
  have hPsub : P ⊆ Rows := hPQ ▸ subset_union_left
  have hQsub : Q ⊆ Rows := hPQ ▸ subset_union_right
  -- Every `y ∈ D` has `5 - r_P(y) ≤ red_{Q9}(y)`!
  have hmiss_le_Q9 : ∀ y ∈ D, (P.filter fun p => ¬ R.Adj p y).card ≤ (Q9.filter (R.Adj y)).card := by
    intro y hy
    have hsplit : Rows9.filter (R.Adj y) = P.filter (R.Adj y) ∪ Q9.filter (R.Adj y) := by
      ext r; simp only [mem_union, mem_filter, Q9, mem_sdiff]
      constructor
      · intro ⟨hr9, hR⟩; by_cases hrP : r ∈ P; exact Or.inl ⟨hrP, hR⟩; exact Or.inr ⟨⟨hr9, hrP⟩, hR⟩
      · rintro (⟨hrP, hR⟩ | ⟨⟨hr9, _⟩, hR⟩); exact ⟨hPsub9 hrP, hR⟩; exact ⟨hr9, hR⟩
    have hdisj' : Disjoint (P.filter (R.Adj y)) (Q9.filter (R.Adj y)) := disjoint_sdiff.mono (filter_subset _ _) (filter_subset _ _)
    have hc := congrArg Finset.card hsplit
    rw [card_union_of_disjoint hdisj'] at hc
    have hmajy : 5 ≤ (Rows9.filter (R.Adj y)).card := hmaj y hy
    have htot := Finset.card_filter_add_card_filter_not (s := P) (p := fun p => R.Adj p y)
    have hsym : (P.filter (R.Adj y)).card = (P.filter fun p => R.Adj p y).card := by
      congr 1; ext p; simp only [mem_filter]; exact ⟨fun ⟨hp, h⟩ => ⟨hp, h.symm⟩, fun ⟨hp, h⟩ => ⟨hp, h.symm⟩⟩
    omega
  -- Total red edges on `Q9 × D` is `≤ 4`, so total red misses on `P × D` is `≤ 4`!
  have hsumQ9_le4 : ∑ y ∈ D, (Q9.filter (R.Adj y)).card ≤ 4 := by
    have hEq : ∑ y ∈ D, (Q9.filter (R.Adj y)).card = ∑ q ∈ Q9, (D.filter (R.Adj q)).card := by
      simp_rw [card_filter]; rw [sum_comm]
      exact sum_congr rfl fun q _ => sum_congr rfl fun y _ => by by_cases h : R.Adj q y; simp [h, h.symm]; simp [h, show ¬ R.Adj y q from fun h' => h h'.symm]
    rw [hEq]
    calc ∑ q ∈ Q9, (D.filter (R.Adj q)).card ≤ ∑ _q ∈ Q9, 1 := sum_le_sum fun q hq => hQ9_1 q hq
      _ = Q9.card := by simp
      _ = 4 := hQ9
  have homP4 : ((P ×ˢ D).filter fun e : V × V => ¬ R.Adj e.1 e.2).card ≤ 4 := by
    rw [card_filter, sum_product_right]
    have hEq : ∑ y ∈ D, ∑ p ∈ P, (if ¬ R.Adj p y then 1 else 0) =
        ∑ y ∈ D, (P.filter fun p => ¬ R.Adj p y).card :=
      sum_congr rfl fun y _ => (card_filter _ _).symm
    rw [hEq]
    exact (sum_le_sum hmiss_le_Q9).trans hsumQ9_le4
  have hdegP' : ∀ y ∈ D, 2 ≤ (P.filter fun p => R.Adj p y).card := fun y hy => by
    have hEq : P.filter (fun p => R.Adj p y) = P.filter (R.Adj y) := by
      ext p; simp only [mem_filter]; exact ⟨fun ⟨hp, h⟩ => ⟨hp, h.symm⟩, fun ⟨hp, h⟩ => ⟨hp, h.symm⟩⟩
    rw [hEq]; exact hdegP y hy
  rcases bipPath5_of_le4_omissions hP5 hD6 homP4 hdegP' with hpaths | ⟨pstar, hpstarP, hpstar_miss4, hP4full⟩
  · -- All red 10-paths on `P × D` exist!
    refine selection_of_all_red_paths hRB hdisj hcross hnoR hnoB hP5 hQ5 hDPQ hPQ hDU hD6 hpaths hdegP ?_
    intro u huD hbu
    left
    have hruQ : 4 ≤ (Q.filter (R.Adj u)).card := by
      have := card_filter_R_add_B hRB (S := Q) (u := u) fun q hq =>
        (hcross q (hQsub hq) u (hDU huD)).imp (fun h => h.symm) (fun h => h.symm)
      omega
    have hruQ9 : 3 ≤ (Q9.filter (R.Adj u)).card := by
      have hsub : Q.filter (R.Adj u) ⊆ insert r_omit (Q9.filter (R.Adj u)) := by
        intro q hq; obtain ⟨hqQ, hR⟩ := mem_filter.mp hq
        rcases mem_insert.mp hqQ with rfl | hq9
        · exact mem_insert_self _ _
        · exact mem_insert_of_mem (mem_filter.mpr ⟨hq9, hR⟩)
      have := (card_le_card hsub).trans (card_insert_le _ _); omega
    have hsumH_le1 : ∑ y ∈ D.erase u, (Q9.filter (R.Adj y)).card ≤ 1 := by
      have hadd := add_sum_erase D (fun y => (Q9.filter (R.Adj y)).card) huD; omega
    rw [card_filter, sum_product_right]
    have hEq : ∑ y ∈ D.erase u, ∑ p ∈ P, (if ¬ R.Adj p y then 1 else 0) =
        ∑ y ∈ D.erase u, (P.filter fun p => ¬ R.Adj p y).card :=
      sum_congr rfl fun y _ => (card_filter _ _).symm
    rw [hEq]
    exact (sum_le_sum fun y hy => hmiss_le_Q9 y (erase_subset _ _ hy)).trans hsumH_le1
  · -- Row-star contradiction! `pstar` sees `{a, b}` in `D`, other 4 rows of `P` are full red on `D`.
    exfalso
    have hpstar_red2 : (D.filter (R.Adj pstar)).card = 2 := by
      have htot := Finset.card_filter_add_card_filter_not (s := D) (p := R.Adj pstar); omega
    obtain ⟨a, b, hab, hpa_eq⟩ := card_eq_two.mp hpstar_red2
    have haD : a ∈ D := (mem_filter.mp (hpa_eq ▸ mem_insert_self _ _)).1
    have hpa : R.Adj pstar a := (mem_filter.mp (hpa_eq ▸ mem_insert_self _ _)).2
    have hbD : b ∈ D := (mem_filter.mp (hpa_eq ▸ mem_insert_of_mem (mem_singleton_self _))).1
    have hpb : R.Adj pstar b := (mem_filter.mp (hpa_eq ▸ mem_insert_of_mem (mem_singleton_self _))).2
    -- Every `y ∈ D` has `(Q9.filter (R.Adj y)).card ≤ 1` (since `∑_{D} red_{Q9} = 4` and each of the 4 labels `D \ {a,b}` needs `≥ 1`!).
    have hQ9_red_le1_y : ∀ y ∈ D, (Q9.filter (R.Adj y)).card ≤ 1 := by
      have hmiss_D_eq4 : ∑ y ∈ D, (P.filter fun p => ¬ R.Adj p y).card = 4 := by
        have hEq : ∑ y ∈ D, (P.filter fun p => ¬ R.Adj p y).card =
            ∑ p ∈ P, (D.filter fun y => ¬ R.Adj p y).card := by
          simp_rw [card_filter]; rw [sum_comm]
        rw [hEq, ← add_sum_erase _ _ hpstarP, hpstar_miss4]
        have hrest0 : ∑ p ∈ P.erase pstar, (D.filter fun y => ¬ R.Adj p y).card = 0 :=
          sum_eq_zero fun p hp => by
            rw [card_eq_zero, filter_eq_empty_iff]
            exact fun y hy hn => hn (hP4full p (erase_subset _ _ hp) (mem_erase.mp hp).1 y hy)
        omega
      -- Every `y ∈ D` has `(P.filter fun p => ¬ R.Adj p y).card = (Q9.filter (R.Adj y)).card`!
      have hEq_y : ∀ y ∈ D, (Q9.filter (R.Adj y)).card = (P.filter fun p => ¬ R.Adj p y).card := by
        intro y hy
        have hge := hmiss_le_Q9 y hy
        by_contra hne
        have hgt : (P.filter fun p => ¬ R.Adj p y).card + 1 ≤ (Q9.filter (R.Adj y)).card := by omega
        have hsum := add_sum_erase D (fun z => (Q9.filter (R.Adj z)).card) hy
        have hsumP := add_sum_erase D (fun z => (P.filter fun p => ¬ R.Adj p z).card) hy
        have hrest := sum_le_sum (s := D.erase y) fun z hz => hmiss_le_Q9 z (erase_subset _ _ hz)
        omega
      intro y hy; rw [hEq_y y hy]
      have hsub : P.filter (fun p => ¬ R.Adj p y) ⊆ {pstar} := fun p hp => by
        rw [mem_singleton]; by_contra hne
        exact (mem_filter.mp hp).2 (hP4full p (mem_filter.mp hp).1 hne y hy)
      exact (card_le_card hsub).trans (by simp)
    -- Every `y ∈ D` has `blue_Q(y) ≥ blue_{Q9}(y) ≥ 3`!
    have hdegD_B3 : ∀ y ∈ D, 3 ≤ (Q.filter (B.Adj y)).card := by
      intro y hy
      have hB9 : 3 ≤ (Q9.filter (B.Adj y)).card := by
        have htot := card_filter_R_add_B hRB (S := Q9) (u := y) fun q hq =>
          (hcross q (erase_subset _ _ (mem_sdiff.mp hq).1) y (hDU hy)).imp (fun h => h.symm) (fun h => h.symm)
        have := hQ9_red_le1_y y hy; omega
      exact hB9.trans (card_le_card fun q hq => mem_filter.mpr ⟨mem_insert_of_mem (mem_filter.mp hq).1, (mem_filter.mp hq).2⟩)
    -- `r_omit` has `≤ 2` red contacts in `D` (else it sees a pair `≠ {a, b}`, closing red `C_12`!).
    have hr_red_le2 : (D.filter (R.Adj r_omit)).card ≤ 2 := by
      by_contra hgt
      have hge3 : 3 ≤ (D.filter (R.Adj r_omit)).card := by omega
      -- Some `y0 ∈ D.filter (R.Adj r_omit)` is outside `{a, b}`!
      have hex0 : ∃ y0 ∈ D.filter (R.Adj r_omit), y0 ≠ a ∧ y0 ≠ b := by
        have hpos : 0 < ((D.filter (R.Adj r_omit)) \ ({a, b} : Finset V)).card := by
          have hle := card_sdiff_add_card_inter (D.filter (R.Adj r_omit)) ({a, b} : Finset V)
          have hi : ((D.filter (R.Adj r_omit)) ∩ ({a, b} : Finset V)).card ≤ 2 :=
            (card_le_card inter_subset_right).trans card_le_two
          omega
        obtain ⟨y0, hy0⟩ := card_pos.mp hpos
        have hnot : y0 ≠ a ∧ y0 ≠ b := by have := (mem_sdiff.mp hy0).2; simp only [mem_insert, mem_singleton, not_or] at this; exact this
        exact ⟨y0, (mem_sdiff.mp hy0).1, hnot.1, hnot.2⟩
      obtain ⟨y0, hy0, hy0a, hy0b⟩ := hex0
      obtain ⟨y1, hy1⟩ := card_pos.mp (by rw [card_erase_of_mem hy0]; omega : 0 < ((D.filter (R.Adj r_omit)).erase y0).card)
      have hy10 : y1 ≠ y0 := (mem_erase.mp hy1).1
      have hy1m := mem_filter.mp (mem_erase.mp hy1).2
      have hy0m := mem_filter.mp hy0
      have hpath := bipPath5_of_row_star_ne_pair hP5 hD6 hpstarP haD hbD hab hpa hpb hP4full
        hy0m.1 hy1m.1 hy10.symm (by rintro (⟨h, _⟩ | ⟨h, _⟩); exact hy0a h; exact hy0b h)
      exact hnoR (bipPath5_with_apex_c12 hy0m.1 hy1m.1 (hdisj.mono hPsub hDU) hr_notP
        (fun h => Finset.disjoint_left.mp hdisj hr_omit (hDU h)) hpath hy0m.2 hy1m.2)
    -- Every `q ∈ Q` has `blue_D(q) ≥ 4`!
    have hdegQ_B4 : ∀ q ∈ Q, 4 ≤ (D.filter (B.Adj q)).card := by
      intro q hq
      have htot := card_filter_R_add_B hRB (S := D) (u := q) fun y hy => hcross q (hQsub hq) y (hDU hy)
      rcases mem_insert.mp hq with rfl | hq9
      · omega
      · have := hQ9_1 q hq9; omega
    -- `pstar` has `4` blue contacts in `D` -> closes blue `C_12` through `Q × D`!
    have hpstar_B4 : 4 ≤ (D.filter (B.Adj pstar)).card := by
      rw [← filter_not_R_eq_B hRB (fun y hy => hcross pstar (hPsub hpstarP) y (hDU hy))]; omega
    obtain ⟨d1, hd1, d2, hd2, hd12⟩ := one_lt_card.mp (by omega : 1 < (D.filter (B.Adj pstar)).card)
    have hpathB := bipPath5_of_deg_4_and_3 hQ5 hD6 hdegQ_B4 hdegD_B3 (mem_filter.mp hd1).1 (mem_filter.mp hd2).1 hd12
    exact hnoB (bipPath5_with_apex_c12 (mem_filter.mp hd1).1 (mem_filter.mp hd2).1 (hdisj.mono hQsub hDU)
      (Finset.disjoint_left.mp hDPQ hpstarP) (Finset.disjoint_left.mp (hdisj.mono hPsub hDU) hpstarP)
      hpathB (mem_filter.mp hd1).2 (mem_filter.mp hd2).2)

/-- Split helper: no two vertex-disjoint blue edges inside the SAME own wing `Pa × Ca`. -/
private lemma split_no_same_wing_blue {R B : SimpleGraph V}
    (hRB : Disjoint R B) (hnoB : ¬ (cycleGraph 12 ⊑ B))
    {Pa Pb Ca Cb Da : Finset V}
    (hPa : Pa.card = 4) (hPb : Pb.card = 4) (hPab : Disjoint Pa Pb)
    (hCab : Disjoint Ca Cb) (hCsum : Ca.card + Cb.card = 12) (hCb2 : 2 ≤ Cb.card)
    (hDisj : Disjoint (Pa ∪ Pb) (Ca ∪ Cb))
    (hDaSub : Da ⊆ Ca) (hDa2 : 2 ≤ Da.card) (hDaR : ∀ d ∈ Da, ∀ p ∈ Pa, R.Adj d p)
    (hBba : ∀ p ∈ Pb, ∀ c ∈ Ca, B.Adj p c) (hBab : ∀ p ∈ Pa, ∀ c ∈ Cb, B.Adj p c)
    {r1 r2 c1 c2 : V} (hr1 : r1 ∈ Pa) (hr2 : r2 ∈ Pa) (hc1 : c1 ∈ Ca) (hc2 : c2 ∈ Ca)
    (hr12 : r1 ≠ r2) (hc12 : c1 ≠ c2) :
    ¬ (B.Adj r1 c1 ∧ B.Adj r2 c2) := by
  rintro ⟨hB1, hB2⟩
  have hc1_notDa : c1 ∉ Da := fun h => SimpleGraph.disjoint_left.mp hRB r1 c1 (hDaR c1 h r1 hr1).symm hB1
  have hc2_notDa : c2 ∉ Da := fun h => SimpleGraph.disjoint_left.mp hRB r2 c2 (hDaR c2 h r2 hr2).symm hB2
  have hCa4 : 4 ≤ Ca.card := by
    have hsub : insert c1 (insert c2 Da) ⊆ Ca := insert_subset hc1 (insert_subset hc2 hDaSub)
    have hle := card_le_card hsub
    rw [card_insert_of_notMem (by simp [hc12, hc1_notDa]), card_insert_of_notMem hc2_notDa] at hle; omega
  have hne_PaPb : ∀ x ∈ Pa, ∀ y ∈ Pb, x ≠ y := fun x hx y hy h => Finset.disjoint_left.mp hPab hx (h ▸ hy)
  have hne_CaCb : ∀ x ∈ Ca, ∀ y ∈ Cb, x ≠ y := fun x hx y hy h => Finset.disjoint_left.mp hCab hx (h ▸ hy)
  have hne_PC : ∀ x ∈ Pa ∪ Pb, ∀ y ∈ Ca ∪ Cb, x ≠ y := fun x hx y hy h => Finset.disjoint_left.mp hDisj hx (h ▸ hy)
  obtain ⟨p3, p4, hp34, hPa_rem⟩ := card_eq_two.mp (by rw [card_erase_of_mem (mem_erase.mpr ⟨hr12.symm, hr2⟩), card_erase_of_mem hr1, hPa] : ((Pa.erase r1).erase r2).card = 2)
  have hp3m : p3 ∈ Pa ∧ p3 ≠ r2 ∧ p3 ≠ r1 := by
    have h : p3 ∈ (Pa.erase r1).erase r2 := hPa_rem ▸ mem_insert_self _ _
    exact ⟨erase_subset _ _ (erase_subset _ _ h), (mem_erase.mp h).1, (mem_erase.mp (erase_subset _ _ h)).1⟩
  have hp4m : p4 ∈ Pa ∧ p4 ≠ r2 ∧ p4 ≠ r1 := by
    have h : p4 ∈ (Pa.erase r1).erase r2 := hPa_rem ▸ mem_insert_of_mem (mem_singleton_self _)
    exact ⟨erase_subset _ _ (erase_subset _ _ h), (mem_erase.mp h).1, (mem_erase.mp (erase_subset _ _ h)).1⟩
  by_cases hCb3 : 3 ≤ Cb.card
  · obtain ⟨q1, hq1, q2, hq2, hq12⟩ := one_lt_card.mp (by omega : 1 < Pb.card)
    obtain ⟨c3, hc3'⟩ := card_pos.mp (by rw [card_erase_of_mem (mem_erase.mpr ⟨hc12.symm, hc2⟩), card_erase_of_mem hc1]; omega : 0 < ((Ca.erase c1).erase c2).card)
    have hc3Ca : c3 ∈ Ca := erase_subset _ _ (erase_subset _ _ hc3')
    have hc32 : c3 ≠ c2 := (mem_erase.mp hc3').1; have hc31 : c3 ≠ c1 := (mem_erase.mp (erase_subset _ _ hc3')).1
    obtain ⟨D3, hD3sub, hD3c⟩ := exists_subset_card_eq hCb3
    obtain ⟨d1, d2, d3, hd12, hd13, hd23, hD3eq⟩ := card_eq_three.mp hD3c
    have hd1Cb : d1 ∈ Cb := hD3sub (hD3eq ▸ by simp)
    have hd2Cb : d2 ∈ Cb := hD3sub (hD3eq ▸ by simp)
    have hd3Cb : d3 ∈ Cb := hD3sub (hD3eq ▸ by simp)
    apply hnoB
    refine cycle12_of_12 r1 c1 q1 c3 q2 c2 r2 d3 p4 d2 p3 d1 ?_
      hB1 (hBba q1 hq1 c1 hc1).symm (hBba q1 hq1 c3 hc3Ca) (hBba q2 hq2 c3 hc3Ca).symm
      (hBba q2 hq2 c2 hc2) hB2.symm (hBab r2 hr2 d3 hd3Cb) (hBab p4 hp4m.1 d3 hd3Cb).symm
      (hBab p4 hp4m.1 d2 hd2Cb) (hBab p3 hp3m.1 d2 hd2Cb).symm (hBab p3 hp3m.1 d1 hd1Cb) (hBab r1 hr1 d1 hd1Cb).symm
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
    refine ⟨⟨hne_PC r1 (mem_union_left _ hr1) c1 (mem_union_left _ hc1), hne_PaPb r1 hr1 q1 hq1,
        hne_PC r1 (mem_union_left _ hr1) c3 (mem_union_left _ hc3Ca), hne_PaPb r1 hr1 q2 hq2,
        hne_PC r1 (mem_union_left _ hr1) c2 (mem_union_left _ hc2), hr12,
        hne_PC r1 (mem_union_left _ hr1) d3 (mem_union_right _ hd3Cb), hp4m.2.2.symm,
        hne_PC r1 (mem_union_left _ hr1) d2 (mem_union_right _ hd2Cb), hp3m.2.2.symm,
        hne_PC r1 (mem_union_left _ hr1) d1 (mem_union_right _ hd1Cb)⟩,
      ⟨(hne_PC q1 (mem_union_right _ hq1) c1 (mem_union_left _ hc1)).symm, hc31.symm,
        (hne_PC q2 (mem_union_right _ hq2) c1 (mem_union_left _ hc1)).symm, hc12,
        (hne_PC r2 (mem_union_left _ hr2) c1 (mem_union_left _ hc1)).symm, hne_CaCb c1 hc1 d3 hd3Cb,
        (hne_PC p4 (mem_union_left _ hp4m.1) c1 (mem_union_left _ hc1)).symm, hne_CaCb c1 hc1 d2 hd2Cb,
        (hne_PC p3 (mem_union_left _ hp3m.1) c1 (mem_union_left _ hc1)).symm, hne_CaCb c1 hc1 d1 hd1Cb⟩,
      ⟨hne_PC q1 (mem_union_right _ hq1) c3 (mem_union_left _ hc3Ca), hq12,
        hne_PC q1 (mem_union_right _ hq1) c2 (mem_union_left _ hc2), (hne_PaPb r2 hr2 q1 hq1).symm,
        hne_PC q1 (mem_union_right _ hq1) d3 (mem_union_right _ hd3Cb), (hne_PaPb p4 hp4m.1 q1 hq1).symm,
        hne_PC q1 (mem_union_right _ hq1) d2 (mem_union_right _ hd2Cb), (hne_PaPb p3 hp3m.1 q1 hq1).symm,
        hne_PC q1 (mem_union_right _ hq1) d1 (mem_union_right _ hd1Cb)⟩,
      ⟨(hne_PC q2 (mem_union_right _ hq2) c3 (mem_union_left _ hc3Ca)).symm, hc32,
        (hne_PC r2 (mem_union_left _ hr2) c3 (mem_union_left _ hc3Ca)).symm, hne_CaCb c3 hc3Ca d3 hd3Cb,
        (hne_PC p4 (mem_union_left _ hp4m.1) c3 (mem_union_left _ hc3Ca)).symm, hne_CaCb c3 hc3Ca d2 hd2Cb,
        (hne_PC p3 (mem_union_left _ hp3m.1) c3 (mem_union_left _ hc3Ca)).symm, hne_CaCb c3 hc3Ca d1 hd1Cb⟩,
      ⟨hne_PC q2 (mem_union_right _ hq2) c2 (mem_union_left _ hc2), (hne_PaPb r2 hr2 q2 hq2).symm,
        hne_PC q2 (mem_union_right _ hq2) d3 (mem_union_right _ hd3Cb), (hne_PaPb p4 hp4m.1 q2 hq2).symm,
        hne_PC q2 (mem_union_right _ hq2) d2 (mem_union_right _ hd2Cb), (hne_PaPb p3 hp3m.1 q2 hq2).symm,
        hne_PC q2 (mem_union_right _ hq2) d1 (mem_union_right _ hd1Cb)⟩,
      ⟨(hne_PC r2 (mem_union_left _ hr2) c2 (mem_union_left _ hc2)).symm, hne_CaCb c2 hc2 d3 hd3Cb,
        (hne_PC p4 (mem_union_left _ hp4m.1) c2 (mem_union_left _ hc2)).symm, hne_CaCb c2 hc2 d2 hd2Cb,
        (hne_PC p3 (mem_union_left _ hp3m.1) c2 (mem_union_left _ hc2)).symm, hne_CaCb c2 hc2 d1 hd1Cb⟩,
      ⟨hne_PC r2 (mem_union_left _ hr2) d3 (mem_union_right _ hd3Cb), hp4m.2.1.symm,
        hne_PC r2 (mem_union_left _ hr2) d2 (mem_union_right _ hd2Cb), hp3m.2.1.symm,
        hne_PC r2 (mem_union_left _ hr2) d1 (mem_union_right _ hd1Cb)⟩,
      ⟨(hne_PC p4 (mem_union_left _ hp4m.1) d3 (mem_union_right _ hd3Cb)).symm, hd23.symm,
        (hne_PC p3 (mem_union_left _ hp3m.1) d3 (mem_union_right _ hd3Cb)).symm, hd13.symm⟩,
      ⟨hne_PC p4 (mem_union_left _ hp4m.1) d2 (mem_union_right _ hd2Cb), hp34.symm,
        hne_PC p4 (mem_union_left _ hp4m.1) d1 (mem_union_right _ hd1Cb)⟩,
      ⟨(hne_PC p3 (mem_union_left _ hp3m.1) d2 (mem_union_right _ hd2Cb)).symm, hd12.symm⟩,
      hne_PC p3 (mem_union_left _ hp3m.1) d1 (mem_union_right _ hd1Cb)⟩
  · obtain ⟨Pb3, hPb3s, hPb3c⟩ := exists_subset_card_eq (by omega : 3 ≤ Pb.card)
    obtain ⟨q1, q2, q3, hq12, hq13, hq23, hPb3eq⟩ := card_eq_three.mp hPb3c
    have hq1 : q1 ∈ Pb := hPb3s (hPb3eq ▸ by simp)
    have hq2 : q2 ∈ Pb := hPb3s (hPb3eq ▸ by simp)
    have hq3 : q3 ∈ Pb := hPb3s (hPb3eq ▸ by simp)
    obtain ⟨c3, hc3', c4, hc4', hc34⟩ := one_lt_card.mp (by rw [card_erase_of_mem (mem_erase.mpr ⟨hc12.symm, hc2⟩), card_erase_of_mem hc1]; omega : 1 < ((Ca.erase c1).erase c2).card)
    have hc3Ca : c3 ∈ Ca := erase_subset _ _ (erase_subset _ _ hc3')
    have hc32 : c3 ≠ c2 := (mem_erase.mp hc3').1; have hc31 : c3 ≠ c1 := (mem_erase.mp (erase_subset _ _ hc3')).1
    have hc4Ca : c4 ∈ Ca := erase_subset _ _ (erase_subset _ _ hc4')
    have hc42 : c4 ≠ c2 := (mem_erase.mp hc4').1; have hc41 : c4 ≠ c1 := (mem_erase.mp (erase_subset _ _ hc4')).1
    obtain ⟨d1, hd1Cb, d2, hd2Cb, hd12⟩ := one_lt_card.mp (by omega : 1 < Cb.card)
    apply hnoB
    refine cycle12_of_12 r1 c1 q1 c3 q2 c4 q3 c2 r2 d2 p3 d1 ?_
      hB1 (hBba q1 hq1 c1 hc1).symm (hBba q1 hq1 c3 hc3Ca) (hBba q2 hq2 c3 hc3Ca).symm
      (hBba q2 hq2 c4 hc4Ca) (hBba q3 hq3 c4 hc4Ca).symm (hBba q3 hq3 c2 hc2) hB2.symm
      (hBab r2 hr2 d2 hd2Cb) (hBab p3 hp3m.1 d2 hd2Cb).symm (hBab p3 hp3m.1 d1 hd1Cb) (hBab r1 hr1 d1 hd1Cb).symm
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
    refine ⟨⟨hne_PC r1 (mem_union_left _ hr1) c1 (mem_union_left _ hc1), hne_PaPb r1 hr1 q1 hq1,
        hne_PC r1 (mem_union_left _ hr1) c3 (mem_union_left _ hc3Ca), hne_PaPb r1 hr1 q2 hq2,
        hne_PC r1 (mem_union_left _ hr1) c4 (mem_union_left _ hc4Ca), hne_PaPb r1 hr1 q3 hq3,
        hne_PC r1 (mem_union_left _ hr1) c2 (mem_union_left _ hc2), hr12,
        hne_PC r1 (mem_union_left _ hr1) d2 (mem_union_right _ hd2Cb), hp3m.2.2.symm,
        hne_PC r1 (mem_union_left _ hr1) d1 (mem_union_right _ hd1Cb)⟩,
      ⟨(hne_PC q1 (mem_union_right _ hq1) c1 (mem_union_left _ hc1)).symm, hc31.symm,
        (hne_PC q2 (mem_union_right _ hq2) c1 (mem_union_left _ hc1)).symm, hc41.symm,
        (hne_PC q3 (mem_union_right _ hq3) c1 (mem_union_left _ hc1)).symm, hc12,
        (hne_PC r2 (mem_union_left _ hr2) c1 (mem_union_left _ hc1)).symm, hne_CaCb c1 hc1 d2 hd2Cb,
        (hne_PC p3 (mem_union_left _ hp3m.1) c1 (mem_union_left _ hc1)).symm, hne_CaCb c1 hc1 d1 hd1Cb⟩,
      ⟨hne_PC q1 (mem_union_right _ hq1) c3 (mem_union_left _ hc3Ca), hq12,
        hne_PC q1 (mem_union_right _ hq1) c4 (mem_union_left _ hc4Ca), hq13,
        hne_PC q1 (mem_union_right _ hq1) c2 (mem_union_left _ hc2), (hne_PaPb r2 hr2 q1 hq1).symm,
        hne_PC q1 (mem_union_right _ hq1) d2 (mem_union_right _ hd2Cb), (hne_PaPb p3 hp3m.1 q1 hq1).symm,
        hne_PC q1 (mem_union_right _ hq1) d1 (mem_union_right _ hd1Cb)⟩,
      ⟨(hne_PC q2 (mem_union_right _ hq2) c3 (mem_union_left _ hc3Ca)).symm, hc34,
        (hne_PC q3 (mem_union_right _ hq3) c3 (mem_union_left _ hc3Ca)).symm, hc32,
        (hne_PC r2 (mem_union_left _ hr2) c3 (mem_union_left _ hc3Ca)).symm, hne_CaCb c3 hc3Ca d2 hd2Cb,
        (hne_PC p3 (mem_union_left _ hp3m.1) c3 (mem_union_left _ hc3Ca)).symm, hne_CaCb c3 hc3Ca d1 hd1Cb⟩,
      ⟨hne_PC q2 (mem_union_right _ hq2) c4 (mem_union_left _ hc4Ca), hq23,
        hne_PC q2 (mem_union_right _ hq2) c2 (mem_union_left _ hc2), (hne_PaPb r2 hr2 q2 hq2).symm,
        hne_PC q2 (mem_union_right _ hq2) d2 (mem_union_right _ hd2Cb), (hne_PaPb p3 hp3m.1 q2 hq2).symm,
        hne_PC q2 (mem_union_right _ hq2) d1 (mem_union_right _ hd1Cb)⟩,
      ⟨(hne_PC q3 (mem_union_right _ hq3) c4 (mem_union_left _ hc4Ca)).symm, hc42,
        (hne_PC r2 (mem_union_left _ hr2) c4 (mem_union_left _ hc4Ca)).symm, hne_CaCb c4 hc4Ca d2 hd2Cb,
        (hne_PC p3 (mem_union_left _ hp3m.1) c4 (mem_union_left _ hc4Ca)).symm, hne_CaCb c4 hc4Ca d1 hd1Cb⟩,
      ⟨hne_PC q3 (mem_union_right _ hq3) c2 (mem_union_left _ hc2), (hne_PaPb r2 hr2 q3 hq3).symm,
        hne_PC q3 (mem_union_right _ hq3) d2 (mem_union_right _ hd2Cb), (hne_PaPb p3 hp3m.1 q3 hq3).symm,
        hne_PC q3 (mem_union_right _ hq3) d1 (mem_union_right _ hd1Cb)⟩,
      ⟨(hne_PC r2 (mem_union_left _ hr2) c2 (mem_union_left _ hc2)).symm, hne_CaCb c2 hc2 d2 hd2Cb,
        (hne_PC p3 (mem_union_left _ hp3m.1) c2 (mem_union_left _ hc2)).symm, hne_CaCb c2 hc2 d1 hd1Cb⟩,
      ⟨hne_PC r2 (mem_union_left _ hr2) d2 (mem_union_right _ hd2Cb), hp3m.2.1.symm,
        hne_PC r2 (mem_union_left _ hr2) d1 (mem_union_right _ hd1Cb)⟩,
      ⟨(hne_PC p3 (mem_union_left _ hp3m.1) d2 (mem_union_right _ hd2Cb)).symm, hd12.symm⟩,
      hne_PC p3 (mem_union_left _ hp3m.1) d1 (mem_union_right _ hd1Cb)⟩

/-- Split helper: no blue edge in `P1 × C1` simultaneously with a blue edge in `P2 × C2`. -/
private lemma split_no_cross_wings_blue {R B : SimpleGraph V}
    (hRB : Disjoint R B) (hnoB : ¬ (cycleGraph 12 ⊑ B))
    {P1 P2 C1 C2 D1 D2 : Finset V}
    (hP1 : P1.card = 4) (hP2 : P2.card = 4) (hP12 : Disjoint P1 P2)
    (hC12 : Disjoint C1 C2) (hD12 : Disjoint (P1 ∪ P2) (C1 ∪ C2))
    (hD1sub : D1 ⊆ C1) (hD2sub : D2 ⊆ C2) (hD1 : 2 ≤ D1.card) (hD2 : 2 ≤ D2.card)
    (hR1 : ∀ s ∈ D1, ∀ p ∈ P1, R.Adj s p) (hR2 : ∀ s ∈ D2, ∀ p ∈ P2, R.Adj s p)
    (hB_P2C1 : ∀ p ∈ P2, ∀ c ∈ C1, B.Adj p c) (hB_P1C2 : ∀ p ∈ P1, ∀ c ∈ C2, B.Adj p c)
    {r1 c1 r2 c2 : V} (hr1 : r1 ∈ P1) (hc1 : c1 ∈ C1) (hr2 : r2 ∈ P2) (hc2 : c2 ∈ C2) :
    ¬ (B.Adj r1 c1 ∧ B.Adj r2 c2) := by
  rintro ⟨hB1, hB2⟩
  have hc1_notD1 : c1 ∉ D1 := fun h => SimpleGraph.disjoint_left.mp hRB r1 c1 (hR1 c1 h r1 hr1).symm hB1
  have hc2_notD2 : c2 ∉ D2 := fun h => SimpleGraph.disjoint_left.mp hRB r2 c2 (hR2 c2 h r2 hr2).symm hB2
  have hC1_ge3 : 3 ≤ C1.card := by
    have := card_le_card (insert_subset hc1 hD1sub); rw [card_insert_of_notMem hc1_notD1] at this; omega
  have hC2_ge3 : 3 ≤ C2.card := by
    have := card_le_card (insert_subset hc2 hD2sub); rw [card_insert_of_notMem hc2_notD2] at this; omega
  obtain ⟨p1, hp1', p2, hp2', hp12⟩ := one_lt_card.mp (by rw [card_erase_of_mem hr1, hP1]; omega : 1 < (P1.erase r1).card)
  obtain ⟨q1, hq1', q2, hq2', hq12⟩ := one_lt_card.mp (by rw [card_erase_of_mem hr2, hP2]; omega : 1 < (P2.erase r2).card)
  obtain ⟨c3, hc3', c4, hc4', hc34⟩ := one_lt_card.mp (by rw [card_erase_of_mem hc1]; omega : 1 < (C1.erase c1).card)
  obtain ⟨d3, hd3', d4, hd4', hd34⟩ := one_lt_card.mp (by rw [card_erase_of_mem hc2]; omega : 1 < (C2.erase c2).card)
  have hp1P : p1 ∈ P1 := erase_subset _ _ hp1'; have hp1r : p1 ≠ r1 := (mem_erase.mp hp1').1
  have hp2P : p2 ∈ P1 := erase_subset _ _ hp2'; have hp2r : p2 ≠ r1 := (mem_erase.mp hp2').1
  have hq1P : q1 ∈ P2 := erase_subset _ _ hq1'; have hq1r : q1 ≠ r2 := (mem_erase.mp hq1').1
  have hq2P : q2 ∈ P2 := erase_subset _ _ hq2'; have hq2r : q2 ≠ r2 := (mem_erase.mp hq2').1
  have hc3C : c3 ∈ C1 := erase_subset _ _ hc3'; have hc3c : c3 ≠ c1 := (mem_erase.mp hc3').1
  have hc4C : c4 ∈ C1 := erase_subset _ _ hc4'; have hc4c : c4 ≠ c1 := (mem_erase.mp hc4').1
  have hd3C : d3 ∈ C2 := erase_subset _ _ hd3'; have hd3c : d3 ≠ c2 := (mem_erase.mp hd3').1
  have hd4C : d4 ∈ C2 := erase_subset _ _ hd4'; have hd4c : d4 ≠ c2 := (mem_erase.mp hd4').1
  have hne_PP : ∀ x ∈ P1, ∀ y ∈ P2, x ≠ y := fun x hx y hy h => Finset.disjoint_left.mp hP12 hx (h ▸ hy)
  have hne_CC : ∀ x ∈ C1, ∀ y ∈ C2, x ≠ y := fun x hx y hy h => Finset.disjoint_left.mp hC12 hx (h ▸ hy)
  have hne_PC : ∀ x ∈ P1 ∪ P2, ∀ y ∈ C1 ∪ C2, x ≠ y := fun x hx y hy h => Finset.disjoint_left.mp hD12 hx (h ▸ hy)
  apply hnoB
  refine cycle12_of_12 r1 c1 q1 c3 q2 c4 r2 c2 p1 d3 p2 d4 ?_
    hB1 (hB_P2C1 q1 hq1P c1 hc1).symm (hB_P2C1 q1 hq1P c3 hc3C) (hB_P2C1 q2 hq2P c3 hc3C).symm
    (hB_P2C1 q2 hq2P c4 hc4C) (hB_P2C1 r2 hr2 c4 hc4C).symm hB2 (hB_P1C2 p1 hp1P c2 hc2).symm
    (hB_P1C2 p1 hp1P d3 hd3C) (hB_P1C2 p2 hp2P d3 hd3C).symm (hB_P1C2 p2 hp2P d4 hd4C) (hB_P1C2 r1 hr1 d4 hd4C).symm
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
  refine ⟨⟨hne_PC r1 (mem_union_left _ hr1) c1 (mem_union_left _ hc1), hne_PP r1 hr1 q1 hq1P,
      hne_PC r1 (mem_union_left _ hr1) c3 (mem_union_left _ hc3C), hne_PP r1 hr1 q2 hq2P,
      hne_PC r1 (mem_union_left _ hr1) c4 (mem_union_left _ hc4C), hne_PP r1 hr1 r2 hr2,
      hne_PC r1 (mem_union_left _ hr1) c2 (mem_union_right _ hc2), hp1r.symm,
      hne_PC r1 (mem_union_left _ hr1) d3 (mem_union_right _ hd3C), hp2r.symm,
      hne_PC r1 (mem_union_left _ hr1) d4 (mem_union_right _ hd4C)⟩,
    ⟨(hne_PC q1 (mem_union_right _ hq1P) c1 (mem_union_left _ hc1)).symm, hc3c.symm,
      (hne_PC q2 (mem_union_right _ hq2P) c1 (mem_union_left _ hc1)).symm, hc4c.symm,
      (hne_PC r2 (mem_union_right _ hr2) c1 (mem_union_left _ hc1)).symm, hne_CC c1 hc1 c2 hc2,
      (hne_PC p1 (mem_union_left _ hp1P) c1 (mem_union_left _ hc1)).symm, hne_CC c1 hc1 d3 hd3C,
      (hne_PC p2 (mem_union_left _ hp2P) c1 (mem_union_left _ hc1)).symm, hne_CC c1 hc1 d4 hd4C⟩,
    ⟨hne_PC q1 (mem_union_right _ hq1P) c3 (mem_union_left _ hc3C), hq12,
      hne_PC q1 (mem_union_right _ hq1P) c4 (mem_union_left _ hc4C), hq1r,
      hne_PC q1 (mem_union_right _ hq1P) c2 (mem_union_right _ hc2), (hne_PP p1 hp1P q1 hq1P).symm,
      hne_PC q1 (mem_union_right _ hq1P) d3 (mem_union_right _ hd3C), (hne_PP p2 hp2P q1 hq1P).symm,
      hne_PC q1 (mem_union_right _ hq1P) d4 (mem_union_right _ hd4C)⟩,
    ⟨(hne_PC q2 (mem_union_right _ hq2P) c3 (mem_union_left _ hc3C)).symm, hc34,
      (hne_PC r2 (mem_union_right _ hr2) c3 (mem_union_left _ hc3C)).symm, hne_CC c3 hc3C c2 hc2,
      (hne_PC p1 (mem_union_left _ hp1P) c3 (mem_union_left _ hc3C)).symm, hne_CC c3 hc3C d3 hd3C,
      (hne_PC p2 (mem_union_left _ hp2P) c3 (mem_union_left _ hc3C)).symm, hne_CC c3 hc3C d4 hd4C⟩,
    ⟨hne_PC q2 (mem_union_right _ hq2P) c4 (mem_union_left _ hc4C), hq2r,
      hne_PC q2 (mem_union_right _ hq2P) c2 (mem_union_right _ hc2), (hne_PP p1 hp1P q2 hq2P).symm,
      hne_PC q2 (mem_union_right _ hq2P) d3 (mem_union_right _ hd3C), (hne_PP p2 hp2P q2 hq2P).symm,
      hne_PC q2 (mem_union_right _ hq2P) d4 (mem_union_right _ hd4C)⟩,
    ⟨(hne_PC r2 (mem_union_right _ hr2) c4 (mem_union_left _ hc4C)).symm, hne_CC c4 hc4C c2 hc2,
      (hne_PC p1 (mem_union_left _ hp1P) c4 (mem_union_left _ hc4C)).symm, hne_CC c4 hc4C d3 hd3C,
      (hne_PC p2 (mem_union_left _ hp2P) c4 (mem_union_left _ hc4C)).symm, hne_CC c4 hc4C d4 hd4C⟩,
    ⟨hne_PC r2 (mem_union_right _ hr2) c2 (mem_union_right _ hc2), (hne_PP p1 hp1P r2 hr2).symm,
      hne_PC r2 (mem_union_right _ hr2) d3 (mem_union_right _ hd3C), (hne_PP p2 hp2P r2 hr2).symm,
      hne_PC r2 (mem_union_right _ hr2) d4 (mem_union_right _ hd4C)⟩,
    ⟨(hne_PC p1 (mem_union_left _ hp1P) c2 (mem_union_right _ hc2)).symm, hd3c.symm,
      (hne_PC p2 (mem_union_left _ hp2P) c2 (mem_union_right _ hc2)).symm, hd4c.symm⟩,
    ⟨hne_PC p1 (mem_union_left _ hp1P) d3 (mem_union_right _ hd3C), hp12,
      hne_PC p1 (mem_union_left _ hp1P) d4 (mem_union_right _ hd4C)⟩,
    ⟨(hne_PC p2 (mem_union_left _ hp2P) d3 (mem_union_right _ hd3C)).symm, hd34⟩,
    hne_PC p2 (mem_union_left _ hp2P) d4 (mem_union_right _ hd4C)⟩

/-- **Split Case (§7.2, lines 1863-1867):**
    Any 9-row split (`P1, P2, w0` on `Rows.erase r_omit`, `D0 ⊆ U` of size 6 splitting `≥ 2` in each wing)
    produces `SelectionOutcome R B Rows U ∨ SelectionOutcome B R Rows U`! -/
private lemma selection_split {R B : SimpleGraph V}
    (hRB : Disjoint R B) {Rows U P1 P2 D0 : Finset V} {r_omit w0 : V}
    (hRows : Rows.card = 10) (hU : U.card = 12) (hdisj : Disjoint Rows U)
    (hcross : ∀ r ∈ Rows, ∀ y ∈ U, R.Adj r y ∨ B.Adj r y)
    (hnoR : ¬ (cycleGraph 12 ⊑ R)) (hnoB : ¬ (cycleGraph 12 ⊑ B))
    (hr_omit : r_omit ∈ Rows)
    (hP1s : P1 ⊆ Rows.erase r_omit) (hP2s : P2 ⊆ Rows.erase r_omit) (hw0 : w0 ∈ Rows.erase r_omit)
    (hP1 : P1.card = 4) (hP2 : P2.card = 4) (hP12 : Disjoint P1 P2)
    (hw1 : w0 ∉ P1) (hw2 : w0 ∉ P2)
    (hD0U : D0 ⊆ U) (hD0 : D0.card = 6)
    (hsp : ∀ a ∈ D0, (Rows.erase r_omit).filter (R.Adj a) = insert w0 P1 ∨
      (Rows.erase r_omit).filter (R.Adj a) = insert w0 P2)
    (hA1 : 2 ≤ (D0.filter fun a => (Rows.erase r_omit).filter (R.Adj a) = insert w0 P1).card)
    (hA2 : 2 ≤ (D0.filter fun a => (Rows.erase r_omit).filter (R.Adj a) = insert w0 P2).card) :
    SelectionOutcome R B Rows U ∨ SelectionOutcome B R Rows U := by
  set Rows9 := Rows.erase r_omit
  have hR9 : Rows9.card = 9 := by rw [card_erase_of_mem hr_omit, hRows]
  have hw0_notU : w0 ∉ P1 ∪ P2 := fun h => by rcases mem_union.mp h with h1 | h2 <;> [exact hw1 h1; exact hw2 h2]
  have hR9_eq : insert w0 (P1 ∪ P2) = Rows9 := by
    apply eq_of_subset_of_card_le (insert_subset hw0 (union_subset hP1s hP2s))
    rw [card_insert_of_notMem hw0_notU, card_union_of_disjoint hP12, hP1, hP2, hR9]
  set D1 := D0.filter fun a => Rows9.filter (R.Adj a) = insert w0 P1
  set D2 := D0.filter fun a => Rows9.filter (R.Adj a) = insert w0 P2
  have hD12_disj : Disjoint D1 D2 := Finset.disjoint_left.mpr fun a h1 h2 => by
    have hEq : insert w0 P1 = insert w0 P2 := (mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2
    obtain ⟨p, hp⟩ := card_pos.mp (by omega : 0 < P1.card)
    have hp2 : p ∈ insert w0 P2 := hEq ▸ mem_insert_of_mem hp
    rcases mem_insert.mp hp2 with rfl | hp2'
    · exact hw1 hp
    · exact Finset.disjoint_left.mp hP12 hp hp2'
  have hD12_un : D1 ∪ D2 = D0 := by
    ext a; simp only [D1, D2, mem_union, mem_filter]
    exact ⟨fun h => h.elim And.left And.left, fun ha => (hsp a ha).imp (fun h => ⟨ha, h⟩) (fun h => ⟨ha, h⟩)⟩
  have hD12_sum : D1.card + D2.card = 6 := by rw [← card_union_of_disjoint hD12_disj, hD12_un, hD0]
  have hfull1 : ∀ s ∈ D1, ∀ r ∈ insert w0 P1, R.Adj s r := fun s hs r hr => by
    have := (mem_filter.mp hs).2; rw [← this] at hr; exact (mem_filter.mp hr).2
  have hfull2 : ∀ s ∈ D2, ∀ r ∈ insert w0 P2, R.Adj s r := fun s hs r hr => by
    have := (mem_filter.mp hs).2; rw [← this] at hr; exact (mem_filter.mp hr).2
  -- Step 1 (line 1863): NO label `y ∈ U` sees BOTH `P1` and `P2` in RED!
  have hno_both : ∀ y ∈ U, ∀ p1 ∈ P1, ∀ p2 ∈ P2, ¬ (R.Adj y p1 ∧ R.Adj y p2) := by
    intro y hyU p1 hp1 p2 hp2 ⟨hR1, hR2⟩
    by_cases hyD0 : y ∈ D0
    · rcases hsp y hyD0 with h1 | h2
      · have hm : p2 ∈ Rows9.filter (R.Adj y) := mem_filter.mpr ⟨hP2s hp2, hR2⟩
        rw [h1] at hm; rcases mem_insert.mp hm with rfl | hm'
        · exact hw2 hp2
        · exact Finset.disjoint_left.mp hP12 hm' hp2
      · have hm : p1 ∈ Rows9.filter (R.Adj y) := mem_filter.mpr ⟨hP1s hp1, hR1⟩
        rw [h2] at hm; rcases mem_insert.mp hm with rfl | hm'
        · exact hw1 hp1
        · exact Finset.disjoint_left.mp hP12 hp1 hm'
    · obtain ⟨d_drop, hd_drop⟩ := card_pos.mp (by omega : 0 < D1.card)
      let S1 := D1.erase d_drop
      have hS1_pos : 1 ≤ S1.card := by rw [card_erase_of_mem hd_drop]; omega
      have hS1_sum : S1.card + D2.card = 5 := by rw [card_erase_of_mem hd_drop]; omega
      exact hnoR (split_bridge_cycle hP1 hP2 hP12 hw1 hw2
        (hD12_disj.mono_left (erase_subset _ _)) hS1_pos (by omega) hS1_sum
        (hR9_eq.symm ▸ hdisj.mono (erase_subset _ _) (insert_subset hyU (union_subset
          ((erase_subset _ _).trans ((filter_subset _ _).trans hD0U)) ((filter_subset _ _).trans hD0U))))
        (fun h => hyD0 ((filter_subset _ _) (erase_subset _ _ h)))
        (fun h => hyD0 ((filter_subset _ _) h))
        (fun s hs => hfull1 s (erase_subset _ _ hs)) hfull2 hp1 hp2 hR1 hR2)
  -- Step 2 (line 1865): Partition `U` into `C1, C2`.
  let C2 := U.filter fun y => ∃ p2 ∈ P2, R.Adj y p2
  let C1 := U \ C2
  have hC12_disj : Disjoint C1 C2 := disjoint_sdiff.symm
  have hC12_un : C1 ∪ C2 = U := sdiff_union_of_subset (filter_subset _ _)
  have hC12_sum : C1.card + C2.card = 12 := by rw [← card_union_of_disjoint hC12_disj, hC12_un, hU]
  have hD1_sub : D1 ⊆ C1 := fun s hs => by
    have hsU : s ∈ U := hD0U (filter_subset _ _ hs)
    refine mem_sdiff.mpr ⟨hsU, fun h => ?_⟩
    obtain ⟨_, p2, hp2, hR2⟩ := mem_filter.mp h
    obtain ⟨p1, hp1⟩ := card_pos.mp (by omega : 0 < P1.card)
    exact hno_both s hsU p1 hp1 p2 hp2 ⟨hfull1 s hs p1 (mem_insert_of_mem hp1), hR2⟩
  have hD2_sub : D2 ⊆ C2 := fun s hs => by
    obtain ⟨p2, hp2⟩ := card_pos.mp (by omega : 0 < P2.card)
    exact mem_filter.mpr ⟨hD0U (filter_subset _ _ hs), p2, hp2, hfull2 s hs p2 (mem_insert_of_mem hp2)⟩
  have hC1_ge2 : 2 ≤ C1.card := hA1.trans (card_le_card hD1_sub)
  have hC2_ge2 : 2 ≤ C2.card := hA2.trans (card_le_card hD2_sub)
  have hB_P2C1 : ∀ p ∈ P2, ∀ c ∈ C1, B.Adj p c := fun p hp c hc => by
    refine (hcross p (erase_subset _ _ (hP2s hp)) c (sdiff_subset hc)).resolve_left fun hR => ?_
    exact (mem_sdiff.mp hc).2 (mem_filter.mpr ⟨sdiff_subset hc, p, hp, hR.symm⟩)
  have hB_P1C2 : ∀ p ∈ P1, ∀ c ∈ C2, B.Adj p c := fun p hp c hc => by
    obtain ⟨hcU, p2, hp2, hR2⟩ := mem_filter.mp hc
    exact (hcross p (erase_subset _ _ (hP1s hp)) c hcU).resolve_left fun hR =>
      hno_both c hcU p hp p2 hp2 ⟨hR.symm, hR2⟩
  -- Step 3: Global own-wing star via `bip_star_of_no_matching`!
  let Eown : V → V → Prop := fun r c => (r ∈ P1 ∧ c ∈ C1 ∧ B.Adj r c) ∨ (r ∈ P2 ∧ c ∈ C2 ∧ B.Adj r c)
  have hD12_all : Disjoint (P1 ∪ P2) (C1 ∪ C2) :=
    hdisj.mono (union_subset (hP1s.trans (erase_subset _ _)) (hP2s.trans (erase_subset _ _))) (hC12_un ▸ Subset.rfl)
  have hno_cross : ∀ r1 ∈ P1, ∀ c1 ∈ C1, ∀ r2 ∈ P2, ∀ c2 ∈ C2, ¬ (B.Adj r1 c1 ∧ B.Adj r2 c2) :=
    fun r1 hr1 c1 hc1 r2 hr2 c2 hc2 =>
      split_no_cross_wings_blue hRB hnoB hP1 hP2 hP12 hC12_disj hD12_all hD1_sub hD2_sub hA1 hA2
        (fun s hs p hp => hfull1 s hs p (mem_insert_of_mem hp))
        (fun s hs p hp => hfull2 s hs p (mem_insert_of_mem hp))
        hB_P2C1 hB_P1C2 hr1 hc1 hr2 hc2
  have hno_own_match : ∀ a1 ∈ P1 ∪ P2, ∀ a2 ∈ P1 ∪ P2, ∀ b1 ∈ U, ∀ b2 ∈ U,
      a1 ≠ a2 → b1 ≠ b2 → ¬ (Eown a1 b1 ∧ Eown a2 b2) := by
    intro a1 _ a2 _ b1 _ b2 _ ha12 hb12 ⟨h1, h2⟩
    rcases h1 with ⟨ha1, hb1, hB1⟩ | ⟨ha1, hb1, hB1⟩ <;> rcases h2 with ⟨ha2, hb2, hB2⟩ | ⟨ha2, hb2, hB2⟩
    · exact split_no_same_wing_blue hRB hnoB hP1 hP2 hP12 hC12_disj hC12_sum hC2_ge2 hD12_all
        hD1_sub hA1 (fun s hs p hp => hfull1 s hs p (mem_insert_of_mem hp)) hB_P2C1 hB_P1C2
        ha1 ha2 hb1 hb2 ha12 hb12 ⟨hB1, hB2⟩
    · exact hno_cross a1 ha1 b1 hb1 a2 ha2 b2 hb2 ⟨hB1, hB2⟩
    · exact hno_cross a2 ha2 b2 hb2 a1 ha1 b1 hb1 ⟨hB2, hB1⟩
    · exact split_no_same_wing_blue hRB hnoB hP2 hP1 hP12.symm hC12_disj.symm (by omega) hC1_ge2
        (by rw [union_comm P2 P1, union_comm C2 C1]; exact hD12_all)
        hD2_sub hA2 (fun s hs p hp => hfull2 s hs p (mem_insert_of_mem hp)) hB_P1C2 hB_P2C1
        ha1 ha2 hb1 hb2 ha12 hb12 ⟨hB1, hB2⟩
  -- Extract a 6-set `D ⊆ U` and wings `(Pa, Pb)` (`Pa ∪ Pb = P1 ∪ P2`) with `Pb × D` FULL BLUE
  -- and at least 3 rows of `Pa` FULL RED on `D`!
  have hex_good_D : ∃ (Pa Pb D : Finset V) (pstar : V),
      Pa.card = 4 ∧ Pb.card = 4 ∧ Disjoint Pa Pb ∧ Pa ∪ Pb = P1 ∪ P2 ∧
      D ⊆ U ∧ D.card = 6 ∧ pstar ∈ Pa ∧
      (∀ p ∈ Pb, ∀ y ∈ D, B.Adj p y) ∧
      (∀ p ∈ Pa, p ≠ pstar → ∀ y ∈ D, R.Adj p y) := by
    have hfinish : ∀ (Pa Pb Ca : Finset V),
        Pa.card = 4 → Pb.card = 4 → Disjoint Pa Pb → Pa ∪ Pb = P1 ∪ P2 →
        Ca ⊆ U → 6 ≤ Ca.card → (∀ p ∈ Pb, ∀ y ∈ Ca, B.Adj p y) →
        (∃ D ⊆ Ca, D.card = 6 ∧ ∃ pstar ∈ Pa, ∀ p ∈ Pa, p ≠ pstar → ∀ y ∈ D, R.Adj p y) →
        ∃ (Pa Pb D : Finset V) (pstar : V),
          Pa.card = 4 ∧ Pb.card = 4 ∧ Disjoint Pa Pb ∧ Pa ∪ Pb = P1 ∪ P2 ∧
          D ⊆ U ∧ D.card = 6 ∧ pstar ∈ Pa ∧
          (∀ p ∈ Pb, ∀ y ∈ D, B.Adj p y) ∧ (∀ p ∈ Pa, p ≠ pstar → ∀ y ∈ D, R.Adj p y) := by
      intro Pa Pb Ca hPa hPb hPab hUn hCaU _ hBopp ⟨D, hDCa, hD6, pstar, hpstar, hRown⟩
      exact ⟨Pa, Pb, D, pstar, hPa, hPb, hPab, hUn, hDCa.trans hCaU, hD6, hpstar,
        fun p hp y hy => hBopp p hp y (hDCa hy), hRown⟩
    have hstar := bip_star_of_no_matching hno_own_match
    -- Choose the wing `(Pa, Pb, Ca)` with `|Ca| ≥ 6` and if `|Ca| = 6` then `Pa × Ca` has ZERO blue edges!
    have hPaR : ∀ (Pa : Finset V) (p : V) (y : V), Pa ⊆ P1 ∪ P2 → p ∈ Pa → y ∈ U → ¬ B.Adj p y → R.Adj p y := by
      intro Pa p y hSub hp hy hnB
      have hp9 : p ∈ Rows9 := by
        rcases mem_union.mp (hSub hp) with h1 | h2; exact hP1s h1; exact hP2s h2
      exact (hcross p (erase_subset _ _ hp9) y hy).resolve_right hnB
    by_cases hC1_ge7 : 7 ≤ C1.card
    · refine hfinish P1 P2 C1 hP1 hP2 hP12 rfl sdiff_subset (by omega) hB_P2C1 ?_
      rcases hstar with hemp | ⟨r0, _, hrow⟩ | ⟨c0, _, hcol⟩
      · obtain ⟨D, hDC, hD6⟩ := exists_subset_card_eq (by omega : 6 ≤ C1.card)
        obtain ⟨pstar, hpstar⟩ := card_pos.mp (by omega : 0 < P1.card)
        exact ⟨D, hDC, hD6, pstar, hpstar, fun p hp _ y hy => hPaR P1 p y subset_union_left hp (sdiff_subset (hDC hy))
          fun hB => hemp p (mem_union_left _ hp) y (sdiff_subset (hDC hy)) (Or.inl ⟨hp, hDC hy, hB⟩)⟩
      · obtain ⟨D, hDC, hD6⟩ := exists_subset_card_eq (by omega : 6 ≤ C1.card)
        by_cases hr0P1 : r0 ∈ P1
        · exact ⟨D, hDC, hD6, r0, hr0P1, fun p hp hne y hy => hPaR P1 p y subset_union_left hp (sdiff_subset (hDC hy))
            fun hB => hne (hrow p (mem_union_left _ hp) y (sdiff_subset (hDC hy)) (Or.inl ⟨hp, hDC hy, hB⟩))⟩
        · obtain ⟨pstar, hpstar⟩ := card_pos.mp (by omega : 0 < P1.card)
          exact ⟨D, hDC, hD6, pstar, hpstar, fun p hp _ y hy => hPaR P1 p y subset_union_left hp (sdiff_subset (hDC hy))
            fun hB => hr0P1 (hrow p (mem_union_left _ hp) y (sdiff_subset (hDC hy)) (Or.inl ⟨hp, hDC hy, hB⟩) ▸ hp)⟩
      · obtain ⟨D, hDC, hD6⟩ := exists_subset_card_eq (s := C1.erase c0) (n := 6)
          (by by_cases hm : c0 ∈ C1; rw [card_erase_of_mem hm]; omega; rw [erase_eq_of_notMem hm]; omega)
        obtain ⟨pstar, hpstar⟩ := card_pos.mp (by omega : 0 < P1.card)
        exact ⟨D, hDC.trans (erase_subset _ _), hD6, pstar, hpstar, fun p hp _ y hy =>
          hPaR P1 p y subset_union_left hp (sdiff_subset (erase_subset _ _ (hDC hy))) fun hB =>
            (mem_erase.mp (hDC hy)).1 (hcol p (mem_union_left _ hp) y (sdiff_subset (erase_subset _ _ (hDC hy))) (Or.inl ⟨hp, erase_subset _ _ (hDC hy), hB⟩))⟩
    · by_cases hC2_ge7 : 7 ≤ C2.card
      · refine hfinish P2 P1 C2 hP2 hP1 hP12.symm (union_comm P2 P1) (filter_subset _ _) (by omega) hB_P1C2 ?_
        rcases hstar with hemp | ⟨r0, _, hrow⟩ | ⟨c0, _, hcol⟩
        · obtain ⟨D, hDC, hD6⟩ := exists_subset_card_eq (by omega : 6 ≤ C2.card)
          obtain ⟨pstar, hpstar⟩ := card_pos.mp (by omega : 0 < P2.card)
          exact ⟨D, hDC, hD6, pstar, hpstar, fun p hp _ y hy => hPaR P2 p y subset_union_right hp (filter_subset _ _ (hDC hy))
            fun hB => hemp p (mem_union_right _ hp) y (filter_subset _ _ (hDC hy)) (Or.inr ⟨hp, hDC hy, hB⟩)⟩
        · obtain ⟨D, hDC, hD6⟩ := exists_subset_card_eq (by omega : 6 ≤ C2.card)
          by_cases hr0P2 : r0 ∈ P2
          · exact ⟨D, hDC, hD6, r0, hr0P2, fun p hp hne y hy => hPaR P2 p y subset_union_right hp (filter_subset _ _ (hDC hy))
              fun hB => hne (hrow p (mem_union_right _ hp) y (filter_subset _ _ (hDC hy)) (Or.inr ⟨hp, hDC hy, hB⟩))⟩
          · obtain ⟨pstar, hpstar⟩ := card_pos.mp (by omega : 0 < P2.card)
            exact ⟨D, hDC, hD6, pstar, hpstar, fun p hp _ y hy => hPaR P2 p y subset_union_right hp (filter_subset _ _ (hDC hy))
              fun hB => hr0P2 (hrow p (mem_union_right _ hp) y (filter_subset _ _ (hDC hy)) (Or.inr ⟨hp, hDC hy, hB⟩) ▸ hp)⟩
        · obtain ⟨D, hDC, hD6⟩ := exists_subset_card_eq (s := C2.erase c0) (n := 6)
            (by by_cases hm : c0 ∈ C2; rw [card_erase_of_mem hm]; omega; rw [erase_eq_of_notMem hm]; omega)
          obtain ⟨pstar, hpstar⟩ := card_pos.mp (by omega : 0 < P2.card)
          exact ⟨D, hDC.trans (erase_subset _ _), hD6, pstar, hpstar, fun p hp _ y hy =>
            hPaR P2 p y subset_union_right hp (filter_subset _ _ (erase_subset _ _ (hDC hy))) fun hB =>
              (mem_erase.mp (hDC hy)).1 (hcol p (mem_union_right _ hp) y (filter_subset _ _ (erase_subset _ _ (hDC hy))) (Or.inr ⟨hp, erase_subset _ _ (hDC hy), hB⟩))⟩
      · -- Tie `|C1| = 6` and `|C2| = 6`: at least one of `P1 × C1` or `P2 × C2` has ZERO blue edges!
        have hC1_6 : C1.card = 6 := by omega
        have hC2_6 : C2.card = 6 := by omega
        by_cases hB1_ex : ∃ p ∈ P1, ∃ c ∈ C1, B.Adj p c
        · -- Then `P2 × C2` has ZERO blue edges (by `hno_cross`)!
          obtain ⟨p0, hp0, c0, hc0, hB0⟩ := hB1_ex
          obtain ⟨pstar, hpstar⟩ := card_pos.mp (by omega : 0 < P2.card)
          exact hfinish P2 P1 C2 hP2 hP1 hP12.symm (union_comm P2 P1) (filter_subset _ _) (by omega) hB_P1C2
            ⟨C2, Subset.rfl, hC2_6, pstar, hpstar, fun p hp _ y hy =>
              hPaR P2 p y subset_union_right hp (filter_subset _ _ hy) fun hB =>
                hno_cross p0 hp0 c0 hc0 p hp y hy ⟨hB0, hB⟩⟩
        · -- `P1 × C1` has ZERO blue edges!
          push Not at hB1_ex
          obtain ⟨pstar, hpstar⟩ := card_pos.mp (by omega : 0 < P1.card)
          exact hfinish P1 P2 C1 hP1 hP2 hP12 rfl sdiff_subset (by omega) hB_P2C1
            ⟨C1, Subset.rfl, hC1_6, pstar, hpstar, fun p hp _ y hy =>
              hPaR P1 p y subset_union_left hp (sdiff_subset hy) (hB1_ex p hp y hy)⟩
  obtain ⟨Pa, Pb, D, pstar, hPa4, hPb4, hPab, hPabUn, hDU, hD6, hpstarPa, hB_PbD, hR_PaD⟩ := hex_good_D
  have hw0_notPa : w0 ∉ Pa := fun h => hw0_notU (hPabUn ▸ mem_union_left _ h)
  have hw0_notPb : w0 ∉ Pb := fun h => hw0_notU (hPabUn ▸ mem_union_right _ h)
  have hr_notPa : r_omit ∉ Pa := fun h => by
    rcases mem_union.mp (hPabUn ▸ mem_union_left _ h) with h1 | h2
    · exact (mem_erase.mp (hP1s h1)).1 rfl
    · exact (mem_erase.mp (hP2s h2)).1 rfl
  have hr_notPb : r_omit ∉ Pb := fun h => by
    rcases mem_union.mp (hPabUn ▸ mem_union_right _ h) with h1 | h2
    · exact (mem_erase.mp (hP1s h1)).1 rfl
    · exact (mem_erase.mp (hP2s h2)).1 rfl
  have hwr_ne : w0 ≠ r_omit := (mem_erase.mp hw0).1
  -- Step 4 (line 1867): Check whether either `w0` or `r_omit` sees `≥ 3` of `D` in BLUE!
  have hS1_helper : ∀ r_b r_other : V,
      (r_b = w0 ∧ r_other = r_omit) ∨ (r_b = r_omit ∧ r_other = w0) →
      3 ≤ (D.filter (B.Adj r_b)).card →
      SelectionOutcome B R Rows U := by
    intro r_b r_other hpair hrb3
    have hrb_notPb : r_b ∉ Pb := by rcases hpair with ⟨rfl, _⟩ | ⟨rfl, _⟩; exact hw0_notPb; exact hr_notPb
    have hro_notPa : r_other ∉ Pa := by rcases hpair with ⟨_, rfl⟩ | ⟨_, rfl⟩; exact hr_notPa; exact hw0_notPa
    have hrb_notPa : r_b ∉ Pa := by rcases hpair with ⟨rfl, _⟩ | ⟨rfl, _⟩; exact hw0_notPa; exact hr_notPa
    have hro_notPb : r_other ∉ Pb := by rcases hpair with ⟨_, rfl⟩ | ⟨_, rfl⟩; exact hr_notPb; exact hw0_notPb
    have hne_bo : r_b ≠ r_other := by rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hwr_ne; exact hwr_ne.symm
    let Pnew := insert r_b Pb
    let Qnew := insert r_other Pa
    have hPnew5 : Pnew.card = 5 := by rw [card_insert_of_notMem hrb_notPb, hPb4]
    have hQnew5 : Qnew.card = 5 := by rw [card_insert_of_notMem hro_notPa, hPa4]
    have hDPQnew : Disjoint Pnew Qnew := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      rcases mem_insert.mp hx1 with rfl | hxPb <;> rcases mem_insert.mp hx2 with h | hxPa
      · exact hne_bo h
      · exact hrb_notPa hxPa
      · exact hro_notPb (h ▸ hxPb)
      · exact Finset.disjoint_left.mp hPab hxPa hxPb
    have hPQnew : Pnew ∪ Qnew = Rows := by
      ext x; simp only [Pnew, Qnew, mem_union, mem_insert]
      have hx9 : x ∈ P1 ∪ P2 ↔ x ∈ Pa ∪ Pb := by rw [hPabUn]
      have hRx : x ∈ Rows ↔ x = r_omit ∨ x = w0 ∨ x ∈ Pa ∪ Pb := by
        constructor
        · intro hxR
          by_cases h1 : x = r_omit
          · exact Or.inl h1
          · have hxR9 : x ∈ Rows9 := mem_erase.mpr ⟨h1, hxR⟩
            rw [← hR9_eq] at hxR9
            rcases mem_insert.mp hxR9 with h2 | h3
            · exact Or.inr (Or.inl h2)
            · exact Or.inr (Or.inr (hx9.mp h3))
        · rintro (rfl | rfl | h3)
          · exact hr_omit
          · exact erase_subset _ _ hw0
          · rcases mem_union.mp (hx9.mpr h3) with h1 | h2
            · exact erase_subset _ _ (hP1s h1)
            · exact erase_subset _ _ (hP2s h2)
      rw [hRx, mem_union]
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · constructor
        · rintro ((rfl | hb) | (rfl | ha))
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inr hb))
          · exact Or.inl rfl
          · exact Or.inr (Or.inr (Or.inl ha))
        · rintro (rfl | rfl | (ha | hb))
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl (Or.inl rfl)
          · exact Or.inr (Or.inr ha)
          · exact Or.inl (Or.inr hb)
      · constructor
        · rintro ((rfl | hb) | (rfl | ha))
          · exact Or.inl rfl
          · exact Or.inr (Or.inr (Or.inr hb))
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inl ha))
        · rintro (rfl | rfl | (ha | hb))
          · exact Or.inl (Or.inl rfl)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr ha)
          · exact Or.inl (Or.inr hb)
    have hdegD_B4 : ∀ y ∈ D, 4 ≤ (Pnew.filter fun p => B.Adj p y).card := fun y hy => by
      have hsub : Pb ⊆ Pnew.filter fun p => B.Adj p y := fun p hp =>
        mem_filter.mpr ⟨mem_insert_of_mem hp, hB_PbD p hp y hy⟩
      have := card_le_card hsub; omega
    have hpathsB : ∀ (y1 : V) (hy1 : y1 ∈ D) (y2 : V) (hy2 : y2 ∈ D), y1 ≠ y2 →
        HasBipPath (fun (p : Pnew) (y : D) => B.Adj p.1 y.1) 5 ⟨y1, hy1⟩ ⟨y2, hy2⟩ := by
      intro y1 hy1 y2 hy2 hy12
      refine bipPath_of_four_regular_one_deg3 hPnew5 hD6 (mem_insert_self _ _) ?_ hrb3 hdegD_B4 hy1 hy2 hy12
      intro p hp hne
      have hpPb : p ∈ Pb := (mem_insert.mp hp).resolve_left hne
      rw [filter_true_of_mem (fun y hy => hB_PbD p hpPb y hy), hD6]; omega
    refine selection_of_all_red_paths hRB.symm hdisj
      (fun r hr y hy => (hcross r hr y hy).symm) hnoB hnoR hPnew5 hQnew5 hDPQnew hPQnew hDU hD6 hpathsB
      (fun y hy => by
        have hEq : Pnew.filter (B.Adj y) = Pnew.filter fun p => B.Adj p y := by
          ext p; simp only [mem_filter]; exact ⟨fun ⟨hp, h⟩ => ⟨hp, h.symm⟩, fun ⟨hp, h⟩ => ⟨hp, h.symm⟩⟩
        rw [hEq]; have := hdegD_B4 y hy; omega) ?_
    intro u huD _
    right
    refine ⟨r_b, mem_insert_self _ _, fun p hp hne h hh => hB_PbD p ((mem_insert.mp hp).resolve_left hne) h (erase_subset _ _ hh), ?_⟩
    have hEq : (D.erase u).filter (B.Adj r_b) = (D.filter (B.Adj r_b)).erase u := by
      ext h; simp only [mem_filter, mem_erase]
      exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
    rw [hEq]
    by_cases hm : u ∈ D.filter (B.Adj r_b)
    · rw [card_erase_of_mem hm]; omega
    · rw [erase_eq_of_notMem hm]; omega
  by_cases hw0_B3 : 3 ≤ (D.filter (B.Adj w0)).card
  · exact Or.inr (hS1_helper w0 r_omit (Or.inl ⟨rfl, rfl⟩) hw0_B3)
  · by_cases hr_B3 : 3 ≤ (D.filter (B.Adj r_omit)).card
    · exact Or.inr (hS1_helper r_omit w0 (Or.inr ⟨rfl, rfl⟩) hr_B3)
    · -- Subcase S2: BOTH `w0` and `r_omit` have `≥ 4` red contacts in `D`!
      left
      have hw0_R4 : 4 ≤ (D.filter (R.Adj w0)).card := by
        have := card_filter_R_add_B hRB (S := D) (u := w0) fun y hy => hcross w0 (erase_subset _ _ hw0) y (hDU hy)
        omega
      have hr_R4 : 4 ≤ (D.filter (R.Adj r_omit)).card := by
        have := card_filter_R_add_B hRB (S := D) (u := r_omit) fun y hy => hcross r_omit hr_omit y (hDU hy)
        omega
      let Pnew := insert w0 (insert r_omit (Pa.erase pstar))
      let Qnew := insert pstar Pb
      have hpstar_notPb : pstar ∉ Pb := Finset.disjoint_left.mp hPab hpstarPa
      have hQnew5 : Qnew.card = 5 := by rw [card_insert_of_notMem hpstar_notPb, hPb4]
      have hPnew5 : Pnew.card = 5 := by
        rw [card_insert_of_notMem (by simp [hwr_ne, hw0_notPa]),
            card_insert_of_notMem (fun h => hr_notPa (erase_subset _ _ h)),
            card_erase_of_mem hpstarPa, hPa4]
      have hDPQnew : Disjoint Pnew Qnew := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        rcases mem_insert.mp hx2 with rfl | hxPb
        · rcases mem_insert.mp hx1 with h | hx1'
          · exact hw0_notPa (h ▸ hpstarPa)
          · rcases mem_insert.mp hx1' with h | hx1''
            · exact hr_notPa (h ▸ hpstarPa)
            · exact (mem_erase.mp hx1'').1 rfl
        · rcases mem_insert.mp hx1 with rfl | hx1'
          · exact hw0_notPb hxPb
          · rcases mem_insert.mp hx1' with rfl | hx1''
            · exact hr_notPb hxPb
            · exact Finset.disjoint_left.mp hPab (erase_subset _ _ hx1'') hxPb
      have hPQnew : Pnew ∪ Qnew = Rows := by
        ext x; simp only [Pnew, Qnew, mem_union, mem_insert, mem_erase]
        have hx9 : x ∈ P1 ∪ P2 ↔ x ∈ Pa ∪ Pb := by rw [hPabUn]
        have hRx : x ∈ Rows ↔ x = r_omit ∨ x = w0 ∨ x ∈ Pa ∪ Pb := by
          constructor
          · intro hxR
            by_cases h1 : x = r_omit
            · exact Or.inl h1
            · have hxR9 : x ∈ Rows9 := mem_erase.mpr ⟨h1, hxR⟩
              rw [← hR9_eq] at hxR9
              rcases mem_insert.mp hxR9 with h2 | h3
              · exact Or.inr (Or.inl h2)
              · exact Or.inr (Or.inr (hx9.mp h3))
          · rintro (rfl | rfl | h3)
            · exact hr_omit
            · exact erase_subset _ _ hw0
            · rcases mem_union.mp (hx9.mpr h3) with h1 | h2
              · exact erase_subset _ _ (hP1s h1)
              · exact erase_subset _ _ (hP2s h2)
        rw [hRx, mem_union]
        by_cases hxp : x = pstar
        · subst hxp; simp [hpstarPa]
        · constructor
          · rintro ((rfl | rfl | ⟨_, ha⟩) | (h | hb))
            · exact Or.inr (Or.inl rfl)
            · exact Or.inl rfl
            · exact Or.inr (Or.inr (Or.inl ha))
            · exact (hxp h).elim
            · exact Or.inr (Or.inr (Or.inr hb))
          · rintro (rfl | rfl | (ha | hb))
            · exact Or.inl (Or.inr (Or.inl rfl))
            · exact Or.inl (Or.inl rfl)
            · exact Or.inl (Or.inr (Or.inr ⟨hxp, ha⟩))
            · exact Or.inr (Or.inr hb)
      have hdegP_R4 : ∀ p ∈ Pnew, 4 ≤ (D.filter (R.Adj p)).card := by
        intro p hp
        rcases mem_insert.mp hp with rfl | hp'
        · exact hw0_R4
        · rcases mem_insert.mp hp' with rfl | hp''
          · exact hr_R4
          · rw [filter_true_of_mem (fun y hy => hR_PaD p (erase_subset _ _ hp'') (mem_erase.mp hp'').1 y hy), hD6]; omega
      have hdegD_R3 : ∀ y ∈ D, 3 ≤ (Pnew.filter (R.Adj y)).card := fun y hy => by
        have hsub : Pa.erase pstar ⊆ Pnew.filter (R.Adj y) := fun p hp =>
          mem_filter.mpr ⟨mem_insert_of_mem (mem_insert_of_mem hp), (hR_PaD p (erase_subset _ _ hp) (mem_erase.mp hp).1 y hy).symm⟩
        have := card_le_card hsub; rw [card_erase_of_mem hpstarPa, hPa4] at this; exact this
      have hpathsR : ∀ (y1 : V) (hy1 : y1 ∈ D) (y2 : V) (hy2 : y2 ∈ D), y1 ≠ y2 →
          HasBipPath (fun (p : Pnew) (y : D) => R.Adj p.1 y.1) 5 ⟨y1, hy1⟩ ⟨y2, hy2⟩ :=
        fun y1 hy1 y2 hy2 hy12 => bipPath5_of_deg_4_and_3 hPnew5 hD6 hdegP_R4 hdegD_R3 hy1 hy2 hy12
      refine selection_of_all_red_paths hRB hdisj hcross hnoR hnoB hPnew5 hQnew5 hDPQnew hPQnew hDU hD6 hpathsR
        (fun y hy => by have := hdegD_R3 y hy; omega) ?_
      intro u huD hbu
      exfalso
      have hsub : Pb ⊆ Qnew.filter (B.Adj u) := fun p hp =>
        mem_filter.mpr ⟨mem_insert_of_mem hp, (hB_PbD p hp u huD).symm⟩
      have := card_le_card hsub; omega

/-- **Full Ordinary Case (§7.2, lines 1859-1869):**
    Either `∀ y ∈ D0, 2 ≤ r_P(y)` (Part A), or some `d ∈ D0` has `r_P(d) ≤ 1` (Part B). -/
private lemma selection_ordinary {R B : SimpleGraph V}
    (hRB : Disjoint R B) {Rows U P D0 : Finset V} {r_omit : V}
    (hRows : Rows.card = 10) (hU : U.card = 12) (hdisj : Disjoint Rows U)
    (hcross : ∀ r ∈ Rows, ∀ y ∈ U, R.Adj r y ∨ B.Adj r y)
    (hnoR : ¬ (cycleGraph 12 ⊑ R)) (hnoB : ¬ (cycleGraph 12 ⊑ B))
    (hr_omit : r_omit ∈ Rows)
    (hPsub9 : P ⊆ Rows.erase r_omit) (hP5 : P.card = 5)
    (hD0U : D0 ⊆ U) (hD0 : D0.card = 6)
    (hmaj : ∀ y ∈ D0, 5 ≤ ((Rows.erase r_omit).filter (R.Adj y)).card)
    (hQ9_1 : ∀ q ∈ (Rows.erase r_omit) \ P, (D0.filter (R.Adj q)).card ≤ 1) :
    SelectionOutcome R B Rows U ∨ SelectionOutcome B R Rows U := by
  by_cases hdeg2 : ∀ y ∈ D0, 2 ≤ (P.filter (R.Adj y)).card
  · exact Or.inl (selection_ordinary_deg2 hRB hRows hdisj hcross hnoR hnoB hr_omit hPsub9 hP5 hD0U hD0 hmaj hQ9_1 hdeg2)
  · push Not at hdeg2
    obtain ⟨d, hdD0, hrd1⟩ := hdeg2
    set Rows9 := Rows.erase r_omit
    set Q9 := Rows9 \ P
    have hR9 : Rows9.card = 9 := by rw [card_erase_of_mem hr_omit, hRows]
    have hQ9 : Q9.card = 4 := by rw [card_sdiff_of_subset hPsub9, hR9, hP5]
    let S := D0.erase d
    have hS5 : S.card = 5 := by rw [card_erase_of_mem hdD0, hD0]
    have hSU : S ⊆ U := (erase_subset _ _).trans hD0U
    -- `d` sees ALL 4 rows of `Q9` in RED!
    have hd_allQ9 : ∀ q ∈ Q9, R.Adj q d := by
      have hsplit : Rows9.filter (R.Adj d) = P.filter (R.Adj d) ∪ Q9.filter (R.Adj d) := by
        ext r; simp only [mem_union, mem_filter, Q9, mem_sdiff]
        constructor
        · intro ⟨hr9, hR⟩; by_cases hrP : r ∈ P; exact Or.inl ⟨hrP, hR⟩; exact Or.inr ⟨⟨hr9, hrP⟩, hR⟩
        · rintro (⟨hrP, hR⟩ | ⟨⟨hr9, _⟩, hR⟩); exact ⟨hPsub9 hrP, hR⟩; exact ⟨hr9, hR⟩
      have hD_PQ9 : Disjoint P Q9 := disjoint_sdiff
      have hc := congrArg Finset.card hsplit
      rw [card_union_of_disjoint (hD_PQ9.mono (filter_subset _ _) (filter_subset _ _))] at hc
      have hmajd : 5 ≤ (Rows9.filter (R.Adj d)).card := hmaj d hdD0
      have hle4 : (Q9.filter (R.Adj d)).card ≤ 4 := (card_le_card (filter_subset _ _)).trans (by omega)
      have hEqQ9 : Q9.filter (R.Adj d) = Q9 := eq_of_subset_of_card_le (filter_subset _ _) (by omega)
      intro q hq
      have hqm : q ∈ Q9.filter (R.Adj d) := hEqQ9.symm ▸ hq
      exact (mem_filter.mp hqm).2.symm
    -- Hence `S` is FULL BLUE to `Q9` and FULL RED to `P`!
    have hS_noQ9 : ∀ q ∈ Q9, ∀ s ∈ S, ¬ R.Adj q s := fun q hq s hs hR => by
      have hsub : ({d, s} : Finset V) ⊆ D0.filter (R.Adj q) :=
        insert_subset (mem_filter.mpr ⟨hdD0, hd_allQ9 q hq⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨erase_subset _ _ hs, hR⟩))
      have hle := card_le_card hsub
      rw [card_pair (mem_erase.mp hs).1.symm] at hle
      have := hQ9_1 q hq; omega
    have hS_fullB_Q9 : ∀ q ∈ Q9, ∀ s ∈ S, B.Adj q s := fun q hq s hs =>
      (hcross q (erase_subset _ _ (mem_sdiff.mp hq).1) s (hSU hs)).resolve_left (hS_noQ9 q hq s hs)
    have hS_fullR_P : ∀ p ∈ P, ∀ s ∈ S, R.Adj p s := by
      intro p hp s hs
      have hsub : Rows9.filter (R.Adj s) ⊆ P := by
        intro r hr; obtain ⟨hr9, hR⟩ := mem_filter.mp hr
        by_contra hrP; exact hS_noQ9 r (mem_sdiff.mpr ⟨hr9, hrP⟩) s hs hR.symm
      have hmajs : 5 ≤ (Rows9.filter (R.Adj s)).card := hmaj s (erase_subset _ _ hs)
      have hEqP : Rows9.filter (R.Adj s) = P := eq_of_subset_of_card_le hsub (by omega)
      have hpm : p ∈ Rows9.filter (R.Adj s) := hEqP.symm ▸ hp
      exact (mem_filter.mp hpm).2.symm
    -- Subcase B1: Some `y ∈ U \ S` has `2 ≤ (P.filter (R.Adj y)).card`!
    by_cases hy_ex : ∃ y ∈ U \ S, 2 ≤ (P.filter (R.Adj y)).card
    · left
      obtain ⟨y, hyUS, hry2⟩ := hy_ex
      have hyU : y ∈ U := (mem_sdiff.mp hyUS).1; have hyS : y ∉ S := (mem_sdiff.mp hyUS).2
      let D := insert y S
      have hDU : D ⊆ U := insert_subset hyU hSU
      have hD6 : D.card = 6 := by rw [card_insert_of_notMem hyS, hS5]
      let Q := insert r_omit Q9
      have hr_notQ9 : r_omit ∉ Q9 := fun h => (mem_erase.mp (mem_sdiff.mp h).1).1 rfl
      have hr_notP : r_omit ∉ P := fun h => (mem_erase.mp (hPsub9 h)).1 rfl
      have hQ5 : Q.card = 5 := by rw [card_insert_of_notMem hr_notQ9, hQ9]
      have hDPQ : Disjoint P Q := disjoint_insert_right.mpr ⟨hr_notP, disjoint_sdiff⟩
      have hPQ : P ∪ Q = Rows := by
        ext r; simp only [Q, Q9, Rows9, mem_union, mem_insert, mem_sdiff, mem_erase]
        constructor
        · rintro (hrP | rfl | ⟨⟨_, hrR⟩, _⟩); exact erase_subset _ _ (hPsub9 hrP); exact hr_omit; exact hrR
        · intro hrR; by_cases h1 : r = r_omit; exact Or.inr (Or.inl h1)
          by_cases h2 : r ∈ P; exact Or.inl h2; exact Or.inr (Or.inr ⟨⟨h1, hrR⟩, h2⟩)
      have hdegP_D : ∀ z ∈ D, 2 ≤ (P.filter (R.Adj z)).card := fun z hz => by
        rcases mem_insert.mp hz with rfl | hzS
        · exact hry2
        · rw [filter_true_of_mem (fun p hp => (hS_fullR_P p hp z hzS).symm), hP5]; omega
      have hpaths : ∀ (y1 : V) (hy1 : y1 ∈ D) (y2 : V) (hy2 : y2 ∈ D), y1 ≠ y2 →
          HasBipPath (fun (p : P) (z : D) => R.Adj p.1 z.1) 5 ⟨y1, hy1⟩ ⟨y2, hy2⟩ := by
        intro y1 hy1 y2 hy2 hy12
        refine bipPath_of_deg_ge_m_and_2 (m := 5) (by decide) hP5 hD6 ?_ ?_ hy1 hy2 hy12
        · intro p hp
          have hsub : S ⊆ D.filter fun z => R.Adj p z := fun s hs => mem_filter.mpr ⟨mem_insert_of_mem hs, hS_fullR_P p hp s hs⟩
          have := card_le_card hsub; omega
        · intro z hz
          have hEq : P.filter (fun p => R.Adj p z) = P.filter (R.Adj z) := by
            ext p; simp only [mem_filter]; exact ⟨fun ⟨hp, h⟩ => ⟨hp, h.symm⟩, fun ⟨hp, h⟩ => ⟨hp, h.symm⟩⟩
          rw [hEq]; exact hdegP_D z hz
      refine selection_of_all_red_paths hRB hdisj hcross hnoR hnoB hP5 hQ5 hDPQ hPQ hDU hD6 hpaths hdegP_D ?_
      intro u huD hbu
      left
      -- `u` MUST equal `y` because every `s ∈ S` sees all 4 of `Q9 ⊆ Q` in BLUE!
      have huy : u = y := by
        rcases mem_insert.mp huD with rfl | huS
        · rfl
        · exfalso
          have hsub : Q9 ⊆ Q.filter (B.Adj u) := fun q hq => mem_filter.mpr ⟨mem_insert_of_mem hq, (hS_fullB_Q9 q hq u huS).symm⟩
          have := card_le_card hsub; omega
      subst huy
      have hEr : D.erase u = S := erase_insert hyS
      rw [hEr]
      have h0 : ((P ×ˢ S).filter fun e : V × V => ¬ R.Adj e.1 e.2).card = 0 := by
        rw [card_eq_zero, filter_eq_empty_iff]
        intro ⟨p, s⟩ hm hn; obtain ⟨hp, hs⟩ := mem_product.mp hm; exact hn (hS_fullR_P p hp s hs)
      omega
    · -- Subcase B2: EVERY `y ∈ U \ S` has `(P.filter (R.Adj y)).card ≤ 1`!
      push Not at hy_ex
      have hUS_card : (U \ S).card = 7 := by rw [card_sdiff_of_subset hSU, hU, hS5]
      have hd_US : d ∈ U \ S := mem_sdiff.mpr ⟨hD0U hdD0, notMem_erase d D0⟩
      let B6 := (U \ S).erase d
      have hB6_card : B6.card = 6 := by rw [card_erase_of_mem hd_US, hUS_card]
      have hB6_subU : B6 ⊆ U := (erase_subset _ _).trans sdiff_subset
      by_cases hred_B6 : ∃ y ∈ B6, 5 ≤ (Rows9.filter (R.Adj y)).card
      · -- Subsubcase B2a: `y ∈ B6` is red-majority on `Rows9` -> `S4 + d + y` splits!
        obtain ⟨y, hyB6, hyMaj⟩ := hred_B6
        have hyUS : y ∈ U \ S := erase_subset _ _ hyB6
        have hyd : y ≠ d := (mem_erase.mp hyB6).1
        have hyS : y ∉ S := (mem_sdiff.mp hyUS).2
        have hdS : d ∉ S := notMem_erase d D0
        have hry1 : (P.filter (R.Adj y)).card ≤ 1 := by have := hy_ex y hyUS; omega
        have hy_allQ9 : ∀ q ∈ Q9, R.Adj q y := by
          have hsplit : Rows9.filter (R.Adj y) = P.filter (R.Adj y) ∪ Q9.filter (R.Adj y) := by
            ext r; simp only [mem_union, mem_filter, Q9, mem_sdiff]
            constructor
            · intro ⟨hr9, hR⟩; by_cases hrP : r ∈ P; exact Or.inl ⟨hrP, hR⟩; exact Or.inr ⟨⟨hr9, hrP⟩, hR⟩
            · rintro (⟨hrP, hR⟩ | ⟨⟨hr9, _⟩, hR⟩); exact ⟨hPsub9 hrP, hR⟩; exact ⟨hr9, hR⟩
          have hD_PQ9 : Disjoint P Q9 := disjoint_sdiff
          have hc := congrArg Finset.card hsplit
          rw [card_union_of_disjoint (hD_PQ9.mono (filter_subset _ _) (filter_subset _ _))] at hc
          have hEqQ9 : Q9.filter (R.Adj y) = Q9 := eq_of_subset_of_card_le (filter_subset _ _) (by omega)
          intro q hq; exact (mem_filter.mp (hEqQ9.symm ▸ hq)).2.symm
        obtain ⟨S4, hS4sub, hS4c⟩ := exists_subset_card_eq (by omega : 4 ≤ S.card)
        let Dsp := insert y (insert d S4)
        have hDspU : Dsp ⊆ U := insert_subset (hB6_subU hyB6) (insert_subset (hD0U hdD0) (hS4sub.trans hSU))
        have hyS4 : y ∉ S4 := fun h => hyS (hS4sub h)
        have hDsp6 : Dsp.card = 6 := by
          rw [card_insert_of_notMem (by simp [hyd, hyS4]),
              card_insert_of_notMem (fun h => hdS (hS4sub h)), hS4c]
        have hDsp_maj : ∀ z ∈ Dsp, 5 ≤ (Rows9.filter (R.Adj z)).card := by
          intro z hz
          rcases mem_insert.mp hz with rfl | hz'
          · exact hyMaj
          · rcases mem_insert.mp hz' with hzd | hz4
            · exact hzd ▸ hmaj d hdD0
            · exact hmaj z (erase_subset _ _ (hS4sub hz4))
        rcases majority_family_dichotomy hR9 (by omega : 6 ≤ Dsp.card)
            (hdisj.mono (erase_subset _ _) hDspU) hDsp_maj hnoR with
            ⟨P1, P2, w0, hP1s, hP2s, hw0, hP1, hP2, hP12, hw1, hw2, hsp, hA1, hA2⟩ |
            ⟨P', hP's, hP'5, hQ'1⟩
        · exact selection_split hRB hRows hU hdisj hcross hnoR hnoB hr_omit
            hP1s hP2s hw0 hP1 hP2 hP12 hw1 hw2 hDspU hDsp6 hsp hA1 hA2
        · -- Impossible! EVERY row `r ∈ Rows9` sees `≥ 2` labels of `Dsp` in red!
          exfalso
          have hrem_pos : 0 < (Rows9 \ P').card := by rw [card_sdiff_of_subset hP's, hR9, hP'5]; omega
          obtain ⟨q, hq⟩ := card_pos.mp hrem_pos
          have hq9 : q ∈ Rows9 := (mem_sdiff.mp hq).1
          have hq1 := hQ'1 q hq
          by_cases hqP : q ∈ P
          · have hsub : S4 ⊆ Dsp.filter (R.Adj q) := fun s hs =>
              mem_filter.mpr ⟨mem_insert_of_mem (mem_insert_of_mem hs), hS_fullR_P q hqP s (hS4sub hs)⟩
            have := card_le_card hsub; omega
          · have hqQ9 : q ∈ Q9 := mem_sdiff.mpr ⟨hq9, hqP⟩
            have hsub : ({y, d} : Finset V) ⊆ Dsp.filter (R.Adj q) :=
              insert_subset (mem_filter.mpr ⟨mem_insert_self _ _, hy_allQ9 q hqQ9⟩)
                (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_insert_of_mem (mem_insert_self _ _), hd_allQ9 q hqQ9⟩))
            have := card_le_card hsub; rw [card_pair hyd] at this; omega
      · -- Subsubcase B2b: EVERY `y ∈ B6` is a BLUE majority on `Rows9` AND sees `≥ 4` of `P` in BLUE!
        push Not at hred_B6
        have hB6_majB : ∀ y ∈ B6, 5 ≤ (Rows9.filter (B.Adj y)).card := fun y hy => by
          have htot := card_filter_R_add_B hRB (S := Rows9) (u := y) fun r hr =>
            (hcross r (erase_subset _ _ hr) y (hB6_subU hy)).imp (fun h => h.symm) (fun h => h.symm)
          have := hred_B6 y hy; omega
        have hB6_P4 : ∀ y ∈ B6, 4 ≤ (P.filter (B.Adj y)).card := fun y hy => by
          have htot := card_filter_R_add_B hRB (S := P) (u := y) fun p hp =>
            (hcross p (erase_subset _ _ (hPsub9 hp)) y (hB6_subU hy)).imp (fun h => h.symm) (fun h => h.symm)
          have := hy_ex y (erase_subset _ _ hy); omega
        -- Any two `y1, y2 ∈ B6` share `≥ 3` blue neighbours in `P ⊆ Rows9`!
        have hB6_inter3 : ∀ y1 ∈ B6, ∀ y2 ∈ B6, 3 ≤ ((Rows9.filter (B.Adj y1)) ∩ (Rows9.filter (B.Adj y2))).card := by
          intro y1 hy1 y2 hy2
          have hsub : (P.filter (B.Adj y1)) ∩ (P.filter (B.Adj y2)) ⊆ (Rows9.filter (B.Adj y1)) ∩ (Rows9.filter (B.Adj y2)) :=
            inter_subset_inter (fun r hr => mem_filter.mpr ⟨hPsub9 (mem_filter.mp hr).1, (mem_filter.mp hr).2⟩)
              (fun r hr => mem_filter.mpr ⟨hPsub9 (mem_filter.mp hr).1, (mem_filter.mp hr).2⟩)
          have hcu := card_union_add_card_inter (P.filter (B.Adj y1)) (P.filter (B.Adj y2))
          have hun : ((P.filter (B.Adj y1)) ∪ (P.filter (B.Adj y2))).card ≤ 5 :=
            (card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))).trans (by omega)
          have := hB6_P4 y1 hy1; have := hB6_P4 y2 hy2
          have := card_le_card hsub; omega
        rcases majority_family_dichotomy hR9 (by omega : 6 ≤ B6.card)
            (hdisj.mono (erase_subset _ _) hB6_subU) hB6_majB hnoB with
            ⟨P1, P2, w0, hP1s, hP2s, hw0, hP1, hP2, hP12, hw1, hw2, hsp, hA1, hA2⟩ |
            ⟨P', hP's, hP'5, hQ'1⟩
        · -- Cannot split (intersection of opposite wing labels would be `{w0}`, size 1 < 3)!
          exfalso
          obtain ⟨y1, hy1⟩ := card_pos.mp (by omega : 0 < (B6.filter fun a => Rows9.filter (B.Adj a) = insert w0 P1).card)
          obtain ⟨y2, hy2⟩ := card_pos.mp (by omega : 0 < (B6.filter fun a => Rows9.filter (B.Adj a) = insert w0 P2).card)
          have h3 := hB6_inter3 y1 (mem_filter.mp hy1).1 y2 (mem_filter.mp hy2).1
          rw [(mem_filter.mp hy1).2, (mem_filter.mp hy2).2] at h3
          have hinter : insert w0 P1 ∩ insert w0 P2 = {w0} := by
            ext r; simp only [mem_inter, mem_insert, mem_singleton]
            constructor
            · rintro ⟨h1 | h1, h2 | h2⟩; exact h1; exact h1; exact h2; exact (Finset.disjoint_left.mp hP12 h1 h2).elim
            · rintro rfl; exact ⟨Or.inl rfl, Or.inl rfl⟩
          rw [hinter, card_singleton] at h3; omega
        · -- Ordinary in BLUE! And every `y ∈ B6` has `blue_{P'}(y) ≥ 2` (else intersection would be ≤ 1 < 3)!
          have hdegP'2 : ∀ y ∈ B6, 2 ≤ (P'.filter (B.Adj y)).card := by
            intro y hy; by_contra hlt
            have hle1 : (P'.filter (B.Adj y)).card ≤ 1 := by omega
            set Q9' := Rows9 \ P'
            have hQ9'4 : Q9'.card = 4 := by rw [card_sdiff_of_subset hP's, hR9, hP'5]
            have hy_allQ9' : ∀ q ∈ Q9', B.Adj q y := by
              have hsplit : Rows9.filter (B.Adj y) = P'.filter (B.Adj y) ∪ Q9'.filter (B.Adj y) := by
                ext r; simp only [mem_union, mem_filter, Q9', mem_sdiff]
                constructor
                · intro ⟨hr9, hB⟩; by_cases hrP : r ∈ P'; exact Or.inl ⟨hrP, hB⟩; exact Or.inr ⟨⟨hr9, hrP⟩, hB⟩
                · rintro (⟨hrP, hB⟩ | ⟨⟨hr9, _⟩, hB⟩); exact ⟨hP's hrP, hB⟩; exact ⟨hr9, hB⟩
              have hD_PQ9' : Disjoint P' Q9' := disjoint_sdiff
              have hc := congrArg Finset.card hsplit
              rw [card_union_of_disjoint (hD_PQ9'.mono (filter_subset _ _) (filter_subset _ _))] at hc
              have hEq := eq_of_subset_of_card_le (filter_subset _ _ : Q9'.filter (B.Adj y) ⊆ Q9') (by have := hB6_majB y hy; omega)
              intro q hq; exact (mem_filter.mp (hEq.symm ▸ hq)).2.symm
            obtain ⟨y2, hy2⟩ := card_pos.mp (by rw [card_erase_of_mem hy, hB6_card]; omega : 0 < (B6.erase y).card)
            have hy2B6 : y2 ∈ B6 := erase_subset _ _ hy2
            have hy2_ne : y2 ≠ y := (mem_erase.mp hy2).1
            -- `y2` sees ZERO rows of `Q9'` in BLUE, so `(Rows9.filter (B.Adj y)) ∩ (Rows9.filter (B.Adj y2)) ⊆ P'.filter (B.Adj y)` (size ≤ 1)!
            have hsub : (Rows9.filter (B.Adj y)) ∩ (Rows9.filter (B.Adj y2)) ⊆ P'.filter (B.Adj y) := by
              intro r hr
              obtain ⟨h1, h2⟩ := mem_inter.mp hr
              obtain ⟨hr9, hBy⟩ := mem_filter.mp h1
              obtain ⟨_, hBy2⟩ := mem_filter.mp h2
              by_cases hrP' : r ∈ P'
              · exact mem_filter.mpr ⟨hrP', hBy⟩
              · exfalso
                have hrQ' : r ∈ Q9' := mem_sdiff.mpr ⟨hr9, hrP'⟩
                have hpair : ({y, y2} : Finset V) ⊆ B6.filter (B.Adj r) :=
                  insert_subset (mem_filter.mpr ⟨hy, hy_allQ9' r hrQ'⟩)
                    (singleton_subset_iff.mpr (mem_filter.mpr ⟨hy2B6, hBy2.symm⟩))
                have hle := card_le_card hpair; rw [card_pair hy2_ne.symm] at hle
                have := hQ'1 r hrQ'; omega
            have := card_le_card hsub; have := hB6_inter3 y hy y2 hy2B6; omega
          exact Or.inr (selection_ordinary_deg2 hRB.symm hRows hdisj
            (fun r hr y hy => (hcross r hr y hy).symm) hnoB hnoR hr_omit hP's hP'5 hB6_subU hB6_card
            hB6_majB hQ'1 hdegP'2)

/-- **Selection Theorem (§7.2):**
    Ten rows complete in `R ∪ B` to 12 labels avoiding `C_12` in both `R` and `B` satisfy
    `SelectionOutcome R B Rows U ∨ SelectionOutcome B R Rows U`. -/
private lemma twohole_selection {R B : SimpleGraph V}
    (hRB : Disjoint R B) {Rows U : Finset V}
    (hRows : Rows.card = 10) (hU : U.card = 12) (hdisj : Disjoint Rows U)
    (hcross : ∀ r ∈ Rows, ∀ y ∈ U, R.Adj r y ∨ B.Adj r y)
    (hnoR : ¬ (cycleGraph 12 ⊑ R)) (hnoB : ¬ (cycleGraph 12 ⊑ B)) :
    SelectionOutcome R B Rows U ∨ SelectionOutcome B R Rows U := by
  obtain ⟨r_omit, hr_omit⟩ := card_pos.mp (by omega : 0 < Rows.card)
  let Rows9 := Rows.erase r_omit
  have hR9 : Rows9.card = 9 := by rw [card_erase_of_mem hr_omit, hRows]
  let AR := U.filter fun y => 5 ≤ (Rows9.filter (R.Adj y)).card
  let AB := U.filter fun y => 5 ≤ (Rows9.filter (B.Adj y)).card
  have hdisjAB : Disjoint AR AB := Finset.disjoint_left.mpr fun y h1 h2 => by
    have htot := card_filter_R_add_B hRB (S := Rows9) (u := y) fun r hr =>
      (hcross r (erase_subset _ _ hr) y (mem_filter.mp h1).1).imp (fun h => h.symm) (fun h => h.symm)
    have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
  have hunAB : AR ∪ AB = U := by
    ext y; simp only [AR, AB, mem_union, mem_filter]
    refine ⟨fun h => h.elim And.left And.left, fun hy => ?_⟩
    have htot := card_filter_R_add_B hRB (S := Rows9) (u := y) fun r hr =>
      (hcross r (erase_subset _ _ hr) y hy).imp (fun h => h.symm) (fun h => h.symm)
    by_cases h5 : 5 ≤ (Rows9.filter (R.Adj y)).card
    · exact Or.inl ⟨hy, h5⟩
    · exact Or.inr ⟨hy, by omega⟩
  have hsum : AR.card + AB.card = 12 := by rw [← card_union_of_disjoint hdisjAB, hunAB, hU]
  by_cases hAR6 : 6 ≤ AR.card
  · obtain ⟨D0, hD0sub, hD0c⟩ := exists_subset_card_eq hAR6
    have hD0U : D0 ⊆ U := hD0sub.trans (filter_subset _ _)
    have hmaj : ∀ y ∈ D0, 5 ≤ (Rows9.filter (R.Adj y)).card := fun y hy => (mem_filter.mp (hD0sub hy)).2
    rcases majority_family_dichotomy hR9 (by omega : 6 ≤ D0.card) (hdisj.mono (erase_subset _ _) hD0U) hmaj hnoR with
        ⟨P1, P2, w0, hP1s, hP2s, hw0, hP1, hP2, hP12, hw1, hw2, hsp, hA1, hA2⟩ | ⟨P, hPs, hP5, hQ1⟩
    · exact selection_split hRB hRows hU hdisj hcross hnoR hnoB hr_omit
        hP1s hP2s hw0 hP1 hP2 hP12 hw1 hw2 hD0U hD0c hsp hA1 hA2
    · exact selection_ordinary hRB hRows hU hdisj hcross hnoR hnoB hr_omit hPs hP5 hD0U hD0c hmaj hQ1
  · have hAB6 : 6 ≤ AB.card := by omega
    obtain ⟨D0, hD0sub, hD0c⟩ := exists_subset_card_eq hAB6
    have hD0U : D0 ⊆ U := hD0sub.trans (filter_subset _ _)
    have hmaj : ∀ y ∈ D0, 5 ≤ (Rows9.filter (B.Adj y)).card := fun y hy => (mem_filter.mp (hD0sub hy)).2
    have hres : SelectionOutcome B R Rows U ∨ SelectionOutcome R B Rows U := by
      rcases majority_family_dichotomy hR9 (by omega : 6 ≤ D0.card) (hdisj.mono (erase_subset _ _) hD0U) hmaj hnoB with
          ⟨P1, P2, w0, hP1s, hP2s, hw0, hP1, hP2, hP12, hw1, hw2, hsp, hA1, hA2⟩ | ⟨P, hPs, hP5, hQ1⟩
      · exact selection_split hRB.symm hRows hU hdisj (fun r hr y hy => (hcross r hr y hy).symm)
          hnoB hnoR hr_omit hP1s hP2s hw0 hP1 hP2 hP12 hw1 hw2 hD0U hD0c hsp hA1 hA2
      · exact selection_ordinary hRB.symm hRows hU hdisj (fun r hr y hy => (hcross r hr y hy).symm)
          hnoB hnoR hr_omit hPs hP5 hD0U hD0c hmaj hQ1
    exact hres.symm

end
end TwoHoleSelection

/-! ## Section 4: Propagation and `h ≥ 8` Counting Bound (§7.3) -/

section TwoHolePropagate

noncomputable section
open scoped Classical

variable {V : Type*} [DecidableEq V]

/-- Output of Section 7.3 propagation on `(Rows, U)`. -/
private def PropagatedOutcome (R B : SimpleGraph V) (Rows U : Finset V) : Prop :=
  ∃ P Q H U_exc V_exc L : Finset V,
    P.card = 5 ∧ Q.card = 5 ∧ Disjoint P Q ∧ P ∪ Q = Rows ∧
    H ⊆ U ∧ U_exc ⊆ U ∧ V_exc ⊆ U ∧ L ⊆ U ∧
    Disjoint H U_exc ∧ Disjoint H V_exc ∧ Disjoint H L ∧
    Disjoint U_exc V_exc ∧ Disjoint U_exc L ∧ Disjoint V_exc L ∧
    H ∪ U_exc ∪ V_exc ∪ L = U ∧
    (5 ≤ H.card ∧ H.card ≤ 7) ∧
    U_exc.card ≤ 1 ∧ V_exc.card ≤ 1 ∧ 3 ≤ L.card ∧
    (∀ y ∈ H, 2 ≤ (P.filter (R.Adj y)).card ∧ 2 ≤ (Q.filter (B.Adj y)).card) ∧
    (∀ y ∈ U_exc, 2 ≤ (P.filter (R.Adj y)).card ∧ (Q.filter (B.Adj y)).card ≤ 1) ∧
    (∀ y ∈ V_exc, (P.filter (R.Adj y)).card ≤ 1 ∧ 2 ≤ (Q.filter (B.Adj y)).card) ∧
    (∀ y ∈ L, (P.filter (R.Adj y)).card ≤ 1 ∧ (Q.filter (B.Adj y)).card ≤ 1) ∧
    GoodHRect R P H ∧ GoodHRect B Q H ∧
    (∀ u ∈ U_exc, ∀ p ∈ P, ∀ l ∈ L, B.Adj p l) ∧
    (∀ v ∈ V_exc, ∀ q ∈ Q, ∀ l ∈ L, R.Adj q l) ∧
    (H.card = 5 → ∃ u ∈ U_exc,
      (∀ (y1 : V) (hy1 : y1 ∈ insert u H) (y2 : V) (hy2 : y2 ∈ insert u H), y1 ≠ y2 →
        HasBipPath (fun (p : P) (y : ↥(insert u H)) => R.Adj p.1 y.1) 5 ⟨y1, hy1⟩ ⟨y2, hy2⟩) ∧
      ((Q ×ˢ H).filter fun e : V × V => ¬ B.Adj e.1 e.2).card ≤ 1)

/-- Line 1881: If `u ∈ U_exc` exists, then `P × L` is FULL BLUE! -/
private lemma u_implies_P_full_blue_L {R B : SimpleGraph V}
    (hRB : Disjoint R B) {P Q H L : Finset V} {u : V}
    (hP5 : P.card = 5) (hQ5 : Q.card = 5)
    (hDPQ : Disjoint P Q) (hDPH : Disjoint P H) (hDPL : Disjoint P L)
    (hDQH : Disjoint Q H) (hDQL : Disjoint Q L) (hDHL : Disjoint H L)
    (huP : u ∉ P) (huQ : u ∉ Q) (huH : u ∉ H) (huL : u ∉ L)
    (hcrossP : ∀ p ∈ P, ∀ l ∈ L, R.Adj p l ∨ B.Adj p l)
    (hcrossQ_u : ∀ q ∈ Q, R.Adj q u ∨ B.Adj q u)
    (hcrossQ_L : ∀ q ∈ Q, ∀ l ∈ L, R.Adj q l ∨ B.Adj q l)
    (hnoR : ¬ (cycleGraph 12 ⊑ R))
    (hgoodR : GoodHRect R P H) (hL3 : 3 ≤ L.card)
    (hurP : 2 ≤ (P.filter (R.Adj u)).card) (hubQ : (Q.filter (B.Adj u)).card ≤ 1)
    (hLbQ : ∀ l ∈ L, (Q.filter (B.Adj l)).card ≤ 1) :
    ∀ p ∈ P, ∀ l ∈ L, B.Adj p l := by
  intro p hp l hl
  refine (hcrossP p hp l hl).resolve_left fun hRpl => ?_
  -- Pick `p3 ∈ P.erase p` seeing `u` in RED, then build 6-path `p - h0 - p1 - h1 - p2 - h2 - p3` in `P × H`.
  have hp3_pos : 0 < ((P.filter (R.Adj u)).erase p).card := by
    by_cases hm : p ∈ P.filter (R.Adj u)
    · rw [card_erase_of_mem hm]; omega
    · rw [erase_eq_of_notMem hm]; omega
  obtain ⟨p3, hp3⟩ := card_pos.mp hp3_pos
  have hp3p : p3 ≠ p := (mem_erase.mp hp3).1
  have hp3P : p3 ∈ P := (mem_filter.mp (mem_erase.mp hp3).2).1
  have hRp3u : R.Adj p3 u := (mem_filter.mp (mem_erase.mp hp3).2).2.symm
  obtain ⟨p1, p2, h0, h1, h2, hp1P, hp2P, hndP, hh0H, hh1H, hh2H, hndH,
      e0, e1, e2, e3, e4, e5⟩ := row_path_6_in_H hP5 hgoodR hp hp3P hp3p.symm
  -- Pick `l' ∈ L.erase l`, then `q0 ≠ q1 ∈ Q` with `u - q0 - l' - q1 - l` in RED!
  obtain ⟨l', hl'⟩ := card_pos.mp (by rw [card_erase_of_mem hl]; omega : 0 < (L.erase l).card)
  have hl'l : l' ≠ l := (mem_erase.mp hl').1
  have hl'L : l' ∈ L := erase_subset _ _ hl'
  have hQ_red_ge4 : ∀ y : V, (∀ q ∈ Q, R.Adj q y ∨ B.Adj q y) → (Q.filter (B.Adj y)).card ≤ 1 →
      4 ≤ (Q.filter (R.Adj y)).card := fun y hcov hb1 => by
    have := card_filter_R_add_B hRB (S := Q) (u := y) fun q hq => (hcov q hq).imp (fun h => h.symm) (fun h => h.symm)
    omega
  have hruQ4 : 4 ≤ (Q.filter (R.Adj u)).card := hQ_red_ge4 u hcrossQ_u hubQ
  have hrl'Q4 : 4 ≤ (Q.filter (R.Adj l')).card := hQ_red_ge4 l' (fun q hq => hcrossQ_L q hq l' hl'L) (hLbQ l' hl'L)
  have hrlQ4 : 4 ≤ (Q.filter (R.Adj l)).card := hQ_red_ge4 l (fun q hq => hcrossQ_L q hq l hl) (hLbQ l hl)
  have hQgap3 : ∀ a b : V, 4 ≤ (Q.filter (R.Adj a)).card → 4 ≤ (Q.filter (R.Adj b)).card →
      3 ≤ (Q.filter fun q => R.Adj q a ∧ R.Adj q b).card := fun a b ha hb => by
    have hcu := card_union_add_card_inter (Q.filter (R.Adj a)) (Q.filter (R.Adj b))
    have hun : (Q.filter (R.Adj a) ∪ Q.filter (R.Adj b)).card ≤ 5 :=
      (card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))).trans (by omega)
    have hEq : Q.filter (R.Adj a) ∩ Q.filter (R.Adj b) = Q.filter fun q => R.Adj q a ∧ R.Adj q b := by
      ext q; simp only [mem_inter, mem_filter]
      exact ⟨fun ⟨⟨hq, h1⟩, _, h2⟩ => ⟨hq, h1.symm, h2.symm⟩, fun ⟨hq, h1, h2⟩ => ⟨⟨hq, h1.symm⟩, hq, h2.symm⟩⟩
    rw [hEq] at hcu; omega
  obtain ⟨q0, hq0⟩ := card_pos.mp (by have := hQgap3 u l' hruQ4 hrl'Q4; omega : 0 < (Q.filter fun q => R.Adj q u ∧ R.Adj q l').card)
  obtain ⟨q1, hq1⟩ := card_pos.mp (by
    have h := hQgap3 l' l hrl'Q4 hrlQ4
    have h1 : (Q.filter fun q => R.Adj q l' ∧ R.Adj q l).card - 1 ≤ ((Q.filter fun q => R.Adj q l' ∧ R.Adj q l).erase q0).card := by
      by_cases hm : q0 ∈ Q.filter fun q => R.Adj q l' ∧ R.Adj q l; rw [card_erase_of_mem hm]; rw [erase_eq_of_notMem hm]; omega
    omega : 0 < ((Q.filter fun q => R.Adj q l' ∧ R.Adj q l).erase q0).card)
  have hq0Q : q0 ∈ Q := (mem_filter.mp hq0).1; have hq0A := (mem_filter.mp hq0).2
  have hq10 : q1 ≠ q0 := (mem_erase.mp hq1).1
  have hq1Q : q1 ∈ Q := (mem_filter.mp (mem_erase.mp hq1).2).1; have hq1A := (mem_filter.mp (mem_erase.mp hq1).2).2
  -- Extract pairwise inequalities from `hndP`, `hndH`, and disjointness!
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true] at hndP hndH
  obtain ⟨⟨hpp1, hpp2, _⟩, ⟨hp12, hp13⟩, hp23⟩ := hndP
  obtain ⟨⟨hh01, hh02⟩, hh12⟩ := hndH
  have hne_PQ : ∀ a ∈ P, ∀ b ∈ Q, a ≠ b := fun a ha b hb h => Finset.disjoint_left.mp hDPQ ha (h ▸ hb)
  have hne_PH : ∀ a ∈ P, ∀ b ∈ H, a ≠ b := fun a ha b hb h => Finset.disjoint_left.mp hDPH ha (h ▸ hb)
  have hne_PL : ∀ a ∈ P, ∀ b ∈ L, a ≠ b := fun a ha b hb h => Finset.disjoint_left.mp hDPL ha (h ▸ hb)
  have hne_QH : ∀ a ∈ Q, ∀ b ∈ H, a ≠ b := fun a ha b hb h => Finset.disjoint_left.mp hDQH ha (h ▸ hb)
  have hne_QL : ∀ a ∈ Q, ∀ b ∈ L, a ≠ b := fun a ha b hb h => Finset.disjoint_left.mp hDQL ha (h ▸ hb)
  have hne_HL : ∀ a ∈ H, ∀ b ∈ L, a ≠ b := fun a ha b hb h => Finset.disjoint_left.mp hDHL ha (h ▸ hb)
  have hne_Pu : ∀ a ∈ P, a ≠ u := fun a ha h => huP (h ▸ ha)
  have hne_Qu : ∀ a ∈ Q, a ≠ u := fun a ha h => huQ (h ▸ ha)
  have hne_Hu : ∀ a ∈ H, a ≠ u := fun a ha h => huH (h ▸ ha)
  have hne_Lu : ∀ a ∈ L, a ≠ u := fun a ha h => huL (h ▸ ha)
  apply hnoR
  refine cycle12_of_12 p h0 p1 h1 p2 h2 p3 u q0 l' q1 l ?_
    e0 e1.symm e2 e3.symm e4 e5.symm hRp3u hq0A.1.symm hq0A.2 hq1A.1.symm hq1A.2 hRpl.symm
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
  exact ⟨⟨hne_PH p hp h0 hh0H, hpp1, hne_PH p hp h1 hh1H, hpp2, hne_PH p hp h2 hh2H, hp3p.symm,
      hne_Pu p hp, hne_PQ p hp q0 hq0Q, hne_PL p hp l' hl'L, hne_PQ p hp q1 hq1Q, hne_PL p hp l hl⟩,
    ⟨(hne_PH p1 hp1P h0 hh0H).symm, hh01, (hne_PH p2 hp2P h0 hh0H).symm, hh02, (hne_PH p3 hp3P h0 hh0H).symm,
      hne_Hu h0 hh0H, (hne_QH q0 hq0Q h0 hh0H).symm, hne_HL h0 hh0H l' hl'L, (hne_QH q1 hq1Q h0 hh0H).symm, hne_HL h0 hh0H l hl⟩,
    ⟨hne_PH p1 hp1P h1 hh1H, hp12, hne_PH p1 hp1P h2 hh2H, hp13, hne_Pu p1 hp1P,
      hne_PQ p1 hp1P q0 hq0Q, hne_PL p1 hp1P l' hl'L, hne_PQ p1 hp1P q1 hq1Q, hne_PL p1 hp1P l hl⟩,
    ⟨(hne_PH p2 hp2P h1 hh1H).symm, hh12, (hne_PH p3 hp3P h1 hh1H).symm, hne_Hu h1 hh1H,
      (hne_QH q0 hq0Q h1 hh1H).symm, hne_HL h1 hh1H l' hl'L, (hne_QH q1 hq1Q h1 hh1H).symm, hne_HL h1 hh1H l hl⟩,
    ⟨hne_PH p2 hp2P h2 hh2H, hp23, hne_Pu p2 hp2P, hne_PQ p2 hp2P q0 hq0Q,
      hne_PL p2 hp2P l' hl'L, hne_PQ p2 hp2P q1 hq1Q, hne_PL p2 hp2P l hl⟩,
    ⟨(hne_PH p3 hp3P h2 hh2H).symm, hne_Hu h2 hh2H, (hne_QH q0 hq0Q h2 hh2H).symm,
      hne_HL h2 hh2H l' hl'L, (hne_QH q1 hq1Q h2 hh2H).symm, hne_HL h2 hh2H l hl⟩,
    ⟨hne_Pu p3 hp3P, hne_PQ p3 hp3P q0 hq0Q, hne_PL p3 hp3P l' hl'L, hne_PQ p3 hp3P q1 hq1Q, hne_PL p3 hp3P l hl⟩,
    ⟨(hne_Qu q0 hq0Q).symm, (hne_Lu l' hl'L).symm, (hne_Qu q1 hq1Q).symm, (hne_Lu l hl).symm⟩,
    ⟨hne_QL q0 hq0Q l' hl'L, hq10.symm, hne_QL q0 hq0Q l hl⟩,
    ⟨(hne_QL q1 hq1Q l' hl'L).symm, hl'l⟩,
    hne_QL q1 hq1Q l hl⟩

/-- Propagate Outcome 1 (`RegRect R P D ∧ RegRect B Q D`, `|D| = 6`) to `PropagatedOutcome R B Rows U`,
    including the `h ≥ 8` counting elimination via `edgeCountIn G (insert z U) ≤ 54`. -/
private lemma propagate_regular {R B G : SimpleGraph V}
    (hcov : ∀ u v : V, u ≠ v → R.Adj u v ∨ B.Adj u v ∨ G.Adj u v)
    (hRB : Disjoint R B) {Rows U P Q D : Finset V} {z : V}
    (hU : U.card = 12) (hdisj : Disjoint Rows U) (hzU : z ∉ U) (hzRows : z ∉ Rows)
    (hcross : ∀ r ∈ Rows, ∀ y ∈ U, R.Adj r y ∨ B.Adj r y)
    (hG54 : edgeCountIn G (insert z U) ≤ 54)
    (hnoR : ¬ (cycleGraph 12 ⊑ R)) (hnoB : ¬ (cycleGraph 12 ⊑ B))
    (hP5 : P.card = 5) (hQ5 : Q.card = 5) (hDPQ : Disjoint P Q) (hPQ : P ∪ Q = Rows)
    (hDU : D ⊆ U) (hD6 : D.card = 6)
    (hregR_D : RegRect R P D) (hregB_D : RegRect B Q D) :
    PropagatedOutcome R B Rows U := by
  have hPsub : P ⊆ Rows := hPQ ▸ subset_union_left
  have hQsub : Q ⊆ Rows := hPQ ▸ subset_union_right
  let H := U.filter fun y => 2 ≤ (P.filter (R.Adj y)).card ∧ 2 ≤ (Q.filter (B.Adj y)).card
  let U_exc := U.filter fun y => 2 ≤ (P.filter (R.Adj y)).card ∧ (Q.filter (B.Adj y)).card ≤ 1
  let V_exc := U.filter fun y => (P.filter (R.Adj y)).card ≤ 1 ∧ 2 ≤ (Q.filter (B.Adj y)).card
  let L := U.filter fun y => (P.filter (R.Adj y)).card ≤ 1 ∧ (Q.filter (B.Adj y)).card ≤ 1
  have hHU : H ⊆ U := filter_subset _ _
  have hUU : U_exc ⊆ U := filter_subset _ _
  have hVU : V_exc ⊆ U := filter_subset _ _
  have hLU : L ⊆ U := filter_subset _ _
  have hDHU : Disjoint H U_exc := Finset.disjoint_left.mpr fun y h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
  have hDHV : Disjoint H V_exc := Finset.disjoint_left.mpr fun y h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
  have hDHL : Disjoint H L := Finset.disjoint_left.mpr fun y h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
  have hDUV : Disjoint U_exc V_exc := Finset.disjoint_left.mpr fun y h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
  have hDUL : Disjoint U_exc L := Finset.disjoint_left.mpr fun y h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
  have hDVL : Disjoint V_exc L := Finset.disjoint_left.mpr fun y h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
  have hUn : H ∪ U_exc ∪ V_exc ∪ L = U := by
    ext y; simp only [H, U_exc, V_exc, L, mem_union, mem_filter]
    constructor
    · rintro (((h | h) | h) | h) <;> exact h.1
    · intro hy
      by_cases h1 : 2 ≤ (P.filter (R.Adj y)).card <;> by_cases h2 : 2 ≤ (Q.filter (B.Adj y)).card
      · exact Or.inl (Or.inl (Or.inl ⟨hy, h1, h2⟩))
      · exact Or.inl (Or.inl (Or.inr ⟨hy, h1, by omega⟩))
      · exact Or.inl (Or.inr ⟨hy, by omega, h2⟩)
      · exact Or.inr ⟨hy, by omega, by omega⟩
  have hsum12 : H.card + U_exc.card + V_exc.card + L.card = 12 := by
    have h1 := card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hDHL, hDUL⟩, hDVL⟩)
    have h2 := card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hDHV, hDUV⟩)
    have h3 := card_union_of_disjoint hDHU
    rw [hUn, hU] at h1; omega
  have hsymP : ∀ y : V, (P.filter fun p => R.Adj p y).card = (P.filter (R.Adj y)).card := fun y => by
    congr 1; ext p; simp only [mem_filter]; exact ⟨fun ⟨hp, h⟩ => ⟨hp, h.symm⟩, fun ⟨hp, h⟩ => ⟨hp, h.symm⟩⟩
  have hsymQ : ∀ y : V, (Q.filter fun q => B.Adj q y).card = (Q.filter (B.Adj y)).card := fun y => by
    congr 1; ext q; simp only [mem_filter]; exact ⟨fun ⟨hq, h⟩ => ⟨hq, h.symm⟩, fun ⟨hq, h⟩ => ⟨hq, h.symm⟩⟩
  have hDH : D ⊆ H := fun y hy => mem_filter.mpr ⟨hDU hy, by rw [← hsymP]; exact hregR_D.2 y hy, by rw [← hsymQ]; exact hregB_D.2 y hy⟩
  have hH6 : 6 ≤ H.card := hD6 ▸ card_le_card hDH
  -- Both rectangles stay regular on `H`!
  have hregR_H : RegRect R P H := by
    refine ⟨fun p hp => ?_, fun y hy => by rw [hsymP]; exact (mem_filter.mp hy).2.1⟩
    rw [filter_not_R_eq_B hRB (fun y hy => hcross p (hPsub hp) y (hHU hy))]
    by_contra hgt
    obtain ⟨y1, hy1, y2, hy2, hy12⟩ := one_lt_card.mp (by omega : 1 < (H.filter (B.Adj p)).card)
    have hy1H := (mem_filter.mp hy1).1; have hy2H := (mem_filter.mp hy2).1
    have hpath := reg_all_ten_paths hQ5 hD6 hregB_D hy12
      (by rw [hsymQ]; exact (mem_filter.mp hy1H).2.2) (by rw [hsymQ]; exact (mem_filter.mp hy2H).2.2)
    have hLsub : insert y1 (insert y2 D) ⊆ U := insert_subset (hHU hy1H) (insert_subset (hHU hy2H) hDU)
    exact hnoB (bipPath5_with_apex_c12 (mem_insert_self _ _) (mem_insert_of_mem (mem_insert_self _ _))
      (hdisj.mono hQsub hLsub) (Finset.disjoint_left.mp hDPQ hp)
      (fun h => Finset.disjoint_left.mp hdisj (hPsub hp) (hLsub h))
      hpath (mem_filter.mp hy1).2 (mem_filter.mp hy2).2)
  have hregB_H : RegRect B Q H := by
    refine ⟨fun q hq => ?_, fun y hy => by rw [hsymQ]; exact (mem_filter.mp hy).2.2⟩
    rw [filter_not_R_eq_B hRB.symm (fun y hy => (hcross q (hQsub hq) y (hHU hy)).symm)]
    by_contra hgt
    obtain ⟨y1, hy1, y2, hy2, hy12⟩ := one_lt_card.mp (by omega : 1 < (H.filter (R.Adj q)).card)
    have hy1H := (mem_filter.mp hy1).1; have hy2H := (mem_filter.mp hy2).1
    have hpath := reg_all_ten_paths hP5 hD6 hregR_D hy12
      (by rw [hsymP]; exact (mem_filter.mp hy1H).2.1) (by rw [hsymP]; exact (mem_filter.mp hy2H).2.1)
    have hLsub : insert y1 (insert y2 D) ⊆ U := insert_subset (hHU hy1H) (insert_subset (hHU hy2H) hDU)
    exact hnoR (bipPath5_with_apex_c12 (mem_insert_self _ _) (mem_insert_of_mem (mem_insert_self _ _))
      (hdisj.mono hPsub hLsub) (Finset.disjoint_right.mp hDPQ hq)
      (fun h => Finset.disjoint_left.mp hdisj (hQsub hq) (hLsub h))
      hpath (mem_filter.mp hy1).2 (mem_filter.mp hy2).2)
  -- `U_exc.card ≤ 1` and `V_exc.card ≤ 1`!
  have hU1 : U_exc.card ≤ 1 := by
    by_contra hgt
    obtain ⟨u1, hu1, u2, hu2, hu12⟩ := one_lt_card.mp (by omega : 1 < U_exc.card)
    have hr1Q : 4 ≤ (Q.filter (R.Adj u1)).card := by
      have := card_filter_R_add_B hRB (S := Q) (u := u1) fun q hq =>
        (hcross q (hQsub hq) u1 (hUU hu1)).imp (fun h => h.symm) (fun h => h.symm)
      have := (mem_filter.mp hu1).2.2; omega
    have hr2Q : 4 ≤ (Q.filter (R.Adj u2)).card := by
      have := card_filter_R_add_B hRB (S := Q) (u := u2) fun q hq =>
        (hcross q (hQsub hq) u2 (hUU hu2)).imp (fun h => h.symm) (fun h => h.symm)
      have := (mem_filter.mp hu2).2.2; omega
    have hinter : ((Q.filter (R.Adj u1)) ∩ (Q.filter (R.Adj u2))).Nonempty := by
      rw [← card_pos]
      have hcu := card_union_add_card_inter (Q.filter (R.Adj u1)) (Q.filter (R.Adj u2))
      have hun : (Q.filter (R.Adj u1) ∪ Q.filter (R.Adj u2)).card ≤ 5 :=
        (card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))).trans (by omega)
      omega
    obtain ⟨q, hq⟩ := hinter
    have hqQ : q ∈ Q := (mem_filter.mp (mem_inter.mp hq).1).1
    have hq1 : R.Adj q u1 := (mem_filter.mp (mem_inter.mp hq).1).2.symm
    have hq2 : R.Adj q u2 := (mem_filter.mp (mem_inter.mp hq).2).2.symm
    have hpath := reg_all_ten_paths hP5 hD6 hregR_D hu12
      (by rw [hsymP]; exact (mem_filter.mp hu1).2.1) (by rw [hsymP]; exact (mem_filter.mp hu2).2.1)
    have hLsub : insert u1 (insert u2 D) ⊆ U := insert_subset (hUU hu1) (insert_subset (hUU hu2) hDU)
    exact hnoR (bipPath5_with_apex_c12 (mem_insert_self _ _) (mem_insert_of_mem (mem_insert_self _ _))
      (hdisj.mono hPsub hLsub) (Finset.disjoint_right.mp hDPQ hqQ)
      (fun h => Finset.disjoint_left.mp hdisj (hQsub hqQ) (hLsub h)) hpath hq1 hq2)
  have hV1 : V_exc.card ≤ 1 := by
    by_contra hgt
    obtain ⟨v1, hv1, v2, hv2, hv12⟩ := one_lt_card.mp (by omega : 1 < V_exc.card)
    have hb1P : 4 ≤ (P.filter (B.Adj v1)).card := by
      have := card_filter_R_add_B hRB (S := P) (u := v1) fun p hp =>
        (hcross p (hPsub hp) v1 (hVU hv1)).imp (fun h => h.symm) (fun h => h.symm)
      have := (mem_filter.mp hv1).2.1; omega
    have hb2P : 4 ≤ (P.filter (B.Adj v2)).card := by
      have := card_filter_R_add_B hRB (S := P) (u := v2) fun p hp =>
        (hcross p (hPsub hp) v2 (hVU hv2)).imp (fun h => h.symm) (fun h => h.symm)
      have := (mem_filter.mp hv2).2.1; omega
    have hinter : ((P.filter (B.Adj v1)) ∩ (P.filter (B.Adj v2))).Nonempty := by
      rw [← card_pos]
      have hcu := card_union_add_card_inter (P.filter (B.Adj v1)) (P.filter (B.Adj v2))
      have hun : (P.filter (B.Adj v1) ∪ P.filter (B.Adj v2)).card ≤ 5 :=
        (card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))).trans (by omega)
      omega
    obtain ⟨p, hp⟩ := hinter
    have hpP : p ∈ P := (mem_filter.mp (mem_inter.mp hp).1).1
    have hp1 : B.Adj p v1 := (mem_filter.mp (mem_inter.mp hp).1).2.symm
    have hp2 : B.Adj p v2 := (mem_filter.mp (mem_inter.mp hp).2).2.symm
    have hpath := reg_all_ten_paths hQ5 hD6 hregB_D hv12
      (by rw [hsymQ]; exact (mem_filter.mp hv1).2.2) (by rw [hsymQ]; exact (mem_filter.mp hv2).2.2)
    have hLsub : insert v1 (insert v2 D) ⊆ U := insert_subset (hVU hv1) (insert_subset (hVU hv2) hDU)
    exact hnoB (bipPath5_with_apex_c12 (mem_insert_self _ _) (mem_insert_of_mem (mem_insert_self _ _))
      (hdisj.mono hQsub hLsub) (Finset.disjoint_left.mp hDPQ hpP)
      (fun h => Finset.disjoint_left.mp hdisj (hPsub hpP) (hLsub h)) hpath hp1 hp2)
  -- Eliminate `H.card ≥ 8` by the counting bound on `Z13 = insert z U` (line 1879)!
  have hH7 : H.card ≤ 7 := by
    by_contra hgt7
    have hH8 : 8 ≤ H.card := by omega
    let Z13 := insert z U
    have hZ13 : Z13.card = 13 := by rw [card_insert_of_notMem hzU, hU]
    have hge24 : 24 ≤ edgeCountIn R Z13 + edgeCountIn B Z13 := rb_edge_sum_ge_24 hcov hZ13 hG54
    have hHZ : H ⊆ Z13 := hHU.trans (subset_insert z U)
    let W := Z13 \ H
    have hDHW : Disjoint H W := disjoint_sdiff
    have hHW_un : H ∪ W = Z13 := union_sdiff_of_subset hHZ
    have hW_card : W.card = 13 - H.card := by rw [card_sdiff_of_subset hHZ, hZ13]
    have hR_H1 : edgeCountIn R H ≤ 1 := no_two_edges_in_reg7 hP5 (by omega) (hdisj.mono hPsub hHU) hregR_H hnoR
    have hB_H1 : edgeCountIn B H ≤ 1 := no_two_edges_in_reg7 hQ5 (by omega) (hdisj.mono hQsub hHU) hregB_H hnoB
    have hw_notRows : ∀ w ∈ W, w ∉ Rows := fun w hw => by
      rcases mem_insert.mp (mem_sdiff.mp hw).1 with rfl | hwU
      · exact hzRows
      · exact Finset.disjoint_right.mp hdisj hwU
    have hR_cross : crossEdges R H W ≤ W.card := by
      rw [crossEdges_comm, crossEdges_eq_sum_degIn]
      exact (sum_le_sum fun w hw => reg_outside_deg_le_1 hP5 hH6 (hdisj.mono hPsub hHU) hregR_H hnoR
        (fun h => hw_notRows w hw (hPsub h)) (mem_sdiff.mp hw).2).trans (by simp)
    have hB_cross : crossEdges B H W ≤ W.card := by
      rw [crossEdges_comm, crossEdges_eq_sum_degIn]
      exact (sum_le_sum fun w hw => reg_outside_deg_le_1 hQ5 hH6 (hdisj.mono hQsub hHU) hregB_H hnoB
        (fun h => hw_notRows w hw (hQsub h)) (mem_sdiff.mp hw).2).trans (by simp)
    have hW_rb := rb_edge_sum_le_choose_two hRB W
    have hR_sp := edgeCountIn_union_disjoint R hDHW
    have hB_sp := edgeCountIn_union_disjoint B hDHW
    rw [hHW_un] at hR_sp hB_sp
    have hW5 : W.card ≤ 5 := by omega
    have hW_quad : W.card * (W.card - 1) ≤ 20 := by
      interval_cases W.card <;> decide
    omega
  have hL3 : 3 ≤ L.card := by omega
  have hgoodR : GoodHRect R P H := Or.inl ⟨hH6, hregR_H⟩
  have hgoodB : GoodHRect B Q H := Or.inl ⟨hH6, hregB_H⟩
  refine ⟨P, Q, H, U_exc, V_exc, L, hP5, hQ5, hDPQ, hPQ, hHU, hUU, hVU, hLU,
    hDHU, hDHV, hDHL, hDUV, hDUL, hDVL, hUn, ⟨by omega, hH7⟩, hU1, hV1, hL3,
    fun y hy => (mem_filter.mp hy).2, fun y hy => (mem_filter.mp hy).2,
    fun y hy => (mem_filter.mp hy).2, fun y hy => (mem_filter.mp hy).2,
    hgoodR, hgoodB, ?_, ?_, fun h5 => by omega⟩
  · intro u hu
    exact u_implies_P_full_blue_L hRB hP5 hQ5 hDPQ (hdisj.mono hPsub hHU) (hdisj.mono hPsub hLU)
      (hdisj.mono hQsub hHU) (hdisj.mono hQsub hLU) hDHL
      (Finset.disjoint_right.mp (hdisj.mono hPsub hUU) hu) (Finset.disjoint_right.mp (hdisj.mono hQsub hUU) hu)
      (Finset.disjoint_right.mp hDHU hu) (Finset.disjoint_left.mp hDUL hu)
      (fun p hp l hl => hcross p (hPsub hp) l (hLU hl))
      (fun q hq => hcross q (hQsub hq) u (hUU hu))
      (fun q hq l hl => hcross q (hQsub hq) l (hLU hl))
      hnoR hgoodR hL3 (mem_filter.mp hu).2.1 (mem_filter.mp hu).2.2 (fun l hl => (mem_filter.mp hl).2.2)
  · intro v hv
    exact u_implies_P_full_blue_L hRB.symm hQ5 hP5 hDPQ.symm (hdisj.mono hQsub hHU) (hdisj.mono hQsub hLU)
      (hdisj.mono hPsub hHU) (hdisj.mono hPsub hLU) hDHL
      (Finset.disjoint_right.mp (hdisj.mono hQsub hVU) hv) (Finset.disjoint_right.mp (hdisj.mono hPsub hVU) hv)
      (Finset.disjoint_right.mp hDHV hv) (Finset.disjoint_left.mp hDVL hv)
      (fun q hq l hl => (hcross q (hQsub hq) l (hLU hl)).symm)
      (fun p hp => (hcross p (hPsub hp) v (hVU hv)).symm)
      (fun p hp l hl => (hcross p (hPsub hp) l (hLU hl)).symm)
      hnoB hgoodB hL3 (mem_filter.mp hv).2.2 (mem_filter.mp hv).2.1 (fun l hl => (mem_filter.mp hl).2.1)

/-- Helper for `h = 5` propagation (line 1877): two distinct outside vertices `u1 ≠ u2` each seeing
    `≥ 2` rows of `P` have a 10-path through `P` with 4 internal labels in `H` (`|H| = 5`, `GoodHRect C P H`). -/
private lemma bipPath5_two_outside_in_H5 {C : SimpleGraph V}
    {P H : Finset V} {u1 u2 : V}
    (hP5 : P.card = 5) (hH5 : H.card = 5) (hgood : GoodHRect C P H)
    (hu12 : u1 ≠ u2) (hu1H : u1 ∉ H) (hu2H : u2 ∉ H)
    (hd1 : 2 ≤ (P.filter (C.Adj u1)).card) (hd2 : 2 ≤ (P.filter (C.Adj u2)).card) :
    HasBipPath (fun (p : P) (y : ↥(insert u1 (insert u2 H))) => C.Adj p.1 y.1) 5
      ⟨u1, mem_insert_self _ _⟩ ⟨u2, mem_insert_of_mem (mem_insert_self _ _)⟩ := by
  obtain ⟨p0, hp0⟩ := card_pos.mp (by omega : 0 < (P.filter (C.Adj u1)).card)
  have hp0P : p0 ∈ P := (mem_filter.mp hp0).1; have hp0u1 : C.Adj p0 u1 := (mem_filter.mp hp0).2.symm
  have hp4_pos : 0 < ((P.filter (C.Adj u2)).erase p0).card := by
    by_cases hm : p0 ∈ P.filter (C.Adj u2); rw [card_erase_of_mem hm]; omega; rw [erase_eq_of_notMem hm]; omega
  obtain ⟨p4, hp4⟩ := card_pos.mp hp4_pos
  have hp40 : p4 ≠ p0 := (mem_erase.mp hp4).1
  have hp4P : p4 ∈ P := (mem_filter.mp (mem_erase.mp hp4).2).1
  have hp4u2 : C.Adj p4 u2 := (mem_filter.mp (mem_erase.mp hp4).2).2.symm
  obtain ⟨p1, p2, p3, hp12, hp13, hp23, hP3eq⟩ := card_eq_three.mp
    (by rw [card_erase_of_mem (mem_erase.mpr ⟨hp40, hp4P⟩), card_erase_of_mem hp0P, hP5] : ((P.erase p0).erase p4).card = 3)
  have hmemP : ∀ x ∈ ({p1, p2, p3} : Finset V), x ∈ P ∧ x ≠ p4 ∧ x ≠ p0 := fun x hx => by
    have hx' : x ∈ (P.erase p0).erase p4 := hP3eq ▸ hx
    exact ⟨erase_subset _ _ (erase_subset _ _ hx'), (mem_erase.mp hx').1, (mem_erase.mp (erase_subset _ _ hx')).1⟩
  have ⟨hp1P, hp14, hp10⟩ := hmemP p1 (by simp)
  have ⟨hp2P, hp24, hp20⟩ := hmemP p2 (by simp)
  have ⟨hp3P, hp34, hp30⟩ := hmemP p3 (by simp)
  have hndP : ([⟨p0, hp0P⟩, ⟨p1, hp1P⟩, ⟨p2, hp2P⟩, ⟨p3, hp3P⟩, ⟨p4, hp4P⟩] : List P).Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, Subtype.mk.injEq, List.nodup_nil, not_false_eq_true, and_true]
    exact ⟨⟨hp10.symm, hp20.symm, hp30.symm, hp40.symm⟩, ⟨hp12, hp13, hp14⟩, ⟨hp23, hp24⟩, hp34⟩
  let L := insert u1 (insert u2 H)
  have hmk : ∀ (d0 d1 d2 d3 : V), d0 ∈ H → d1 ∈ H → d2 ∈ H → d3 ∈ H →
      ([d0, d1, d2, d3] : List V).Nodup →
      (C.Adj p0 d0 ∧ C.Adj p1 d0) → (C.Adj p1 d1 ∧ C.Adj p2 d1) →
      (C.Adj p2 d2 ∧ C.Adj p3 d2) → (C.Adj p3 d3 ∧ C.Adj p4 d3) →
      HasBipPath (fun (p : P) (y : L) => C.Adj p.1 y.1) 5
        ⟨u1, mem_insert_self _ _⟩ ⟨u2, mem_insert_of_mem (mem_insert_self _ _)⟩ := by
    intro d0 d1 d2 d3 hd0 hd1 hd2 hd3 hndD h0 h1 h2 h3
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true] at hndD
    obtain ⟨⟨h01, h02, h03⟩, ⟨h12, h13⟩, h23⟩ := hndD
    refine bipPath5_of_explicit ⟨p0, hp0P⟩ ⟨p1, hp1P⟩ ⟨p2, hp2P⟩ ⟨p3, hp3P⟩ ⟨p4, hp4P⟩
      ⟨u1, mem_insert_self _ _⟩ ⟨d0, mem_insert_of_mem (mem_insert_of_mem hd0)⟩
      ⟨d1, mem_insert_of_mem (mem_insert_of_mem hd1)⟩ ⟨d2, mem_insert_of_mem (mem_insert_of_mem hd2)⟩
      ⟨d3, mem_insert_of_mem (mem_insert_of_mem hd3)⟩ ⟨u2, mem_insert_of_mem (mem_insert_self _ _)⟩
      hndP ?_ ⟨hp0u1, h0.1⟩ ⟨h0.2, h1.1⟩ ⟨h1.2, h2.1⟩ ⟨h2.2, h3.1⟩ ⟨h3.2, hp4u2⟩
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, Subtype.mk.injEq, List.nodup_nil, not_false_eq_true, and_true]
    exact ⟨⟨fun h => hu1H (h ▸ hd0), fun h => hu1H (h ▸ hd1), fun h => hu1H (h ▸ hd2), fun h => hu1H (h ▸ hd3), hu12⟩,
      ⟨h01, h02, h03, fun h => hu2H (h ▸ hd0)⟩, ⟨h12, h13, fun h => hu2H (h ▸ hd1)⟩,
      ⟨h23, fun h => hu2H (h ▸ hd2)⟩, fun h => hu2H (h ▸ hd3)⟩
  rcases hgood with ⟨hH6, _⟩ | ⟨_, hmiss1⟩ | ⟨_, pdef, _, hfull, hpdef_deg⟩
  · omega
  · have hgap4 : ∀ a ∈ P, ∀ b ∈ P, 4 ≤ (H.filter fun h => C.Adj a h ∧ C.Adj b h).card := fun a ha b hb => by
      have htot := Finset.card_filter_add_card_filter_not (s := H) (p := fun h => C.Adj a h ∧ C.Adj b h)
      have hle : (H.filter fun h => ¬ (C.Adj a h ∧ C.Adj b h)).card ≤
          ((P ×ˢ H).filter fun e : V × V => ¬ C.Adj e.1 e.2).card := by
        refine card_le_card_of_injOn (fun h => if C.Adj a h then (b, h) else (a, h)) ?_ ?_
        · intro h hh; obtain ⟨hhH, hn⟩ := mem_filter.mp (mem_coe.mp hh)
          rw [mem_coe]; dsimp only
          by_cases hA : C.Adj a h
          · rw [ite_eq_left hA]; exact mem_filter.mpr ⟨mem_product.mpr ⟨hb, hhH⟩, fun hB => hn ⟨hA, hB⟩⟩
          · rw [ite_eq_right hA]; exact mem_filter.mpr ⟨mem_product.mpr ⟨ha, hhH⟩, hA⟩
        · intro x1 _ x2 _ hEq; dsimp only at hEq
          have h2 := congrArg Prod.snd hEq; split_ifs at h2 <;> exact h2
      omega
    obtain ⟨d0, hd0⟩ := card_pos.mp (by have := hgap4 p0 hp0P p1 hp1P; omega : 0 < (H.filter fun h => C.Adj p0 h ∧ C.Adj p1 h).card)
    obtain ⟨d1, hd1'⟩ := card_pos.mp (by
      have h := hgap4 p1 hp1P p2 hp2P
      have hle := card_sdiff_add_card_inter (H.filter fun h => C.Adj p1 h ∧ C.Adj p2 h) ({d0} : Finset V)
      have hi : ((H.filter fun h => C.Adj p1 h ∧ C.Adj p2 h) ∩ ({d0} : Finset V)).card ≤ 1 := (card_le_card inter_subset_right).trans (by simp)
      omega : 0 < ((H.filter fun h => C.Adj p1 h ∧ C.Adj p2 h) \ ({d0} : Finset V)).card)
    obtain ⟨d2, hd2'⟩ := card_pos.mp (by
      have h := hgap4 p2 hp2P p3 hp3P
      have hle := card_sdiff_add_card_inter (H.filter fun h => C.Adj p2 h ∧ C.Adj p3 h) ({d0, d1} : Finset V)
      have hi : ((H.filter fun h => C.Adj p2 h ∧ C.Adj p3 h) ∩ ({d0, d1} : Finset V)).card ≤ 2 := (card_le_card inter_subset_right).trans card_le_two
      omega : 0 < ((H.filter fun h => C.Adj p2 h ∧ C.Adj p3 h) \ ({d0, d1} : Finset V)).card)
    obtain ⟨d3, hd3'⟩ := card_pos.mp (by
      have h := hgap4 p3 hp3P p4 hp4P
      have hle := card_sdiff_add_card_inter (H.filter fun h => C.Adj p3 h ∧ C.Adj p4 h) ({d0, d1, d2} : Finset V)
      have hi : ((H.filter fun h => C.Adj p3 h ∧ C.Adj p4 h) ∩ ({d0, d1, d2} : Finset V)).card ≤ 3 :=
        (card_le_card inter_subset_right).trans (by
          calc ({d0, d1, d2} : Finset V).card ≤ ({d1, d2} : Finset V).card + 1 := card_insert_le _ _
            _ ≤ 2 + 1 := Nat.add_le_add_right card_le_two 1)
      omega : 0 < ((H.filter fun h => C.Adj p3 h ∧ C.Adj p4 h) \ ({d0, d1, d2} : Finset V)).card)
    have hd10 : d1 ≠ d0 := by have := (mem_sdiff.mp hd1').2; simp only [mem_singleton] at this; exact this
    have hd2n : d2 ≠ d0 ∧ d2 ≠ d1 := by have := (mem_sdiff.mp hd2').2; simp only [mem_insert, mem_singleton, not_or] at this; exact this
    have hd3n : d3 ≠ d0 ∧ d3 ≠ d1 ∧ d3 ≠ d2 := by have := (mem_sdiff.mp hd3').2; simp only [mem_insert, mem_singleton, not_or] at this; exact this
    exact hmk d0 d1 d2 d3 (mem_filter.mp hd0).1 (mem_filter.mp (mem_sdiff.mp hd1').1).1
      (mem_filter.mp (mem_sdiff.mp hd2').1).1 (mem_filter.mp (mem_sdiff.mp hd3').1).1
      (by simp [hd10.symm, hd2n.1.symm, hd2n.2.symm, hd3n.1.symm, hd3n.2.1.symm, hd3n.2.2.symm])
      (mem_filter.mp hd0).2 (mem_filter.mp (mem_sdiff.mp hd1').1).2
      (mem_filter.mp (mem_sdiff.mp hd2').1).2 (mem_filter.mp (mem_sdiff.mp hd3').1).2
  · -- 4 full rows + `pdef` seeing `≥ 2`: pick 2 common red labels `ha, hb` seen by ALL of `P`, and 2 others `hc, hd`!
    obtain ⟨ha, hha, hb, hhb, hhab⟩ := one_lt_card.mp (by omega : 1 < (H.filter (C.Adj pdef)).card)
    have hhaH : ha ∈ H := (mem_filter.mp hha).1; have hda : C.Adj pdef ha := (mem_filter.mp hha).2
    have hhbH : hb ∈ H := (mem_filter.mp hhb).1; have hdb : C.Adj pdef hb := (mem_filter.mp hhb).2
    have hall_a : ∀ p ∈ P, C.Adj p ha := fun p hp => by by_cases h : p = pdef; exact h ▸ hda; exact hfull p hp h ha hhaH
    have hall_b : ∀ p ∈ P, C.Adj p hb := fun p hp => by by_cases h : p = pdef; exact h ▸ hdb; exact hfull p hp h hb hhbH
    obtain ⟨hc, hhc, hd, hhd, hhcd⟩ := one_lt_card.mp (by rw [card_erase_of_mem (mem_erase.mpr ⟨hhab.symm, hhbH⟩), card_erase_of_mem hhaH, hH5]; omega : 1 < ((H.erase ha).erase hb).card)
    have hhcH : hc ∈ H := erase_subset _ _ (erase_subset _ _ hhc)
    have hcb : hc ≠ hb := (mem_erase.mp hhc).1; have hca : hc ≠ ha := (mem_erase.mp (erase_subset _ _ hhc)).1
    have hhdH : hd ∈ H := erase_subset _ _ (erase_subset _ _ hhd)
    have hdb' : hd ≠ hb := (mem_erase.mp hhd).1; have hda' : hd ≠ ha := (mem_erase.mp (erase_subset _ _ hhd)).1
    by_cases h01 : p0 = pdef ∨ p1 = pdef
    · have h2n : p2 ≠ pdef := by rcases h01 with rfl | rfl; exact hp20; exact hp12.symm
      have h3n : p3 ≠ pdef := by rcases h01 with rfl | rfl; exact hp30; exact hp13.symm
      have h4n : p4 ≠ pdef := by rcases h01 with rfl | rfl; exact hp40; exact hp14.symm
      exact hmk ha hb hc hd hhaH hhbH hhcH hhdH (by simp [hhab, hca.symm, hcb.symm, hda'.symm, hdb'.symm, hhcd])
        ⟨hall_a p0 hp0P, hall_a p1 hp1P⟩ ⟨hall_b p1 hp1P, hall_b p2 hp2P⟩
        ⟨hfull p2 hp2P h2n hc hhcH, hfull p3 hp3P h3n hc hhcH⟩ ⟨hfull p3 hp3P h3n hd hhdH, hfull p4 hp4P h4n hd hhdH⟩
    · push Not at h01
      by_cases h2d : p2 = pdef
      · have h3n : p3 ≠ pdef := h2d ▸ hp23.symm
        have h4n : p4 ≠ pdef := h2d ▸ hp24.symm
        exact hmk hc ha hb hd hhcH hhaH hhbH hhdH (by simp [hca, hcb, hhcd, hhab, hda'.symm, hdb'.symm])
          ⟨hfull p0 hp0P h01.1 hc hhcH, hfull p1 hp1P h01.2 hc hhcH⟩ ⟨hall_a p1 hp1P, hall_a p2 hp2P⟩
          ⟨hall_b p2 hp2P, hall_b p3 hp3P⟩ ⟨hfull p3 hp3P h3n hd hhdH, hfull p4 hp4P h4n hd hhdH⟩
      · exact hmk hc hd ha hb hhcH hhdH hhaH hhbH (by simp [hhcd, hca, hcb, hda', hdb', hhab])
          ⟨hfull p0 hp0P h01.1 hc hhcH, hfull p1 hp1P h01.2 hc hhcH⟩ ⟨hfull p1 hp1P h01.2 hd hhdH, hfull p2 hp2P h2d hd hhdH⟩
          ⟨hall_a p2 hp2P, hall_a p3 hp3P⟩ ⟨hall_b p3 hp3P, hall_b p4 hp4P⟩

/-- **Propagation Theorem (§7.3):**
    Converts `SelectionOutcome R B Rows U` into `PropagatedOutcome R B Rows U` (`5 ≤ h ≤ 7`). -/
private lemma twohole_propagate {R B G : SimpleGraph V}
    (hcov : ∀ u v : V, u ≠ v → R.Adj u v ∨ B.Adj u v ∨ G.Adj u v)
    (hRB : Disjoint R B) {Rows U : Finset V} {z : V}
    (hU : U.card = 12) (hdisj : Disjoint Rows U) (hzU : z ∉ U) (hzRows : z ∉ Rows)
    (hcross : ∀ r ∈ Rows, ∀ y ∈ U, R.Adj r y ∨ B.Adj r y)
    (hG54 : edgeCountIn G (insert z U) ≤ 54)
    (hnoR : ¬ (cycleGraph 12 ⊑ R)) (hnoB : ¬ (cycleGraph 12 ⊑ B))
    (hsel : SelectionOutcome R B Rows U) :
    PropagatedOutcome R B Rows U := by
  obtain ⟨P, Q, D, hP5, hQ5, hDPQ, hPQ, hDU, hD6, hpathsD, hcase⟩ := hsel
  rcases hcase with ⟨hregR_D, hregB_D⟩ | ⟨u, huD, hbu1, hru2, hQmissH0, hP_alt⟩
  · exact propagate_regular hcov hRB hU hdisj hzU hzRows hcross hG54 hnoR hnoB hP5 hQ5 hDPQ hPQ hDU hD6 hregR_D hregB_D
  · -- Outcome 2: `H0 = D.erase u` (`|H0| = 5`).
    have hPsub : P ⊆ Rows := hPQ ▸ subset_union_left
    have hQsub : Q ⊆ Rows := hPQ ▸ subset_union_right
    set H0 := D.erase u
    have hH0_5 : H0.card = 5 := by rw [card_erase_of_mem huD, hD6]
    have hH0U : H0 ⊆ U := (erase_subset _ _).trans hDU
    have hu_notH0 : u ∉ H0 := notMem_erase u D
    have hsymP : ∀ y : V, (P.filter fun p => R.Adj p y).card = (P.filter (R.Adj y)).card := fun y => by
      congr 1; ext p; simp only [mem_filter]; exact ⟨fun ⟨hp, h⟩ => ⟨hp, h.symm⟩, fun ⟨hp, h⟩ => ⟨hp, h.symm⟩⟩
    have hsymQ : ∀ y : V, (Q.filter fun q => B.Adj q y).card = (Q.filter (B.Adj y)).card := fun y => by
      congr 1; ext q; simp only [mem_filter]; exact ⟨fun ⟨hq, h⟩ => ⟨hq, h.symm⟩, fun ⟨hq, h⟩ => ⟨hq, h.symm⟩⟩
    -- Every `h ∈ H0` has `r_P(h) ≥ 4` and `b_Q(h) ≥ 4`!
    have hH0_b4 : ∀ h ∈ H0, 4 ≤ (Q.filter (B.Adj h)).card := fun h hh => by
      rw [← hsymQ]
      have htot := Finset.card_filter_add_card_filter_not (s := Q) (p := fun q => B.Adj q h)
      have hle : (Q.filter fun q => ¬ B.Adj q h).card ≤ ((Q ×ˢ H0).filter fun e : V × V => ¬ B.Adj e.1 e.2).card :=
        card_le_card_of_injOn (fun q => (q, h))
          (fun q hq => mem_coe.mpr (mem_filter.mpr ⟨mem_product.mpr ⟨(mem_filter.mp (mem_coe.mp hq)).1, hh⟩, (mem_filter.mp (mem_coe.mp hq)).2⟩))
          (fun _ _ _ _ hEq => (Prod.mk.inj hEq).1)
      omega
    have hH0_r4 : ∀ h ∈ H0, 4 ≤ (P.filter (R.Adj h)).card := fun h hh => by
      rw [← hsymP]
      rcases hP_alt with hPmiss1 | ⟨p0, hp0P, hfull, _⟩
      · have htot := Finset.card_filter_add_card_filter_not (s := P) (p := fun p => R.Adj p h)
        have hle : (P.filter fun p => ¬ R.Adj p h).card ≤ ((P ×ˢ H0).filter fun e : V × V => ¬ R.Adj e.1 e.2).card :=
          card_le_card_of_injOn (fun p => (p, h))
            (fun p hp => mem_coe.mpr (mem_filter.mpr ⟨mem_product.mpr ⟨(mem_filter.mp (mem_coe.mp hp)).1, hh⟩, (mem_filter.mp (mem_coe.mp hp)).2⟩))
            (fun _ _ _ _ hEq => (Prod.mk.inj hEq).1)
        omega
      · have hsub : P.erase p0 ⊆ P.filter fun p => R.Adj p h := fun p hp =>
          mem_filter.mpr ⟨erase_subset _ _ hp, hfull p (erase_subset _ _ hp) (mem_erase.mp hp).1 h hh⟩
        have := card_le_card hsub; rw [card_erase_of_mem hp0P, hP5] at this; exact this
    -- Check if any `y ∈ U \ H0` qualifies for `H` (`r_P(y) ≥ 2 ∧ b_Q(y) ≥ 2`)!
    by_cases hy_prom : ∃ y ∈ U \ H0, 2 ≤ (P.filter (R.Adj y)).card ∧ 2 ≤ (Q.filter (B.Adj y)).card
    · -- Promote to `D' = insert y H0` (`|D'| = 6`), prove `RegRect R P D' ∧ RegRect B Q D'`, call `propagate_regular`!
      obtain ⟨y, hyUH, hry2, hby2⟩ := hy_prom
      have hyU : y ∈ U := (mem_sdiff.mp hyUH).1; have hyH0 : y ∉ H0 := (mem_sdiff.mp hyUH).2
      let D' := insert y H0
      have hD'U : D' ⊆ U := insert_subset hyU hH0U
      have hD'6 : D'.card = 6 := by rw [card_insert_of_notMem hyH0, hH0_5]
      -- Every pair `y1 ≠ y2 ∈ D'` has a red 10-path through `P` inside `U`!
      have hQmissD' : ∀ q ∈ Q, (D'.filter fun z => ¬ B.Adj q z).card ≤ 1 := by
        intro q hq
        rw [filter_not_R_eq_B hRB.symm (fun z hz => (hcross q (hQsub hq) z (hD'U hz)).symm)]
        by_contra hgt
        obtain ⟨y1, hy1, y2, hy2, hy12⟩ := one_lt_card.mp (by omega : 1 < (D'.filter (R.Adj q)).card)
        have hy1D' := (mem_filter.mp hy1).1; have hy2D' := (mem_filter.mp hy2).1
        have hRq1 := (mem_filter.mp hy1).2; have hRq2 := (mem_filter.mp hy2).2
        have hy_path : ∀ (h1 : V) (hh1 : h1 ∈ H0), HasBipPath (fun (p : P) (z : D') => R.Adj p.1 z.1) 5
            ⟨y, mem_insert_self _ _⟩ ⟨h1, mem_insert_of_mem hh1⟩ := by
          intro h1 hh1
          rcases hP_alt with hPmiss1 | ⟨p0, hp0P, hfull, hp0deg⟩
          · refine bipPath5_five_reg_plus_one hP5 hH0_5 hyH0 hh1 ?_
              (fun h hh => by rw [hsymP]; have := hH0_r4 h hh; omega) (by rw [hsymP]; exact hry2)
            intro p hp
            exact (card_le_card_of_injOn (fun h => (p, h))
              (fun h hh => mem_coe.mpr (mem_filter.mpr ⟨mem_product.mpr ⟨hp, (mem_filter.mp (mem_coe.mp hh)).1⟩, (mem_filter.mp (mem_coe.mp hh)).2⟩))
              (fun _ _ _ _ hEq => (Prod.mk.inj hEq).2)).trans hPmiss1
          · exact bipPath5_of_four_full_and_deg2 hP5 hH0_5 hp0P hyH0 hh1 hfull hp0deg (by rw [hsymP]; exact hry2)
        rcases mem_insert.mp hy1D' with rfl | hy1H <;> rcases mem_insert.mp hy2D' with h2eq | hy2H
        · exact hy12 h2eq.symm
        · exact hnoR (bipPath5_with_apex_c12 (mem_insert_self _ _) (mem_insert_of_mem hy2H)
            (hdisj.mono hPsub hD'U) (Finset.disjoint_right.mp hDPQ hq)
            (Finset.disjoint_left.mp (hdisj.mono hQsub hD'U) hq) (hy_path y2 hy2H) hRq1 hRq2)
        · subst h2eq
          exact hnoR (bipPath5_with_apex_c12 (mem_insert_of_mem hy1H) (mem_insert_self _ _)
            (hdisj.mono hPsub hD'U) (Finset.disjoint_right.mp hDPQ hq)
            (Finset.disjoint_left.mp (hdisj.mono hQsub hD'U) hq) (hy_path y1 hy1H).symm hRq1 hRq2)
        · exact hnoR (bipPath5_with_apex_c12 (erase_subset _ _ hy1H) (erase_subset _ _ hy2H)
            (hdisj.mono hPsub hDU) (Finset.disjoint_right.mp hDPQ hq)
            (Finset.disjoint_left.mp (hdisj.mono hQsub hDU) hq)
            (hpathsD y1 (erase_subset _ _ hy1H) y2 (erase_subset _ _ hy2H) hy12) hRq1 hRq2)
      have hregB_D' : RegRect B Q D' := ⟨hQmissD', fun z hz => by
        rw [hsymQ]; rcases mem_insert.mp hz with rfl | hzH; exact hby2; have := hH0_b4 z hzH; omega⟩
      have hregR_D' : RegRect R P D' := by
        refine ⟨fun p hp => ?_, fun z hz => by
          rw [hsymP]; rcases mem_insert.mp hz with rfl | hzH; exact hry2; have := hH0_r4 z hzH; omega⟩
        rw [filter_not_R_eq_B hRB (fun z hz => hcross p (hPsub hp) z (hD'U hz))]
        by_contra hgt
        obtain ⟨y1, hy1, y2, hy2, hy12⟩ := one_lt_card.mp (by omega : 1 < (D'.filter (B.Adj p)).card)
        have hbpath : HasBipPath (fun (q : Q) (z : D') => B.Adj q.1 z.1) 5
            ⟨y1, (mem_filter.mp hy1).1⟩ ⟨y2, (mem_filter.mp hy2).1⟩ := by
          refine bipPath_of_deg_ge_m_and_2 (m := 5) (by decide) hQ5 hD'6 ?_ hregB_D'.2
            (mem_filter.mp hy1).1 (mem_filter.mp hy2).1 hy12
          intro q hq
          have htot := Finset.card_filter_add_card_filter_not (s := D') (p := fun z => B.Adj q z)
          have := hQmissD' q hq; omega
        exact hnoB (bipPath5_with_apex_c12 (mem_filter.mp hy1).1 (mem_filter.mp hy2).1
          (hdisj.mono hQsub hD'U) (Finset.disjoint_left.mp hDPQ hp)
          (Finset.disjoint_left.mp (hdisj.mono hPsub hD'U) hp) hbpath (mem_filter.mp hy1).2 (mem_filter.mp hy2).2)
      exact propagate_regular hcov hRB hU hdisj hzU hzRows hcross hG54 hnoR hnoB hP5 hQ5 hDPQ hPQ hD'U hD'6 hregR_D' hregB_D'
    · -- No `y ∈ U \ H0` qualifies, so `H = H0` (`|H| = 5`)!
      push Not at hy_prom
      let H := U.filter fun y => 2 ≤ (P.filter (R.Adj y)).card ∧ 2 ≤ (Q.filter (B.Adj y)).card
      let U_exc := U.filter fun y => 2 ≤ (P.filter (R.Adj y)).card ∧ (Q.filter (B.Adj y)).card ≤ 1
      let V_exc := U.filter fun y => (P.filter (R.Adj y)).card ≤ 1 ∧ 2 ≤ (Q.filter (B.Adj y)).card
      let L := U.filter fun y => (P.filter (R.Adj y)).card ≤ 1 ∧ (Q.filter (B.Adj y)).card ≤ 1
      have hH_eq_H0 : H = H0 := by
        ext y; simp only [H, mem_filter]
        constructor
        · rintro ⟨hyU, hr2, hb2⟩
          by_contra hyH0; have := hy_prom y (mem_sdiff.mpr ⟨hyU, hyH0⟩) hr2; omega
        · intro hyH0; exact ⟨hH0U hyH0, by have := hH0_r4 y hyH0; omega, by have := hH0_b4 y hyH0; omega⟩
      have hH5 : H.card = 5 := hH_eq_H0 ▸ hH0_5
      have hHU : H ⊆ U := filter_subset _ _
      have hUU : U_exc ⊆ U := filter_subset _ _
      have hVU : V_exc ⊆ U := filter_subset _ _
      have hLU : L ⊆ U := filter_subset _ _
      have hDHU : Disjoint H U_exc := Finset.disjoint_left.mpr fun y h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
      have hDHV : Disjoint H V_exc := Finset.disjoint_left.mpr fun y h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
      have hDHL : Disjoint H L := Finset.disjoint_left.mpr fun y h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
      have hDUV : Disjoint U_exc V_exc := Finset.disjoint_left.mpr fun y h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
      have hDUL : Disjoint U_exc L := Finset.disjoint_left.mpr fun y h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
      have hDVL : Disjoint V_exc L := Finset.disjoint_left.mpr fun y h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
      have hUn : H ∪ U_exc ∪ V_exc ∪ L = U := by
        ext y; simp only [H, U_exc, V_exc, L, mem_union, mem_filter]
        constructor
        · rintro (((h | h) | h) | h) <;> exact h.1
        · intro hy
          by_cases h1 : 2 ≤ (P.filter (R.Adj y)).card <;> by_cases h2 : 2 ≤ (Q.filter (B.Adj y)).card
          · exact Or.inl (Or.inl (Or.inl ⟨hy, h1, h2⟩))
          · exact Or.inl (Or.inl (Or.inr ⟨hy, h1, by omega⟩))
          · exact Or.inl (Or.inr ⟨hy, by omega, h2⟩)
          · exact Or.inr ⟨hy, by omega, by omega⟩
      have hsum12 : H.card + U_exc.card + V_exc.card + L.card = 12 := by
        have h1 := card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hDHL, hDUL⟩, hDVL⟩)
        have h2 := card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hDHV, hDUV⟩)
        have h3 := card_union_of_disjoint hDHU
        rw [hUn, hU] at h1; omega
      have hgoodR : GoodHRect R P H := by
        rw [hH_eq_H0]; rcases hP_alt with h1 | h2; exact Or.inr (Or.inl ⟨hH0_5, h1⟩); exact Or.inr (Or.inr ⟨hH0_5, h2⟩)
      have hgoodB : GoodHRect B Q H := Or.inr (Or.inl ⟨hH5, hH_eq_H0 ▸ hQmissH0⟩)
      -- `U_exc.card ≤ 1` and `V_exc.card ≤ 1` using `bipPath5_two_outside_in_H5`!
      have hU1 : U_exc.card ≤ 1 := by
        by_contra hgt
        obtain ⟨u1, hu1, u2, hu2, hu12⟩ := one_lt_card.mp (by omega : 1 < U_exc.card)
        have hr1Q : 4 ≤ (Q.filter (R.Adj u1)).card := by
          have := card_filter_R_add_B hRB (S := Q) (u := u1) fun q hq =>
            (hcross q (hQsub hq) u1 (hUU hu1)).imp (fun h => h.symm) (fun h => h.symm)
          have := (mem_filter.mp hu1).2.2; omega
        have hr2Q : 4 ≤ (Q.filter (R.Adj u2)).card := by
          have := card_filter_R_add_B hRB (S := Q) (u := u2) fun q hq =>
            (hcross q (hQsub hq) u2 (hUU hu2)).imp (fun h => h.symm) (fun h => h.symm)
          have := (mem_filter.mp hu2).2.2; omega
        have hinter : ((Q.filter (R.Adj u1)) ∩ (Q.filter (R.Adj u2))).Nonempty := by
          rw [← card_pos]
          have hcu := card_union_add_card_inter (Q.filter (R.Adj u1)) (Q.filter (R.Adj u2))
          have hun : (Q.filter (R.Adj u1) ∪ Q.filter (R.Adj u2)).card ≤ 5 :=
            (card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))).trans (by omega)
          omega
        obtain ⟨q, hq⟩ := hinter
        have hqQ : q ∈ Q := (mem_filter.mp (mem_inter.mp hq).1).1
        have hq1 : R.Adj q u1 := (mem_filter.mp (mem_inter.mp hq).1).2.symm
        have hq2 : R.Adj q u2 := (mem_filter.mp (mem_inter.mp hq).2).2.symm
        have hpath := bipPath5_two_outside_in_H5 hP5 hH5 hgoodR hu12
          (Finset.disjoint_right.mp hDHU hu1) (Finset.disjoint_right.mp hDHU hu2)
          (mem_filter.mp hu1).2.1 (mem_filter.mp hu2).2.1
        have hLsub : insert u1 (insert u2 H) ⊆ U := insert_subset (hUU hu1) (insert_subset (hUU hu2) hHU)
        exact hnoR (bipPath5_with_apex_c12 (mem_insert_self _ _) (mem_insert_of_mem (mem_insert_self _ _))
          (hdisj.mono hPsub hLsub) (Finset.disjoint_right.mp hDPQ hqQ)
          (fun h => Finset.disjoint_left.mp hdisj (hQsub hqQ) (hLsub h)) hpath hq1 hq2)
      have hV1 : V_exc.card ≤ 1 := by
        by_contra hgt
        obtain ⟨v1, hv1, v2, hv2, hv12⟩ := one_lt_card.mp (by omega : 1 < V_exc.card)
        have hb1P : 4 ≤ (P.filter (B.Adj v1)).card := by
          have := card_filter_R_add_B hRB (S := P) (u := v1) fun p hp =>
            (hcross p (hPsub hp) v1 (hVU hv1)).imp (fun h => h.symm) (fun h => h.symm)
          have := (mem_filter.mp hv1).2.1; omega
        have hb2P : 4 ≤ (P.filter (B.Adj v2)).card := by
          have := card_filter_R_add_B hRB (S := P) (u := v2) fun p hp =>
            (hcross p (hPsub hp) v2 (hVU hv2)).imp (fun h => h.symm) (fun h => h.symm)
          have := (mem_filter.mp hv2).2.1; omega
        have hinter : ((P.filter (B.Adj v1)) ∩ (P.filter (B.Adj v2))).Nonempty := by
          rw [← card_pos]
          have hcu := card_union_add_card_inter (P.filter (B.Adj v1)) (P.filter (B.Adj v2))
          have hun : (P.filter (B.Adj v1) ∪ P.filter (B.Adj v2)).card ≤ 5 :=
            (card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))).trans (by omega)
          omega
        obtain ⟨p, hp⟩ := hinter
        have hpP : p ∈ P := (mem_filter.mp (mem_inter.mp hp).1).1
        have hp1 : B.Adj p v1 := (mem_filter.mp (mem_inter.mp hp).1).2.symm
        have hp2 : B.Adj p v2 := (mem_filter.mp (mem_inter.mp hp).2).2.symm
        have hpath := bipPath5_two_outside_in_H5 hQ5 hH5 hgoodB hv12
          (Finset.disjoint_right.mp hDHV hv1) (Finset.disjoint_right.mp hDHV hv2)
          (mem_filter.mp hv1).2.2 (mem_filter.mp hv2).2.2
        have hLsub : insert v1 (insert v2 H) ⊆ U := insert_subset (hVU hv1) (insert_subset (hVU hv2) hHU)
        exact hnoB (bipPath5_with_apex_c12 (mem_insert_self _ _) (mem_insert_of_mem (mem_insert_self _ _))
          (hdisj.mono hQsub hLsub) (Finset.disjoint_left.mp hDPQ hpP)
          (fun h => Finset.disjoint_left.mp hdisj (hPsub hpP) (hLsub h)) hpath hp1 hp2)
      have hL3 : 3 ≤ L.card := by omega
      have hu_Uexc : u ∈ U_exc := mem_filter.mpr ⟨hDU huD, hru2, hbu1⟩
      have hinsD : insert u H = D := by rw [hH_eq_H0, insert_erase huD]
      refine ⟨P, Q, H, U_exc, V_exc, L, hP5, hQ5, hDPQ, hPQ, hHU, hUU, hVU, hLU,
        hDHU, hDHV, hDHL, hDUV, hDUL, hDVL, hUn, ⟨by omega, by omega⟩, hU1, hV1, hL3,
        fun y hy => (mem_filter.mp hy).2, fun y hy => (mem_filter.mp hy).2,
        fun y hy => (mem_filter.mp hy).2, fun y hy => (mem_filter.mp hy).2,
        hgoodR, hgoodB, ?_, ?_, fun _ => ⟨u, hu_Uexc, ?_, hH_eq_H0 ▸ hQmissH0⟩⟩
      · intro u' hu'
        exact u_implies_P_full_blue_L hRB hP5 hQ5 hDPQ (hdisj.mono hPsub hHU) (hdisj.mono hPsub hLU)
          (hdisj.mono hQsub hHU) (hdisj.mono hQsub hLU) hDHL
          (Finset.disjoint_right.mp (hdisj.mono hPsub hUU) hu') (Finset.disjoint_right.mp (hdisj.mono hQsub hUU) hu')
          (Finset.disjoint_right.mp hDHU hu') (Finset.disjoint_left.mp hDUL hu')
          (fun p hp l hl => hcross p (hPsub hp) l (hLU hl))
          (fun q hq => hcross q (hQsub hq) u' (hUU hu'))
          (fun q hq l hl => hcross q (hQsub hq) l (hLU hl))
          hnoR hgoodR hL3 (mem_filter.mp hu').2.1 (mem_filter.mp hu').2.2 (fun l hl => (mem_filter.mp hl).2.2)
      · intro v hv
        exact u_implies_P_full_blue_L hRB.symm hQ5 hP5 hDPQ.symm (hdisj.mono hQsub hHU) (hdisj.mono hQsub hLU)
          (hdisj.mono hPsub hHU) (hdisj.mono hPsub hLU) hDHL
          (Finset.disjoint_right.mp (hdisj.mono hQsub hVU) hv) (Finset.disjoint_right.mp (hdisj.mono hPsub hVU) hv)
          (Finset.disjoint_right.mp hDHV hv) (Finset.disjoint_left.mp hDVL hv)
          (fun q hq l hl => (hcross q (hQsub hq) l (hLU hl)).symm)
          (fun p hp => (hcross p (hPsub hp) v (hVU hv)).symm)
          (fun p hp l hl => (hcross p (hPsub hp) l (hLU hl)).symm)
          hnoB hgoodB hL3 (mem_filter.mp hv).2.2 (mem_filter.mp hv).2.1 (fun l hl => (mem_filter.mp hl).2.1)
      · intro y1 hy1 y2 hy2 hy12
        obtain ⟨xs, ys, hxs, hys, hy0, hy5, hadj⟩ := hpathsD y1 (hinsD ▸ hy1) y2 (hinsD ▸ hy2) hy12
        exact ⟨xs, fun j => ⟨(ys j).1, hinsD.symm ▸ (ys j).2⟩, hxs,
          fun a b hEq => hys (Subtype.ext (congrArg (Subtype.val : ↥(insert u H) → V) hEq)),
          Subtype.ext (by dsimp only; exact congrArg (Subtype.val : D → V) hy0),
          Subtype.ext (by dsimp only; exact congrArg (Subtype.val : D → V) hy5), hadj⟩

end
end TwoHolePropagate

/-! ## Section 5: Case Splits (§7.4 and Audited Weak-Row Repair §7.6) -/

section TwoHoleCases

noncomputable section
open scoped Classical

variable {V : Type*} [DecidableEq V]

/-- Ten-paths on `5 × 6` when every row has degree `≥ 3` and every label has degree `≥ 4` (`3 + 4 = 7`). -/
private lemma bipPath5_of_deg_3_and_4 {C : SimpleGraph V}
    {P D : Finset V} (hP : P.card = 5) (hD : D.card = 6)
    (hdegP : ∀ p ∈ P, 3 ≤ (D.filter (C.Adj p)).card)
    (hdegD : ∀ y ∈ D, 4 ≤ (P.filter (C.Adj y)).card)
    {y0 y1 : V} (hy0 : y0 ∈ D) (hy1 : y1 ∈ D) (hy01 : y0 ≠ y1) :
    HasBipPath (fun (a : P) (b : D) => C.Adj a.1 b.1) 5 ⟨y0, hy0⟩ ⟨y1, hy1⟩ := by
  let R' : Option P → D → Prop := fun a b =>
    match a with
    | none => b.1 = y0 ∨ b.1 = y1
    | some p => C.Adj p.1 b.1
  have hcyc : HasBipCycle R' 6 := by
    by_contra hno
    obtain ⟨K, hRK, hnoK, hcl⟩ := exists_maximal_bip_no_cycle (k := 6) (by decide)
      (by rw [Fintype.card_option, Fintype.card_coe, hP]) (by rw [Fintype.card_coe, hD]) R' hno
    have hall : ∀ (p : P) (y : D), K (some p) y := by
      intro p y; by_contra hn
      have hdp : 3 ≤ (univ.filter (K (some p))).card := by
        refine (hdegP p.1 p.2).trans (card_le_card_of_injOn
          (fun z => if hz : z ∈ D then ⟨z, hz⟩ else ⟨y0, hy0⟩) ?_ ?_)
        · intro z hz; obtain ⟨hzD, hC⟩ := mem_filter.mp (mem_coe.mp hz)
          rw [mem_coe]; dsimp only; rw [dite_eq_left hzD]; exact mem_filter.mpr ⟨mem_univ _, hRK (some p) ⟨z, hzD⟩ hC⟩
        · intro z1 hz1 z2 hz2 hEq; dsimp only at hEq
          rw [dite_eq_left (mem_filter.mp (mem_coe.mp hz1)).1, dite_eq_left (mem_filter.mp (mem_coe.mp hz2)).1] at hEq
          exact congrArg Subtype.val hEq
      have hdy : 4 ≤ (univ.filter fun a : Option P => K a y).card := by
        refine (hdegD y.1 y.2).trans (card_le_card_of_injOn
          (fun q => if hq : q ∈ P then some ⟨q, hq⟩ else none) ?_ ?_)
        · intro q hq; obtain ⟨hqP, hC⟩ := mem_filter.mp (mem_coe.mp hq)
          rw [mem_coe]; dsimp only; rw [dite_eq_left hqP]; exact mem_filter.mpr ⟨mem_univ _, hRK (some ⟨q, hqP⟩) y hC.symm⟩
        · intro q1 hq1 q2 hq2 hEq; dsimp only at hEq
          rw [dite_eq_left (mem_filter.mp (mem_coe.mp hq1)).1, dite_eq_left (mem_filter.mp (mem_coe.mp hq2)).1] at hEq
          exact congrArg Subtype.val (Option.some.inj hEq)
      have := hcl (some p) y hn; omega
    exact hnoK (opt_complete_has_cycle5 hP hD hy0 hy1 hy01 hall
      (hRK none ⟨y0, hy0⟩ (Or.inl rfl)) (hRK none ⟨y1, hy1⟩ (Or.inr rfl)))
  exact bipPath_of_dummy_cycle (by omega) hP hD hy0 hy1 hy01 hcyc

/-- Construction A (§7.4, line 1887): two vertex-disjoint crossing edges of colour `C` between `P` and `Q`
    (with both `Q`-ends non-weak on `L`) force `C_12 ⊑ C`. -/
private lemma no_two_disjoint_crossing_links {C : SimpleGraph V}
    {P Q H L : Finset V} (hP5 : P.card = 5) (hQ5 : Q.card = 5)
    (hDPQ : Disjoint P Q) (hDPH : Disjoint P H) (hDPL : Disjoint P L)
    (hDQH : Disjoint Q H) (hDQL : Disjoint Q L) (hDHL : Disjoint H L)
    (hgoodH : GoodHRect C P H)
    (hLmiss : ∀ l ∈ L, (Q.filter fun q => ¬ C.Adj q l).card ≤ 1)
    (hnoC : ¬ (cycleGraph 12 ⊑ C))
    {p1 p2 q1 q2 : V} (hp1 : p1 ∈ P) (hp2 : p2 ∈ P) (hp12 : p1 ≠ p2)
    (hq1 : q1 ∈ Q) (hq2 : q2 ∈ Q) (hq12 : q1 ≠ q2)
    (hdq1 : 2 ≤ (L.filter (C.Adj q1)).card) (hdq2 : 2 ≤ (L.filter (C.Adj q2)).card) :
    ¬ (C.Adj p1 q1 ∧ C.Adj p2 q2) := by
  rintro ⟨hC1, hC2⟩
  obtain ⟨p3, p4, h0, h1, h2, hp3P, hp4P, hndP, hh0H, hh1H, hh2H, hndH,
      e0, e1, e2, e3, e4, e5⟩ := row_path_6_in_H hP5 hgoodH hp1 hp2 hp12
  obtain ⟨q3, l1, l2, hq3Q, hndQ, hl1L, hl2L, hl12, f0, f1, f2, f3⟩ :=
    row_path_4_in_L hQ5 hLmiss hq1 hq2 hq12 hdq1 hdq2
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true] at hndP hndH hndQ
  obtain ⟨⟨hp13, hp14, _⟩, ⟨hp34, hp32⟩, hp42⟩ := hndP
  obtain ⟨⟨hh01, hh02⟩, hh12⟩ := hndH
  obtain ⟨⟨hq13, _⟩, hq32⟩ := hndQ
  have hPQ : ∀ a ∈ P, ∀ b ∈ Q, a ≠ b := fun a ha b hb h => Finset.disjoint_left.mp hDPQ ha (h ▸ hb)
  have hPH : ∀ a ∈ P, ∀ b ∈ H, a ≠ b := fun a ha b hb h => Finset.disjoint_left.mp hDPH ha (h ▸ hb)
  have hPL : ∀ a ∈ P, ∀ b ∈ L, a ≠ b := fun a ha b hb h => Finset.disjoint_left.mp hDPL ha (h ▸ hb)
  have hQH : ∀ a ∈ Q, ∀ b ∈ H, a ≠ b := fun a ha b hb h => Finset.disjoint_left.mp hDQH ha (h ▸ hb)
  have hQL : ∀ a ∈ Q, ∀ b ∈ L, a ≠ b := fun a ha b hb h => Finset.disjoint_left.mp hDQL ha (h ▸ hb)
  have hHL : ∀ a ∈ H, ∀ b ∈ L, a ≠ b := fun a ha b hb h => Finset.disjoint_left.mp hDHL ha (h ▸ hb)
  apply hnoC
  refine cycle12_of_12 p1 h0 p3 h1 p4 h2 p2 q2 l2 q3 l1 q1 ?_
    e0 e1.symm e2 e3.symm e4 e5.symm hC2 f3 f2.symm f1 f0.symm hC1.symm
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
  exact ⟨⟨hPH p1 hp1 h0 hh0H, hp13, hPH p1 hp1 h1 hh1H, hp14, hPH p1 hp1 h2 hh2H, hp12,
      hPQ p1 hp1 q2 hq2, hPL p1 hp1 l2 hl2L, hPQ p1 hp1 q3 hq3Q, hPL p1 hp1 l1 hl1L, hPQ p1 hp1 q1 hq1⟩,
    ⟨(hPH p3 hp3P h0 hh0H).symm, hh01, (hPH p4 hp4P h0 hh0H).symm, hh02, (hPH p2 hp2 h0 hh0H).symm,
      (hQH q2 hq2 h0 hh0H).symm, hHL h0 hh0H l2 hl2L, (hQH q3 hq3Q h0 hh0H).symm, hHL h0 hh0H l1 hl1L, (hQH q1 hq1 h0 hh0H).symm⟩,
    ⟨hPH p3 hp3P h1 hh1H, hp34, hPH p3 hp3P h2 hh2H, hp32,
      hPQ p3 hp3P q2 hq2, hPL p3 hp3P l2 hl2L, hPQ p3 hp3P q3 hq3Q, hPL p3 hp3P l1 hl1L, hPQ p3 hp3P q1 hq1⟩,
    ⟨(hPH p4 hp4P h1 hh1H).symm, hh12, (hPH p2 hp2 h1 hh1H).symm,
      (hQH q2 hq2 h1 hh1H).symm, hHL h1 hh1H l2 hl2L, (hQH q3 hq3Q h1 hh1H).symm, hHL h1 hh1H l1 hl1L, (hQH q1 hq1 h1 hh1H).symm⟩,
    ⟨hPH p4 hp4P h2 hh2H, hp42, hPQ p4 hp4P q2 hq2, hPL p4 hp4P l2 hl2L,
      hPQ p4 hp4P q3 hq3Q, hPL p4 hp4P l1 hl1L, hPQ p4 hp4P q1 hq1⟩,
    ⟨(hPH p2 hp2 h2 hh2H).symm, (hQH q2 hq2 h2 hh2H).symm, hHL h2 hh2H l2 hl2L,
      (hQH q3 hq3Q h2 hh2H).symm, hHL h2 hh2H l1 hl1L, (hQH q1 hq1 h2 hh2H).symm⟩,
    ⟨hPQ p2 hp2 q2 hq2, hPL p2 hp2 l2 hl2L, hPQ p2 hp2 q3 hq3Q, hPL p2 hp2 l1 hl1L, hPQ p2 hp2 q1 hq1⟩,
    ⟨hQL q2 hq2 l2 hl2L, Ne.symm hq32, hQL q2 hq2 l1 hl1L, hq12.symm⟩,
    ⟨(hQL q3 hq3Q l2 hl2L).symm, hl12.symm, (hQL q1 hq1 l2 hl2L).symm⟩,
    ⟨hQL q3 hq3Q l1 hl1L, Ne.symm hq13⟩,
    (hQL q1 hq1 l1 hl1L).symm⟩

/-- Construction B (§7.4, lines 1889-1893): one crossing edge `p0 - q0` of colour `C`
    (with `q0` non-weak on `L`) forbids ALL edges of colour `C` between `H` and `L`. -/
private lemma crossing_link_forbids_HL {C : SimpleGraph V}
    {P Q H L : Finset V} (hP5 : P.card = 5) (hQ5 : Q.card = 5) (hL3 : 3 ≤ L.card)
    (hDPQ : Disjoint P Q) (hDPH : Disjoint P H) (hDPL : Disjoint P L)
    (hDQH : Disjoint Q H) (hDQL : Disjoint Q L) (hDHL : Disjoint H L)
    (hgoodH : GoodHRect C P H)
    (hLmiss : ∀ l ∈ L, (Q.filter fun q => ¬ C.Adj q l).card ≤ 1)
    (hnoC : ¬ (cycleGraph 12 ⊑ C))
    {p0 q0 : V} (hp0 : p0 ∈ P) (hq0 : q0 ∈ Q) (hCpq : C.Adj p0 q0)
    (hdq0 : 2 ≤ (L.filter (C.Adj q0)).card) :
    ∀ h ∈ H, ∀ l ∈ L, ¬ C.Adj h l := by
  intro hstar hhstar lstar hlstar hChl
  obtain ⟨p1, p2, h1, h2, hp1P, hp2P, hndP, hh1H, hh2H, hndH, e0, e1, e2, e3, e4⟩ :=
    row_to_label_path_5_in_H hP5 hgoodH hp0 hhstar
  obtain ⟨q1, q2, l1, l2, hq1Q, hq2Q, hndQ, hl1L, hl2L, hndL, f0, f1, f2, f3, f4⟩ :=
    row_to_label_path_5_in_L hQ5 hL3 hLmiss hq0 hlstar hdq0
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true] at hndP hndH hndQ hndL
  obtain ⟨⟨hp01, hp02⟩, hp12⟩ := hndP
  obtain ⟨⟨hh12, hh1s⟩, hh2s⟩ := hndH
  obtain ⟨⟨hq01, hq02⟩, hq12⟩ := hndQ
  obtain ⟨⟨hl12, hl1s⟩, hl2s⟩ := hndL
  have hPQ : ∀ a ∈ P, ∀ b ∈ Q, a ≠ b := fun a ha b hb h => Finset.disjoint_left.mp hDPQ ha (h ▸ hb)
  have hPH : ∀ a ∈ P, ∀ b ∈ H, a ≠ b := fun a ha b hb h => Finset.disjoint_left.mp hDPH ha (h ▸ hb)
  have hPL : ∀ a ∈ P, ∀ b ∈ L, a ≠ b := fun a ha b hb h => Finset.disjoint_left.mp hDPL ha (h ▸ hb)
  have hQH : ∀ a ∈ Q, ∀ b ∈ H, a ≠ b := fun a ha b hb h => Finset.disjoint_left.mp hDQH ha (h ▸ hb)
  have hQL : ∀ a ∈ Q, ∀ b ∈ L, a ≠ b := fun a ha b hb h => Finset.disjoint_left.mp hDQL ha (h ▸ hb)
  have hHL : ∀ a ∈ H, ∀ b ∈ L, a ≠ b := fun a ha b hb h => Finset.disjoint_left.mp hDHL ha (h ▸ hb)
  apply hnoC
  refine cycle12_of_12 p0 h1 p1 h2 p2 hstar lstar q2 l2 q1 l1 q0 ?_
    e0 e1.symm e2 e3.symm e4 hChl f4.symm f3 f2.symm f1 f0.symm hCpq.symm
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
  exact ⟨⟨hPH p0 hp0 h1 hh1H, hp01, hPH p0 hp0 h2 hh2H, hp02, hPH p0 hp0 hstar hhstar,
      hPL p0 hp0 lstar hlstar, hPQ p0 hp0 q2 hq2Q, hPL p0 hp0 l2 hl2L, hPQ p0 hp0 q1 hq1Q, hPL p0 hp0 l1 hl1L, hPQ p0 hp0 q0 hq0⟩,
    ⟨(hPH p1 hp1P h1 hh1H).symm, hh12, (hPH p2 hp2P h1 hh1H).symm, hh1s,
      hHL h1 hh1H lstar hlstar, (hQH q2 hq2Q h1 hh1H).symm, hHL h1 hh1H l2 hl2L,
      (hQH q1 hq1Q h1 hh1H).symm, hHL h1 hh1H l1 hl1L, (hQH q0 hq0 h1 hh1H).symm⟩,
    ⟨hPH p1 hp1P h2 hh2H, hp12, hPH p1 hp1P hstar hhstar, hPL p1 hp1P lstar hlstar,
      hPQ p1 hp1P q2 hq2Q, hPL p1 hp1P l2 hl2L, hPQ p1 hp1P q1 hq1Q, hPL p1 hp1P l1 hl1L, hPQ p1 hp1P q0 hq0⟩,
    ⟨(hPH p2 hp2P h2 hh2H).symm, hh2s, hHL h2 hh2H lstar hlstar, (hQH q2 hq2Q h2 hh2H).symm,
      hHL h2 hh2H l2 hl2L, (hQH q1 hq1Q h2 hh2H).symm, hHL h2 hh2H l1 hl1L, (hQH q0 hq0 h2 hh2H).symm⟩,
    ⟨hPH p2 hp2P hstar hhstar, hPL p2 hp2P lstar hlstar, hPQ p2 hp2P q2 hq2Q, hPL p2 hp2P l2 hl2L,
      hPQ p2 hp2P q1 hq1Q, hPL p2 hp2P l1 hl1L, hPQ p2 hp2P q0 hq0⟩,
    ⟨hHL hstar hhstar lstar hlstar, (hQH q2 hq2Q hstar hhstar).symm, hHL hstar hhstar l2 hl2L,
      (hQH q1 hq1Q hstar hhstar).symm, hHL hstar hhstar l1 hl1L, (hQH q0 hq0 hstar hhstar).symm⟩,
    ⟨(hQL q2 hq2Q lstar hlstar).symm, Ne.symm hl2s, (hQL q1 hq1Q lstar hlstar).symm, Ne.symm hl1s, (hQL q0 hq0 lstar hlstar).symm⟩,
    ⟨hQL q2 hq2Q l2 hl2L, Ne.symm hq12, hQL q2 hq2Q l1 hl1L, Ne.symm hq02⟩,
    ⟨(hQL q1 hq1Q l2 hl2L).symm, Ne.symm hl12, (hQL q0 hq0 l2 hl2L).symm⟩,
    ⟨hQL q1 hq1Q l1 hl1L, Ne.symm hq01⟩,
    (hQL q0 hq0 l1 hl1L).symm⟩

/-- Weak-row uniqueness & total-1-omission property on the other 4 rows (§7.4, line 1885). -/
private lemma weak_row_rest_miss1 {C : SimpleGraph V} {Q L : Finset V}
    (hL3 : 3 ≤ L.card)
    (hLmiss : ∀ l ∈ L, (Q.filter fun q => ¬ C.Adj q l).card ≤ 1)
    {q0 : V} (hq0 : q0 ∈ Q) (hweak : (L.filter (C.Adj q0)).card ≤ 1) :
    ((Q.erase q0 ×ˢ L).filter fun e : V × V => ¬ C.Adj e.1 e.2).card ≤ 1 ∧
    ∀ q ∈ Q.erase q0, 2 ≤ (L.filter (C.Adj q)).card := by
  have htotL : ((Q ×ˢ L).filter fun e : V × V => ¬ C.Adj e.1 e.2).card ≤ L.card := by
    rw [card_filter, sum_product_right]
    have hEq : ∑ l ∈ L, ∑ q ∈ Q, (if ¬ C.Adj q l then 1 else 0) =
        ∑ l ∈ L, (Q.filter fun q => ¬ C.Adj q l).card := sum_congr rfl fun _ _ => (card_filter _ _).symm
    rw [hEq]; exact (sum_le_sum hLmiss).trans (by simp)
  have hq0_miss : L.card - 1 ≤ (L.filter fun l => ¬ C.Adj q0 l).card := by
    have := Finset.card_filter_add_card_filter_not (s := L) (p := C.Adj q0); omega
  have hdisj : Disjoint
      ((Q.erase q0 ×ˢ L).filter fun e : V × V => ¬ C.Adj e.1 e.2)
      ((L.filter fun l => ¬ C.Adj q0 l).image fun l => (q0, l)) := by
    rw [Finset.disjoint_left]; intro ⟨q, l⟩ h1 h2
    obtain ⟨l', _, hEq⟩ := mem_image.mp h2
    exact (mem_erase.mp (mem_product.mp (mem_filter.mp h1).1).1).1 (Prod.mk.inj hEq).1.symm
  have hsub : ((Q.erase q0 ×ˢ L).filter fun e : V × V => ¬ C.Adj e.1 e.2) ∪
      ((L.filter fun l => ¬ C.Adj q0 l).image fun l => (q0, l)) ⊆
      (Q ×ˢ L).filter fun e : V × V => ¬ C.Adj e.1 e.2 := by
    refine union_subset (fun e he => ?_) (fun e he => ?_)
    · obtain ⟨hm, hn⟩ := mem_filter.mp he; obtain ⟨hq, hl⟩ := mem_product.mp hm
      exact mem_filter.mpr ⟨mem_product.mpr ⟨erase_subset _ _ hq, hl⟩, hn⟩
    · obtain ⟨l, hl, rfl⟩ := mem_image.mp he; obtain ⟨hlL, hn⟩ := mem_filter.mp hl
      exact mem_filter.mpr ⟨mem_product.mpr ⟨hq0, hlL⟩, hn⟩
  have hle := card_le_card hsub
  rw [card_union_of_disjoint hdisj, card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)] at hle
  have hrest1 : ((Q.erase q0 ×ˢ L).filter fun e : V × V => ¬ C.Adj e.1 e.2).card ≤ 1 := by omega
  refine ⟨hrest1, fun q hq => ?_⟩
  have hqmiss : (L.filter fun l => ¬ C.Adj q l).card ≤ 1 :=
    (card_le_card_of_injOn (fun l => (q, l))
      (fun l hl => mem_coe.mpr (mem_filter.mpr ⟨mem_product.mpr ⟨hq, (mem_filter.mp (mem_coe.mp hl)).1⟩, (mem_filter.mp (mem_coe.mp hl)).2⟩))
      (fun _ _ _ _ hEq => (Prod.mk.inj hEq).2)).trans hrest1
  have htot := Finset.card_filter_add_card_filter_not (s := L) (p := C.Adj q)
  omega

/-- There ALWAYS exist two vertex-disjoint crossing edges in `R ∪ B` between `P` and `Q`
    (using `x, w` and `A`)! -/
private lemma exists_two_disjoint_crossing_links {R B : SimpleGraph V}
    {A P Q : Finset V} {x w : V}
    (_hxA : x ∉ A) (_hwA : w ∉ A) (hxw : x ≠ w)
    (hP5 : P.card = 5) (hQ5 : Q.card = 5) (hDPQ : Disjoint P Q)
    (hPQ : P ∪ Q = insert x (insert w A))
    (hxwA : ∀ a ∈ A, (R.Adj x a ∨ B.Adj x a) ∧ (R.Adj w a ∨ B.Adj w a)) :
    ∃ p1 p2 q1 q2 : V, p1 ∈ P ∧ p2 ∈ P ∧ p1 ≠ p2 ∧ q1 ∈ Q ∧ q2 ∈ Q ∧ q1 ≠ q2 ∧
      (R.Adj p1 q1 ∨ B.Adj p1 q1) ∧ (R.Adj p2 q2 ∨ B.Adj p2 q2) := by
  have hmemA : ∀ r ∈ P ∪ Q, r ≠ x → r ≠ w → r ∈ A := fun r hr hrx hrw => by
    rw [hPQ] at hr
    exact (mem_insert.mp ((mem_insert.mp hr).resolve_left hrx)).resolve_left hrw
  have hxPQ : x ∈ P ∪ Q := hPQ.symm ▸ mem_insert_self _ _
  have hwPQ : w ∈ P ∪ Q := hPQ.symm ▸ mem_insert_of_mem (mem_insert_self _ _)
  rcases mem_union.mp hxPQ with hxP | hxQ <;> rcases mem_union.mp hwPQ with hwP | hwQ
  · -- Both `x, w ∈ P`, so `Q ⊆ A`!
    obtain ⟨q1, hq1, q2, hq2, hq12⟩ := one_lt_card.mp (by omega : 1 < Q.card)
    have hq1A : q1 ∈ A := hmemA q1 (mem_union_right _ hq1)
      (fun h => Finset.disjoint_left.mp hDPQ hxP (h ▸ hq1)) (fun h => Finset.disjoint_left.mp hDPQ hwP (h ▸ hq1))
    have hq2A : q2 ∈ A := hmemA q2 (mem_union_right _ hq2)
      (fun h => Finset.disjoint_left.mp hDPQ hxP (h ▸ hq2)) (fun h => Finset.disjoint_left.mp hDPQ hwP (h ▸ hq2))
    exact ⟨x, w, q1, q2, hxP, hwP, hxw, hq1, hq2, hq12, (hxwA q1 hq1A).1, (hxwA q2 hq2A).2⟩
  · -- `x ∈ P, w ∈ Q`: `Q.erase w ⊆ A`, `P.erase x ⊆ A`!
    obtain ⟨q1, hq1'⟩ := card_pos.mp (by rw [card_erase_of_mem hwQ, hQ5]; omega : 0 < (Q.erase w).card)
    obtain ⟨p2, hp2'⟩ := card_pos.mp (by rw [card_erase_of_mem hxP, hP5]; omega : 0 < (P.erase x).card)
    have hq1Q : q1 ∈ Q := erase_subset _ _ hq1'; have hq1w : q1 ≠ w := (mem_erase.mp hq1').1
    have hp2P : p2 ∈ P := erase_subset _ _ hp2'; have hp2x : p2 ≠ x := (mem_erase.mp hp2').1
    have hq1A : q1 ∈ A := hmemA q1 (mem_union_right _ hq1Q)
      (fun h => Finset.disjoint_left.mp hDPQ hxP (h ▸ hq1Q)) hq1w
    have hp2A : p2 ∈ A := hmemA p2 (mem_union_left _ hp2P) hp2x
      (fun h => Finset.disjoint_left.mp hDPQ hp2P (h ▸ hwQ))
    exact ⟨x, p2, q1, w, hxP, hp2P, hp2x.symm, hq1Q, hwQ, hq1w,
      (hxwA q1 hq1A).1, (hxwA p2 hp2A).2.imp (fun h => h.symm) (fun h => h.symm)⟩
  · -- `x ∈ Q, w ∈ P`!
    obtain ⟨q1, hq1'⟩ := card_pos.mp (by rw [card_erase_of_mem hxQ, hQ5]; omega : 0 < (Q.erase x).card)
    obtain ⟨p2, hp2'⟩ := card_pos.mp (by rw [card_erase_of_mem hwP, hP5]; omega : 0 < (P.erase w).card)
    have hq1Q : q1 ∈ Q := erase_subset _ _ hq1'; have hq1x : q1 ≠ x := (mem_erase.mp hq1').1
    have hp2P : p2 ∈ P := erase_subset _ _ hp2'; have hp2w : p2 ≠ w := (mem_erase.mp hp2').1
    have hq1A : q1 ∈ A := hmemA q1 (mem_union_right _ hq1Q) hq1x
      (fun h => Finset.disjoint_left.mp hDPQ hwP (h ▸ hq1Q))
    have hp2A : p2 ∈ A := hmemA p2 (mem_union_left _ hp2P)
      (fun h => Finset.disjoint_left.mp hDPQ hp2P (h ▸ hxQ)) hp2w
    exact ⟨w, p2, q1, x, hwP, hp2P, hp2w.symm, hq1Q, hxQ, hq1x,
      (hxwA q1 hq1A).2, (hxwA p2 hp2A).1.imp (fun h => h.symm) (fun h => h.symm)⟩
  · -- Both `x, w ∈ Q`, so `P ⊆ A`!
    obtain ⟨p1, hp1, p2, hp2, hp12⟩ := one_lt_card.mp (by omega : 1 < P.card)
    have hp1A : p1 ∈ A := hmemA p1 (mem_union_left _ hp1)
      (fun h => Finset.disjoint_left.mp hDPQ hp1 (h ▸ hxQ)) (fun h => Finset.disjoint_left.mp hDPQ hp1 (h ▸ hwQ))
    have hp2A : p2 ∈ A := hmemA p2 (mem_union_left _ hp2)
      (fun h => Finset.disjoint_left.mp hDPQ hp2 (h ▸ hxQ)) (fun h => Finset.disjoint_left.mp hDPQ hp2 (h ▸ hwQ))
    exact ⟨p1, p2, x, w, hp1, hp2, hp12, hxQ, hwQ, hxw,
      (hxwA p1 hp1A).1.imp (fun h => h.symm) (fun h => h.symm),
      (hxwA p2 hp2A).2.imp (fun h => h.symm) (fun h => h.symm)⟩

/-- **No-Weak-Row Theorem (§7.4, lines 1887-1893):**
    When neither `P` nor `Q` has a weak row on `L`, BOTH a red crossing link AND a blue crossing
    link exist, AND every `H × L` pair is GREEN (neither red nor blue)! -/
private lemma no_weak_row_HL_green {R B : SimpleGraph V}
    (hRB : Disjoint R B) {A P Q H L : Finset V} {x w : V}
    (hxA : x ∉ A) (hwA : w ∉ A) (hxw : x ≠ w)
    (hP5 : P.card = 5) (hQ5 : Q.card = 5) (hL3 : 3 ≤ L.card)
    (hDPQ : Disjoint P Q) (hPQ : P ∪ Q = insert x (insert w A))
    (hDPH : Disjoint P H) (hDPL : Disjoint P L)
    (hDQH : Disjoint Q H) (hDQL : Disjoint Q L) (hDHL : Disjoint H L)
    (hcrossP_L : ∀ p ∈ P, ∀ l ∈ L, R.Adj p l ∨ B.Adj p l)
    (hcrossQ_L : ∀ q ∈ Q, ∀ l ∈ L, R.Adj q l ∨ B.Adj q l)
    (hxwA : ∀ a ∈ A, (R.Adj x a ∨ B.Adj x a) ∧ (R.Adj w a ∨ B.Adj w a))
    (hnoR : ¬ (cycleGraph 12 ⊑ R)) (hnoB : ¬ (cycleGraph 12 ⊑ B))
    (hgoodR : GoodHRect R P H) (hgoodB : GoodHRect B Q H)
    (hLr1 : ∀ l ∈ L, (P.filter (R.Adj l)).card ≤ 1)
    (hLb1 : ∀ l ∈ L, (Q.filter (B.Adj l)).card ≤ 1)
    (hnoweakP : ∀ p ∈ P, 2 ≤ (L.filter (B.Adj p)).card)
    (hnoweakQ : ∀ q ∈ Q, 2 ≤ (L.filter (R.Adj q)).card) :
    (∃ pr ∈ P, ∃ qr ∈ Q, R.Adj pr qr) ∧
    (∃ pb ∈ P, ∃ qb ∈ Q, B.Adj pb qb) ∧
    (∀ h ∈ H, ∀ l ∈ L, ¬ R.Adj h l ∧ ¬ B.Adj h l) := by
  have hLmissR : ∀ l ∈ L, (Q.filter fun q => ¬ R.Adj q l).card ≤ 1 := fun l hl => by
    have hEq : Q.filter (fun q => ¬ R.Adj q l) = Q.filter (B.Adj l) := by
      ext q; simp only [mem_filter]
      exact ⟨fun ⟨hq, hn⟩ => ⟨hq, ((hcrossQ_L q hq l hl).resolve_left hn).symm⟩,
        fun ⟨hq, hB⟩ => ⟨hq, fun hR => SimpleGraph.disjoint_left.mp hRB q l hR hB.symm⟩⟩
    rw [hEq]; exact hLb1 l hl
  have hLmissB : ∀ l ∈ L, (P.filter fun p => ¬ B.Adj p l).card ≤ 1 := fun l hl => by
    have hEq : P.filter (fun p => ¬ B.Adj p l) = P.filter (R.Adj l) := by
      ext p; simp only [mem_filter]
      exact ⟨fun ⟨hp, hn⟩ => ⟨hp, ((hcrossP_L p hp l hl).resolve_right hn).symm⟩,
        fun ⟨hp, hR⟩ => ⟨hp, fun hB => SimpleGraph.disjoint_left.mp hRB p l hR.symm hB⟩⟩
    rw [hEq]; exact hLr1 l hl
  obtain ⟨p1, p2, q1, q2, hp1, hp2, hp12, hq1, hq2, hq12, he1, he2⟩ :=
    exists_two_disjoint_crossing_links hxA hwA hxw hP5 hQ5 hDPQ hPQ hxwA
  have hnotRR := no_two_disjoint_crossing_links hP5 hQ5 hDPQ hDPH hDPL hDQH hDQL hDHL
    hgoodR hLmissR hnoR hp1 hp2 hp12 hq1 hq2 hq12 (hnoweakQ q1 hq1) (hnoweakQ q2 hq2)
  have hnotBB := no_two_disjoint_crossing_links hQ5 hP5 hDPQ.symm hDQH hDQL hDPH hDPL hDHL
    hgoodB hLmissB hnoB hq1 hq2 hq12 hp1 hp2 hp12 (hnoweakP p1 hp1) (hnoweakP p2 hp2)
  have hboth : (∃ pr ∈ P, ∃ qr ∈ Q, R.Adj pr qr) ∧ (∃ pb ∈ P, ∃ qb ∈ Q, B.Adj pb qb) := by
    rcases he1 with hR1 | hB1 <;> rcases he2 with hR2 | hB2
    · exact (hnotRR ⟨hR1, hR2⟩).elim
    · exact ⟨⟨p1, hp1, q1, hq1, hR1⟩, ⟨p2, hp2, q2, hq2, hB2⟩⟩
    · exact ⟨⟨p2, hp2, q2, hq2, hR2⟩, ⟨p1, hp1, q1, hq1, hB1⟩⟩
    · exact (hnotBB ⟨hB1.symm, hB2.symm⟩).elim
  obtain ⟨⟨pr, hpr, qr, hqr, hRprqr⟩, ⟨pb, hpb, qb, hqb, hBpbqb⟩⟩ := hboth
  refine ⟨⟨pr, hpr, qr, hqr, hRprqr⟩, ⟨pb, hpb, qb, hqb, hBpbqb⟩, fun h hh l hl => ⟨?_, ?_⟩⟩
  · exact crossing_link_forbids_HL hP5 hQ5 hL3 hDPQ hDPH hDPL hDQH hDQL hDHL
      hgoodR hLmissR hnoR hpr hqr hRprqr (hnoweakQ qr hqr) h hh l hl
  · exact crossing_link_forbids_HL hQ5 hP5 hL3 hDPQ.symm hDQH hDQL hDPH hDPL hDHL
      hgoodB hLmissB hnoB hqb hpb hBpbqb.symm (hnoweakP pb hpb) h hh l hl

/-- Helper for §7.4.1 (`h = 7, ℓ = 5`): a red edge from weak `p ∈ P` to `p' ∈ P.erase p`
    forbids ALL red edges across `H × L`! (Handles both `∃ p2 ∈ P' \ {p'}` seeing `h*` AND
    the edge case where `r(h*) = 2` on `{p, p'}` via a 9-path through `Q' × L`!) -/
private lemma h7_internal_weak_red_forbids_HL {R : SimpleGraph V}
    {P Q H L : Finset V} {p q p' : V}
    (hP5 : P.card = 5) (hQ5 : Q.card = 5) (hH7 : H.card = 7) (hL5 : L.card = 5)
    (hDPQ : Disjoint P Q) (hDPH : Disjoint P H) (hDPL : Disjoint P L)
    (hDQH : Disjoint Q H) (hDQL : Disjoint Q L) (hDHL : Disjoint H L)
    (hpP : p ∈ P) (hqQ : q ∈ Q) (hp'P : p' ∈ P.erase p) (hRpp' : R.Adj p p')
    (hregR : RegRect R P H)
    (hp_L4 : 4 ≤ (L.filter (R.Adj p)).card)
    (hQ'miss1 : ((Q.erase q ×ˢ L).filter fun e : V × V => ¬ R.Adj e.1 e.2).card ≤ 1)
    (hnoR : ¬ (cycleGraph 12 ⊑ R)) :
    ∀ h ∈ H, ∀ l ∈ L, ¬ R.Adj h l := by
  intro hstar hhstar lstar hlstar hRhl
  let P' := P.erase p
  set Q' := Q.erase q
  have hP'4 : P'.card = 4 := by rw [card_erase_of_mem hpP, hP5]
  have hQ'4 : Q'.card = 4 := by rw [card_erase_of_mem hqQ, hQ5]
  have hp'p : p' ≠ p := (mem_erase.mp hp'P).1
  have hp'inP : p' ∈ P := erase_subset _ _ hp'P
  have hPQ : ∀ a ∈ P, ∀ b ∈ Q, a ≠ b := fun a ha b hb h => Finset.disjoint_left.mp hDPQ ha (h ▸ hb)
  have hPH : ∀ a ∈ P, ∀ b ∈ H, a ≠ b := fun a ha b hb h => Finset.disjoint_left.mp hDPH ha (h ▸ hb)
  have hPL : ∀ a ∈ P, ∀ b ∈ L, a ≠ b := fun a ha b hb h => Finset.disjoint_left.mp hDPL ha (h ▸ hb)
  have hQH : ∀ a ∈ Q, ∀ b ∈ H, a ≠ b := fun a ha b hb h => Finset.disjoint_left.mp hDQH ha (h ▸ hb)
  have hQL : ∀ a ∈ Q, ∀ b ∈ L, a ≠ b := fun a ha b hb h => Finset.disjoint_left.mp hDQL ha (h ▸ hb)
  have hHL : ∀ a ∈ H, ∀ b ∈ L, a ≠ b := fun a ha b hb h => Finset.disjoint_left.mp hDHL ha (h ▸ hb)
  -- Check whether `hstar` sees some `p2 ∈ P'.erase p'` in RED!
  by_cases hp2_ex : ∃ p2 ∈ P'.erase p', R.Adj p2 hstar
  · -- Subcase A: 5-path `p' - h1 - p1 - h2 - p2 - hstar` in `P' × H` + 5-path `p - l1 - q1 - l2 - q2 - lstar` in `(insert p Q') × L`!
    obtain ⟨p2, hp2', hRp2h⟩ := hp2_ex
    have hp2p' : p2 ≠ p' := (mem_erase.mp hp2').1
    have hp2p : p2 ≠ p := (mem_erase.mp (erase_subset _ _ hp2')).1
    have hp2P : p2 ∈ P := erase_subset _ _ (erase_subset _ _ hp2')
    obtain ⟨p1, hp1'⟩ := card_pos.mp (by rw [card_erase_of_mem hp2', card_erase_of_mem hp'P, hP'4]; omega : 0 < ((P'.erase p').erase p2).card)
    have hp12 : p1 ≠ p2 := (mem_erase.mp hp1').1
    have hp1p' : p1 ≠ p' := (mem_erase.mp (erase_subset _ _ hp1')).1
    have hp1p : p1 ≠ p := (mem_erase.mp (erase_subset _ _ (erase_subset _ _ hp1'))).1
    have hp1P : p1 ∈ P := erase_subset _ _ (erase_subset _ _ (erase_subset _ _ hp1'))
    have hgap4 : ∀ a ∈ P, ∀ b ∈ P, 4 ≤ ((H.erase hstar).filter fun h => R.Adj a h ∧ R.Adj b h).card := fun a ha b hb => by
      have htot := Finset.card_filter_add_card_filter_not (s := H.erase hstar) (p := fun h => R.Adj a h ∧ R.Adj b h)
      have hsub : (H.erase hstar).filter (fun h => ¬ (R.Adj a h ∧ R.Adj b h)) ⊆
          H.filter (fun h => ¬ R.Adj a h) ∪ H.filter (fun h => ¬ R.Adj b h) := by
        intro h hh; obtain ⟨hh', hn⟩ := mem_filter.mp hh; have hhH := erase_subset _ _ hh'
        by_cases hA : R.Adj a h
        · exact mem_union_right _ (mem_filter.mpr ⟨hhH, fun hB => hn ⟨hA, hB⟩⟩)
        · exact mem_union_left _ (mem_filter.mpr ⟨hhH, hA⟩)
      have := (card_le_card hsub).trans (card_union_le _ _)
      have := card_erase_of_mem hhstar; have := hregR.1 a ha; have := hregR.1 b hb; omega
    obtain ⟨h1, hh1⟩ := card_pos.mp (by have := hgap4 p' hp'inP p1 hp1P; omega : 0 < ((H.erase hstar).filter fun h => R.Adj p' h ∧ R.Adj p1 h).card)
    obtain ⟨h2, hh2⟩ := card_pos.mp (by
      have h := hgap4 p1 hp1P p2 hp2P
      have h1' : ((H.erase hstar).filter fun h => R.Adj p1 h ∧ R.Adj p2 h).card - 1 ≤
          (((H.erase hstar).filter fun h => R.Adj p1 h ∧ R.Adj p2 h).erase h1).card := by
        by_cases hm : h1 ∈ (H.erase hstar).filter fun h => R.Adj p1 h ∧ R.Adj p2 h; rw [card_erase_of_mem hm]; rw [erase_eq_of_notMem hm]; omega
      omega : 0 < (((H.erase hstar).filter fun h => R.Adj p1 h ∧ R.Adj p2 h).erase h1).card)
    have hh1s : h1 ≠ hstar := (mem_erase.mp (mem_filter.mp hh1).1).1
    have hh1H : h1 ∈ H := erase_subset _ _ (mem_filter.mp hh1).1
    have hh21 : h2 ≠ h1 := (mem_erase.mp hh2).1
    have hh2s : h2 ≠ hstar := (mem_erase.mp (mem_filter.mp (mem_erase.mp hh2).2).1).1
    have hh2H : h2 ∈ H := erase_subset _ _ (mem_filter.mp (mem_erase.mp hh2).2).1
    -- On `Q' × L`: at least 3 rows of `Q'` are FULL RED on `L`!
    set Qfull := Q'.filter fun r => ∀ l ∈ L, R.Adj r l
    have hQfull3 : 3 ≤ Qfull.card := by
      have htot := Finset.card_filter_add_card_filter_not (s := Q') (p := fun r => ∀ l ∈ L, R.Adj r l)
      change Qfull.card + (Q'.filter fun r => ¬ ∀ l ∈ L, R.Adj r l).card = Q'.card at htot
      have hle : (Q'.filter fun r => ¬ ∀ l ∈ L, R.Adj r l).card ≤ 1 := by
        have h1 : (Q'.filter fun r => ¬ ∀ l ∈ L, R.Adj r l).card ≤
            ((Q' ×ˢ L).filter fun e : V × V => ¬ R.Adj e.1 e.2).card := by
          refine card_le_card_of_injOn (fun r =>
            if h : ∃ l ∈ L, ¬ R.Adj r l then (r, h.choose) else (r, lstar)) ?_ ?_
          · intro r hr; obtain ⟨hrQ', hnot⟩ := mem_filter.mp (mem_coe.mp hr)
            have hex : ∃ l ∈ L, ¬ R.Adj r l := by push Not at hnot; exact hnot
            rw [mem_coe]; dsimp only; rw [dite_eq_left hex]
            exact mem_filter.mpr ⟨mem_product.mpr ⟨hrQ', hex.choose_spec.1⟩, hex.choose_spec.2⟩
          · intro r1 _ r2 _ hEq; dsimp only at hEq
            have h1 := congrArg Prod.fst hEq; split_ifs at h1 <;> exact h1
        omega
      omega
    obtain ⟨q1, hq1, q2, hq2, hq12⟩ := one_lt_card.mp (by omega : 1 < Qfull.card)
    have hq1Q : q1 ∈ Q := erase_subset _ _ (mem_filter.mp hq1).1; have hq1F := (mem_filter.mp hq1).2
    have hq2Q : q2 ∈ Q := erase_subset _ _ (mem_filter.mp hq2).1; have hq2F := (mem_filter.mp hq2).2
    have hl1_pos : 0 < ((L.filter (R.Adj p)).erase lstar).card := by
      by_cases hm : lstar ∈ L.filter (R.Adj p); rw [card_erase_of_mem hm]; omega; rw [erase_eq_of_notMem hm]; omega
    obtain ⟨l1, hl1⟩ := card_pos.mp hl1_pos
    have hl1s : l1 ≠ lstar := (mem_erase.mp hl1).1
    have hl1L : l1 ∈ L := (mem_filter.mp (mem_erase.mp hl1).2).1
    have hRpl1 : R.Adj p l1 := (mem_filter.mp (mem_erase.mp hl1).2).2
    obtain ⟨l2, hl2⟩ := card_pos.mp (by rw [card_erase_of_mem (mem_erase.mpr ⟨hl1s, hl1L⟩), card_erase_of_mem hlstar, hL5]; omega : 0 < ((L.erase lstar).erase l1).card)
    have hl21 : l2 ≠ l1 := (mem_erase.mp hl2).1
    have hl2s : l2 ≠ lstar := (mem_erase.mp (erase_subset _ _ hl2)).1
    have hl2L : l2 ∈ L := erase_subset _ _ (erase_subset _ _ hl2)
    apply hnoR
    refine cycle12_of_12 p p' h1 p1 h2 p2 hstar lstar q2 l2 q1 l1 ?_
      hRpp' (mem_filter.mp hh1).2.1 (mem_filter.mp hh1).2.2.symm
      (mem_filter.mp (mem_erase.mp hh2).2).2.1 (mem_filter.mp (mem_erase.mp hh2).2).2.2.symm
      hRp2h hRhl (hq2F lstar hlstar).symm (hq2F l2 hl2L) (hq1F l2 hl2L).symm (hq1F l1 hl1L) hRpl1.symm
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
    exact ⟨⟨hp'p.symm, hPH p hpP h1 hh1H, hp1p.symm, hPH p hpP h2 hh2H, hp2p.symm, hPH p hpP hstar hhstar,
        hPL p hpP lstar hlstar, hPQ p hpP q2 hq2Q, hPL p hpP l2 hl2L, hPQ p hpP q1 hq1Q, hPL p hpP l1 hl1L⟩,
      ⟨hPH p' hp'inP h1 hh1H, hp1p'.symm, hPH p' hp'inP h2 hh2H, hp2p'.symm, hPH p' hp'inP hstar hhstar,
        hPL p' hp'inP lstar hlstar, hPQ p' hp'inP q2 hq2Q, hPL p' hp'inP l2 hl2L, hPQ p' hp'inP q1 hq1Q, hPL p' hp'inP l1 hl1L⟩,
      ⟨(hPH p1 hp1P h1 hh1H).symm, hh21.symm, (hPH p2 hp2P h1 hh1H).symm, hh1s, hHL h1 hh1H lstar hlstar,
        (hQH q2 hq2Q h1 hh1H).symm, hHL h1 hh1H l2 hl2L, (hQH q1 hq1Q h1 hh1H).symm, hHL h1 hh1H l1 hl1L⟩,
      ⟨hPH p1 hp1P h2 hh2H, hp12, hPH p1 hp1P hstar hhstar, hPL p1 hp1P lstar hlstar,
        hPQ p1 hp1P q2 hq2Q, hPL p1 hp1P l2 hl2L, hPQ p1 hp1P q1 hq1Q, hPL p1 hp1P l1 hl1L⟩,
      ⟨(hPH p2 hp2P h2 hh2H).symm, hh2s, hHL h2 hh2H lstar hlstar, (hQH q2 hq2Q h2 hh2H).symm,
        hHL h2 hh2H l2 hl2L, (hQH q1 hq1Q h2 hh2H).symm, hHL h2 hh2H l1 hl1L⟩,
      ⟨hPH p2 hp2P hstar hhstar, hPL p2 hp2P lstar hlstar, hPQ p2 hp2P q2 hq2Q, hPL p2 hp2P l2 hl2L,
        hPQ p2 hp2P q1 hq1Q, hPL p2 hp2P l1 hl1L⟩,
      ⟨hHL hstar hhstar lstar hlstar, (hQH q2 hq2Q hstar hhstar).symm, hHL hstar hhstar l2 hl2L,
        (hQH q1 hq1Q hstar hhstar).symm, hHL hstar hhstar l1 hl1L⟩,
      ⟨(hQL q2 hq2Q lstar hlstar).symm, hl2s.symm, (hQL q1 hq1Q lstar hlstar).symm, hl1s.symm⟩,
      ⟨hQL q2 hq2Q l2 hl2L, hq12.symm, hQL q2 hq2Q l1 hl1L⟩,
      ⟨(hQL q1 hq1Q l2 hl2L).symm, hl21⟩,
      hQL q1 hq1Q l1 hl1L⟩
  · -- Subcase B: `hstar` sees ONLY `{p, p'}` in `P`, so `R.Adj p' hstar`! Close via 9-path in `Q' × L`!
    push Not at hp2_ex
    have hRp'h : R.Adj p' hstar := by
      by_contra hnot
      have hsub : P.filter (fun r => R.Adj r hstar) ⊆ {p} := by
        intro r hr; obtain ⟨hrP, hR⟩ := mem_filter.mp hr
        rw [mem_singleton]; by_contra hrp
        by_cases hrp' : r = p'
        · exact hnot (hrp' ▸ hR)
        · exact hp2_ex r (mem_erase.mpr ⟨hrp', mem_erase.mpr ⟨hrp, hrP⟩⟩) hR
      have h1 := card_le_card hsub; rw [card_singleton] at h1; have := hregR.2 hstar hhstar; omega
    -- Build 9-path `p - l1 - q1 - l2 - q2 - l3 - q3 - l4 - q4 - lstar` using all 4 rows of `Q'` and all 4 labels of `L.erase lstar`!
    have h9path : ∃ q1 q2 q3 q4 l1 l2 l3 l4 : V,
        q1 ∈ Q' ∧ q2 ∈ Q' ∧ q3 ∈ Q' ∧ q4 ∈ Q' ∧ ([q1, q2, q3, q4] : List V).Nodup ∧
        l1 ∈ L.erase lstar ∧ l2 ∈ L.erase lstar ∧ l3 ∈ L.erase lstar ∧ l4 ∈ L.erase lstar ∧
        ([l1, l2, l3, l4] : List V).Nodup ∧
        R.Adj p l1 ∧ R.Adj q1 l1 ∧ R.Adj q1 l2 ∧ R.Adj q2 l2 ∧ R.Adj q2 l3 ∧
        R.Adj q3 l3 ∧ R.Adj q3 l4 ∧ R.Adj q4 l4 ∧ R.Adj q4 lstar := by
      let L4 := L.erase lstar
      have hL4 : L4.card = 4 := by rw [card_erase_of_mem hlstar, hL5]
      have hpL4 : 3 ≤ (L4.filter (R.Adj p)).card := by
        have hEq : L4.filter (R.Adj p) = (L.filter (R.Adj p)).erase lstar := by
          ext l; simp only [L4, mem_filter, mem_erase]; exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
        rw [hEq]
        by_cases hm : lstar ∈ L.filter (R.Adj p); rw [card_erase_of_mem hm]; omega; rw [erase_eq_of_notMem hm]; omega
      by_cases hmiss_ex : ∃ e ∈ Q' ×ˢ L, ¬ R.Adj e.1 e.2
      · obtain ⟨⟨qb, lb⟩, hmem, hnR⟩ := hmiss_ex
        obtain ⟨hqbQ', hlbL⟩ := mem_product.mp hmem
        have hrest_full : ∀ q ∈ Q', ∀ l ∈ L, ¬ (q = qb ∧ l = lb) → R.Adj q l := by
          intro q hq l hl hne; by_contra hn
          have hsub : ({(qb, lb), (q, l)} : Finset (V × V)) ⊆ (Q' ×ˢ L).filter fun e : V × V => ¬ R.Adj e.1 e.2 :=
            insert_subset (mem_filter.mpr ⟨hmem, hnR⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_product.mpr ⟨hq, hl⟩, hn⟩))
          have hne_pair : (qb, lb) ≠ (q, l) := fun h => hne ⟨(Prod.mk.inj h).1.symm, (Prod.mk.inj h).2.symm⟩
          have := card_le_card hsub; rw [card_pair hne_pair] at this; omega
        obtain ⟨qa, qc, qd, hqac, hqad, hqcd, hQ3eq⟩ := card_eq_three.mp (by rw [card_erase_of_mem hqbQ', hQ'4] : (Q'.erase qb).card = 3)
        have hqmem : ∀ x ∈ ({qa, qc, qd} : Finset V), x ∈ Q' ∧ x ≠ qb := fun x hx => by
          have hx' : x ∈ Q'.erase qb := hQ3eq ▸ hx; exact ⟨erase_subset _ _ hx', (mem_erase.mp hx').1⟩
        have ⟨hqaQ', hqab⟩ := hqmem qa (by simp)
        have ⟨hqcQ', hqcb⟩ := hqmem qc (by simp)
        have ⟨hqdQ', hqdb⟩ := hqmem qd (by simp)
        by_cases hlbs : lb = lstar
        · -- Put `qb` at `q1`, so `q4 = qd ≠ qb` sees `lstar` and `(q1, lstar)` is unused!
          obtain ⟨l1, hl1⟩ := card_pos.mp (by omega : 0 < (L4.filter (R.Adj p)).card)
          have hl1L4 : l1 ∈ L4 := (mem_filter.mp hl1).1; have hRpl1 : R.Adj p l1 := (mem_filter.mp hl1).2
          obtain ⟨l2, l3, l4, hl23, hl24, hl34, hL3eq⟩ := card_eq_three.mp (by rw [card_erase_of_mem hl1L4, hL4] : (L4.erase l1).card = 3)
          have hlmem : ∀ x ∈ ({l2, l3, l4} : Finset V), x ∈ L4 ∧ x ≠ l1 := fun x hx => by
            have hx' : x ∈ L4.erase l1 := hL3eq ▸ hx; exact ⟨erase_subset _ _ hx', (mem_erase.mp hx').1⟩
          have ⟨hl2L4, hl21⟩ := hlmem l2 (by simp)
          have ⟨hl3L4, hl31⟩ := hlmem l3 (by simp)
          have ⟨hl4L4, hl41⟩ := hlmem l4 (by simp)
          refine ⟨qb, qa, qc, qd, l1, l2, l3, l4, hqbQ', hqaQ', hqcQ', hqdQ',
            by simp [hqab.symm, hqcb.symm, hqdb.symm, hqac, hqad, hqcd],
            hl1L4, hl2L4, hl3L4, hl4L4, by simp [hl21.symm, hl31.symm, hl41.symm, hl23, hl24, hl34],
            hRpl1, hrest_full qb hqbQ' l1 (erase_subset _ _ hl1L4) (fun h => (mem_erase.mp hl1L4).1 (hlbs ▸ h.2)),
            hrest_full qb hqbQ' l2 (erase_subset _ _ hl2L4) (fun h => (mem_erase.mp hl2L4).1 (hlbs ▸ h.2)),
            hrest_full qa hqaQ' l2 (erase_subset _ _ hl2L4) (fun h => hqab h.1),
            hrest_full qa hqaQ' l3 (erase_subset _ _ hl3L4) (fun h => hqab h.1),
            hrest_full qc hqcQ' l3 (erase_subset _ _ hl3L4) (fun h => hqcb h.1),
            hrest_full qc hqcQ' l4 (erase_subset _ _ hl4L4) (fun h => hqcb h.1),
            hrest_full qd hqdQ' l4 (erase_subset _ _ hl4L4) (fun h => hqdb h.1),
            hrest_full qd hqdQ' lstar hlstar (fun h => hqdb h.1)⟩
        · -- `lb ∈ L4`: put `qb` at `q4` and `lb` at `l2`!
          have hlbL4 : lb ∈ L4 := mem_erase.mpr ⟨hlbs, hlbL⟩
          have hl1_pos : 0 < ((L4.filter (R.Adj p)).erase lb).card := by
            by_cases hm : lb ∈ L4.filter (R.Adj p); rw [card_erase_of_mem hm]; omega; rw [erase_eq_of_notMem hm]; omega
          obtain ⟨l1, hl1⟩ := card_pos.mp hl1_pos
          have hl1b : l1 ≠ lb := (mem_erase.mp hl1).1
          have hl1L4 : l1 ∈ L4 := (mem_filter.mp (mem_erase.mp hl1).2).1
          have hRpl1 : R.Adj p l1 := (mem_filter.mp (mem_erase.mp hl1).2).2
          obtain ⟨l3, l4, hl34, hL2eq⟩ := card_eq_two.mp
            (by rw [card_erase_of_mem (mem_erase.mpr ⟨hl1b, hl1L4⟩), card_erase_of_mem hlbL4, hL4] : ((L4.erase lb).erase l1).card = 2)
          have hlmem : ∀ x ∈ ({l3, l4} : Finset V), x ∈ L4 ∧ x ≠ l1 ∧ x ≠ lb := fun x hx => by
            have hx' : x ∈ (L4.erase lb).erase l1 := hL2eq ▸ hx
            exact ⟨erase_subset _ _ (erase_subset _ _ hx'), (mem_erase.mp hx').1, (mem_erase.mp (erase_subset _ _ hx')).1⟩
          have ⟨hl3L4, hl31, hl3b⟩ := hlmem l3 (by simp)
          have ⟨hl4L4, hl41, hl4b⟩ := hlmem l4 (by simp)
          refine ⟨qa, qc, qd, qb, l1, lb, l3, l4, hqaQ', hqcQ', hqdQ', hqbQ',
            by simp [hqac, hqad, hqab, hqcd, hqcb, hqdb],
            hl1L4, hlbL4, hl3L4, hl4L4, by simp [hl1b, hl31.symm, hl41.symm, hl3b.symm, hl4b.symm, hl34],
            hRpl1, hrest_full qa hqaQ' l1 (erase_subset _ _ hl1L4) (fun h => hqab h.1),
            hrest_full qa hqaQ' lb hlbL (fun h => hqab h.1),
            hrest_full qc hqcQ' lb hlbL (fun h => hqcb h.1),
            hrest_full qc hqcQ' l3 (erase_subset _ _ hl3L4) (fun h => hqcb h.1),
            hrest_full qd hqdQ' l3 (erase_subset _ _ hl3L4) (fun h => hqdb h.1),
            hrest_full qd hqdQ' l4 (erase_subset _ _ hl4L4) (fun h => hqdb h.1),
            hrest_full qb hqbQ' l4 (erase_subset _ _ hl4L4) (fun h => hl4b h.2),
            hrest_full qb hqbQ' lstar hlstar (fun h => hlbs h.2.symm)⟩
      · -- ZERO missing red edges on `Q' × L`!
        push Not at hmiss_ex
        have hfullQ' : ∀ q ∈ Q', ∀ l ∈ L, R.Adj q l := fun q hq l hl => hmiss_ex (q, l) (mem_product.mpr ⟨hq, hl⟩)
        obtain ⟨q1, hq1Q'⟩ := card_pos.mp (by omega : 0 < Q'.card)
        obtain ⟨q2, q3, q4, hq23, hq24, hq34, hQ3eq⟩ := card_eq_three.mp (by rw [card_erase_of_mem hq1Q', hQ'4] : (Q'.erase q1).card = 3)
        have hqmem : ∀ x ∈ ({q2, q3, q4} : Finset V), x ∈ Q' ∧ x ≠ q1 := fun x hx => by
          have hx' : x ∈ Q'.erase q1 := hQ3eq ▸ hx; exact ⟨erase_subset _ _ hx', (mem_erase.mp hx').1⟩
        have ⟨hq2Q', hq21⟩ := hqmem q2 (by simp)
        have ⟨hq3Q', hq31⟩ := hqmem q3 (by simp)
        have ⟨hq4Q', hq41⟩ := hqmem q4 (by simp)
        obtain ⟨l1, hl1⟩ := card_pos.mp (by omega : 0 < (L4.filter (R.Adj p)).card)
        have hl1L4 : l1 ∈ L4 := (mem_filter.mp hl1).1; have hRpl1 : R.Adj p l1 := (mem_filter.mp hl1).2
        obtain ⟨l2, l3, l4, hl23, hl24, hl34, hL3eq⟩ := card_eq_three.mp (by rw [card_erase_of_mem hl1L4, hL4] : (L4.erase l1).card = 3)
        have hlmem : ∀ x ∈ ({l2, l3, l4} : Finset V), x ∈ L4 ∧ x ≠ l1 := fun x hx => by
          have hx' : x ∈ L4.erase l1 := hL3eq ▸ hx; exact ⟨erase_subset _ _ hx', (mem_erase.mp hx').1⟩
        have ⟨hl2L4, hl21⟩ := hlmem l2 (by simp)
        have ⟨hl3L4, hl31⟩ := hlmem l3 (by simp)
        have ⟨hl4L4, hl41⟩ := hlmem l4 (by simp)
        exact ⟨q1, q2, q3, q4, l1, l2, l3, l4, hq1Q', hq2Q', hq3Q', hq4Q',
          by simp [hq21.symm, hq31.symm, hq41.symm, hq23, hq24, hq34],
          hl1L4, hl2L4, hl3L4, hl4L4, by simp [hl21.symm, hl31.symm, hl41.symm, hl23, hl24, hl34],
          hRpl1, hfullQ' q1 hq1Q' l1 (erase_subset _ _ hl1L4), hfullQ' q1 hq1Q' l2 (erase_subset _ _ hl2L4),
          hfullQ' q2 hq2Q' l2 (erase_subset _ _ hl2L4), hfullQ' q2 hq2Q' l3 (erase_subset _ _ hl3L4),
          hfullQ' q3 hq3Q' l3 (erase_subset _ _ hl3L4), hfullQ' q3 hq3Q' l4 (erase_subset _ _ hl4L4),
          hfullQ' q4 hq4Q' l4 (erase_subset _ _ hl4L4), hfullQ' q4 hq4Q' lstar hlstar⟩
    obtain ⟨q1, q2, q3, q4, l1, l2, l3, l4, hq1Q', hq2Q', hq3Q', hq4Q', hndQ,
      hl1L4, hl2L4, hl3L4, hl4L4, hndL, e0, e1, e2, e3, e4, e5, e6, e7, e8⟩ := h9path
    have hq1Q := erase_subset _ _ hq1Q'; have hq2Q := erase_subset _ _ hq2Q'
    have hq3Q := erase_subset _ _ hq3Q'; have hq4Q := erase_subset _ _ hq4Q'
    have hl1L := erase_subset _ _ hl1L4; have hl1s := (mem_erase.mp hl1L4).1
    have hl2L := erase_subset _ _ hl2L4; have hl2s := (mem_erase.mp hl2L4).1
    have hl3L := erase_subset _ _ hl3L4; have hl3s := (mem_erase.mp hl3L4).1
    have hl4L := erase_subset _ _ hl4L4; have hl4s := (mem_erase.mp hl4L4).1
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true] at hndQ hndL
    obtain ⟨⟨hq12, hq13, hq14⟩, ⟨hq23, hq24⟩, hq34⟩ := hndQ
    obtain ⟨⟨hl12, hl13, hl14⟩, ⟨hl23, hl24⟩, hl34⟩ := hndL
    apply hnoR
    refine cycle12_of_12 p p' hstar lstar q4 l4 q3 l3 q2 l2 q1 l1 ?_
      hRpp' hRp'h hRhl e8.symm e7 e6.symm e5 e4.symm e3 e2.symm e1 e0.symm
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
    exact ⟨⟨hp'p.symm, hPH p hpP hstar hhstar, hPL p hpP lstar hlstar, hPQ p hpP q4 hq4Q,
        hPL p hpP l4 hl4L, hPQ p hpP q3 hq3Q, hPL p hpP l3 hl3L, hPQ p hpP q2 hq2Q,
        hPL p hpP l2 hl2L, hPQ p hpP q1 hq1Q, hPL p hpP l1 hl1L⟩,
      ⟨hPH p' hp'inP hstar hhstar, hPL p' hp'inP lstar hlstar, hPQ p' hp'inP q4 hq4Q,
        hPL p' hp'inP l4 hl4L, hPQ p' hp'inP q3 hq3Q, hPL p' hp'inP l3 hl3L, hPQ p' hp'inP q2 hq2Q,
        hPL p' hp'inP l2 hl2L, hPQ p' hp'inP q1 hq1Q, hPL p' hp'inP l1 hl1L⟩,
      ⟨hHL hstar hhstar lstar hlstar, (hQH q4 hq4Q hstar hhstar).symm, hHL hstar hhstar l4 hl4L,
        (hQH q3 hq3Q hstar hhstar).symm, hHL hstar hhstar l3 hl3L, (hQH q2 hq2Q hstar hhstar).symm,
        hHL hstar hhstar l2 hl2L, (hQH q1 hq1Q hstar hhstar).symm, hHL hstar hhstar l1 hl1L⟩,
      ⟨(hQL q4 hq4Q lstar hlstar).symm, hl4s.symm, (hQL q3 hq3Q lstar hlstar).symm, hl3s.symm,
        (hQL q2 hq2Q lstar hlstar).symm, hl2s.symm, (hQL q1 hq1Q lstar hlstar).symm, hl1s.symm⟩,
      ⟨hQL q4 hq4Q l4 hl4L, Ne.symm hq34, hQL q4 hq4Q l3 hl3L, Ne.symm hq24, hQL q4 hq4Q l2 hl2L, Ne.symm hq14, hQL q4 hq4Q l1 hl1L⟩,
      ⟨(hQL q3 hq3Q l4 hl4L).symm, Ne.symm hl34, (hQL q2 hq2Q l4 hl4L).symm, Ne.symm hl24, (hQL q1 hq1Q l4 hl4L).symm, Ne.symm hl14⟩,
      ⟨hQL q3 hq3Q l3 hl3L, Ne.symm hq23, hQL q3 hq3Q l2 hl2L, Ne.symm hq13, hQL q3 hq3Q l1 hl1L⟩,
      ⟨(hQL q2 hq2Q l3 hl3L).symm, Ne.symm hl23, (hQL q1 hq1Q l3 hl3L).symm, Ne.symm hl13⟩,
      ⟨hQL q2 hq2Q l2 hl2L, Ne.symm hq12, hQL q2 hq2Q l1 hl1L⟩,
      ⟨(hQL q1 hq1Q l2 hl2L).symm, Ne.symm hl12⟩,
      hQL q1 hq1Q l1 hl1L⟩

/-- **Case 4.1 (`h = 7`, §7.4.1, lines 1895-1899):** settles `H.card = 7`. -/
private lemma case_h7 {R B G : SimpleGraph V}
    (hcov : ∀ u v : V, u ≠ v → R.Adj u v ∨ B.Adj u v ∨ G.Adj u v)
    (hRB : Disjoint R B) {A U P Q H U_exc V_exc L : Finset V} {x w z : V}
    (hU : U.card = 12) (hdisj : Disjoint (insert x (insert w A)) U)
    (hxA : x ∉ A) (hwA : w ∉ A) (hxw : x ≠ w) (hzU : z ∉ U) (hzRows : z ∉ insert x (insert w A))
    (hcross : ∀ r ∈ insert x (insert w A), ∀ y ∈ U, R.Adj r y ∨ B.Adj r y)
    (hxwA : ∀ a ∈ A, (R.Adj x a ∨ B.Adj x a) ∧ (R.Adj w a ∨ B.Adj w a))
    (hnoR : ¬ (cycleGraph 12 ⊑ R)) (hnoB : ¬ (cycleGraph 12 ⊑ B))
    (hP5 : P.card = 5) (hQ5 : Q.card = 5) (hDPQ : Disjoint P Q) (hPQ : P ∪ Q = insert x (insert w A))
    (hHU : H ⊆ U) (hLU : L ⊆ U) (hDHL : Disjoint H L)
    (hUn : H ∪ U_exc ∪ V_exc ∪ L = U) (hH7 : H.card = 7) (hL3 : 3 ≤ L.card)
    (hregR : RegRect R P H) (hregB : RegRect B Q H)
    (hLr1 : ∀ l ∈ L, (P.filter (R.Adj l)).card ≤ 1)
    (hLb1 : ∀ l ∈ L, (Q.filter (B.Adj l)).card ≤ 1)
    (hUfull : ∀ u ∈ U_exc, ∀ p ∈ P, ∀ l ∈ L, B.Adj p l)
    (hVfull : ∀ v ∈ V_exc, ∀ q ∈ Q, ∀ l ∈ L, R.Adj q l) :
    cycleGraph 12 ⊑ G := by
  have hPsub : P ⊆ insert x (insert w A) := hPQ ▸ subset_union_left
  have hQsub : Q ⊆ insert x (insert w A) := hPQ ▸ subset_union_right
  have hLmissR : ∀ l ∈ L, (Q.filter fun q => ¬ R.Adj q l).card ≤ 1 := fun l hl => by
    have hEq : Q.filter (fun q => ¬ R.Adj q l) = Q.filter (B.Adj l) := by
      ext q; simp only [mem_filter]
      exact ⟨fun ⟨hq, hn⟩ => ⟨hq, ((hcross q (hQsub hq) l (hLU hl)).resolve_left hn).symm⟩,
        fun ⟨hq, hB⟩ => ⟨hq, fun hR => SimpleGraph.disjoint_left.mp hRB q l hR hB.symm⟩⟩
    rw [hEq]; exact hLb1 l hl
  have hLmissB : ∀ l ∈ L, (P.filter fun p => ¬ B.Adj p l).card ≤ 1 := fun l hl => by
    have hEq : P.filter (fun p => ¬ B.Adj p l) = P.filter (R.Adj l) := by
      ext p; simp only [mem_filter]
      exact ⟨fun ⟨hp, hn⟩ => ⟨hp, ((hcross p (hPsub hp) l (hLU hl)).resolve_right hn).symm⟩,
        fun ⟨hp, hR⟩ => ⟨hp, fun hB => SimpleGraph.disjoint_left.mp hRB p l hR.symm hB⟩⟩
    rw [hEq]; exact hLr1 l hl
  -- First show: at least one colour is absent across `H × L`!
  have hone_absent : (∀ h ∈ H, ∀ l ∈ L, ¬ R.Adj h l) ∨ (∀ h ∈ H, ∀ l ∈ L, ¬ B.Adj h l) := by
    by_cases hcross_nw : ∃ p0 ∈ P, ∃ q0 ∈ Q, (R.Adj p0 q0 ∨ B.Adj p0 q0) ∧
        2 ≤ (L.filter (B.Adj p0)).card ∧ 2 ≤ (L.filter (R.Adj q0)).card
    · obtain ⟨p0, hp0, q0, hq0, hRBpq, hdp0, hdq0⟩ := hcross_nw
      rcases hRBpq with hR | hB
      · exact Or.inl (crossing_link_forbids_HL hP5 hQ5 hL3 hDPQ (hdisj.mono hPsub hHU) (hdisj.mono hPsub hLU)
          (hdisj.mono hQsub hHU) (hdisj.mono hQsub hLU) hDHL (Or.inl ⟨by omega, hregR⟩) hLmissR hnoR hp0 hq0 hR hdq0)
      · exact Or.inr (crossing_link_forbids_HL hQ5 hP5 hL3 hDPQ.symm (hdisj.mono hQsub hHU) (hdisj.mono hQsub hLU)
          (hdisj.mono hPsub hHU) (hdisj.mono hPsub hLU) hDHL (Or.inl ⟨by omega, hregB⟩) hLmissB hnoB hq0 hp0 hB.symm hdp0)
    · -- NO crossing edge between non-weak rows!
      -- Hence one of `x, w` is in `P` and weak in `P`, and the other is in `Q` and weak in `Q`!
      push Not at hcross_nw
      have hmemA : ∀ r ∈ insert x (insert w A), r ≠ x → r ≠ w → r ∈ A := fun r hr h1 h2 =>
        (mem_insert.mp ((mem_insert.mp hr).resolve_left h1)).resolve_left h2
      have hnw_cnt_P : ∀ S ⊆ P, 2 ≤ S.card → ∃ p ∈ S, 2 ≤ (L.filter (B.Adj p)).card := by
        intro S hSP hS2; by_contra hall; push Not at hall
        obtain ⟨p1, hp1, p2, hp2, hp12⟩ := one_lt_card.mp (by omega : 1 < S.card)
        have h2 := (weak_row_rest_miss1 hL3 hLmissB (hSP hp1) (by have := hall p1 hp1; omega)).2 p2 (mem_erase.mpr ⟨hp12.symm, hSP hp2⟩)
        have := hall p2 hp2; omega
      have hnw_cnt_Q : ∀ S ⊆ Q, 2 ≤ S.card → ∃ q ∈ S, 2 ≤ (L.filter (R.Adj q)).card := by
        intro S hSQ hS2; by_contra hall; push Not at hall
        obtain ⟨q1, hq1, q2, hq2, hq12⟩ := one_lt_card.mp (by omega : 1 < S.card)
        have h2 := (weak_row_rest_miss1 hL3 hLmissR (hSQ hq1) (by have := hall q1 hq1; omega)).2 q2 (mem_erase.mpr ⟨hq12.symm, hSQ hq2⟩)
        have := hall q2 hq2; omega
      have hpair_pq : ∃ p q : V, p ∈ P ∧ q ∈ Q ∧ ((p = x ∧ q = w) ∨ (p = w ∧ q = x)) ∧
          (L.filter (B.Adj p)).card ≤ 1 ∧ (L.filter (R.Adj q)).card ≤ 1 := by
        have hxPQ : x ∈ P ∪ Q := hPQ.symm ▸ mem_insert_self _ _
        have hwPQ : w ∈ P ∪ Q := hPQ.symm ▸ mem_insert_of_mem (mem_insert_self _ _)
        rcases mem_union.mp hxPQ with hxP | hxQ <;> rcases mem_union.mp hwPQ with hwP | hwQ
        · exfalso
          obtain ⟨p0, hp0S, hdp0⟩ := hnw_cnt_P {x, w} (insert_subset hxP (singleton_subset_iff.mpr hwP)) (by rw [card_pair hxw])
          obtain ⟨q0, hq0Q, hdq0⟩ := hnw_cnt_Q Q Subset.rfl (by omega)
          have hq0A : q0 ∈ A := hmemA q0 (hQsub hq0Q) (fun h => Finset.disjoint_left.mp hDPQ hxP (h ▸ hq0Q))
            (fun h => Finset.disjoint_left.mp hDPQ hwP (h ▸ hq0Q))
          have hRBpq : R.Adj p0 q0 ∨ B.Adj p0 q0 := by
            rcases mem_insert.mp hp0S with rfl | hp0w
            · exact (hxwA q0 hq0A).1
            · rw [mem_singleton.mp hp0w]; exact (hxwA q0 hq0A).2
          have := hcross_nw p0 (by rcases mem_insert.mp hp0S with rfl | h; exact hxP; rw [mem_singleton.mp h]; exact hwP) q0 hq0Q hRBpq hdp0; omega
        · refine ⟨x, w, hxP, hwQ, Or.inl ⟨rfl, rfl⟩, ?_, ?_⟩
          · by_contra hgt; push Not at hgt
            obtain ⟨q0, hq0', hdq0⟩ := hnw_cnt_Q (Q.erase w) (erase_subset _ _) (by rw [card_erase_of_mem hwQ, hQ5]; omega)
            have hq0A : q0 ∈ A := hmemA q0 (hQsub (erase_subset _ _ hq0')) (fun h => Finset.disjoint_left.mp hDPQ hxP (h ▸ erase_subset _ _ hq0')) (mem_erase.mp hq0').1
            have := hcross_nw x hxP q0 (erase_subset _ _ hq0') (hxwA q0 hq0A).1 (by omega); omega
          · by_contra hgt; push Not at hgt
            obtain ⟨p0, hp0', hdp0⟩ := hnw_cnt_P (P.erase x) (erase_subset _ _) (by rw [card_erase_of_mem hxP, hP5]; omega)
            have hp0A : p0 ∈ A := hmemA p0 (hPsub (erase_subset _ _ hp0')) (mem_erase.mp hp0').1 (fun h => Finset.disjoint_left.mp hDPQ (erase_subset _ _ hp0') (h ▸ hwQ))
            have := hcross_nw p0 (erase_subset _ _ hp0') w hwQ ((hxwA p0 hp0A).2.imp (fun h => h.symm) (fun h => h.symm)) hdp0; omega
        · refine ⟨w, x, hwP, hxQ, Or.inr ⟨rfl, rfl⟩, ?_, ?_⟩
          · by_contra hgt; push Not at hgt
            obtain ⟨q0, hq0', hdq0⟩ := hnw_cnt_Q (Q.erase x) (erase_subset _ _) (by rw [card_erase_of_mem hxQ, hQ5]; omega)
            have hq0A : q0 ∈ A := hmemA q0 (hQsub (erase_subset _ _ hq0')) (mem_erase.mp hq0').1 (fun h => Finset.disjoint_left.mp hDPQ hwP (h ▸ erase_subset _ _ hq0'))
            have := hcross_nw w hwP q0 (erase_subset _ _ hq0') (hxwA q0 hq0A).2 (by omega); omega
          · by_contra hgt; push Not at hgt
            obtain ⟨p0, hp0', hdp0⟩ := hnw_cnt_P (P.erase w) (erase_subset _ _) (by rw [card_erase_of_mem hwP, hP5]; omega)
            have hp0A : p0 ∈ A := hmemA p0 (hPsub (erase_subset _ _ hp0')) (fun h => Finset.disjoint_left.mp hDPQ (erase_subset _ _ hp0') (h ▸ hxQ)) (mem_erase.mp hp0').1
            have := hcross_nw p0 (erase_subset _ _ hp0') x hxQ ((hxwA p0 hp0A).1.imp (fun h => h.symm) (fun h => h.symm)) hdp0; omega
        · exfalso
          obtain ⟨q0, hq0S, hdq0⟩ := hnw_cnt_Q {x, w} (insert_subset hxQ (singleton_subset_iff.mpr hwQ)) (by rw [card_pair hxw])
          obtain ⟨p0, hp0P, hdp0⟩ := hnw_cnt_P P Subset.rfl (by omega)
          have hp0A : p0 ∈ A := hmemA p0 (hPsub hp0P) (fun h => Finset.disjoint_left.mp hDPQ hp0P (h ▸ hxQ))
            (fun h => Finset.disjoint_left.mp hDPQ hp0P (h ▸ hwQ))
          have hRBpq : R.Adj p0 q0 ∨ B.Adj p0 q0 := by
            rcases mem_insert.mp hq0S with rfl | hq0w
            · exact (hxwA p0 hp0A).1.imp (fun h => h.symm) (fun h => h.symm)
            · rw [mem_singleton.mp hq0w]; exact (hxwA p0 hp0A).2.imp (fun h => h.symm) (fun h => h.symm)
          have := hcross_nw p0 hp0P q0 (by rcases mem_insert.mp hq0S with rfl | h; exact hxQ; rw [mem_singleton.mp h]; exact hwQ) hRBpq hdp0; omega
      obtain ⟨p, q, hpP, hqQ, hpq_xw, hp_weak, hq_weak⟩ := hpair_pq
      -- Neither `u` nor `v` can exist (since `p` weak and `q` weak), so `L.card = 5`!
      have hU_emp : U_exc = ∅ := eq_empty_iff_forall_notMem.mpr fun u hu => by
        have hfull := filter_true_of_mem (s := L) (fun l hl => hUfull u hu p hpP l hl)
        rw [hfull] at hp_weak; omega
      have hV_emp : V_exc = ∅ := eq_empty_iff_forall_notMem.mpr fun v hv => by
        have hfull := filter_true_of_mem (s := L) (fun l hl => hVfull v hv q hqQ l hl)
        rw [hfull] at hq_weak; omega
      have hL5 : L.card = 5 := by
        rw [hU_emp, hV_emp, union_empty, union_empty] at hUn
        have := card_union_of_disjoint hDHL; rw [hUn, hU, hH7] at this; omega
      have hP'miss1 := (weak_row_rest_miss1 hL3 hLmissB hpP hp_weak).1
      have ⟨hQ'miss1, hQ'nw⟩ := weak_row_rest_miss1 hL3 hLmissR hqQ hq_weak
      have hp_red4 : 4 ≤ (L.filter (R.Adj p)).card := by
        have := card_filter_R_add_B hRB (S := L) (u := p) fun l hl => hcross p (hPsub hpP) l (hLU hl)
        omega
      have hq_blue4 : 4 ≤ (L.filter (B.Adj q)).card := by
        have := card_filter_R_add_B hRB (S := L) (u := q) fun l hl => hcross q (hQsub hqQ) l (hLU hl)
        omega
      have hPA_all : ∀ a ∈ P.erase p ∪ Q.erase q, R.Adj p a ∨ B.Adj p a := fun a ha => by
        have haA : a ∈ A := by
          rcases mem_union.mp ha with haP' | haQ'
          · have haP := erase_subset _ _ haP'; have hap := (mem_erase.mp haP').1
            have haq : a ≠ q := fun h => Finset.disjoint_left.mp hDPQ haP (h ▸ hqQ)
            rcases hpq_xw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hmemA a (hPsub haP) hap haq; exact hmemA a (hPsub haP) haq hap
          · have haQ := erase_subset _ _ haQ'; have haq := (mem_erase.mp haQ').1
            have hap : a ≠ p := fun h => Finset.disjoint_left.mp hDPQ hpP (h ▸ haQ)
            rcases hpq_xw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hmemA a (hQsub haQ) hap haq; exact hmemA a (hQsub haQ) haq hap
        rcases hpq_xw with ⟨rfl, _⟩ | ⟨rfl, _⟩; exact (hxwA a haA).1; exact (hxwA a haA).2
      by_cases hRpQ' : ∃ q' ∈ Q.erase q, R.Adj p q'
      · obtain ⟨q', hq', hRpq'⟩ := hRpQ'
        exact Or.inl (crossing_link_forbids_HL hP5 hQ5 hL3 hDPQ (hdisj.mono hPsub hHU) (hdisj.mono hPsub hLU)
          (hdisj.mono hQsub hHU) (hdisj.mono hQsub hLU) hDHL (Or.inl ⟨by omega, hregR⟩) hLmissR hnoR
          hpP (erase_subset _ _ hq') hRpq' (hQ'nw q' hq'))
      · by_cases hRpP' : ∃ p' ∈ P.erase p, R.Adj p p'
        · obtain ⟨p', hp', hRpp'⟩ := hRpP'
          exact Or.inl (h7_internal_weak_red_forbids_HL hP5 hQ5 hH7 hL5 hDPQ (hdisj.mono hPsub hHU)
            (hdisj.mono hPsub hLU) (hdisj.mono hQsub hHU) (hdisj.mono hQsub hLU) hDHL
            hpP hqQ hp' hRpp' hregR hp_red4 hQ'miss1 hnoR)
        · -- `p` is BLUE to EVERY row in `P.erase p ∪ Q.erase q`: close a BLUE 5+7 cycle between `q` and `p`!
          exfalso
          push Not at hRpQ' hRpP'
          have hp_B_Q' : ∀ q' ∈ Q.erase q, B.Adj p q' := fun q' hq' => (hPA_all q' (mem_union_right _ hq')).resolve_left (hRpQ' q' hq')
          have hp_B_P' : ∀ p' ∈ P.erase p, B.Adj p p' := fun p' hp' => (hPA_all p' (mem_union_left _ hp')).resolve_left (hRpP' p' hp')
          -- 5-path `q - h1 - q1 - h2 - q2 - p` in `Q × H`!
          obtain ⟨q1, hq1', q2, hq2', hq12⟩ := one_lt_card.mp (by rw [card_erase_of_mem hqQ, hQ5]; omega : 1 < (Q.erase q).card)
          have hq1Q := erase_subset _ _ hq1'; have hq1q := (mem_erase.mp hq1').1
          have hq2Q := erase_subset _ _ hq2'; have hq2q := (mem_erase.mp hq2').1
          have hgapH : ∀ a ∈ Q, ∀ b ∈ Q, 5 ≤ (H.filter fun h => B.Adj a h ∧ B.Adj b h).card := fun a ha b hb => by
            have htot := Finset.card_filter_add_card_filter_not (s := H) (p := fun h => B.Adj a h ∧ B.Adj b h)
            have hsub : H.filter (fun h => ¬ (B.Adj a h ∧ B.Adj b h)) ⊆ H.filter (fun h => ¬ B.Adj a h) ∪ H.filter (fun h => ¬ B.Adj b h) := by
              intro h hh; obtain ⟨hhH, hn⟩ := mem_filter.mp hh
              by_cases hA : B.Adj a h; exact mem_union_right _ (mem_filter.mpr ⟨hhH, fun hB => hn ⟨hA, hB⟩⟩)
              exact mem_union_left _ (mem_filter.mpr ⟨hhH, hA⟩)
            have := (card_le_card hsub).trans (card_union_le _ _); have := hregB.1 a ha; have := hregB.1 b hb; omega
          obtain ⟨h1, hh1⟩ := card_pos.mp (by have := hgapH q hqQ q1 hq1Q; omega : 0 < (H.filter fun h => B.Adj q h ∧ B.Adj q1 h).card)
          obtain ⟨h2, hh2⟩ := card_pos.mp (by
            have h := hgapH q1 hq1Q q2 hq2Q
            have h1' : (H.filter fun h => B.Adj q1 h ∧ B.Adj q2 h).card - 1 ≤ ((H.filter fun h => B.Adj q1 h ∧ B.Adj q2 h).erase h1).card := by
              by_cases hm : h1 ∈ H.filter fun h => B.Adj q1 h ∧ B.Adj q2 h; rw [card_erase_of_mem hm]; rw [erase_eq_of_notMem hm]; omega
            omega : 0 < ((H.filter fun h => B.Adj q1 h ∧ B.Adj q2 h).erase h1).card)
          have hh1H := (mem_filter.mp hh1).1; have hh21 := (mem_erase.mp hh2).1
          have hh2H := (mem_filter.mp (mem_erase.mp hh2).2).1
          -- 7-path `q - l1 - p1 - l2 - p2 - l3 - p3 - p` using 3 FULL BLUE rows `p1, p2, p3 ∈ P.erase p`!
          set Pfull := (P.erase p).filter fun r => ∀ l ∈ L, B.Adj r l
          have hPfull3 : 3 ≤ Pfull.card := by
            have htot := Finset.card_filter_add_card_filter_not (s := P.erase p) (p := fun r => ∀ l ∈ L, B.Adj r l)
            change Pfull.card + ((P.erase p).filter fun r => ¬ ∀ l ∈ L, B.Adj r l).card = (P.erase p).card at htot
            have hle : ((P.erase p).filter fun r => ¬ ∀ l ∈ L, B.Adj r l).card ≤
                ((P.erase p ×ˢ L).filter fun e : V × V => ¬ B.Adj e.1 e.2).card := by
              refine card_le_card_of_injOn (fun r =>
                if h : ∃ l ∈ L, ¬ B.Adj r l then (r, h.choose) else (r, Classical.choice (card_pos.mp (by omega : 0 < L.card)).nonempty)) ?_ ?_
              · intro r hr; obtain ⟨hrP', hnot⟩ := mem_filter.mp (mem_coe.mp hr)
                have hex : ∃ l ∈ L, ¬ B.Adj r l := by push Not at hnot; exact hnot
                rw [mem_coe]; dsimp only; rw [dite_eq_left hex]
                exact mem_filter.mpr ⟨mem_product.mpr ⟨hrP', hex.choose_spec.1⟩, hex.choose_spec.2⟩
              · intro r1 _ r2 _ hEq; dsimp only at hEq
                have h1' := congrArg Prod.fst hEq; split_ifs at h1' <;> exact h1'
            have h4 : (P.erase p).card = 4 := by rw [card_erase_of_mem hpP, hP5]
            omega
          obtain ⟨PF3, hPF3s, hPF3c⟩ := exists_subset_card_eq hPfull3
          obtain ⟨p1, p2, p3, hp12, hp13, hp23, hPF3eq⟩ := card_eq_three.mp hPF3c
          have hp1m := mem_filter.mp (hPF3s (hPF3eq ▸ by simp : p1 ∈ PF3))
          have hp2m := mem_filter.mp (hPF3s (hPF3eq ▸ by simp : p2 ∈ PF3))
          have hp3m := mem_filter.mp (hPF3s (hPF3eq ▸ by simp : p3 ∈ PF3))
          have hp1P := erase_subset _ _ hp1m.1; have hp1p := (mem_erase.mp hp1m.1).1
          have hp2P := erase_subset _ _ hp2m.1; have hp2p := (mem_erase.mp hp2m.1).1
          have hp3P := erase_subset _ _ hp3m.1; have hp3p := (mem_erase.mp hp3m.1).1
          obtain ⟨l1, hl1⟩ := card_pos.mp (by omega : 0 < (L.filter (B.Adj q)).card)
          have hl1L := (mem_filter.mp hl1).1; have hBql1 := (mem_filter.mp hl1).2
          obtain ⟨l2, hl2', l3, hl3', hl23⟩ := one_lt_card.mp (by rw [card_erase_of_mem hl1L, hL5]; omega : 1 < (L.erase l1).card)
          have hl2L := erase_subset _ _ hl2'; have hl21 := (mem_erase.mp hl2').1
          have hl3L := erase_subset _ _ hl3'; have hl31 := (mem_erase.mp hl3').1
          have hPQ' : ∀ a ∈ P, ∀ b ∈ Q, a ≠ b := fun a ha b hb h => Finset.disjoint_left.mp hDPQ ha (h ▸ hb)
          have hPH' : ∀ a ∈ P, ∀ b ∈ H, a ≠ b := fun a ha b hb h => Finset.disjoint_left.mp (hdisj.mono hPsub hHU) ha (h ▸ hb)
          have hPL' : ∀ a ∈ P, ∀ b ∈ L, a ≠ b := fun a ha b hb h => Finset.disjoint_left.mp (hdisj.mono hPsub hLU) ha (h ▸ hb)
          have hQH' : ∀ a ∈ Q, ∀ b ∈ H, a ≠ b := fun a ha b hb h => Finset.disjoint_left.mp (hdisj.mono hQsub hHU) ha (h ▸ hb)
          have hQL' : ∀ a ∈ Q, ∀ b ∈ L, a ≠ b := fun a ha b hb h => Finset.disjoint_left.mp (hdisj.mono hQsub hLU) ha (h ▸ hb)
          have hHL' : ∀ a ∈ H, ∀ b ∈ L, a ≠ b := fun a ha b hb h => Finset.disjoint_left.mp hDHL ha (h ▸ hb)
          apply hnoB
          refine cycle12_of_12 q h1 q1 h2 q2 p p3 l3 p2 l2 p1 l1 ?_
            (mem_filter.mp hh1).2.1 (mem_filter.mp hh1).2.2.symm
            (mem_filter.mp (mem_erase.mp hh2).2).2.1 (mem_filter.mp (mem_erase.mp hh2).2).2.2.symm
            (hp_B_Q' q2 hq2').symm (hp_B_P' p3 hp3m.1) (hp3m.2 l3 hl3L) (hp2m.2 l3 hl3L).symm
            (hp2m.2 l2 hl2L) (hp1m.2 l2 hl2L).symm (hp1m.2 l1 hl1L) hBql1.symm
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
          exact ⟨⟨hQH' q hqQ h1 hh1H, hq1q.symm, hQH' q hqQ h2 hh2H, hq2q.symm, (hPQ' p hpP q hqQ).symm,
              (hPQ' p3 hp3P q hqQ).symm, hQL' q hqQ l3 hl3L, (hPQ' p2 hp2P q hqQ).symm, hQL' q hqQ l2 hl2L,
              (hPQ' p1 hp1P q hqQ).symm, hQL' q hqQ l1 hl1L⟩,
            ⟨(hQH' q1 hq1Q h1 hh1H).symm, hh21.symm, (hQH' q2 hq2Q h1 hh1H).symm, (hPH' p hpP h1 hh1H).symm,
              (hPH' p3 hp3P h1 hh1H).symm, hHL' h1 hh1H l3 hl3L, (hPH' p2 hp2P h1 hh1H).symm, hHL' h1 hh1H l2 hl2L,
              (hPH' p1 hp1P h1 hh1H).symm, hHL' h1 hh1H l1 hl1L⟩,
            ⟨hQH' q1 hq1Q h2 hh2H, hq12, (hPQ' p hpP q1 hq1Q).symm, (hPQ' p3 hp3P q1 hq1Q).symm, hQL' q1 hq1Q l3 hl3L,
              (hPQ' p2 hp2P q1 hq1Q).symm, hQL' q1 hq1Q l2 hl2L, (hPQ' p1 hp1P q1 hq1Q).symm, hQL' q1 hq1Q l1 hl1L⟩,
            ⟨(hQH' q2 hq2Q h2 hh2H).symm, (hPH' p hpP h2 hh2H).symm, (hPH' p3 hp3P h2 hh2H).symm, hHL' h2 hh2H l3 hl3L,
              (hPH' p2 hp2P h2 hh2H).symm, hHL' h2 hh2H l2 hl2L, (hPH' p1 hp1P h2 hh2H).symm, hHL' h2 hh2H l1 hl1L⟩,
            ⟨(hPQ' p hpP q2 hq2Q).symm, (hPQ' p3 hp3P q2 hq2Q).symm, hQL' q2 hq2Q l3 hl3L,
              (hPQ' p2 hp2P q2 hq2Q).symm, hQL' q2 hq2Q l2 hl2L, (hPQ' p1 hp1P q2 hq2Q).symm, hQL' q2 hq2Q l1 hl1L⟩,
            ⟨hp3p.symm, hPL' p hpP l3 hl3L, hp2p.symm, hPL' p hpP l2 hl2L, hp1p.symm, hPL' p hpP l1 hl1L⟩,
            ⟨hPL' p3 hp3P l3 hl3L, hp23.symm, hPL' p3 hp3P l2 hl2L, hp13.symm, hPL' p3 hp3P l1 hl1L⟩,
            ⟨(hPL' p2 hp2P l3 hl3L).symm, hl23.symm, (hPL' p1 hp1P l3 hl3L).symm, hl31⟩,
            ⟨hPL' p2 hp2P l2 hl2L, hp12.symm, hPL' p2 hp2P l1 hl1L⟩,
            ⟨(hPL' p1 hp1P l2 hl2L).symm, hl21⟩,
            hPL' p1 hp1P l1 hl1L⟩
  -- Now finish via `green_c12_of_7x6_le9` on `H × ((insert z U) \ H)`!
  let W := insert z U \ H
  have hHZ : H ⊆ insert z U := hHU.trans (subset_insert z U)
  have hW6 : W.card = 6 := by rw [card_sdiff_of_subset hHZ, card_insert_of_notMem hzU, hU, hH7]
  have hDHW : Disjoint H W := disjoint_sdiff
  have hw_notRows : ∀ y ∈ W, y ∉ insert x (insert w A) := fun y hy => by
    rcases mem_insert.mp (mem_sdiff.mp hy).1 with rfl | hyU
    · exact hzRows
    · exact Finset.disjoint_right.mp hdisj hyU
  have hW_R1 : ∀ y ∈ W, (H.filter (R.Adj y)).card ≤ 1 := fun y hy =>
    reg_outside_deg_le_1 hP5 (by omega) (hdisj.mono hPsub hHU) hregR hnoR
      (fun h => hw_notRows y hy (hPsub h)) (mem_sdiff.mp hy).2
  have hW_B1 : ∀ y ∈ W, (H.filter (B.Adj y)).card ≤ 1 := fun y hy =>
    reg_outside_deg_le_1 hQ5 (by omega) (hdisj.mono hQsub hHU) hregB hnoB
      (fun h => hw_notRows y hy (hQsub h)) (mem_sdiff.mp hy).2
  have hW_deg2 : ∀ y ∈ W, (H.filter fun h => R.Adj h y ∨ B.Adj h y).card ≤ 2 := fun y hy => by
    have hsub : H.filter (fun h => R.Adj h y ∨ B.Adj h y) ⊆ H.filter (R.Adj y) ∪ H.filter (B.Adj y) := by
      intro h hh; obtain ⟨hhH, hRB'⟩ := mem_filter.mp hh
      rcases hRB' with hR | hB
      · exact mem_union_left _ (mem_filter.mpr ⟨hhH, hR.symm⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hhH, hB.symm⟩)
    exact (card_le_card hsub).trans ((card_union_le _ _).trans (by have := hW_R1 y hy; have := hW_B1 y hy; omega))
  have hL_deg1 : ∀ l ∈ L, (H.filter fun h => R.Adj h l ∨ B.Adj h l).card ≤ 1 := fun l hl => by
    have hlW : l ∈ W := mem_sdiff.mpr ⟨mem_insert_of_mem (hLU hl), Finset.disjoint_right.mp hDHL hl⟩
    rcases hone_absent with hnoR_HL | hnoB_HL
    · refine (card_le_card fun h hh => ?_).trans (hW_B1 l hlW)
      obtain ⟨hhH, hRB'⟩ := mem_filter.mp hh
      exact mem_filter.mpr ⟨hhH, (hRB'.resolve_left (hnoR_HL h hhH l hl)).symm⟩
    · refine (card_le_card fun h hh => ?_).trans (hW_R1 l hlW)
      obtain ⟨hhH, hRB'⟩ := mem_filter.mp hh
      exact mem_filter.mpr ⟨hhH, (hRB'.resolve_right (hnoB_HL h hhH l hl)).symm⟩
  have hLW : L ⊆ W := fun l hl => mem_sdiff.mpr ⟨mem_insert_of_mem (hLU hl), Finset.disjoint_right.mp hDHL hl⟩
  have htot9 : ((H ×ˢ W).filter fun p : V × V => R.Adj p.1 p.2 ∨ B.Adj p.1 p.2).card ≤ 9 := by
    rw [card_filter, sum_product_right]
    have hEq : ∑ y ∈ W, ∑ h ∈ H, (if R.Adj h y ∨ B.Adj h y then 1 else 0) =
        ∑ y ∈ W, (H.filter fun h => R.Adj h y ∨ B.Adj h y).card :=
      sum_congr rfl fun _ _ => (card_filter _ _).symm
    rw [hEq, ← sum_sdiff hLW]
    have h1 : ∑ l ∈ L, (H.filter fun h => R.Adj h l ∨ B.Adj h l).card ≤ L.card :=
      (sum_le_sum hL_deg1).trans (by simp)
    have h2 : ∑ y ∈ W \ L, (H.filter fun h => R.Adj h y ∨ B.Adj h y).card ≤ 2 * (W \ L).card :=
      (sum_le_sum fun y hy => hW_deg2 y (sdiff_subset hy)).trans (by simp [Nat.mul_comm])
    have hsd := card_sdiff_add_card_eq_card hLW
    omega
  exact green_c12_of_7x6_le9 hcov hH7 hW6 hDHW hW_deg2 htot9

/-- Helper for §7.4.2 (`h = 6, ℓ = 6`) when `qstar ∈ Q` is weak in `Q`. -/
private lemma case_h6_l6_weak_Q {R B G : SimpleGraph V}
    (hcov : ∀ u v : V, u ≠ v → R.Adj u v ∨ B.Adj u v ∨ G.Adj u v)
    (hRB : Disjoint R B) {P Q H L : Finset V} {qstar : V}
    (hP5 : P.card = 5) (hQ5 : Q.card = 5) (hH6 : H.card = 6) (hL6 : L.card = 6)
    (hDPQ : Disjoint P Q) (hDPH : Disjoint P H) (hDPL : Disjoint P L)
    (hDQH : Disjoint Q H) (hDQL : Disjoint Q L) (hDHL : Disjoint H L)
    (hcrossP_L : ∀ p ∈ P, ∀ l ∈ L, R.Adj p l ∨ B.Adj p l)
    (hcrossQ_L : ∀ q ∈ Q, ∀ l ∈ L, R.Adj q l ∨ B.Adj q l)
    (hnoR : ¬ (cycleGraph 12 ⊑ R)) (hnoB : ¬ (cycleGraph 12 ⊑ B))
    (hregR_H : RegRect R P H) (hregB_H : RegRect B Q H)
    (hLr1 : ∀ l ∈ L, (P.filter (R.Adj l)).card ≤ 1)
    (hLb1 : ∀ l ∈ L, (Q.filter (B.Adj l)).card ≤ 1)
    (hqstarQ : qstar ∈ Q) (hqstar_weak : (L.filter (R.Adj qstar)).card ≤ 1) :
    cycleGraph 12 ⊑ G := by
  have hqstar_B5 : 5 ≤ (L.filter (B.Adj qstar)).card := by
    have := card_filter_R_add_B hRB (S := L) (u := qstar) (hcrossQ_L qstar hqstarQ); omega
  have hL_BP4 : ∀ l ∈ L, 4 ≤ (P.filter (B.Adj l)).card := fun l hl => by
    have := card_filter_R_add_B hRB (S := P) (u := l) fun p hp => (hcrossP_L p hp l hl).imp (fun h => h.symm) (fun h => h.symm)
    have := hLr1 l hl; omega
  have hLmissR : ∀ l ∈ L, (Q.filter fun q => ¬ R.Adj q l).card ≤ 1 := fun l hl => by
    have hEq : Q.filter (fun q => ¬ R.Adj q l) = Q.filter (B.Adj l) := by
      ext q; simp only [mem_filter]
      exact ⟨fun ⟨hq, hn⟩ => ⟨hq, ((hcrossQ_L q hq l hl).resolve_left hn).symm⟩,
        fun ⟨hq, hB⟩ => ⟨hq, fun hR => SimpleGraph.disjoint_left.mp hRB q l hR hB.symm⟩⟩
    rw [hEq]; exact hLb1 l hl
  have hLmissB : ∀ l ∈ L, (P.filter fun p => ¬ B.Adj p l).card ≤ 1 := fun l hl => by
    have hEq : P.filter (fun p => ¬ B.Adj p l) = P.filter (R.Adj l) := by
      ext p; simp only [mem_filter]
      exact ⟨fun ⟨hp, hn⟩ => ⟨hp, ((hcrossP_L p hp l hl).resolve_right hn).symm⟩,
        fun ⟨hp, hR⟩ => ⟨hp, fun hB => SimpleGraph.disjoint_left.mp hRB p l hR.symm hB⟩⟩
    rw [hEq]; exact hLr1 l hl
  -- Some `pstar ∈ P` MUST have `(L.filter (B.Adj pstar)).card ≤ 2` (else blue 10-paths on `P × L` close at `qstar`)!
  have hex_pstar : ∃ pstar ∈ P, (L.filter (B.Adj pstar)).card ≤ 2 := by
    by_contra hall; push Not at hall
    obtain ⟨l1, hl1, l2, hl2, hl12⟩ := one_lt_card.mp (by omega : 1 < (L.filter (B.Adj qstar)).card)
    have hpath := bipPath5_of_deg_3_and_4 hP5 hL6 (fun p hp => by have := hall p hp; omega) hL_BP4
      (mem_filter.mp hl1).1 (mem_filter.mp hl2).1 hl12
    exact hnoB (bipPath5_with_apex_c12 (mem_filter.mp hl1).1 (mem_filter.mp hl2).1 hDPL
      (Finset.disjoint_right.mp hDPQ hqstarQ) (Finset.disjoint_left.mp hDQL hqstarQ) hpath
      (mem_filter.mp hl1).2 (mem_filter.mp hl2).2)
  obtain ⟨pstar, hpstarP, hpstar_B2⟩ := hex_pstar
  have hpstar_R4 : 4 ≤ (L.filter (R.Adj pstar)).card := by
    have := card_filter_R_add_B hRB (S := L) (u := pstar) (hcrossP_L pstar hpstarP); omega
  let Pnew := insert qstar (P.erase pstar)
  let Qnew := insert pstar (Q.erase qstar)
  have hPnew5 : Pnew.card = 5 := by
    rw [card_insert_of_notMem (fun h => Finset.disjoint_right.mp hDPQ hqstarQ (erase_subset _ _ h)), card_erase_of_mem hpstarP, hP5]
  have hQnew5 : Qnew.card = 5 := by
    rw [card_insert_of_notMem (fun h => Finset.disjoint_left.mp hDPQ hpstarP (erase_subset _ _ h)), card_erase_of_mem hqstarQ, hQ5]
  have hDPnewL : Disjoint Pnew L := disjoint_insert_left.mpr ⟨Finset.disjoint_left.mp hDQL hqstarQ, hDPL.mono_left (erase_subset _ _)⟩
  have hDQnewL : Disjoint Qnew L := disjoint_insert_left.mpr ⟨Finset.disjoint_left.mp hDPL hpstarP, hDQL.mono_left (erase_subset _ _)⟩
  -- Blue 10-paths on `Pnew × L` (row deg ≥ 4, label deg ≥ 3)!
  have hP'missB2 : ((P.erase pstar ×ˢ L).filter fun e : V × V => ¬ B.Adj e.1 e.2).card ≤ 2 := by
    have htot6 : ((P ×ˢ L).filter fun e : V × V => ¬ B.Adj e.1 e.2).card ≤ 6 := by
      rw [card_filter, sum_product_right]
      have hEq : ∑ l ∈ L, ∑ p ∈ P, (if ¬ B.Adj p l then 1 else 0) = ∑ l ∈ L, (P.filter fun p => ¬ B.Adj p l).card :=
        sum_congr rfl fun _ _ => (card_filter _ _).symm
      rw [hEq]; exact (sum_le_sum hLmissB).trans (by simp [hL6])
    have hp_miss4 : 4 ≤ (L.filter fun l => ¬ B.Adj pstar l).card := by
      rw [filter_not_R_eq_B hRB.symm (fun l hl => (hcrossP_L pstar hpstarP l hl).symm)]; exact hpstar_R4
    have hdisj : Disjoint ((P.erase pstar ×ˢ L).filter fun e : V × V => ¬ B.Adj e.1 e.2)
        ((L.filter fun l => ¬ B.Adj pstar l).image fun l => (pstar, l)) := by
      rw [Finset.disjoint_left]; intro ⟨p, l⟩ h1 h2; obtain ⟨l', _, hEq⟩ := mem_image.mp h2
      exact (mem_erase.mp (mem_product.mp (mem_filter.mp h1).1).1).1 (Prod.mk.inj hEq).1.symm
    have hsub : ((P.erase pstar ×ˢ L).filter fun e : V × V => ¬ B.Adj e.1 e.2) ∪
        ((L.filter fun l => ¬ B.Adj pstar l).image fun l => (pstar, l)) ⊆
        (P ×ˢ L).filter fun e : V × V => ¬ B.Adj e.1 e.2 := by
      refine union_subset (fun e he => ?_) (fun e he => ?_)
      · obtain ⟨hm, hn⟩ := mem_filter.mp he; obtain ⟨hp, hl⟩ := mem_product.mp hm
        exact mem_filter.mpr ⟨mem_product.mpr ⟨erase_subset _ _ hp, hl⟩, hn⟩
      · obtain ⟨l, hl, rfl⟩ := mem_image.mp he
        exact mem_filter.mpr ⟨mem_product.mpr ⟨hpstarP, (mem_filter.mp hl).1⟩, (mem_filter.mp hl).2⟩
    have hle := card_le_card hsub
    rw [card_union_of_disjoint hdisj, card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)] at hle; omega
  have hPnew_B4 : ∀ p ∈ Pnew, 4 ≤ (L.filter (B.Adj p)).card := fun p hp => by
    rcases mem_insert.mp hp with rfl | hp'
    · omega
    · have hmiss : (L.filter fun l => ¬ B.Adj p l).card ≤ 2 :=
        (card_le_card_of_injOn (fun l => (p, l))
          (fun l hl => mem_coe.mpr (mem_filter.mpr ⟨mem_product.mpr ⟨hp', (mem_filter.mp (mem_coe.mp hl)).1⟩, (mem_filter.mp (mem_coe.mp hl)).2⟩))
          (fun _ _ _ _ hEq => (Prod.mk.inj hEq).2)).trans hP'missB2
      have := Finset.card_filter_add_card_filter_not (s := L) (p := B.Adj p); omega
  have hL_BPnew3 : ∀ l ∈ L, 3 ≤ (Pnew.filter (B.Adj l)).card := fun l hl => by
    have hsub : (P.filter (B.Adj l)).erase pstar ⊆ Pnew.filter (B.Adj l) := fun p hp =>
      mem_filter.mpr ⟨mem_insert_of_mem (mem_erase.mpr ⟨(mem_erase.mp hp).1, (mem_filter.mp (mem_erase.mp hp).2).1⟩),
        (mem_filter.mp (mem_erase.mp hp).2).2⟩
    have h1 := card_le_card hsub
    have h4 := hL_BP4 l hl
    by_cases hm : pstar ∈ P.filter (B.Adj l); rw [card_erase_of_mem hm] at h1; omega; rw [erase_eq_of_notMem hm] at h1; omega
  -- Red 10-paths on `Qnew × L` (row deg ≥ 4, label deg ≥ 3)!
  have hQ'missR1 := (weak_row_rest_miss1 (by omega : 3 ≤ L.card) hLmissR hqstarQ hqstar_weak).1
  have hQnew_R4 : ∀ q ∈ Qnew, 4 ≤ (L.filter (R.Adj q)).card := fun q hq => by
    rcases mem_insert.mp hq with rfl | hq'
    · exact hpstar_R4
    · have hmiss : (L.filter fun l => ¬ R.Adj q l).card ≤ 1 :=
        (card_le_card_of_injOn (fun l => (q, l))
          (fun l hl => mem_coe.mpr (mem_filter.mpr ⟨mem_product.mpr ⟨hq', (mem_filter.mp (mem_coe.mp hl)).1⟩, (mem_filter.mp (mem_coe.mp hl)).2⟩))
          (fun _ _ _ _ hEq => (Prod.mk.inj hEq).2)).trans hQ'missR1
      have := Finset.card_filter_add_card_filter_not (s := L) (p := R.Adj q); omega
  have hL_RQnew3 : ∀ l ∈ L, 3 ≤ (Qnew.filter (R.Adj l)).card := fun l hl => by
    have hmiss : ((Q.erase qstar).filter fun q => ¬ R.Adj q l).card ≤ 1 :=
      (card_le_card_of_injOn (fun q => (q, l))
        (fun q hq => mem_coe.mpr (mem_filter.mpr ⟨mem_product.mpr ⟨(mem_filter.mp (mem_coe.mp hq)).1, hl⟩, (mem_filter.mp (mem_coe.mp hq)).2⟩))
        (fun _ _ _ _ hEq => (Prod.mk.inj hEq).1)).trans hQ'missR1
    have htot := Finset.card_filter_add_card_filter_not (s := Q.erase qstar) (p := fun q => R.Adj q l)
    have h4 : (Q.erase qstar).card = 4 := by rw [card_erase_of_mem hqstarQ, hQ5]
    have hsub : ((Q.erase qstar).filter fun q => R.Adj q l) ⊆ Qnew.filter (R.Adj l) := fun q hq =>
      mem_filter.mpr ⟨mem_insert_of_mem (mem_filter.mp hq).1, (mem_filter.mp hq).2.symm⟩
    have := card_le_card hsub; omega
  -- Every `h ∈ H` loses `≤ 1` red + `≤ 1` blue into `L`, and every `l ∈ L` loses `≤ 1` red + `≤ 1` blue into `H`!
  refine green_c12_of_6x6_deg4 hcov hH6 hL6 hDHL ?_ ?_
  · intro h hh
    have hR1 : (L.filter (R.Adj h)).card ≤ 1 := by
      by_contra hgt
      obtain ⟨l1, hl1, l2, hl2, hl12⟩ := one_lt_card.mp (by omega : 1 < (L.filter (R.Adj h)).card)
      have hpath := bipPath5_of_deg_4_and_3 hQnew5 hL6 hQnew_R4 hL_RQnew3 (mem_filter.mp hl1).1 (mem_filter.mp hl2).1 hl12
      exact hnoR (bipPath5_with_apex_c12 (mem_filter.mp hl1).1 (mem_filter.mp hl2).1 hDQnewL
        (fun hmem => by
          rcases mem_insert.mp hmem with rfl | hmem'
          · exact Finset.disjoint_left.mp hDPH hpstarP hh
          · exact Finset.disjoint_left.mp hDQH (erase_subset _ _ hmem') hh)
        (Finset.disjoint_left.mp hDHL hh) hpath (mem_filter.mp hl1).2 (mem_filter.mp hl2).2)
    have hB1 : (L.filter (B.Adj h)).card ≤ 1 := by
      by_contra hgt
      obtain ⟨l1, hl1, l2, hl2, hl12⟩ := one_lt_card.mp (by omega : 1 < (L.filter (B.Adj h)).card)
      have hpath := bipPath5_of_deg_4_and_3 hPnew5 hL6 hPnew_B4 hL_BPnew3 (mem_filter.mp hl1).1 (mem_filter.mp hl2).1 hl12
      exact hnoB (bipPath5_with_apex_c12 (mem_filter.mp hl1).1 (mem_filter.mp hl2).1 hDPnewL
        (fun hmem => by
          rcases mem_insert.mp hmem with rfl | hmem'
          · exact Finset.disjoint_left.mp hDQH hqstarQ hh
          · exact Finset.disjoint_left.mp hDPH (erase_subset _ _ hmem') hh)
        (Finset.disjoint_left.mp hDHL hh) hpath (mem_filter.mp hl1).2 (mem_filter.mp hl2).2)
    have hsub : L.filter (fun l => R.Adj h l ∨ B.Adj h l) ⊆ L.filter (R.Adj h) ∪ L.filter (B.Adj h) := by
      intro l hl; rcases (mem_filter.mp hl).2 with hR | hB
      · exact mem_union_left _ (mem_filter.mpr ⟨(mem_filter.mp hl).1, hR⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨(mem_filter.mp hl).1, hB⟩)
    exact (card_le_card hsub).trans ((card_union_le _ _).trans (by omega))
  · intro l hl
    have hR1 : (H.filter (R.Adj l)).card ≤ 1 :=
      reg_outside_deg_le_1 hP5 (by omega) hDPH hregR_H hnoR (Finset.disjoint_right.mp hDPL hl) (Finset.disjoint_right.mp hDHL hl)
    have hB1 : (H.filter (B.Adj l)).card ≤ 1 :=
      reg_outside_deg_le_1 hQ5 (by omega) hDQH hregB_H hnoB (Finset.disjoint_right.mp hDQL hl) (Finset.disjoint_right.mp hDHL hl)
    have hsub : H.filter (fun h => R.Adj h l ∨ B.Adj h l) ⊆ H.filter (R.Adj l) ∪ H.filter (B.Adj l) := by
      intro h hh; rcases (mem_filter.mp hh).2 with hR | hB
      · exact mem_union_left _ (mem_filter.mpr ⟨(mem_filter.mp hh).1, hR.symm⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨(mem_filter.mp hh).1, hB.symm⟩)
    exact (card_le_card hsub).trans ((card_union_le _ _).trans (by omega))

/-- **Case 4.2 (`h = 6, ℓ = 6`, §7.4.2, line 1903):** settles `H.card = 6 ∧ L.card = 6`. -/
private lemma case_h6_l6 {R B G : SimpleGraph V}
    (hcov : ∀ u v : V, u ≠ v → R.Adj u v ∨ B.Adj u v ∨ G.Adj u v)
    (hRB : Disjoint R B) {A P Q H L : Finset V} {x w : V}
    (hxA : x ∉ A) (hwA : w ∉ A) (hxw : x ≠ w)
    (hP5 : P.card = 5) (hQ5 : Q.card = 5) (hH6 : H.card = 6) (hL6 : L.card = 6)
    (hDPQ : Disjoint P Q) (hPQ : P ∪ Q = insert x (insert w A))
    (hDPH : Disjoint P H) (hDPL : Disjoint P L)
    (hDQH : Disjoint Q H) (hDQL : Disjoint Q L) (hDHL : Disjoint H L)
    (hcrossP_L : ∀ p ∈ P, ∀ l ∈ L, R.Adj p l ∨ B.Adj p l)
    (hcrossQ_L : ∀ q ∈ Q, ∀ l ∈ L, R.Adj q l ∨ B.Adj q l)
    (hxwA : ∀ a ∈ A, (R.Adj x a ∨ B.Adj x a) ∧ (R.Adj w a ∨ B.Adj w a))
    (hnoR : ¬ (cycleGraph 12 ⊑ R)) (hnoB : ¬ (cycleGraph 12 ⊑ B))
    (hregR_H : RegRect R P H) (hregB_H : RegRect B Q H)
    (hLr1 : ∀ l ∈ L, (P.filter (R.Adj l)).card ≤ 1)
    (hLb1 : ∀ l ∈ L, (Q.filter (B.Adj l)).card ≤ 1) :
    cycleGraph 12 ⊑ G := by
  by_cases hweakQ : ∃ qstar ∈ Q, (L.filter (R.Adj qstar)).card ≤ 1
  · obtain ⟨qstar, hqstar, hweak⟩ := hweakQ
    exact case_h6_l6_weak_Q hcov hRB hP5 hQ5 hH6 hL6 hDPQ hDPH hDPL hDQH hDQL hDHL
      hcrossP_L hcrossQ_L hnoR hnoB hregR_H hregB_H hLr1 hLb1 hqstar hweak
  · by_cases hweakP : ∃ pstar ∈ P, (L.filter (B.Adj pstar)).card ≤ 1
    · obtain ⟨pstar, hpstar, hweak⟩ := hweakP
      exact case_h6_l6_weak_Q (fun u v h => by rcases hcov u v h with h1 | h2 | h3; exact Or.inr (Or.inl h1); exact Or.inl h2; exact Or.inr (Or.inr h3))
        hRB.symm hQ5 hP5 hH6 hL6 hDPQ.symm hDQH hDQL hDPH hDPL hDHL
        (fun q hq l hl => (hcrossQ_L q hq l hl).symm) (fun p hp l hl => (hcrossP_L p hp l hl).symm)
        hnoB hnoR hregB_H hregR_H hLb1 hLr1 hpstar hweak
    · push Not at hweakQ hweakP
      have hHL := (no_weak_row_HL_green hRB hxA hwA hxw hP5 hQ5 (by omega) hDPQ hPQ
        hDPH hDPL hDQH hDQL hDHL hcrossP_L hcrossQ_L hxwA hnoR hnoB
        (Or.inl ⟨by omega, hregR_H⟩) (Or.inl ⟨by omega, hregB_H⟩) hLr1 hLb1
        (fun p hp => by have := hweakP p hp; omega) (fun q hq => by have := hweakQ q hq; omega)).2.2
      refine green_c12_of_6x6_le4 hcov hH6 hL6 hDHL ?_
      have h0 : ((H ×ˢ L).filter fun p : V × V => R.Adj p.1 p.2 ∨ B.Adj p.1 p.2).card = 0 := by
        rw [card_eq_zero, filter_eq_empty_iff]
        intro ⟨h, l⟩ hm hRB'; obtain ⟨hh, hl⟩ := mem_product.mp hm
        rcases hRB' with hR | hB; exact (hHL h hh l hl).1 hR; exact (hHL h hh l hl).2 hB
      omega

/-- Audited §7.6 helper: given a blue link `hstar - lstar`, no internal blue edge exists
    inside `Q.erase q` or inside `P`. -/
private lemma weak76_no_internal_blue_link {B : SimpleGraph V}
    {P Q H L : Finset V} {q hstar lstar : V}
    (hP5 : P.card = 5) (hQ5 : Q.card = 5) (hH6 : H.card = 6) (hL5 : L.card = 5)
    (hDPQ : Disjoint P Q) (hDPH : Disjoint P H) (hDPL : Disjoint P L)
    (hDQH : Disjoint Q H) (hDQL : Disjoint Q L) (hDHL : Disjoint H L)
    (hqQ : q ∈ Q) (hhstar : hstar ∈ H) (hlstar : lstar ∈ L) (hBhl : B.Adj hstar lstar)
    (hregB_H : RegRect B Q H) (hPL_fullB : ∀ p ∈ P, ∀ l ∈ L, B.Adj p l)
    (hq_L4 : 4 ≤ (L.filter (B.Adj q)).card)
    (hnoB : ¬ (cycleGraph 12 ⊑ B)) :
    (∀ d ∈ Q.erase q, ∀ e ∈ Q.erase q, ¬ B.Adj d e) ∧
    (∀ d ∈ P, ∀ e ∈ P, ¬ B.Adj d e) := by
  set Q' := Q.erase q
  have hQ'4 : Q'.card = 4 := by rw [card_erase_of_mem hqQ, hQ5]
  have hPQ : ∀ a ∈ P, ∀ b ∈ Q, a ≠ b := fun a ha b hb h => Finset.disjoint_left.mp hDPQ ha (h ▸ hb)
  have hPH : ∀ a ∈ P, ∀ b ∈ H, a ≠ b := fun a ha b hb h => Finset.disjoint_left.mp hDPH ha (h ▸ hb)
  have hPL : ∀ a ∈ P, ∀ b ∈ L, a ≠ b := fun a ha b hb h => Finset.disjoint_left.mp hDPL ha (h ▸ hb)
  have hQH : ∀ a ∈ Q, ∀ b ∈ H, a ≠ b := fun a ha b hb h => Finset.disjoint_left.mp hDQH ha (h ▸ hb)
  have hQL : ∀ a ∈ Q, ∀ b ∈ L, a ≠ b := fun a ha b hb h => Finset.disjoint_left.mp hDQL ha (h ▸ hb)
  have hHL : ∀ a ∈ H, ∀ b ∈ L, a ≠ b := fun a ha b hb h => Finset.disjoint_left.mp hDHL ha (h ▸ hb)
  have hgapH : ∀ a ∈ Q, ∀ b ∈ Q, 3 ≤ ((H.erase hstar).filter fun h => B.Adj a h ∧ B.Adj b h).card := fun a ha b hb => by
    have htot := Finset.card_filter_add_card_filter_not (s := H.erase hstar) (p := fun h => B.Adj a h ∧ B.Adj b h)
    have hsub : (H.erase hstar).filter (fun h => ¬ (B.Adj a h ∧ B.Adj b h)) ⊆
        H.filter (fun h => ¬ B.Adj a h) ∪ H.filter (fun h => ¬ B.Adj b h) := by
      intro h hh; obtain ⟨hh', hn⟩ := mem_filter.mp hh; have hhH := erase_subset _ _ hh'
      by_cases hA : B.Adj a h; exact mem_union_right _ (mem_filter.mpr ⟨hhH, fun hB => hn ⟨hA, hB⟩⟩)
      exact mem_union_left _ (mem_filter.mpr ⟨hhH, hA⟩)
    have := (card_le_card hsub).trans (card_union_le _ _)
    have := card_erase_of_mem hhstar; have := hregB_H.1 a ha; have := hregB_H.1 b hb; omega
  have hL_j' : ∃ j' ∈ L.erase lstar, B.Adj q j' := by
    have hpos : 0 < ((L.filter (B.Adj q)).erase lstar).card := by
      by_cases hm : lstar ∈ L.filter (B.Adj q); rw [card_erase_of_mem hm]; omega; rw [erase_eq_of_notMem hm]; omega
    obtain ⟨j', hj'⟩ := card_pos.mp hpos
    exact ⟨j', mem_erase.mpr ⟨(mem_erase.mp hj').1, (mem_filter.mp (mem_erase.mp hj').2).1⟩, (mem_filter.mp (mem_erase.mp hj').2).2⟩
  constructor
  · -- Part 1: no internal blue edge `d - e` inside `Q'`.
    intro d hd e he hBde
    have hde : d ≠ e := hBde.ne
    have hdQ : d ∈ Q := erase_subset _ _ hd; have hdq : d ≠ q := (mem_erase.mp hd).1
    have heQ : e ∈ Q := erase_subset _ _ he; have heq : e ≠ q := (mem_erase.mp he).1
    -- Pick the `L`-side 5-path `lstar - a' - i' - d' - j' - q`!
    obtain ⟨j', hj'L', hBqj'⟩ := hL_j'
    have hj'L := erase_subset _ _ hj'L'; have hj's := (mem_erase.mp hj'L').1
    obtain ⟨i', hi'⟩ := card_pos.mp (by rw [card_erase_of_mem hj'L', card_erase_of_mem hlstar, hL5]; omega : 0 < ((L.erase lstar).erase j').card)
    have hi'j' := (mem_erase.mp hi').1; have hi's := (mem_erase.mp (erase_subset _ _ hi')).1
    have hi'L := erase_subset _ _ (erase_subset _ _ hi')
    obtain ⟨a', ha'P, d', hd'P, ha'd'⟩ := one_lt_card.mp (by omega : 1 < P.card)
    by_cases ha_ex : ∃ a ∈ (Q'.erase d).erase e, B.Adj hstar a
    · obtain ⟨a, ha', hBha⟩ := ha_ex
      have hae := (mem_erase.mp ha').1; have had := (mem_erase.mp (erase_subset _ _ ha')).1
      have haQ' := erase_subset _ _ (erase_subset _ _ ha'); have haQ := erase_subset _ _ haQ'; have haq := (mem_erase.mp haQ').1
      obtain ⟨i, hi⟩ := card_pos.mp (by have := hgapH a haQ d hdQ; omega : 0 < ((H.erase hstar).filter fun h => B.Adj a h ∧ B.Adj d h).card)
      obtain ⟨j, hj⟩ := card_pos.mp (by
        have h := hgapH e heQ q hqQ
        have h1 : ((H.erase hstar).filter fun h => B.Adj e h ∧ B.Adj q h).card - 1 ≤
            (((H.erase hstar).filter fun h => B.Adj e h ∧ B.Adj q h).erase i).card := by
          by_cases hm : i ∈ (H.erase hstar).filter fun h => B.Adj e h ∧ B.Adj q h; rw [card_erase_of_mem hm]; rw [erase_eq_of_notMem hm]; omega
        omega : 0 < (((H.erase hstar).filter fun h => B.Adj e h ∧ B.Adj q h).erase i).card)
      have hiH := erase_subset _ _ (mem_filter.mp hi).1; have his := (mem_erase.mp (mem_filter.mp hi).1).1
      have hji := (mem_erase.mp hj).1; have hj'm := mem_filter.mp (mem_erase.mp hj).2
      have hjH := erase_subset _ _ hj'm.1; have hjs := (mem_erase.mp hj'm.1).1
      apply hnoB
      refine cycle12_of_12 hstar a i d e j q j' d' i' a' lstar ?_
        hBha (mem_filter.mp hi).2.1 (mem_filter.mp hi).2.2.symm hBde hj'm.2.1 hj'm.2.2.symm
        hBqj' (hPL_fullB d' hd'P j' hj'L).symm (hPL_fullB d' hd'P i' hi'L)
        (hPL_fullB a' ha'P i' hi'L).symm (hPL_fullB a' ha'P lstar hlstar) hBhl.symm
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
      exact ⟨⟨(hQH a haQ hstar hhstar).symm, his.symm, (hQH d hdQ hstar hhstar).symm, (hQH e heQ hstar hhstar).symm,
          hjs.symm, (hQH q hqQ hstar hhstar).symm, hHL hstar hhstar j' hj'L, (hPH d' hd'P hstar hhstar).symm,
          hHL hstar hhstar i' hi'L, (hPH a' ha'P hstar hhstar).symm, hHL hstar hhstar lstar hlstar⟩,
        ⟨hQH a haQ i hiH, had, hae, hQH a haQ j hjH, haq, hQL a haQ j' hj'L, (hPQ d' hd'P a haQ).symm,
          hQL a haQ i' hi'L, (hPQ a' ha'P a haQ).symm, hQL a haQ lstar hlstar⟩,
        ⟨(hQH d hdQ i hiH).symm, (hQH e heQ i hiH).symm, hji.symm, (hQH q hqQ i hiH).symm, hHL i hiH j' hj'L,
          (hPH d' hd'P i hiH).symm, hHL i hiH i' hi'L, (hPH a' ha'P i hiH).symm, hHL i hiH lstar hlstar⟩,
        ⟨hde, hQH d hdQ j hjH, hdq, hQL d hdQ j' hj'L, (hPQ d' hd'P d hdQ).symm, hQL d hdQ i' hi'L, (hPQ a' ha'P d hdQ).symm, hQL d hdQ lstar hlstar⟩,
        ⟨hQH e heQ j hjH, heq, hQL e heQ j' hj'L, (hPQ d' hd'P e heQ).symm, hQL e heQ i' hi'L, (hPQ a' ha'P e heQ).symm, hQL e heQ lstar hlstar⟩,
        ⟨(hQH q hqQ j hjH).symm, hHL j hjH j' hj'L, (hPH d' hd'P j hjH).symm, hHL j hjH i' hi'L, (hPH a' ha'P j hjH).symm, hHL j hjH lstar hlstar⟩,
        ⟨hQL q hqQ j' hj'L, (hPQ d' hd'P q hqQ).symm, hQL q hqQ i' hi'L, (hPQ a' ha'P q hqQ).symm, hQL q hqQ lstar hlstar⟩,
        ⟨(hPL d' hd'P j' hj'L).symm, hi'j'.symm, (hPL a' ha'P j' hj'L).symm, hj's⟩,
        ⟨hPL d' hd'P i' hi'L, ha'd'.symm, hPL d' hd'P lstar hlstar⟩,
        ⟨(hPL a' ha'P i' hi'L).symm, hi's⟩,
        hPL a' ha'P lstar hlstar⟩
    · -- Orient `(d, e)` so `hstar` sees the first vertex!
      push Not at ha_ex
      have hsee : B.Adj hstar d ∨ B.Adj hstar e := by
        by_contra hnot; push Not at hnot
        have hsub : Q.filter (fun r => B.Adj r hstar) ⊆ {q} := by
          intro r hr; obtain ⟨hrQ, hBr⟩ := mem_filter.mp hr; rw [mem_singleton]; by_contra hrq
          by_cases hrd : r = d; exact hnot.1 (hrd ▸ hBr.symm)
          by_cases hre : r = e; exact hnot.2 (hre ▸ hBr.symm)
          exact ha_ex r (mem_erase.mpr ⟨hre, mem_erase.mpr ⟨hrd, mem_erase.mpr ⟨hrq, hrQ⟩⟩⟩) hBr.symm
        have h1 := card_le_card hsub; rw [card_singleton] at h1; have := hregB_H.2 hstar hhstar; omega
      have horient : ∀ d0 e0 : V, d0 ∈ Q' → e0 ∈ Q' → d0 ≠ e0 → B.Adj hstar d0 → B.Adj d0 e0 → False := by
        intro d0 e0 hd0 he0 hd0e0 hBhd0 hBd0e0
        have hd0Q := erase_subset _ _ hd0; have hd0q := (mem_erase.mp hd0).1
        have he0Q := erase_subset _ _ he0; have he0q := (mem_erase.mp he0).1
        obtain ⟨a, ha'⟩ := card_pos.mp (by rw [card_erase_of_mem (mem_erase.mpr ⟨hd0e0.symm, he0⟩), card_erase_of_mem hd0, hQ'4]; omega : 0 < ((Q'.erase d0).erase e0).card)
        have hae0 := (mem_erase.mp ha').1; have had0 := (mem_erase.mp (erase_subset _ _ ha')).1
        have haQ' := erase_subset _ _ (erase_subset _ _ ha'); have haQ := erase_subset _ _ haQ'; have haq := (mem_erase.mp haQ').1
        obtain ⟨i, hi⟩ := card_pos.mp (by have := hgapH e0 he0Q a haQ; omega : 0 < ((H.erase hstar).filter fun h => B.Adj e0 h ∧ B.Adj a h).card)
        obtain ⟨j, hj⟩ := card_pos.mp (by
          have h := hgapH a haQ q hqQ
          have h1 : ((H.erase hstar).filter fun h => B.Adj a h ∧ B.Adj q h).card - 1 ≤
              (((H.erase hstar).filter fun h => B.Adj a h ∧ B.Adj q h).erase i).card := by
            by_cases hm : i ∈ (H.erase hstar).filter fun h => B.Adj a h ∧ B.Adj q h; rw [card_erase_of_mem hm]; rw [erase_eq_of_notMem hm]; omega
          omega : 0 < (((H.erase hstar).filter fun h => B.Adj a h ∧ B.Adj q h).erase i).card)
        have hiH := erase_subset _ _ (mem_filter.mp hi).1; have his := (mem_erase.mp (mem_filter.mp hi).1).1
        have hji := (mem_erase.mp hj).1; have hj'm := mem_filter.mp (mem_erase.mp hj).2
        have hjH := erase_subset _ _ hj'm.1; have hjs := (mem_erase.mp hj'm.1).1
        apply hnoB
        refine cycle12_of_12 hstar d0 e0 i a j q j' d' i' a' lstar ?_
          hBhd0 hBd0e0 (mem_filter.mp hi).2.1 (mem_filter.mp hi).2.2.symm hj'm.2.1 hj'm.2.2.symm
          hBqj' (hPL_fullB d' hd'P j' hj'L).symm (hPL_fullB d' hd'P i' hi'L)
          (hPL_fullB a' ha'P i' hi'L).symm (hPL_fullB a' ha'P lstar hlstar) hBhl.symm
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
        exact ⟨⟨(hQH d0 hd0Q hstar hhstar).symm, (hQH e0 he0Q hstar hhstar).symm, his.symm, (hQH a haQ hstar hhstar).symm,
            hjs.symm, (hQH q hqQ hstar hhstar).symm, hHL hstar hhstar j' hj'L, (hPH d' hd'P hstar hhstar).symm,
            hHL hstar hhstar i' hi'L, (hPH a' ha'P hstar hhstar).symm, hHL hstar hhstar lstar hlstar⟩,
          ⟨hd0e0, hQH d0 hd0Q i hiH, had0.symm, hQH d0 hd0Q j hjH, hd0q, hQL d0 hd0Q j' hj'L, (hPQ d' hd'P d0 hd0Q).symm,
            hQL d0 hd0Q i' hi'L, (hPQ a' ha'P d0 hd0Q).symm, hQL d0 hd0Q lstar hlstar⟩,
          ⟨hQH e0 he0Q i hiH, hae0.symm, hQH e0 he0Q j hjH, he0q, hQL e0 he0Q j' hj'L, (hPQ d' hd'P e0 he0Q).symm,
            hQL e0 he0Q i' hi'L, (hPQ a' ha'P e0 he0Q).symm, hQL e0 he0Q lstar hlstar⟩,
          ⟨(hQH a haQ i hiH).symm, hji.symm, (hQH q hqQ i hiH).symm, hHL i hiH j' hj'L,
            (hPH d' hd'P i hiH).symm, hHL i hiH i' hi'L, (hPH a' ha'P i hiH).symm, hHL i hiH lstar hlstar⟩,
          ⟨hQH a haQ j hjH, haq, hQL a haQ j' hj'L, (hPQ d' hd'P a haQ).symm, hQL a haQ i' hi'L, (hPQ a' ha'P a haQ).symm, hQL a haQ lstar hlstar⟩,
          ⟨(hQH q hqQ j hjH).symm, hHL j hjH j' hj'L, (hPH d' hd'P j hjH).symm, hHL j hjH i' hi'L, (hPH a' ha'P j hjH).symm, hHL j hjH lstar hlstar⟩,
          ⟨hQL q hqQ j' hj'L, (hPQ d' hd'P q hqQ).symm, hQL q hqQ i' hi'L, (hPQ a' ha'P q hqQ).symm, hQL q hqQ lstar hlstar⟩,
          ⟨(hPL d' hd'P j' hj'L).symm, hi'j'.symm, (hPL a' ha'P j' hj'L).symm, hj's⟩,
          ⟨hPL d' hd'P i' hi'L, ha'd'.symm, hPL d' hd'P lstar hlstar⟩,
          ⟨(hPL a' ha'P i' hi'L).symm, hi's⟩,
          hPL a' ha'P lstar hlstar⟩
      rcases hsee with h1 | h2
      · exact horient d e hd he hde h1 hBde
      · exact horient e d he hd hde.symm h2 hBde.symm
  · -- Part 2: no internal blue edge `d - e` inside `P`.
    intro d hdP e heP hBde
    have hde : d ≠ e := hBde.ne
    obtain ⟨a, ha'⟩ := card_pos.mp (by rw [card_erase_of_mem (mem_erase.mpr ⟨hde.symm, heP⟩), card_erase_of_mem hdP, hP5]; omega : 0 < ((P.erase d).erase e).card)
    have hae := (mem_erase.mp ha').1; have had := (mem_erase.mp (erase_subset _ _ ha')).1
    have haP := erase_subset _ _ (erase_subset _ _ ha')
    obtain ⟨j, hjL', hBqj⟩ := hL_j'
    have hjL := erase_subset _ _ hjL'; have hjs := (mem_erase.mp hjL').1
    obtain ⟨i, hi'⟩ := card_pos.mp (by rw [card_erase_of_mem hjL', card_erase_of_mem hlstar, hL5]; omega : 0 < ((L.erase lstar).erase j).card)
    have hij := (mem_erase.mp hi').1; have his := (mem_erase.mp (erase_subset _ _ hi')).1
    have hiL := erase_subset _ _ (erase_subset _ _ hi')
    -- On `Q' × H`: pick `a' ∈ Q'` seeing `hstar`, `d' ∈ Q'.erase a'`, and `i' ≠ j' ∈ H.erase hstar`!
    have ha'_ex : ∃ a' ∈ Q', B.Adj a' hstar := by
      have hpos : 0 < ((Q.filter fun r => B.Adj r hstar).erase q).card := by
        have h2 := hregB_H.2 hstar hhstar
        by_cases hm : q ∈ Q.filter fun r => B.Adj r hstar; rw [card_erase_of_mem hm]; omega; rw [erase_eq_of_notMem hm]; omega
      obtain ⟨a', ha'⟩ := card_pos.mp hpos
      exact ⟨a', mem_erase.mpr ⟨(mem_erase.mp ha').1, (mem_filter.mp (mem_erase.mp ha').2).1⟩, (mem_filter.mp (mem_erase.mp ha').2).2⟩
    obtain ⟨a', ha'Q', hBa'h⟩ := ha'_ex
    have ha'Q := erase_subset _ _ ha'Q'; have ha'q := (mem_erase.mp ha'Q').1
    obtain ⟨d', hd'⟩ := card_pos.mp (by rw [card_erase_of_mem ha'Q', hQ'4]; omega : 0 < (Q'.erase a').card)
    have hd'a' := (mem_erase.mp hd').1; have hd'Q' := erase_subset _ _ hd'
    have hd'Q := erase_subset _ _ hd'Q'; have hd'q := (mem_erase.mp hd'Q').1
    obtain ⟨i', hi'H⟩ := card_pos.mp (by have := hgapH a' ha'Q d' hd'Q; omega : 0 < ((H.erase hstar).filter fun h => B.Adj a' h ∧ B.Adj d' h).card)
    obtain ⟨j', hj'H⟩ := card_pos.mp (by
      have h := hgapH d' hd'Q q hqQ
      have h1 : ((H.erase hstar).filter fun h => B.Adj d' h ∧ B.Adj q h).card - 1 ≤
          (((H.erase hstar).filter fun h => B.Adj d' h ∧ B.Adj q h).erase i').card := by
        by_cases hm : i' ∈ (H.erase hstar).filter fun h => B.Adj d' h ∧ B.Adj q h; rw [card_erase_of_mem hm]; rw [erase_eq_of_notMem hm]; omega
      omega : 0 < (((H.erase hstar).filter fun h => B.Adj d' h ∧ B.Adj q h).erase i').card)
    have hi'm := mem_filter.mp hi'H; have hi'inH := erase_subset _ _ hi'm.1; have hi's := (mem_erase.mp hi'm.1).1
    have hj'i' := (mem_erase.mp hj'H).1; have hj'm := mem_filter.mp (mem_erase.mp hj'H).2
    have hj'inH := erase_subset _ _ hj'm.1; have hj's := (mem_erase.mp hj'm.1).1
    apply hnoB
    refine cycle12_of_12 lstar a i d e j q j' d' i' a' hstar ?_
      (hPL_fullB a haP lstar hlstar).symm (hPL_fullB a haP i hiL) (hPL_fullB d hdP i hiL).symm
      hBde (hPL_fullB e heP j hjL) hBqj.symm hj'm.2.2 hj'm.2.1.symm hi'm.2.2 hi'm.2.1.symm hBa'h hBhl
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
    exact ⟨⟨(hPL a haP lstar hlstar).symm, his.symm, (hPL d hdP lstar hlstar).symm, (hPL e heP lstar hlstar).symm,
        hjs.symm, (hQL q hqQ lstar hlstar).symm, (hHL j' hj'inH lstar hlstar).symm, (hQL d' hd'Q lstar hlstar).symm,
        (hHL i' hi'inH lstar hlstar).symm, (hQL a' ha'Q lstar hlstar).symm, (hHL hstar hhstar lstar hlstar).symm⟩,
      ⟨hPL a haP i hiL, had, hae, hPL a haP j hjL, hPQ a haP q hqQ, hPH a haP j' hj'inH, hPQ a haP d' hd'Q,
        hPH a haP i' hi'inH, hPQ a haP a' ha'Q, hPH a haP hstar hhstar⟩,
      ⟨(hPL d hdP i hiL).symm, (hPL e heP i hiL).symm, hij, (hQL q hqQ i hiL).symm, (hHL j' hj'inH i hiL).symm,
        (hQL d' hd'Q i hiL).symm, (hHL i' hi'inH i hiL).symm, (hQL a' ha'Q i hiL).symm, (hHL hstar hhstar i hiL).symm⟩,
      ⟨hde, hPL d hdP j hjL, hPQ d hdP q hqQ, hPH d hdP j' hj'inH, hPQ d hdP d' hd'Q, hPH d hdP i' hi'inH, hPQ d hdP a' ha'Q, hPH d hdP hstar hhstar⟩,
      ⟨hPL e heP j hjL, hPQ e heP q hqQ, hPH e heP j' hj'inH, hPQ e heP d' hd'Q, hPH e heP i' hi'inH, hPQ e heP a' ha'Q, hPH e heP hstar hhstar⟩,
      ⟨(hQL q hqQ j hjL).symm, (hHL j' hj'inH j hjL).symm, (hQL d' hd'Q j hjL).symm, (hHL i' hi'inH j hjL).symm,
        (hQL a' ha'Q j hjL).symm, (hHL hstar hhstar j hjL).symm⟩,
      ⟨hQH q hqQ j' hj'inH, hd'q.symm, hQH q hqQ i' hi'inH, ha'q.symm, hQH q hqQ hstar hhstar⟩,
      ⟨(hQH d' hd'Q j' hj'inH).symm, hj'i', (hQH a' ha'Q j' hj'inH).symm, hj's⟩,
      ⟨hQH d' hd'Q i' hi'inH, hd'a', hQH d' hd'Q hstar hhstar⟩,
      ⟨(hQH a' ha'Q i' hi'inH).symm, hi's⟩,
      hQH a' ha'Q hstar hhstar⟩

/-- Audited §7.6 symmetric helper: given a red link `t1 - t2` between two disjoint sides
    `(G1, T1)` and `(G2, T2)` sharing common terminal `u`, NO internal red edge exists inside `G1`! -/
private lemma weak76_no_internal_red_side {R : SimpleGraph V}
    {G1 G2 T1 T2 : Finset V} {u t1 t2 : V}
    (hG2_4 : 4 ≤ G2.card)
    (hDG12 : Disjoint G1 G2) (hDG1T1 : Disjoint G1 T1) (hDG1T2 : Disjoint G1 T2)
    (hDG2T1 : Disjoint G2 T1) (hDG2T2 : Disjoint G2 T2) (hDT12 : Disjoint T1 T2)
    (huG1 : u ∉ G1) (huG2 : u ∉ G2) (huT1 : u ∉ T1) (huT2 : u ∉ T2)
    (ht1 : t1 ∈ T1) (ht2 : t2 ∈ T2) (hRt12 : R.Adj t1 t2)
    (ht1_G1 : 2 ≤ (G1.filter (R.Adj t1)).card) (hu_G1 : 2 ≤ (G1.filter (R.Adj u)).card)
    (ht2_G2 : 2 ≤ (G2.filter (R.Adj t2)).card) (hu_G2 : 2 ≤ (G2.filter (R.Adj u)).card)
    (hgap1 : ∀ a ∈ G1, ∀ b ∈ G1, 3 ≤ ((T1.erase t1).filter fun i => R.Adj a i ∧ R.Adj b i).card)
    (hgap2 : ∀ a ∈ G2, ∀ b ∈ G2, 3 ≤ ((T2.erase t2).filter fun i => R.Adj a i ∧ R.Adj b i).card)
    (hnoR : ¬ (cycleGraph 12 ⊑ R)) :
    ∀ d ∈ G1, ∀ e ∈ G1, ¬ R.Adj d e := by
  have h12 : ∀ a ∈ G1, ∀ b ∈ G2, a ≠ b := fun a ha b hb h => Finset.disjoint_left.mp hDG12 ha (h ▸ hb)
  have h1T1 : ∀ a ∈ G1, ∀ b ∈ T1, a ≠ b := fun a ha b hb h => Finset.disjoint_left.mp hDG1T1 ha (h ▸ hb)
  have h1T2 : ∀ a ∈ G1, ∀ b ∈ T2, a ≠ b := fun a ha b hb h => Finset.disjoint_left.mp hDG1T2 ha (h ▸ hb)
  have h2T1 : ∀ a ∈ G2, ∀ b ∈ T1, a ≠ b := fun a ha b hb h => Finset.disjoint_left.mp hDG2T1 ha (h ▸ hb)
  have h2T2 : ∀ a ∈ G2, ∀ b ∈ T2, a ≠ b := fun a ha b hb h => Finset.disjoint_left.mp hDG2T2 ha (h ▸ hb)
  have hT12 : ∀ a ∈ T1, ∀ b ∈ T2, a ≠ b := fun a ha b hb h => Finset.disjoint_left.mp hDT12 ha (h ▸ hb)
  have hu1 : ∀ a ∈ G1, a ≠ u := fun a ha h => huG1 (h ▸ ha)
  have hu2 : ∀ a ∈ G2, a ≠ u := fun a ha h => huG2 (h ▸ ha)
  have huT1' : ∀ a ∈ T1, a ≠ u := fun a ha h => huT1 (h ▸ ha)
  have huT2' : ∀ a ∈ T2, a ≠ u := fun a ha h => huT2 (h ▸ ha)
  -- Pick distinct `r0, r3 ∈ G2` with `R.Adj t2 r0`, `R.Adj u r3`, and two further distinct `r1, r2 ∈ (G2.erase r0).erase r3`!
  obtain ⟨r0, hr0⟩ := card_pos.mp (by omega : 0 < (G2.filter (R.Adj t2)).card)
  have hr0G2 := (mem_filter.mp hr0).1; have hRt2r0 := (mem_filter.mp hr0).2
  have hr3_pos : 0 < ((G2.filter (R.Adj u)).erase r0).card := by
    by_cases hm : r0 ∈ G2.filter (R.Adj u); rw [card_erase_of_mem hm]; omega; rw [erase_eq_of_notMem hm]; omega
  obtain ⟨r3, hr3⟩ := card_pos.mp hr3_pos
  have hr30 := (mem_erase.mp hr3).1; have hr3G2 := (mem_filter.mp (mem_erase.mp hr3).2).1
  have hRur3 := (mem_filter.mp (mem_erase.mp hr3).2).2
  obtain ⟨r1, hr1', r2, hr2', hr12⟩ := one_lt_card.mp
    (by rw [card_erase_of_mem (mem_erase.mpr ⟨hr30, hr3G2⟩), card_erase_of_mem hr0G2]; omega : 1 < ((G2.erase r0).erase r3).card)
  have hr13 := (mem_erase.mp hr1').1; have hr10 := (mem_erase.mp (erase_subset _ _ hr1')).1; have hr1G2 := erase_subset _ _ (erase_subset _ _ hr1')
  have hr23 := (mem_erase.mp hr2').1; have hr20 := (mem_erase.mp (erase_subset _ _ hr2')).1; have hr2G2 := erase_subset _ _ (erase_subset _ _ hr2')
  -- Helper: given a 5-path `t1 - v1 - v2 - v3 - v4 - u` inside `G1 ∪ T1`, close with 6-return on `G2 × T2`!
  have hclose6 : ∀ (a1 b1 c1 : V) (i1 : V),
      a1 ∈ G1 → b1 ∈ G1 → c1 ∈ G1 → a1 ≠ b1 → a1 ≠ c1 → b1 ≠ c1 →
      i1 ∈ T1.erase t1 →
      ((R.Adj t1 a1 ∧ R.Adj a1 b1 ∧ R.Adj b1 i1 ∧ R.Adj i1 c1 ∧ R.Adj c1 u) ∨
       (R.Adj t1 a1 ∧ R.Adj a1 i1 ∧ R.Adj i1 b1 ∧ R.Adj b1 c1 ∧ R.Adj c1 u)) → False := by
    intro a1 b1 c1 i1 ha1 hb1 hc1 hab hac hbc hi1 hpath5
    have hi1T1 := erase_subset _ _ hi1; have hi1t := (mem_erase.mp hi1).1
    obtain ⟨j1, hj1⟩ := card_pos.mp (by have := hgap2 r0 hr0G2 r1 hr1G2; omega : 0 < ((T2.erase t2).filter fun i => R.Adj r0 i ∧ R.Adj r1 i).card)
    obtain ⟨j2, hj2⟩ := card_pos.mp (by
      have h := hgap2 r1 hr1G2 r3 hr3G2
      have h1 : ((T2.erase t2).filter fun i => R.Adj r1 i ∧ R.Adj r3 i).card - 1 ≤
          (((T2.erase t2).filter fun i => R.Adj r1 i ∧ R.Adj r3 i).erase j1).card := by
        by_cases hm : j1 ∈ (T2.erase t2).filter fun i => R.Adj r1 i ∧ R.Adj r3 i; rw [card_erase_of_mem hm]; rw [erase_eq_of_notMem hm]; omega
      omega : 0 < (((T2.erase t2).filter fun i => R.Adj r1 i ∧ R.Adj r3 i).erase j1).card)
    have hj1m := mem_filter.mp hj1; have hj1T2 := erase_subset _ _ hj1m.1; have hj1t := (mem_erase.mp hj1m.1).1
    have hj21 := (mem_erase.mp hj2).1; have hj2m := mem_filter.mp (mem_erase.mp hj2).2
    have hj2T2 := erase_subset _ _ hj2m.1; have hj2t := (mem_erase.mp hj2m.1).1
    rcases hpath5 with ⟨e0, e1, e2, e3, e4⟩ | ⟨e0, e1, e2, e3, e4⟩
    · apply hnoR
      refine cycle12_of_12 t1 a1 b1 i1 c1 u r3 j2 r1 j1 r0 t2 ?_
        e0 e1 e2 e3 e4 hRur3 hj2m.2.2 hj2m.2.1.symm hj1m.2.2 hj1m.2.1.symm hRt2r0.symm hRt12.symm
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
      exact ⟨⟨(h1T1 a1 ha1 t1 ht1).symm, (h1T1 b1 hb1 t1 ht1).symm, hi1t.symm, (h1T1 c1 hc1 t1 ht1).symm, huT1' t1 ht1,
          (h2T1 r3 hr3G2 t1 ht1).symm, hT12 t1 ht1 j2 hj2T2, (h2T1 r1 hr1G2 t1 ht1).symm, hT12 t1 ht1 j1 hj1T2,
          (h2T1 r0 hr0G2 t1 ht1).symm, hT12 t1 ht1 t2 ht2⟩,
        ⟨hab, h1T1 a1 ha1 i1 hi1T1, hac, hu1 a1 ha1, h12 a1 ha1 r3 hr3G2, h1T2 a1 ha1 j2 hj2T2,
          h12 a1 ha1 r1 hr1G2, h1T2 a1 ha1 j1 hj1T2, h12 a1 ha1 r0 hr0G2, h1T2 a1 ha1 t2 ht2⟩,
        ⟨h1T1 b1 hb1 i1 hi1T1, hbc, hu1 b1 hb1, h12 b1 hb1 r3 hr3G2, h1T2 b1 hb1 j2 hj2T2,
          h12 b1 hb1 r1 hr1G2, h1T2 b1 hb1 j1 hj1T2, h12 b1 hb1 r0 hr0G2, h1T2 b1 hb1 t2 ht2⟩,
        ⟨(h1T1 c1 hc1 i1 hi1T1).symm, huT1' i1 hi1T1, (h2T1 r3 hr3G2 i1 hi1T1).symm, hT12 i1 hi1T1 j2 hj2T2,
          (h2T1 r1 hr1G2 i1 hi1T1).symm, hT12 i1 hi1T1 j1 hj1T2, (h2T1 r0 hr0G2 i1 hi1T1).symm, hT12 i1 hi1T1 t2 ht2⟩,
        ⟨hu1 c1 hc1, h12 c1 hc1 r3 hr3G2, h1T2 c1 hc1 j2 hj2T2, h12 c1 hc1 r1 hr1G2, h1T2 c1 hc1 j1 hj1T2, h12 c1 hc1 r0 hr0G2, h1T2 c1 hc1 t2 ht2⟩,
        ⟨(hu2 r3 hr3G2).symm, (huT2' j2 hj2T2).symm, (hu2 r1 hr1G2).symm, (huT2' j1 hj1T2).symm, (hu2 r0 hr0G2).symm, (huT2' t2 ht2).symm⟩,
        ⟨h2T2 r3 hr3G2 j2 hj2T2, hr13.symm, h2T2 r3 hr3G2 j1 hj1T2, hr30, h2T2 r3 hr3G2 t2 ht2⟩,
        ⟨(h2T2 r1 hr1G2 j2 hj2T2).symm, hj21, (h2T2 r0 hr0G2 j2 hj2T2).symm, hj2t⟩,
        ⟨h2T2 r1 hr1G2 j1 hj1T2, hr10, h2T2 r1 hr1G2 t2 ht2⟩,
        ⟨(h2T2 r0 hr0G2 j1 hj1T2).symm, hj1t⟩,
        h2T2 r0 hr0G2 t2 ht2⟩
    · apply hnoR
      refine cycle12_of_12 t1 a1 i1 b1 c1 u r3 j2 r1 j1 r0 t2 ?_
        e0 e1 e2 e3 e4 hRur3 hj2m.2.2 hj2m.2.1.symm hj1m.2.2 hj1m.2.1.symm hRt2r0.symm hRt12.symm
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
      exact ⟨⟨(h1T1 a1 ha1 t1 ht1).symm, hi1t.symm, (h1T1 b1 hb1 t1 ht1).symm, (h1T1 c1 hc1 t1 ht1).symm, huT1' t1 ht1,
          (h2T1 r3 hr3G2 t1 ht1).symm, hT12 t1 ht1 j2 hj2T2, (h2T1 r1 hr1G2 t1 ht1).symm, hT12 t1 ht1 j1 hj1T2,
          (h2T1 r0 hr0G2 t1 ht1).symm, hT12 t1 ht1 t2 ht2⟩,
        ⟨h1T1 a1 ha1 i1 hi1T1, hab, hac, hu1 a1 ha1, h12 a1 ha1 r3 hr3G2, h1T2 a1 ha1 j2 hj2T2,
          h12 a1 ha1 r1 hr1G2, h1T2 a1 ha1 j1 hj1T2, h12 a1 ha1 r0 hr0G2, h1T2 a1 ha1 t2 ht2⟩,
        ⟨(h1T1 b1 hb1 i1 hi1T1).symm, (h1T1 c1 hc1 i1 hi1T1).symm, huT1' i1 hi1T1, (h2T1 r3 hr3G2 i1 hi1T1).symm, hT12 i1 hi1T1 j2 hj2T2,
          (h2T1 r1 hr1G2 i1 hi1T1).symm, hT12 i1 hi1T1 j1 hj1T2, (h2T1 r0 hr0G2 i1 hi1T1).symm, hT12 i1 hi1T1 t2 ht2⟩,
        ⟨hbc, hu1 b1 hb1, h12 b1 hb1 r3 hr3G2, h1T2 b1 hb1 j2 hj2T2, h12 b1 hb1 r1 hr1G2, h1T2 b1 hb1 j1 hj1T2, h12 b1 hb1 r0 hr0G2, h1T2 b1 hb1 t2 ht2⟩,
        ⟨hu1 c1 hc1, h12 c1 hc1 r3 hr3G2, h1T2 c1 hc1 j2 hj2T2, h12 c1 hc1 r1 hr1G2, h1T2 c1 hc1 j1 hj1T2, h12 c1 hc1 r0 hr0G2, h1T2 c1 hc1 t2 ht2⟩,
        ⟨(hu2 r3 hr3G2).symm, (huT2' j2 hj2T2).symm, (hu2 r1 hr1G2).symm, (huT2' j1 hj1T2).symm, (hu2 r0 hr0G2).symm, (huT2' t2 ht2).symm⟩,
        ⟨h2T2 r3 hr3G2 j2 hj2T2, hr13.symm, h2T2 r3 hr3G2 j1 hj1T2, hr30, h2T2 r3 hr3G2 t2 ht2⟩,
        ⟨(h2T2 r1 hr1G2 j2 hj2T2).symm, hj21, (h2T2 r0 hr0G2 j2 hj2T2).symm, hj2t⟩,
        ⟨h2T2 r1 hr1G2 j1 hj1T2, hr10, h2T2 r1 hr1G2 t2 ht2⟩,
        ⟨(h2T2 r0 hr0G2 j1 hj1T2).symm, hj1t⟩,
        h2T2 r0 hr0G2 t2 ht2⟩
  intro d hdG1 e heG1 hRde
  have hde : d ≠ e := hRde.ne
  by_cases h1 : (R.Adj t1 d ∨ R.Adj t1 e) ∧ ∃ a ∈ (G1.erase d).erase e, R.Adj u a
  · obtain ⟨ht1de, a, ha', hRua⟩ := h1
    have hae := (mem_erase.mp ha').1; have had := (mem_erase.mp (erase_subset _ _ ha')).1
    have haG1 := erase_subset _ _ (erase_subset _ _ ha')
    rcases ht1de with htd | hte
    · obtain ⟨i1, hi1⟩ := card_pos.mp (by have := hgap1 e heG1 a haG1; omega : 0 < ((T1.erase t1).filter fun i => R.Adj e i ∧ R.Adj a i).card)
      exact hclose6 d e a i1 hdG1 heG1 haG1 hde had.symm hae.symm (mem_filter.mp hi1).1
        (Or.inl ⟨htd, hRde, (mem_filter.mp hi1).2.1, (mem_filter.mp hi1).2.2.symm, hRua.symm⟩)
    · obtain ⟨i1, hi1⟩ := card_pos.mp (by have := hgap1 d hdG1 a haG1; omega : 0 < ((T1.erase t1).filter fun i => R.Adj d i ∧ R.Adj a i).card)
      exact hclose6 e d a i1 heG1 hdG1 haG1 hde.symm hae.symm had.symm (mem_filter.mp hi1).1
        (Or.inl ⟨hte, hRde.symm, (mem_filter.mp hi1).2.1, (mem_filter.mp hi1).2.2.symm, hRua.symm⟩)
  · by_cases h2 : (R.Adj u d ∨ R.Adj u e) ∧ ∃ a ∈ (G1.erase d).erase e, R.Adj t1 a
    · obtain ⟨hude, a, ha', hRt1a⟩ := h2
      have hae := (mem_erase.mp ha').1; have had := (mem_erase.mp (erase_subset _ _ ha')).1
      have haG1 := erase_subset _ _ (erase_subset _ _ ha')
      rcases hude with hud | hue
      · obtain ⟨i1, hi1⟩ := card_pos.mp (by have := hgap1 a haG1 e heG1; omega : 0 < ((T1.erase t1).filter fun i => R.Adj a i ∧ R.Adj e i).card)
        exact hclose6 a e d i1 haG1 heG1 hdG1 hae had hde.symm (mem_filter.mp hi1).1
          (Or.inr ⟨hRt1a, (mem_filter.mp hi1).2.1, (mem_filter.mp hi1).2.2.symm, hRde.symm, hud.symm⟩)
      · obtain ⟨i1, hi1⟩ := card_pos.mp (by have := hgap1 a haG1 d hdG1; omega : 0 < ((T1.erase t1).filter fun i => R.Adj a i ∧ R.Adj d i).card)
        exact hclose6 a d e i1 haG1 hdG1 heG1 had hae hde (mem_filter.mp hi1).1
          (Or.inr ⟨hRt1a, (mem_filter.mp hi1).2.1, (mem_filter.mp hi1).2.2.symm, hRde, hue.symm⟩)
    · by_cases h3 : R.Adj t1 d ∨ R.Adj t1 e
      · -- Case 3: `t1` sees `{d, e}`, so by `¬ h1` `u` sees NO outside vertex -> `u` sees BOTH `d, e` -> `t1` sees NO outside vertex -> BOTH see BOTH!
        have hno_u_out : ∀ a ∈ (G1.erase d).erase e, ¬ R.Adj u a := fun a ha h => h1 ⟨h3, a, ha, h⟩
        have hu_both : R.Adj u d ∧ R.Adj u e := by
          have hsub : G1.filter (R.Adj u) ⊆ {d, e} := by
            intro a ha; obtain ⟨haG1, hR⟩ := mem_filter.mp ha
            by_contra hnot; simp only [mem_insert, mem_singleton, not_or] at hnot
            exact hno_u_out a (mem_erase.mpr ⟨hnot.2, mem_erase.mpr ⟨hnot.1, haG1⟩⟩) hR
          have hEq : G1.filter (R.Adj u) = {d, e} := eq_of_subset_of_card_le hsub (by rw [card_pair hde]; omega)
          have hd' : d ∈ G1.filter (R.Adj u) := hEq.symm ▸ mem_insert_self _ _
          have he' : e ∈ G1.filter (R.Adj u) := hEq.symm ▸ mem_insert_of_mem (mem_singleton_self _)
          exact ⟨(mem_filter.mp hd').2, (mem_filter.mp he').2⟩
        have hno_t1_out : ∀ a ∈ (G1.erase d).erase e, ¬ R.Adj t1 a := fun a ha h => h2 ⟨Or.inl hu_both.1, a, ha, h⟩
        have ht1_both : R.Adj t1 d ∧ R.Adj t1 e := by
          have hsub : G1.filter (R.Adj t1) ⊆ {d, e} := by
            intro a ha; obtain ⟨haG1, hR⟩ := mem_filter.mp ha
            by_contra hnot; simp only [mem_insert, mem_singleton, not_or] at hnot
            exact hno_t1_out a (mem_erase.mpr ⟨hnot.2, mem_erase.mpr ⟨hnot.1, haG1⟩⟩) hR
          have hEq : G1.filter (R.Adj t1) = {d, e} := eq_of_subset_of_card_le hsub (by rw [card_pair hde]; omega)
          have hd' : d ∈ G1.filter (R.Adj t1) := hEq.symm ▸ mem_insert_self _ _
          have he' : e ∈ G1.filter (R.Adj t1) := hEq.symm ▸ mem_insert_of_mem (mem_singleton_self _)
          exact ⟨(mem_filter.mp hd').2, (mem_filter.mp he').2⟩
        -- Build 3-path `t1 - d - e - u` + 8-return `u - r3 - j3 - r2 - j2 - r1 - j1 - r0 - t2`!
        obtain ⟨j1, hj1⟩ := card_pos.mp (by have := hgap2 r0 hr0G2 r1 hr1G2; omega : 0 < ((T2.erase t2).filter fun i => R.Adj r0 i ∧ R.Adj r1 i).card)
        obtain ⟨j2, hj2⟩ := card_pos.mp (by
          have h := hgap2 r1 hr1G2 r2 hr2G2
          have h1' : ((T2.erase t2).filter fun i => R.Adj r1 i ∧ R.Adj r2 i).card - 1 ≤
              (((T2.erase t2).filter fun i => R.Adj r1 i ∧ R.Adj r2 i).erase j1).card := by
            by_cases hm : j1 ∈ (T2.erase t2).filter fun i => R.Adj r1 i ∧ R.Adj r2 i; rw [card_erase_of_mem hm]; rw [erase_eq_of_notMem hm]; omega
          omega : 0 < (((T2.erase t2).filter fun i => R.Adj r1 i ∧ R.Adj r2 i).erase j1).card)
        obtain ⟨j3, hj3⟩ := card_pos.mp (by
          have h := hgap2 r2 hr2G2 r3 hr3G2
          have hle := card_sdiff_add_card_inter ((T2.erase t2).filter fun i => R.Adj r2 i ∧ R.Adj r3 i) ({j1, j2} : Finset V)
          have hi : (((T2.erase t2).filter fun i => R.Adj r2 i ∧ R.Adj r3 i) ∩ ({j1, j2} : Finset V)).card ≤ 2 :=
            (card_le_card inter_subset_right).trans card_le_two
          omega : 0 < (((T2.erase t2).filter fun i => R.Adj r2 i ∧ R.Adj r3 i) \ ({j1, j2} : Finset V)).card)
        have hj1m := mem_filter.mp hj1; have hj1T2 := erase_subset _ _ hj1m.1; have hj1t := (mem_erase.mp hj1m.1).1
        have hj21 := (mem_erase.mp hj2).1; have hj2m := mem_filter.mp (mem_erase.mp hj2).2
        have hj2T2 := erase_subset _ _ hj2m.1; have hj2t := (mem_erase.mp hj2m.1).1
        have hj3m := mem_filter.mp (mem_sdiff.mp hj3).1; have hj3T2 := erase_subset _ _ hj3m.1; have hj3t := (mem_erase.mp hj3m.1).1
        have hj3n : j3 ≠ j1 ∧ j3 ≠ j2 := by have := (mem_sdiff.mp hj3).2; simp only [mem_insert, mem_singleton, not_or] at this; exact this
        apply hnoR
        refine cycle12_of_12 t1 d e u r3 j3 r2 j2 r1 j1 r0 t2 ?_
          ht1_both.1 hRde hu_both.2.symm hRur3 hj3m.2.2 hj3m.2.1.symm hj2m.2.2 hj2m.2.1.symm hj1m.2.2 hj1m.2.1.symm hRt2r0.symm hRt12.symm
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
        exact ⟨⟨(h1T1 d hdG1 t1 ht1).symm, (h1T1 e heG1 t1 ht1).symm, huT1' t1 ht1,
            (h2T1 r3 hr3G2 t1 ht1).symm, hT12 t1 ht1 j3 hj3T2, (h2T1 r2 hr2G2 t1 ht1).symm, hT12 t1 ht1 j2 hj2T2,
            (h2T1 r1 hr1G2 t1 ht1).symm, hT12 t1 ht1 j1 hj1T2, (h2T1 r0 hr0G2 t1 ht1).symm, hT12 t1 ht1 t2 ht2⟩,
          ⟨hde, hu1 d hdG1, h12 d hdG1 r3 hr3G2, h1T2 d hdG1 j3 hj3T2, h12 d hdG1 r2 hr2G2, h1T2 d hdG1 j2 hj2T2,
            h12 d hdG1 r1 hr1G2, h1T2 d hdG1 j1 hj1T2, h12 d hdG1 r0 hr0G2, h1T2 d hdG1 t2 ht2⟩,
          ⟨hu1 e heG1, h12 e heG1 r3 hr3G2, h1T2 e heG1 j3 hj3T2, h12 e heG1 r2 hr2G2, h1T2 e heG1 j2 hj2T2,
            h12 e heG1 r1 hr1G2, h1T2 e heG1 j1 hj1T2, h12 e heG1 r0 hr0G2, h1T2 e heG1 t2 ht2⟩,
          ⟨(hu2 r3 hr3G2).symm, (huT2' j3 hj3T2).symm, (hu2 r2 hr2G2).symm, (huT2' j2 hj2T2).symm,
            (hu2 r1 hr1G2).symm, (huT2' j1 hj1T2).symm, (hu2 r0 hr0G2).symm, (huT2' t2 ht2).symm⟩,
          ⟨h2T2 r3 hr3G2 j3 hj3T2, hr23.symm, h2T2 r3 hr3G2 j2 hj2T2, hr13.symm, h2T2 r3 hr3G2 j1 hj1T2, hr30, h2T2 r3 hr3G2 t2 ht2⟩,
          ⟨(h2T2 r2 hr2G2 j3 hj3T2).symm, hj3n.2, (h2T2 r1 hr1G2 j3 hj3T2).symm, hj3n.1, (h2T2 r0 hr0G2 j3 hj3T2).symm, hj3t⟩,
          ⟨h2T2 r2 hr2G2 j2 hj2T2, hr12.symm, h2T2 r2 hr2G2 j1 hj1T2, hr20, h2T2 r2 hr2G2 t2 ht2⟩,
          ⟨(h2T2 r1 hr1G2 j2 hj2T2).symm, hj21, (h2T2 r0 hr0G2 j2 hj2T2).symm, hj2t⟩,
          ⟨h2T2 r1 hr1G2 j1 hj1T2, hr10, h2T2 r1 hr1G2 t2 ht2⟩,
          ⟨(h2T2 r0 hr0G2 j1 hj1T2).symm, hj1t⟩,
          h2T2 r0 hr0G2 t2 ht2⟩
      · -- Case 4: `t1` sees NEITHER `d` nor `e`, so ALL `≥ 2` red neighbours of `t1` are in `(G1.erase d).erase e`!
        -- By `¬ h2`, `u` also sees NEITHER `d` nor `e`! So ALL `≥ 2` red neighbours of `u` are in `(G1.erase d).erase e`!
        push Not at h3
        have ht1_sub : G1.filter (R.Adj t1) ⊆ (G1.erase d).erase e := fun a ha => by
          obtain ⟨haG1, hR⟩ := mem_filter.mp ha
          exact mem_erase.mpr ⟨fun h => h3.2 (h ▸ hR), mem_erase.mpr ⟨fun h => h3.1 (h ▸ hR), haG1⟩⟩
        obtain ⟨a, ha⟩ := card_pos.mp (by omega : 0 < (G1.filter (R.Adj t1)).card)
        have haOut := ht1_sub ha
        have hae := (mem_erase.mp haOut).1; have had := (mem_erase.mp (erase_subset _ _ haOut)).1
        have haG1 := (mem_filter.mp ha).1; have hRt1a := (mem_filter.mp ha).2
        have hu_no_de : ¬ (R.Adj u d ∨ R.Adj u e) := fun h => h2 ⟨h, a, haOut, hRt1a⟩
        push Not at hu_no_de
        have hu_sub : G1.filter (R.Adj u) ⊆ (G1.erase d).erase e := fun b hb => by
          obtain ⟨hbG1, hR⟩ := mem_filter.mp hb
          exact mem_erase.mpr ⟨fun h => hu_no_de.2 (h ▸ hR), mem_erase.mpr ⟨fun h => hu_no_de.1 (h ▸ hR), hbG1⟩⟩
        have hb_pos : 0 < ((G1.filter (R.Adj u)).erase a).card := by
          by_cases hm : a ∈ G1.filter (R.Adj u); rw [card_erase_of_mem hm]; omega; rw [erase_eq_of_notMem hm]; omega
        obtain ⟨b, hb⟩ := card_pos.mp hb_pos
        have hba := (mem_erase.mp hb).1; have hbOut := hu_sub (mem_erase.mp hb).2
        have hbe := (mem_erase.mp hbOut).1; have hbd := (mem_erase.mp (erase_subset _ _ hbOut)).1
        have hbG1 := (mem_filter.mp (mem_erase.mp hb).2).1; have hRub := (mem_filter.mp (mem_erase.mp hb).2).2
        -- 7-path `t1 - a - i1 - d - e - j1 - b - u` + 4-return `u - r3 - j2 - r0 - t2`!
        obtain ⟨i1, hi1⟩ := card_pos.mp (by have := hgap1 a haG1 d hdG1; omega : 0 < ((T1.erase t1).filter fun i => R.Adj a i ∧ R.Adj d i).card)
        obtain ⟨j1, hj1⟩ := card_pos.mp (by
          have h := hgap1 e heG1 b hbG1
          have h1' : ((T1.erase t1).filter fun i => R.Adj e i ∧ R.Adj b i).card - 1 ≤
              (((T1.erase t1).filter fun i => R.Adj e i ∧ R.Adj b i).erase i1).card := by
            by_cases hm : i1 ∈ (T1.erase t1).filter fun i => R.Adj e i ∧ R.Adj b i; rw [card_erase_of_mem hm]; rw [erase_eq_of_notMem hm]; omega
          omega : 0 < (((T1.erase t1).filter fun i => R.Adj e i ∧ R.Adj b i).erase i1).card)
        obtain ⟨j2, hj2⟩ := card_pos.mp (by have := hgap2 r0 hr0G2 r3 hr3G2; omega : 0 < ((T2.erase t2).filter fun i => R.Adj r0 i ∧ R.Adj r3 i).card)
        have hi1m := mem_filter.mp hi1; have hi1T1 := erase_subset _ _ hi1m.1; have hi1t := (mem_erase.mp hi1m.1).1
        have hj1i1 := (mem_erase.mp hj1).1; have hj1m := mem_filter.mp (mem_erase.mp hj1).2
        have hj1T1 := erase_subset _ _ hj1m.1; have hj1t := (mem_erase.mp hj1m.1).1
        have hj2m := mem_filter.mp hj2; have hj2T2 := erase_subset _ _ hj2m.1; have hj2t := (mem_erase.mp hj2m.1).1
        apply hnoR
        refine cycle12_of_12 t1 a i1 d e j1 b u r3 j2 r0 t2 ?_
          hRt1a hi1m.2.1 hi1m.2.2.symm hRde hj1m.2.1 hj1m.2.2.symm hRub.symm hRur3 hj2m.2.2 hj2m.2.1.symm hRt2r0.symm hRt12.symm
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
        exact ⟨⟨(h1T1 a haG1 t1 ht1).symm, hi1t.symm, (h1T1 d hdG1 t1 ht1).symm, (h1T1 e heG1 t1 ht1).symm, hj1t.symm,
            (h1T1 b hbG1 t1 ht1).symm, huT1' t1 ht1, (h2T1 r3 hr3G2 t1 ht1).symm, hT12 t1 ht1 j2 hj2T2,
            (h2T1 r0 hr0G2 t1 ht1).symm, hT12 t1 ht1 t2 ht2⟩,
          ⟨h1T1 a haG1 i1 hi1T1, had, hae, h1T1 a haG1 j1 hj1T1, hba.symm, hu1 a haG1,
            h12 a haG1 r3 hr3G2, h1T2 a haG1 j2 hj2T2, h12 a haG1 r0 hr0G2, h1T2 a haG1 t2 ht2⟩,
          ⟨(h1T1 d hdG1 i1 hi1T1).symm, (h1T1 e heG1 i1 hi1T1).symm, hj1i1.symm, (h1T1 b hbG1 i1 hi1T1).symm, huT1' i1 hi1T1,
            (h2T1 r3 hr3G2 i1 hi1T1).symm, hT12 i1 hi1T1 j2 hj2T2, (h2T1 r0 hr0G2 i1 hi1T1).symm, hT12 i1 hi1T1 t2 ht2⟩,
          ⟨hde, h1T1 d hdG1 j1 hj1T1, hbd.symm, hu1 d hdG1, h12 d hdG1 r3 hr3G2, h1T2 d hdG1 j2 hj2T2, h12 d hdG1 r0 hr0G2, h1T2 d hdG1 t2 ht2⟩,
          ⟨h1T1 e heG1 j1 hj1T1, hbe.symm, hu1 e heG1, h12 e heG1 r3 hr3G2, h1T2 e heG1 j2 hj2T2, h12 e heG1 r0 hr0G2, h1T2 e heG1 t2 ht2⟩,
          ⟨(h1T1 b hbG1 j1 hj1T1).symm, huT1' j1 hj1T1, (h2T1 r3 hr3G2 j1 hj1T1).symm, hT12 j1 hj1T1 j2 hj2T2,
            (h2T1 r0 hr0G2 j1 hj1T1).symm, hT12 j1 hj1T1 t2 ht2⟩,
          ⟨hu1 b hbG1, h12 b hbG1 r3 hr3G2, h1T2 b hbG1 j2 hj2T2, h12 b hbG1 r0 hr0G2, h1T2 b hbG1 t2 ht2⟩,
          ⟨(hu2 r3 hr3G2).symm, (huT2' j2 hj2T2).symm, (hu2 r0 hr0G2).symm, (huT2' t2 ht2).symm⟩,
          ⟨h2T2 r3 hr3G2 j2 hj2T2, hr30, h2T2 r3 hr3G2 t2 ht2⟩,
          ⟨(h2T2 r0 hr0G2 j2 hj2T2).symm, hj2t⟩,
          h2T2 r0 hr0G2 t2 ht2⟩

/-- **Audited Weak-Row Repair (§7.6, lines 1945-1959):**
    In `h = 6, ℓ = 5` with `u ∈ U_exc` and weak `q ∈ Q`, proves ALL `H × L` pairs are GREEN! -/
private lemma weak76_all_HL_green {R B : SimpleGraph V}
    (hRB : Disjoint R B) {A P Q H L : Finset V} {x w u q : V}
    (hxA : x ∉ A) (hwA : w ∉ A) (hxw : x ≠ w)
    (hP5 : P.card = 5) (hQ5 : Q.card = 5) (hH6 : H.card = 6) (hL5 : L.card = 5)
    (hDPQ : Disjoint P Q) (hPQ : P ∪ Q = insert x (insert w A))
    (hDPH : Disjoint P H) (hDPL : Disjoint P L)
    (hDQH : Disjoint Q H) (hDQL : Disjoint Q L) (hDHL : Disjoint H L)
    (huP : u ∉ P) (huQ : u ∉ Q) (huH : u ∉ H) (huL : u ∉ L)
    (hcrossQ_u : ∀ r ∈ Q, R.Adj r u ∨ B.Adj r u)
    (hcrossQ_L : ∀ r ∈ Q, ∀ l ∈ L, R.Adj r l ∨ B.Adj r l)
    (hxwA : ∀ a ∈ A, (R.Adj x a ∨ B.Adj x a) ∧ (R.Adj w a ∨ B.Adj w a))
    (hnoR : ¬ (cycleGraph 12 ⊑ R)) (hnoB : ¬ (cycleGraph 12 ⊑ B))
    (hregR_H : RegRect R P H) (hregB_H : RegRect B Q H)
    (hPL_fullB : ∀ p ∈ P, ∀ l ∈ L, B.Adj p l)
    (hLb1 : ∀ l ∈ L, (Q.filter (B.Adj l)).card ≤ 1)
    (hurP2 : 2 ≤ (P.filter (R.Adj u)).card) (hubQ1 : (Q.filter (B.Adj u)).card ≤ 1)
    (hqQ : q ∈ Q) (hq_weak : (L.filter (R.Adj q)).card ≤ 1) :
    ∀ h ∈ H, ∀ l ∈ L, ¬ R.Adj h l ∧ ¬ B.Adj h l := by
  set Q' := Q.erase q
  have hQ'4 : Q'.card = 4 := by rw [card_erase_of_mem hqQ, hQ5]
  have hLmissR : ∀ l ∈ L, (Q.filter fun r => ¬ R.Adj r l).card ≤ 1 := fun l hl => by
    have hEq : Q.filter (fun r => ¬ R.Adj r l) = Q.filter (B.Adj l) := by
      ext r; simp only [mem_filter]
      exact ⟨fun ⟨hr, hn⟩ => ⟨hr, ((hcrossQ_L r hr l hl).resolve_left hn).symm⟩,
        fun ⟨hr, hB⟩ => ⟨hr, fun hR => SimpleGraph.disjoint_left.mp hRB r l hR hB.symm⟩⟩
    rw [hEq]; exact hLb1 l hl
  have ⟨hQ'missR1, hQ'nw⟩ := weak_row_rest_miss1 (by omega : 3 ≤ L.card) hLmissR hqQ hq_weak
  change ((Q' ×ˢ L).filter fun e : V × V => ¬ R.Adj e.1 e.2).card ≤ 1 at hQ'missR1
  have hq_B4 : 4 ≤ (L.filter (B.Adj q)).card := by
    have := card_filter_R_add_B hRB (S := L) (u := q) (hcrossQ_L q hqQ); omega
  have hu_RQ'3 : 3 ≤ (Q'.filter (R.Adj u)).card := by
    have hu_RQ4 : 4 ≤ (Q.filter (R.Adj u)).card := by
      have := card_filter_R_add_B hRB (S := Q) (u := u) fun r hr => (hcrossQ_u r hr).imp (fun h => h.symm) (fun h => h.symm)
      omega
    have hEq : Q'.filter (R.Adj u) = (Q.filter (R.Adj u)).erase q := by
      ext r; simp only [Q', mem_filter, mem_erase]
      exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
    rw [hEq]; by_cases hm : q ∈ Q.filter (R.Adj u); rw [card_erase_of_mem hm]; omega; rw [erase_eq_of_notMem hm]; omega
  -- Pick special row `k ∈ {x, w} \ {q}` (`k ∈ P ∪ Q'`, `k ∉ A`, `∀ a ∈ A, R.Adj k a ∨ B.Adj k a`)!
  let k : V := if x = q then w else x
  have hkq : k ≠ q := by dsimp only [k]; split_ifs with h; exact fun h' => hxw (h.trans h'.symm); exact h
  have hk_notA : k ∉ A := by dsimp only [k]; split_ifs; exact hwA; exact hxA
  have hk_inPQ' : k ∈ P ∪ Q' := by
    have hkPQ : k ∈ P ∪ Q := by rw [hPQ]; dsimp only [k]; split_ifs; exact mem_insert_of_mem (mem_insert_self _ _); exact mem_insert_self _ _
    rcases mem_union.mp hkPQ with hkP | hkQ
    · exact mem_union_left _ hkP
    · exact mem_union_right _ (mem_erase.mpr ⟨hkq, hkQ⟩)
  have hk_A_cov : ∀ a ∈ A, R.Adj k a ∨ B.Adj k a := fun a ha => by
    dsimp only [k]; split_ifs; exact (hxwA a ha).2; exact (hxwA a ha).1
  have hPA_ge3 : 3 ≤ (P ∩ A).card := by
    have hsub : P \ ({x, w} : Finset V) ⊆ P ∩ A := fun r hr => by
      have hrP := (mem_sdiff.mp hr).1
      have hrnot : r ≠ x ∧ r ≠ w := by have := (mem_sdiff.mp hr).2; simp only [mem_insert, mem_singleton, not_or] at this; exact this
      have hrRows : r ∈ insert x (insert w A) := hPQ ▸ mem_union_left _ hrP
      exact mem_inter.mpr ⟨hrP, (mem_insert.mp ((mem_insert.mp hrRows).resolve_left hrnot.1)).resolve_left hrnot.2⟩
    have hle := card_sdiff_add_card_inter P ({x, w} : Finset V)
    have hi : (P ∩ ({x, w} : Finset V)).card ≤ 2 := (card_le_card inter_subset_right).trans card_le_two
    have := card_le_card hsub; omega
  have hQ'A_ge2 : 2 ≤ (Q' ∩ A).card := by
    have hsub : Q' \ ({x, w} : Finset V) ⊆ Q' ∩ A := fun r hr => by
      have hrQ' := (mem_sdiff.mp hr).1
      have hrnot : r ≠ x ∧ r ≠ w := by have := (mem_sdiff.mp hr).2; simp only [mem_insert, mem_singleton, not_or] at this; exact this
      have hrRows : r ∈ insert x (insert w A) := hPQ ▸ mem_union_right _ (erase_subset _ _ hrQ')
      exact mem_inter.mpr ⟨hrQ', (mem_insert.mp ((mem_insert.mp hrRows).resolve_left hrnot.1)).resolve_left hrnot.2⟩
    have hle := card_sdiff_add_card_inter Q' ({x, w} : Finset V)
    have hi : (Q' ∩ ({x, w} : Finset V)).card ≤ 2 := (card_le_card inter_subset_right).trans card_le_two
    have := card_le_card hsub; omega
  have hPQ : ∀ a ∈ P, ∀ b ∈ Q, a ≠ b := fun a ha b hb h => Finset.disjoint_left.mp hDPQ ha (h ▸ hb)
  have hPH : ∀ a ∈ P, ∀ b ∈ H, a ≠ b := fun a ha b hb h => Finset.disjoint_left.mp hDPH ha (h ▸ hb)
  have hPL : ∀ a ∈ P, ∀ b ∈ L, a ≠ b := fun a ha b hb h => Finset.disjoint_left.mp hDPL ha (h ▸ hb)
  have hQH : ∀ a ∈ Q, ∀ b ∈ H, a ≠ b := fun a ha b hb h => Finset.disjoint_left.mp hDQH ha (h ▸ hb)
  have hQL : ∀ a ∈ Q, ∀ b ∈ L, a ≠ b := fun a ha b hb h => Finset.disjoint_left.mp hDQL ha (h ▸ hb)
  have hHL : ∀ a ∈ H, ∀ b ∈ L, a ≠ b := fun a ha b hb h => Finset.disjoint_left.mp hDHL ha (h ▸ hb)
  have hgapH_R : ∀ a ∈ P, ∀ b ∈ P, 4 ≤ (H.filter fun h => R.Adj a h ∧ R.Adj b h).card := fun a ha b hb => by
    have htot := Finset.card_filter_add_card_filter_not (s := H) (p := fun h => R.Adj a h ∧ R.Adj b h)
    have hsub : H.filter (fun h => ¬ (R.Adj a h ∧ R.Adj b h)) ⊆ H.filter (fun h => ¬ R.Adj a h) ∪ H.filter (fun h => ¬ R.Adj b h) := by
      intro h hh; obtain ⟨hhH, hn⟩ := mem_filter.mp hh
      by_cases hA : R.Adj a h; exact mem_union_right _ (mem_filter.mpr ⟨hhH, fun hB => hn ⟨hA, hB⟩⟩)
      exact mem_union_left _ (mem_filter.mpr ⟨hhH, hA⟩)
    have := (card_le_card hsub).trans (card_union_le _ _); have := hregR_H.1 a ha; have := hregR_H.1 b hb; omega
  have hgapH_B : ∀ a ∈ Q, ∀ b ∈ Q, 4 ≤ (H.filter fun h => B.Adj a h ∧ B.Adj b h).card := fun a ha b hb => by
    have htot := Finset.card_filter_add_card_filter_not (s := H) (p := fun h => B.Adj a h ∧ B.Adj b h)
    have hsub : H.filter (fun h => ¬ (B.Adj a h ∧ B.Adj b h)) ⊆ H.filter (fun h => ¬ B.Adj a h) ∪ H.filter (fun h => ¬ B.Adj b h) := by
      intro h hh; obtain ⟨hhH, hn⟩ := mem_filter.mp hh
      by_cases hA : B.Adj a h; exact mem_union_right _ (mem_filter.mpr ⟨hhH, fun hB => hn ⟨hA, hB⟩⟩)
      exact mem_union_left _ (mem_filter.mpr ⟨hhH, hA⟩)
    have := (card_le_card hsub).trans (card_union_le _ _); have := hregB_H.1 a ha; have := hregB_H.1 b hb; omega
  have hgapL_R : ∀ a ∈ Q', ∀ b ∈ Q', 4 ≤ (L.filter fun l => R.Adj a l ∧ R.Adj b l).card := fun a ha b hb => by
    have htot := Finset.card_filter_add_card_filter_not (s := L) (p := fun l => R.Adj a l ∧ R.Adj b l)
    have hle : (L.filter fun l => ¬ (R.Adj a l ∧ R.Adj b l)).card ≤ ((Q' ×ˢ L).filter fun e : V × V => ¬ R.Adj e.1 e.2).card := by
      refine card_le_card_of_injOn (fun l => if R.Adj a l then (b, l) else (a, l)) ?_ ?_
      · intro l hl; obtain ⟨hlL, hn⟩ := mem_filter.mp (mem_coe.mp hl); rw [mem_coe]; dsimp only
        by_cases hA : R.Adj a l
        · rw [ite_eq_left hA]; exact mem_filter.mpr ⟨mem_product.mpr ⟨hb, hlL⟩, fun hB => hn ⟨hA, hB⟩⟩
        · rw [ite_eq_right hA]; exact mem_filter.mpr ⟨mem_product.mpr ⟨ha, hlL⟩, hA⟩
      · intro l1 _ l2 _ hEq; dsimp only at hEq; have h2 := congrArg Prod.snd hEq; split_ifs at h2 <;> exact h2
    omega
  intro hstar hhstar lstar hlstar
  constructor
  · -- Suppose `R.Adj hstar lstar` -> NO red edge inside `P ∪ Q'` -> `k` is BLUE to all `A ∩ (P ∪ Q')` -> BLUE `5 + 7` cycle!
    intro hRhl
    have hnoR_cross : ∀ p ∈ P, ∀ q' ∈ Q', ¬ R.Adj p q' := fun p hp q' hq' hRpq' =>
      crossing_link_forbids_HL hP5 hQ5 (by omega) hDPQ hDPH hDPL hDQH hDQL hDHL
        (Or.inl ⟨by omega, hregR_H⟩) hLmissR hnoR hp (erase_subset _ _ hq') hRpq' (hQ'nw q' hq') hstar hhstar lstar hlstar hRhl
    have hsymP_h : 2 ≤ (P.filter (R.Adj hstar)).card := by
      have hEq : P.filter (R.Adj hstar) = P.filter fun p => R.Adj p hstar := by
        ext p; simp only [mem_filter]; exact ⟨fun ⟨hp, h⟩ => ⟨hp, h.symm⟩, fun ⟨hp, h⟩ => ⟨hp, h.symm⟩⟩
      rw [hEq]; exact hregR_H.2 hstar hhstar
    have hQ'l_ge2 : 2 ≤ (Q'.filter (R.Adj lstar)).card := by
      have hmiss : (Q'.filter fun r => ¬ R.Adj r lstar).card ≤ 1 :=
        (card_le_card_of_injOn (fun r => (r, lstar))
          (fun r hr => mem_coe.mpr (mem_filter.mpr ⟨mem_product.mpr ⟨(mem_filter.mp (mem_coe.mp hr)).1, hlstar⟩, (mem_filter.mp (mem_coe.mp hr)).2⟩))
          (fun _ _ _ _ hEq => (Prod.mk.inj hEq).1)).trans hQ'missR1
      have htot := Finset.card_filter_add_card_filter_not (s := Q') (p := fun r => R.Adj r lstar)
      have hEq : Q'.filter (R.Adj lstar) = Q'.filter fun r => R.Adj r lstar := by
        ext r; simp only [mem_filter]; exact ⟨fun ⟨hr, h⟩ => ⟨hr, h.symm⟩, fun ⟨hr, h⟩ => ⟨hr, h.symm⟩⟩
      rw [hEq]; omega
    have hgapH_er : ∀ a ∈ P, ∀ b ∈ P, 3 ≤ ((H.erase hstar).filter fun h => R.Adj a h ∧ R.Adj b h).card := fun a ha b hb => by
      have h := hgapH_R a ha b hb
      have hEq : (H.erase hstar).filter (fun h => R.Adj a h ∧ R.Adj b h) = (H.filter fun h => R.Adj a h ∧ R.Adj b h).erase hstar := by
        ext h; simp only [mem_filter, mem_erase]; exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
      rw [hEq]; by_cases hm : hstar ∈ H.filter fun h => R.Adj a h ∧ R.Adj b h; rw [card_erase_of_mem hm]; omega; rw [erase_eq_of_notMem hm]; omega
    have hgapL_er : ∀ a ∈ Q', ∀ b ∈ Q', 3 ≤ ((L.erase lstar).filter fun l => R.Adj a l ∧ R.Adj b l).card := fun a ha b hb => by
      have h := hgapL_R a ha b hb
      have hEq : (L.erase lstar).filter (fun l => R.Adj a l ∧ R.Adj b l) = (L.filter fun l => R.Adj a l ∧ R.Adj b l).erase lstar := by
        ext l; simp only [mem_filter, mem_erase]; exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
      rw [hEq]; by_cases hm : lstar ∈ L.filter fun l => R.Adj a l ∧ R.Adj b l; rw [card_erase_of_mem hm]; omega; rw [erase_eq_of_notMem hm]; omega
    have hnoR_P := weak76_no_internal_red_side (by omega : 4 ≤ Q'.card)
      (hDPQ.mono_right (erase_subset _ _)) hDPH hDPL (hDQH.mono_left (erase_subset _ _)) (hDQL.mono_left (erase_subset _ _)) hDHL
      huP (fun h => huQ (erase_subset _ _ h)) huH huL hhstar hlstar hRhl hsymP_h hurP2 hQ'l_ge2 (Nat.le_of_succ_le hu_RQ'3) hgapH_er hgapL_er hnoR
    have hnoR_Q' := weak76_no_internal_red_side (by omega : 4 ≤ P.card)
      (hDPQ.symm.mono_left (erase_subset _ _)) (hDQL.mono_left (erase_subset _ _)) (hDQH.mono_left (erase_subset _ _)) hDPL hDPH hDHL.symm
      (fun h => huQ (erase_subset _ _ h)) huP huL huH hlstar hhstar hRhl.symm hQ'l_ge2 (Nat.le_of_succ_le hu_RQ'3) hsymP_h hurP2 hgapL_er hgapH_er hnoR
    have hk_B_all : ∀ a ∈ (P ∪ Q') ∩ A, B.Adj k a := fun a ha => by
      have haPQ' := (mem_inter.mp ha).1; have haA := (mem_inter.mp ha).2
      refine (hk_A_cov a haA).resolve_left fun hR => ?_
      rcases mem_union.mp hk_inPQ' with hkP | hkQ' <;> rcases mem_union.mp haPQ' with haP | haQ'
      · exact hnoR_P k hkP a haP hR
      · exact hnoR_cross k hkP a haQ' hR
      · exact hnoR_cross a haP k hkQ' hR.symm
      · exact hnoR_Q' k hkQ' a haQ' hR
    -- Build BLUE 5+7 cycle `q - i - a - j - d - k - d' - l' - b' - j' - a' - i' - q`!
    obtain ⟨d, hd⟩ := card_pos.mp (by omega : 0 < (Q' ∩ A).card)
    have hdQ' := (mem_inter.mp hd).1; have hdA := (mem_inter.mp hd).2; have hdQ := erase_subset _ _ hdQ'; have hdq := (mem_erase.mp hdQ').1
    have hdk : d ≠ k := fun h => hk_notA (h ▸ hdA)
    have hBdk : B.Adj d k := (hk_B_all d (mem_inter.mpr ⟨mem_union_right _ hdQ', hdA⟩)).symm
    have hQ'ek_ge3 : 3 ≤ (Q'.erase k).card := by
      by_cases hm : k ∈ Q'; rw [card_erase_of_mem hm, hQ'4]; rw [erase_eq_of_notMem hm, hQ'4]; omega
    obtain ⟨a, ha'⟩ := card_pos.mp (by rw [card_erase_of_mem (mem_erase.mpr ⟨hdk, hdQ'⟩)]; omega : 0 < ((Q'.erase k).erase d).card)
    have had := (mem_erase.mp ha').1; have hak := (mem_erase.mp (erase_subset _ _ ha')).1
    have haQ' := erase_subset _ _ (erase_subset _ _ ha'); have haQ := erase_subset _ _ haQ'; have haq := (mem_erase.mp haQ').1
    obtain ⟨i, hi⟩ := card_pos.mp (by have := hgapH_B q hqQ a haQ; omega : 0 < (H.filter fun h => B.Adj q h ∧ B.Adj a h).card)
    obtain ⟨j, hj⟩ := card_pos.mp (by
      have h := hgapH_B a haQ d hdQ
      have h1 : (H.filter fun h => B.Adj a h ∧ B.Adj d h).card - 1 ≤ ((H.filter fun h => B.Adj a h ∧ B.Adj d h).erase i).card := by
        by_cases hm : i ∈ H.filter fun h => B.Adj a h ∧ B.Adj d h; rw [card_erase_of_mem hm]; rw [erase_eq_of_notMem hm]; omega
      omega : 0 < ((H.filter fun h => B.Adj a h ∧ B.Adj d h).erase i).card)
    have hiH := (mem_filter.mp hi).1; have hji := (mem_erase.mp hj).1; have hjH := (mem_filter.mp (mem_erase.mp hj).2).1
    obtain ⟨d', hd'⟩ := card_pos.mp (by omega : 0 < (P ∩ A).card)
    have hd'P := (mem_inter.mp hd').1; have hd'A := (mem_inter.mp hd').2
    have hd'k : d' ≠ k := fun h => hk_notA (h ▸ hd'A)
    have hBkd' : B.Adj k d' := hk_B_all d' (mem_inter.mpr ⟨mem_union_left _ hd'P, hd'A⟩)
    have hPek_ge4 : 4 ≤ (P.erase k).card := by
      by_cases hm : k ∈ P; rw [card_erase_of_mem hm, hP5]; rw [erase_eq_of_notMem hm, hP5]; omega
    obtain ⟨a', ha'P', b', hb'P', ha'b'⟩ := one_lt_card.mp
      (by rw [card_erase_of_mem (mem_erase.mpr ⟨hd'k, hd'P⟩)]; omega : 1 < ((P.erase k).erase d').card)
    have ha'd' := (mem_erase.mp ha'P').1; have ha'k := (mem_erase.mp (erase_subset _ _ ha'P')).1
    have ha'P := erase_subset _ _ (erase_subset _ _ ha'P')
    have hb'd' := (mem_erase.mp hb'P').1; have hb'k := (mem_erase.mp (erase_subset _ _ hb'P')).1
    have hb'P := erase_subset _ _ (erase_subset _ _ hb'P')
    obtain ⟨i', hi'⟩ := card_pos.mp (by omega : 0 < (L.filter (B.Adj q)).card)
    have hi'L := (mem_filter.mp hi').1; have hBqi' := (mem_filter.mp hi').2
    obtain ⟨j', hj'L', l', hl'L', hj'l'⟩ := one_lt_card.mp (by rw [card_erase_of_mem hi'L, hL5]; omega : 1 < (L.erase i').card)
    have hj'L := erase_subset _ _ hj'L'; have hj'i' := (mem_erase.mp hj'L').1
    have hl'L := erase_subset _ _ hl'L'; have hl'i' := (mem_erase.mp hl'L').1
    have hkH : ∀ h ∈ H, k ≠ h := fun h hh hEq => by
      rcases mem_union.mp hk_inPQ' with hkP | hkQ'; exact hPH k hkP h hh hEq; exact hQH k (erase_subset _ _ hkQ') h hh hEq
    have hkL : ∀ l ∈ L, k ≠ l := fun l hl hEq => by
      rcases mem_union.mp hk_inPQ' with hkP | hkQ'; exact hPL k hkP l hl hEq; exact hQL k (erase_subset _ _ hkQ') l hl hEq
    apply hnoB
    refine cycle12_of_12 q i a j d k d' l' b' j' a' i' ?_
      (mem_filter.mp hi).2.1 (mem_filter.mp hi).2.2.symm
      (mem_filter.mp (mem_erase.mp hj).2).2.1 (mem_filter.mp (mem_erase.mp hj).2).2.2.symm
      hBdk hBkd' (hPL_fullB d' hd'P l' hl'L) (hPL_fullB b' hb'P l' hl'L).symm
      (hPL_fullB b' hb'P j' hj'L) (hPL_fullB a' ha'P j' hj'L).symm (hPL_fullB a' ha'P i' hi'L) hBqi'.symm
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
    exact ⟨⟨hQH q hqQ i hiH, haq.symm, hQH q hqQ j hjH, hdq.symm, hkq.symm, (hPQ d' hd'P q hqQ).symm,
        hQL q hqQ l' hl'L, (hPQ b' hb'P q hqQ).symm, hQL q hqQ j' hj'L, (hPQ a' ha'P q hqQ).symm, hQL q hqQ i' hi'L⟩,
      ⟨(hQH a haQ i hiH).symm, hji.symm, (hQH d hdQ i hiH).symm, (hkH i hiH).symm, (hPH d' hd'P i hiH).symm,
        hHL i hiH l' hl'L, (hPH b' hb'P i hiH).symm, hHL i hiH j' hj'L, (hPH a' ha'P i hiH).symm, hHL i hiH i' hi'L⟩,
      ⟨hQH a haQ j hjH, had, hak, (hPQ d' hd'P a haQ).symm, hQL a haQ l' hl'L, (hPQ b' hb'P a haQ).symm,
        hQL a haQ j' hj'L, (hPQ a' ha'P a haQ).symm, hQL a haQ i' hi'L⟩,
      ⟨(hQH d hdQ j hjH).symm, (hkH j hjH).symm, (hPH d' hd'P j hjH).symm, hHL j hjH l' hl'L,
        (hPH b' hb'P j hjH).symm, hHL j hjH j' hj'L, (hPH a' ha'P j hjH).symm, hHL j hjH i' hi'L⟩,
      ⟨hdk, (hPQ d' hd'P d hdQ).symm, hQL d hdQ l' hl'L, (hPQ b' hb'P d hdQ).symm, hQL d hdQ j' hj'L, (hPQ a' ha'P d hdQ).symm, hQL d hdQ i' hi'L⟩,
      ⟨hd'k.symm, hkL l' hl'L, hb'k.symm, hkL j' hj'L, ha'k.symm, hkL i' hi'L⟩,
      ⟨hPL d' hd'P l' hl'L, hb'd'.symm, hPL d' hd'P j' hj'L, ha'd'.symm, hPL d' hd'P i' hi'L⟩,
      ⟨(hPL b' hb'P l' hl'L).symm, hj'l'.symm, (hPL a' ha'P l' hl'L).symm, hl'i'⟩,
      ⟨hPL b' hb'P j' hj'L, ha'b'.symm, hPL b' hb'P i' hi'L⟩,
      ⟨(hPL a' ha'P j' hj'L).symm, hj'i'⟩,
      hPL a' ha'P i' hi'L⟩
  · -- Suppose `B.Adj hstar lstar` -> NO blue edge inside `P ∪ Q'` -> `k` is RED to all `A ∩ (P ∪ Q')` -> RED `6 + 6` cycle!
    intro hBhl
    have hLmissB0 : ∀ l ∈ L, (P.filter fun p => ¬ B.Adj p l).card ≤ 1 := fun l hl => by
      have : P.filter (fun p => ¬ B.Adj p l) = ∅ := filter_eq_empty_iff.mpr fun p hp hn => hn (hPL_fullB p hp l hl)
      rw [this, card_empty]; omega
    have hnoB_cross : ∀ p ∈ P, ∀ q' ∈ Q', ¬ B.Adj p q' := fun p hp q' hq' hBpq' =>
      crossing_link_forbids_HL hQ5 hP5 (by omega) hDPQ.symm hDQH hDQL hDPH hDPL hDHL
        (Or.inl ⟨by omega, hregB_H⟩) hLmissB0 hnoB (erase_subset _ _ hq') hp hBpq'.symm
        (by rw [filter_true_of_mem (fun l hl => hPL_fullB p hp l hl), hL5]; omega) hstar hhstar lstar hlstar hBhl
    obtain ⟨hnoB_Q', hnoB_P⟩ := weak76_no_internal_blue_link hP5 hQ5 hH6 hL5 hDPQ hDPH hDPL hDQH hDQL hDHL
      hqQ hhstar hlstar hBhl hregB_H hPL_fullB hq_B4 hnoB
    have hk_R_all : ∀ a ∈ (P ∪ Q') ∩ A, R.Adj k a := fun a ha => by
      have haPQ' := (mem_inter.mp ha).1; have haA := (mem_inter.mp ha).2
      refine (hk_A_cov a haA).resolve_right fun hB => ?_
      rcases mem_union.mp hk_inPQ' with hkP | hkQ' <;> rcases mem_union.mp haPQ' with haP | haQ'
      · exact hnoB_P k hkP a haP hB
      · exact hnoB_cross k hkP a haQ' hB
      · exact hnoB_cross a haP k hkQ' hB.symm
      · exact hnoB_Q' k hkQ' a haQ' hB
    -- Build RED 6+6 cycle `u - a - i - b - j - d - k - d' - j' - b' - i' - a' - u`!
    -- `P × H` side:
    have ha_pos : 0 < ((P.filter (R.Adj u)).erase k).card := by
      by_cases hm : k ∈ P.filter (R.Adj u); rw [card_erase_of_mem hm]; omega; rw [erase_eq_of_notMem hm]; omega
    obtain ⟨a, ha⟩ := card_pos.mp ha_pos
    have hak := (mem_erase.mp ha).1; have haP := (mem_filter.mp (mem_erase.mp ha).2).1; have hRua := (mem_filter.mp (mem_erase.mp ha).2).2
    have hd_pos : 0 < ((P ∩ A).erase a).card := by
      by_cases hm : a ∈ P ∩ A; rw [card_erase_of_mem hm]; omega; rw [erase_eq_of_notMem hm]; omega
    obtain ⟨d, hd⟩ := card_pos.mp hd_pos
    have hda := (mem_erase.mp hd).1; have hdP := (mem_inter.mp (mem_erase.mp hd).2).1; have hdA := (mem_inter.mp (mem_erase.mp hd).2).2
    have hdk : d ≠ k := fun h => hk_notA (h ▸ hdA)
    have hRdk : R.Adj d k := (hk_R_all d (mem_inter.mpr ⟨mem_union_left _ hdP, hdA⟩)).symm
    have hPek_ge4 : 4 ≤ (P.erase k).card := by
      by_cases hm : k ∈ P; rw [card_erase_of_mem hm, hP5]; rw [erase_eq_of_notMem hm, hP5]; omega
    obtain ⟨b, hb'⟩ := card_pos.mp (by rw [card_erase_of_mem (mem_erase.mpr ⟨hda, mem_erase.mpr ⟨hdk, hdP⟩⟩), card_erase_of_mem (mem_erase.mpr ⟨hak, haP⟩)]; omega : 0 < (((P.erase k).erase a).erase d).card)
    have hbd := (mem_erase.mp hb').1; have hba := (mem_erase.mp (erase_subset _ _ hb')).1
    have hbk := (mem_erase.mp (erase_subset _ _ (erase_subset _ _ hb'))).1; have hbP := erase_subset _ _ (erase_subset _ _ (erase_subset _ _ hb'))
    obtain ⟨i, hi⟩ := card_pos.mp (by have := hgapH_R a haP b hbP; omega : 0 < (H.filter fun h => R.Adj a h ∧ R.Adj b h).card)
    obtain ⟨j, hj⟩ := card_pos.mp (by
      have h := hgapH_R b hbP d hdP
      have h1 : (H.filter fun h => R.Adj b h ∧ R.Adj d h).card - 1 ≤ ((H.filter fun h => R.Adj b h ∧ R.Adj d h).erase i).card := by
        by_cases hm : i ∈ H.filter fun h => R.Adj b h ∧ R.Adj d h; rw [card_erase_of_mem hm]; rw [erase_eq_of_notMem hm]; omega
      omega : 0 < ((H.filter fun h => R.Adj b h ∧ R.Adj d h).erase i).card)
    have hiH := (mem_filter.mp hi).1; have hji := (mem_erase.mp hj).1; have hjH := (mem_filter.mp (mem_erase.mp hj).2).1
    -- `Q' × L` side:
    have ha'_pos : 0 < ((Q'.filter (R.Adj u)).erase k).card := by
      by_cases hm : k ∈ Q'.filter (R.Adj u); rw [card_erase_of_mem hm]; omega; rw [erase_eq_of_notMem hm]; omega
    obtain ⟨a', ha'⟩ := card_pos.mp ha'_pos
    have ha'k := (mem_erase.mp ha').1; have ha'Q' := (mem_filter.mp (mem_erase.mp ha').2).1
    have ha'Q := erase_subset _ _ ha'Q'; have hRua' := (mem_filter.mp (mem_erase.mp ha').2).2
    have hd'_pos : 0 < ((Q' ∩ A).erase a').card := by
      by_cases hm : a' ∈ Q' ∩ A; rw [card_erase_of_mem hm]; omega; rw [erase_eq_of_notMem hm]; omega
    obtain ⟨d', hd'⟩ := card_pos.mp hd'_pos
    have hd'a' := (mem_erase.mp hd').1; have hd'Q' := (mem_inter.mp (mem_erase.mp hd').2).1
    have hd'Q := erase_subset _ _ hd'Q'; have hd'A := (mem_inter.mp (mem_erase.mp hd').2).2
    have hd'k : d' ≠ k := fun h => hk_notA (h ▸ hd'A)
    have hRkd' : R.Adj k d' := hk_R_all d' (mem_inter.mpr ⟨mem_union_right _ hd'Q', hd'A⟩)
    have hQ'ek_ge3 : 3 ≤ (Q'.erase k).card := by
      by_cases hm : k ∈ Q'; rw [card_erase_of_mem hm, hQ'4]; rw [erase_eq_of_notMem hm, hQ'4]; omega
    obtain ⟨b', hb'⟩ := card_pos.mp (by rw [card_erase_of_mem (mem_erase.mpr ⟨hd'a', mem_erase.mpr ⟨hd'k, hd'Q'⟩⟩), card_erase_of_mem (mem_erase.mpr ⟨ha'k, ha'Q'⟩)]; omega : 0 < (((Q'.erase k).erase a').erase d').card)
    have hb'd' := (mem_erase.mp hb').1; have hb'a' := (mem_erase.mp (erase_subset _ _ hb')).1
    have hb'k := (mem_erase.mp (erase_subset _ _ (erase_subset _ _ hb'))).1
    have hb'Q' := erase_subset _ _ (erase_subset _ _ (erase_subset _ _ hb')); have hb'Q := erase_subset _ _ hb'Q'
    obtain ⟨i', hi'⟩ := card_pos.mp (by have := hgapL_R a' ha'Q' b' hb'Q'; omega : 0 < (L.filter fun l => R.Adj a' l ∧ R.Adj b' l).card)
    obtain ⟨j', hj'⟩ := card_pos.mp (by
      have h := hgapL_R b' hb'Q' d' hd'Q'
      have h1 : (L.filter fun l => R.Adj b' l ∧ R.Adj d' l).card - 1 ≤ ((L.filter fun l => R.Adj b' l ∧ R.Adj d' l).erase i').card := by
        by_cases hm : i' ∈ L.filter fun l => R.Adj b' l ∧ R.Adj d' l; rw [card_erase_of_mem hm]; rw [erase_eq_of_notMem hm]; omega
      omega : 0 < ((L.filter fun l => R.Adj b' l ∧ R.Adj d' l).erase i').card)
    have hi'L := (mem_filter.mp hi').1; have hj'i' := (mem_erase.mp hj').1; have hj'L := (mem_filter.mp (mem_erase.mp hj').2).1
    have huk : u ≠ k := fun h => by
      rcases mem_union.mp hk_inPQ' with hkP | hkQ'; exact huP (h ▸ hkP); exact huQ (erase_subset _ _ (h ▸ hkQ'))
    have hkH : ∀ h ∈ H, k ≠ h := fun h hh hEq => by
      rcases mem_union.mp hk_inPQ' with hkP | hkQ'; exact hPH k hkP h hh hEq; exact hQH k (erase_subset _ _ hkQ') h hh hEq
    have hkL : ∀ l ∈ L, k ≠ l := fun l hl hEq => by
      rcases mem_union.mp hk_inPQ' with hkP | hkQ'; exact hPL k hkP l hl hEq; exact hQL k (erase_subset _ _ hkQ') l hl hEq
    have huP' : ∀ r ∈ P, u ≠ r := fun r hr h => huP (h ▸ hr)
    have huQ' : ∀ r ∈ Q, u ≠ r := fun r hr h => huQ (h ▸ hr)
    have huH' : ∀ h ∈ H, u ≠ h := fun h hh hEq => huH (hEq ▸ hh)
    have huL' : ∀ l ∈ L, u ≠ l := fun l hl hEq => huL (hEq ▸ hl)
    apply hnoR
    refine cycle12_of_12 u a i b j d k d' j' b' i' a' ?_
      hRua (mem_filter.mp hi).2.1 (mem_filter.mp hi).2.2.symm
      (mem_filter.mp (mem_erase.mp hj).2).2.1 (mem_filter.mp (mem_erase.mp hj).2).2.2.symm
      hRdk hRkd' (mem_filter.mp (mem_erase.mp hj').2).2.2 (mem_filter.mp (mem_erase.mp hj').2).2.1.symm
      (mem_filter.mp hi').2.2 (mem_filter.mp hi').2.1.symm hRua'.symm
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
    exact ⟨⟨huP' a haP, huH' i hiH, huP' b hbP, huH' j hjH, huP' d hdP, huk, huQ' d' hd'Q, huL' j' hj'L, huQ' b' hb'Q, huL' i' hi'L, huQ' a' ha'Q⟩,
      ⟨hPH a haP i hiH, hba.symm, hPH a haP j hjH, hda.symm, hak, hPQ a haP d' hd'Q, hPL a haP j' hj'L, hPQ a haP b' hb'Q, hPL a haP i' hi'L, hPQ a haP a' ha'Q⟩,
      ⟨(hPH b hbP i hiH).symm, hji.symm, (hPH d hdP i hiH).symm, (hkH i hiH).symm, (hQH d' hd'Q i hiH).symm, hHL i hiH j' hj'L, (hQH b' hb'Q i hiH).symm, hHL i hiH i' hi'L, (hQH a' ha'Q i hiH).symm⟩,
      ⟨hPH b hbP j hjH, hbd, hbk, hPQ b hbP d' hd'Q, hPL b hbP j' hj'L, hPQ b hbP b' hb'Q, hPL b hbP i' hi'L, hPQ b hbP a' ha'Q⟩,
      ⟨(hPH d hdP j hjH).symm, (hkH j hjH).symm, (hQH d' hd'Q j hjH).symm, hHL j hjH j' hj'L, (hQH b' hb'Q j hjH).symm, hHL j hjH i' hi'L, (hQH a' ha'Q j hjH).symm⟩,
      ⟨hdk, hPQ d hdP d' hd'Q, hPL d hdP j' hj'L, hPQ d hdP b' hb'Q, hPL d hdP i' hi'L, hPQ d hdP a' ha'Q⟩,
      ⟨hd'k.symm, hkL j' hj'L, hb'k.symm, hkL i' hi'L, ha'k.symm⟩,
      ⟨hQL d' hd'Q j' hj'L, hb'd'.symm, hQL d' hd'Q i' hi'L, hd'a'⟩,
      ⟨(hQL b' hb'Q j' hj'L).symm, hj'i', (hQL a' ha'Q j' hj'L).symm⟩,
      ⟨hQL b' hb'Q i' hi'L, hb'a'⟩,
      (hQL a' ha'Q i' hi'L).symm⟩

/-- **Case 4.3 (`h = 6, ℓ < 6`, §7.4.3 & §7.6):** settles `H.card = 6 ∧ L.card < 6`. -/
private lemma case_h6_lt6 {R B G : SimpleGraph V}
    (hcov : ∀ u v : V, u ≠ v → R.Adj u v ∨ B.Adj u v ∨ G.Adj u v)
    (hRB : Disjoint R B) {A U P Q H U_exc V_exc L : Finset V} {x w : V}
    (hU : U.card = 12) (hdisj : Disjoint (insert x (insert w A)) U)
    (hxA : x ∉ A) (hwA : w ∉ A) (hxw : x ≠ w)
    (hcross : ∀ r ∈ insert x (insert w A), ∀ y ∈ U, R.Adj r y ∨ B.Adj r y)
    (hxwA : ∀ a ∈ A, (R.Adj x a ∨ B.Adj x a) ∧ (R.Adj w a ∨ B.Adj w a))
    (hnoR : ¬ (cycleGraph 12 ⊑ R)) (hnoB : ¬ (cycleGraph 12 ⊑ B))
    (hP5 : P.card = 5) (hQ5 : Q.card = 5) (hDPQ : Disjoint P Q) (hPQ : P ∪ Q = insert x (insert w A))
    (hHU : H ⊆ U) (hUU : U_exc ⊆ U) (hVU : V_exc ⊆ U) (hLU : L ⊆ U)
    (hDHU : Disjoint H U_exc) (hDHV : Disjoint H V_exc) (hDHL : Disjoint H L)
    (hDUV : Disjoint U_exc V_exc) (hDUL : Disjoint U_exc L) (hDVL : Disjoint V_exc L)
    (hUn : H ∪ U_exc ∪ V_exc ∪ L = U) (hH6 : H.card = 6) (hU1 : U_exc.card ≤ 1) (hV1 : V_exc.card ≤ 1)
    (hL3 : 3 ≤ L.card) (hL_lt6 : L.card < 6)
    (hregR_H : RegRect R P H) (hregB_H : RegRect B Q H)
    (hUdeg : ∀ y ∈ U_exc, 2 ≤ (P.filter (R.Adj y)).card ∧ (Q.filter (B.Adj y)).card ≤ 1)
    (hVdeg : ∀ y ∈ V_exc, (P.filter (R.Adj y)).card ≤ 1 ∧ 2 ≤ (Q.filter (B.Adj y)).card)
    (hLr1 : ∀ l ∈ L, (P.filter (R.Adj l)).card ≤ 1) (hLb1 : ∀ l ∈ L, (Q.filter (B.Adj l)).card ≤ 1)
    (hUfull : ∀ u ∈ U_exc, ∀ p ∈ P, ∀ l ∈ L, B.Adj p l)
    (hVfull : ∀ v ∈ V_exc, ∀ q ∈ Q, ∀ l ∈ L, R.Adj q l) :
    cycleGraph 12 ⊑ G := by
  have hPsub : P ⊆ insert x (insert w A) := hPQ ▸ subset_union_left
  have hQsub : Q ⊆ insert x (insert w A) := hPQ ▸ subset_union_right
  have hsum12 : H.card + U_exc.card + V_exc.card + L.card = 12 := by
    have h1 := card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hDHL, hDUL⟩, hDVL⟩)
    have h2 := card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hDHV, hDUV⟩)
    have h3 := card_union_of_disjoint hDHU
    rw [hUn, hU] at h1; omega
  -- First prove `H × L` is FULL GREEN!
  have hHL_green : ∀ h ∈ H, ∀ l ∈ L, ¬ R.Adj h l ∧ ¬ B.Adj h l := by
    by_cases hweakQ : ∃ q ∈ Q, (L.filter (R.Adj q)).card ≤ 1
    · obtain ⟨q, hqQ, hq_weak⟩ := hweakQ
      have hV_emp : V_exc = ∅ := eq_empty_iff_forall_notMem.mpr fun v hv => by
        rw [filter_true_of_mem (fun l hl => hVfull v hv q hqQ l hl)] at hq_weak; omega
      have hU_pos : 0 < U_exc.card := by rw [hV_emp, card_empty] at hsum12; omega
      obtain ⟨u, hu⟩ := card_pos.mp hU_pos
      have hL5 : L.card = 5 := by rw [hV_emp, card_empty] at hsum12; omega
      exact weak76_all_HL_green hRB hxA hwA hxw hP5 hQ5 hH6 hL5 hDPQ hPQ
        (hdisj.mono hPsub hHU) (hdisj.mono hPsub hLU) (hdisj.mono hQsub hHU) (hdisj.mono hQsub hLU) hDHL
        (Finset.disjoint_right.mp (hdisj.mono hPsub hUU) hu) (Finset.disjoint_right.mp (hdisj.mono hQsub hUU) hu)
        (Finset.disjoint_right.mp hDHU hu) (Finset.disjoint_left.mp hDUL hu)
        (fun r hr => hcross r (hQsub hr) u (hUU hu)) (fun r hr l hl => hcross r (hQsub hr) l (hLU hl))
        hxwA hnoR hnoB hregR_H hregB_H (hUfull u hu) hLb1 (hUdeg u hu).1 (hUdeg u hu).2 hqQ hq_weak
    · by_cases hweakP : ∃ p ∈ P, (L.filter (B.Adj p)).card ≤ 1
      · obtain ⟨p, hpP, hp_weak⟩ := hweakP
        have hU_emp : U_exc = ∅ := eq_empty_iff_forall_notMem.mpr fun u hu => by
          rw [filter_true_of_mem (fun l hl => hUfull u hu p hpP l hl)] at hp_weak; omega
        have hV_pos : 0 < V_exc.card := by rw [hU_emp, card_empty] at hsum12; omega
        obtain ⟨v, hv⟩ := card_pos.mp hV_pos
        have hL5 : L.card = 5 := by rw [hU_emp, card_empty] at hsum12; omega
        have hres := weak76_all_HL_green hRB.symm hxA hwA hxw hQ5 hP5 hH6 hL5 hDPQ.symm (by rw [union_comm, hPQ])
          (hdisj.mono hQsub hHU) (hdisj.mono hQsub hLU) (hdisj.mono hPsub hHU) (hdisj.mono hPsub hLU) hDHL
          (Finset.disjoint_right.mp (hdisj.mono hQsub hVU) hv) (Finset.disjoint_right.mp (hdisj.mono hPsub hVU) hv)
          (Finset.disjoint_right.mp hDHV hv) (Finset.disjoint_left.mp hDVL hv)
          (fun r hr => (hcross r (hPsub hr) v (hVU hv)).symm) (fun r hr l hl => (hcross r (hPsub hr) l (hLU hl)).symm)
          (fun a ha => ⟨(hxwA a ha).1.symm, (hxwA a ha).2.symm⟩) hnoB hnoR hregB_H hregR_H (hVfull v hv) hLr1
          (hVdeg v hv).2 (hVdeg v hv).1 hpP hp_weak
        exact fun h hh l hl => ⟨(hres h hh l hl).2, (hres h hh l hl).1⟩
      · push Not at hweakQ hweakP
        exact (no_weak_row_HL_green hRB hxA hwA hxw hP5 hQ5 hL3 hDPQ hPQ
          (hdisj.mono hPsub hHU) (hdisj.mono hPsub hLU) (hdisj.mono hQsub hHU) (hdisj.mono hQsub hLU) hDHL
          (fun p hp l hl => hcross p (hPsub hp) l (hLU hl)) (fun q hq l hl => hcross q (hQsub hq) l (hLU hl))
          hxwA hnoR hnoB (Or.inl ⟨by omega, hregR_H⟩) (Or.inl ⟨by omega, hregB_H⟩) hLr1 hLb1
          (fun p hp => by have := hweakP p hp; omega) (fun q hq => by have := hweakQ q hq; omega)).2.2
  -- Complete `L` to `W = U \ H` (`|W| = 6`): at most 2 added columns (`U_exc ∪ V_exc`), each losing `≤ 2` -> `≤ 4` losses!
  let W := U \ H
  have hW6 : W.card = 6 := by rw [card_sdiff_of_subset hHU, hU, hH6]
  have hDHW : Disjoint H W := disjoint_sdiff
  have hLW : L ⊆ W := fun l hl => mem_sdiff.mpr ⟨hLU hl, Finset.disjoint_right.mp hDHL hl⟩
  have hWL_le2 : (W \ L).card ≤ 2 := by
    have hsub : W \ L ⊆ U_exc ∪ V_exc := fun y hy => by
      have hyU := (mem_sdiff.mp (mem_sdiff.mp hy).1).1
      have hyH := (mem_sdiff.mp (mem_sdiff.mp hy).1).2
      have hyL := (mem_sdiff.mp hy).2
      rw [← hUn] at hyU
      rcases mem_union.mp hyU with h1 | hL'
      · rcases mem_union.mp h1 with h2 | hV'
        · rcases mem_union.mp h2 with hH' | hU'
          · exact (hyH hH').elim
          · exact mem_union_left _ hU'
        · exact mem_union_right _ hV'
      · exact (hyL hL').elim
    exact (card_le_card hsub).trans ((card_union_le _ _).trans (by omega))
  refine green_c12_of_6x6_le4 hcov hH6 hW6 hDHW ?_
  rw [card_filter, sum_product_right]
  have hEq : ∑ y ∈ W, ∑ h ∈ H, (if R.Adj h y ∨ B.Adj h y then 1 else 0) =
      ∑ y ∈ W, (H.filter fun h => R.Adj h y ∨ B.Adj h y).card :=
    sum_congr rfl fun _ _ => (card_filter _ _).symm
  rw [hEq, ← sum_sdiff hLW]
  have hL0 : ∑ l ∈ L, (H.filter fun h => R.Adj h l ∨ B.Adj h l).card = 0 :=
    sum_eq_zero fun l hl => by
      rw [card_eq_zero, filter_eq_empty_iff]
      intro h hh hRB'; rcases hRB' with hR | hB; exact (hHL_green h hh l hl).1 hR; exact (hHL_green h hh l hl).2 hB
  have hRest : ∑ y ∈ W \ L, (H.filter fun h => R.Adj h y ∨ B.Adj h y).card ≤ 2 * (W \ L).card := by
    refine (sum_le_sum (g := fun _ => 2) fun y hy => ?_).trans (by rw [sum_const, smul_eq_mul, Nat.mul_comm])
    have hyW := sdiff_subset hy; have hyU := (mem_sdiff.mp hyW).1; have hyH := (mem_sdiff.mp hyW).2
    have hR1 : (H.filter (R.Adj y)).card ≤ 1 :=
      reg_outside_deg_le_1 hP5 (by omega) (hdisj.mono hPsub hHU) hregR_H hnoR
        (Finset.disjoint_right.mp (hdisj.mono_left hPsub) hyU) hyH
    have hB1 : (H.filter (B.Adj y)).card ≤ 1 :=
      reg_outside_deg_le_1 hQ5 (by omega) (hdisj.mono hQsub hHU) hregB_H hnoB
        (Finset.disjoint_right.mp (hdisj.mono_left hQsub) hyU) hyH
    have hsub : H.filter (fun h => R.Adj h y ∨ B.Adj h y) ⊆ H.filter (R.Adj y) ∪ H.filter (B.Adj y) := by
      intro h hh; rcases (mem_filter.mp hh).2 with hR | hB
      · exact mem_union_left _ (mem_filter.mpr ⟨(mem_filter.mp hh).1, hR.symm⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨(mem_filter.mp hh).1, hB.symm⟩)
    exact (card_le_card hsub).trans ((card_union_le _ _).trans (by omega))
  omega

/-- **Case 4.4 (`h = 5`, §7.4.4, lines 1927-1932):** settles `H.card = 5`. -/
private lemma case_h5 {R B G : SimpleGraph V}
    (hcov : ∀ u v : V, u ≠ v → R.Adj u v ∨ B.Adj u v ∨ G.Adj u v)
    (hRB : Disjoint R B) {A U P Q H U_exc V_exc L : Finset V} {x w u : V}
    (hU : U.card = 12) (hdisj : Disjoint (insert x (insert w A)) U)
    (hxA : x ∉ A) (hwA : w ∉ A) (hxw : x ≠ w)
    (hcross : ∀ r ∈ insert x (insert w A), ∀ y ∈ U, R.Adj r y ∨ B.Adj r y)
    (hxwA : ∀ a ∈ A, (R.Adj x a ∨ B.Adj x a) ∧ (R.Adj w a ∨ B.Adj w a))
    (hnoR : ¬ (cycleGraph 12 ⊑ R)) (hnoB : ¬ (cycleGraph 12 ⊑ B))
    (hP5 : P.card = 5) (hQ5 : Q.card = 5) (hDPQ : Disjoint P Q) (hPQ : P ∪ Q = insert x (insert w A))
    (hHU : H ⊆ U) (hUU : U_exc ⊆ U) (hVU : V_exc ⊆ U) (hLU : L ⊆ U)
    (hDHU : Disjoint H U_exc) (hDHV : Disjoint H V_exc) (hDHL : Disjoint H L)
    (hDUV : Disjoint U_exc V_exc) (hDUL : Disjoint U_exc L) (hDVL : Disjoint V_exc L)
    (hUn : H ∪ U_exc ∪ V_exc ∪ L = U) (hH5 : H.card = 5) (hU1 : U_exc.card ≤ 1) (hV1 : V_exc.card ≤ 1)
    (huUexc : u ∈ U_exc) (hgoodR : GoodHRect R P H) (hgoodB : GoodHRect B Q H)
    (hUdeg : ∀ y ∈ U_exc, 2 ≤ (P.filter (R.Adj y)).card ∧ (Q.filter (B.Adj y)).card ≤ 1)
    (hVdeg : ∀ y ∈ V_exc, (P.filter (R.Adj y)).card ≤ 1 ∧ 2 ≤ (Q.filter (B.Adj y)).card)
    (hLr1 : ∀ l ∈ L, (P.filter (R.Adj l)).card ≤ 1) (hLb1 : ∀ l ∈ L, (Q.filter (B.Adj l)).card ≤ 1)
    (hUfull : ∀ u' ∈ U_exc, ∀ p ∈ P, ∀ l ∈ L, B.Adj p l)
    (hVfull : ∀ v ∈ V_exc, ∀ q ∈ Q, ∀ l ∈ L, R.Adj q l)
    (hpaths_uH : ∀ (y1 : V) (hy1 : y1 ∈ insert u H) (y2 : V) (hy2 : y2 ∈ insert u H), y1 ≠ y2 →
      HasBipPath (fun (p : P) (y : ↥(insert u H)) => R.Adj p.1 y.1) 5 ⟨y1, hy1⟩ ⟨y2, hy2⟩) :
    cycleGraph 12 ⊑ G := by
  have hPsub : P ⊆ insert x (insert w A) := hPQ ▸ subset_union_left
  have hQsub : Q ⊆ insert x (insert w A) := hPQ ▸ subset_union_right
  have hU_eq : U_exc = {u} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr huUexc) (by rw [card_singleton]; omega)).symm
  have hU_card : U_exc.card = 1 := by rw [hU_eq, card_singleton]
  have hsum12 : H.card + U_exc.card + V_exc.card + L.card = 12 := by
    have h1 := card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hDHL, hDUL⟩, hDVL⟩)
    have h2 := card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hDHV, hDUV⟩)
    have h3 := card_union_of_disjoint hDHU
    rw [hUn, hU] at h1; omega
  have hPL_fullB : ∀ p ∈ P, ∀ l ∈ L, B.Adj p l := hUfull u huUexc
  have huH : u ∉ H := Finset.disjoint_right.mp hDHU huUexc
  have huL : u ∉ L := Finset.disjoint_left.mp hDUL huUexc
  have huP : u ∉ P := Finset.disjoint_right.mp (hdisj.mono hPsub hUU) huUexc
  have huQ : u ∉ Q := Finset.disjoint_right.mp (hdisj.mono hQsub hUU) huUexc
  have hDPL := hdisj.mono hPsub hLU; have hDQL := hdisj.mono hQsub hLU
  have hDPH := hdisj.mono hPsub hHU; have hDQH := hdisj.mono hQsub hHU
  -- Show NO weak row exists (for BOTH `L.card = 6` and `L.card = 5`)!
  have hnoweakP : ∀ p ∈ P, 2 ≤ (L.filter (B.Adj p)).card := fun p hp => by
    rw [filter_true_of_mem (fun l hl => hPL_fullB p hp l hl)]; omega
  have hnoweakQ : ∀ q ∈ Q, 2 ≤ (L.filter (R.Adj q)).card := by
    by_cases hV0 : V_exc.card = 0
    · have hL6 : L.card = 6 := by omega
      -- `P × L` is full blue on `5 × 6` -> every `q ∈ Q` sees `≤ 1` blue in `L`, hence `≥ 5` red!
      intro q hq
      have hB1 : (L.filter (B.Adj q)).card ≤ 1 := by
        by_contra hgt
        obtain ⟨l1, hl1, l2, hl2, hl12⟩ := one_lt_card.mp (by omega : 1 < (L.filter (B.Adj q)).card)
        have hpath : HasBipPath (fun (p : P) (l : L) => B.Adj p.1 l.1) 5 ⟨l1, (mem_filter.mp hl1).1⟩ ⟨l2, (mem_filter.mp hl2).1⟩ :=
          bipPath_of_deg_ge_m_and_2 (m := 5) (by decide) hP5 hL6
            (fun p hp => by rw [filter_true_of_mem (fun l hl => hPL_fullB p hp l hl), hL6]; omega)
            (fun l hl => by rw [filter_true_of_mem (fun p hp => hPL_fullB p hp l hl), hP5]; omega)
            (mem_filter.mp hl1).1 (mem_filter.mp hl2).1 hl12
        exact hnoB (bipPath5_with_apex_c12 (mem_filter.mp hl1).1 (mem_filter.mp hl2).1 hDPL
          (Finset.disjoint_right.mp hDPQ hq) (Finset.disjoint_left.mp hDQL hq) hpath (mem_filter.mp hl1).2 (mem_filter.mp hl2).2)
      have := card_filter_R_add_B hRB (S := L) (u := q) fun l hl => hcross q (hQsub hq) l (hLU hl)
      omega
    · obtain ⟨v, hv⟩ := card_pos.mp (by omega : 0 < V_exc.card)
      intro q hq; rw [filter_true_of_mem (fun l hl => hVfull v hv q hq l hl)]; omega
  -- Apply `no_weak_row_HL_green`: red crossing `(pr, qr)`, blue crossing `(pb, qb)`, and `H × L` full green!
  obtain ⟨⟨pr, hprP, qr, hqrQ, hRprqr⟩, ⟨pb, hpbP, qb, hqbQ, hBpbqb⟩, hHL_green⟩ :=
    no_weak_row_HL_green hRB hxA hwA hxw hP5 hQ5 (by omega) hDPQ hPQ hDPH hDPL hDQH hDQL hDHL
      (fun p hp l hl => hcross p (hPsub hp) l (hLU hl)) (fun q hq l hl => hcross q (hQsub hq) l (hLU hl))
      hxwA hnoR hnoB hgoodR hgoodB hLr1 hLb1 hnoweakP hnoweakQ
  let Hu := insert u H
  have hHu6 : Hu.card = 6 := by rw [card_insert_of_notMem huH, hH5]
  by_cases hV0 : V_exc.card = 0
  · -- Subcase 1: `ℓ = 6`, `V_exc = ∅`. Close green `6 × 6` on `Hu × L` (≤ 2 losses, all at `u`)!
    have hL6 : L.card = 6 := by omega
    have hDHuL : Disjoint Hu L := disjoint_insert_left.mpr ⟨huL, hDHL⟩
    have hu_B1 : (L.filter (B.Adj u)).card ≤ 1 := by
      by_contra hgt
      obtain ⟨l1, hl1, l2, hl2, hl12⟩ := one_lt_card.mp (by omega : 1 < (L.filter (B.Adj u)).card)
      have hpath : HasBipPath (fun (p : P) (l : L) => B.Adj p.1 l.1) 5 ⟨l1, (mem_filter.mp hl1).1⟩ ⟨l2, (mem_filter.mp hl2).1⟩ :=
        bipPath_of_deg_ge_m_and_2 (m := 5) (by decide) hP5 hL6
          (fun p hp => by rw [filter_true_of_mem (fun l hl => hPL_fullB p hp l hl), hL6]; omega)
          (fun l hl => by rw [filter_true_of_mem (fun p hp => hPL_fullB p hp l hl), hP5]; omega)
          (mem_filter.mp hl1).1 (mem_filter.mp hl2).1 hl12
      exact hnoB (bipPath5_with_apex_c12 (mem_filter.mp hl1).1 (mem_filter.mp hl2).1 hDPL huP huL hpath
        (mem_filter.mp hl1).2 (mem_filter.mp hl2).2)
    have hregR_QL : RegRect R Q L := by
      refine ⟨fun q hq => ?_, fun l hl => ?_⟩
      · rw [filter_not_R_eq_B hRB (fun l hl => hcross q (hQsub hq) l (hLU hl))]
        by_contra hgt
        obtain ⟨l1, hl1, l2, hl2, hl12⟩ := one_lt_card.mp (by omega : 1 < (L.filter (B.Adj q)).card)
        have hpath : HasBipPath (fun (p : P) (l : L) => B.Adj p.1 l.1) 5 ⟨l1, (mem_filter.mp hl1).1⟩ ⟨l2, (mem_filter.mp hl2).1⟩ :=
          bipPath_of_deg_ge_m_and_2 (m := 5) (by decide) hP5 hL6
            (fun p hp => by rw [filter_true_of_mem (fun l hl => hPL_fullB p hp l hl), hL6]; omega)
            (fun l hl => by rw [filter_true_of_mem (fun p hp => hPL_fullB p hp l hl), hP5]; omega)
            (mem_filter.mp hl1).1 (mem_filter.mp hl2).1 hl12
        exact hnoB (bipPath5_with_apex_c12 (mem_filter.mp hl1).1 (mem_filter.mp hl2).1 hDPL
          (Finset.disjoint_right.mp hDPQ hq) (Finset.disjoint_left.mp hDQL hq) hpath
          (mem_filter.mp hl1).2 (mem_filter.mp hl2).2)
      · have htot := card_filter_R_add_B hRB (S := Q) (u := l) fun q hq => (hcross q (hQsub hq) l (hLU hl)).imp (fun h => h.symm) (fun h => h.symm)
        have hEq : Q.filter (fun q => R.Adj q l) = Q.filter (R.Adj l) := by
          ext q; simp only [mem_filter]; exact ⟨fun ⟨hq, h⟩ => ⟨hq, h.symm⟩, fun ⟨hq, h⟩ => ⟨hq, h.symm⟩⟩
        rw [hEq]; have := hLb1 l hl; omega
    have hu_R1 : (L.filter (R.Adj u)).card ≤ 1 :=
      reg_outside_deg_le_1 hQ5 (by omega) hDQL hregR_QL hnoR huQ huL
    refine green_c12_of_6x6_le4 hcov hHu6 hL6 hDHuL ?_
    have hsub : ((Hu ×ˢ L).filter fun p : V × V => R.Adj p.1 p.2 ∨ B.Adj p.1 p.2) ⊆
        ((L.filter (R.Adj u)) ∪ (L.filter (B.Adj u))).image fun l => (u, l) := by
      intro ⟨a, l⟩ hp; obtain ⟨hm, hRB'⟩ := mem_filter.mp hp; obtain ⟨haHu, hlL⟩ := mem_product.mp hm
      rcases mem_insert.mp haHu with rfl | haH
      · exact mem_image.mpr ⟨l, by rcases hRB' with hR | hB; exact mem_union_left _ (mem_filter.mpr ⟨hlL, hR⟩); exact mem_union_right _ (mem_filter.mpr ⟨hlL, hB⟩), rfl⟩
      · exfalso; rcases hRB' with hR | hB; exact (hHL_green a haH l hlL).1 hR; exact (hHL_green a haH l hlL).2 hB
    exact (card_le_card hsub).trans (card_image_le.trans ((card_union_le _ _).trans (by omega)))
  · -- Subcase 2: `ℓ = 5`, `V_exc = {v}`. Close green `6 × 6` on `(insert u H) × (insert v L)` (≤ 3 losses)!
    obtain ⟨v, hvVexc⟩ := card_pos.mp (by omega : 0 < V_exc.card)
    have hV_eq : V_exc = {v} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hvVexc) (by rw [card_singleton]; omega)).symm
    have hL5 : L.card = 5 := by rw [hV_eq, card_singleton] at hsum12; omega
    have hQL_fullR : ∀ q ∈ Q, ∀ l ∈ L, R.Adj q l := hVfull v hvVexc
    have hvH : v ∉ H := Finset.disjoint_right.mp hDHV hvVexc
    have hvL : v ∉ L := Finset.disjoint_left.mp hDVL hvVexc
    have huv : u ≠ v := fun h => Finset.disjoint_left.mp hDUV huUexc (h ▸ hvVexc)
    have hvP : v ∉ P := Finset.disjoint_right.mp (hdisj.mono hPsub hVU) hvVexc
    have hvQ : v ∉ Q := Finset.disjoint_right.mp (hdisj.mono hQsub hVU) hvVexc
    let Lv := insert v L
    have hLv6 : Lv.card = 6 := by rw [card_insert_of_notMem hvL, hL5]
    have hDHuLv : Disjoint Hu Lv := by
      rw [Finset.disjoint_left]; intro a ha1 ha2
      rcases mem_insert.mp ha1 with rfl | haH <;> rcases mem_insert.mp ha2 with h | haL
      · exact huv h
      · exact huL haL
      · exact hvH (h ▸ haH)
      · exact Finset.disjoint_left.mp hDHL haH haL
    -- 1. `v` has `≤ 1` RED edge into `H` (from `hpaths_uH`)!
    have hv_RH1 : (H.filter (R.Adj v)).card ≤ 1 := by
      by_contra hgt
      obtain ⟨h1, hh1, h2, hh2, hh12⟩ := one_lt_card.mp (by omega : 1 < (H.filter (R.Adj v)).card)
      have hpath := hpaths_uH h1 (mem_insert_of_mem (mem_filter.mp hh1).1) h2 (mem_insert_of_mem (mem_filter.mp hh2).1) hh12
      exact hnoR (bipPath5_with_apex_c12 (mem_insert_of_mem (mem_filter.mp hh1).1) (mem_insert_of_mem (mem_filter.mp hh2).1)
        (disjoint_insert_right.mpr ⟨huP, hDPH⟩) hvP (by simp [huv.symm, hvH]) hpath
        (mem_filter.mp hh1).2 (mem_filter.mp hh2).2)
    -- 2. `u` has `≤ 1` BLUE edge into `L` (from `RegRect B P Lv`)!
    have hu_BL1 : (L.filter (B.Adj u)).card ≤ 1 := by
      have hv_BP4 : 4 ≤ (P.filter fun p => B.Adj p v).card := by
        have htot := card_filter_R_add_B hRB (S := P) (u := v) fun p hp => (hcross p (hPsub hp) v (hVU hvVexc)).imp (fun h => h.symm) (fun h => h.symm)
        have hEq : P.filter (fun p => B.Adj p v) = P.filter (B.Adj v) := by
          ext p; simp only [mem_filter]; exact ⟨fun ⟨hp, h⟩ => ⟨hp, h.symm⟩, fun ⟨hp, h⟩ => ⟨hp, h.symm⟩⟩
        rw [hEq]; have := (hVdeg v hvVexc).1; omega
      have hregB_PLv : RegRect B P Lv := by
        refine ⟨fun p hp => ?_, fun y hy => ?_⟩
        · have hsub : Lv.filter (fun y => ¬ B.Adj p y) ⊆ {v} := fun y hy => by
            rw [mem_singleton]; rcases mem_insert.mp (mem_filter.mp hy).1 with rfl | hyL
            · rfl
            · exact ((mem_filter.mp hy).2 (hPL_fullB p hp y hyL)).elim
          exact (card_le_card hsub).trans (by simp)
        · rcases mem_insert.mp hy with rfl | hyL
          · omega
          · rw [filter_true_of_mem (fun p hp => hPL_fullB p hp y hyL), hP5]; omega
      have h1 : (Lv.filter (B.Adj u)).card ≤ 1 :=
        reg_outside_deg_le_1 hP5 (by rw [card_insert_of_notMem hvL, hL5]) (disjoint_insert_right.mpr ⟨hvP, hDPL⟩) hregB_PLv hnoB huP (by simp [huv, huL])
      exact (card_le_card fun l hl => mem_filter.mpr ⟨mem_insert_of_mem (mem_filter.mp hl).1, (mem_filter.mp hl).2⟩).trans h1
    -- 3. `v` has ZERO BLUE edges into `H` (using blue crossing `pb - qb` + 5-path in `Q × H` + 5-path `pb - l1 - p1 - l2 - p2 - v`)!
    have hv_BH0 : ∀ h ∈ H, ¬ B.Adj h v := by
      intro hstar hhstar hBhv
      obtain ⟨q1, q2, h1, h2, hq1Q, hq2Q, hndQ, hh1H, hh2H, hndH, e0, e1, e2, e3, e4⟩ :=
        row_to_label_path_5_in_H hQ5 hgoodB hqbQ hhstar
      have hv_BP4 : 4 ≤ (P.filter (B.Adj v)).card := by
        have htot := card_filter_R_add_B hRB (S := P) (u := v) fun p hp => (hcross p (hPsub hp) v (hVU hvVexc)).imp (fun h => h.symm) (fun h => h.symm)
        have := (hVdeg v hvVexc).1; omega
      have hp2_pos : 0 < ((P.filter (B.Adj v)).erase pb).card := by
        by_cases hm : pb ∈ P.filter (B.Adj v); rw [card_erase_of_mem hm]; omega; rw [erase_eq_of_notMem hm]; omega
      obtain ⟨p2, hp2⟩ := card_pos.mp hp2_pos
      have hp2b := (mem_erase.mp hp2).1; have hp2P := (mem_filter.mp (mem_erase.mp hp2).2).1; have hBp2v := (mem_filter.mp (mem_erase.mp hp2).2).2.symm
      obtain ⟨p1, hp1⟩ := card_pos.mp (by rw [card_erase_of_mem (mem_erase.mpr ⟨hp2b, hp2P⟩), card_erase_of_mem hpbP, hP5]; omega : 0 < ((P.erase pb).erase p2).card)
      have hp12 := (mem_erase.mp hp1).1; have hp1b := (mem_erase.mp (erase_subset _ _ hp1)).1; have hp1P := erase_subset _ _ (erase_subset _ _ hp1)
      obtain ⟨l1, hl1L, l2, hl2L, hl12⟩ := one_lt_card.mp (by omega : 1 < L.card)
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true] at hndQ hndH
      obtain ⟨⟨hqb1, hqb2⟩, hq12⟩ := hndQ
      obtain ⟨⟨hh12, hh1s⟩, hh2s⟩ := hndH
      have hPQ' : ∀ a ∈ P, ∀ b ∈ Q, a ≠ b := fun a ha b hb h => Finset.disjoint_left.mp hDPQ ha (h ▸ hb)
      have hPH' : ∀ a ∈ P, ∀ b ∈ H, a ≠ b := fun a ha b hb h => Finset.disjoint_left.mp hDPH ha (h ▸ hb)
      have hPL' : ∀ a ∈ P, ∀ b ∈ L, a ≠ b := fun a ha b hb h => Finset.disjoint_left.mp hDPL ha (h ▸ hb)
      have hQH' : ∀ a ∈ Q, ∀ b ∈ H, a ≠ b := fun a ha b hb h => Finset.disjoint_left.mp hDQH ha (h ▸ hb)
      have hQL' : ∀ a ∈ Q, ∀ b ∈ L, a ≠ b := fun a ha b hb h => Finset.disjoint_left.mp hDQL ha (h ▸ hb)
      have hHL' : ∀ a ∈ H, ∀ b ∈ L, a ≠ b := fun a ha b hb h => Finset.disjoint_left.mp hDHL ha (h ▸ hb)
      have hvP' : ∀ a ∈ P, a ≠ v := fun a ha h => hvP (h ▸ ha)
      have hvQ' : ∀ a ∈ Q, a ≠ v := fun a ha h => hvQ (h ▸ ha)
      have hvH' : ∀ a ∈ H, a ≠ v := fun a ha h => hvH (h ▸ ha)
      have hvL' : ∀ a ∈ L, a ≠ v := fun a ha h => hvL (h ▸ ha)
      apply hnoB
      refine cycle12_of_12 qb h1 q1 h2 q2 hstar v p2 l2 p1 l1 pb ?_
        e0 e1.symm e2 e3.symm e4 hBhv hBp2v.symm (hPL_fullB p2 hp2P l2 hl2L) (hPL_fullB p1 hp1P l2 hl2L).symm
        (hPL_fullB p1 hp1P l1 hl1L) (hPL_fullB pb hpbP l1 hl1L).symm hBpbqb
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
      exact ⟨⟨hQH' qb hqbQ h1 hh1H, hqb1, hQH' qb hqbQ h2 hh2H, hqb2, hQH' qb hqbQ hstar hhstar, hvQ' qb hqbQ,
          (hPQ' p2 hp2P qb hqbQ).symm, hQL' qb hqbQ l2 hl2L, (hPQ' p1 hp1P qb hqbQ).symm, hQL' qb hqbQ l1 hl1L, (hPQ' pb hpbP qb hqbQ).symm⟩,
        ⟨(hQH' q1 hq1Q h1 hh1H).symm, hh12, (hQH' q2 hq2Q h1 hh1H).symm, hh1s, hvH' h1 hh1H,
          (hPH' p2 hp2P h1 hh1H).symm, hHL' h1 hh1H l2 hl2L, (hPH' p1 hp1P h1 hh1H).symm, hHL' h1 hh1H l1 hl1L, (hPH' pb hpbP h1 hh1H).symm⟩,
        ⟨hQH' q1 hq1Q h2 hh2H, hq12, hQH' q1 hq1Q hstar hhstar, hvQ' q1 hq1Q,
          (hPQ' p2 hp2P q1 hq1Q).symm, hQL' q1 hq1Q l2 hl2L, (hPQ' p1 hp1P q1 hq1Q).symm, hQL' q1 hq1Q l1 hl1L, (hPQ' pb hpbP q1 hq1Q).symm⟩,
        ⟨(hQH' q2 hq2Q h2 hh2H).symm, hh2s, hvH' h2 hh2H, (hPH' p2 hp2P h2 hh2H).symm, hHL' h2 hh2H l2 hl2L,
          (hPH' p1 hp1P h2 hh2H).symm, hHL' h2 hh2H l1 hl1L, (hPH' pb hpbP h2 hh2H).symm⟩,
        ⟨hQH' q2 hq2Q hstar hhstar, hvQ' q2 hq2Q, (hPQ' p2 hp2P q2 hq2Q).symm, hQL' q2 hq2Q l2 hl2L,
          (hPQ' p1 hp1P q2 hq2Q).symm, hQL' q2 hq2Q l1 hl1L, (hPQ' pb hpbP q2 hq2Q).symm⟩,
        ⟨hvH' hstar hhstar, (hPH' p2 hp2P hstar hhstar).symm, hHL' hstar hhstar l2 hl2L,
          (hPH' p1 hp1P hstar hhstar).symm, hHL' hstar hhstar l1 hl1L, (hPH' pb hpbP hstar hhstar).symm⟩,
        ⟨(hvP' p2 hp2P).symm, (hvL' l2 hl2L).symm, (hvP' p1 hp1P).symm, (hvL' l1 hl1L).symm, (hvP' pb hpbP).symm⟩,
        ⟨hPL' p2 hp2P l2 hl2L, hp12.symm, hPL' p2 hp2P l1 hl1L, hp2b⟩,
        ⟨(hPL' p1 hp1P l2 hl2L).symm, hl12.symm, (hPL' pb hpbP l2 hl2L).symm⟩,
        ⟨hPL' p1 hp1P l1 hl1L, hp1b⟩,
        (hPL' pb hpbP l1 hl1L).symm⟩
    -- 4. `u` has ZERO RED edges into `L` (using red crossing `pr - qr` + 5-path `qr - l1 - q1 - l2 - q2 - l*` + 5-path `pr - h1 - p1 - h2 - p2 - u`)!
    have hu_RL0 : ∀ l ∈ L, ¬ R.Adj u l := by
      intro lstar hlstar hRul
      -- `pr - h1 - p1 - h2 - p2 - u` in `P × H`:
      have hu_RP2 : 2 ≤ (P.filter (R.Adj u)).card := (hUdeg u huUexc).1
      have hp2_pos : 0 < ((P.filter (R.Adj u)).erase pr).card := by
        by_cases hm : pr ∈ P.filter (R.Adj u); rw [card_erase_of_mem hm]; omega; rw [erase_eq_of_notMem hm]; omega
      obtain ⟨p2, hp2⟩ := card_pos.mp hp2_pos
      have hp2r := (mem_erase.mp hp2).1; have hp2P := (mem_filter.mp (mem_erase.mp hp2).2).1; have hRp2u := (mem_filter.mp (mem_erase.mp hp2).2).2.symm
      obtain ⟨p1, hp1⟩ := card_pos.mp (by rw [card_erase_of_mem (mem_erase.mpr ⟨hp2r, hp2P⟩), card_erase_of_mem hprP, hP5]; omega : 0 < ((P.erase pr).erase p2).card)
      have hp12 := (mem_erase.mp hp1).1; have hp1r := (mem_erase.mp (erase_subset _ _ hp1)).1; have hp1P := erase_subset _ _ (erase_subset _ _ hp1)
      have hHpair : ∃ h1 h2 : V, h1 ∈ H ∧ h2 ∈ H ∧ h1 ≠ h2 ∧ R.Adj pr h1 ∧ R.Adj p1 h1 ∧ R.Adj p1 h2 ∧ R.Adj p2 h2 := by
        rcases hgoodR with ⟨hH6, _⟩ | ⟨_, hmiss1⟩ | ⟨_, pdef, _, hfull, hpdef_deg⟩
        · omega
        · have hgap4 : ∀ a ∈ P, ∀ b ∈ P, 4 ≤ (H.filter fun h => R.Adj a h ∧ R.Adj b h).card := fun a ha b hb => by
            have htot := Finset.card_filter_add_card_filter_not (s := H) (p := fun h => R.Adj a h ∧ R.Adj b h)
            have hle : (H.filter fun h => ¬ (R.Adj a h ∧ R.Adj b h)).card ≤ ((P ×ˢ H).filter fun e : V × V => ¬ R.Adj e.1 e.2).card := by
              refine card_le_card_of_injOn (fun h => if R.Adj a h then (b, h) else (a, h)) ?_ ?_
              · intro h hh; obtain ⟨hhH, hn⟩ := mem_filter.mp (mem_coe.mp hh); rw [mem_coe]; dsimp only
                by_cases hA : R.Adj a h; rw [ite_eq_left hA]; exact mem_filter.mpr ⟨mem_product.mpr ⟨hb, hhH⟩, fun hB => hn ⟨hA, hB⟩⟩
                rw [ite_eq_right hA]; exact mem_filter.mpr ⟨mem_product.mpr ⟨ha, hhH⟩, hA⟩
              · intro x1 _ x2 _ hEq; dsimp only at hEq; have h2 := congrArg Prod.snd hEq; split_ifs at h2 <;> exact h2
            omega
          obtain ⟨h1, hh1⟩ := card_pos.mp (by have := hgap4 pr hprP p1 hp1P; omega : 0 < (H.filter fun h => R.Adj pr h ∧ R.Adj p1 h).card)
          obtain ⟨h2, hh2⟩ := card_pos.mp (by
            have h := hgap4 p1 hp1P p2 hp2P
            have h1' : (H.filter fun h => R.Adj p1 h ∧ R.Adj p2 h).card - 1 ≤ ((H.filter fun h => R.Adj p1 h ∧ R.Adj p2 h).erase h1).card := by
              by_cases hm : h1 ∈ H.filter fun h => R.Adj p1 h ∧ R.Adj p2 h; rw [card_erase_of_mem hm]; rw [erase_eq_of_notMem hm]; omega
            omega : 0 < ((H.filter fun h => R.Adj p1 h ∧ R.Adj p2 h).erase h1).card)
          exact ⟨h1, h2, (mem_filter.mp hh1).1, (mem_filter.mp (mem_erase.mp hh2).2).1, (mem_erase.mp hh2).1.symm,
            (mem_filter.mp hh1).2.1, (mem_filter.mp hh1).2.2, (mem_filter.mp (mem_erase.mp hh2).2).2.1, (mem_filter.mp (mem_erase.mp hh2).2).2.2⟩
        · obtain ⟨h1, hh1, h2, hh2, hh12⟩ := one_lt_card.mp (by omega : 1 < (H.filter (R.Adj pdef)).card)
          have hh1H := (mem_filter.mp hh1).1; have hda := (mem_filter.mp hh1).2
          have hh2H := (mem_filter.mp hh2).1; have hdb := (mem_filter.mp hh2).2
          have hall1 : ∀ p ∈ P, R.Adj p h1 := fun p hp => by by_cases h : p = pdef; exact h ▸ hda; exact hfull p hp h h1 hh1H
          have hall2 : ∀ p ∈ P, R.Adj p h2 := fun p hp => by by_cases h : p = pdef; exact h ▸ hdb; exact hfull p hp h h2 hh2H
          exact ⟨h1, h2, hh1H, hh2H, hh12, hall1 pr hprP, hall1 p1 hp1P, hall2 p1 hp1P, hall2 p2 hp2P⟩
      obtain ⟨h1, h2, hh1H, hh2H, hh12, e0, e1, e2, e3⟩ := hHpair
      obtain ⟨q1, hq1', q2, hq2', hq12⟩ := one_lt_card.mp (by rw [card_erase_of_mem hqrQ, hQ5]; omega : 1 < (Q.erase qr).card)
      have hq1Q := erase_subset _ _ hq1'; have hq1r := (mem_erase.mp hq1').1
      have hq2Q := erase_subset _ _ hq2'; have hq2r := (mem_erase.mp hq2').1
      obtain ⟨l1, hl1', l2, hl2', hl12⟩ := one_lt_card.mp (by rw [card_erase_of_mem hlstar, hL5]; omega : 1 < (L.erase lstar).card)
      have hl1L := erase_subset _ _ hl1'; have hl1s := (mem_erase.mp hl1').1
      have hl2L := erase_subset _ _ hl2'; have hl2s := (mem_erase.mp hl2').1
      have hPQ' : ∀ a ∈ P, ∀ b ∈ Q, a ≠ b := fun a ha b hb h => Finset.disjoint_left.mp hDPQ ha (h ▸ hb)
      have hPH' : ∀ a ∈ P, ∀ b ∈ H, a ≠ b := fun a ha b hb h => Finset.disjoint_left.mp hDPH ha (h ▸ hb)
      have hPL' : ∀ a ∈ P, ∀ b ∈ L, a ≠ b := fun a ha b hb h => Finset.disjoint_left.mp hDPL ha (h ▸ hb)
      have hQH' : ∀ a ∈ Q, ∀ b ∈ H, a ≠ b := fun a ha b hb h => Finset.disjoint_left.mp hDQH ha (h ▸ hb)
      have hQL' : ∀ a ∈ Q, ∀ b ∈ L, a ≠ b := fun a ha b hb h => Finset.disjoint_left.mp hDQL ha (h ▸ hb)
      have hHL' : ∀ a ∈ H, ∀ b ∈ L, a ≠ b := fun a ha b hb h => Finset.disjoint_left.mp hDHL ha (h ▸ hb)
      have huP' : ∀ a ∈ P, a ≠ u := fun a ha h => huP (h ▸ ha)
      have huQ' : ∀ a ∈ Q, a ≠ u := fun a ha h => huQ (h ▸ ha)
      have huH' : ∀ a ∈ H, a ≠ u := fun a ha h => huH (h ▸ ha)
      have huL' : ∀ a ∈ L, a ≠ u := fun a ha h => huL (h ▸ ha)
      apply hnoR
      refine cycle12_of_12 pr h1 p1 h2 p2 u lstar q2 l2 q1 l1 qr ?_
        e0 e1.symm e2 e3.symm hRp2u hRul (hQL_fullR q2 hq2Q lstar hlstar).symm (hQL_fullR q2 hq2Q l2 hl2L)
        (hQL_fullR q1 hq1Q l2 hl2L).symm (hQL_fullR q1 hq1Q l1 hl1L) (hQL_fullR qr hqrQ l1 hl1L).symm hRprqr.symm
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
      exact ⟨⟨hPH' pr hprP h1 hh1H, hp1r.symm, hPH' pr hprP h2 hh2H, hp2r.symm, huP' pr hprP, hPL' pr hprP lstar hlstar,
          hPQ' pr hprP q2 hq2Q, hPL' pr hprP l2 hl2L, hPQ' pr hprP q1 hq1Q, hPL' pr hprP l1 hl1L, hPQ' pr hprP qr hqrQ⟩,
        ⟨(hPH' p1 hp1P h1 hh1H).symm, hh12, (hPH' p2 hp2P h1 hh1H).symm, huH' h1 hh1H, hHL' h1 hh1H lstar hlstar,
          (hQH' q2 hq2Q h1 hh1H).symm, hHL' h1 hh1H l2 hl2L, (hQH' q1 hq1Q h1 hh1H).symm, hHL' h1 hh1H l1 hl1L, (hQH' qr hqrQ h1 hh1H).symm⟩,
        ⟨hPH' p1 hp1P h2 hh2H, hp12, huP' p1 hp1P, hPL' p1 hp1P lstar hlstar, hPQ' p1 hp1P q2 hq2Q,
          hPL' p1 hp1P l2 hl2L, hPQ' p1 hp1P q1 hq1Q, hPL' p1 hp1P l1 hl1L, hPQ' p1 hp1P qr hqrQ⟩,
        ⟨(hPH' p2 hp2P h2 hh2H).symm, huH' h2 hh2H, hHL' h2 hh2H lstar hlstar, (hQH' q2 hq2Q h2 hh2H).symm,
          hHL' h2 hh2H l2 hl2L, (hQH' q1 hq1Q h2 hh2H).symm, hHL' h2 hh2H l1 hl1L, (hQH' qr hqrQ h2 hh2H).symm⟩,
        ⟨huP' p2 hp2P, hPL' p2 hp2P lstar hlstar, hPQ' p2 hp2P q2 hq2Q, hPL' p2 hp2P l2 hl2L,
          hPQ' p2 hp2P q1 hq1Q, hPL' p2 hp2P l1 hl1L, hPQ' p2 hp2P qr hqrQ⟩,
        ⟨(huL' lstar hlstar).symm, (huQ' q2 hq2Q).symm, (huL' l2 hl2L).symm, (huQ' q1 hq1Q).symm, (huL' l1 hl1L).symm, (huQ' qr hqrQ).symm⟩,
        ⟨(hQL' q2 hq2Q lstar hlstar).symm, hl2s.symm, (hQL' q1 hq1Q lstar hlstar).symm, hl1s.symm, (hQL' qr hqrQ lstar hlstar).symm⟩,
        ⟨hQL' q2 hq2Q l2 hl2L, hq12.symm, hQL' q2 hq2Q l1 hl1L, hq2r⟩,
        ⟨(hQL' q1 hq1Q l2 hl2L).symm, hl12.symm, (hQL' qr hqrQ l2 hl2L).symm⟩,
        ⟨hQL' q1 hq1Q l1 hl1L, hq1r⟩,
        (hQL' qr hqrQ l1 hl1L).symm⟩
    -- Count total nongreen edges on `Hu × Lv`: at most `1 (H×{v}) + 1 ({u}×L) + 1 ({(u,v)}) = 3 ≤ 4`!
    refine green_c12_of_6x6_le4 hcov hHu6 hLv6 hDHuLv ?_
    have hsub : ((Hu ×ˢ Lv).filter fun p : V × V => R.Adj p.1 p.2 ∨ B.Adj p.1 p.2) ⊆
        ((H.filter (R.Adj v)).image fun h => (h, v)) ∪
        ((L.filter (B.Adj u)).image fun l => (u, l)) ∪ {(u, v)} := by
      intro ⟨a, b⟩ hp; obtain ⟨hm, hRB'⟩ := mem_filter.mp hp; obtain ⟨haHu, hbLv⟩ := mem_product.mp hm
      rcases mem_insert.mp haHu with rfl | haH <;> rcases mem_insert.mp hbLv with rfl | hbL
      · exact mem_union_right _ (mem_singleton_self _)
      · exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨b, mem_filter.mpr ⟨hbL, hRB'.resolve_left (hu_RL0 b hbL)⟩, rfl⟩))
      · exact mem_union_left _ (mem_union_left _ (mem_image.mpr ⟨a, mem_filter.mpr ⟨haH, (hRB'.resolve_right (hv_BH0 a haH)).symm⟩, rfl⟩))
      · exfalso; rcases hRB' with hR | hB; exact (hHL_green a haH b hbL).1 hR; exact (hHL_green a haH b hbL).2 hB
    have hle := (card_le_card hsub).trans (card_union_le _ _)
    have hle2 := card_union_le ((H.filter (R.Adj v)).image fun h => (h, v)) ((L.filter (B.Adj u)).image fun l => (u, l))
    have hc1 : ((H.filter (R.Adj v)).image fun h => (h, v)).card ≤ 1 := card_image_le.trans hv_RH1
    have hc2 : ((L.filter (B.Adj u)).image fun l => (u, l)).card ≤ 1 := card_image_le.trans hu_BL1
    have hc3 : ({(u, v)} : Finset (V × V)).card = 1 := card_singleton _
    omega

/-- Combine Section 7.3 propagation and Section 7.4/7.6 case splits from a fixed `SelectionOutcome`. -/
private lemma host_TwoHole14_of_selection {R B G : SimpleGraph V}
    (hcov : ∀ u v : V, u ≠ v → R.Adj u v ∨ B.Adj u v ∨ G.Adj u v)
    (hRB : Disjoint R B) {A U : Finset V} {x w z : V}
    (hU : U.card = 12) (hdisj : Disjoint (insert x (insert w A)) U)
    (hxA : x ∉ A) (hwA : w ∉ A) (hxw : x ≠ w) (hzU : z ∉ U) (hzRows : z ∉ insert x (insert w A))
    (hcross : ∀ r ∈ insert x (insert w A), ∀ y ∈ U, R.Adj r y ∨ B.Adj r y)
    (hxwA : ∀ a ∈ A, (R.Adj x a ∨ B.Adj x a) ∧ (R.Adj w a ∨ B.Adj w a))
    (hG54 : edgeCountIn G (insert z U) ≤ 54)
    (hnoR : ¬ (cycleGraph 12 ⊑ R)) (hnoB : ¬ (cycleGraph 12 ⊑ B))
    (hsel : SelectionOutcome R B (insert x (insert w A)) U) :
    cycleGraph 12 ⊑ G := by
  obtain ⟨P, Q, H, U_exc, V_exc, L, hP5, hQ5, hDPQ, hPQ, hHU, hUU, hVU, hLU,
    hDHU, hDHV, hDHL, hDUV, hDUL, hDVL, hUn, ⟨hH5, hH7⟩, hU1, hV1, hL3,
    _, hUdeg, hVdeg, hLdeg, hgoodR, hgoodB, hUfull, hVfull, hH5_ext⟩ :=
    twohole_propagate hcov hRB hU hdisj hzU hzRows hcross hG54 hnoR hnoB hsel
  have hPsub : P ⊆ insert x (insert w A) := hPQ ▸ subset_union_left
  have hQsub : Q ⊆ insert x (insert w A) := hPQ ▸ subset_union_right
  have hLr1 : ∀ l ∈ L, (P.filter (R.Adj l)).card ≤ 1 := fun l hl => (hLdeg l hl).1
  have hLb1 : ∀ l ∈ L, (Q.filter (B.Adj l)).card ≤ 1 := fun l hl => (hLdeg l hl).2
  by_cases h7 : H.card = 7
  · have hregR : RegRect R P H := by rcases hgoodR with ⟨_, h⟩ | ⟨h5, _⟩ | ⟨h5, _⟩; exact h; omega; omega
    have hregB : RegRect B Q H := by rcases hgoodB with ⟨_, h⟩ | ⟨h5, _⟩ | ⟨h5, _⟩; exact h; omega; omega
    exact case_h7 hcov hRB hU hdisj hxA hwA hxw hzU hzRows hcross hxwA hnoR hnoB
      hP5 hQ5 hDPQ hPQ hHU hLU hDHL hUn h7 hL3 hregR hregB hLr1 hLb1 hUfull hVfull
  · by_cases h6 : H.card = 6
    · have hregR : RegRect R P H := by rcases hgoodR with ⟨_, h⟩ | ⟨h5, _⟩ | ⟨h5, _⟩; exact h; omega; omega
      have hregB : RegRect B Q H := by rcases hgoodB with ⟨_, h⟩ | ⟨h5, _⟩ | ⟨h5, _⟩; exact h; omega; omega
      have hL_le6 : L.card ≤ 6 := by
        have h1 := card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hDHL, hDUL⟩, hDVL⟩)
        have h2 := card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hDHV, hDUV⟩)
        have h3 := card_union_of_disjoint hDHU
        rw [hUn, hU] at h1; omega
      by_cases hL6 : L.card = 6
      · exact case_h6_l6 hcov hRB hxA hwA hxw hP5 hQ5 h6 hL6 hDPQ hPQ
          (hdisj.mono hPsub hHU) (hdisj.mono hPsub hLU) (hdisj.mono hQsub hHU) (hdisj.mono hQsub hLU) hDHL
          (fun p hp l hl => hcross p (hPsub hp) l (hLU hl)) (fun q hq l hl => hcross q (hQsub hq) l (hLU hl))
          hxwA hnoR hnoB hregR hregB hLr1 hLb1
      · exact case_h6_lt6 hcov hRB hU hdisj hxA hwA hxw hcross hxwA hnoR hnoB
          hP5 hQ5 hDPQ hPQ hHU hUU hVU hLU hDHU hDHV hDHL hDUV hDUL hDVL hUn h6 hU1 hV1 hL3 (by omega)
          hregR hregB hUdeg hVdeg hLr1 hLb1 hUfull hVfull
    · have h5 : H.card = 5 := by omega
      obtain ⟨u, huUexc, hpaths_uH, _⟩ := hH5_ext h5
      exact case_h5 hcov hRB hU hdisj hxA hwA hxw hcross hxwA hnoR hnoB
        hP5 hQ5 hDPQ hPQ hHU hUU hVU hLU hDHU hDHV hDHL hDUV hDUL hDVL hUn h5 hU1 hV1
        huUexc hgoodR hgoodB hUdeg hVdeg hLr1 hLb1 hUfull hVfull hpaths_uH

end
end TwoHoleCases

/-! ## Section 6: Main Theorem `host_TwoHole14` (§7 and §7.6) -/

/-- **Distinct-Root Two-Hole Theorem at Order 14 (Section 7):**
    Given ten rows `A ∪ {x, w}` (`|A| = 8`) complete in `R ∪ B` to twelve intact labels `U`,
    with `x, w` complete in `R ∪ B` to `A`, and `z ∉ A ∪ {x, w} ∪ U` with at most `54` green
    edges inside `insert z U` (so at least `24` red-or-blue internal pairs), forces a
    monochromatic `C_{12}` in `R`, `B`, or `G`. -/
theorem host_TwoHole14 {V : Type*} [Fintype V] [DecidableEq V]
    {R B G : SimpleGraph V} [DecidableRel R.Adj] [DecidableRel B.Adj] [DecidableRel G.Adj]
    (hcov : ∀ u v : V, u ≠ v → R.Adj u v ∨ B.Adj u v ∨ G.Adj u v)
    (hRB : Disjoint R B)
    {A U : Finset V} {x w z : V}
    (hA : A.card = 8) (hU : U.card = 12) (hDAU : Disjoint A U)
    (hxA : x ∉ A) (hwA : w ∉ A) (hxw : x ≠ w)
    (hxU : x ∉ U) (hwU : w ∉ U) (hzU : z ∉ U)
    (hzA : z ∉ A) (hzx : z ≠ x) (hzw : z ≠ w)
    (hAU : ∀ a ∈ A, ∀ u ∈ U, R.Adj a u ∨ B.Adj a u)
    (hxwU : ∀ u ∈ U, (R.Adj x u ∨ B.Adj x u) ∧ (R.Adj w u ∨ B.Adj w u))
    (hxwA : ∀ a ∈ A, (R.Adj x a ∨ B.Adj x a) ∧ (R.Adj w a ∨ B.Adj w a))
    (hG54 : edgeCountIn G (insert z U) ≤ 54) :
    cycleGraph 12 ⊑ R ∨ cycleGraph 12 ⊑ B ∨ cycleGraph 12 ⊑ G := by
  by_cases hR : cycleGraph 12 ⊑ R
  · exact Or.inl hR
  by_cases hB : cycleGraph 12 ⊑ B
  · exact Or.inr (Or.inl hB)
  right; right
  let Rows := insert x (insert w A)
  have hRows10 : Rows.card = 10 := by
    rw [card_insert_of_notMem (by simp [hxw, hxA]), card_insert_of_notMem hwA, hA]
  have hdisj : Disjoint Rows U :=
    disjoint_insert_left.mpr ⟨hxU, disjoint_insert_left.mpr ⟨hwU, hDAU⟩⟩
  have hzRows : z ∉ Rows := by simp [Rows, hzx, hzw, hzA]
  have hcross : ∀ r ∈ Rows, ∀ u ∈ U, R.Adj r u ∨ B.Adj r u := by
    intro r hr u hu
    rcases mem_insert.mp hr with rfl | hr'
    · exact (hxwU u hu).1
    · rcases mem_insert.mp hr' with rfl | hrA
      · exact (hxwU u hu).2
      · exact hAU r hrA u hu
  have hG54' : @edgeCountIn V G (fun a b => Classical.propDecidable (G.Adj a b)) (insert z U) ≤ 54 := by
    convert hG54
  rcases twohole_selection hRB hRows10 hU hdisj hcross hR hB with hselRB | hselBR
  · exact host_TwoHole14_of_selection hcov hRB hU hdisj hxA hwA hxw hzU hzRows hcross hxwA hG54' hR hB hselRB
  · exact host_TwoHole14_of_selection
      (fun u v h => by rcases hcov u v h with h1 | h2 | h3; exact Or.inr (Or.inl h1); exact Or.inl h2; exact Or.inr (Or.inr h3))
      hRB.symm hU hdisj hxA hwA hxw hzU hzRows
      (fun r hr u hu => (hcross r hr u hu).symm)
      (fun a ha => ⟨(hxwA a ha).1.symm, (hxwA a ha).2.symm⟩)
      hG54' hB hR hselBR

end C1
