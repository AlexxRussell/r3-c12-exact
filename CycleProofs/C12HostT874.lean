module

public import CycleProofs.C12HostT874Blue
public import CycleProofs.C12HostT874PortsK8
public import CycleProofs.C12HostT874Core11
public import CycleProofs.C12HostT874Core10
public import CycleProofs.C12HostT874Core89
public import CycleProofs.C12HostT874Small
public import CycleProofs.C12CertT874

@[expose] public section

/-!
# C12HostT874: Unconditional Tripartite Theorem `T(8, 7, 4) -> (C_{12}, C_{12})` (Section 10)

Thin assembly proving `C1.host_T874`: every red-blue 2-colouring of the complete tripartite graph
`K(8, 7, 4)` contains a monochromatic 12-cycle.

Imports the six verified Section 10 shards plus the Section 10.3 long-block certificate `C12CertT874`:
- `C12HostT874Blue`: §10.1 bipartite 6x6 closure, §10.6.1 blue finishes, cut test, tripartite bridge
  connection, 19-vertex central block decomposition (`t874_central_block`), and `T874ShortCtx`.
- `C12HostT874PortsK8`: §10.2 five-port elimination, §10.4 `K_8` / deg-5 remainder, §10.5 five-ear
  and core containment (`t874_core_in_longest_cycle`, `t874_core_bounds`).
- `C12HostT874Core11`: §10.5.1 eleven-core elimination (`t874_no_core11`).
- `C12HostT874Core10`: §10.5.2 ten-core elimination (`t874_no_core10`).
- `C12HostT874Core89`: §10.5.3 + §10.6.2 nine-core (`t874_no_core9`) and §10.6.3 eight-core (`t874_no_core8`).
- `C12HostT874Small`: §10.6.4 nine small cores `{17, 18, 19} x {0, 6, 7}` (`t874_no_small_core`).
-/

namespace C1

open Finset SimpleGraph

noncomputable section
open scoped Classical

/-- Majority-colour contradiction on a 19-vertex tripartite host `V = A1 ⊔ A2 ⊔ A3` (`8, 7, 4`)
    with `58 ≤ edgeCountIn R univ` and no within-part `R`-edges. -/
private lemma host_T874_major {V : Type*} [Fintype V] [DecidableEq V]
    {R B : SimpleGraph V} [DecidableRel R.Adj] [DecidableRel B.Adj]
    (hRB : Disjoint R B) {A1 A2 A3 : Finset V}
    (hT : CompleteTripartiteOn R B A1 A2 A3) (hU : A1 ∪ A2 ∪ A3 = univ)
    (h1 : A1.card = 8) (h2 : A2.card = 7) (h3 : A3.card = 4)
    (hnoR1 : ∀ u ∈ A1, ∀ v ∈ A1, ¬ R.Adj u v)
    (hnoR2 : ∀ u ∈ A2, ∀ v ∈ A2, ¬ R.Adj u v)
    (hnoR3 : ∀ u ∈ A3, ∀ v ∈ A3, ¬ R.Adj u v)
    (hnoR12 : ¬ (cycleGraph 12 ⊑ R)) (hnoB12 : ¬ (cycleGraph 12 ⊑ B))
    (hE58 : 58 ≤ edgeCountIn R univ) :
    False := by
  obtain ⟨R', B', H, Small, _, _, hR'B', hT', hno1', hno2', hno3', hnoR'12, hnoB'12,
      hH12, h2cR', hSmall_props, hSmall_pair, hSmall_cov, hSmall_noH, hSmall_noCross,
      hfloor, hbag_le⟩ :=
    t874_central_block hRB hT hU h1 h2 h3 hnoR1 hnoR2 hnoR3 hnoR12 hnoB12 hE58
  have hHsub : H ⊆ A1 ∪ A2 ∪ A3 := hU ▸ subset_univ H
  have hdeg_out : ∀ v ∈ (A1 ∪ A2 ∪ A3) \ H, degIn R' H v ≤ 1 := by
    intro v hv
    obtain ⟨hv19, hvNH⟩ := mem_sdiff.mp hv
    rw [← hSmall_cov] at hv19
    obtain ⟨r, hrH, hvr⟩ := mem_biUnion.mp ((mem_union.mp hv19).resolve_left hvNH)
    have hsub : H.filter (R'.Adj v) ⊆ {r} := fun y hy => by
      obtain ⟨hyH, hadj⟩ := mem_filter.mp hy
      by_contra hne
      exact hSmall_noH r hrH v hvr y (mem_erase.mpr ⟨fun h => hne (mem_singleton.mpr h), hyH⟩) hadj
    exact (card_le_card hsub).trans (by simp)
  by_cases hlong : ∃ L, 13 ≤ L ∧ HasCycleIn R' H L
  · obtain ⟨L, hL13, hcyc⟩ := hlong
    have hH13 : 13 ≤ H.card := by
      obtain ⟨f, hfinj, hfmem, _⟩ := hcyc
      calc 13 ≤ L := hL13
        _ = (univ.image f).card := by rw [card_image_of_injective _ hfinj, card_univ, Fintype.card_fin]
        _ ≤ H.card := card_le_card fun z hz => by obtain ⟨i, _, rfl⟩ := mem_image.mp hz; exact hfmem i
    have hno12H : ¬ HasCycleIn R' H 12 := fun h => hnoR'12 (h.to_cycleGraph (by decide))
    have hlt := cert_t874_long_no_dense hT' h1 h2 h3 hHsub h2cR' hH13 hno12H
      ⟨L, hL13, hcyc⟩ hnoB'12 hdeg_out
    omega
  · push Not at hlong
    have hshortR' : ∀ L, 12 ≤ L → ¬ HasCycleIn R' H L := fun L hL hcyc => by
      by_cases h12 : L = 12
      · subst h12; exact hnoR'12 (hcyc.to_cycleGraph (by decide))
      · exact hlong L (by omega) hcyc
    obtain ⟨G, hR'G, h2cG, hshortG, hsatG⟩ := short_saturate h2cR' hshortR'
    let ctx : T874ShortCtx R' B' G A1 A2 A3 H Small :=
      { hT := hT'
        hRB := hR'B'
        h1 := h1
        h2 := h2
        h3 := h3
        hnoR1 := hno1'
        hnoR2 := hno2'
        hnoR3 := hno3'
        hnoR12 := hnoR'12
        hnoB12 := hnoB'12
        hHsub := hHsub
        hHlo := hH12
        h2cR := h2cR'
        hRG := hR'G
        h2cG := h2cG
        hshortG := hshortG
        hsatG := hsatG
        hSmall_disj := fun r hr => (hSmall_props r hr).1
        hSmall_card := fun r hr => (hSmall_props r hr).2
        hSmall_pair := hSmall_pair
        hSmall_cov := hSmall_cov
        hSmall_noH := hSmall_noH
        hSmall_noCross := hSmall_noCross
        hfloor := hfloor
        hbag_edges := hbag_le }
    obtain ⟨P, hdel4, hPmin'⟩ := exists_deg_deletion G H 4
    have hPmin : ∀ v ∈ P, 5 ≤ degIn G P v := fun v hv => by have := hPmin' v hv; omega
    obtain ⟨hPshape, hPedge⟩ := t874_core_bounds ctx hdel4 hPmin
    by_cases h11 : P.card = 11
    · exact t874_no_core11 ctx hdel4 hPmin h11
    · by_cases h10 : P.card = 10
      · exact t874_no_core10 ctx hdel4 hPmin h10
      · have hPsmall_or : P.card = 0 ∨ P.card = 6 ∨ P.card = 7 ∨ P.card = 8 ∨ P.card = 9 := by omega
        rcases cert_t874_short_rows ctx.hHlo ctx.hHhi hPsmall_or hPedge with
          ⟨h9, _, h14, _, _⟩ | ⟨h16, h8⟩ | ⟨hH17, h0678⟩ | ⟨h19, h9⟩
        · exact t874_no_core9 ctx hdel4 hPmin h14 h9
        · exact t874_no_core8 ctx hdel4 hPmin (by omega) h8
        · rcases h0678 with h0 | h6 | h7 | h8
          · exact t874_no_small_core ctx hdel4 hPmin hH17 (Or.inl h0)
          · exact t874_no_small_core ctx hdel4 hPmin hH17 (Or.inr (Or.inl h6))
          · exact t874_no_small_core ctx hdel4 hPmin hH17 (Or.inr (Or.inr h7))
          · exact t874_no_core8 ctx hdel4 hPmin (by rcases hH17 with h | h | h <;> omega) h8
        · exact t874_no_core9 ctx hdel4 hPmin (by omega) h9

/-- **Unconditional Tripartite Host Theorem (`T(8, 7, 4) -> (C_{12}, C_{12})`, Section 10):**
    Every red-blue 2-colouring of the complete tripartite graph `K(8, 7, 4)` contains a
    monochromatic 12-cycle. -/
theorem host_T874 {V : Type*} [Fintype V] [DecidableEq V]
    {R B : SimpleGraph V} [DecidableRel R.Adj] [DecidableRel B.Adj]
    (hRB : Disjoint R B)
    {P1 P2 P3 : Finset V} (hT : CompleteTripartiteOn R B P1 P2 P3)
    (h1 : P1.card = 8) (h2 : P2.card = 7) (h3 : P3.card = 4) :
    cycleGraph 12 ⊑ R ∨ cycleGraph 12 ⊑ B := by
  by_contra hneither
  have hnoR : ¬ (cycleGraph 12 ⊑ R) := fun h => hneither (Or.inl h)
  have hnoB : ¬ (cycleGraph 12 ⊑ B) := fun h => hneither (Or.inr h)
  -- Restrict to the 19-vertex tripartite host `W19 = ↥(P1 ∪ P2 ∪ P3)` keeping only cross-part edges.
  let V19 := P1 ∪ P2 ∪ P3
  let A1 : Finset ↥V19 := univ.filter fun x => x.1 ∈ P1
  let A2 : Finset ↥V19 := univ.filter fun x => x.1 ∈ P2
  let A3 : Finset ↥V19 := univ.filter fun x => x.1 ∈ P3
  have hcard_part : ∀ (Q : Finset V), Q ⊆ V19 → (univ.filter fun x : ↥V19 => x.1 ∈ Q).card = Q.card := by
    intro Q hQV
    have hEq : (univ.filter fun x : ↥V19 => x.1 ∈ Q).image Subtype.val = Q := by
      ext z; simp only [mem_image, mem_filter, mem_univ, true_and, Subtype.exists]
      exact ⟨fun ⟨w, _, hwQ, hEq⟩ => hEq ▸ hwQ, fun hzQ => ⟨z, hQV hzQ, hzQ, rfl⟩⟩
    rw [← card_image_of_injective _ Subtype.val_injective, hEq]
  have hA1 : A1.card = 8 := by
    rw [hcard_part P1 (subset_union_left.trans subset_union_left), h1]
  have hA2 : A2.card = 7 := by
    rw [hcard_part P2 (subset_union_right.trans subset_union_left), h2]
  have hA3 : A3.card = 4 := by
    rw [hcard_part P3 subset_union_right, h3]
  have hd12 : Disjoint A1 A2 := Finset.disjoint_left.mpr fun x hx1 hx2 =>
    Finset.disjoint_left.mp hT.1 (mem_filter.mp hx1).2 (mem_filter.mp hx2).2
  have hd13 : Disjoint A1 A3 := Finset.disjoint_left.mpr fun x hx1 hx3 =>
    Finset.disjoint_left.mp hT.2.1 (mem_filter.mp hx1).2 (mem_filter.mp hx3).2
  have hd23 : Disjoint A2 A3 := Finset.disjoint_left.mpr fun x hx2 hx3 =>
    Finset.disjoint_left.mp hT.2.2.1 (mem_filter.mp hx2).2 (mem_filter.mp hx3).2
  have hU0 : A1 ∪ A2 ∪ A3 = univ := by
    ext x; simp only [A1, A2, A3, mem_union, mem_filter, mem_univ, true_and, iff_true]
    rcases mem_union.mp x.2 with h12 | h3'
    · rcases mem_union.mp h12 with h1' | h2'
      · exact Or.inl (Or.inl h1')
      · exact Or.inl (Or.inr h2')
    · exact Or.inr h3'
  let cross (x y : ↥V19) : Prop :=
    (x ∈ A1 ∧ y ∈ A2) ∨ (x ∈ A2 ∧ y ∈ A1) ∨
    (x ∈ A1 ∧ y ∈ A3) ∨ (x ∈ A3 ∧ y ∈ A1) ∨
    (x ∈ A2 ∧ y ∈ A3) ∨ (x ∈ A3 ∧ y ∈ A2)
  have hcross_symm : ∀ x y : ↥V19, cross x y → cross y x := fun x y h => by
    rcases h with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
    · exact Or.inr (Or.inl ⟨b, a⟩)
    · exact Or.inl ⟨b, a⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨b, a⟩)))
    · exact Or.inr (Or.inr (Or.inl ⟨b, a⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨b, a⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨b, a⟩))))
  let R0 : SimpleGraph ↥V19 :=
    { Adj := fun x y => R.Adj x.1 y.1 ∧ cross x y
      symm := ⟨fun _ _ h => ⟨h.1.symm, hcross_symm _ _ h.2⟩⟩
      loopless := ⟨fun _ h => h.1.ne rfl⟩ }
  let B0 : SimpleGraph ↥V19 :=
    { Adj := fun x y => B.Adj x.1 y.1 ∧ cross x y
      symm := ⟨fun _ _ h => ⟨h.1.symm, hcross_symm _ _ h.2⟩⟩
      loopless := ⟨fun _ h => h.1.ne rfl⟩ }
  have hRB0 : Disjoint R0 B0 :=
    SimpleGraph.disjoint_left.mpr fun x y hR0 hB0 =>
      SimpleGraph.disjoint_left.mp hRB x.1 y.1 hR0.1 hB0.1
  have hT0 : CompleteTripartiteOn R0 B0 A1 A2 A3 := by
    refine ⟨hd12, hd13, hd23, ?_, ?_, ?_⟩
    · intro x hx y hy
      rcases hT.2.2.2.1 x.1 (mem_filter.mp hx).2 y.1 (mem_filter.mp hy).2 with h | h
      · exact Or.inl ⟨h, Or.inl ⟨hx, hy⟩⟩
      · exact Or.inr ⟨h, Or.inl ⟨hx, hy⟩⟩
    · intro x hx y hy
      rcases hT.2.2.2.2.1 x.1 (mem_filter.mp hx).2 y.1 (mem_filter.mp hy).2 with h | h
      · exact Or.inl ⟨h, Or.inr (Or.inr (Or.inl ⟨hx, hy⟩))⟩
      · exact Or.inr ⟨h, Or.inr (Or.inr (Or.inl ⟨hx, hy⟩))⟩
    · intro x hx y hy
      rcases hT.2.2.2.2.2 x.1 (mem_filter.mp hx).2 y.1 (mem_filter.mp hy).2 with h | h
      · exact Or.inl ⟨h, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hx, hy⟩))))⟩
      · exact Or.inr ⟨h, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hx, hy⟩))))⟩
  have hno_part : ∀ (G0 : SimpleGraph ↥V19), (∀ x y, G0.Adj x y → cross x y) →
      (∀ u ∈ A1, ∀ v ∈ A1, ¬ G0.Adj u v) ∧ (∀ u ∈ A2, ∀ v ∈ A2, ¬ G0.Adj u v) ∧
      (∀ u ∈ A3, ∀ v ∈ A3, ¬ G0.Adj u v) := fun G0 hcr => by
    refine ⟨fun u hu v hv h => ?_, fun u hu v hv h => ?_, fun u hu v hv h => ?_⟩
    · rcases hcr u v h with ⟨_, b⟩ | ⟨a, _⟩ | ⟨_, b⟩ | ⟨a, _⟩ | ⟨a, _⟩ | ⟨a, _⟩
      · exact Finset.disjoint_left.mp hd12 hv b
      · exact Finset.disjoint_left.mp hd12 hu a
      · exact Finset.disjoint_left.mp hd13 hv b
      · exact Finset.disjoint_left.mp hd13 hu a
      · exact Finset.disjoint_left.mp hd12 hu a
      · exact Finset.disjoint_left.mp hd13 hu a
    · rcases hcr u v h with ⟨a, _⟩ | ⟨_, b⟩ | ⟨a, _⟩ | ⟨a, _⟩ | ⟨_, b⟩ | ⟨a, _⟩
      · exact Finset.disjoint_left.mp hd12 a hu
      · exact Finset.disjoint_left.mp hd12 b hv
      · exact Finset.disjoint_left.mp hd12 a hu
      · exact Finset.disjoint_left.mp hd23 hu a
      · exact Finset.disjoint_left.mp hd23 hv b
      · exact Finset.disjoint_left.mp hd23 hu a
    · rcases hcr u v h with ⟨a, _⟩ | ⟨a, _⟩ | ⟨a, _⟩ | ⟨_, b⟩ | ⟨a, _⟩ | ⟨_, b⟩
      · exact Finset.disjoint_left.mp hd13 a hu
      · exact Finset.disjoint_left.mp hd23 a hu
      · exact Finset.disjoint_left.mp hd13 a hu
      · exact Finset.disjoint_left.mp hd13 b hv
      · exact Finset.disjoint_left.mp hd23 a hu
      · exact Finset.disjoint_left.mp hd23 b hv
  obtain ⟨hnoR1, hnoR2, hnoR3⟩ := hno_part R0 (fun _ _ h => h.2)
  obtain ⟨hnoB1, hnoB2, hnoB3⟩ := hno_part B0 (fun _ _ h => h.2)
  have hnoR0 : ¬ (cycleGraph 12 ⊑ R0) := fun h => by
    obtain ⟨f, hfinj, hfadj⟩ := (cycle_copy_iff_mod (by decide) R0).mp h
    exact hnoR ((cycle_copy_iff_mod (by decide) R).mpr
      ⟨fun i => (f i).1, fun i j hEq => hfinj (Subtype.ext hEq), fun i => (hfadj i).1⟩)
  have hnoB0 : ¬ (cycleGraph 12 ⊑ B0) := fun h => by
    obtain ⟨f, hfinj, hfadj⟩ := (cycle_copy_iff_mod (by decide) B0).mp h
    exact hnoB ((cycle_copy_iff_mod (by decide) B).mpr
      ⟨fun i => (f i).1, fun i j hEq => hfinj (Subtype.ext hEq), fun i => (hfadj i).1⟩)
  -- Total host edges across `(A1, A2, A3)` equal `8*7 + 8*4 + 7*4 = 116`, split disjointly between `R0` and `B0`.
  have hsum116 : edgeCountIn R0 univ + edgeCountIn B0 univ = 116 := by
    let CrossPairs := (A1 ×ˢ A2 ∪ A2 ×ˢ A1) ∪ ((A1 ×ˢ A3 ∪ A3 ×ˢ A1) ∪ (A2 ×ˢ A3 ∪ A3 ×ˢ A2))
    have hpd : ∀ (X1 Y1 X2 Y2 : Finset ↥V19), (Disjoint X1 X2 ∨ Disjoint Y1 Y2) →
        Disjoint (X1 ×ˢ Y1) (X2 ×ˢ Y2) := fun X1 Y1 X2 Y2 h => Finset.disjoint_left.mpr fun p h1 h2 => by
      rcases h with hx | hy
      · exact Finset.disjoint_left.mp hx (mem_product.mp h1).1 (mem_product.mp h2).1
      · exact Finset.disjoint_left.mp hy (mem_product.mp h1).2 (mem_product.mp h2).2
    have hCcard : CrossPairs.card = 232 := by
      dsimp only [CrossPairs]
      rw [card_union_of_disjoint, card_union_of_disjoint, card_union_of_disjoint,
          card_union_of_disjoint, card_union_of_disjoint]
      · simp only [card_product, hA1, hA2, hA3]
      · exact hpd _ _ _ _ (Or.inl hd23)
      · exact hpd _ _ _ _ (Or.inl hd13)
      · exact disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨hpd _ _ _ _ (Or.inl hd12), hpd _ _ _ _ (Or.inl hd13)⟩,
          disjoint_union_right.mpr ⟨hpd _ _ _ _ (Or.inr hd13), hpd _ _ _ _ (Or.inr hd12)⟩⟩
      · exact hpd _ _ _ _ (Or.inl hd12)
      · exact disjoint_union_left.mpr
          ⟨disjoint_union_right.mpr ⟨disjoint_union_right.mpr ⟨hpd _ _ _ _ (Or.inr hd23), hpd _ _ _ _ (Or.inl hd13)⟩,
            disjoint_union_right.mpr ⟨hpd _ _ _ _ (Or.inl hd12), hpd _ _ _ _ (Or.inl hd13)⟩⟩,
           disjoint_union_right.mpr ⟨disjoint_union_right.mpr ⟨hpd _ _ _ _ (Or.inl hd12.symm), hpd _ _ _ _ (Or.inl hd23)⟩,
            disjoint_union_right.mpr ⟨hpd _ _ _ _ (Or.inr hd13), hpd _ _ _ _ (Or.inl hd23)⟩⟩⟩
    have hEq : CrossPairs = ((univ ×ˢ univ).filter fun p : ↥V19 × ↥V19 => R0.Adj p.1 p.2) ∪
        ((univ ×ˢ univ).filter fun p : ↥V19 × ↥V19 => B0.Adj p.1 p.2) := by
      ext ⟨x, y⟩
      simp only [CrossPairs, mem_union, mem_product, mem_filter, mem_univ, true_and]
      constructor
      · intro h
        rcases h with (⟨hx, hy⟩ | ⟨hx, hy⟩) | ((⟨hx, hy⟩ | ⟨hx, hy⟩) | (⟨hx, hy⟩ | ⟨hx, hy⟩))
        · rcases hT0.2.2.2.1 x hx y hy with hR | hB; exact Or.inl hR; exact Or.inr hB
        · rcases hT0.2.2.2.1 y hy x hx with hR | hB; exact Or.inl hR.symm; exact Or.inr hB.symm
        · rcases hT0.2.2.2.2.1 x hx y hy with hR | hB; exact Or.inl hR; exact Or.inr hB
        · rcases hT0.2.2.2.2.1 y hy x hx with hR | hB; exact Or.inl hR.symm; exact Or.inr hB.symm
        · rcases hT0.2.2.2.2.2 x hx y hy with hR | hB; exact Or.inl hR; exact Or.inr hB
        · rcases hT0.2.2.2.2.2 y hy x hx with hR | hB; exact Or.inl hR.symm; exact Or.inr hB.symm
      · rintro (⟨_, hcr⟩ | ⟨_, hcr⟩) <;>
        · rcases hcr with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
          · exact Or.inl (Or.inl ⟨a, b⟩)
          · exact Or.inl (Or.inr ⟨a, b⟩)
          · exact Or.inr (Or.inl (Or.inl ⟨a, b⟩))
          · exact Or.inr (Or.inl (Or.inr ⟨a, b⟩))
          · exact Or.inr (Or.inr (Or.inl ⟨a, b⟩))
          · exact Or.inr (Or.inr (Or.inr ⟨a, b⟩))
    have hdisjRB : Disjoint ((univ ×ˢ univ).filter fun p : ↥V19 × ↥V19 => R0.Adj p.1 p.2)
        ((univ ×ˢ univ).filter fun p : ↥V19 × ↥V19 => B0.Adj p.1 p.2) :=
      Finset.disjoint_left.mpr fun p h1 h2 =>
        SimpleGraph.disjoint_left.mp hRB0 p.1 p.2 (mem_filter.mp h1).2 (mem_filter.mp h2).2
    have hc := congrArg Finset.card hEq
    rw [hCcard, card_union_of_disjoint hdisjRB] at hc
    have h2R := two_mul_edgeCountIn R0 univ
    have h2B := two_mul_edgeCountIn B0 univ
    change 2 * edgeCountIn R0 univ = ((univ ×ˢ univ).filter fun p : ↥V19 × ↥V19 => R0.Adj p.1 p.2).card at h2R
    change 2 * edgeCountIn B0 univ = ((univ ×ˢ univ).filter fun p : ↥V19 × ↥V19 => B0.Adj p.1 p.2).card at h2B
    omega
  by_cases hR58 : 58 ≤ edgeCountIn R0 univ
  · exact host_T874_major hRB0 hT0 hU0 hA1 hA2 hA3 hnoR1 hnoR2 hnoR3 hnoR0 hnoB0 hR58
  · exact host_T874_major hRB0.symm hT0.swap_colors hU0 hA1 hA2 hA3 hnoB1 hnoB2 hnoB3 hnoB0 hnoR0 (by omega)

end

end C1
