module

public import CycleProofs.C12Common
public import CycleProofs.C12Short

@[expose] public section

/-!
# C12Rooted16: Universal Rooted Short-Block Theorem at Order 16 (Paper Section 8)

Proves `C1.rooted_short_16`: for any 2-connected simple graph `B` on a 16-vertex set `S`
with `56 <= edgeCountIn B S` and no cycle of length `>= 12`, and for every root `r ∈ S`,
at least one of the following holds inside `S.erase r`:
1. Some 10-subset `T ⊆ S.erase r` spans at most 2 edges, sharing an endpoint if 2.
2. Some disjoint anticomplete subsets `A, C ⊆ S.erase r` have sizes `(9, 3)`.
3. Some disjoint anticomplete subsets `A, C ⊆ S.erase r` have sizes `(7, 4)`.

The proof is completely analytic (zero certificates), following Paper Section 8:
- Section 1: Outcome predicates and Section 8.2 reductions.
- Section 2: Path, ear, cycle-splicing, exchange, crossing, chain-partition, pair rules,
  and restricted Bondy-Chvatal closure primitives.
- Section 3: Section 8.3 (`R = K_10`, `R = K_9`) and Section 8.4 (exterior of longest cycle).
- Section 4: Section 8.5 (`f = 11`) and Section 8.6 (`f = 10` and `f = 9`).
- Section 5: Section 8.7 (`f = 8`).
- Section 6: Section 8.8 (`f = 7`, 5-list linear forest lemma, and `rooted_short_16`).
-/

open SimpleGraph Finset

namespace C1

noncomputable section
open scoped Classical

/-! ## Section 1: Outcome Predicates and Section 8.2 Reductions -/

section Section8_2_Reductions

variable {V : Type*}

/-- Sparse-10 witness inside `T`: 10 vertices spanning at most 2 edges, all incident to some `v ∈ T`. -/
def IsSparse10 [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : Finset V) : Prop :=
  ∃ C : Finset V, ∃ v ∈ C, C ⊆ T ∧ C.card = 10 ∧
    (∀ x ∈ C, ∀ y ∈ C, x ≠ v → y ≠ v → ¬ G.Adj x y) ∧
    degIn G C v ≤ 2

/-- Anticomplete `(9, 3)` or `(7, 4)` cut witness inside `T`. -/
def IsCut93or74 [DecidableEq V] (G : SimpleGraph V)
    (T : Finset V) : Prop :=
  ∃ A C : Finset V, A ⊆ T ∧ C ⊆ T ∧ Disjoint A C ∧
    ((A.card = 9 ∧ C.card = 3) ∨ (A.card = 7 ∧ C.card = 4)) ∧
    ∀ a ∈ A, ∀ c ∈ C, ¬ G.Adj a c

/-- Combined rooted outcome at `r ∈ S`. -/
def RootedOutcome16 [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (r : V) : Prop :=
  IsSparse10 G (S.erase r) ∨ IsCut93or74 G (S.erase r)

lemma RootedOutcome16.mono_graph [DecidableEq V] {G H : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (hGH : G ≤ H) {S : Finset V} {r : V}
    (h : RootedOutcome16 H S r) : RootedOutcome16 G S r := by
  rcases h with ⟨C, v, hvC, hCsub, hCcard, hno, hdeg⟩ | ⟨A, C, hA, hC, hdisj, hcards, hno⟩
  · left
    exact ⟨C, v, hvC, hCsub, hCcard, fun x hx y hy hxv hyv hG => hno x hx y hy hxv hyv (hGH hG),
      (degIn_mono_graph hGH C v).trans hdeg⟩
  · right
    exact ⟨A, C, hA, hC, hdisj, hcards, fun a ha c hc hG => hno a ha c hc (hGH hG)⟩

lemma IsSparse10.to_target [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {T : Finset V} (h : IsSparse10 G T) :
    ∃ C ⊆ T, C.card = 10 ∧
      (edgeCountIn G C ≤ 1 ∨
       (edgeCountIn G C = 2 ∧ ∃ v ∈ C, ∀ x ∈ C, ∀ y ∈ C, G.Adj x y → x = v ∨ y = v)) := by
  obtain ⟨C, v, hvC, hCsub, hCcard, hno, hdeg⟩ := h
  have hEdgeEq : edgeCountIn G C = degIn G C v := by
    have h2 := two_mul_edgeCountIn_eq_sum_degIn G C
    rw [← add_sum_erase C _ hvC] at h2
    have hrest : ∑ u ∈ C.erase v, degIn G C u = degIn G C v := by
      have hterm : ∀ u ∈ C.erase v, degIn G C u = if G.Adj v u then 1 else 0 := fun u hu => by
        have huv : u ≠ v := (mem_erase.mp hu).1
        have huC : u ∈ C := mem_of_mem_erase hu
        unfold degIn
        by_cases hadj : G.Adj v u
        · rw [ite_eq_left hadj]
          have hEq : C.filter (G.Adj u) = {v} := by
            ext w
            simp only [mem_filter, mem_singleton]
            constructor
            · rintro ⟨hwC, huw⟩
              by_contra hwv
              exact hno u huC w hwC huv hwv huw
            · rintro rfl; exact ⟨hvC, hadj.symm⟩
          rw [hEq, card_singleton]
        · rw [ite_eq_right hadj]
          have hEq : C.filter (G.Adj u) = ∅ := by
            rw [filter_eq_empty_iff]
            intro w hwC huw
            by_cases hwv : w = v
            · exact hadj (hwv ▸ huw.symm)
            · exact hno u huC w hwC huv hwv huw
          rw [hEq, card_empty]
      rw [sum_congr rfl hterm, ← sum_filter, sum_const, smul_eq_mul, mul_one]
      have hfilt : (C.erase v).filter (G.Adj v) = C.filter (G.Adj v) := by
        ext u; simp only [mem_filter, mem_erase]
        exact ⟨fun ⟨⟨_, hu⟩, h⟩ => ⟨hu, h⟩, fun ⟨hu, h⟩ => ⟨⟨h.ne.symm, hu⟩, h⟩⟩
      rw [hfilt]; rfl
    omega
  refine ⟨C, hCsub, hCcard, ?_⟩
  by_cases h1 : edgeCountIn G C ≤ 1
  · exact Or.inl h1
  · refine Or.inr ⟨by omega, v, hvC, fun x hx y hy hxy => ?_⟩
    by_contra hne; push Not at hne
    exact hno x hx y hy hne.1 hne.2 hxy

lemma sparse10_of_edgeCount_le_one [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {T C : Finset V} (hCsub : C ⊆ T) (hCcard : C.card = 10) (hE : edgeCountIn G C ≤ 1) :
    IsSparse10 G T := by
  by_cases h0 : edgeCountIn G C = 0
  · obtain ⟨v, hvC⟩ := card_pos.mp (by omega : 0 < C.card)
    have hno := (edgeCountIn_eq_zero_iff G C).mp h0
    refine ⟨C, v, hvC, hCsub, hCcard, fun x hx y hy _ _ => hno x hx y hy, ?_⟩
    unfold degIn
    have hemp : C.filter (G.Adj v) = ∅ := filter_eq_empty_iff.mpr fun u hu => hno v hvC u hu
    rw [hemp, card_empty]; omega
  · have h1 : edgeCountIn G C = 1 := by omega
    have h2 : orderedEdgesIn G C = 2 := by have := two_mul_edgeCountIn G C; omega
    have hpos : 0 < ((C ×ˢ C).filter fun p => G.Adj p.1 p.2).card := by
      change 0 < orderedEdgesIn G C; omega
    obtain ⟨⟨v, u⟩, hvu_mem⟩ := card_pos.mp hpos
    have hvC : v ∈ C := (mem_product.mp (mem_filter.mp hvu_mem).1).1
    have huC : u ∈ C := (mem_product.mp (mem_filter.mp hvu_mem).1).2
    have hvu : G.Adj v u := (mem_filter.mp hvu_mem).2
    have hpair_sub : ({(v, u), (u, v)} : Finset (V × V)) ⊆ (C ×ˢ C).filter fun p => G.Adj p.1 p.2 := by
      intro p hp
      rcases mem_insert.mp hp with rfl | h
      · exact hvu_mem
      · rw [mem_singleton.mp h]
        exact mem_filter.mpr ⟨mem_product.mpr ⟨huC, hvC⟩, hvu.symm⟩
    have hpair_ne : (v, u) ≠ (u, v) := fun h => hvu.ne (Prod.mk.inj h).1
    have hpair_eq : ((C ×ˢ C).filter fun p => G.Adj p.1 p.2) = {(v, u), (u, v)} :=
      (eq_of_subset_of_card_le hpair_sub
        (by rw [card_pair hpair_ne]; change orderedEdgesIn G C ≤ 2; omega)).symm
    refine ⟨C, v, hvC, hCsub, hCcard, ?_, ?_⟩
    · intro x hx y hy hxv hyv hxy
      have hmem : (x, y) ∈ ((C ×ˢ C).filter fun p => G.Adj p.1 p.2) :=
        mem_filter.mpr ⟨mem_product.mpr ⟨hx, hy⟩, hxy⟩
      rw [hpair_eq, mem_insert, mem_singleton] at hmem
      rcases hmem with h | h
      · exact hxv (Prod.mk.inj h).1
      · exact hyv (Prod.mk.inj h).2
    · unfold degIn
      have hsub : C.filter (G.Adj v) ⊆ {u} := by
        intro w hw
        have hmem : (v, w) ∈ ((C ×ˢ C).filter fun p => G.Adj p.1 p.2) :=
          mem_filter.mpr ⟨mem_product.mpr ⟨hvC, (mem_filter.mp hw).1⟩, (mem_filter.mp hw).2⟩
        rw [hpair_eq, mem_insert, mem_singleton] at hmem
        rcases hmem with h | h
        · exact mem_singleton.mpr (Prod.mk.inj h).2
        · exact (hvu.ne (Prod.mk.inj h).1).elim
      exact (card_le_card hsub).trans (by simp)

lemma sparse10_of_eleven_star [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S D : Finset V} (hDsub : D ⊆ S) (hDcard : D.card = 11)
    {v : V} (hvD : v ∈ D)
    (hno : ∀ x ∈ D, ∀ y ∈ D, x ≠ v → y ≠ v → ¬ G.Adj x y)
    (hdeg : degIn G D v ≤ 2) :
    ∀ r ∈ S, IsSparse10 G (S.erase r) := by
  intro r _
  by_cases hrD : r ∈ D
  · let C := D.erase r
    have hCsub : C ⊆ S.erase r := erase_subset_erase r hDsub
    have hCcard : C.card = 10 := by rw [card_erase_of_mem hrD, hDcard]
    by_cases hrv : r = v
    · apply sparse10_of_edgeCount_le_one hCsub hCcard
      have h0 : edgeCountIn G C = 0 := (edgeCountIn_eq_zero_iff G C).mpr fun x hx y hy =>
        hno x (mem_of_mem_erase hx) y (mem_of_mem_erase hy)
          (hrv ▸ (mem_erase.mp hx).1) (hrv ▸ (mem_erase.mp hy).1)
      omega
    · refine ⟨C, v, mem_erase.mpr ⟨Ne.symm hrv, hvD⟩, hCsub, hCcard, ?_, ?_⟩
      · intro x hx y hy hxv hyv
        exact hno x (mem_of_mem_erase hx) y (mem_of_mem_erase hy) hxv hyv
      · exact (degIn_mono_set G (erase_subset r D) v).trans hdeg
  · let C := D.erase v
    have hCsub : C ⊆ S.erase r := fun x hx =>
      mem_erase.mpr ⟨fun h => hrD (h ▸ mem_of_mem_erase hx), hDsub (mem_of_mem_erase hx)⟩
    have hCcard : C.card = 10 := by rw [card_erase_of_mem hvD, hDcard]
    apply sparse10_of_edgeCount_le_one hCsub hCcard
    have h0 : edgeCountIn G C = 0 := (edgeCountIn_eq_zero_iff G C).mpr fun x hx y hy =>
      hno x (mem_of_mem_erase hx) y (mem_of_mem_erase hy) (mem_erase.mp hx).1 (mem_erase.mp hy).1
    omega

lemma sparse10_of_eleven_edgeCount_le_one [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {S D : Finset V} (hDsub : D ⊆ S) (hDcard : D.card = 11)
    (hE : edgeCountIn G D ≤ 1) :
    ∀ r ∈ S, IsSparse10 G (S.erase r) := by
  intro r _
  have hge10 : 10 ≤ (D.erase r).card := by
    by_cases hr : r ∈ D
    · rw [card_erase_of_mem hr, hDcard]
    · rw [erase_eq_of_notMem hr, hDcard]; omega
  obtain ⟨C, hCsub, hCcard⟩ := exists_subset_card_eq hge10
  exact sparse10_of_edgeCount_le_one (hCsub.trans (erase_subset_erase r hDsub)) hCcard
    ((edgeCountIn_mono_set G (hCsub.trans (erase_subset r D))).trans hE)

lemma cut_of_anticomplete [DecidableEq V] {G : SimpleGraph V} {T A B : Finset V}
    (hA : A ⊆ T) (hB : B ⊆ T) (hdisj : Disjoint A B)
    (hcards : (9 ≤ A.card ∧ 3 ≤ B.card) ∨ (7 ≤ A.card ∧ 4 ≤ B.card))
    (hno : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) :
    IsCut93or74 G T := by
  rcases hcards with ⟨hA9, hB3⟩ | ⟨hA7, hB4⟩
  · obtain ⟨X, hXA, hXcard⟩ := exists_subset_card_eq hA9
    obtain ⟨Y, hYB, hYcard⟩ := exists_subset_card_eq hB3
    exact ⟨X, Y, hXA.trans hA, hYB.trans hB, hdisj.mono hXA hYB, Or.inl ⟨hXcard, hYcard⟩,
      fun x hx y hy => hno x (hXA hx) y (hYB hy)⟩
  · obtain ⟨X, hXA, hXcard⟩ := exists_subset_card_eq hA7
    obtain ⟨Y, hYB, hYcard⟩ := exists_subset_card_eq hB4
    exact ⟨X, Y, hXA.trans hA, hYB.trans hB, hdisj.mono hXA hYB, Or.inr ⟨hXcard, hYcard⟩,
      fun x hx y hy => hno x (hXA hx) y (hYB hy)⟩

/-- Five vertices whose neighbors in `S` all lie inside a fixed 4-set `P` yield a `(7, 4)` cut
    for every root `r ∈ S`. -/
lemma outcome_of_five_four_ports [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S A P : Finset V} (hS : S.card = 16) (hAsub : A ⊆ S) (hA5 : 5 ≤ A.card) (hP4 : P.card ≤ 4)
    (hnbr : ∀ a ∈ A, ∀ u ∈ S, G.Adj a u → u ∈ P) :
    ∀ r ∈ S, RootedOutcome16 G S r := by
  intro r hr
  right
  have hAr4 : 4 ≤ (A.erase r).card := by
    by_cases h : r ∈ A
    · rw [card_erase_of_mem h]; omega
    · rw [erase_eq_of_notMem h]; omega
  obtain ⟨C, hCA, hCcard⟩ := exists_subset_card_eq hAr4
  have hCsub : C ⊆ S.erase r := hCA.trans (erase_subset_erase r hAsub)
  let B := ((S.erase r) \ C) \ P
  have hBsub : B ⊆ S.erase r := sdiff_subset.trans sdiff_subset
  have hdisj : Disjoint B C := Finset.disjoint_left.mpr fun x hxB hxC =>
    (mem_sdiff.mp (mem_sdiff.mp hxB).1).2 hxC
  have hB7 : 7 ≤ B.card := by
    have hSr : (S.erase r).card = 15 := by rw [card_erase_of_mem hr, hS]
    have hSC : ((S.erase r) \ C).card = 11 := by
      have := card_sdiff_add_card_eq_card hCsub; omega
    have hsub : (S.erase r) \ C ⊆ B ∪ P := fun x hx => by
      by_cases hxP : x ∈ P; exact mem_union_right _ hxP
      exact mem_union_left _ (mem_sdiff.mpr ⟨hx, hxP⟩)
    have := (card_le_card hsub).trans (card_union_le B P)
    omega
  exact cut_of_anticomplete hBsub hCsub hdisj (Or.inr ⟨hB7, by omega⟩) fun b hb c hc hbc =>
    (mem_sdiff.mp hb).2 (hnbr c (mem_of_mem_erase (hCA hc)) b (mem_of_mem_erase (hBsub hb)) hbc.symm)

/-- Four vertices whose neighbors in `S` all lie inside a fixed 3-set `P` yield a `(9, 3)` cut
    for every root `r ∈ S`. -/
lemma outcome_of_four_three_ports [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S A P : Finset V} (hS : S.card = 16) (hAsub : A ⊆ S) (hA4 : 4 ≤ A.card) (hP3 : P.card ≤ 3)
    (hnbr : ∀ a ∈ A, ∀ u ∈ S, G.Adj a u → u ∈ P) :
    ∀ r ∈ S, RootedOutcome16 G S r := by
  intro r hr
  right
  have hAr3 : 3 ≤ (A.erase r).card := by
    by_cases h : r ∈ A
    · rw [card_erase_of_mem h]; omega
    · rw [erase_eq_of_notMem h]; omega
  obtain ⟨C, hCA, hCcard⟩ := exists_subset_card_eq hAr3
  have hCsub : C ⊆ S.erase r := hCA.trans (erase_subset_erase r hAsub)
  let B := ((S.erase r) \ C) \ P
  have hBsub : B ⊆ S.erase r := sdiff_subset.trans sdiff_subset
  have hdisj : Disjoint B C := Finset.disjoint_left.mpr fun x hxB hxC =>
    (mem_sdiff.mp (mem_sdiff.mp hxB).1).2 hxC
  have hB9 : 9 ≤ B.card := by
    have hSr : (S.erase r).card = 15 := by rw [card_erase_of_mem hr, hS]
    have hSC : ((S.erase r) \ C).card = 12 := by
      have := card_sdiff_add_card_eq_card hCsub; omega
    have hsub : (S.erase r) \ C ⊆ B ∪ P := fun x hx => by
      by_cases hxP : x ∈ P; exact mem_union_right _ hxP
      exact mem_union_left _ (mem_sdiff.mpr ⟨hx, hxP⟩)
    have := (card_le_card hsub).trans (card_union_le B P)
    omega
  exact cut_of_anticomplete hBsub hCsub hdisj (Or.inl ⟨hB9, by omega⟩) fun b hb c hc hbc =>
    (mem_sdiff.mp hb).2 (hnbr c (mem_of_mem_erase (hCA hc)) b (mem_of_mem_erase (hBsub hb)) hbc.symm)

/-- Section 8.2 two-port cut: if deleting a 2-set `P ⊆ S` leaves 3 distinct components of
    `S \ P`, each of order `>= 3`, then every root `r ∈ S` has a `(9, 3)` or `(7, 4)` cut. -/
lemma outcome_of_two_ports_three_comps [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {S P J1 J2 J3 : Finset V} (hS : S.card = 16)
    (hPsub : P ⊆ S) (hP2 : P.card = 2)
    (hJ1 : J1 ∈ componentsIn G (S \ P)) (hJ2 : J2 ∈ componentsIn G (S \ P))
    (hJ3 : J3 ∈ componentsIn G (S \ P))
    (h12 : J1 ≠ J2) (h13 : J1 ≠ J3) (h23 : J2 ≠ J3)
    (hc1 : 3 ≤ J1.card) (hc2 : 3 ≤ J2.card) (hc3 : 3 ≤ J3.card) :
    ∀ r ∈ S, RootedOutcome16 G S r := by
  intro r hr
  right
  have hpd := componentsIn_pairwiseDisjoint G (S \ P)
  have hd12 : Disjoint J1 J2 := hpd hJ1 hJ2 h12
  have hd13 : Disjoint J1 J3 := hpd hJ1 hJ3 h13
  have hd23 : Disjoint J2 J3 := hpd hJ2 hJ3 h23
  have hsum14 : J1.card + J2.card + J3.card ≤ 14 := by
    have hSP : (S \ P).card = 14 := by
      have := card_sdiff_add_card_eq_card hPsub; omega
    have hunion : J1 ∪ J2 ∪ J3 ⊆ S \ P :=
      union_subset (union_subset (componentsIn_subset hJ1) (componentsIn_subset hJ2))
        (componentsIn_subset hJ3)
    have hcard : (J1 ∪ J2 ∪ J3).card = J1.card + J2.card + J3.card := by
      rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hd13, hd23⟩),
        card_union_of_disjoint hd12]
    have := card_le_card hunion
    omega
  -- Pick a component `J ∈ {J1, J2, J3}` avoiding `r` with `3 <= J.card <= 6`.
  have hex : ∃ J ∈ componentsIn G (S \ P), r ∉ J ∧ 3 ≤ J.card ∧ J.card ≤ 6 := by
    by_cases hr1 : r ∈ J1
    · have hr2 : r ∉ J2 := fun h => Finset.disjoint_left.mp hd12 hr1 h
      have hr3 : r ∉ J3 := fun h => Finset.disjoint_left.mp hd13 hr1 h
      by_cases hle : J2.card ≤ J3.card
      · exact ⟨J2, hJ2, hr2, hc2, by omega⟩
      · exact ⟨J3, hJ3, hr3, hc3, by omega⟩
    · by_cases hr2 : r ∈ J2
      · have hr3 : r ∉ J3 := fun h => Finset.disjoint_left.mp hd23 hr2 h
        by_cases hle : J1.card ≤ J3.card
        · exact ⟨J1, hJ1, hr1, hc1, by omega⟩
        · exact ⟨J3, hJ3, hr3, hc3, by omega⟩
      · by_cases hle : J1.card ≤ J2.card
        · exact ⟨J1, hJ1, hr1, hc1, by omega⟩
        · exact ⟨J2, hJ2, hr2, hc2, by omega⟩
  obtain ⟨J, hJ, hrNJ, hJ3, hJ6⟩ := hex
  have hJsub : J ⊆ S.erase r := fun x hx =>
    mem_erase.mpr ⟨fun h => hrNJ (h ▸ hx), (mem_sdiff.mp (componentsIn_subset hJ hx)).1⟩
  let B := ((S.erase r) \ J) \ P
  have hBsub : B ⊆ S.erase r := sdiff_subset.trans sdiff_subset
  have hdisj : Disjoint B J := Finset.disjoint_left.mpr fun x hxB hxJ =>
    (mem_sdiff.mp (mem_sdiff.mp hxB).1).2 hxJ
  have hBcard : 13 - J.card ≤ B.card := by
    have hSr : (S.erase r).card = 15 := by rw [card_erase_of_mem hr, hS]
    have hSJ : ((S.erase r) \ J).card = 15 - J.card := by
      have := card_sdiff_add_card_eq_card hJsub; omega
    have hsub : (S.erase r) \ J ⊆ B ∪ P := fun x hx => by
      by_cases hxP : x ∈ P; exact mem_union_right _ hxP
      exact mem_union_left _ (mem_sdiff.mpr ⟨hx, hxP⟩)
    have := (card_le_card hsub).trans (card_union_le B P)
    omega
  have hno : ∀ b ∈ B, ∀ x ∈ J, ¬ G.Adj b x := fun b hb x hx hbx => by
    have hbS : b ∈ S := mem_of_mem_erase (hBsub hb)
    have hbNP : b ∉ P := (mem_sdiff.mp hb).2
    have hbJ : b ∈ J := componentsIn_no_edge_out hJ hx (mem_sdiff.mpr ⟨hbS, hbNP⟩) hbx.symm
    exact (mem_sdiff.mp (mem_sdiff.mp hb).1).2 hbJ
  by_cases h3 : J.card = 3
  · exact cut_of_anticomplete hBsub hJsub hdisj (Or.inl ⟨by omega, by omega⟩) hno
  · exact cut_of_anticomplete hBsub hJsub hdisj (Or.inr ⟨by omega, by omega⟩) hno

end Section8_2_Reductions

/-! ## Section 2: Graph Primitives, Splicing, Crossing, Chain Partitions, Pair Rules, and Closure -/

section GraphPrimitives

variable {V : Type*}

/-- Concatenate two simple paths meeting only at `A.getLast = B.head`. -/
lemma C12Rooted16_concat_simplePath {G : SimpleGraph V} {A B : List V}
    (hAsp : IsSimplePath G A) (hBsp : IsSimplePath G B)
    (hAne : A ≠ []) (hBne : B ≠ [])
    (hjoin : A.getLast hAne = B.head hBne)
    (hdisj : ∀ x ∈ A, ∀ y ∈ B.tail, x ≠ y) :
    IsSimplePath G (A ++ B.tail) ∧
    (A ++ B.tail ≠ []) ∧
    (A ++ B.tail).head (by simp [hAne]) = A.head hAne ∧
    (A ++ B.tail).getLast (by simp [hAne]) = B.getLast hBne ∧
    (∀ x, x ∈ A ++ B.tail ↔ x ∈ A ∨ x ∈ B) := by
  cases B with
  | nil => exact (hBne rfl).elim
  | cons b bt =>
    have hb : A.getLast hAne = b := hjoin
    have hnd : (A ++ bt).Nodup := by
      rw [List.nodup_append]
      exact ⟨hAsp.1, (List.nodup_cons.mp hBsp.1).2, fun x hx y hy heq => hdisj x hx y hy heq⟩
    have hch : (A ++ bt).IsChain G.Adj := by
      rw [List.isChain_append]
      refine ⟨hAsp.2, ?_, ?_⟩
      · cases bt with
        | nil => simp
        | cons c ct => exact (List.isChain_cons_cons.mp hBsp.2).2
      · intro x hx y hy
        rw [List.getLast?_eq_some_getLast hAne, Option.mem_def, Option.some.injEq] at hx
        cases bt with
        | nil => simp at hy
        | cons c ct =>
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
          rw [← hx, hb, ← hy]
          exact (List.isChain_cons_cons.mp hBsp.2).1
    refine ⟨⟨hnd, hch⟩, by simp [hAne], by simp [List.head_append_of_ne_nil hAne], ?_, ?_⟩
    · cases bt with
      | nil => simp [hb]
      | cons c ct => simp [List.getLast_append_of_ne_nil _ (List.cons_ne_nil c ct)]
    · intro x
      simp only [List.mem_append, List.mem_cons]
      constructor
      · rintro (h | h); exact Or.inl h; exact Or.inr (Or.inr h)
      · rintro (h | rfl | h)
        · exact Or.inl h
        · exact Or.inl (hb ▸ List.getLast_mem hAne)
        · exact Or.inr h

/-- Any nonsingleton component `J` of `S \ D` (`2 <= D.card`, 2-connected `S`) yields a `D`-ear
    of length `>= 4` (`>= 2` internal vertices, all in `J`) between distinct vertices of `D`. -/
lemma exists_ear_of_nonsingleton_comp [DecidableEq V] {G : SimpleGraph V}
    {S D J : Finset V} (h2c : IsTwoConnectedOn G S) (hDsub : D ⊆ S) (hD2 : 2 ≤ D.card)
    (hJ : J ∈ componentsIn G (S \ D)) (hJ2 : 2 ≤ J.card) :
    ∃ (E : List V) (hEne : E ≠ []),
      IsSimplePath G E ∧ 4 ≤ E.length ∧
      E.head hEne ∈ D ∧ E.getLast hEne ∈ D ∧ E.head hEne ≠ E.getLast hEne ∧
      (∀ k : Fin E.length, 0 < k.val → k.val + 1 < E.length → E[k] ∈ J) := by
  obtain ⟨w0, hw0D, _, _, _, ⟨x0, hx0J, h0⟩, _⟩ := comp_has_two_ports h2c hDsub hD2 hJ
  obtain ⟨x1, hx1J, x2, hx2J, w2, hw2D, hx12, hw02, h1, h2⟩ :=
    comp_nonsingleton_two_attachments_from h2c hDsub hD2 hJ hJ2 hw0D hx0J h0
  obtain ⟨Q, hQsp, hQmem, hQne, hQhd, hQlast⟩ := componentsIn_connected hJ x1 hx1J x2 hx2J
  have hQ2 : 2 ≤ Q.length := by
    by_contra hlt
    have hpos := List.length_pos_iff_ne_nil.mpr hQne
    have hEq : Q.head hQne = Q.getLast hQne := by
      rw [List.head_eq_getElem, List.getLast_eq_getElem]; congr 1; omega
    exact hx12 (hQhd.symm.trans (hEq.trans hQlast))
  have hw0NQ : w0 ∉ Q := fun h => (mem_sdiff.mp (componentsIn_subset hJ (hQmem w0 h))).2 hw0D
  have hw2NQ : w2 ∉ Q := fun h => (mem_sdiff.mp (componentsIn_subset hJ (hQmem w2 h))).2 hw2D
  let E := w0 :: (Q ++ [w2])
  have hQw2_nd : (Q ++ [w2]).Nodup := by
    rw [List.nodup_append]
    exact ⟨hQsp.1, List.nodup_singleton w2, fun a ha b hb heq => by
      rw [List.mem_singleton.mp hb] at heq; exact hw2NQ (heq ▸ ha)⟩
  have hQw2_ch : (Q ++ [w2]).IsChain G.Adj := by
    rw [List.isChain_append]
    refine ⟨hQsp.2, List.isChain_singleton w2, fun a ha b hb => ?_⟩
    rw [List.getLast?_eq_some_getLast hQne, Option.mem_def, Option.some.injEq] at ha
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb
    rw [← ha, hQlast, ← hb]; exact h2.symm
  have hEsp : IsSimplePath G E := by
    refine ⟨List.nodup_cons.mpr ⟨fun h => by
      rcases List.mem_append.mp h with h' | h'
      · exact hw0NQ h'
      · exact hw02 (List.mem_singleton.mp h'), hQw2_nd⟩, ?_⟩
    cases hQc : Q with
    | nil => exact (hQne hQc).elim
    | cons q0 qt =>
      have hq0 : q0 = x1 := by rw [← hQhd]; simp [hQc]
      dsimp only [E]; rw [hQc]; rw [hQc] at hQw2_ch
      exact List.isChain_cons_cons.mpr ⟨hq0 ▸ h1, hQw2_ch⟩
  have hElast : E.getLast (List.cons_ne_nil _ _) = w2 := by
    dsimp only [E]
    rw [List.getLast_cons (by simp), List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)]
    rfl
  refine ⟨E, List.cons_ne_nil _ _, hEsp, by simp [E]; omega, hw0D, by rw [hElast]; exact hw2D,
    by rw [hElast]; exact hw02, ?_⟩
  rintro ⟨kv, hkv⟩ hk0 hkl
  dsimp only at hk0 hkl
  cases kv with
  | zero => omega
  | succ m =>
    have hm : m < Q.length := by simp [E] at hkl; omega
    have hget : E[m + 1]'hkv = Q[m]'hm := by
      dsimp only [E]
      rw [List.getElem_cons_succ, List.getElem_append_left hm]
    change E[m + 1]'hkv ∈ J
    rw [hget]
    exact hQmem _ (List.getElem_mem hm)

/-- Replace forward arc `[i .. i + d]` (`2 <= d < c`) of a cycle `C` by an ear `P` internally
    avoiding `C`, producing a cycle in `S.erase (C ((i+1) % c))` of length `c - d + (P.length - 1)`. -/
lemma cycle_replace_arc_omitting [DecidableEq V] {G : SimpleGraph V} {S : Finset V}
    {c : ℕ} (hc : 3 ≤ c) {C : Fin c → V} (hinj : Function.Injective C)
    (hmem : ∀ i, C i ∈ S)
    (hadj : ∀ i : Fin c, G.Adj (C i) (C ⟨(i.val + 1) % c, Nat.mod_lt _ (by omega)⟩))
    (i : Fin c) (d : ℕ) (hd2 : 2 ≤ d) (hdc : d < c)
    {P : List V} (hPsp : IsSimplePath G P) (hPmem : ∀ x ∈ P, x ∈ S)
    (hPlen : 2 ≤ P.length) (hPne : P ≠ [])
    (hPhd : P.head hPne = C i)
    (hPlast : P.getLast hPne = C ⟨(i.val + d) % c, Nat.mod_lt _ (by omega)⟩)
    (hPint : ∀ k : Fin P.length, 0 < k.val → k.val + 1 < P.length → ∀ r : Fin c, P[k] ≠ C r) :
    HasCycleIn G (S.erase (C ⟨(i.val + 1) % c, Nat.mod_lt _ (by omega)⟩))
      (c - d + (P.length - 1)) := by
  let z := C ⟨(i.val + 1) % c, Nat.mod_lt _ (by omega)⟩
  obtain ⟨hinj', hmem', hadj'⟩ := HasCycleIn.rotate (by omega) hinj hmem hadj i.val
  let C' : Fin c → V := fun r => C ⟨(r.val + i.val) % c, Nat.mod_lt _ (by omega)⟩
  have hz_eq : z = C' ⟨1, by omega⟩ := by
    dsimp only [z, C']; congr 1; apply Fin.ext; dsimp only; rw [Nat.add_comm]
  let f : Fin (c - d + 1) → V := fun r => C' ⟨(d + r.val) % c, Nat.mod_lt _ (by omega)⟩
  let g : Fin (P.length - 1 + 1) → V := fun k => P.reverse[k.val]'(by simp; omega)
  refine HasCycleIn.of_two_paths (a := c - d) (b := P.length - 1) (by omega) (by omega)
    (f := f) (g := g) ?_ ?_ ?_ ?_ rfl rfl ?_ ?_ ?_ ?_ ?_
  · intro r1 r2 heq
    have hv := congrArg Fin.val (hinj' heq); dsimp only at hv
    have hr1 := r1.isLt; have hr2 := r2.isLt
    by_cases h1 : d + r1.val < c <;> by_cases h2 : d + r2.val < c
    · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hv; exact Fin.ext (by omega)
    · rw [Nat.mod_eq_of_lt h1, show d + r2.val = c by omega, Nat.mod_self] at hv; omega
    · rw [show d + r1.val = c by omega, Nat.mod_self, Nat.mod_eq_of_lt h2] at hv; omega
    · exact Fin.ext (by omega)
  · intro k1 k2 heq
    have := (List.nodup_iff_injective_getElem.mp hPsp.reverse.1)
      (a₁ := ⟨k1.val, by simp; omega⟩) (a₂ := ⟨k2.val, by simp; omega⟩) heq
    exact Fin.ext (congrArg (Fin.val : Fin P.reverse.length → ℕ) this)
  · intro r
    refine mem_erase.mpr ⟨?_, hmem' _⟩
    change f r ≠ z
    rw [hz_eq]; intro heq
    have hv := congrArg Fin.val (hinj' heq); dsimp only at hv
    have hr := r.isLt
    by_cases h1 : d + r.val < c
    · rw [Nat.mod_eq_of_lt h1] at hv; omega
    · rw [show d + r.val = c by omega, Nat.mod_self] at hv; omega
  · intro k
    refine mem_erase.mpr ⟨?_, hPmem _ (List.mem_reverse.mp (List.getElem_mem _))⟩
    dsimp only [g]; rw [List.getElem_reverse]
    have hk := k.isLt
    by_cases hk0 : k.val = 0
    · have hget : P[P.length - 1 - k.val]'(by omega) = P.getLast hPne := by
        rw [List.getLast_eq_getElem]; congr 1; omega
      rw [hget, hPlast]; intro heq
      have hv := congrArg Fin.val (hinj heq); dsimp only at hv
      have hi := i.isLt
      have hsub : (i.val + d) % c ≠ (i.val + 1) % c := by
        by_cases c1 : i.val + d < c <;> by_cases c2 : i.val + 1 < c
        · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_of_lt c2]; omega
        · rw [Nat.mod_eq_of_lt c1]; omega
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt c2]; omega
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
              Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      exact hsub hv
    · by_cases hkl : k.val = P.length - 1
      · have hget : P[P.length - 1 - k.val]'(by omega) = P.head hPne := by
          rw [List.head_eq_getElem]; congr 1; omega
        rw [hget, hPhd]; intro heq
        have hv := congrArg Fin.val (hinj heq); dsimp only at hv
        have hi := i.isLt
        by_cases c1 : i.val + 1 < c
        · rw [Nat.mod_eq_of_lt c1] at hv; omega
        · rw [show i.val + 1 = c by omega, Nat.mod_self] at hv; omega
      · exact hPint ⟨P.length - 1 - k.val, by omega⟩ (by dsimp only; omega) (by dsimp only; omega) _
  · dsimp only [f, g, C']
    rw [← List.head_eq_getElem (List.reverse_ne_nil_iff.mpr hPne), List.head_reverse, hPlast]
    congr 1; apply Fin.ext; dsimp only
    rw [Nat.add_zero, Nat.mod_eq_of_lt hdc, Nat.add_comm]
  · dsimp only [f, g, C']
    have h1 : P.reverse[P.length - 1]'(by simp; omega) =
        P.reverse.getLast (List.reverse_ne_nil_iff.mpr hPne) := by
      rw [List.getLast_eq_getElem]; congr 1; simp
    rw [h1, List.getLast_reverse, hPhd]
    congr 1; apply Fin.ext; dsimp only
    rw [show d + (c - d) = c by omega, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt i.isLt]
  · intro r; dsimp only [f]
    have hst := hadj' ⟨(d + r.val) % c, Nat.mod_lt _ (by omega)⟩
    convert hst using 2
    apply Fin.ext; dsimp only
    rw [Nat.mod_add_mod, Nat.add_assoc]
  · intro k
    exact List.isChain_iff_getElem.mp hPsp.reverse.2 k.val (by simp; omega)
  · intro r k hk0 hkb
    dsimp only [f, g, C']; rw [List.getElem_reverse]
    exact (hPint ⟨P.length - 1 - k.val, by omega⟩ (by dsimp only; omega) (by dsimp only; omega) _).symm

/-- Reconnect a cycle `C` deleting arcs `(i1, j1)` and `(i2, j2)` while explicitly omitting
    a vertex `z = C k0` strictly inside one of the deleted arcs. -/
lemma cycle_reconnect_omitting [DecidableEq V] {G : SimpleGraph V} {S : Finset V}
    {c : ℕ} {C : Fin c → V} (hinj : Function.Injective C)
    (hmem : ∀ i, C i ∈ S)
    (hadj : ∀ i : Fin c, G.Adj (C i) (C ⟨(i.val + 1) % c, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩))
    {i1 j1 i2 j2 : ℕ} (hi1 : i1 < j1) (hj1 : j1 < i2) (hi2 : i2 < j2) (hj2 : j2 < c)
    {P1 P2 : List V} (hP1sp : IsSimplePath G P1) (hP2sp : IsSimplePath G P2)
    (hP1mem : ∀ x ∈ P1, x ∈ S) (hP2mem : ∀ x ∈ P2, x ∈ S)
    (hP1len : 2 ≤ P1.length) (hP2len : 2 ≤ P2.length)
    (hP1ne : P1 ≠ []) (hP2ne : P2 ≠ [])
    (hP1hd : P1.head hP1ne = C ⟨i1, by omega⟩) (hP1last : P1.getLast hP1ne = C ⟨i2, by omega⟩)
    (hP2hd : P2.head hP2ne = C ⟨j1, by omega⟩) (hP2last : P2.getLast hP2ne = C ⟨j2, by omega⟩)
    (hP1int : ∀ k : Fin P1.length, 0 < k.val → k.val + 1 < P1.length → ∀ r : Fin c, P1[k] ≠ C r)
    (hP2int : ∀ k : Fin P2.length, 0 < k.val → k.val + 1 < P2.length → ∀ r : Fin c, P2[k] ≠ C r)
    (hP12int : ∀ (k1 : Fin P1.length) (k2 : Fin P2.length),
      0 < k1.val → k1.val + 1 < P1.length → 0 < k2.val → k2.val + 1 < P2.length →
      P1[k1] ≠ P2[k2])
    {k0 : Fin c} (hk0 : (i1 < k0.val ∧ k0.val < j1) ∨ (i2 < k0.val ∧ k0.val < j2)) :
    HasCycleIn G (S.erase (C k0))
      (c - (j1 - i1) - (j2 - i2) + (P1.length - 1) + (P2.length - 1)) := by
  let a1 := P1.length - 1
  let m1 := i2 - j1
  let a := a1 + m1
  let m2 := c - j2 + i1
  let b2 := P2.length - 1
  let b := m2 + b2
  have hlen_eq : a + b = c - (j1 - i1) - (j2 - i2) + (P1.length - 1) + (P2.length - 1) := by
    dsimp only [a, b, a1, m1, m2, b2]; omega
  rw [← hlen_eq]
  let f : Fin (a + 1) → V := fun r =>
    if hr : r.val ≤ a1 then P1[r.val]'(by omega)
    else C ⟨i2 - (r.val - a1), by omega⟩
  let g : Fin (b + 1) → V := fun r =>
    if hr : r.val ≤ m2 then C ⟨(c + i1 - r.val) % c, Nat.mod_lt _ (by omega)⟩
    else P2[P2.length - 1 - (r.val - m2)]'(by omega)
  have hP1_ne_k0 : ∀ (r : Fin P1.length), P1[r] ≠ C k0 := by
    intro r heq
    have hr := r.isLt
    by_cases h0 : r.val = 0
    · have : P1[r] = C ⟨i1, by omega⟩ := by
        change P1[r.val]'hr = C ⟨i1, by omega⟩
        rw [← hP1hd, List.head_eq_getElem]; congr 1
      have hv := congrArg Fin.val (hinj (this.symm.trans heq)); dsimp only at hv; omega
    · by_cases hl : r.val + 1 = P1.length
      · have : P1[r] = C ⟨i2, by omega⟩ := by
          change P1[r.val]'hr = C ⟨i2, by omega⟩
          rw [← hP1last, List.getLast_eq_getElem]; congr 1; omega
        have hv := congrArg Fin.val (hinj (this.symm.trans heq)); dsimp only at hv; omega
      · exact hP1int r (by omega) (by omega) k0 heq
  have hP2_ne_k0 : ∀ (r : Fin P2.length), P2[r] ≠ C k0 := by
    intro r heq
    have hr := r.isLt
    by_cases h0 : r.val = 0
    · have : P2[r] = C ⟨j1, by omega⟩ := by
        change P2[r.val]'hr = C ⟨j1, by omega⟩
        rw [← hP2hd, List.head_eq_getElem]; congr 1
      have hv := congrArg Fin.val (hinj (this.symm.trans heq)); dsimp only at hv; omega
    · by_cases hl : r.val + 1 = P2.length
      · have : P2[r] = C ⟨j2, by omega⟩ := by
          change P2[r.val]'hr = C ⟨j2, by omega⟩
          rw [← hP2last, List.getLast_eq_getElem]; congr 1; omega
        have hv := congrArg Fin.val (hinj (this.symm.trans heq)); dsimp only at hv; omega
      · exact hP2int r (by omega) (by omega) k0 heq
  refine HasCycleIn.of_two_paths (a := a) (b := b) (by omega) (by omega)
    (u := C ⟨i1, by omega⟩) (v := C ⟨j1, by omega⟩)
    (f := f) (g := g) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro r1 r2 heq; dsimp only [f] at heq
    split_ifs at heq with h1 h2 h2
    · have := (List.nodup_iff_injective_getElem.mp hP1sp.1)
        (a₁ := ⟨r1.val, by omega⟩) (a₂ := ⟨r2.val, by omega⟩) heq
      exact Fin.ext (congrArg (Fin.val : Fin P1.length → ℕ) this)
    · by_cases h10 : r1.val = 0
      · have : P1[r1.val]'(by omega) = C ⟨i1, by omega⟩ := by rw [← hP1hd, List.head_eq_getElem]; congr 1
        rw [this] at heq; have hv := congrArg Fin.val (hinj heq); dsimp only at hv; omega
      · by_cases h1a : r1.val = a1
        · have : P1[r1.val]'(by omega) = C ⟨i2, by omega⟩ := by rw [← hP1last, List.getLast_eq_getElem]; congr 1
          rw [this] at heq; have hv := congrArg Fin.val (hinj heq); dsimp only at hv; omega
        · exact (hP1int ⟨r1.val, by omega⟩ (by dsimp only; omega) (by dsimp only; omega) _ heq).elim
    · by_cases h20 : r2.val = 0
      · have : P1[r2.val]'(by omega) = C ⟨i1, by omega⟩ := by rw [← hP1hd, List.head_eq_getElem]; congr 1
        rw [this] at heq; have hv := congrArg Fin.val (hinj heq); dsimp only at hv; omega
      · by_cases h2a : r2.val = a1
        · have : P1[r2.val]'(by omega) = C ⟨i2, by omega⟩ := by rw [← hP1last, List.getLast_eq_getElem]; congr 1
          rw [this] at heq; have hv := congrArg Fin.val (hinj heq); dsimp only at hv; omega
        · exact (hP1int ⟨r2.val, by omega⟩ (by dsimp only; omega) (by dsimp only; omega) _ heq.symm).elim
    · have hv := congrArg Fin.val (hinj heq); dsimp only at hv; exact Fin.ext (by omega)
  · intro r1 r2 heq; dsimp only [g] at heq
    split_ifs at heq with h1 h2 h2
    · have hv := congrArg Fin.val (hinj heq); dsimp only at hv
      by_cases c1 : r1.val ≤ i1 <;> by_cases c2 : r2.val ≤ i1
      · rw [show c + i1 - r1.val = c + (i1 - r1.val) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega),
            show c + i1 - r2.val = c + (i1 - r2.val) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hv
        exact Fin.ext (by omega)
      · rw [show c + i1 - r1.val = c + (i1 - r1.val) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_of_lt (by omega)] at hv; omega
      · rw [Nat.mod_eq_of_lt (by omega), show c + i1 - r2.val = c + (i1 - r2.val) by omega, Nat.add_mod_left,
            Nat.mod_eq_of_lt (by omega)] at hv; omega
      · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv; exact Fin.ext (by omega)
    · by_cases h2end : r2.val = b
      · have : P2[P2.length - 1 - (r2.val - m2)]'(by omega) = C ⟨j1, by omega⟩ := by
          rw [← hP2hd, List.head_eq_getElem]; congr 1; omega
        rw [this] at heq; have hv := congrArg Fin.val (hinj heq); dsimp only at hv
        by_cases c1 : r1.val ≤ i1
        · rw [show c + i1 - r1.val = c + (i1 - r1.val) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hv; omega
        · rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
      · exact (hP2int ⟨P2.length - 1 - (r2.val - m2), by omega⟩ (by dsimp only; omega) (by dsimp only; omega) _ heq.symm).elim
    · by_cases h1end : r1.val = b
      · have : P2[P2.length - 1 - (r1.val - m2)]'(by omega) = C ⟨j1, by omega⟩ := by
          rw [← hP2hd, List.head_eq_getElem]; congr 1; omega
        rw [this] at heq; have hv := congrArg Fin.val (hinj heq); dsimp only at hv
        by_cases c2 : r2.val ≤ i1
        · rw [show c + i1 - r2.val = c + (i1 - r2.val) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hv; omega
        · rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
      · exact (hP2int ⟨P2.length - 1 - (r1.val - m2), by omega⟩ (by dsimp only; omega) (by dsimp only; omega) _ heq).elim
    · have := (List.nodup_iff_injective_getElem.mp hP2sp.1)
        (a₁ := ⟨P2.length - 1 - (r1.val - m2), by omega⟩)
        (a₂ := ⟨P2.length - 1 - (r2.val - m2), by omega⟩) heq
      have hv := congrArg Fin.val this; dsimp only at hv; exact Fin.ext (by omega)
  · intro r; dsimp only [f]; split_ifs with h
    · exact mem_erase.mpr ⟨hP1_ne_k0 ⟨r.val, by omega⟩, hP1mem _ (List.getElem_mem _)⟩
    · refine mem_erase.mpr ⟨fun heq => ?_, hmem _⟩
      have hv := congrArg Fin.val (hinj heq); dsimp only at hv; omega
  · intro r; dsimp only [g]; split_ifs with h
    · refine mem_erase.mpr ⟨fun heq => ?_, hmem _⟩
      have hv := congrArg Fin.val (hinj heq); dsimp only at hv
      by_cases c1 : r.val ≤ i1
      · rw [show c + i1 - r.val = c + (i1 - r.val) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hv; omega
      · rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
    · exact mem_erase.mpr ⟨hP2_ne_k0 ⟨P2.length - 1 - (r.val - m2), by omega⟩, hP2mem _ (List.getElem_mem _)⟩
  · dsimp only [f]; rw [dite_eq_left (by omega), ← List.head_eq_getElem hP1ne, hP1hd]
  · dsimp only [f]; rw [dite_eq_right (by omega)]; congr 1; apply Fin.ext; dsimp only [a, m1]; omega
  · dsimp only [g]; rw [dite_eq_left (by omega)]; congr 1; apply Fin.ext; dsimp only
    rw [Nat.sub_zero, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  · dsimp only [g]; rw [dite_eq_right (by omega)]
    have : P2[P2.length - 1 - (b - m2)]'(by omega) = P2.head hP2ne := by
      rw [List.head_eq_getElem]; congr 1; dsimp only [b, b2]; omega
    rw [this, hP2hd]
  · intro r; dsimp only [f]
    by_cases h1 : r.val + 1 ≤ a1
    · rw [dite_eq_left (by omega), dite_eq_left h1]
      exact List.isChain_iff_getElem.mp hP1sp.2 r.val (by omega)
    · by_cases h2 : r.val = a1
      · rw [dite_eq_left (by omega), dite_eq_right h1]
        have hPa : P1[r.val]'(by omega) = C ⟨i2, by omega⟩ := by rw [← hP1last, List.getLast_eq_getElem]; congr 1
        rw [hPa]
        have hst := (hadj ⟨i2 - 1, by omega⟩).symm
        convert hst using 2
        · apply Fin.ext; dsimp only; rw [show i2 - 1 + 1 = i2 by omega, Nat.mod_eq_of_lt (by omega)]
        · apply Fin.ext; dsimp only; omega
      · rw [dite_eq_right (by omega), dite_eq_right h1]
        have hst := (hadj ⟨i2 - (r.val + 1 - a1), by omega⟩).symm
        convert hst using 2
        apply Fin.ext; dsimp only
        rw [show i2 - (r.val + 1 - a1) + 1 = i2 - (r.val - a1) by omega, Nat.mod_eq_of_lt (by omega)]
  · intro r; dsimp only [g]
    by_cases h1 : r.val + 1 ≤ m2
    · rw [dite_eq_left (by omega), dite_eq_left h1]
      have hst := (hadj ⟨(c + i1 - (r.val + 1)) % c, Nat.mod_lt _ (by omega)⟩).symm
      convert hst using 2 <;>
        (apply Fin.ext; dsimp only; rw [Nat.mod_add_mod]; congr 1; omega)
    · by_cases h2 : r.val = m2
      · rw [dite_eq_left (by omega), dite_eq_right h1]
        have hm2_mod : (c + i1 - r.val) % c = j2 := by
          rw [h2]; dsimp only [m2]; rw [show c + i1 - (c - j2 + i1) = j2 by omega, Nat.mod_eq_of_lt hj2]
        have hC : C ⟨(c + i1 - r.val) % c, Nat.mod_lt _ (by omega)⟩ = P2[P2.length - 1]'(by omega) := by
          rw [← List.getLast_eq_getElem hP2ne, hP2last]; congr 1; exact Fin.ext hm2_mod
        rw [hC]
        have hst := (List.isChain_iff_getElem.mp hP2sp.2 (P2.length - 2) (by omega)).symm
        convert hst using 2 <;> omega
      · rw [dite_eq_right (by omega), dite_eq_right h1]
        have hst := (List.isChain_iff_getElem.mp hP2sp.2 (P2.length - 1 - (r.val + 1 - m2)) (by omega)).symm
        convert hst using 2 <;> omega
  · intro r1 r2 hr2_0 hr2_b; dsimp only [f, g]
    split_ifs with h1 h2 h2
    · by_cases h10 : r1.val = 0
      · have : P1[r1.val]'(by omega) = C ⟨i1, by omega⟩ := by rw [← hP1hd, List.head_eq_getElem]; congr 1
        rw [this]; intro heq; have hv := congrArg Fin.val (hinj heq); dsimp only at hv
        by_cases c2 : r2.val ≤ i1
        · rw [show c + i1 - r2.val = c + (i1 - r2.val) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hv; omega
        · rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
      · by_cases h1a : r1.val = a1
        · have : P1[r1.val]'(by omega) = C ⟨i2, by omega⟩ := by rw [← hP1last, List.getLast_eq_getElem]; congr 1
          rw [this]; intro heq; have hv := congrArg Fin.val (hinj heq); dsimp only at hv
          by_cases c2 : r2.val ≤ i1
          · rw [show c + i1 - r2.val = c + (i1 - r2.val) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hv; omega
          · rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
        · exact hP1int ⟨r1.val, by omega⟩ (by dsimp only; omega) (by dsimp only; omega) _
    · by_cases h10 : r1.val = 0
      · have : P1[r1.val]'(by omega) = C ⟨i1, by omega⟩ := by rw [← hP1hd, List.head_eq_getElem]; congr 1
        rw [this]
        exact (hP2int ⟨P2.length - 1 - (r2.val - m2), by omega⟩ (by dsimp only; omega) (by dsimp only; omega) _).symm
      · by_cases h1a : r1.val = a1
        · have : P1[r1.val]'(by omega) = C ⟨i2, by omega⟩ := by rw [← hP1last, List.getLast_eq_getElem]; congr 1
          rw [this]
          exact (hP2int ⟨P2.length - 1 - (r2.val - m2), by omega⟩ (by dsimp only; omega) (by dsimp only; omega) _).symm
        · exact hP12int ⟨r1.val, by omega⟩ ⟨P2.length - 1 - (r2.val - m2), by omega⟩
            (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)
    · intro heq; have hv := congrArg Fin.val (hinj heq); dsimp only at hv
      by_cases c2 : r2.val ≤ i1
      · rw [show c + i1 - r2.val = c + (i1 - r2.val) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hv; omega
      · rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
    · exact (hP2int ⟨P2.length - 1 - (r2.val - m2), by omega⟩ (by dsimp only; omega) (by dsimp only; omega) _).symm

/-- Section 8.4 Gap Exchange Lemma: if `y` outside `C` sees `C p1` and `C p2`, and `G.Adj (C a) (C b)`
    with `p1 < a < p2 < b < c`, `(a - p1) + (b - p2) <= 3`, and every displaced vertex in `F`,
    contradiction. -/
lemma gap_exchange_edge_forbidden [DecidableEq V] {G : SimpleGraph V} {S F : Finset V}
    {c : ℕ} {C : Fin c → V} (hinj : Function.Injective C)
    (hCmem : ∀ i, C i ∈ S)
    (hCadj : ∀ i : Fin c, G.Adj (C i) (C ⟨(i.val + 1) % c, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩))
    (hmax : ∀ L, c < L → ¬ HasCycleIn G S L)
    (hno_omit : ∀ m ∈ F, ∀ L, c ≤ L → ¬ HasCycleIn G (S.erase m) L)
    {y : V} (hyS : y ∈ S) (hyNC : ∀ r : Fin c, y ≠ C r)
    {p1 a p2 b : ℕ} (hp1a : p1 < a) (hap2 : a < p2) (hp2b : p2 < b) (hbc : b < c)
    (hyp1 : G.Adj y (C ⟨p1, by omega⟩)) (hyp2 : G.Adj y (C ⟨p2, by omega⟩))
    (hsum : (a - p1) + (b - p2) ≤ 3)
    (hdispF : ∀ k : Fin c, (p1 < k.val ∧ k.val < a) ∨ (p2 < k.val ∧ k.val < b) → C k ∈ F)
    (hab : G.Adj (C ⟨a, by omega⟩) (C ⟨b, by omega⟩)) : False := by
  have hp12 : C ⟨p1, by omega⟩ ≠ C ⟨p2, by omega⟩ := fun h => by
    have := congrArg Fin.val (hinj h); dsimp only at this; omega
  let P1 : List V := [C ⟨p1, by omega⟩, y, C ⟨p2, by omega⟩]
  let Q : List V := [C ⟨a, by omega⟩, C ⟨b, by omega⟩]
  have hP1sp : IsSimplePath G P1 :=
    ⟨by simp [P1, (hyNC _).symm, hyNC _, hp12],
      List.isChain_cons_cons.mpr ⟨hyp1.symm, List.isChain_cons_cons.mpr ⟨hyp2, List.isChain_singleton _⟩⟩⟩
  have hQsp : IsSimplePath G Q :=
    ⟨by simp [Q, hab.ne], List.isChain_cons_cons.mpr ⟨hab, List.isChain_singleton _⟩⟩
  have hP1mem : ∀ x ∈ P1, x ∈ S := fun x hx => by
    simp only [P1, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl; exact hCmem _; exact hyS; exact hCmem _
  have hQmem : ∀ x ∈ Q, x ∈ S := fun x hx => by
    simp only [Q, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl; exact hCmem _; exact hCmem _
  have hP1int : ∀ k : Fin P1.length, 0 < k.val → k.val + 1 < P1.length → ∀ r : Fin c, P1[k] ≠ C r := by
    rintro ⟨kv, hkv⟩ hk0 hkl r; dsimp only at hk0 hkl
    cases kv with
    | zero => omega
    | succ m => cases m with | zero => exact hyNC r | succ _ => simp [P1] at hkl; omega
  have hQint : ∀ k : Fin Q.length, 0 < k.val → k.val + 1 < Q.length → ∀ r : Fin c, Q[k] ≠ C r := by
    intro k hk0 hkl; simp [Q] at hkl; omega
  have hP1Qint : ∀ (k1 : Fin P1.length) (k2 : Fin Q.length),
      0 < k1.val → k1.val + 1 < P1.length → 0 < k2.val → k2.val + 1 < Q.length → P1[k1] ≠ Q[k2] := by
    intro _ k2 _ _ hk20 hk2l; simp [Q] at hk2l; omega
  by_cases hlong : c < c - (a - p1) - (b - p2) + (P1.length - 1) + (Q.length - 1)
  · exact hmax _ hlong (cycle_reconnect hinj hCmem hCadj hp1a hap2 hp2b hbc hP1sp hQsp
      hP1mem hQmem (by simp [P1]) (by simp [Q]) (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)
      rfl rfl rfl rfl hP1int hQint hP1Qint)
  · have hP1len : P1.length = 3 := rfl
    have hQlen : Q.length = 2 := rfl
    have hcases : (a - p1 = 2 ∧ b - p2 = 1) ∨ (a - p1 = 1 ∧ b - p2 = 2) := by omega
    rcases hcases with ⟨ha2, _⟩ | ⟨_, hb2⟩
    · let k0 : Fin c := ⟨p1 + 1, by omega⟩
      have hk0 : (p1 < k0.val ∧ k0.val < a) ∨ (p2 < k0.val ∧ k0.val < b) :=
        Or.inl ⟨by dsimp only [k0]; omega, by dsimp only [k0]; omega⟩
      have hcyc := cycle_reconnect_omitting hinj hCmem hCadj hp1a hap2 hp2b hbc hP1sp hQsp
        hP1mem hQmem (by simp [P1]) (by simp [Q]) (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)
        rfl rfl rfl rfl hP1int hQint hP1Qint hk0
      exact hno_omit (C k0) (hdispF k0 hk0) _ (by rw [hP1len, hQlen]; omega) hcyc
    · let k0 : Fin c := ⟨p2 + 1, by omega⟩
      have hk0 : (p1 < k0.val ∧ k0.val < a) ∨ (p2 < k0.val ∧ k0.val < b) :=
        Or.inr ⟨by dsimp only [k0]; omega, by dsimp only [k0]; omega⟩
      have hcyc := cycle_reconnect_omitting hinj hCmem hCadj hp1a hap2 hp2b hbc hP1sp hQsp
        hP1mem hQmem (by simp [P1]) (by simp [Q]) (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)
        rfl rfl rfl rfl hP1int hQint hP1Qint hk0
      exact hno_omit (C k0) (hdispF k0 hk0) _ (by rw [hP1len, hQlen]; omega) hcyc

/-- Crossing two internally disjoint `p, q`-paths `A, B` (`3 <= A.length`, `3 <= B.length`) by a
    simple path `R` from `A[x]` to `B[y]` internally avoiding `A ∪ B` yields a simple `p, q`-path
    `Q` inside `A ∪ B ∪ R` with `2 * (Q.length - 1) >= (A.length - 1) + (B.length - 1) + 2`,
    and either `(A.length - 1) + (B.length - 1) - 1 <= Q.length - 1` or `Q` omits a strict
    interior vertex of `A` or `B`. -/
lemma two_pq_arcs_link_long_path [DecidableEq V] {G : SimpleGraph V}
    {p q : V} {A B R : List V}
    (hAsp : IsSimplePath G A) (hBsp : IsSimplePath G B) (hRsp : IsSimplePath G R)
    (hA3 : 3 ≤ A.length) (hB3 : 3 ≤ B.length) (hR2 : 2 ≤ R.length)
    (hAne : A ≠ []) (hBne : B ≠ []) (hRne : R ≠ [])
    (hAhd : A.head hAne = p) (hAlast : A.getLast hAne = q)
    (hBhd : B.head hBne = p) (hBlast : B.getLast hBne = q)
    (hABint : ∀ (i : Fin A.length) (j : Fin B.length),
      0 < i.val → i.val + 1 < A.length → 0 < j.val → j.val + 1 < B.length → A[i] ≠ B[j])
    {x : Fin A.length} {y : Fin B.length}
    (hx0 : 0 < x.val) (hxl : x.val + 1 < A.length)
    (hy0 : 0 < y.val) (hyl : y.val + 1 < B.length)
    (hRhd : R.head hRne = A[x]) (hRlast : R.getLast hRne = B[y])
    (hRintA : ∀ k : Fin R.length, 0 < k.val → k.val + 1 < R.length → R[k] ∉ A)
    (hRintB : ∀ k : Fin R.length, 0 < k.val → k.val + 1 < R.length → R[k] ∉ B) :
    ∃ (Q : List V) (hQne : Q ≠ []),
      IsSimplePath G Q ∧ (∀ v ∈ Q, v ∈ A ∨ v ∈ B ∨ v ∈ R) ∧
      Q.head hQne = p ∧ Q.getLast hQne = q ∧
      A[x] ∈ Q ∧ B[y] ∈ Q ∧
      A.length + B.length ≤ 2 * (Q.length - 1) ∧
      (A.length + B.length - 3 ≤ Q.length - 1 ∨
        ∃ z, (z ∈ A ∨ z ∈ B) ∧ z ≠ p ∧ z ≠ q ∧ z ∉ Q) := by
  have build_way : ∀ (P1 P2 W : List V)
      (h1sp : IsSimplePath G P1) (h2sp : IsSimplePath G P2) (hWsp : IsSimplePath G W)
      (h13 : 3 ≤ P1.length) (h23 : 3 ≤ P2.length) (hW2 : 2 ≤ W.length)
      (h1ne : P1 ≠ []) (h2ne : P2 ≠ []) (hWne : W ≠ [])
      (h1hd : P1.head h1ne = p) (h1last : P1.getLast h1ne = q)
      (h2hd : P2.head h2ne = p) (h2last : P2.getLast h2ne = q)
      (h12int : ∀ (i : Fin P1.length) (j : Fin P2.length),
        0 < i.val → i.val + 1 < P1.length → 0 < j.val → j.val + 1 < P2.length → P1[i] ≠ P2[j])
      (ix : Fin P1.length) (iy : Fin P2.length)
      (hix0 : 0 < ix.val) (hixl : ix.val + 1 < P1.length)
      (hiy0 : 0 < iy.val) (hiyl : iy.val + 1 < P2.length)
      (hWhd : W.head hWne = P1[ix]) (hWlast : W.getLast hWne = P2[iy])
      (hWint1 : ∀ k : Fin W.length, 0 < k.val → k.val + 1 < W.length → W[k] ∉ P1)
      (hWint2 : ∀ k : Fin W.length, 0 < k.val → k.val + 1 < W.length → W[k] ∉ P2),
      ∃ (Q : List V) (hQne : Q ≠ []),
        IsSimplePath G Q ∧ (∀ v ∈ Q, v ∈ P1 ∨ v ∈ P2 ∨ v ∈ W) ∧
        Q.head hQne = p ∧ Q.getLast hQne = q ∧
        P1[ix] ∈ Q ∧ P2[iy] ∈ Q ∧
        Q.length - 1 = ix.val + (W.length - 1) + (P2.length - 1 - iy.val) ∧
        (P1.length + P2.length - 3 ≤ Q.length - 1 ∨
          ∃ z, (z ∈ P1 ∨ z ∈ P2) ∧ z ≠ p ∧ z ≠ q ∧ z ∉ Q) := by
    intro P1 P2 W h1sp h2sp hWsp h13 h23 hW2 h1ne h2ne hWne h1hd h1last h2hd h2last h12int
      ix iy hix0 hixl hiy0 hiyl hWhd hWlast hWint1 hWint2
    let Pref := P1.take (ix.val + 1)
    let Suff := P2.drop iy.val
    have hPref_len : Pref.length = ix.val + 1 := List.length_take_of_le (by omega)
    have hSuff_len : Suff.length = P2.length - iy.val := List.length_drop
    have hPref_ne : Pref ≠ [] := by intro h; rw [h] at hPref_len; simp at hPref_len
    have hSuff_ne : Suff ≠ [] := by intro h; rw [h] at hSuff_len; simp at hSuff_len; omega
    have hPref_sp : IsSimplePath G Pref :=
      ⟨h1sp.1.sublist (List.take_sublist _ _), h1sp.2.prefix (List.take_prefix _ _)⟩
    have hSuff_sp : IsSimplePath G Suff :=
      ⟨h2sp.1.sublist (List.drop_sublist _ _), h2sp.2.suffix (List.drop_suffix _ _)⟩
    have hPref_hd : Pref.head hPref_ne = p := by
      rw [List.head_eq_getElem, List.getElem_take, ← List.head_eq_getElem h1ne, h1hd]
    have hPref_last : Pref.getLast hPref_ne = P1[ix] := by
      rw [List.getLast_eq_getElem, List.getElem_take]; congr 1; omega
    have hSuff_hd : Suff.head hSuff_ne = P2[iy] := by
      rw [List.head_eq_getElem, List.getElem_drop]
      change P2[iy.val + 0]'(by omega) = P2[iy.val]'iy.isLt; congr 1
    have hSuff_last : Suff.getLast hSuff_ne = q := by
      rw [List.getLast_eq_getElem, List.getElem_drop, ← h2last, List.getLast_eq_getElem]
      congr 1; omega
    have hpq : p ≠ q := fun heq => by
      have h1 : P1[0]'(by omega) = P1[P1.length - 1]'(by omega) := by
        rw [← List.head_eq_getElem h1ne, ← List.getLast_eq_getElem h1ne, h1hd, h1last, heq]
      have := (List.nodup_iff_injective_getElem.mp h1sp.1)
        (a₁ := ⟨0, by omega⟩) (a₂ := ⟨P1.length - 1, by omega⟩) h1
      have hv := congrArg (Fin.val : Fin P1.length → ℕ) this; dsimp only at hv; omega
    have hP1_ne_P2 : ∀ (i : Fin P1.length) (j : Fin P2.length),
        i.val ≤ ix.val → iy.val ≤ j.val → P1[i] ≠ P2[j] := by
      intro i j hi hj heq
      have hi_lt := i.isLt; have hj_lt := j.isLt
      by_cases hi0 : i.val = 0
      · have hp : P1[i] = p := by
          change P1[i.val]'hi_lt = p; rw [← h1hd, List.head_eq_getElem]; congr 1
        by_cases hjl : j.val + 1 = P2.length
        · have hq : P2[j] = q := by
            change P2[j.val]'hj_lt = q; rw [← h2last, List.getLast_eq_getElem]; congr 1; omega
          exact hpq (hp.symm.trans (heq.trans hq))
        · have h0 : P2[0]'(by omega) = P2[j] := by
            rw [← List.head_eq_getElem h2ne, h2hd, ← hp, heq]
          have := (List.nodup_iff_injective_getElem.mp h2sp.1)
            (a₁ := ⟨0, by omega⟩) (a₂ := j) h0
          have hv := congrArg Fin.val this; dsimp only at hv; omega
      · by_cases hjl : j.val + 1 = P2.length
        · have hq : P2[j] = q := by
            change P2[j.val]'hj_lt = q; rw [← h2last, List.getLast_eq_getElem]; congr 1; omega
          have hl : P1[P1.length - 1]'(by omega) = P1[i] := by
            rw [← List.getLast_eq_getElem h1ne, h1last, ← hq, heq]
          have := (List.nodup_iff_injective_getElem.mp h1sp.1)
            (a₁ := ⟨P1.length - 1, by omega⟩) (a₂ := i) hl
          have hv := congrArg Fin.val this; dsimp only at hv; omega
        · exact h12int i j (by omega) (by omega) (by omega) (by omega) heq
    have hdisj1 : ∀ a ∈ Pref, ∀ b ∈ W.tail, a ≠ b := by
      intro a ha b hb heq; subst heq
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
      have hi' : i ≤ ix.val := by rw [hPref_len] at hi; omega
      have ha_eq : Pref[i]'hi = P1[i]'(by omega) := List.getElem_take
      rw [ha_eq] at hb
      obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hb
      have hk1 : k + 1 < W.length := by rw [List.length_tail] at hk; omega
      have hget' : W[k + 1]'hk1 = P1[i]'(by omega) := by rw [← List.getElem_tail (h := hk)]; exact hget
      by_cases hkl : k + 2 = W.length
      · have hw : W[k + 1]'hk1 = P2[iy] := by rw [← hWlast, List.getLast_eq_getElem]; congr 1; omega
        exact hP1_ne_P2 ⟨i, by omega⟩ iy hi' le_rfl (hget'.symm.trans hw)
      · exact hWint1 ⟨k + 1, hk1⟩ (by dsimp only; omega) (by dsimp only; omega)
          (hget' ▸ List.getElem_mem _)
    obtain ⟨hMsp, hMne, hMhd, hMlast, hMmem⟩ :=
      C12Rooted16_concat_simplePath hPref_sp hWsp hPref_ne hWne (hPref_last.trans hWhd.symm) hdisj1
    let M := Pref ++ W.tail
    have hdisj2 : ∀ a ∈ M, ∀ b ∈ Suff.tail, a ≠ b := by
      intro a ha b hb heq; subst heq
      obtain ⟨j, hj, hget_j⟩ := List.getElem_of_mem hb
      have hj1 : iy.val + (j + 1) < P2.length := by rw [List.length_tail, hSuff_len] at hj; omega
      have hget_j' : P2[iy.val + (j + 1)]'hj1 = a := by
        rw [← hget_j, List.getElem_tail, List.getElem_drop]
      rw [hMmem] at ha
      rcases ha with haP | haW
      · obtain ⟨i, hi, hget_i⟩ := List.getElem_of_mem haP
        have hi' : i ≤ ix.val := by rw [hPref_len] at hi; omega
        have hget_i' : P1[i]'(by omega) = a := by rw [← hget_i, List.getElem_take]
        exact hP1_ne_P2 ⟨i, by omega⟩ ⟨iy.val + (j + 1), hj1⟩ hi' (by dsimp only; omega)
          (hget_i'.trans hget_j'.symm)
      · obtain ⟨k, hk, hget_k⟩ := List.getElem_of_mem haW
        by_cases hk0 : k = 0
        · have hw : W[k]'hk = P1[ix] := by rw [← hWhd, List.head_eq_getElem]; congr 1
          exact hP1_ne_P2 ix ⟨iy.val + (j + 1), hj1⟩ le_rfl (by dsimp only; omega)
            (hw.symm.trans (hget_k.trans hget_j'.symm))
        · by_cases hkl : k + 1 = W.length
          · have hw : W[k]'hk = P2[iy] := by rw [← hWlast, List.getLast_eq_getElem]; congr 1; omega
            have := (List.nodup_iff_injective_getElem.mp h2sp.1)
              (a₁ := iy) (a₂ := ⟨iy.val + (j + 1), hj1⟩) (hw.symm.trans (hget_k.trans hget_j'.symm))
            have hv := congrArg Fin.val this; dsimp only at hv; omega
          · exact hWint2 ⟨k, hk⟩ (by dsimp only; omega) (by dsimp only; omega)
              (hget_k.symm ▸ hget_j' ▸ List.getElem_mem _)
    obtain ⟨hQsp, hQne, hQhd, hQlast, hQmem⟩ :=
      C12Rooted16_concat_simplePath hMsp hSuff_sp hMne hSuff_ne (hMlast.trans (hWlast.trans hSuff_hd.symm)) hdisj2
    let Q := M ++ Suff.tail
    have hQlen_eq : Q.length - 1 = ix.val + (W.length - 1) + (P2.length - 1 - iy.val) := by
      dsimp only [Q, M]
      simp only [List.length_append, List.length_tail, hPref_len, hSuff_len]; omega
    refine ⟨Q, hQne, hQsp, fun v hv => ?_, hQhd.trans (hMhd.trans hPref_hd), hQlast.trans hSuff_last,
      (hQmem _).mpr (Or.inl ((hMmem _).mpr (Or.inr (hWhd ▸ List.head_mem hWne)))),
      (hQmem _).mpr (Or.inl ((hMmem _).mpr (Or.inr (hWlast ▸ List.getLast_mem hWne)))),
      hQlen_eq, ?_⟩
    · rw [hQmem] at hv
      rcases hv with hM | hS
      · rw [hMmem] at hM
        rcases hM with hP | hW
        · exact Or.inl (List.mem_of_mem_take hP)
        · exact Or.inr (Or.inr hW)
      · exact Or.inr (Or.inl (List.mem_of_mem_drop hS))
    · by_cases hskip1 : ix.val + 2 < P1.length
      · right
        let z := P1[P1.length - 2]'(by omega)
        have hzP1 : z ∈ P1 := List.getElem_mem _
        have hzp : z ≠ p := fun heq => by
          have h0 : P1[P1.length - 2]'(by omega) = P1[0]'(by omega) := by
            rw [← List.head_eq_getElem h1ne, h1hd]; exact heq
          have := (List.nodup_iff_injective_getElem.mp h1sp.1)
            (a₁ := ⟨P1.length - 2, by omega⟩) (a₂ := ⟨0, by omega⟩) h0
          have hv := congrArg Fin.val this; dsimp only at hv; omega
        have hzq : z ≠ q := fun heq => by
          have h0 : P1[P1.length - 2]'(by omega) = P1[P1.length - 1]'(by omega) := by
            rw [← List.getLast_eq_getElem h1ne, h1last]; exact heq
          have := (List.nodup_iff_injective_getElem.mp h1sp.1)
            (a₁ := ⟨P1.length - 2, by omega⟩) (a₂ := ⟨P1.length - 1, by omega⟩) h0
          have hv := congrArg Fin.val this; dsimp only at hv; omega
        refine ⟨z, Or.inl hzP1, hzp, hzq, fun hzQ => ?_⟩
        rw [hQmem] at hzQ
        rcases hzQ with hzM | hzS
        · rw [hMmem] at hzM
          rcases hzM with hzPref | hzW
          · obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hzPref
            have hi' : i ≤ ix.val := by rw [hPref_len] at hi; omega
            rw [List.getElem_take] at hget
            have := (List.nodup_iff_injective_getElem.mp h1sp.1)
              (a₁ := ⟨i, by omega⟩) (a₂ := ⟨P1.length - 2, by omega⟩) hget
            have hv := congrArg Fin.val this; dsimp only at hv; omega
          · obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hzW
            by_cases hk0 : k = 0
            · have hw : W[k]'hk = P1[ix] := by rw [← hWhd, List.head_eq_getElem]; congr 1
              have := (List.nodup_iff_injective_getElem.mp h1sp.1)
                (a₁ := ix) (a₂ := ⟨P1.length - 2, by omega⟩) (hw.symm.trans hget)
              have hv := congrArg Fin.val this; dsimp only at hv; omega
            · by_cases hkl : k + 1 = W.length
              · have hw : W[k]'hk = P2[iy] := by rw [← hWlast, List.getLast_eq_getElem]; congr 1; omega
                exact h12int ⟨P1.length - 2, by omega⟩ iy (by dsimp only; omega) (by dsimp only; omega)
                  hiy0 hiyl (hget.symm.trans hw)
              · exact hWint1 ⟨k, hk⟩ (by dsimp only; omega) (by dsimp only; omega) (hget ▸ hzP1)
        · obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hzS
          rw [List.getElem_drop] at hget
          have hj' : iy.val + j < P2.length := by rw [hSuff_len] at hj; omega
          by_cases hjl : iy.val + j + 1 = P2.length
          · exact hzq (hget.symm.trans (by rw [← h2last, List.getLast_eq_getElem]; congr 1; omega))
          · exact h12int ⟨P1.length - 2, by omega⟩ ⟨iy.val + j, hj'⟩
              (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega) hget.symm
      · by_cases hskip2 : 1 < iy.val
        · right
          let z := P2[1]'(by omega)
          have hzP2 : z ∈ P2 := List.getElem_mem _
          have hzp : z ≠ p := fun heq => by
            have h0 : P2[1]'(by omega) = P2[0]'(by omega) := by
              rw [← List.head_eq_getElem h2ne, h2hd]; exact heq
            have := (List.nodup_iff_injective_getElem.mp h2sp.1)
              (a₁ := ⟨1, by omega⟩) (a₂ := ⟨0, by omega⟩) h0
            have hv := congrArg Fin.val this; dsimp only at hv; omega
          have hzq : z ≠ q := fun heq => by
            have h0 : P2[1]'(by omega) = P2[P2.length - 1]'(by omega) := by
              rw [← List.getLast_eq_getElem h2ne, h2last]; exact heq
            have := (List.nodup_iff_injective_getElem.mp h2sp.1)
              (a₁ := ⟨1, by omega⟩) (a₂ := ⟨P2.length - 1, by omega⟩) h0
            have hv := congrArg Fin.val this; dsimp only at hv; omega
          refine ⟨z, Or.inr hzP2, hzp, hzq, fun hzQ => ?_⟩
          rw [hQmem] at hzQ
          rcases hzQ with hzM | hzS
          · rw [hMmem] at hzM
            rcases hzM with hzPref | hzW
            · obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hzPref
              have hi' : i ≤ ix.val := by rw [hPref_len] at hi; omega
              rw [List.getElem_take] at hget
              by_cases hi0 : i = 0
              · exact hzp (hget.symm.trans (by rw [← h1hd, List.head_eq_getElem]; congr 1))
              · exact h12int ⟨i, by omega⟩ ⟨1, by omega⟩
                  (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega) hget
            · obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hzW
              by_cases hk0 : k = 0
              · have hw : W[k]'hk = P1[ix] := by rw [← hWhd, List.head_eq_getElem]; congr 1
                exact h12int ix ⟨1, by omega⟩ hix0 hixl (by dsimp only; omega) (by dsimp only; omega)
                  (hw.symm.trans hget)
              · by_cases hkl : k + 1 = W.length
                · have hw : W[k]'hk = P2[iy] := by rw [← hWlast, List.getLast_eq_getElem]; congr 1; omega
                  have := (List.nodup_iff_injective_getElem.mp h2sp.1)
                    (a₁ := iy) (a₂ := ⟨1, by omega⟩) (hw.symm.trans hget)
                  have hv := congrArg Fin.val this; dsimp only at hv; omega
                · exact hWint2 ⟨k, hk⟩ (by dsimp only; omega) (by dsimp only; omega) (hget ▸ hzP2)
          · obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hzS
            rw [List.getElem_drop] at hget
            have hj' : iy.val + j < P2.length := by rw [hSuff_len] at hj; omega
            have := (List.nodup_iff_injective_getElem.mp h2sp.1)
              (a₁ := ⟨iy.val + j, hj'⟩) (a₂ := ⟨1, by omega⟩) hget
            have hv := congrArg Fin.val this; dsimp only at hv; omega
        · left; omega
  obtain ⟨Q1, hQ1ne, hQ1sp, hQ1mem, hQ1hd, hQ1last, hQ1x, hQ1y, hQ1len, hQ1ext⟩ :=
    build_way A B R hAsp hBsp hRsp hA3 hB3 hR2 hAne hBne hRne hAhd hAlast hBhd hBlast
      hABint x y hx0 hxl hy0 hyl hRhd hRlast hRintA hRintB
  have hRr_ne : R.reverse ≠ [] := List.reverse_ne_nil_iff.mpr hRne
  have hRr_intB : ∀ k : Fin R.reverse.length, 0 < k.val → k.val + 1 < R.reverse.length → R.reverse[k] ∉ B := by
    intro k hk0 hkl
    have hlt : k.val < R.length := by simpa using k.isLt
    have hkl' : k.val + 1 < R.length := by simpa using hkl
    change R.reverse[k.val]'k.isLt ∉ B; rw [List.getElem_reverse]
    exact hRintB ⟨R.length - 1 - k.val, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
  have hRr_intA : ∀ k : Fin R.reverse.length, 0 < k.val → k.val + 1 < R.reverse.length → R.reverse[k] ∉ A := by
    intro k hk0 hkl
    have hlt : k.val < R.length := by simpa using k.isLt
    have hkl' : k.val + 1 < R.length := by simpa using hkl
    change R.reverse[k.val]'k.isLt ∉ A; rw [List.getElem_reverse]
    exact hRintA ⟨R.length - 1 - k.val, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
  obtain ⟨Q2, hQ2ne, hQ2sp, hQ2mem, hQ2hd, hQ2last, hQ2y, hQ2x, hQ2len, hQ2ext⟩ :=
    build_way B A R.reverse hBsp hAsp hRsp.reverse hB3 hA3 (by simp; omega) hBne hAne hRr_ne
      hBhd hBlast hAhd hAlast (fun i j hi0 hil hj0 hjl => (hABint j i hj0 hjl hi0 hil).symm)
      y x hy0 hyl hx0 hxl (by rw [List.head_reverse]; exact hRlast)
      (by rw [List.getLast_reverse]; exact hRhd) hRr_intB hRr_intA
  rw [List.length_reverse] at hQ2len
  by_cases h12 : Q2.length ≤ Q1.length
  · exact ⟨Q1, hQ1ne, hQ1sp, hQ1mem, hQ1hd, hQ1last, hQ1x, hQ1y, by omega, hQ1ext⟩
  · refine ⟨Q2, hQ2ne, hQ2sp, fun v hv => ?_, hQ2hd, hQ2last, hQ2x, hQ2y, by omega, ?_⟩
    · rcases hQ2mem v hv with hB | hA | hR
      · exact Or.inr (Or.inl hB)
      · exact Or.inl hA
      · exact Or.inr (Or.inr (List.mem_reverse.mp hR))
    · rcases hQ2ext with hlong | ⟨z, hz, hzp, hzq, hzQ⟩
      · exact Or.inl (by omega)
      · exact Or.inr ⟨z, hz.symm, hzp, hzq, hzQ⟩

/-- Close two internally disjoint `p, q`-paths `A` and `B` inside `S` into a cycle of length
    `(A.length - 1) + (B.length - 1)`. -/
lemma cycle_of_two_pq_paths [DecidableEq V] {G : SimpleGraph V} {S : Finset V}
    {p q : V} {A B : List V}
    (hAsp : IsSimplePath G A) (hBsp : IsSimplePath G B)
    (hAmem : ∀ x ∈ A, x ∈ S) (hBmem : ∀ x ∈ B, x ∈ S)
    (hA2 : 2 ≤ A.length) (hB2 : 2 ≤ B.length)
    (hAne : A ≠ []) (hBne : B ≠ [])
    (hAhd : A.head hAne = p) (hAlast : A.getLast hAne = q)
    (hBhd : B.head hBne = p) (hBlast : B.getLast hBne = q)
    (hABint : ∀ (i : Fin A.length) (j : Fin B.length),
      0 < i.val → i.val + 1 < A.length → 0 < j.val → j.val + 1 < B.length → A[i] ≠ B[j]) :
    HasCycleIn G S ((A.length - 1) + (B.length - 1)) := by
  have hpq : p ≠ q := fun heq => by
    have h1 : A[0]'(by omega) = A[A.length - 1]'(by omega) := by
      rw [← List.head_eq_getElem hAne, ← List.getLast_eq_getElem hAne, hAhd, hAlast, heq]
    have := (List.nodup_iff_injective_getElem.mp hAsp.1)
      (a₁ := ⟨0, by omega⟩) (a₂ := ⟨A.length - 1, by omega⟩) h1
    have hv := congrArg Fin.val this; dsimp only at hv; omega
  refine HasCycleIn.of_two_paths (a := A.length - 1) (b := B.length - 1) (by omega) (by omega)
    (u := p) (v := q) (f := fun i => A[i.val]'(by omega)) (g := fun j => B[j.val]'(by omega))
    ?_ ?_ (fun i => hAmem _ (List.getElem_mem _)) (fun j => hBmem _ (List.getElem_mem _))
    (by rw [← List.head_eq_getElem hAne, hAhd]) (by rw [← List.getLast_eq_getElem hAne, hAlast])
    (by rw [← List.head_eq_getElem hBne, hBhd]) (by rw [← List.getLast_eq_getElem hBne, hBlast])
    (fun i => List.isChain_iff_getElem.mp hAsp.2 i.val (by omega))
    (fun j => List.isChain_iff_getElem.mp hBsp.2 j.val (by omega)) ?_
  · intro i1 i2 hEq
    have := (List.nodup_iff_injective_getElem.mp hAsp.1)
      (a₁ := ⟨i1.val, by omega⟩) (a₂ := ⟨i2.val, by omega⟩) hEq
    exact Fin.ext (congrArg (Fin.val : Fin A.length → ℕ) this)
  · intro j1 j2 hEq
    have := (List.nodup_iff_injective_getElem.mp hBsp.1)
      (a₁ := ⟨j1.val, by omega⟩) (a₂ := ⟨j2.val, by omega⟩) hEq
    exact Fin.ext (congrArg (Fin.val : Fin B.length → ℕ) this)
  · intro i j hj0 hjb heq
    by_cases hi0 : i.val = 0
    · have hp : A[i.val]'(by omega) = p := by rw [← hAhd, List.head_eq_getElem]; congr 1
      have h0 : B[0]'(by omega) = B[j.val]'(by omega) := by
        rw [← List.head_eq_getElem hBne, hBhd, ← hp, heq]
      have := (List.nodup_iff_injective_getElem.mp hBsp.1) (a₁ := ⟨0, by omega⟩) (a₂ := ⟨j.val, by omega⟩) h0
      have hv := congrArg Fin.val this; dsimp only at hv; omega
    · by_cases hil : i.val = A.length - 1
      · have hq : A[i.val]'(by omega) = q := by rw [← hAlast, List.getLast_eq_getElem]; congr 1
        have hl : B[B.length - 1]'(by omega) = B[j.val]'(by omega) := by
          rw [← List.getLast_eq_getElem hBne, hBlast, ← hq, heq]
        have := (List.nodup_iff_injective_getElem.mp hBsp.1) (a₁ := ⟨B.length - 1, by omega⟩) (a₂ := ⟨j.val, by omega⟩) hl
        have hv := congrArg Fin.val this; dsimp only at hv; omega
      · exact hABint ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
          (by dsimp only; omega) (by dsimp only; omega) heq

/-- Given three pairwise internally disjoint `p, q`-paths `A, B, C` in `S` (each of length `>= 3`),
    if there is a path in `S \ {p, q}` between two distinct interiors, then after trimming we obtain
    a simple path `R` in `S \ {p, q}` linking the interiors of two of `{A, B, C}` while internally
    avoiding all three paths. -/
lemma exists_clean_crossing_of_three_pq [DecidableEq V] {G : SimpleGraph V} {S : Finset V}
    {p q : V} {P0 P1 P2 : List V}
    (h0sp : IsSimplePath G P0) (h1sp : IsSimplePath G P1) (h2sp : IsSimplePath G P2)
    (_h03 : 3 ≤ P0.length) (_h13 : 3 ≤ P1.length) (_h23 : 3 ≤ P2.length)
    (h0ne : P0 ≠ []) (h1ne : P1 ≠ []) (h2ne : P2 ≠ [])
    (h0hd : P0.head h0ne = p) (h0last : P0.getLast h0ne = q)
    (h1hd : P1.head h1ne = p) (h1last : P1.getLast h1ne = q)
    (h2hd : P2.head h2ne = p) (h2last : P2.getLast h2ne = q)
    (h01 : ∀ (i : Fin P0.length) (j : Fin P1.length),
      0 < i.val → i.val + 1 < P0.length → 0 < j.val → j.val + 1 < P1.length → P0[i] ≠ P1[j])
    (h02 : ∀ (i : Fin P0.length) (j : Fin P2.length),
      0 < i.val → i.val + 1 < P0.length → 0 < j.val → j.val + 1 < P2.length → P0[i] ≠ P2[j])
    (h12 : ∀ (i : Fin P1.length) (j : Fin P2.length),
      0 < i.val → i.val + 1 < P1.length → 0 < j.val → j.val + 1 < P2.length → P1[i] ≠ P2[j])
    {L : List V} (hLsp : IsSimplePath G L) (hLmem : ∀ x ∈ L, x ∈ S \ {p, q}) (hLne : L ≠ [])
    (hLhd : L.head hLne ∈ P0.toFinset \ {p, q} ∨ L.head hLne ∈ P1.toFinset \ {p, q} ∨ L.head hLne ∈ P2.toFinset \ {p, q})
    (hLlast : L.getLast hLne ∈ P0.toFinset \ {p, q} ∨ L.getLast hLne ∈ P1.toFinset \ {p, q} ∨ L.getLast hLne ∈ P2.toFinset \ {p, q})
    (hdiff : ¬ (L.head hLne ∈ P0.toFinset \ {p, q} ∧ L.getLast hLne ∈ P0.toFinset \ {p, q}) ∧
             ¬ (L.head hLne ∈ P1.toFinset \ {p, q} ∧ L.getLast hLne ∈ P1.toFinset \ {p, q}) ∧
             ¬ (L.head hLne ∈ P2.toFinset \ {p, q} ∧ L.getLast hLne ∈ P2.toFinset \ {p, q})) :
    let I0 := P0.toFinset \ {p, q}
    let I1 := P1.toFinset \ {p, q}
    let I2 := P2.toFinset \ {p, q}
    ∃ (R : List V) (hRne : R ≠ []),
      IsSimplePath G R ∧ (∀ x ∈ R, x ∈ S \ {p, q}) ∧ 2 ≤ R.length ∧
      (∀ k : Fin R.length, 0 < k.val → k.val + 1 < R.length →
        R[k] ∉ P0 ∧ R[k] ∉ P1 ∧ R[k] ∉ P2) ∧
      ((R.head hRne ∈ I0 ∧ R.getLast hRne ∈ I1) ∨
       (R.head hRne ∈ I0 ∧ R.getLast hRne ∈ I2) ∨
       (R.head hRne ∈ I1 ∧ R.getLast hRne ∈ I2)) := by
  intro I0 I1 I2
  have hmemI : ∀ (P : List V) (hPsp : IsSimplePath G P) (hPne : P ≠ [])
      (_ : P.head hPne = p) (_ : P.getLast hPne = q) (v : V),
      v ∈ P.toFinset \ {p, q} → ∃ i : Fin P.length, 0 < i.val ∧ i.val + 1 < P.length ∧ P[i] = v := by
    intro P _ hPne hPhd hPlast v hv
    obtain ⟨hvP, hvNPQ⟩ := mem_sdiff.mp hv
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hvP)
    have hpos : 0 < P.length := List.length_pos_iff_ne_nil.mpr hPne
    refine ⟨⟨i, hi⟩, ?_, ?_, rfl⟩
    · dsimp only; by_contra h0; have : i = 0 := by omega
      subst this; rw [← List.head_eq_getElem hPne, hPhd] at hvNPQ
      exact hvNPQ (mem_insert_self p {q})
    · dsimp only; by_contra hl; have : i = P.length - 1 := by omega
      have hEq : P[i]'hi = P.getLast hPne := by rw [List.getLast_eq_getElem]; congr 1
      rw [hEq, hPlast] at hvNPQ
      exact hvNPQ (mem_insert_of_mem (mem_singleton_self q))
  have hd01 : Disjoint I0 I1 := Finset.disjoint_left.mpr fun v h0 h1 => by
    obtain ⟨i, hi0, hil, rfl⟩ := hmemI P0 h0sp h0ne h0hd h0last v h0
    obtain ⟨j, hj0, hjl, hj⟩ := hmemI P1 h1sp h1ne h1hd h1last _ h1
    exact h01 i j hi0 hil hj0 hjl hj.symm
  have hd02 : Disjoint I0 I2 := Finset.disjoint_left.mpr fun v h0 h2 => by
    obtain ⟨i, hi0, hil, rfl⟩ := hmemI P0 h0sp h0ne h0hd h0last v h0
    obtain ⟨j, hj0, hjl, hj⟩ := hmemI P2 h2sp h2ne h2hd h2last _ h2
    exact h02 i j hi0 hil hj0 hjl hj.symm
  have hd12 : Disjoint I1 I2 := Finset.disjoint_left.mpr fun v h1 h2 => by
    obtain ⟨i, hi0, hil, rfl⟩ := hmemI P1 h1sp h1ne h1hd h1last v h1
    obtain ⟨j, hj0, hjl, hj⟩ := hmemI P2 h2sp h2ne h2hd h2last _ h2
    exact h12 i j hi0 hil hj0 hjl hj.symm
  let U := I0 ∪ I1 ∪ I2
  -- Find a minimal-length simple path in `S \ {p, q}` between two different sets among `{I0, I1, I2}`.
  have hex_min : ∀ n : ℕ, ∀ W : List V, W.length ≤ n →
      IsSimplePath G W → (∀ x ∈ W, x ∈ S \ {p, q}) → ∀ hWne : W ≠ [],
      W.head hWne ∈ U → W.getLast hWne ∈ U →
      (¬ (W.head hWne ∈ I0 ∧ W.getLast hWne ∈ I0) ∧
       ¬ (W.head hWne ∈ I1 ∧ W.getLast hWne ∈ I1) ∧
       ¬ (W.head hWne ∈ I2 ∧ W.getLast hWne ∈ I2)) →
      ∃ (R : List V) (hRne : R ≠ []),
        IsSimplePath G R ∧ (∀ x ∈ R, x ∈ S \ {p, q}) ∧ 2 ≤ R.length ∧
        (∀ k : Fin R.length, 0 < k.val → k.val + 1 < R.length → R[k] ∉ U) ∧
        R.head hRne ∈ U ∧ R.getLast hRne ∈ U ∧
        (¬ (R.head hRne ∈ I0 ∧ R.getLast hRne ∈ I0) ∧
         ¬ (R.head hRne ∈ I1 ∧ R.getLast hRne ∈ I1) ∧
         ¬ (R.head hRne ∈ I2 ∧ R.getLast hRne ∈ I2)) := by
    intro n
    induction n with
    | zero => intro W hWlen _ _ hWne; exfalso; have := List.length_pos_iff_ne_nil.mpr hWne; omega
    | succ n ih =>
      intro W hWlen hWsp hWmem hWne hWhdU hWlastU hWdiff
      have hW2 : 2 ≤ W.length := by
        by_contra hlt
        have hpos := List.length_pos_iff_ne_nil.mpr hWne
        have hEq : W.head hWne = W.getLast hWne := by
          rw [List.head_eq_getElem, List.getLast_eq_getElem]; congr 1; omega
        rw [hEq] at hWhdU hWdiff
        simp only [U, mem_union] at hWhdU
        rcases hWhdU with (h | h) | h
        · exact hWdiff.1 ⟨h, h⟩
        · exact hWdiff.2.1 ⟨h, h⟩
        · exact hWdiff.2.2 ⟨h, h⟩
      by_cases hint : ∀ k : Fin W.length, 0 < k.val → k.val + 1 < W.length → W[k] ∉ U
      · exact ⟨W, hWne, hWsp, hWmem, hW2, hint, hWhdU, hWlastU, hWdiff⟩
      · push Not at hint
        obtain ⟨k, hk0, hkl, hkU⟩ := hint
        let W1 := W.take (k.val + 1)
        let W2 := W.drop k.val
        have hW1len : W1.length = k.val + 1 := List.length_take_of_le (by omega)
        have hW2len : W2.length = W.length - k.val := List.length_drop
        have hW1ne : W1 ≠ [] := by intro h; rw [h] at hW1len; simp at hW1len
        have hW2ne : W2 ≠ [] := by intro h; rw [h] at hW2len; simp at hW2len; omega
        have hW1hd : W1.head hW1ne = W.head hWne := by
          rw [List.head_eq_getElem, List.getElem_take, List.head_eq_getElem]
        have hW1last : W1.getLast hW1ne = W[k] := by
          rw [List.getLast_eq_getElem, List.getElem_take]; congr 1; omega
        have hW2hd : W2.head hW2ne = W[k] := by
          rw [List.head_eq_getElem, List.getElem_drop]
          change W[k.val + 0]'(by omega) = W[k.val]'k.isLt; congr 1
        have hW2last : W2.getLast hW2ne = W.getLast hWne := by
          rw [List.getLast_eq_getElem, List.getElem_drop, List.getLast_eq_getElem]; congr 1; omega
        -- `W[k]` cannot lie in the same `I_m` as BOTH `W.head` and `W.getLast`.
        by_cases h1diff : ¬ (W1.head hW1ne ∈ I0 ∧ W1.getLast hW1ne ∈ I0) ∧
                          ¬ (W1.head hW1ne ∈ I1 ∧ W1.getLast hW1ne ∈ I1) ∧
                          ¬ (W1.head hW1ne ∈ I2 ∧ W1.getLast hW1ne ∈ I2)
        · exact ih W1 (by omega)
            ⟨hWsp.1.sublist (List.take_sublist _ _), hWsp.2.prefix (List.take_prefix _ _)⟩
            (fun x hx => hWmem x (List.mem_of_mem_take hx)) hW1ne
            (hW1hd ▸ hWhdU) (hW1last ▸ hkU) h1diff
        · have h2diff : ¬ (W2.head hW2ne ∈ I0 ∧ W2.getLast hW2ne ∈ I0) ∧
                        ¬ (W2.head hW2ne ∈ I1 ∧ W2.getLast hW2ne ∈ I1) ∧
                        ¬ (W2.head hW2ne ∈ I2 ∧ W2.getLast hW2ne ∈ I2) := by
            rw [hW1hd, hW1last] at h1diff; rw [hW2hd, hW2last]
            by_cases h0 : W.head hWne ∈ I0 ∧ W[k] ∈ I0
            · refine ⟨fun h => hWdiff.1 ⟨h0.1, h.2⟩,
                fun h => Finset.disjoint_left.mp hd01 h0.2 h.1,
                fun h => Finset.disjoint_left.mp hd02 h0.2 h.1⟩
            · by_cases h1 : W.head hWne ∈ I1 ∧ W[k] ∈ I1
              · refine ⟨fun h => Finset.disjoint_left.mp hd01 h.1 h1.2,
                  fun h => hWdiff.2.1 ⟨h1.1, h.2⟩,
                  fun h => Finset.disjoint_left.mp hd12 h1.2 h.1⟩
              · have h2 : W.head hWne ∈ I2 ∧ W[k] ∈ I2 := by
                  by_contra hn2; exact h1diff ⟨h0, h1, hn2⟩
                refine ⟨fun h => Finset.disjoint_left.mp hd02 h.1 h2.2,
                  fun h => Finset.disjoint_left.mp hd12 h.1 h2.2,
                  fun h => hWdiff.2.2 ⟨h2.1, h.2⟩⟩
          exact ih W2 (by omega)
            ⟨hWsp.1.sublist (List.drop_sublist _ _), hWsp.2.suffix (List.drop_suffix _ _)⟩
            (fun x hx => hWmem x (List.mem_of_mem_drop hx)) hW2ne
            (hW2hd ▸ hkU) (hW2last ▸ hWlastU) h2diff
  have hLhdU : L.head hLne ∈ U := by
    simp only [U, mem_union]; rcases hLhd with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  have hLlastU : L.getLast hLne ∈ U := by
    simp only [U, mem_union]; rcases hLlast with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  obtain ⟨R, hRne, hRsp, hRmem, hR2, hRintU, hRhdU, hRlastU, hRdiff⟩ :=
    hex_min L.length L le_rfl hLsp hLmem hLne hLhdU hLlastU hdiff
  have hRint_no : ∀ (Q : List V) (hQ : ∀ k : Fin Q.length, 0 < k.val → k.val + 1 < Q.length → Q[k] ∉ U)
      (hQmem : ∀ x ∈ Q, x ∈ S \ {p, q}),
      ∀ k : Fin Q.length, 0 < k.val → k.val + 1 < Q.length → Q[k] ∉ P0 ∧ Q[k] ∉ P1 ∧ Q[k] ∉ P2 := by
    intro Q hQ hQmem k hk0 hkl
    have hnotU := hQ k hk0 hkl
    have hnpq : Q[k] ∉ ({p, q} : Finset V) := (mem_sdiff.mp (hQmem _ (List.getElem_mem k.isLt))).2
    refine ⟨fun h => hnotU (mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨List.mem_toFinset.mpr h, hnpq⟩))),
      fun h => hnotU (mem_union_left _ (mem_union_right _ (mem_sdiff.mpr ⟨List.mem_toFinset.mpr h, hnpq⟩))),
      fun h => hnotU (mem_union_right _ (mem_sdiff.mpr ⟨List.mem_toFinset.mpr h, hnpq⟩))⟩
  simp only [U, mem_union] at hRhdU hRlastU
  have hrev_intU : ∀ k : Fin R.reverse.length, 0 < k.val → k.val + 1 < R.reverse.length → R.reverse[k] ∉ U := by
    intro k hk0 hkl
    have hlt : k.val < R.length := by simpa using k.isLt
    have hkl' : k.val + 1 < R.length := by simpa using hkl
    change R.reverse[k.val]'k.isLt ∉ U; rw [List.getElem_reverse]
    exact hRintU ⟨R.length - 1 - k.val, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
  have hrev_mem : ∀ x ∈ R.reverse, x ∈ S \ {p, q} := fun x hx => hRmem x (List.mem_reverse.mp hx)
  rcases hRhdU with (h0 | h1) | h2 <;> rcases hRlastU with (l0 | l1) | l2
  · exact (hRdiff.1 ⟨h0, l0⟩).elim
  · exact ⟨R, hRne, hRsp, hRmem, hR2, hRint_no R hRintU hRmem, Or.inl ⟨h0, l1⟩⟩
  · exact ⟨R, hRne, hRsp, hRmem, hR2, hRint_no R hRintU hRmem, Or.inr (Or.inl ⟨h0, l2⟩)⟩
  · exact ⟨R.reverse, List.reverse_ne_nil_iff.mpr hRne, hRsp.reverse, hrev_mem, by simpa using hR2,
      hRint_no R.reverse hrev_intU hrev_mem,
      Or.inl ⟨by rw [List.head_reverse]; exact l0, by rw [List.getLast_reverse]; exact h1⟩⟩
  · exact (hRdiff.2.1 ⟨h1, l1⟩).elim
  · exact ⟨R, hRne, hRsp, hRmem, hR2, hRint_no R hRintU hRmem, Or.inr (Or.inr ⟨h1, l2⟩)⟩
  · exact ⟨R.reverse, List.reverse_ne_nil_iff.mpr hRne, hRsp.reverse, hrev_mem, by simpa using hR2,
      hRint_no R.reverse hrev_intU hrev_mem,
      Or.inr (Or.inl ⟨by rw [List.head_reverse]; exact l0, by rw [List.getLast_reverse]; exact h2⟩)⟩
  · exact ⟨R.reverse, List.reverse_ne_nil_iff.mpr hRne, hRsp.reverse, hrev_mem, by simpa using hR2,
      hRint_no R.reverse hrev_intU hrev_mem,
      Or.inr (Or.inr ⟨by rw [List.head_reverse]; exact l1, by rw [List.getLast_reverse]; exact h2⟩)⟩
  · exact (hRdiff.2.2 ⟨h2, l2⟩).elim

/-! ### Degree-Deletion Helpers -/

/-- Every vertex outside the remainder `R` has at most `d` neighbors in `R`. -/
lemma IsDegDeletion.degIn_base_le [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S R : Finset V} {d : ℕ} (hdel : IsDegDeletion G S R d) {v : V} (hv : v ∈ S \ R) :
    degIn G R v ≤ d := by
  obtain ⟨_, ord, _, hmem, hdeg⟩ := hdel
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ((hmem v).mpr hv)
  let idx : Fin ord.length := ⟨i, hi⟩
  have hsub : R.filter (G.Adj ord[idx]) ⊆ (R ∪ (ord.take idx.val).toFinset).filter (G.Adj ord[idx]) :=
    fun x hx => mem_filter.mpr ⟨mem_union_left _ (mem_filter.mp hx).1, (mem_filter.mp hx).2⟩
  have hle1 : degIn G R ord[idx] ≤ ((R ∪ (ord.take idx.val).toFinset).filter (G.Adj ord[idx])).card :=
    card_le_card hsub
  have hle2 : ((R ∪ (ord.take idx.val).toFinset).filter (G.Adj ord[idx])).card ≤ d := by
    have h0 := hdeg idx
    have heq : (@Finset.filter V (G.Adj ord[idx]) (inferInstance) (R ∪ (ord.take idx.val).toFinset)).card =
        (@Finset.filter V (G.Adj ord[idx]) (fun _ => Classical.propDecidable _) (R ∪ (ord.take idx.val).toFinset)).card := by
      congr 1; ext x; simp
    omega
  exact hle1.trans hle2

/-- Any subset `A ⊆ S` with minimum induced degree `> d` must be contained in the `<= d`-deletion
    remainder `R`. -/
lemma IsDegDeletion.subset_of_min_deg_gt [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {S R A : Finset V} {d : ℕ}
    (hdel : IsDegDeletion G S R d) (hAS : A ⊆ S) (hmin : ∀ x ∈ A, d < degIn G A x) :
    A ⊆ R := by
  by_contra hnsub
  obtain ⟨_, ord, _, hord_mem, hord_deg⟩ := hdel
  have hex : ∃ i : Fin ord.length, ord[i] ∈ A := by
    obtain ⟨x, hxA, hxNR⟩ := Finset.not_subset.mp hnsub
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ((hord_mem x).mpr (mem_sdiff.mpr ⟨hAS hxA, hxNR⟩))
    exact ⟨⟨i, hi⟩, hxA⟩
  let Idx : Finset (Fin ord.length) := univ.filter fun i => ord[i] ∈ A
  have hne : Idx.Nonempty := by obtain ⟨i, hi⟩ := hex; exact ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  let imax := Idx.max' hne
  have himax_A : ord[imax] ∈ A := (mem_filter.mp (max'_mem Idx hne)).2
  have hsub : A.filter (G.Adj ord[imax]) ⊆
      (R ∪ (ord.take imax.val).toFinset).filter (G.Adj ord[imax]) := by
    intro y hy
    obtain ⟨hyA, hadj⟩ := mem_filter.mp hy
    refine mem_filter.mpr ⟨?_, hadj⟩
    by_cases hyR : y ∈ R
    · exact mem_union_left _ hyR
    · refine mem_union_right _ ?_
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ((hord_mem y).mpr (mem_sdiff.mpr ⟨hAS hyA, hyR⟩))
      have hj_le : (⟨j, hj⟩ : Fin ord.length) ≤ imax :=
        le_max' Idx ⟨j, hj⟩ (mem_filter.mpr ⟨mem_univ _, hyA⟩)
      have hj_ne : j ≠ imax.val := fun heq => hadj.ne (by change ord[imax.val] = ord[j]; congr 1; exact heq.symm)
      have hj_lt : j < imax.val := lt_of_le_of_ne hj_le hj_ne
      exact List.mem_toFinset.mpr (by
        have hlt : j < (ord.take imax.val).length := by rw [List.length_take]; omega
        have hget : (ord.take imax.val)[j]'hlt = ord[j]'hj := List.getElem_take
        rw [← hget]; exact List.getElem_mem hlt)
  have hle1 : degIn G A ord[imax] ≤ ((R ∪ (ord.take imax.val).toFinset).filter (G.Adj ord[imax])).card :=
    card_le_card hsub
  have hle2 : ((R ∪ (ord.take imax.val).toFinset).filter (G.Adj ord[imax])).card ≤ d := by
    have h0 := hord_deg imax
    have heq : (@Finset.filter V (G.Adj ord[imax]) (inferInstance) (R ∪ (ord.take imax.val).toFinset)).card =
        (@Finset.filter V (G.Adj ord[imax]) (fun _ => Classical.propDecidable _) (R ∪ (ord.take imax.val).toFinset)).card := by
      congr 1; ext x; simp
    omega
  have hgt := hmin ord[imax] himax_A
  omega

/-- Edge contribution of any subset `U ⊆ S \ R` (internal edges plus cross edges to `R`) is at
    most `d * U.card`. -/
lemma IsDegDeletion.subset_edges_le [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {S R U : Finset V} {d : ℕ}
    (hdel : IsDegDeletion G S R d) (hUS : U ⊆ S \ R) :
    edgeCountIn G U + crossEdges G U R ≤ d * U.card := by
  have hdisj : Disjoint U R := Finset.disjoint_left.mpr fun x hxU hxR => (mem_sdiff.mp (hUS hxU)).2 hxR
  have hUR_sub : U ∪ R ⊆ S := union_subset (hUS.trans sdiff_subset) hdel.1
  have hres := hdel.restrict hUR_sub
  have hinter : (U ∪ R) ∩ R = R := by
    ext x; simp only [mem_inter, mem_union]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨Or.inr h, h⟩⟩
  rw [hinter] at hres
  have hle := hres.edgeCountIn_le
  rw [edgeCountIn_union_disjoint G hdisj, card_union_of_disjoint hdisj, Nat.add_sub_cancel] at hle
  omega

/-! ### Exact Chain-Partition Merging, Near-Clique Closure, and Linear-Forest Pair Rules -/

/-- Close any nonempty list `L` of pairwise-disjoint nonempty simple paths inside `T` whose
    consecutive cyclic connectors are edges in `G` into a cycle of length `L.flatten.length`. -/
lemma close_ordered_chains [DecidableEq V] {G : SimpleGraph V}
    (T : Finset V) (L : List (List V))
    (hL1 : 1 ≤ L.length) (hflat3 : 3 ≤ L.flatten.length)
    (hLprop : ∀ c ∈ L, IsSimplePath G c ∧ (∀ x ∈ c, x ∈ T) ∧ c ≠ [])
    (hLdisj : ∀ i j : Fin L.length, i ≠ j → ∀ x ∈ L[i], x ∉ L[j])
    (hLconn : ∀ i : Fin L.length,
      G.Adj (L[i].getLast (hLprop L[i] (List.getElem_mem i.isLt)).2.2)
        (L[(i.val + 1) % L.length]'(Nat.mod_lt _ (by omega)) |>.head
          (hLprop _ (List.getElem_mem (Nat.mod_lt _ (by omega)))).2.2)) :
    HasCycleIn G T L.flatten.length := by
  let W := L.flatten
  have hWmem : ∀ x ∈ W, x ∈ T := fun x hx => by
    obtain ⟨c, hcL, hxc⟩ := List.mem_flatten.mp hx
    exact (hLprop c hcL).2.1 x hxc
  have hWnd : W.Nodup := by
    rw [List.nodup_flatten]
    refine ⟨fun c hcL => (hLprop c hcL).1.1, ?_⟩
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij x hx1 hx2
    exact hLdisj ⟨i, hi⟩ ⟨j, hj⟩ (fun h => by have := congrArg Fin.val h; dsimp only at this; omega) x hx1 hx2
  have hWch : W.IsChain G.Adj := by
    have haux : ∀ k : ℕ, ∀ (hk : k ≤ L.length),
        (L.take k).flatten.IsChain G.Adj ∧
        (∀ hk0 : 0 < k, ∀ hne : (L.take k).flatten ≠ [],
          (L.take k).flatten.getLast hne =
            (L[k - 1]'(by omega)).getLast (hLprop _ (List.getElem_mem (by omega))).2.2) := by
      intro k
      induction k with
      | zero => intro _; exact ⟨by simp, fun h => by omega⟩
      | succ k ih =>
        intro hk
        have htake : L.take (k + 1) = L.take k ++ [L[k]'(by omega)] := List.take_succ_eq_append_getElem (by omega)
        rw [htake, List.flatten_append, List.flatten_singleton]
        have hck_prop := hLprop L[k] (List.getElem_mem (by omega))
        by_cases hk0 : k = 0
        · subst hk0
          simp only [List.take_zero, List.flatten_nil, List.nil_append]
          exact ⟨hck_prop.1.2, by simp⟩
        · obtain ⟨hch_prev, hlast_prev⟩ := ih (by omega)
          have hprev_ne : (L.take k).flatten ≠ [] := by
            intro hemp
            have h0 : L[0]'(by omega) ∈ L.take k := by
              have hlt : 0 < (L.take k).length := by rw [List.length_take]; omega
              have hget : (L.take k)[0]'hlt = L[0]'(by omega) := List.getElem_take
              rw [← hget]; exact List.getElem_mem hlt
            have hne0 := (hLprop L[0] (List.getElem_mem (by omega))).2.2
            obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hne0
            have : x ∈ (L.take k).flatten := List.mem_flatten.mpr ⟨L[0], h0, hx⟩
            rw [hemp] at this; exact List.not_mem_nil this
          refine ⟨?_, ?_⟩
          · rw [List.isChain_append]
            refine ⟨hch_prev, hck_prop.1.2, fun a ha b hb => ?_⟩
            rw [List.getLast?_eq_some_getLast hprev_ne, Option.mem_def, Option.some.injEq] at ha
            rw [List.head?_eq_some_head hck_prop.2.2, Option.mem_def, Option.some.injEq] at hb
            rw [← ha, hlast_prev (by omega) hprev_ne, ← hb]
            have hc := hLconn ⟨k - 1, by omega⟩
            have hmod : (k - 1 + 1) % L.length = k := by
              rw [show k - 1 + 1 = k by omega]; exact Nat.mod_eq_of_lt (by omega)
            have hEqL : L[(k - 1 + 1) % L.length]'(Nat.mod_lt _ (by omega)) = L[k]'(by omega) := by
              have h1 : (k - 1 + 1) % L.length = k := hmod
              simp only [h1]
            have hEqH : (L[(k - 1 + 1) % L.length]'(Nat.mod_lt _ (by omega))).head
                (hLprop _ (List.getElem_mem (Nat.mod_lt _ (by omega)))).2.2 =
                (L[k]'(by omega)).head hck_prop.2.2 := by
              simp only [hEqL]
            rw [← hEqH]; exact hc
          · intro _ hne
            rw [List.getLast_append_of_ne_nil _ hck_prop.2.2]
            rfl
    have hfull := (haux L.length le_rfl).1
    rwa [List.take_length] at hfull
  have hWne : W ≠ [] := by intro h; dsimp only [W] at h; rw [h] at hflat3; simp at hflat3
  have hWwrap : G.Adj (W.getLast hWne) (W.head hWne) := by
    have hhead : W.head hWne = (L[0]'(by omega)).head (hLprop _ (List.getElem_mem (by omega))).2.2 := by
      have haux_hd : ∀ (M : List (List V)) (hM1 : 1 ≤ M.length) (hMne : M.flatten ≠ [])
          (h0ne : (M[0]'(by omega)) ≠ []), M.flatten.head hMne = (M[0]'(by omega)).head h0ne := by
        intro M
        cases M with
        | nil => intro h; simp at h
        | cons c cs =>
          intro _ _ h0ne
          simp only [List.flatten_cons, List.getElem_cons_zero]
          exact List.head_append_of_ne_nil h0ne
      exact haux_hd L hL1 hWne (hLprop _ (List.getElem_mem (by omega))).2.2
    have hlast : W.getLast hWne =
        (L[L.length - 1]'(by omega)).getLast (hLprop _ (List.getElem_mem (by omega))).2.2 := by
      have hLne : L ≠ [] := by intro h; rw [h] at hL1; simp at hL1
      have hsp : L = L.dropLast ++ [L[L.length - 1]'(by omega)] := by
        have := List.dropLast_append_getLast hLne
        rw [List.getLast_eq_getElem] at this; exact this.symm
      have hne_last := (hLprop L[L.length - 1] (List.getElem_mem (by omega))).2.2
      have hW_eq : W = L.dropLast.flatten ++ L[L.length - 1]'(by omega) := by
        dsimp only [W]; conv_lhs => rw [hsp]
        rw [List.flatten_append, List.flatten_singleton]
      have h1 : W.getLast hWne = (L.dropLast.flatten ++ L[L.length - 1]'(by omega)).getLast
          (by rw [← hW_eq]; exact hWne) := by congr 1
      rw [h1, List.getLast_append_of_ne_nil _ hne_last]
    rw [hhead, hlast]
    have hc := hLconn ⟨L.length - 1, by omega⟩
    have hmod : (L.length - 1 + 1) % L.length = 0 := by
      rw [show L.length - 1 + 1 = L.length by omega, Nat.mod_self]
    have hEqL : L[(L.length - 1 + 1) % L.length]'(Nat.mod_lt _ (by omega)) = L[0]'(by omega) := by
      congr 1
    have hEqH : (L[(L.length - 1 + 1) % L.length]'(Nat.mod_lt _ (by omega))).head
        (hLprop _ (List.getElem_mem (Nat.mod_lt _ (by omega)))).2.2 =
        (L[0]'(by omega)).head (hLprop _ (List.getElem_mem (by omega))).2.2 := by
      simp only [hEqL]
    rw [← hEqH]; exact hc
  have hp := (IsSimplePath.to_hasPathIn ⟨hWnd, hWch⟩ hWmem hWne)
  exact HasPathIn.to_cycleIn hflat3 hp hWwrap

/-- Helper: close a permutation with optional reversals of an `IsCliqueChainPartition` avoiding
    one forbidden unordered edge `{u0, v0}` on `Q`. -/
lemma close_perm_chains [DecidableEq V] {G : SimpleGraph V}
    {S Q : Finset V} {u0 v0 : V}
    (hQadj : ∀ u ∈ Q, ∀ v ∈ Q, u ≠ v →
      ¬ ((u = u0 ∧ v = v0) ∨ (u = v0 ∧ v = u0)) → G.Adj u v)
    {chains : List (List V)} (hcp : IsCliqueChainPartition G S Q chains)
    (hflat3 : 3 ≤ chains.flatten.length)
    (perm : List (Fin chains.length × Bool))
    (hplen : perm.length = chains.length)
    (hpnd : (perm.map Prod.fst).Nodup)
    (hnobad : ∀ i : Fin perm.length,
      let p1 := perm[i]
      let p2 := perm[(i.val + 1) % perm.length]'(Nat.mod_lt _ (by have := hcp.1; omega))
      let c1 := if p1.2 then chains[p1.1].reverse else chains[p1.1]
      let c2 := if p2.2 then chains[p2.1].reverse else chains[p2.1]
      let hne1 : c1 ≠ [] := by
        dsimp only [c1]; split_ifs <;> simp [(hcp.2.1 _ (List.getElem_mem p1.1.isLt)).2.2.choose]
      let hne2 : c2 ≠ [] := by
        dsimp only [c2]; split_ifs <;> simp [(hcp.2.1 _ (List.getElem_mem p2.1.isLt)).2.2.choose]
      ¬ ((c1.getLast hne1 = u0 ∧ c2.head hne2 = v0) ∨ (c1.getLast hne1 = v0 ∧ c2.head hne2 = u0))) :
    HasCycleIn G S chains.flatten.length := by
  have hne_all : ∀ c ∈ chains, c ≠ [] := fun c hc => (hcp.2.1 c hc).2.2.choose
  have hpl0 : 0 < perm.length := by have := hcp.1; omega
  have hmap_len : (perm.map Prod.fst).length = perm.length := List.length_map _
  let L : List (List V) := perm.map fun p => if p.2 then chains[p.1].reverse else chains[p.1]
  have hLlen : L.length = chains.length := by simp [L, hplen]
  have hsum_finRange : chains.flatten.length =
      ((List.finRange chains.length).map fun i : Fin chains.length => chains[i.val].length).sum := by
    rw [List.length_flatten]
    have hmap : (List.finRange chains.length).map (fun i : Fin chains.length => chains[i.val]) = chains :=
      List.map_getElem_finRange chains
    conv_lhs => rw [← hmap]
    rw [List.map_map]; rfl
  have hflat_eq : L.flatten.length = chains.flatten.length := by
    have hperm_idx : (perm.map Prod.fst).Perm (List.finRange chains.length) := by
      have hsub : ∀ i : Fin chains.length, i ∈ perm.map Prod.fst := by
        have hcard : (perm.map Prod.fst).toFinset.card = chains.length := by
          rw [List.toFinset_card_of_nodup hpnd, List.length_map, hplen]
        have heq : (perm.map Prod.fst).toFinset = univ :=
          eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ, Fintype.card_fin, hcard])
        intro i; exact List.mem_toFinset.mp (heq ▸ mem_univ i)
      exact (List.perm_ext_iff_of_nodup hpnd (List.nodup_finRange _)).mpr
        fun i => ⟨fun _ => List.mem_finRange i, fun _ => hsub i⟩
    have hsum1 : L.flatten.length = ((perm.map Prod.fst).map fun i : Fin chains.length => chains[i.val].length).sum := by
      rw [List.length_flatten]; dsimp only [L]
      rw [List.map_map, List.map_map]; congr 1
      refine List.map_congr_left fun p _ => ?_
      dsimp only [Function.comp]; split_ifs <;> simp
    rw [hsum1, hsum_finRange]; exact (hperm_idx.map _).sum_eq
  rw [← hflat_eq]
  refine close_ordered_chains S L (by have := hcp.1; omega) (by omega) ?_ ?_ ?_
  · intro c hc
    obtain ⟨⟨idx, rev⟩, _, rfl⟩ := List.mem_map.mp hc
    have hp := hcp.2.1 chains[idx] (List.getElem_mem idx.isLt)
    split_ifs
    · exact ⟨hp.1.reverse, fun x hx => hp.2.1 x (List.mem_reverse.mp hx),
        List.reverse_ne_nil_iff.mpr (hne_all _ (List.getElem_mem idx.isLt))⟩
    · exact ⟨hp.1, hp.2.1, hne_all _ (List.getElem_mem idx.isLt)⟩
  · intro i j hij x hxi hxj
    have hi_p : i.val < perm.length := by simpa [L] using i.isLt
    have hj_p : j.val < perm.length := by simpa [L] using j.isLt
    have hxi' : x ∈ (if perm[i.val].2 then chains[perm[i.val].1].reverse else chains[perm[i.val].1]) := by
      simpa [L] using hxi
    have hxj' : x ∈ (if perm[j.val].2 then chains[perm[j.val].1].reverse else chains[perm[j.val].1]) := by
      simpa [L] using hxj
    have hi_ne_j : perm[i.val].1 ≠ perm[j.val].1 := by
      intro hEq
      have := (List.nodup_iff_injective_getElem.mp hpnd)
        (a₁ := ⟨i.val, hmap_len.symm ▸ hi_p⟩)
        (a₂ := ⟨j.val, hmap_len.symm ▸ hj_p⟩)
        (by simpa [List.getElem_map] using hEq)
      exact hij (Fin.ext (congrArg (Fin.val : Fin (perm.map Prod.fst).length → ℕ) this))
    have hx1 : x ∈ chains[perm[i.val].1] := by split_ifs at hxi'; exact List.mem_reverse.mp hxi'; exact hxi'
    have hx2 : x ∈ chains[perm[j.val].1] := by split_ifs at hxj'; exact List.mem_reverse.mp hxj'; exact hxj'
    exact hcp.2.2.1 perm[i.val].1 perm[j.val].1 hi_ne_j x hx1 hx2
  · intro i
    have hi_lt : i.val < perm.length := by simpa [L] using i.isLt
    let jv : ℕ := (i.val + 1) % perm.length
    have hjv_lt : jv < perm.length := Nat.mod_lt _ hpl0
    have hmod_eq : (i.val + 1) % L.length = jv := by
      have hLP : L.length = perm.length := by rw [hLlen, hplen]
      dsimp only [jv]; congr 1
    let p1 := perm[i.val]'hi_lt
    let p2 := perm[jv]'hjv_lt
    let c1 := if p1.2 then chains[p1.1].reverse else chains[p1.1]
    let c2 := if p2.2 then chains[p2.1].reverse else chains[p2.1]
    have hc1_ne : c1 ≠ [] := by dsimp only [c1]; split_ifs <;> simp [hne_all _ (List.getElem_mem p1.1.isLt)]
    have hc2_ne : c2 ≠ [] := by dsimp only [c2]; split_ifs <;> simp [hne_all _ (List.getElem_mem p2.1.isLt)]
    have h1_eq : L[i] = c1 := by simp [L, c1, p1]
    have h2_eq : L[(i.val + 1) % L.length]'(Nat.mod_lt _ (by omega)) = c2 := by
      have h1 : L[(i.val + 1) % L.length]'(Nat.mod_lt _ (by omega)) = L[jv]'(by rw [hLlen, ← hplen]; exact hjv_lt) := by
        congr 1
      rw [h1]; simp [L, c2, p2]
    have hnb := hnobad ⟨i.val, hi_lt⟩
    have hidx_ne : p1.1 ≠ p2.1 := by
      intro hEq
      have := (List.nodup_iff_injective_getElem.mp hpnd)
        (a₁ := ⟨i.val, hmap_len.symm ▸ hi_lt⟩)
        (a₂ := ⟨jv, hmap_len.symm ▸ hjv_lt⟩)
        (by simpa [List.getElem_map] using hEq)
      have hv := congrArg (Fin.val : Fin (perm.map Prod.fst).length → ℕ) this; dsimp only [jv] at hv
      have hpl2 : 2 ≤ perm.length := by have := hcp.1; omega
      by_cases hlt : i.val + 1 < perm.length
      · rw [Nat.mod_eq_of_lt hlt] at hv; omega
      · rw [show i.val + 1 = perm.length by omega, Nat.mod_self] at hv; omega
    have hlast_Q : c1.getLast hc1_ne ∈ Q := by
      have hp := (hcp.2.1 _ (List.getElem_mem p1.1.isLt)).2.2
      dsimp only [c1]; split_ifs
      · rw [List.getLast_reverse]; exact hp.choose_spec.1
      · exact hp.choose_spec.2
    have hhead_Q : c2.head hc2_ne ∈ Q := by
      have hp := (hcp.2.1 _ (List.getElem_mem p2.1.isLt)).2.2
      dsimp only [c2]; split_ifs
      · rw [List.head_reverse]; exact hp.choose_spec.2
      · exact hp.choose_spec.1
    have hne_end : c1.getLast hc1_ne ≠ c2.head hc2_ne := by
      intro hEq
      have h1m : c1.getLast hc1_ne ∈ chains[p1.1] := by
        dsimp only [c1] at hc1_ne ⊢; split_ifs
        · exact List.mem_reverse.mp (List.getLast_mem _)
        · exact List.getLast_mem _
      have h2m : c2.head hc2_ne ∈ chains[p2.1] := by
        dsimp only [c2] at hc2_ne ⊢; split_ifs
        · exact List.mem_reverse.mp (List.head_mem _)
        · exact List.head_mem _
      exact hcp.2.2.1 p1.1 p2.1 hidx_ne _ h1m (hEq ▸ h2m)
    have hadj := hQadj _ hlast_Q _ hhead_Q hne_end hnb
    simp only [h1_eq, h2_eq]
    exact hadj

lemma list_head_ne_getLast_of_nodup {L : List V} (hnd : L.Nodup)
    (h2 : 2 ≤ L.length) (hne : L ≠ []) : L.head hne ≠ L.getLast hne := by
  rw [List.head_eq_getElem, List.getLast_eq_getElem]; intro hEq
  have := (List.nodup_iff_injective_getElem.mp hnd)
    (a₁ := ⟨0, by omega⟩) (a₂ := ⟨L.length - 1, by omega⟩) hEq
  have hv := congrArg (Fin.val : Fin L.length → ℕ) this; dsimp only at hv; omega

lemma list_head_eq_of_len_one {L : List V} {x : V}
    (h1 : L.length = 1) (hx : x ∈ L) (hne : L ≠ []) : L.head hne = x := by
  cases L with
  | nil => exact (hne rfl).elim
  | cons y ys =>
    simp at h1; subst h1; simp at hx; exact hx.symm

lemma close_chains_three_bad [DecidableEq V] {G : SimpleGraph V}
    {S Q : Finset V} {u0 v0 : V}
    (hQadj : ∀ u ∈ Q, ∀ v ∈ Q, u ≠ v →
      ¬ ((u = u0 ∧ v = v0) ∨ (u = v0 ∧ v = u0)) → G.Adj u v)
    {chains : List (List V)} (hcp : IsCliqueChainPartition G S Q chains)
    (hflat3 : 3 ≤ chains.flatten.length) (hQ4 : 4 ≤ Q.card)
    (hflat_ge_Q : Q.card ≤ chains.flatten.length)
    (hsum_finRange : chains.flatten.length =
      ((List.finRange chains.length).map fun i : Fin chains.length => chains[i.val].length).sum)
    (hk3 : chains.length = 3)
    {a b : Fin chains.length} (hab : a ≠ b)
    (hu0_mem_a : u0 ∈ chains[a.val])
    (hu0_only : ∀ i : Fin chains.length, u0 ∈ chains[i] → i = a)
    (hv0_only : ∀ i : Fin chains.length, v0 ∈ chains[i] → i = b) :
    HasCycleIn G S chains.flatten.length ∨
    ∃ q ∈ Q, HasCycleIn G (S.erase q) (chains.flatten.length - 1) := by
  have hne_all : ∀ c ∈ chains, c ≠ [] := fun c hc => (hcp.2.1 c hc).2.2.choose
  have hex_d : ∃ d : Fin chains.length, d ≠ a ∧ d ≠ b := by
    have hcard : (((univ : Finset (Fin chains.length)).erase a).erase b).card = 1 := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hab.symm, mem_univ _⟩),
        card_erase_of_mem (mem_univ a), card_univ, Fintype.card_fin, hk3]
    obtain ⟨d, hd⟩ := card_pos.mp (hcard.symm ▸ Nat.zero_lt_one)
    exact ⟨d, (mem_erase.mp (mem_of_mem_erase hd)).1, (mem_erase.mp hd).1⟩
  obtain ⟨d, hda, hdb⟩ := hex_d
  have hnd3 : ([a, b, d] : List (Fin chains.length)).Nodup := by
    simp [hab, hda.symm, hdb.symm]
  by_cases ha2 : 2 ≤ chains[a.val].length
  · left
    let ra : Bool := decide (chains[a.val].head (hne_all _ (List.getElem_mem a.isLt)) ≠ u0)
    let perm : List (Fin chains.length × Bool) := [(a, ra), (b, false), (d, false)]
    have ha_last_ne : (if ra then chains[a.val].reverse else chains[a.val]).getLast
        (by split_ifs <;> simp [hne_all _ (List.getElem_mem a.isLt)]) ≠ u0 := by
      have hhl := list_head_ne_getLast_of_nodup (hcp.2.1 _ (List.getElem_mem a.isLt)).1.1 ha2
        (hne_all _ (List.getElem_mem a.isLt))
      dsimp only [ra]
      by_cases hh : chains[a.val].head (hne_all _ (List.getElem_mem a.isLt)) = u0
      · have hdec : decide (chains[a.val].head (hne_all _ (List.getElem_mem a.isLt)) ≠ u0) = false :=
          decide_eq_false (not_not.mpr hh)
        simp only [hdec, Bool.false_eq_true, ↓reduceIte]
        exact fun h => hhl (hh.trans h.symm)
      · have hdec : decide (chains[a.val].head (hne_all _ (List.getElem_mem a.isLt)) ≠ u0) = true :=
          decide_eq_true hh
        simp only [hdec, ↓reduceIte, List.getLast_reverse]
        exact hh
    refine close_perm_chains hQadj hcp hflat3 perm (by simp [perm, hk3]) (by simpa [perm] using hnd3) fun i => ?_
    fin_cases i <;> dsimp only
    · rintro (⟨hu, _⟩ | ⟨hv, _⟩)
      · exact ha_last_ne hu
      · have hv_in_a : v0 ∈ chains[a] := by
          dsimp only [perm] at hv; rw [← hv]
          split_ifs; exact List.mem_reverse.mp (List.getLast_mem _); exact List.getLast_mem _
        exact hab (hv0_only a hv_in_a)
    · rintro (⟨_, hv⟩ | ⟨_, hu⟩)
      · exact hdb (hv0_only d (by dsimp only [perm] at hv; rw [← hv]; exact List.head_mem _))
      · exact hda (hu0_only d (by dsimp only [perm] at hu; rw [← hu]; exact List.head_mem _))
    · rintro (⟨hu, _⟩ | ⟨hv, _⟩)
      · exact hda (hu0_only d (by dsimp only [perm] at hu; rw [← hu]; exact List.getLast_mem _))
      · exact hdb (hv0_only d (by dsimp only [perm] at hv; rw [← hv]; exact List.getLast_mem _))
  · by_cases hb2 : 2 ≤ chains[b.val].length
    · left
      let rb : Bool := decide (chains[b.val].getLast (hne_all _ (List.getElem_mem b.isLt)) ≠ v0)
      let perm : List (Fin chains.length × Bool) := [(a, false), (b, rb), (d, false)]
      have hb_head_ne : (if rb then chains[b.val].reverse else chains[b.val]).head
          (by split_ifs <;> simp [hne_all _ (List.getElem_mem b.isLt)]) ≠ v0 := by
        have hhl := list_head_ne_getLast_of_nodup (hcp.2.1 _ (List.getElem_mem b.isLt)).1.1 hb2
          (hne_all _ (List.getElem_mem b.isLt))
        dsimp only [rb]
        by_cases hl : chains[b.val].getLast (hne_all _ (List.getElem_mem b.isLt)) = v0
        · have hdec : decide (chains[b.val].getLast (hne_all _ (List.getElem_mem b.isLt)) ≠ v0) = false :=
            decide_eq_false (not_not.mpr hl)
          simp only [hdec, Bool.false_eq_true, ↓reduceIte]
          exact fun h => hhl (h.trans hl.symm)
        · have hdec : decide (chains[b.val].getLast (hne_all _ (List.getElem_mem b.isLt)) ≠ v0) = true :=
            decide_eq_true hl
          simp only [hdec, ↓reduceIte, List.head_reverse]
          exact hl
      refine close_perm_chains hQadj hcp hflat3 perm (by simp [perm, hk3]) (by simpa [perm] using hnd3) fun i => ?_
      fin_cases i <;> dsimp only
      · rintro (⟨_, hv⟩ | ⟨hv, _⟩)
        · exact hb_head_ne hv
        · exact hab (hv0_only a (by dsimp only [perm] at hv; rw [← hv]; exact List.getLast_mem _))
      · rintro (⟨_, hv⟩ | ⟨_, hu⟩)
        · exact hdb (hv0_only d (by dsimp only [perm] at hv; rw [← hv]; exact List.head_mem _))
        · exact hda (hu0_only d (by dsimp only [perm] at hu; rw [← hu]; exact List.head_mem _))
      · rintro (⟨hu, _⟩ | ⟨hv, _⟩)
        · exact hda (hu0_only d (by dsimp only [perm] at hu; rw [← hu]; exact List.getLast_mem _))
        · exact hdb (hv0_only d (by dsimp only [perm] at hv; rw [← hv]; exact List.getLast_mem _))
    · right
      have ha1 : chains[a.val].length = 1 := by
        have := List.length_pos_iff_ne_nil.mpr (hne_all _ (List.getElem_mem a.isLt)); omega
      have hu0Q : u0 ∈ Q := by
        have hEq := list_head_eq_of_len_one ha1 hu0_mem_a (hne_all _ (List.getElem_mem a.isLt))
        rw [← hEq]; exact (hcp.2.1 _ (List.getElem_mem a.isLt)).2.2.choose_spec.1
      refine ⟨u0, hu0Q, ?_⟩
      let L : List (List V) := [chains[b.val], chains[d.val]]
      have hLlen : L.flatten.length = chains.flatten.length - 1 := by
        have hperm3 : ([a, b, d] : List (Fin chains.length)).Perm (List.finRange chains.length) := by
          refine (List.perm_ext_iff_of_nodup hnd3 (List.nodup_finRange _)).mpr fun i =>
            ⟨fun _ => List.mem_finRange i, fun _ => ?_⟩
          have hall : ({a, b, d} : Finset (Fin chains.length)) = univ :=
            eq_of_subset_of_card_le (subset_univ _) (by
              rw [card_insert_of_notMem (by simp [hab, hda.symm]),
                card_pair hdb.symm, card_univ, Fintype.card_fin, hk3])
          have hi : i ∈ ({a, b, d} : Finset (Fin chains.length)) := hall.symm ▸ mem_univ i
          simpa using hi
        have hsum : chains.flatten.length =
            chains[a.val].length + chains[b.val].length + chains[d.val].length := by
          rw [hsum_finRange, ← (hperm3.map (fun i : Fin chains.length => chains[i.val].length)).sum_eq]
          simp [Nat.add_assoc]
        have hLsum : L.flatten.length = chains[b.val].length + chains[d.val].length := by simp [L]
        omega
      rw [← hLlen]
      refine close_ordered_chains (S.erase u0) L (by simp [L]) (by omega) ?_ ?_ ?_
      · intro c hc
        simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl
        · have hp := hcp.2.1 _ (List.getElem_mem b.isLt)
          exact ⟨hp.1, fun x hx => mem_erase.mpr ⟨fun h => hab (hu0_only b (h ▸ hx)).symm, hp.2.1 x hx⟩,
            hne_all _ (List.getElem_mem b.isLt)⟩
        · have hp := hcp.2.1 _ (List.getElem_mem d.isLt)
          exact ⟨hp.1, fun x hx => mem_erase.mpr ⟨fun h => hda (hu0_only d (h ▸ hx)), hp.2.1 x hx⟩,
            hne_all _ (List.getElem_mem d.isLt)⟩
      · intro i j hij x hxi hxj
        fin_cases i <;> fin_cases j
        · exact (hij rfl).elim
        · exact hcp.2.2.1 b d hdb.symm x hxi hxj
        · exact hcp.2.2.1 d b hdb x hxi hxj
        · exact (hij rfl).elim
      · intro i
        have hb_prop := hcp.2.1 _ (List.getElem_mem b.isLt)
        have hd_prop := hcp.2.1 _ (List.getElem_mem d.isLt)
        rcases i with ⟨iv, hiv⟩
        have hi_lt : iv < 2 := by simpa [L] using hiv
        cases iv with
        | zero =>
          have h1 : L[0]'hiv = chains[b.val] := rfl
          have h2 : L[(0 + 1) % L.length]'(Nat.mod_lt _ (by simp [L])) = chains[d.val] := rfl
          change G.Adj ((L[0]'hiv).getLast _) ((L[(0 + 1) % L.length]'(Nat.mod_lt _ (by simp [L]))).head _)
          simp only [h1, h2]
          refine hQadj _ hb_prop.2.2.choose_spec.2 _ hd_prop.2.2.choose_spec.1
            (fun h => hcp.2.2.1 b d hdb.symm _ (List.getLast_mem _) (h ▸ List.head_mem _)) ?_
          rintro (⟨hu, _⟩ | ⟨_, hu⟩)
          · exact hab.symm (hu0_only b (hu ▸ List.getLast_mem _))
          · exact hda (hu0_only d (hu ▸ List.head_mem _))
        | succ m =>
          have hm : m = 0 := by omega
          subst hm
          have h1 : L[1]'hiv = chains[d.val] := rfl
          have h2 : L[(1 + 1) % L.length]'(Nat.mod_lt _ (by simp [L])) = chains[b.val] := by simp [L]
          change G.Adj ((L[1]'hiv).getLast _) ((L[(1 + 1) % L.length]'(Nat.mod_lt _ (by simp [L]))).head _)
          simp only [h1, h2]
          refine hQadj _ hd_prop.2.2.choose_spec.2 _ hb_prop.2.2.choose_spec.1
            (fun h => hcp.2.2.1 d b hdb _ (List.getLast_mem _) (h ▸ List.head_mem _)) ?_
          rintro (⟨hu, _⟩ | ⟨_, hu⟩)
          · exact hda (hu0_only d (hu ▸ List.getLast_mem _))
          · exact hab.symm (hu0_only b (hu ▸ List.head_mem _))

lemma close_chains_two_bad [DecidableEq V] {G : SimpleGraph V}
    {S Q : Finset V} {u0 v0 : V}
    (hQadj : ∀ u ∈ Q, ∀ v ∈ Q, u ≠ v →
      ¬ ((u = u0 ∧ v = v0) ∨ (u = v0 ∧ v = u0)) → G.Adj u v)
    {chains : List (List V)} (hcp : IsCliqueChainPartition G S Q chains)
    (hflat3 : 3 ≤ chains.flatten.length) (hQ4 : 4 ≤ Q.card)
    (hflat_ge_Q : Q.card ≤ chains.flatten.length)
    (hsum_finRange : chains.flatten.length =
      ((List.finRange chains.length).map fun i : Fin chains.length => chains[i.val].length).sum)
    (hk2 : chains.length = 2)
    {a b : Fin chains.length} (hab : a ≠ b)
    (hu0_mem_a : u0 ∈ chains[a.val]) (hv0_mem_b : v0 ∈ chains[b.val])
    (hu0_only : ∀ i : Fin chains.length, u0 ∈ chains[i] → i = a)
    (hv0_only : ∀ i : Fin chains.length, v0 ∈ chains[i] → i = b) :
    HasCycleIn G S chains.flatten.length ∨
    ∃ q ∈ Q, HasCycleIn G (S.erase q) (chains.flatten.length - 1) := by
  have hne_all : ∀ c ∈ chains, c ≠ [] := fun c hc => (hcp.2.1 c hc).2.2.choose
  have hnd2 : ([a, b] : List (Fin chains.length)).Nodup := by simp [hab]
  by_cases hboth2 : 2 ≤ chains[a.val].length ∧ 2 ≤ chains[b.val].length
  · left
    let ra : Bool := decide (chains[a.val].head (hne_all _ (List.getElem_mem a.isLt)) ≠ u0)
    let rb : Bool := decide (chains[b.val].head (hne_all _ (List.getElem_mem b.isLt)) ≠ v0)
    let perm : List (Fin chains.length × Bool) := [(a, ra), (b, rb)]
    have ha_last_ne : (if ra then chains[a.val].reverse else chains[a.val]).getLast
        (by split_ifs <;> simp [hne_all _ (List.getElem_mem a.isLt)]) ≠ u0 := by
      have hhl := list_head_ne_getLast_of_nodup (hcp.2.1 _ (List.getElem_mem a.isLt)).1.1 hboth2.1
        (hne_all _ (List.getElem_mem a.isLt))
      dsimp only [ra]
      by_cases hh : chains[a.val].head (hne_all _ (List.getElem_mem a.isLt)) = u0
      · have hdec : decide (chains[a.val].head (hne_all _ (List.getElem_mem a.isLt)) ≠ u0) = false :=
          decide_eq_false (not_not.mpr hh)
        simp only [hdec, Bool.false_eq_true, ↓reduceIte]
        exact fun h => hhl (hh.trans h.symm)
      · have hdec : decide (chains[a.val].head (hne_all _ (List.getElem_mem a.isLt)) ≠ u0) = true :=
          decide_eq_true hh
        simp only [hdec, ↓reduceIte, List.getLast_reverse]
        exact hh
    have hb_last_ne : (if rb then chains[b.val].reverse else chains[b.val]).getLast
        (by split_ifs <;> simp [hne_all _ (List.getElem_mem b.isLt)]) ≠ v0 := by
      have hhl := list_head_ne_getLast_of_nodup (hcp.2.1 _ (List.getElem_mem b.isLt)).1.1 hboth2.2
        (hne_all _ (List.getElem_mem b.isLt))
      dsimp only [rb]
      by_cases hh : chains[b.val].head (hne_all _ (List.getElem_mem b.isLt)) = v0
      · have hdec : decide (chains[b.val].head (hne_all _ (List.getElem_mem b.isLt)) ≠ v0) = false :=
          decide_eq_false (not_not.mpr hh)
        simp only [hdec, Bool.false_eq_true, ↓reduceIte]
        exact fun h => hhl (hh.trans h.symm)
      · have hdec : decide (chains[b.val].head (hne_all _ (List.getElem_mem b.isLt)) ≠ v0) = true :=
          decide_eq_true hh
        simp only [hdec, ↓reduceIte, List.getLast_reverse]
        exact hh
    refine close_perm_chains hQadj hcp hflat3 perm (by simp [perm, hk2]) (by simpa [perm] using hnd2) fun i => ?_
    fin_cases i <;> dsimp only
    · rintro (⟨hu, _⟩ | ⟨hv, _⟩)
      · exact ha_last_ne hu
      · have hv_a : v0 ∈ chains[a] := by
          dsimp only [perm] at hv; rw [← hv]
          split_ifs; exact List.mem_reverse.mp (List.getLast_mem _); exact List.getLast_mem _
        exact hab (hv0_only a hv_a)
    · rintro (⟨hu, _⟩ | ⟨hv, _⟩)
      · have hu_b : u0 ∈ chains[b] := by
          dsimp only [perm] at hu; rw [← hu]
          split_ifs; exact List.mem_reverse.mp (List.getLast_mem _); exact List.getLast_mem _
        exact hab.symm (hu0_only b hu_b)
      · exact hb_last_ne hv
  · right
    have hperm2 : ([a, b] : List (Fin chains.length)).Perm (List.finRange chains.length) := by
      refine (List.perm_ext_iff_of_nodup hnd2 (List.nodup_finRange _)).mpr fun i =>
        ⟨fun _ => List.mem_finRange i, fun _ => ?_⟩
      have hall : ({a, b} : Finset (Fin chains.length)) = univ :=
        eq_of_subset_of_card_le (subset_univ _) (by rw [card_pair hab, card_univ, Fintype.card_fin, hk2])
      have hi : i ∈ ({a, b} : Finset (Fin chains.length)) := hall.symm ▸ mem_univ i
      simpa using hi
    have hsum2 : chains.flatten.length = chains[a.val].length + chains[b.val].length := by
      rw [hsum_finRange, ← (hperm2.map (fun i : Fin chains.length => chains[i.val].length)).sum_eq]; simp
    have hdrop : ∀ (x_idx y_idx : Fin chains.length) (q : V),
        x_idx ≠ y_idx → chains[x_idx.val].length = 1 → q ∈ chains[x_idx.val] →
        (∀ i : Fin chains.length, q ∈ chains[i] → i = x_idx) →
        (q = u0 ∨ q = v0) →
        ∃ q' ∈ Q, HasCycleIn G (S.erase q') (chains.flatten.length - 1) := by
      intro x_idx y_idx q hxy hx1 hqx hq_only hq_uv
      have hqQ : q ∈ Q := by
        have hEq := list_head_eq_of_len_one hx1 hqx (hne_all _ (List.getElem_mem x_idx.isLt))
        rw [← hEq]; exact (hcp.2.1 _ (List.getElem_mem x_idx.isLt)).2.2.choose_spec.1
      have hy_len : chains[y_idx.val].length = chains.flatten.length - 1 := by
        have hxy_ab : (x_idx = a ∧ y_idx = b) ∨ (x_idx = b ∧ y_idx = a) := by
          have hall : ∀ i : Fin chains.length, i = a ∨ i = b := fun i => by
            have h := hperm2.mem_iff.mpr (List.mem_finRange i); simpa using h
          rcases hall x_idx with rfl | rfl <;> rcases hall y_idx with rfl | rfl
          · exact (hxy rfl).elim
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩
          · exact (hxy rfl).elim
        rcases hxy_ab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
      have hy_prop := hcp.2.1 _ (List.getElem_mem y_idx.isLt)
      have hyne := hne_all _ (List.getElem_mem y_idx.isLt)
      have hy_mem : ∀ v ∈ chains[y_idx.val], v ∈ S.erase q := fun v hv =>
        mem_erase.mpr ⟨fun h => hxy (hq_only y_idx (h ▸ hv)).symm, hy_prop.2.1 v hv⟩
      have hy_hl : chains[y_idx.val].getLast hyne ≠ chains[y_idx.val].head hyne :=
        (list_head_ne_getLast_of_nodup hy_prop.1.1 (by omega) hyne).symm
      have hy_nb : ¬ ((chains[y_idx.val].getLast hyne = u0 ∧ chains[y_idx.val].head hyne = v0) ∨
          (chains[y_idx.val].getLast hyne = v0 ∧ chains[y_idx.val].head hyne = u0)) := by
        rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> rcases hq_uv with rfl | rfl
        · exact hxy (hq_only y_idx (h1 ▸ List.getLast_mem _)).symm
        · exact hxy (hq_only y_idx (h2 ▸ List.head_mem _)).symm
        · exact hxy (hq_only y_idx (h2 ▸ List.head_mem _)).symm
        · exact hxy (hq_only y_idx (h1 ▸ List.getLast_mem _)).symm
      have hadj : G.Adj (chains[y_idx.val].getLast hyne) (chains[y_idx.val].head hyne) :=
        hQadj _ hy_prop.2.2.choose_spec.2 _ hy_prop.2.2.choose_spec.1 hy_hl hy_nb
      have hcyc := HasPathIn.to_cycleIn (by omega)
        (hy_prop.1.to_hasPathIn hy_mem hyne) hadj
      rw [hy_len] at hcyc
      exact ⟨q, hqQ, hcyc⟩
    by_cases ha1 : chains[a.val].length < 2
    · have ha1' : chains[a.val].length = 1 := by
        have := List.length_pos_iff_ne_nil.mpr (hne_all _ (List.getElem_mem a.isLt)); omega
      exact hdrop a b u0 hab ha1' hu0_mem_a hu0_only (Or.inl rfl)
    · have hb1' : chains[b.val].length = 1 := by
        have := List.length_pos_iff_ne_nil.mpr (hne_all _ (List.getElem_mem b.isLt)); omega
      exact hdrop b a v0 hab.symm hb1' hv0_mem_b hv0_only (Or.inr rfl)

/-- Close a chain partition `chains` (`2 <= chains.length`, `3 <= chains.flatten.length`) over `Q`
    where `Q` is complete EXCEPT possibly for one missing edge `{u0, v0}` (`u0 ≠ v0`):
    produces EITHER a cycle in `S` of length `chains.flatten.length`, OR a cycle in `S.erase q`
    for some `q ∈ Q` of length `chains.flatten.length - 1`. -/
lemma cliqueChainPartition_to_cycle_minus_one_edge [DecidableEq V] {G : SimpleGraph V}
    {S Q : Finset V} {u0 v0 : V} (_huv0 : u0 ≠ v0)
    (hQadj : ∀ u ∈ Q, ∀ v ∈ Q, u ≠ v →
      ¬ ((u = u0 ∧ v = v0) ∨ (u = v0 ∧ v = u0)) → G.Adj u v)
    {chains : List (List V)} (hcp : IsCliqueChainPartition G S Q chains)
    (hQ4 : 4 ≤ Q.card) :
    HasCycleIn G S chains.flatten.length ∨
    ∃ q ∈ Q, HasCycleIn G (S.erase q) (chains.flatten.length - 1) := by
  have hne_all : ∀ c ∈ chains, c ≠ [] := fun c hc => (hcp.2.1 c hc).2.2.choose
  have hQsub_flat : ∀ q ∈ Q, q ∈ chains.flatten := fun q hq => by
    obtain ⟨c, hc, hqc⟩ := hcp.2.2.2 q hq
    exact List.mem_flatten.mpr ⟨c, hc, hqc⟩
  have hflat_ge_Q : Q.card ≤ chains.flatten.length := by
    have hsub : Q ⊆ chains.flatten.toFinset := fun q hq => List.mem_toFinset.mpr (hQsub_flat q hq)
    exact (card_le_card hsub).trans (List.toFinset_card_le _)
  have hflat3 : 3 ≤ chains.flatten.length := by omega
  have hsum_finRange : chains.flatten.length =
      ((List.finRange chains.length).map fun i : Fin chains.length => chains[i.val].length).sum := by
    rw [List.length_flatten]
    have hmap : (List.finRange chains.length).map (fun i : Fin chains.length => chains[i.val]) = chains :=
      List.map_getElem_finRange chains
    conv_lhs => rw [← hmap]
    rw [List.map_map]; rfl
  by_cases hbad_exists : ∃ (a b : Fin chains.length), a ≠ b ∧
      u0 ∈ chainEnds chains[a] ∧ v0 ∈ chainEnds chains[b]
  · obtain ⟨a, b, hab, hu0a, hv0b⟩ := hbad_exists
    have hu0_mem_a : u0 ∈ chains[a.val] := by
      unfold chainEnds at hu0a
      rw [dite_eq_left (hne_all chains[a] (List.getElem_mem a.isLt))] at hu0a
      rcases mem_insert.mp hu0a with rfl | h
      · exact List.head_mem _
      · rw [mem_singleton.mp h]; exact List.getLast_mem _
    have hv0_mem_b : v0 ∈ chains[b.val] := by
      unfold chainEnds at hv0b
      rw [dite_eq_left (hne_all chains[b] (List.getElem_mem b.isLt))] at hv0b
      rcases mem_insert.mp hv0b with rfl | h
      · exact List.head_mem _
      · rw [mem_singleton.mp h]; exact List.getLast_mem _
    have hu0_only : ∀ i : Fin chains.length, u0 ∈ chains[i] → i = a := fun i hi => by
      by_contra hne; exact hcp.2.2.1 i a hne u0 hi hu0_mem_a
    have hv0_only : ∀ i : Fin chains.length, v0 ∈ chains[i] → i = b := fun i hi => by
      by_contra hne; exact hcp.2.2.1 i b hne v0 hi hv0_mem_b
    by_cases hk4 : 4 ≤ chains.length
    · left
      let others : List (Fin chains.length) := (List.finRange chains.length).filter fun i => i ≠ a ∧ i ≠ b
      have hoth_nd : others.Nodup := (List.nodup_finRange _).filter _
      have hoth_len : others.length = chains.length - 2 := by
        have h1 : others.toFinset = ((univ : Finset (Fin chains.length)).erase a).erase b := by
          ext i; simp only [others, List.mem_toFinset, List.mem_filter, List.mem_finRange,
            true_and, decide_eq_true_eq, mem_erase, mem_univ, and_true]
          exact ⟨fun ⟨h1, h2⟩ => ⟨h2, h1⟩, fun ⟨h2, h1⟩ => ⟨h1, h2⟩⟩
        have h2 := List.toFinset_card_of_nodup hoth_nd
        rw [h1, card_erase_of_mem (mem_erase.mpr ⟨hab.symm, mem_univ _⟩),
          card_erase_of_mem (mem_univ a), card_univ, Fintype.card_fin] at h2
        omega
      have hoth_ne : ∀ i ∈ others, i ≠ a ∧ i ≠ b := fun i hi => by
        simpa [others] using hi
      cases hoth : others with
      | nil => rw [hoth] at hoth_len; simp at hoth_len; omega
      | cons o0 rest =>
        let base : List (Fin chains.length) := a :: o0 :: b :: rest
        let perm : List (Fin chains.length × Bool) := base.map (fun i => (i, false))
        have ho0_ne : o0 ≠ a ∧ o0 ≠ b := hoth_ne o0 (by simp [hoth])
        have hrest_ne : ∀ i ∈ rest, i ≠ a ∧ i ≠ b := fun i hi => hoth_ne i (by simp [hoth, hi])
        have hperm_len : perm.length = chains.length := by
          simp [perm, base]; rw [hoth] at hoth_len; simp at hoth_len; omega
        have hmap_base : perm.map Prod.fst = base := by simp [perm, Function.comp_def]
        have hperm_nd : (perm.map Prod.fst).Nodup := by
          rw [hmap_base]
          rw [hoth, List.nodup_cons] at hoth_nd
          refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, hoth_nd.2⟩⟩⟩
          · simp only [List.mem_cons, not_or]; exact ⟨ho0_ne.1.symm, hab, fun h => (hrest_ne a h).1 rfl⟩
          · simp only [List.mem_cons, not_or]; exact ⟨ho0_ne.2, hoth_nd.1⟩
          · exact fun h => (hrest_ne b h).2 rfl
        have hpl4 : 4 ≤ perm.length := by omega
        have hbase_len : base.length = perm.length := by simp [perm]
        have hbase_nd : base.Nodup := hmap_base ▸ hperm_nd
        refine close_perm_chains hQadj hcp hflat3 perm hperm_len hperm_nd fun i => ?_
        have hi := i.isLt
        let jv : ℕ := (i.val + 1) % perm.length
        have hjv : jv < perm.length := Nat.mod_lt _ (by omega)
        have hp_eq : ∀ k (hk : k < perm.length), perm[k]'hk = (base[k]'(hbase_len.symm ▸ hk), false) := fun k hk => by
          dsimp only [perm]; rw [List.getElem_map]
        have h1_idx : base[i.val]'(hbase_len.symm ▸ hi) ≠ a ∨ base[jv]'(hbase_len.symm ▸ hjv) ≠ b := by
          by_contra hboth; push Not at hboth
          have h0 : i.val = 0 := by
            have hnd := List.nodup_iff_injective_getElem.mp hbase_nd
            have heq := hnd (a₁ := ⟨i.val, hbase_len.symm ▸ hi⟩) (a₂ := ⟨0, by omega⟩) hboth.1
            exact congrArg (Fin.val : Fin base.length → ℕ) heq
          have hnext : jv = 1 := by dsimp only [jv]; rw [h0]; exact Nat.mod_eq_of_lt (by omega)
          have h2 : base[jv]'(hbase_len.symm ▸ hjv) = o0 := by
            have : base[jv]'(hbase_len.symm ▸ hjv) = base[1]'(by omega) := by congr 1
            rw [this]; rfl
          exact ho0_ne.2 (h2.symm.trans hboth.2)
        have h2_idx : base[i.val]'(hbase_len.symm ▸ hi) ≠ b ∨ base[jv]'(hbase_len.symm ▸ hjv) ≠ a := by
          by_contra hboth; push Not at hboth
          have h2pos : i.val = 2 := by
            have hnd := List.nodup_iff_injective_getElem.mp hbase_nd
            have heq := hnd (a₁ := ⟨i.val, hbase_len.symm ▸ hi⟩) (a₂ := ⟨2, by omega⟩) hboth.1
            exact congrArg (Fin.val : Fin base.length → ℕ) heq
          have hnext : jv = 3 := by dsimp only [jv]; rw [h2pos]; exact Nat.mod_eq_of_lt (by omega)
          have h3pos : jv = 0 := by
            have hnd := List.nodup_iff_injective_getElem.mp hbase_nd
            have heq := hnd (a₁ := ⟨jv, hbase_len.symm ▸ hjv⟩) (a₂ := ⟨0, by omega⟩) hboth.2
            exact congrArg (Fin.val : Fin base.length → ℕ) heq
          omega
        have hf1 : (perm[i]).1 = base[i.val]'(hbase_len.symm ▸ hi) := by
          rw [show perm[i] = perm[i.val]'hi from rfl, hp_eq]
        have hf2 : (perm[(i.val + 1) % perm.length]'(Nat.mod_lt _ (by have := hcp.1; omega))).1 = base[jv]'(hbase_len.symm ▸ hjv) := by
          rw [show perm[(i.val + 1) % perm.length]'(Nat.mod_lt _ (by have := hcp.1; omega)) = perm[jv]'hjv from rfl, hp_eq]
        dsimp only
        rintro (⟨hu, hv⟩ | ⟨hv, hu⟩)
        · have hu' : u0 ∈ chains[(perm[i]).1] := by
            rw [← hu]; split_ifs; exact List.mem_reverse.mp (List.getLast_mem _); exact List.getLast_mem _
          have hv' : v0 ∈ chains[(perm[(i.val + 1) % perm.length]'(Nat.mod_lt _ (by have := hcp.1; omega))).1] := by
            rw [← hv]; split_ifs; exact List.mem_reverse.mp (List.head_mem _); exact List.head_mem _
          have hia : base[i.val]'(hbase_len.symm ▸ hi) = a := hf1 ▸ hu0_only _ hu'
          have hjb : base[jv]'(hbase_len.symm ▸ hjv) = b := hf2 ▸ hv0_only _ hv'
          rcases h1_idx with h | h; exact h hia; exact h hjb
        · have hv' : v0 ∈ chains[(perm[i]).1] := by
            rw [← hv]; split_ifs; exact List.mem_reverse.mp (List.getLast_mem _); exact List.getLast_mem _
          have hu' : u0 ∈ chains[(perm[(i.val + 1) % perm.length]'(Nat.mod_lt _ (by have := hcp.1; omega))).1] := by
            rw [← hu]; split_ifs; exact List.mem_reverse.mp (List.head_mem _); exact List.head_mem _
          have hib : base[i.val]'(hbase_len.symm ▸ hi) = b := hf1 ▸ hv0_only _ hv'
          have hja : base[jv]'(hbase_len.symm ▸ hjv) = a := hf2 ▸ hu0_only _ hu'
          rcases h2_idx with h | h; exact h hib; exact h hja
    · by_cases hk3 : chains.length = 3
      · exact close_chains_three_bad hQadj hcp hflat3 hQ4 hflat_ge_Q hsum_finRange hk3 hab
          hu0_mem_a hu0_only hv0_only
      · exact close_chains_two_bad hQadj hcp hflat3 hQ4 hflat_ge_Q hsum_finRange
          (by have := hcp.1; omega) hab hu0_mem_a hv0_mem_b hu0_only hv0_only
  · left
    refine close_ordered_chains S chains (by have := hcp.1; omega) hflat3
      (fun c hc => ⟨(hcp.2.1 c hc).1, (hcp.2.1 c hc).2.1, hne_all c hc⟩)
      hcp.2.2.1 fun i => ?_
    let j : Fin chains.length := ⟨(i.val + 1) % chains.length, Nat.mod_lt _ (by have := hcp.1; omega)⟩
    have hij : i ≠ j := fun h => by
      have hv := congrArg Fin.val h; dsimp only [j] at hv
      have h2 := hcp.1; have hi := i.isLt
      by_cases hlt : i.val + 1 < chains.length
      · rw [Nat.mod_eq_of_lt hlt] at hv; omega
      · rw [show i.val + 1 = chains.length by omega, Nat.mod_self] at hv; omega
    have hi_prop := hcp.2.1 _ (List.getElem_mem i.isLt)
    have hj_prop := hcp.2.1 _ (List.getElem_mem j.isLt)
    have hne : chains[i].getLast (hne_all _ (List.getElem_mem i.isLt)) ≠
        chains[j].head (hne_all _ (List.getElem_mem j.isLt)) := fun h =>
      hcp.2.2.1 i j hij _ (List.getLast_mem _) (h ▸ List.head_mem _)
    have hnb : ¬ ((chains[i].getLast (hne_all _ (List.getElem_mem i.isLt)) = u0 ∧
        chains[j].head (hne_all _ (List.getElem_mem j.isLt)) = v0) ∨
      (chains[i].getLast (hne_all _ (List.getElem_mem i.isLt)) = v0 ∧
        chains[j].head (hne_all _ (List.getElem_mem j.isLt)) = u0)) := by
      rintro (⟨hu, hv⟩ | ⟨hv, hu⟩)
      · exact hbad_exists ⟨i, j, hij,
          by unfold chainEnds; rw [dite_eq_left (hne_all chains[i] (List.getElem_mem i.isLt))]; rw [← hu]; exact mem_insert_of_mem (mem_singleton_self _),
          by unfold chainEnds; rw [dite_eq_left (hne_all chains[j] (List.getElem_mem j.isLt))]; rw [← hv]; exact mem_insert_self _ _⟩
      · exact hbad_exists ⟨j, i, hij.symm,
          by unfold chainEnds; rw [dite_eq_left (hne_all chains[j] (List.getElem_mem j.isLt))]; rw [← hu]; exact mem_insert_self _ _,
          by unfold chainEnds; rw [dite_eq_left (hne_all chains[i] (List.getElem_mem i.isLt))]; rw [← hv]; exact mem_insert_of_mem (mem_singleton_self _)⟩
    exact hQadj _ hi_prop.2.2.choose_spec.2 _ hj_prop.2.2.choose_spec.1 hne hnb

/-- Pair graph of `m` pairs `(a i, b i)`. -/
def pairGraph (m : ℕ) (a b : Fin m → V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ∃ i : Fin m, (a i = u ∧ b i = v) ∨ (a i = v ∧ b i = u)
  symm := ⟨fun _ _ ⟨hne, i, h⟩ => ⟨hne.symm, i, h.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

/-- `m` pairs `(a i, b i)` on `K` form a linear forest: all endpoints in `K`, each pair distinct,
    no repeated unordered pair, max degree `<= 2`, and no cycle of length `>= 3` in `pairGraph`. -/
def IsLinearForestOn [DecidableEq V] (K : Finset V) (m : ℕ) (a b : Fin m → V) : Prop :=
  (∀ i : Fin m, a i ∈ K ∧ b i ∈ K ∧ a i ≠ b i) ∧
  (∀ i j : Fin m, i ≠ j → ({a i, b i} : Finset V) ≠ {a j, b j}) ∧
  (∀ v ∈ K, (univ.filter fun i : Fin m => a i = v ∨ b i = v).card ≤ 2) ∧
  (∀ L : ℕ, 3 ≤ L → ¬ HasCycleIn (pairGraph m a b) K L)

/-- Convert any linear forest of `m` internally disjoint ears (`m + 2 <= Q.card`) directly into an
    `IsCliqueChainPartition G S Q chains` with `chains.length = Q.card - m` and
    `chains.flatten.length = Q.card + ∑ i, (P i).length`. -/
lemma linearForest_to_cliqueChainPartition [DecidableEq V] {G : SimpleGraph V}
    {S Q : Finset V} (hQS : Q ⊆ S) {m : ℕ} (hm : m + 2 ≤ Q.card)
    {a b : Fin m → V} (hlf : IsLinearForestOn Q m a b)
    {P : Fin m → List V}
    (hPsp : ∀ i, IsSimplePath G (P i))
    (hPmem : ∀ i, ∀ x ∈ P i, x ∈ S)
    (hPne : ∀ i, P i ≠ [])
    (hPoffQ : ∀ i, ∀ x ∈ P i, x ∉ Q)
    (hPdisj : ∀ i j : Fin m, i ≠ j → ∀ x ∈ P i, x ∉ P j)
    (haP : ∀ i, G.Adj (a i) ((P i).head (hPne i)))
    (hbP : ∀ i, G.Adj ((P i).getLast (hPne i)) (b i)) :
    ∃ chains : List (List V),
      IsCliqueChainPartition G S Q chains ∧
      chains.length = Q.card - m ∧
      chains.flatten.length = Q.card + ∑ i : Fin m, (P i).length := by
  -- Strong induction on `k <= m`: build chains from the first `k` edges tracking exact endpoints
  -- and connected components of the sub-pairGraph on `{0 .. k-1}`.
  let subAdj (k : ℕ) (u v : V) : Prop :=
    u ≠ v ∧ ∃ i : Fin m, i.val < k ∧ ((a i = u ∧ b i = v) ∨ (a i = v ∧ b i = u))
  let subG (k : ℕ) : SimpleGraph V :=
    { Adj := subAdj k
      symm := ⟨fun _ _ ⟨hne, i, hik, h⟩ => ⟨hne.symm, i, hik, h.symm⟩⟩
      loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩ }
  let degK (k : ℕ) (v : V) : ℕ :=
    (univ.filter fun i : Fin m => i.val < k ∧ (a i = v ∨ b i = v)).card
  have hmain : ∀ k : ℕ, k ≤ m →
      ∃ chains : List (List V),
        IsCliqueChainPartition G S Q chains ∧
        chains.length = Q.card - k ∧
        chains.flatten.length = Q.card + ∑ i ∈ univ.filter (fun i : Fin m => i.val < k), (P i).length ∧
        (∀ x ∈ chains.flatten, x ∈ Q ∨ ∃ i : Fin m, i.val < k ∧ x ∈ P i) ∧
        (∀ q ∈ Q, ∀ c ∈ chains, q ∈ c → (q ∈ chainEnds c ↔ degK k q ≤ 1)) ∧
        (∀ u ∈ Q, ∀ v ∈ Q, (∃ c ∈ chains, u ∈ c ∧ v ∈ c) ↔ reachableIn (subG k) Q u v) := by
    intro k
    induction k with
    | zero =>
      intro _
      obtain ⟨hcp, hcl, hfl, hft⟩ := cliqueChainPartition_init (G := G) hQS (by omega)
      refine ⟨Q.toList.map (fun q => [q]), hcp, by omega, by simp [hfl], ?_, ?_, ?_⟩
      · intro x hx; left; exact hft ▸ List.mem_toFinset.mpr hx
      · intro q _ c hc hqc
        obtain ⟨q', _, rfl⟩ := List.mem_map.mp hc
        have hqq : q = q' := List.mem_singleton.mp hqc
        subst hqq
        have hdeg0 : degK 0 q = 0 := by simp [degK]
        simp [chainEnds, hdeg0]
      · intro u hu v hv
        constructor
        · rintro ⟨c, hc, huc, hvc⟩
          obtain ⟨q', _, rfl⟩ := List.mem_map.mp hc
          have heq : u = v := (List.mem_singleton.mp huc).trans (List.mem_singleton.mp hvc).symm
          subst heq; exact reachableIn_refl hu
        · rintro ⟨L, hLsp, _, hLne, hLhd, hLlast⟩
          cases L with
          | nil => exact (hLne rfl).elim
          | cons x xs =>
            cases xs with
            | nil =>
              have heq : u = v := hLhd.symm.trans hLlast
              subst heq
              exact ⟨[u], List.mem_map.mpr ⟨u, mem_toList.mpr hu, rfl⟩,
                List.mem_singleton_self u, List.mem_singleton_self u⟩
            | cons y ys =>
              exfalso
              have hadj := (List.isChain_cons_cons.mp hLsp.2).1
              obtain ⟨_, _, hik, _⟩ := hadj
              omega
    | succ k ih =>
      intro hkm
      obtain ⟨chains, hcp, hcl, hfl, hmem_flat, hends, hreach⟩ := ih (by omega)
      let e : Fin m := ⟨k, by omega⟩
      have haQ : a e ∈ Q := (hlf.1 e).1
      have hbQ : b e ∈ Q := (hlf.1 e).2.1
      have hab : a e ≠ b e := (hlf.1 e).2.2
      -- `degK k (a e) <= 1` and `degK k (b e) <= 1` because total degree in `m` edges is `<= 2`.
      have hdeg_le1 : ∀ z, (a e = z ∨ b e = z) → z ∈ Q → degK k z ≤ 1 := fun z hz hzQ => by
        have htot := hlf.2.2.1 z hzQ
        have hsub : insert e (univ.filter fun i : Fin m => i.val < k ∧ (a i = z ∨ b i = z)) ⊆
            univ.filter fun i : Fin m => a i = z ∨ b i = z := by
          intro i hi
          rcases mem_insert.mp hi with rfl | hi'
          · exact mem_filter.mpr ⟨mem_univ _, hz⟩
          · exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi').2.2⟩
        have hnotmem : e ∉ univ.filter fun i : Fin m => i.val < k ∧ (a i = z ∨ b i = z) := by
          simp [e]
        have hle := card_le_card hsub
        rw [card_insert_of_notMem hnotmem] at hle
        change degK k z + 1 ≤ _ at hle; omega
      have hda1 : degK k (a e) ≤ 1 := hdeg_le1 (a e) (Or.inl rfl) haQ
      have hdb1 : degK k (b e) ≤ 1 := hdeg_le1 (b e) (Or.inr rfl) hbQ
      -- `a e` and `b e` cannot be reachable in `subG k` (else adding `e` creates a cycle in `pairGraph`!).
      have hnot_reach : ¬ reachableIn (subG k) Q (a e) (b e) := by
        intro ⟨L, hLsp, hLmem, hLne, hLhd, hLlast⟩
        have hL2 : 2 ≤ L.length := by
          by_contra hlt
          have hpos := List.length_pos_iff_ne_nil.mpr hLne
          have : L.head hLne = L.getLast hLne := by
            rw [List.head_eq_getElem, List.getLast_eq_getElem]; congr 1; omega
          exact hab (hLhd.symm.trans (this.trans hLlast))
        have hL3 : 3 ≤ L.length := by
          by_contra hlt
          have h2 : L.length = 2 := by omega
          have hadj : (subG k).Adj (a e) (b e) := by
            rw [← hLhd, ← hLlast, List.head_eq_getElem, List.getLast_eq_getElem]
            have hst := List.isChain_iff_getElem.mp hLsp.2 0 (by omega)
            convert hst using 2 <;> omega
          obtain ⟨_, i, hik, hpair⟩ := hadj
          have hie : i ≠ e := fun h => by have := congrArg Fin.val h; dsimp only [e] at this; omega
          have hset : ({a i, b i} : Finset V) = {a e, b e} := by
            rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rw [h1, h2]
            · rw [h1, h2, pair_comm]
          exact hlf.2.1 i e hie hset
        have hLsp_pg : IsSimplePath (pairGraph m a b) L :=
          ⟨hLsp.1, hLsp.2.imp fun _ _ ⟨hne, i, _, h⟩ => ⟨hne, i, h⟩⟩
        have hp := hLsp_pg.to_hasPathIn hLmem hLne
        rw [hLhd, hLlast] at hp
        have hba : (pairGraph m a b).Adj (b e) (a e) := ⟨hab.symm, e, Or.inr ⟨rfl, rfl⟩⟩
        exact hlf.2.2.2 L.length hL3 (HasPathIn.to_cycleIn hL3 hp hba)
      -- Locate the distinct chains `ia ≠ ib` containing `a e` and `b e`.
      obtain ⟨ca, hca, ha_ca⟩ := hcp.2.2.2 (a e) haQ
      obtain ⟨cb, hcb, hb_cb⟩ := hcp.2.2.2 (b e) hbQ
      obtain ⟨ia, hia_lt, hia_eq⟩ := List.getElem_of_mem hca
      obtain ⟨ib, hib_lt, hib_eq⟩ := List.getElem_of_mem hcb
      let i : Fin chains.length := ⟨ia, hia_lt⟩
      let j : Fin chains.length := ⟨ib, hib_lt⟩
      have hij : i ≠ j := fun hEq => by
        have hce : ca = cb := by rw [← hia_eq, ← hib_eq]; congr 1; exact congrArg Fin.val hEq
        exact hnot_reach ((hreach (a e) haQ (b e) hbQ).mp ⟨ca, hca, ha_ca, hce ▸ hb_cb⟩)
      have ha_end : a e ∈ chainEnds chains[i] :=
        (hends (a e) haQ chains[i] (List.getElem_mem i.isLt) (hia_eq.symm ▸ ha_ca)).mpr hda1
      have hb_end : b e ∈ chainEnds chains[j] :=
        (hends (b e) hbQ chains[j] (List.getElem_mem j.isLt) (hib_eq.symm ▸ hb_cb)).mpr hdb1
      -- Build the merged chain `cnew = ci' ++ P e ++ cj'`.
      have hci_prop := hcp.2.1 chains[i] (List.getElem_mem i.isLt)
      have hcj_prop := hcp.2.1 chains[j] (List.getElem_mem j.isLt)
      have hci_ne : chains[i] ≠ [] := hci_prop.2.2.choose
      have hcj_ne : chains[j] ≠ [] := hcj_prop.2.2.choose
      let ci' : List V := if chains[i].getLast hci_ne = a e then chains[i] else chains[i].reverse
      let cj' : List V := if chains[j].head hcj_ne = b e then chains[j] else chains[j].reverse
      have hci'_ne : ci' ≠ [] := by dsimp only [ci']; split_ifs; exact hci_ne; exact List.reverse_ne_nil_iff.mpr hci_ne
      have hcj'_ne : cj' ≠ [] := by dsimp only [cj']; split_ifs; exact hcj_ne; exact List.reverse_ne_nil_iff.mpr hcj_ne
      have hci'_sp : IsSimplePath G ci' := by dsimp only [ci']; split_ifs; exact hci_prop.1; exact hci_prop.1.reverse
      have hcj'_sp : IsSimplePath G cj' := by dsimp only [cj']; split_ifs; exact hcj_prop.1; exact hcj_prop.1.reverse
      have hci'_mem : ∀ x, x ∈ ci' ↔ x ∈ chains[i] := fun x => by
        dsimp only [ci']; split_ifs; exact Iff.rfl; exact List.mem_reverse
      have hcj'_mem : ∀ x, x ∈ cj' ↔ x ∈ chains[j] := fun x => by
        dsimp only [cj']; split_ifs; exact Iff.rfl; exact List.mem_reverse
      have hci'_last : ci'.getLast hci'_ne = a e := by
        dsimp only [ci']; split_ifs with h
        · exact h
        · rw [List.getLast_reverse]
          unfold chainEnds at ha_end; rw [dite_eq_left hci_ne] at ha_end
          rcases mem_insert.mp ha_end with h1 | h2
          · exact h1.symm
          · exact (h (mem_singleton.mp h2).symm).elim
      have hcj'_head : cj'.head hcj'_ne = b e := by
        dsimp only [cj']; split_ifs with h
        · exact h
        · rw [List.head_reverse]
          unfold chainEnds at hb_end; rw [dite_eq_left hcj_ne] at hb_end
          rcases mem_insert.mp hb_end with h1 | h2
          · exact (h h1.symm).elim
          · exact (mem_singleton.mp h2).symm
      have hci'_len : ci'.length = chains[i].length := by dsimp only [ci']; split_ifs; rfl; exact List.length_reverse
      have hcj'_len : cj'.length = chains[j].length := by dsimp only [cj']; split_ifs; rfl; exact List.length_reverse
      have hPe_disj_flat : ∀ x ∈ P e, x ∉ chains.flatten := fun x hxP hxF => by
        rcases hmem_flat x hxF with hxQ | ⟨r, hrk, hxr⟩
        · exact hPoffQ e x hxP hxQ
        · exact hPdisj e r (fun h => by have := congrArg Fin.val h; dsimp only [e] at this; omega) x hxP hxr
      let cnew : List V := ci' ++ P e ++ cj'
      have hcnew_ne : cnew ≠ [] := by simp [cnew, hci'_ne]
      have hcnew_sp : IsSimplePath G cnew := by
        have hmid_nd : (ci' ++ P e).Nodup := by
          rw [List.nodup_append]
          refine ⟨hci'_sp.1, (hPsp e).1, fun x hx1 y hy2 hEq => ?_⟩
          subst hEq
          exact hPe_disj_flat x hy2 (List.mem_flatten.mpr ⟨chains[i], List.getElem_mem i.isLt, (hci'_mem x).mp hx1⟩)
        have hmid_ch : (ci' ++ P e).IsChain G.Adj := by
          rw [List.isChain_append]
          refine ⟨hci'_sp.2, (hPsp e).2, fun x hx y hy => ?_⟩
          rw [List.getLast?_eq_some_getLast hci'_ne, Option.mem_def, Option.some.injEq] at hx
          rw [List.head?_eq_some_head (hPne e), Option.mem_def, Option.some.injEq] at hy
          rw [← hx, hci'_last, ← hy]; exact haP e
        have hall_nd : cnew.Nodup := by
          rw [List.nodup_append]
          refine ⟨hmid_nd, hcj'_sp.1, fun x hx1 y hy2 hEq => ?_⟩
          subst hEq
          rcases List.mem_append.mp hx1 with hx_i | hx_P
          · exact hcp.2.2.1 i j hij x ((hci'_mem x).mp hx_i) ((hcj'_mem x).mp hy2)
          · exact hPe_disj_flat x hx_P (List.mem_flatten.mpr ⟨chains[j], List.getElem_mem j.isLt, (hcj'_mem x).mp hy2⟩)
        have hall_ch : cnew.IsChain G.Adj := by
          rw [List.isChain_append]
          refine ⟨hmid_ch, hcj'_sp.2, fun x hx y hy => ?_⟩
          rw [List.getLast?_eq_some_getLast (by simp [hPne e]), List.getLast_append_of_ne_nil _ (hPne e),
            Option.mem_def, Option.some.injEq] at hx
          rw [List.head?_eq_some_head hcj'_ne, Option.mem_def, Option.some.injEq] at hy
          rw [← hx, ← hy, hcj'_head]; exact hbP e
        exact ⟨hall_nd, hall_ch⟩
      have hcnew_hd : cnew.head hcnew_ne = ci'.head hci'_ne := by
        dsimp only [cnew]
        rw [List.head_append_of_ne_nil (by simp [hci'_ne]), List.head_append_of_ne_nil hci'_ne]
      have hcnew_last : cnew.getLast hcnew_ne = cj'.getLast hcj'_ne := by
        dsimp only [cnew]; rw [List.getLast_append_of_ne_nil _ hcj'_ne]
      -- Build `chains'` = `cnew :: (chains without i and j)`.
      let restIdx : List (Fin chains.length) := (List.finRange chains.length).filter fun r => r ≠ i ∧ r ≠ j
      let rest : List (List V) := restIdx.map fun r => chains[r]
      let chains' : List (List V) := cnew :: rest
      have hrestIdx_nd : restIdx.Nodup := (List.nodup_finRange _).filter _
      have hrestIdx_len : restIdx.length = chains.length - 2 := by
        have h1 : restIdx.toFinset = ((univ : Finset (Fin chains.length)).erase i).erase j := by
          ext r; simp only [restIdx, List.mem_toFinset, List.mem_filter, List.mem_finRange,
            true_and, decide_eq_true_eq, mem_erase, mem_univ, and_true]
          exact ⟨fun ⟨h1, h2⟩ => ⟨h2, h1⟩, fun ⟨h2, h1⟩ => ⟨h1, h2⟩⟩
        have h2 := List.toFinset_card_of_nodup hrestIdx_nd
        rw [h1, card_erase_of_mem (mem_erase.mpr ⟨hij.symm, mem_univ _⟩),
          card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin] at h2
        omega
      have hchains'_len : chains'.length = Q.card - (k + 1) := by
        simp only [chains', rest, List.length_cons, List.length_map, hrestIdx_len]; omega
      have hperm_all : (i :: j :: restIdx).Perm (List.finRange chains.length) := by
        have hnd : (i :: j :: restIdx).Nodup := by
          refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, hrestIdx_nd⟩⟩
          · simp only [List.mem_cons, not_or]; exact ⟨hij, fun h => by simp [restIdx] at h⟩
          · exact fun h => by simp [restIdx] at h
        refine (List.perm_ext_iff_of_nodup hnd (List.nodup_finRange _)).mpr fun r =>
          ⟨fun _ => List.mem_finRange r, fun _ => ?_⟩
        by_cases hri : r = i; exact hri ▸ List.mem_cons_self
        by_cases hrj : r = j; exact List.mem_cons_of_mem _ (hrj ▸ List.mem_cons_self)
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (by simp [restIdx, hri, hrj]))
      have hchains'_flat_len : chains'.flatten.length =
          Q.card + ∑ r ∈ univ.filter (fun r : Fin m => r.val < k + 1), (P r).length := by
        have hsum_old : chains.flatten.length = chains[i].length + chains[j].length + rest.flatten.length := by
          have h1 : chains.flatten.length = ((List.finRange chains.length).map fun r : Fin chains.length => chains[r.val].length).sum := by
            rw [List.length_flatten]
            have hmap : (List.finRange chains.length).map (fun r : Fin chains.length => chains[r.val]) = chains :=
              List.map_getElem_finRange chains
            conv_lhs => rw [← hmap]
            rw [List.map_map]; rfl
          rw [h1, ← (hperm_all.map (fun r : Fin chains.length => chains[r.val].length)).sum_eq]
          simp only [List.map_cons, List.sum_cons, rest, List.length_flatten, List.map_map]
          have : (restIdx.map (fun r : Fin chains.length => chains[r.val].length)).sum =
              (restIdx.map (List.length ∘ fun r : Fin chains.length => chains[r])).sum := rfl
          rw [this]
          change chains[i].length + (chains[j].length + _) = chains[i].length + chains[j].length + _
          omega
        have hsum_new : chains'.flatten.length = cnew.length + rest.flatten.length := by
          simp [chains', List.flatten_cons]
        have hcnew_len : cnew.length = chains[i].length + (P e).length + chains[j].length := by
          simp [cnew, hci'_len, hcj'_len, Nat.add_assoc]
        have hfilt_eq : univ.filter (fun r : Fin m => r.val < k + 1) =
            insert e (univ.filter fun r : Fin m => r.val < k) := by
          ext r; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff, e]; omega
        rw [hfilt_eq, sum_insert (by simp [e])]
        omega
      have hcnew_mem : ∀ x, x ∈ cnew ↔ x ∈ chains[i] ∨ x ∈ P e ∨ x ∈ chains[j] := fun x => by
        simp only [cnew, List.mem_append, hci'_mem, hcj'_mem, or_assoc]
      have hcp' : IsCliqueChainPartition G S Q chains' := by
        refine ⟨by omega, ?_, ?_, ?_⟩
        · intro c hc
          rcases List.mem_cons.mp hc with rfl | hcr
          · refine ⟨hcnew_sp, fun x hx => ?_, hcnew_ne, ?_, ?_⟩
            · rcases (hcnew_mem x).mp hx with h1 | h2 | h3
              · exact hci_prop.2.1 x h1
              · exact hPmem e x h2
              · exact hcj_prop.2.1 x h3
            · rw [hcnew_hd]; dsimp only [ci']; split_ifs
              · exact hci_prop.2.2.choose_spec.1
              · rw [List.head_reverse]; exact hci_prop.2.2.choose_spec.2
            · rw [hcnew_last]; dsimp only [cj']; split_ifs
              · exact hcj_prop.2.2.choose_spec.2
              · rw [List.getLast_reverse]; exact hcj_prop.2.2.choose_spec.1
          · obtain ⟨r, _, rfl⟩ := List.mem_map.mp hcr
            exact hcp.2.1 _ (List.getElem_mem r.isLt)
        · intro p1 p2 hp12 x hx1 hx2
          cases hp1 : p1.val with
          | zero =>
            cases hp2 : p2.val with
            | zero => exact hp12 (Fin.ext (hp1.trans hp2.symm))
            | succ n2 =>
              have h1 : chains'[p1] = cnew := by simp [chains', hp1]
              have h2 : chains'[p2] = chains[restIdx[n2]'(by have := p2.isLt; simp [chains', rest] at this; omega)] := by
                simp [chains', rest, hp2]
              rw [h1] at hx1; rw [h2] at hx2
              have hr_ne : restIdx[n2]'(by have := p2.isLt; simp [chains', rest] at this; omega) ≠ i ∧
                           restIdx[n2]'(by have := p2.isLt; simp [chains', rest] at this; omega) ≠ j := by
                have hm := (List.mem_filter.mp (List.getElem_mem (show n2 < restIdx.length by
                  have := p2.isLt; simp [chains', rest] at this; omega))).2
                simpa using hm
              rcases (hcnew_mem x).mp hx1 with h | h | h
              · exact hcp.2.2.1 i _ hr_ne.1.symm x h hx2
              · exact hPe_disj_flat x h (List.mem_flatten.mpr ⟨_, List.getElem_mem _, hx2⟩)
              · exact hcp.2.2.1 j _ hr_ne.2.symm x h hx2
          | succ n1 =>
            cases hp2 : p2.val with
            | zero =>
              have h2 : chains'[p2] = cnew := by simp [chains', hp2]
              have h1 : chains'[p1] = chains[restIdx[n1]'(by have := p1.isLt; simp [chains', rest] at this; omega)] := by
                simp [chains', rest, hp1]
              rw [h1] at hx1; rw [h2] at hx2
              have hr_ne : restIdx[n1]'(by have := p1.isLt; simp [chains', rest] at this; omega) ≠ i ∧
                           restIdx[n1]'(by have := p1.isLt; simp [chains', rest] at this; omega) ≠ j := by
                have hm := (List.mem_filter.mp (List.getElem_mem (show n1 < restIdx.length by
                  have := p1.isLt; simp [chains', rest] at this; omega))).2
                simpa using hm
              rcases (hcnew_mem x).mp hx2 with h | h | h
              · exact hcp.2.2.1 _ i hr_ne.1 x hx1 h
              · exact hPe_disj_flat x h (List.mem_flatten.mpr ⟨_, List.getElem_mem _, hx1⟩)
              · exact hcp.2.2.1 _ j hr_ne.2 x hx1 h
            | succ n2 =>
              have h1 : chains'[p1] = chains[restIdx[n1]'(by have := p1.isLt; simp [chains', rest] at this; omega)] := by
                simp [chains', rest, hp1]
              have h2 : chains'[p2] = chains[restIdx[n2]'(by have := p2.isLt; simp [chains', rest] at this; omega)] := by
                simp [chains', rest, hp2]
              rw [h1] at hx1; rw [h2] at hx2
              have hne_r : restIdx[n1]'(by have := p1.isLt; simp [chains', rest] at this; omega) ≠
                           restIdx[n2]'(by have := p2.isLt; simp [chains', rest] at this; omega) := fun hEq => by
                have := (List.nodup_iff_injective_getElem.mp hrestIdx_nd)
                  (a₁ := ⟨n1, by have := p1.isLt; simp [chains', rest] at this; omega⟩)
                  (a₂ := ⟨n2, by have := p2.isLt; simp [chains', rest] at this; omega⟩) hEq
                have hv := congrArg Fin.val this; dsimp only at hv
                exact hp12 (Fin.ext (by omega))
              exact hcp.2.2.1 _ _ hne_r x hx1 hx2
        · intro q hq
          obtain ⟨c, hc, hqc⟩ := hcp.2.2.2 q hq
          obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hc
          by_cases hri : (⟨r, hr⟩ : Fin chains.length) = i
          · have hce : chains[r] = chains[i] := by congr 1; exact congrArg Fin.val hri
            exact ⟨cnew, List.mem_cons_self, (hcnew_mem q).mpr (Or.inl (hce ▸ hqc))⟩
          · by_cases hrj : (⟨r, hr⟩ : Fin chains.length) = j
            · have hce : chains[r] = chains[j] := by congr 1; exact congrArg Fin.val hrj
              exact ⟨cnew, List.mem_cons_self, (hcnew_mem q).mpr (Or.inr (Or.inr (hce ▸ hqc)))⟩
            · exact ⟨chains[r], List.mem_cons_of_mem _ (List.mem_map.mpr
                ⟨⟨r, hr⟩, by simp [restIdx, hri, hrj], rfl⟩), hqc⟩
      -- Track `degK (k + 1) q`.
      have hdeg_step : ∀ q : V, degK (k + 1) q = degK k q + if a e = q ∨ b e = q then 1 else 0 := fun q => by
        dsimp only [degK]
        have hEq : univ.filter (fun r : Fin m => r.val < k + 1 ∧ (a r = q ∨ b r = q)) =
            (if a e = q ∨ b e = q then insert e (univ.filter fun r : Fin m => r.val < k ∧ (a r = q ∨ b r = q))
             else univ.filter fun r : Fin m => r.val < k ∧ (a r = q ∨ b r = q)) := by
          split_ifs with hq
          · ext r; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff, e]
            constructor
            · rintro ⟨hlt, hr⟩
              by_cases hrk : r.val = k; exact Or.inl hrk; exact Or.inr ⟨by omega, hr⟩
            · rintro (rfl | ⟨hlt, hr⟩); exact ⟨by omega, hq⟩; exact ⟨by omega, hr⟩
          · ext r; simp only [mem_filter, mem_univ, true_and]
            constructor
            · rintro ⟨hlt, hr⟩
              have hrne : r.val ≠ k := fun heq => by
                have hre : r = e := Fin.ext heq
                exact hq (hre ▸ hr)
              exact ⟨by omega, hr⟩
            · rintro ⟨hlt, hr⟩; exact ⟨by omega, hr⟩
        rw [hEq]; split_ifs
        · rw [card_insert_of_notMem (by simp [e])]
        · omega
      refine ⟨chains', hcp', hchains'_len, hchains'_flat_len, ?_, ?_, ?_⟩
      · intro x hx
        obtain ⟨c, hc, hxc⟩ := List.mem_flatten.mp hx
        rcases List.mem_cons.mp hc with rfl | hcr
        · rcases (hcnew_mem x).mp hxc with h1 | h2 | h3
          · rcases hmem_flat x (List.mem_flatten.mpr ⟨_, List.getElem_mem i.isLt, h1⟩) with hQ | ⟨r, hrk, hxr⟩
            · exact Or.inl hQ
            · exact Or.inr ⟨r, by omega, hxr⟩
          · exact Or.inr ⟨e, by dsimp only [e]; omega, h2⟩
          · rcases hmem_flat x (List.mem_flatten.mpr ⟨_, List.getElem_mem j.isLt, h3⟩) with hQ | ⟨r, hrk, hxr⟩
            · exact Or.inl hQ
            · exact Or.inr ⟨r, by omega, hxr⟩
        · obtain ⟨r, _, rfl⟩ := List.mem_map.mp hcr
          rcases hmem_flat x (List.mem_flatten.mpr ⟨_, List.getElem_mem r.isLt, hxc⟩) with hQ | ⟨t, htk, hxt⟩
          · exact Or.inl hQ
          · exact Or.inr ⟨t, by omega, hxt⟩
      · -- Exact `chainEnds` iff `degK (k + 1) q <= 1`.
        intro q hq c hc hqc
        have hstep := hdeg_step q
        rcases List.mem_cons.mp hc with rfl | hcr
        · -- `c = cnew`: `chainEnds cnew = {ci'.head, cj'.getLast}`.
          have hqi_or_qj : q ∈ chains[i] ∨ q ∈ chains[j] := by
            rcases (hcnew_mem q).mp hqc with h | h | h
            · exact Or.inl h
            · exact (hPoffQ e q h hq).elim
            · exact Or.inr h
          have hci_deg0 : degK k (a e) = 0 ↔ chains[i].length = 1 := by
            constructor
            · intro h0
              by_contra hne1
              have hlen2 : 2 ≤ chains[i].length := by
                have := List.length_pos_iff_ne_nil.mpr hci_ne; omega
              have hhd_ne_last : chains[i].head hci_ne ≠ chains[i].getLast hci_ne := by
                rw [List.head_eq_getElem, List.getLast_eq_getElem]; intro hEq
                have := (List.nodup_iff_injective_getElem.mp hci_prop.1.1)
                  (a₁ := ⟨0, by omega⟩) (a₂ := ⟨chains[i].length - 1, by omega⟩) hEq
                have hv := congrArg Fin.val this; dsimp only at hv; omega
              have hother : ∃ w ∈ Q, w ≠ a e ∧ w ∈ chains[i] := by
                by_cases h1 : chains[i].head hci_ne = a e
                · exact ⟨chains[i].getLast hci_ne, hci_prop.2.2.choose_spec.2, h1 ▸ hhd_ne_last.symm, List.getLast_mem _⟩
                · exact ⟨chains[i].head hci_ne, hci_prop.2.2.choose_spec.1, h1, List.head_mem _⟩
              obtain ⟨w, hwQ, hwa, hwci⟩ := hother
              obtain ⟨L, hLsp, _, hLne, hLhd, hLlast⟩ :=
                (hreach (a e) haQ w hwQ).mp ⟨chains[i], List.getElem_mem i.isLt, hia_eq.symm ▸ ha_ca, hwci⟩
              cases L with
              | nil => exact hLne rfl
              | cons x xs =>
                cases xs with
                | nil => exact hwa (hLlast.symm.trans hLhd)
                | cons y ys =>
                  have hadj := (List.isChain_cons_cons.mp hLsp.2).1
                  rw [show x = a e from hLhd] at hadj
                  obtain ⟨_, r, hrk, hpair⟩ := hadj
                  have hpos : 0 < degK k (a e) := card_pos.mpr ⟨r, mem_filter.mpr ⟨mem_univ _, hrk,
                    by rcases hpair with ⟨h1, _⟩ | ⟨_, h2⟩; exact Or.inl h1; exact Or.inr h2⟩⟩
                  omega
            · intro h1
              by_contra hpos
              have h0 : 0 < degK k (a e) := by omega
              obtain ⟨r, hr⟩ := card_pos.mp h0
              obtain ⟨hrk, hra⟩ := (mem_filter.mp hr).2
              have hne_end : ∃ w ∈ Q, w ≠ a e ∧ (subG k).Adj (a e) w := by
                rcases hra with h | h
                · exact ⟨b r, (hlf.1 r).2.1, h ▸ (hlf.1 r).2.2.symm, h ▸ (hlf.1 r).2.2, r, hrk, Or.inl ⟨h, rfl⟩⟩
                · exact ⟨a r, (hlf.1 r).1, h ▸ (hlf.1 r).2.2, h ▸ (hlf.1 r).2.2.symm, r, hrk, Or.inr ⟨rfl, h⟩⟩
              obtain ⟨w, hwQ, hwa, hadj⟩ := hne_end
              obtain ⟨c', hc', ha', hw'⟩ := (hreach (a e) haQ w hwQ).mpr (reachableIn_of_adj haQ hwQ hadj)
              obtain ⟨r', hr', rfl⟩ := List.getElem_of_mem hc'
              have hr'i : (⟨r', hr'⟩ : Fin chains.length) = i := by
                by_contra hne; exact hcp.2.2.1 ⟨r', hr'⟩ i hne (a e) ha' (hia_eq.symm ▸ ha_ca)
              have hce : chains[r'] = chains[i] := by congr 1; exact congrArg Fin.val hr'i
              rw [hce] at hw'
              cases hci : chains[i] with
              | nil => exact hci_ne hci
              | cons z zs =>
                rw [hci] at h1 hw'; simp at h1; subst h1
                have ha_in : a e ∈ chains[i] := hia_eq.symm ▸ ha_ca
                rw [hci] at ha_in
                exact hwa ((List.mem_singleton.mp hw').trans (List.mem_singleton.mp ha_in).symm)
          have hcj_deg0 : degK k (b e) = 0 ↔ chains[j].length = 1 := by
            constructor
            · intro h0
              by_contra hne1
              have hlen2 : 2 ≤ chains[j].length := by
                have := List.length_pos_iff_ne_nil.mpr hcj_ne; omega
              have hhd_ne_last : chains[j].head hcj_ne ≠ chains[j].getLast hcj_ne := by
                rw [List.head_eq_getElem, List.getLast_eq_getElem]; intro hEq
                have := (List.nodup_iff_injective_getElem.mp hcj_prop.1.1)
                  (a₁ := ⟨0, by omega⟩) (a₂ := ⟨chains[j].length - 1, by omega⟩) hEq
                have hv := congrArg Fin.val this; dsimp only at hv; omega
              have hother : ∃ w ∈ Q, w ≠ b e ∧ w ∈ chains[j] := by
                by_cases h1 : chains[j].head hcj_ne = b e
                · exact ⟨chains[j].getLast hcj_ne, hcj_prop.2.2.choose_spec.2, h1 ▸ hhd_ne_last.symm, List.getLast_mem _⟩
                · exact ⟨chains[j].head hcj_ne, hcj_prop.2.2.choose_spec.1, h1, List.head_mem _⟩
              obtain ⟨w, hwQ, hwb, hwcj⟩ := hother
              obtain ⟨L, hLsp, _, hLne, hLhd, hLlast⟩ :=
                (hreach (b e) hbQ w hwQ).mp ⟨chains[j], List.getElem_mem j.isLt, hib_eq.symm ▸ hb_cb, hwcj⟩
              cases L with
              | nil => exact hLne rfl
              | cons x xs =>
                cases xs with
                | nil => exact hwb (hLlast.symm.trans hLhd)
                | cons y ys =>
                  have hadj := (List.isChain_cons_cons.mp hLsp.2).1
                  rw [show x = b e from hLhd] at hadj
                  obtain ⟨_, r, hrk, hpair⟩ := hadj
                  have hpos : 0 < degK k (b e) := card_pos.mpr ⟨r, mem_filter.mpr ⟨mem_univ _, hrk,
                    by rcases hpair with ⟨h1, _⟩ | ⟨_, h2⟩; exact Or.inl h1; exact Or.inr h2⟩⟩
                  omega
            · intro h1
              by_contra hpos
              have h0 : 0 < degK k (b e) := by omega
              obtain ⟨r, hr⟩ := card_pos.mp h0
              obtain ⟨hrk, hrb⟩ := (mem_filter.mp hr).2
              have hne_end : ∃ w ∈ Q, w ≠ b e ∧ (subG k).Adj (b e) w := by
                rcases hrb with h | h
                · exact ⟨b r, (hlf.1 r).2.1, h ▸ (hlf.1 r).2.2.symm, h ▸ (hlf.1 r).2.2, r, hrk, Or.inl ⟨h, rfl⟩⟩
                · exact ⟨a r, (hlf.1 r).1, h ▸ (hlf.1 r).2.2, h ▸ (hlf.1 r).2.2.symm, r, hrk, Or.inr ⟨rfl, h⟩⟩
              obtain ⟨w, hwQ, hwb, hadj⟩ := hne_end
              obtain ⟨c', hc', hb', hw'⟩ := (hreach (b e) hbQ w hwQ).mpr (reachableIn_of_adj hbQ hwQ hadj)
              obtain ⟨r', hr', rfl⟩ := List.getElem_of_mem hc'
              have hr'j : (⟨r', hr'⟩ : Fin chains.length) = j := by
                by_contra hne; exact hcp.2.2.1 ⟨r', hr'⟩ j hne (b e) hb' (hib_eq.symm ▸ hb_cb)
              have hce : chains[r'] = chains[j] := by congr 1; exact congrArg Fin.val hr'j
              rw [hce] at hw'
              cases hcj : chains[j] with
              | nil => exact hcj_ne hcj
              | cons z zs =>
                rw [hcj] at h1 hw'; simp at h1; subst h1
                have hb_in : b e ∈ chains[j] := hib_eq.symm ▸ hb_cb
                rw [hcj] at hb_in
                exact hwb ((List.mem_singleton.mp hw').trans (List.mem_singleton.mp hb_in).symm)
          unfold chainEnds; rw [dite_eq_left hcnew_ne, hcnew_hd, hcnew_last]
          simp only [mem_insert, mem_singleton]
          rcases hqi_or_qj with hqi | hqj
          · have hq_nj : q ∉ chains[j] := hcp.2.2.1 i j hij q hqi
            have hq_ne_cjlast : q ≠ cj'.getLast hcj'_ne := fun h => hq_nj ((hcj'_mem q).mp (h ▸ List.getLast_mem _))
            have hq_ne_be : b e ≠ q := fun h => hq_nj (h ▸ (hib_eq.symm ▸ hb_cb))
            by_cases hqa : a e = q
            · subst hqa
              have hci'_hl : a e = ci'.head hci'_ne ↔ chains[i].length = 1 := by
                have hpos : 0 < ci'.length := List.length_pos_iff_ne_nil.mpr hci'_ne
                constructor
                · intro hEq
                  rw [← hci'_last, List.getLast_eq_getElem, List.head_eq_getElem] at hEq
                  have := (List.nodup_iff_injective_getElem.mp hci'_sp.1)
                    (a₁ := ⟨ci'.length - 1, by omega⟩) (a₂ := ⟨0, by omega⟩) hEq
                  have hv := congrArg Fin.val this; dsimp only at hv; omega
                · intro h1
                  rw [← hci'_last, List.getLast_eq_getElem, List.head_eq_getElem]; congr 1; omega
              rw [or_iff_left hq_ne_cjlast, hci'_hl, ← hci_deg0, hstep, ite_eq_left (Or.inl rfl)]
              omega
            · have hif : ¬ (a e = q ∨ b e = q) := fun h => h.elim hqa hq_ne_be
              rw [or_iff_left hq_ne_cjlast, hstep, ite_eq_right hif, Nat.add_zero]
              rw [← hends q hq chains[i] (List.getElem_mem i.isLt) hqi]
              unfold chainEnds; rw [dite_eq_left hci_ne]
              have hends_eq : ({chains[i].head hci_ne, chains[i].getLast hci_ne} : Finset V) =
                  {ci'.head hci'_ne, ci'.getLast hci'_ne} := by
                dsimp only [ci']; split_ifs
                · rfl
                · rw [List.head_reverse, List.getLast_reverse]; exact pair_comm _ _
              rw [hends_eq, hci'_last]; simp [Ne.symm hqa]
          · have hq_ni : q ∉ chains[i] := hcp.2.2.1 j i hij.symm q hqj
            have hq_ne_cihd : q ≠ ci'.head hci'_ne := fun h => hq_ni ((hci'_mem q).mp (h ▸ List.head_mem _))
            have hq_ne_ae : a e ≠ q := fun h => hq_ni (h ▸ (hia_eq.symm ▸ ha_ca))
            by_cases hqb : b e = q
            · subst hqb
              have hcj'_hl : b e = cj'.getLast hcj'_ne ↔ chains[j].length = 1 := by
                have hpos : 0 < cj'.length := List.length_pos_iff_ne_nil.mpr hcj'_ne
                constructor
                · intro hEq
                  rw [← hcj'_head, List.head_eq_getElem, List.getLast_eq_getElem] at hEq
                  have := (List.nodup_iff_injective_getElem.mp hcj'_sp.1)
                    (a₁ := ⟨0, by omega⟩) (a₂ := ⟨cj'.length - 1, by omega⟩) hEq
                  have hv := congrArg Fin.val this; dsimp only at hv; omega
                · intro h1
                  rw [← hcj'_head, List.head_eq_getElem, List.getLast_eq_getElem]; congr 1; omega
              rw [or_iff_right hq_ne_cihd, hcj'_hl, ← hcj_deg0, hstep, ite_eq_left (Or.inr rfl)]
              omega
            · have hif : ¬ (a e = q ∨ b e = q) := fun h => h.elim hq_ne_ae hqb
              rw [or_iff_right hq_ne_cihd, hstep, ite_eq_right hif, Nat.add_zero]
              rw [← hends q hq chains[j] (List.getElem_mem j.isLt) hqj]
              unfold chainEnds; rw [dite_eq_left hcj_ne]
              have hends_eq : ({chains[j].head hcj_ne, chains[j].getLast hcj_ne} : Finset V) =
                  {cj'.head hcj'_ne, cj'.getLast hcj'_ne} := by
                dsimp only [cj']; split_ifs
                · rfl
                · rw [List.head_reverse, List.getLast_reverse]; exact pair_comm _ _
              rw [hends_eq, hcj'_head]; simp [Ne.symm hqb]
        · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hcr
          have hr_ne : r ≠ i ∧ r ≠ j := by simpa [restIdx] using hr
          have hq_not_ab : ¬ (a e = q ∨ b e = q) := by
            rintro (rfl | rfl)
            · exact hcp.2.2.1 r i hr_ne.1 (a e) hqc (hia_eq.symm ▸ ha_ca)
            · exact hcp.2.2.1 r j hr_ne.2 (b e) hqc (hib_eq.symm ▸ hb_cb)
          rw [hstep, ite_eq_right hq_not_ab, Nat.add_zero]
          exact hends q hq chains[r] (List.getElem_mem r.isLt) hqc
      · -- Reachability in `subG (k + 1)` matches lying in the same chain of `chains'`.
        intro u hu v hv
        have hsub_le : subG k ≤ subG (k + 1) := fun _ _ ⟨hne, r, hrk, h⟩ => ⟨hne, r, by omega, h⟩
        have hreach_mono : ∀ x y, reachableIn (subG k) Q x y → reachableIn (subG (k + 1)) Q x y :=
          fun _ _ ⟨L, ⟨hnd, hch⟩, hmem, hne, hhd, hlast⟩ =>
            ⟨L, ⟨hnd, hch.imp fun _ _ h => hsub_le h⟩, hmem, hne, hhd, hlast⟩
        have hadj_e : (subG (k + 1)).Adj (a e) (b e) := ⟨hab, e, by dsimp only [e]; omega, Or.inl ⟨rfl, rfl⟩⟩
        constructor
        · rintro ⟨c, hc, huc, hvc⟩
          rcases List.mem_cons.mp hc with rfl | hcr
          · rcases (hcnew_mem u).mp huc with hui | huP | huj
            · rcases (hcnew_mem v).mp hvc with hvi | hvP | hvj
              · exact hreach_mono u v ((hreach u hu v hv).mp ⟨chains[i], List.getElem_mem i.isLt, hui, hvi⟩)
              · exact (hPoffQ e v hvP hv).elim
              · have hr1 := hreach_mono u (a e) ((hreach u hu (a e) haQ).mp ⟨chains[i], List.getElem_mem i.isLt, hui, hia_eq.symm ▸ ha_ca⟩)
                have hr2 := hreach_mono (b e) v ((hreach (b e) hbQ v hv).mp ⟨chains[j], List.getElem_mem j.isLt, hib_eq.symm ▸ hb_cb, hvj⟩)
                exact reachableIn_trans (reachableIn_trans hr1 (reachableIn_of_adj haQ hbQ hadj_e)) hr2
            · exact (hPoffQ e u huP hu).elim
            · rcases (hcnew_mem v).mp hvc with hvi | hvP | hvj
              · have hr1 := hreach_mono u (b e) ((hreach u hu (b e) hbQ).mp ⟨chains[j], List.getElem_mem j.isLt, huj, hib_eq.symm ▸ hb_cb⟩)
                have hr2 := hreach_mono (a e) v ((hreach (a e) haQ v hv).mp ⟨chains[i], List.getElem_mem i.isLt, hia_eq.symm ▸ ha_ca, hvi⟩)
                exact reachableIn_trans (reachableIn_trans hr1 (reachableIn_of_adj hbQ haQ hadj_e.symm)) hr2
              · exact (hPoffQ e v hvP hv).elim
              · exact hreach_mono u v ((hreach u hu v hv).mp ⟨chains[j], List.getElem_mem j.isLt, huj, hvj⟩)
          · obtain ⟨r, _, rfl⟩ := List.mem_map.mp hcr
            exact hreach_mono u v ((hreach u hu v hv).mp ⟨chains[r], List.getElem_mem r.isLt, huc, hvc⟩)
        · rintro ⟨L, hLsp, hLmem, hLne, hLhd, hLlast⟩
          -- Induct along the path `L` in `subG (k + 1)`: consecutive vertices lie in the same chain of `chains'`.
          have hstep_same : ∀ x y, x ∈ Q → y ∈ Q → (subG (k + 1)).Adj x y →
              ∃ c ∈ chains', x ∈ c ∧ y ∈ c := by
            intro x y hx hy ⟨hne, r, hrk, hpair⟩
            by_cases hr_lt : r.val < k
            · obtain ⟨c, hc, hxc, hyc⟩ := (hreach x hx y hy).mpr (reachableIn_of_adj hx hy ⟨hne, r, hr_lt, hpair⟩)
              obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hc
              by_cases hti : (⟨t, ht⟩ : Fin chains.length) = i
              · have hce : chains[t] = chains[i] := by congr 1; exact congrArg Fin.val hti
                exact ⟨cnew, List.mem_cons_self, (hcnew_mem x).mpr (Or.inl (hce ▸ hxc)), (hcnew_mem y).mpr (Or.inl (hce ▸ hyc))⟩
              · by_cases htj : (⟨t, ht⟩ : Fin chains.length) = j
                · have hce : chains[t] = chains[j] := by congr 1; exact congrArg Fin.val htj
                  exact ⟨cnew, List.mem_cons_self, (hcnew_mem x).mpr (Or.inr (Or.inr (hce ▸ hxc))), (hcnew_mem y).mpr (Or.inr (Or.inr (hce ▸ hyc)))⟩
                · exact ⟨chains[t], List.mem_cons_of_mem _ (List.mem_map.mpr ⟨⟨t, ht⟩, by simp [restIdx, hti, htj], rfl⟩), hxc, hyc⟩
            · have hre : r = e := Fin.ext (by dsimp only [e]; omega)
              subst hre
              rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact ⟨cnew, List.mem_cons_self, (hcnew_mem _).mpr (Or.inl (hia_eq.symm ▸ ha_ca)),
                  (hcnew_mem _).mpr (Or.inr (Or.inr (hib_eq.symm ▸ hb_cb)))⟩
              · exact ⟨cnew, List.mem_cons_self, (hcnew_mem _).mpr (Or.inr (Or.inr (hib_eq.symm ▸ hb_cb))),
                  (hcnew_mem _).mpr (Or.inl (hia_eq.symm ▸ ha_ca))⟩
          have htrans_c : ∀ {x y z}, (∃ c ∈ chains', x ∈ c ∧ y ∈ c) → (∃ c ∈ chains', y ∈ c ∧ z ∈ c) →
              ∃ c ∈ chains', x ∈ c ∧ z ∈ c := by
            rintro x y z ⟨c1, hc1, hx1, hy1⟩ ⟨c2, hc2, hy2, hz2⟩
            obtain ⟨t1, ht1, rfl⟩ := List.getElem_of_mem hc1
            obtain ⟨t2, ht2, rfl⟩ := List.getElem_of_mem hc2
            have heq : (⟨t1, ht1⟩ : Fin chains'.length) = ⟨t2, ht2⟩ := by
              by_contra hne; exact hcp'.2.2.1 ⟨t1, ht1⟩ ⟨t2, ht2⟩ hne y hy1 hy2
            have hce : chains'[t1] = chains'[t2] := by congr 1; exact congrArg Fin.val heq
            exact ⟨chains'[t1], List.getElem_mem ht1, hx1, hce ▸ hz2⟩
          have hwalk : ∀ (M : List V), M.IsChain (subG (k + 1)).Adj → (∀ x ∈ M, x ∈ Q) →
              ∀ hM : M ≠ [], ∃ c ∈ chains', M.head hM ∈ c ∧ M.getLast hM ∈ c := by
            intro M
            induction M with
            | nil => intro _ _ h; exact (h rfl).elim
            | cons x xs ihM =>
              intro hch hMmem _
              cases xs with
              | nil =>
                obtain ⟨c, hc, hxc⟩ := hcp'.2.2.2 x (hMmem x List.mem_cons_self)
                exact ⟨c, hc, hxc, hxc⟩
              | cons y ys =>
                have h1 := hstep_same x y (hMmem x List.mem_cons_self)
                  (hMmem y (List.mem_cons_of_mem _ List.mem_cons_self)) (List.isChain_cons_cons.mp hch).1
                have h2 := ihM (List.isChain_cons_cons.mp hch).2
                  (fun z hz => hMmem z (List.mem_cons_of_mem _ hz)) (List.cons_ne_nil _ _)
                exact htrans_c h1 h2
          simpa [hLhd, hLlast] using hwalk L hLsp.2 hLmem hLne
  obtain ⟨chains, hcp, hcl, hfl, _, _, _⟩ := hmain m le_rfl
  have hfilt_univ : univ.filter (fun i : Fin m => i.val < m) = univ := by
    ext i; simp
  rw [hfilt_univ] at hfl
  exact ⟨chains, hcp, hcl, hfl⟩

/-- Characterize 3-edge linear forests: 3 distinct edges in `K` form a linear forest iff no vertex
    lies in all 3 edges and the union of all 3 pairs has card `>= 4`. -/
lemma isLinearForestOn_three [DecidableEq V] {K : Finset V} {a b : Fin 3 → V}
    (hmem : ∀ i : Fin 3, a i ∈ K ∧ b i ∈ K ∧ a i ≠ b i)
    (hdiff : ∀ i j : Fin 3, i ≠ j → ({a i, b i} : Finset V) ≠ {a j, b j})
    (hno3 : ∀ v ∈ K, ¬ (v ∈ ({a 0, b 0} : Finset V) ∧ v ∈ ({a 1, b 1} : Finset V) ∧ v ∈ ({a 2, b 2} : Finset V)))
    (hU4 : 4 ≤ ({a 0, b 0, a 1, b 1, a 2, b 2} : Finset V).card) :
    IsLinearForestOn K 3 a b := by
  refine ⟨hmem, hdiff, ?_, ?_⟩
  · intro v hv
    by_contra hgt; push Not at hgt
    have hall : (univ.filter fun i : Fin 3 => a i = v ∨ b i = v) = univ :=
      eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ, Fintype.card_fin]; omega)
    have hm : ∀ i : Fin 3, v ∈ ({a i, b i} : Finset V) := fun i => by
      have hi : i ∈ univ.filter fun j : Fin 3 => a j = v ∨ b j = v := hall.symm ▸ mem_univ i
      rcases (mem_filter.mp hi).2 with h | h <;> simp [h]
    exact hno3 v hv ⟨hm 0, hm 1, hm 2⟩
  · intro L hL3 ⟨f, hfinj, _, hfadj⟩
    -- Each cycle step picks a unique edge `e r : Fin 3`; adjacent steps pick distinct edges,
    -- so `L = 3` and the 3 vertices of the cycle cover all 6 endpoints, contradicting `hU4`.
    have hex_e : ∀ r : Fin L, ∃ i : Fin 3,
        (a i = f r ∧ b i = f ⟨(r.val + 1) % L, Nat.mod_lt _ (by omega)⟩) ∨
        (a i = f ⟨(r.val + 1) % L, Nat.mod_lt _ (by omega)⟩ ∧ b i = f r) :=
      fun r => (hfadj r).2
    choose e he using hex_e
    have he_inj : Function.Injective e := by
      intro r1 r2 hEq
      have hset : ({f r1, f ⟨(r1.val + 1) % L, Nat.mod_lt _ (by omega)⟩} : Finset V) =
                  {f r2, f ⟨(r2.val + 1) % L, Nat.mod_lt _ (by omega)⟩} := by
        have h1 : ({a (e r1), b (e r1)} : Finset V) = {f r1, f ⟨(r1.val + 1) % L, Nat.mod_lt _ (by omega)⟩} := by
          rcases he r1 with ⟨h1, h2⟩ | ⟨h1, h2⟩; rw [h1, h2]; rw [h1, h2, pair_comm]
        have h2 : ({a (e r2), b (e r2)} : Finset V) = {f r2, f ⟨(r2.val + 1) % L, Nat.mod_lt _ (by omega)⟩} := by
          rcases he r2 with ⟨h1, h2⟩ | ⟨h1, h2⟩; rw [h1, h2]; rw [h1, h2, pair_comm]
        rw [← h1, hEq, h2]
      have h1 : f r1 ∈ ({f r2, f ⟨(r2.val + 1) % L, Nat.mod_lt _ (by omega)⟩} : Finset V) :=
        hset ▸ mem_insert_self _ _
      have h2 : f ⟨(r1.val + 1) % L, Nat.mod_lt _ (by omega)⟩ ∈
          ({f r2, f ⟨(r2.val + 1) % L, Nat.mod_lt _ (by omega)⟩} : Finset V) :=
        hset ▸ mem_insert_of_mem (mem_singleton_self _)
      simp only [mem_insert, mem_singleton] at h1 h2
      rcases h1 with h1 | h1
      · exact hfinj h1
      · rcases h2 with h2 | h2
        · have hv1 := congrArg Fin.val (hfinj h1); have hv2 := congrArg Fin.val (hfinj h2)
          dsimp only at hv1 hv2
          have := r1.isLt; have := r2.isLt
          by_cases c1 : r1.val + 1 < L <;> by_cases c2 : r2.val + 1 < L
          · rw [Nat.mod_eq_of_lt c1] at hv2; rw [Nat.mod_eq_of_lt c2] at hv1; omega
          · rw [Nat.mod_eq_of_lt c1] at hv2; rw [show r2.val + 1 = L by omega, Nat.mod_self] at hv1; omega
          · rw [show r1.val + 1 = L by omega, Nat.mod_self] at hv2; rw [Nat.mod_eq_of_lt c2] at hv1; omega
          · omega
        · exfalso
          have hv := congrArg Fin.val (hfinj (h1.trans h2.symm)); dsimp only at hv
          have := r1.isLt
          by_cases c1 : r1.val + 1 < L
          · rw [Nat.mod_eq_of_lt c1] at hv; omega
          · rw [show r1.val + 1 = L by omega, Nat.mod_self] at hv; omega
    have hLle3 : L ≤ 3 := by
      have := Fintype.card_le_of_injective e he_inj
      simp at this; exact this
    have hL3eq : L = 3 := by omega
    subst hL3eq
    have he_surj : Function.Surjective e :=
      ((Fintype.bijective_iff_injective_and_card e).mpr ⟨he_inj, by simp⟩).2
    have hsub : ({a 0, b 0, a 1, b 1, a 2, b 2} : Finset V) ⊆ univ.image f := by
      have hpair_sub : ∀ i : Fin 3, a i ∈ univ.image f ∧ b i ∈ univ.image f := fun i => by
        obtain ⟨r, rfl⟩ := he_surj i
        rcases he r with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨h1 ▸ mem_image_of_mem f (mem_univ _), h2 ▸ mem_image_of_mem f (mem_univ _)⟩
        · exact ⟨h1 ▸ mem_image_of_mem f (mem_univ _), h2 ▸ mem_image_of_mem f (mem_univ _)⟩
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · exact (hpair_sub 0).1
      · exact (hpair_sub 0).2
      · exact (hpair_sub 1).1
      · exact (hpair_sub 1).2
      · exact (hpair_sub 2).1
      · exact (hpair_sub 2).2
    have hle1 : ({a 0, b 0, a 1, b 1, a 2, b 2} : Finset V).card ≤ (univ.image f).card := card_le_card hsub
    have hle2 : (univ.image f).card ≤ 3 := card_image_le.trans (by simp)
    omega

def vec3 (x0 x1 x2 : V) : Fin 3 → V
  | ⟨0, _⟩ => x0
  | ⟨1, _⟩ => x1
  | ⟨2, _⟩ => x2

/-- Section 8.2 Rule 1: a fixed pair `(a0, b0)` and two lists `L1, L2 ⊆ K` of size `>= 3` with
    total union `>= 4` yield a 3-edge linear forest `(a0, b0)`, `(a1, b1) ⊆ L1`, `(a2, b2) ⊆ L2`. -/
lemma rule1_three_pairs [DecidableEq V] {K L1 L2 : Finset V} {a0 b0 : V}
    (ha0 : a0 ∈ K) (hb0 : b0 ∈ K) (hab0 : a0 ≠ b0)
    (hL1K : L1 ⊆ K) (hL2K : L2 ⊆ K)
    (hL1 : 3 ≤ L1.card) (hL2 : 3 ≤ L2.card)
    (hU4 : 4 ≤ (({a0, b0} : Finset V) ∪ L1 ∪ L2).card) :
    ∃ a1 b1 a2 b2 : V, a1 ∈ L1 ∧ b1 ∈ L1 ∧ a2 ∈ L2 ∧ b2 ∈ L2 ∧
      IsLinearForestOn K 3 (vec3 a0 a1 a2) (vec3 b0 b1 b2) := by
  let P0 : Finset V := {a0, b0}
  -- First trim `L1, L2` to exact triples `T1 ⊆ L1, T2 ⊆ L2` with `4 <= (P0 ∪ T1 ∪ T2).card`.
  have htrim : ∃ T1 T2 : Finset V, T1 ⊆ L1 ∧ T2 ⊆ L2 ∧ T1.card = 3 ∧ T2.card = 3 ∧
      4 ≤ (P0 ∪ T1 ∪ T2).card := by
    have hdiff2 : 2 ≤ ((L1 ∪ L2) \ P0).card := by
      have h1 : (P0 ∪ (L1 ∪ L2)).card = P0.card + ((L1 ∪ L2) \ P0).card := by
        rw [← card_union_of_disjoint disjoint_sdiff_self_right, union_sdiff_self_eq_union]
      rw [union_assoc] at hU4
      have hP02 : P0.card = 2 := card_pair hab0
      dsimp only [P0] at h1 hP02 ⊢
      omega
    obtain ⟨S2, hS2sub, hS2card⟩ := exists_subset_card_eq hdiff2
    obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp hS2card
    have hx_in : x ∈ (L1 ∪ L2) \ P0 := hS2sub (mem_insert_self _ _)
    have hy_in : y ∈ (L1 ∪ L2) \ P0 := hS2sub (mem_insert_of_mem (mem_singleton_self _))
    have hxNP : x ∉ P0 := (mem_sdiff.mp hx_in).2
    have hyNP : y ∉ P0 := (mem_sdiff.mp hy_in).2
    have hx12 : x ∈ L1 ∨ x ∈ L2 := mem_union.mp (mem_sdiff.mp hx_in).1
    have hy12 : y ∈ L1 ∨ y ∈ L2 := mem_union.mp (mem_sdiff.mp hy_in).1
    have extend_one : ∀ {L : Finset V} {z : V}, 3 ≤ L.card → z ∈ L →
        ∃ T ⊆ L, T.card = 3 ∧ z ∈ T := by
      intro L z hL3 hz
      obtain ⟨R, hRsub, hRcard⟩ := exists_subset_card_eq (show 2 ≤ (L.erase z).card by
        rw [card_erase_of_mem hz]; omega)
      refine ⟨insert z R, insert_subset hz (hRsub.trans (erase_subset z L)), ?_, mem_insert_self _ _⟩
      rw [card_insert_of_notMem (fun h => (mem_erase.mp (hRsub h)).1 rfl), hRcard]
    have extend_two : ∀ {L : Finset V} {z1 z2 : V}, 3 ≤ L.card → z1 ∈ L → z2 ∈ L → z1 ≠ z2 →
        ∃ T ⊆ L, T.card = 3 ∧ z1 ∈ T ∧ z2 ∈ T := by
      intro L z1 z2 hL3 hz1 hz2 h12
      have hpos : 0 < ((L.erase z1).erase z2).card := by
        rw [card_erase_of_mem (mem_erase.mpr ⟨h12.symm, hz2⟩), card_erase_of_mem hz1]; omega
      obtain ⟨w, hw⟩ := card_pos.mp hpos
      have hwL : w ∈ L := mem_of_mem_erase (mem_of_mem_erase hw)
      have hw1 : w ≠ z1 := (mem_erase.mp (mem_of_mem_erase hw)).1
      have hw2 : w ≠ z2 := (mem_erase.mp hw).1
      refine ⟨{z1, z2, w}, insert_subset hz1 (insert_subset hz2 (singleton_subset_iff.mpr hwL)), ?_,
        mem_insert_self _ _, mem_insert_of_mem (mem_insert_self _ _)⟩
      rw [card_insert_of_notMem (by simp [h12, hw1.symm]), card_pair hw2.symm]
    have h4_of_xy : ∀ {T1 T2 : Finset V}, (x ∈ T1 ∨ x ∈ T2) → (y ∈ T1 ∨ y ∈ T2) →
        4 ≤ (P0 ∪ T1 ∪ T2).card := by
      intro T1 T2 hxT hyT
      have hsub : insert x (insert y P0) ⊆ P0 ∪ T1 ∪ T2 := by
        refine insert_subset ?_ (insert_subset ?_ (subset_union_left.trans subset_union_left))
        · rcases hxT with h | h
          · exact mem_union_left _ (mem_union_right _ h)
          · exact mem_union_right _ h
        · rcases hyT with h | h
          · exact mem_union_left _ (mem_union_right _ h)
          · exact mem_union_right _ h
      have hcard : (insert x (insert y P0)).card = 4 := by
        rw [card_insert_of_notMem (by simp [hxy, hxNP]), card_insert_of_notMem hyNP, card_pair hab0]
      exact hcard ▸ card_le_card hsub
    rcases hx12 with hx1 | hx2 <;> rcases hy12 with hy1 | hy2
    · obtain ⟨T1, hT1sub, hT13, hxT1, hyT1⟩ := extend_two hL1 hx1 hy1 hxy
      obtain ⟨T2, hT2sub, hT23⟩ := exists_subset_card_eq hL2
      exact ⟨T1, T2, hT1sub, hT2sub, hT13, hT23, h4_of_xy (Or.inl hxT1) (Or.inl hyT1)⟩
    · obtain ⟨T1, hT1sub, hT13, hxT1⟩ := extend_one hL1 hx1
      obtain ⟨T2, hT2sub, hT23, hyT2⟩ := extend_one hL2 hy2
      exact ⟨T1, T2, hT1sub, hT2sub, hT13, hT23, h4_of_xy (Or.inl hxT1) (Or.inr hyT2)⟩
    · obtain ⟨T1, hT1sub, hT13, hyT1⟩ := extend_one hL1 hy1
      obtain ⟨T2, hT2sub, hT23, hxT2⟩ := extend_one hL2 hx2
      exact ⟨T1, T2, hT1sub, hT2sub, hT13, hT23, h4_of_xy (Or.inr hxT2) (Or.inl hyT1)⟩
    · obtain ⟨T1, hT1sub, hT13⟩ := exists_subset_card_eq hL1
      obtain ⟨T2, hT2sub, hT23, hxT2, hyT2⟩ := extend_two hL2 hx2 hy2 hxy
      exact ⟨T1, T2, hT1sub, hT2sub, hT13, hT23, h4_of_xy (Or.inr hxT2) (Or.inr hyT2)⟩
  obtain ⟨T1, T2, hT1L1, hT2L2, hT13, hT23, hU4T⟩ := htrim
  have hT1K : T1 ⊆ K := hT1L1.trans hL1K
  have hT2K : T2 ⊆ K := hT2L2.trans hL2K
  -- Helper to assemble the final `IsLinearForestOn K 3`.
  have finish : ∀ a1 b1 a2 b2 : V, a1 ∈ T1 → b1 ∈ T1 → a1 ≠ b1 → a2 ∈ T2 → b2 ∈ T2 → a2 ≠ b2 →
      ({a0, b0} : Finset V) ≠ {a1, b1} → ({a0, b0} : Finset V) ≠ {a2, b2} →
      ({a1, b1} : Finset V) ≠ {a2, b2} →
      (∀ v ∈ K, ¬ (v ∈ ({a0, b0} : Finset V) ∧ v ∈ ({a1, b1} : Finset V) ∧ v ∈ ({a2, b2} : Finset V))) →
      4 ≤ ({a0, b0, a1, b1, a2, b2} : Finset V).card →
      ∃ a1 b1 a2 b2 : V, a1 ∈ L1 ∧ b1 ∈ L1 ∧ a2 ∈ L2 ∧ b2 ∈ L2 ∧
        IsLinearForestOn K 3 (vec3 a0 a1 a2) (vec3 b0 b1 b2) := by
    intro a1 b1 a2 b2 ha1 hb1 h1 ha2 hb2 h2 hd01 hd02 hd12 hno3 hcard4
    refine ⟨a1, b1, a2, b2, hT1L1 ha1, hT1L1 hb1, hT2L2 ha2, hT2L2 hb2, ?_⟩
    refine isLinearForestOn_three ?_ ?_ ?_ ?_
    · intro i; fin_cases i
      · exact ⟨ha0, hb0, hab0⟩
      · exact ⟨hT1K ha1, hT1K hb1, h1⟩
      · exact ⟨hT2K ha2, hT2K hb2, h2⟩
    · intro i j hij; fin_cases i <;> fin_cases j
      · exact (hij rfl).elim
      · exact hd01
      · exact hd02
      · exact hd01.symm
      · exact (hij rfl).elim
      · exact hd12
      · exact hd02.symm
      · exact hd12.symm
      · exact (hij rfl).elim
    · exact hno3
    · exact hcard4
  by_cases hEq12 : T1 = T2
  · -- Identical triples `T1 = T2`: `|P0 ∩ T1| <= 1`, take path `u - v - w` with `P0 ∩ T1 ⊆ {u}`.
    subst hEq12
    have hP0_inter : (P0 ∩ T1).card ≤ 1 := by
      have h1 := card_union_add_card_inter P0 T1
      rw [union_assoc, union_idempotent] at hU4T
      have hP02 : P0.card = 2 := card_pair hab0
      omega
    have hdiff2 : 2 ≤ (T1 \ P0).card := by
      have h1 := card_sdiff_add_card_inter T1 P0
      rw [inter_comm] at h1; omega
    obtain ⟨S2, hS2sub, hS2card⟩ := exists_subset_card_eq hdiff2
    obtain ⟨v, w, hvw, rfl⟩ := card_eq_two.mp hS2card
    have hvT : v ∈ T1 := (mem_sdiff.mp (hS2sub (mem_insert_self _ _))).1
    have hvNP : v ∉ P0 := (mem_sdiff.mp (hS2sub (mem_insert_self _ _))).2
    have hwT : w ∈ T1 := (mem_sdiff.mp (hS2sub (mem_insert_of_mem (mem_singleton_self _)))).1
    have hwNP : w ∉ P0 := (mem_sdiff.mp (hS2sub (mem_insert_of_mem (mem_singleton_self _)))).2
    have hu_ex : ∃ u ∈ T1, u ≠ v ∧ u ≠ w := by
      have hpos : 0 < ((T1.erase v).erase w).card := by
        rw [card_erase_of_mem (mem_erase.mpr ⟨hvw.symm, hwT⟩), card_erase_of_mem hvT, hT13]; omega
      obtain ⟨u, hu⟩ := card_pos.mp hpos
      exact ⟨u, mem_of_mem_erase (mem_of_mem_erase hu),
        (mem_erase.mp (mem_of_mem_erase hu)).1, (mem_erase.mp hu).1⟩
    obtain ⟨u, huT, huv, huw⟩ := hu_ex
    refine finish u v v w huT hvT huv hvT hwT hvw ?_ ?_ ?_ ?_ ?_
    · intro h; dsimp only [P0] at hvNP; exact hvNP (h ▸ mem_insert_of_mem (mem_singleton_self v))
    · intro h; dsimp only [P0] at hvNP; exact hvNP (h ▸ mem_insert_self v {w})
    · intro h
      have huin : u ∈ ({v, w} : Finset V) := h ▸ mem_insert_self u {v}
      simp only [mem_insert, mem_singleton] at huin
      exact huin.elim huv huw
    · intro z _ ⟨hz0, hz1, hz2⟩
      have hzv : z = v := by
        simp only [mem_insert, mem_singleton] at hz1 hz2
        rcases hz1 with rfl | rfl
        · rcases hz2 with rfl | rfl; exact (huv rfl).elim; exact (huw rfl).elim
        · rfl
      exact hvNP (hzv ▸ hz0)
    · have hsub : ({a0, b0, v, w} : Finset V) ⊆ {a0, b0, u, v, v, w} := by
        intro z hz; simp only [mem_insert, mem_singleton] at hz ⊢; tauto
      have h4 : ({a0, b0, v, w} : Finset V).card = 4 := by
        have hv_ab : v ≠ a0 ∧ v ≠ b0 := by simp [P0, mem_insert, mem_singleton] at hvNP; exact ⟨hvNP.1, hvNP.2⟩
        have hw_ab : w ≠ a0 ∧ w ≠ b0 := by simp [P0, mem_insert, mem_singleton] at hwNP; exact ⟨hwNP.1, hwNP.2⟩
        rw [card_insert_of_notMem (by simp [hab0, hv_ab.1.symm, hw_ab.1.symm]),
          card_insert_of_notMem (by simp [hv_ab.2.symm, hw_ab.2.symm]), card_pair hvw]
      exact h4 ▸ card_le_card hsub
  · -- `T1 ≠ T2`: pick `x ∈ T1 \ T2`.
    have hx_ex : ∃ x ∈ T1, x ∉ T2 := by
      by_contra hall; push Not at hall
      exact hEq12 (eq_of_subset_of_card_le hall (by omega))
    obtain ⟨x, hx1, hxN2⟩ := hx_ex
    -- Pick `y ∈ T1.erase x` with `{x, y} ≠ P0`.
    have hy_ex : ∃ y ∈ T1, y ≠ x ∧ ({x, y} : Finset V) ≠ P0 := by
      have h2 : (T1.erase x).card = 2 := by rw [card_erase_of_mem hx1, hT13]
      obtain ⟨y1, y2, hy12, hEq⟩ := card_eq_two.mp h2
      have hy1 : y1 ∈ T1.erase x := hEq ▸ mem_insert_self _ _
      have hy2 : y2 ∈ T1.erase x := hEq ▸ mem_insert_of_mem (mem_singleton_self _)
      by_cases h1 : ({x, y1} : Finset V) = P0
      · refine ⟨y2, mem_of_mem_erase hy2, (mem_erase.mp hy2).1, fun h2 => ?_⟩
        have hEqy : ({x, y1} : Finset V) = {x, y2} := h1.trans h2.symm
        have hy1in : y1 ∈ ({x, y2} : Finset V) := hEqy ▸ mem_insert_of_mem (mem_singleton_self _)
        simp only [mem_insert, mem_singleton] at hy1in
        exact hy1in.elim (mem_erase.mp hy1).1 hy12
      · exact ⟨y1, mem_of_mem_erase hy1, (mem_erase.mp hy1).1, h1⟩
    obtain ⟨y, hy1, hyx, hxy_ne_P0⟩ := hy_ex
    by_cases hdisj : Disjoint P0 {x, y}
    · -- Disjoint `{a0, b0}` and `{x, y}`: pick ANY pair in `T2` distinct from `P0`.
      have hp2_ex : ∃ z w, z ∈ T2 ∧ w ∈ T2 ∧ z ≠ w ∧ ({z, w} : Finset V) ≠ P0 := by
        obtain ⟨z, hz2⟩ := card_pos.mp (by omega : 0 < T2.card)
        have h2 : (T2.erase z).card = 2 := by rw [card_erase_of_mem hz2, hT23]
        obtain ⟨w1, w2, hw12, hEq⟩ := card_eq_two.mp h2
        have hw1 : w1 ∈ T2.erase z := hEq ▸ mem_insert_self _ _
        have hw2 : w2 ∈ T2.erase z := hEq ▸ mem_insert_of_mem (mem_singleton_self _)
        by_cases h1 : ({z, w1} : Finset V) = P0
        · refine ⟨z, w2, hz2, mem_of_mem_erase hw2, (mem_erase.mp hw2).1.symm, fun h2 => ?_⟩
          have hw1in : w1 ∈ ({z, w2} : Finset V) := (h1.trans h2.symm) ▸ mem_insert_of_mem (mem_singleton_self _)
          simp only [mem_insert, mem_singleton] at hw1in
          exact hw1in.elim (mem_erase.mp hw1).1 hw12
        · exact ⟨z, w1, hz2, mem_of_mem_erase hw1, (mem_erase.mp hw1).1.symm, h1⟩
      obtain ⟨z, w, hz2, hw2, hzw, hzw_ne_P0⟩ := hp2_ex
      refine finish x y z w hx1 hy1 hyx.symm hz2 hw2 hzw hxy_ne_P0.symm hzw_ne_P0.symm ?_ ?_ ?_
      · intro h; have : x ∈ ({z, w} : Finset V) := h ▸ mem_insert_self x {y}
        simp only [mem_insert, mem_singleton] at this
        exact hxN2 (this.elim (fun e => e ▸ hz2) (fun e => e ▸ hw2))
      · intro v _ ⟨hv0, hv1, _⟩
        exact Finset.disjoint_left.mp hdisj hv0 hv1
      · have hsub : P0 ∪ {x, y} ⊆ {a0, b0, x, y, z, w} := by
          intro v hv; simp only [P0, mem_union, mem_insert, mem_singleton] at hv ⊢; tauto
        have h4 : (P0 ∪ {x, y}).card = 4 := by
          rw [card_union_of_disjoint hdisj, card_pair hab0, card_pair hyx.symm]
        exact h4 ▸ card_le_card hsub
    · -- `P0` and `{x, y}` share a unique middle vertex `m` (since `{x, y} ≠ P0`).
      obtain ⟨m, hmP0, hmxy⟩ := not_disjoint_iff.mp hdisj
      -- `T2` cannot be contained in `P0 ∪ {x, y}` since `x ∉ T2` and `|P0 ∪ {x, y}| = 3`.
      have hP0xy_card : (P0 ∪ {x, y}).card = 3 := by
        have h1 := card_union_add_card_inter P0 {x, y}
        have hinter1 : (P0 ∩ {x, y}).card = 1 := by
          have hpos : 1 ≤ (P0 ∩ {x, y}).card := card_pos.mpr ⟨m, mem_inter.mpr ⟨hmP0, hmxy⟩⟩
          have hle2 : (P0 ∩ {x, y}).card ≤ 2 := (card_le_card inter_subset_left).trans (by rw [card_pair hab0])
          by_contra hne1
          have h2 : (P0 ∩ {x, y}).card = 2 := by omega
          have heq1 : P0 ∩ {x, y} = P0 := eq_of_subset_of_card_le inter_subset_left (by rw [card_pair hab0, h2])
          have heq2 : P0 ∩ {x, y} = {x, y} := eq_of_subset_of_card_le inter_subset_right (by rw [card_pair hyx.symm, h2])
          exact hxy_ne_P0 (heq2.symm.trans heq1)
        rw [card_pair hab0, card_pair hyx.symm, hinter1] at h1; omega
      have hz_ex : ∃ z ∈ T2, z ∉ P0 ∪ {x, y} := by
        by_contra hall; push Not at hall
        have hsub : T2 ⊆ (P0 ∪ {x, y}).erase x := fun v hv =>
          mem_erase.mpr ⟨fun h => hxN2 (h ▸ hv), hall v hv⟩
        have hle := card_le_card hsub
        rw [card_erase_of_mem (mem_union_right _ (mem_insert_self x {y})), hP0xy_card, hT23] at hle
        omega
      obtain ⟨z, hz2, hz_out⟩ := hz_ex
      have hzm : z ≠ m := fun h => hz_out (h ▸ mem_union_left _ hmP0)
      have hw_ex : ∃ w ∈ T2, w ≠ z ∧ w ≠ m := by
        have hpos : 0 < ((T2.erase z).erase m).card := by
          have h1 : (T2.erase z).card = 2 := by rw [card_erase_of_mem hz2, hT23]
          by_cases hm2 : m ∈ T2.erase z
          · rw [card_erase_of_mem hm2, h1]; omega
          · rw [erase_eq_of_notMem hm2, h1]; omega
        obtain ⟨w, hw⟩ := card_pos.mp hpos
        exact ⟨w, mem_of_mem_erase (mem_of_mem_erase hw),
          (mem_erase.mp (mem_of_mem_erase hw)).1, (mem_erase.mp hw).1⟩
      obtain ⟨w, hw2, hwz, hwm⟩ := hw_ex
      refine finish x y z w hx1 hy1 hyx.symm hz2 hw2 hwz.symm hxy_ne_P0.symm ?_ ?_ ?_ ?_
      · intro h; dsimp only [P0] at hz_out; exact hz_out (mem_union_left _ (h ▸ mem_insert_self z {w}))
      · intro h; exact hz_out (mem_union_right _ (h ▸ mem_insert_self z {w}))
      · intro v _ ⟨hv0, hv1, hv2⟩
        have hvm : v = m := by
          by_contra hne
          have hsub : ({m, v} : Finset V) ⊆ P0 ∩ {x, y} :=
            insert_subset (mem_inter.mpr ⟨hmP0, hmxy⟩)
              (singleton_subset_iff.mpr (mem_inter.mpr ⟨hv0, hv1⟩))
          have h2 : 2 ≤ (P0 ∩ {x, y}).card := by
            have := card_le_card hsub; rwa [card_pair (Ne.symm hne)] at this
          have h1 := card_union_add_card_inter P0 {x, y}
          rw [card_pair hab0, card_pair hyx.symm, hP0xy_card] at h1; omega
        rw [hvm] at hv2
        simp only [mem_insert, mem_singleton] at hv2
        exact hv2.elim hzm.symm hwm.symm
      · have hsub : insert z (P0 ∪ {x, y}) ⊆ {a0, b0, x, y, z, w} := by
          refine insert_subset (by simp) ?_
          intro v hv; simp only [P0, mem_union, mem_insert, mem_singleton] at hv ⊢; tauto
        have h4 : (insert z (P0 ∪ {x, y})).card = 4 := by
          rw [card_insert_of_notMem hz_out, hP0xy_card]
        exact h4 ▸ card_le_card hsub

/-- Section 8.2 Rule 2 directly via `IsCliqueChainPartition`: given `Q ⊆ S` (`6 <= Q.card`),
    four internally disjoint paths `P0, P1, P2, P3` off `Q` with valid attachment lists
    `L0, L1, L2, L3 ⊆ Q` (`2 <= |L0|`, `4 <= |L1|, |L2|, |L3|`, `5 <= |L0 ∪ L1 ∪ L2 ∪ L3|`),
    builds an `IsCliqueChainPartition G S Q chains` with `chains.length = Q.card - 4` and
    `chains.flatten.length = Q.card + P0.length + P1.length + P2.length + P3.length`. -/
lemma rule2_four_ears_chains [DecidableEq V] {G : SimpleGraph V} {S Q : Finset V}
    (hQS : Q ⊆ S) (hQ6 : 6 ≤ Q.card)
    {P : Fin 4 → List V} {L : Fin 4 → Finset V}
    (hPsp : ∀ i, IsSimplePath G (P i))
    (hPmem : ∀ i, ∀ x ∈ P i, x ∈ S)
    (hPne : ∀ i, P i ≠ [])
    (hPoffQ : ∀ i, ∀ x ∈ P i, x ∉ Q)
    (hPdisj : ∀ i j : Fin 4, i ≠ j → ∀ x ∈ P i, x ∉ P j)
    (hLQ : ∀ i, L i ⊆ Q)
    (hL0 : 2 ≤ (L 0).card) (hL1 : 4 ≤ (L 1).card) (hL2 : 4 ≤ (L 2).card) (hL3 : 4 ≤ (L 3).card)
    (hU5 : 5 ≤ (L 0 ∪ L 1 ∪ L 2 ∪ L 3).card)
    -- `P 0` can attach its head and getLast to distinct vertices of `L 0` (symmetrically for `P 1, P 2, P 3`
    -- which are singletons or symmetric paths where EVERY pair in `L i` works!).
    (hP0_att : ∀ a ∈ L 0, ∀ b ∈ L 0, a ≠ b →
      (G.Adj a ((P 0).head (hPne 0)) ∧ G.Adj ((P 0).getLast (hPne 0)) b) ∨
      (G.Adj a ((P 0).getLast (hPne 0)) ∧ G.Adj ((P 0).head (hPne 0)) b))
    (hP123_att : ∀ i : Fin 4, i ≠ 0 → ∀ a ∈ L i, G.Adj a ((P i).head (hPne i)) ∧ G.Adj ((P i).getLast (hPne i)) a) :
    ∃ chains : List (List V),
      IsCliqueChainPartition G S Q chains ∧
      chains.length = Q.card - 4 ∧
      chains.flatten.length = Q.card + (P 0).length + (P 1).length + (P 2).length + (P 3).length := by
  -- Helper: perform one merge given `P_k` and distinct ends `a, b` in different chains `ci ≠ cj`.
  have do_merge_sym : ∀ {chains : List (List V)} (hcp : IsCliqueChainPartition G S Q chains)
      (_ : 3 ≤ chains.length) {i j : Fin chains.length} (_ : i ≠ j)
      {k : Fin 4} (_ : k ≠ 0) {a b : V}
      (_ : a ∈ L k) (_ : b ∈ L k) (_ : a ∈ chainEnds chains[i]) (_ : b ∈ chainEnds chains[j])
      (_ : ∀ x ∈ P k, x ∉ chains.flatten),
      ∃ chains' : List (List V),
        IsCliqueChainPartition G S Q chains' ∧
        chains'.length = chains.length - 1 ∧
        chains'.flatten.length = chains.flatten.length + (P k).length ∧
        (∀ x, x ∈ chains'.flatten ↔ x ∈ chains.flatten ∨ x ∈ P k) ∧
        (∀ q, (∃ c ∈ chains, q ∈ c ∧ 2 ≤ c.length) → ∃ c ∈ chains', q ∈ c ∧ 2 ≤ c.length) ∧
        (∃ c ∈ chains', a ∈ c ∧ b ∈ c ∧ 2 ≤ c.length) := by
    intro chains hcp h3 i j hij k hk0 a b haL hbL haE hbE hdisjF
    exact cliqueChainPartition_merge hcp h3 hij (hPsp k) (hPmem k) (hPne k) hdisjF haE hbE
      (hP123_att k hk0 a haL).1 (hP123_att k hk0 b hbL).2
  -- Directly perform the 4 merges in order `0, 1, 2, 3` using either `5 <= (L 3).card` or a
  -- witness `q0 ∈ (L 0 ∪ L 1 ∪ L 2) \ L 3`!
  have hlast_ok : 5 ≤ (L 3).card ∨ ∃ q0, q0 ∉ L 3 ∧ (q0 ∈ L 0 ∨ q0 ∈ L 1 ∨ q0 ∈ L 2) := by
    by_cases h35 : 5 ≤ (L 3).card
    · exact Or.inl h35
    · right
      have hex : ∃ q0 ∈ L 0 ∪ L 1 ∪ L 2 ∪ L 3, q0 ∉ L 3 := by
        by_contra hall; push Not at hall
        have hle := card_le_card hall
        omega
      obtain ⟨q0, hq0U, hq0N3⟩ := hex
      simp only [mem_union] at hq0U
      rcases hq0U with ((h0 | h1) | h2) | h3
      · exact ⟨q0, hq0N3, Or.inl h0⟩
      · exact ⟨q0, hq0N3, Or.inr (Or.inl h1)⟩
      · exact ⟨q0, hq0N3, Or.inr (Or.inr h2)⟩
      · exact (hq0N3 h3).elim
  let k1 : Fin 4 := 1
  let k2 : Fin 4 := 2
  let k3 : Fin 4 := 3
  have hk10 : k1 ≠ 0 := by decide
  have hk20 : k2 ≠ 0 := by decide
  have hk30 : k3 ≠ 0 := by decide
  have hk12 : k1 ≠ k2 := by decide
  have hk13 : k1 ≠ k3 := by decide
  have hk23 : k2 ≠ k3 := by decide
  have hsum_P : (P k1).length + (P k2).length + (P k3).length = (P 1).length + (P 2).length + (P 3).length := rfl
  have hLk1 : 4 ≤ (L k1).card := hL1
  have hLk2 : 4 ≤ (L k2).card := hL2
  have hLk3 : 4 ≤ (L k3).card := hL3
  -- Initialize singleton chains on `Q`.
  obtain ⟨hcp0, hcl0, hfl0, hft0⟩ := cliqueChainPartition_init (G := G) hQS (by omega)
  let c0 := Q.toList.map fun q => [q]
  have h0_flat : ∀ x, x ∈ c0.flatten ↔ x ∈ Q := fun x => by
    rw [← List.mem_toFinset, hft0]
  -- Helper: pick `a ∈ A` and `b ∈ A` in distinct chains when `A` contains `q0` NOT yet in a
  -- nonsingleton chain (i.e. `q0` is a singleton chain `[q0]`) and `|A \ chainInternals| >= 2`.
  have pick_with_singleton_q0 : ∀ {chains : List (List V)} (hcp : IsCliqueChainPartition G S Q chains)
      {A : Finset V} (_ : A ⊆ Q) {q0 : V} (_ : q0 ∈ A)
      (_ : ¬ ∃ c ∈ chains, q0 ∈ c ∧ 2 ≤ c.length)
      (_ : 2 ≤ (A \ chainInternals Q chains).card),
      ∃ (i j : Fin chains.length) (b : V),
        i ≠ j ∧ b ∈ A ∧ q0 ∈ chainEnds chains[i] ∧ b ∈ chainEnds chains[j] := by
    intro chains hcp A hAQ q0 hq0A hq0_sing hA2
    obtain ⟨c, hc, hq0c⟩ := hcp.2.2.2 q0 (hAQ hq0A)
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
    have hci1 : chains[i].length = 1 := by
      have hpos := List.length_pos_iff_ne_nil.mpr (hcp.2.1 _ hc).2.2.choose
      by_contra hne; exact hq0_sing ⟨chains[i], hc, hq0c, by omega⟩
    have hci_eq : chains[i] = [q0] := by
      cases hcc : chains[i] with
      | nil => rw [hcc] at hci1; simp at hci1
      | cons x xs =>
        rw [hcc] at hci1 hq0c; simp at hci1; subst hci1
        rw [List.mem_singleton.mp hq0c]
    have hq0_end : q0 ∈ chainEnds chains[i] := by simp [chainEnds, hci_eq]
    have hq0_not_int : q0 ∉ chainInternals Q chains := by
      intro h; exact (mem_filter.mp h).2 chains[i] hc hq0_end
    have hpos : 0 < ((A \ chainInternals Q chains).erase q0).card := by
      rw [card_erase_of_mem (mem_sdiff.mpr ⟨hq0A, hq0_not_int⟩)]; omega
    obtain ⟨b, hb⟩ := card_pos.mp hpos
    have hbq0 : b ≠ q0 := (mem_erase.mp hb).1
    have hbA : b ∈ A := (mem_sdiff.mp (mem_of_mem_erase hb)).1
    have hbNI : b ∉ chainInternals Q chains := (mem_sdiff.mp (mem_of_mem_erase hb)).2
    have hb_ex : ∃ c' ∈ chains, b ∈ chainEnds c' := by
      by_contra hall; push Not at hall
      exact hbNI (mem_filter.mpr ⟨hAQ hbA, hall⟩)
    obtain ⟨c', hc', hb_end⟩ := hb_ex
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc'
    have hij : (⟨i, hi⟩ : Fin chains.length) ≠ ⟨j, hj⟩ := fun hEq => by
      have hce : chains[i] = chains[j] := by congr 1; exact congrArg Fin.val hEq
      rw [← hce, hci_eq] at hb_end
      simp [chainEnds] at hb_end
      exact hbq0 hb_end
    exact ⟨⟨i, hi⟩, ⟨j, hj⟩, b, hij, hbA, hq0_end, hb_end⟩
  have hmerge_P0 : ∀ (a0 b0 : V), a0 ∈ L 0 → b0 ∈ L 0 → a0 ≠ b0 →
      ∃ c1 : List (List V),
        IsCliqueChainPartition G S Q c1 ∧
        c1.length = Q.card - 1 ∧
        c1.flatten.length = Q.card + (P 0).length ∧
        (∀ x, x ∈ c1.flatten ↔ x ∈ Q ∨ x ∈ P 0) ∧
        (∃ c ∈ c1, a0 ∈ c ∧ b0 ∈ c ∧ 2 ≤ c.length) := by
    intro a0 b0 ha0 hb0 hab0
    obtain ⟨ca, hca, ha_ca⟩ := hcp0.2.2.2 a0 (hLQ 0 ha0)
    obtain ⟨cb, hcb, hb_cb⟩ := hcp0.2.2.2 b0 (hLQ 0 hb0)
    obtain ⟨ia, hia, rfl⟩ := List.getElem_of_mem hca
    obtain ⟨ib, hib, rfl⟩ := List.getElem_of_mem hcb
    have hiab : (⟨ia, hia⟩ : Fin c0.length) ≠ ⟨ib, hib⟩ := fun hEq => by
      have hce : c0[ia] = c0[ib] := by congr 1; exact congrArg Fin.val hEq
      obtain ⟨q1, _, hq1⟩ := List.mem_map.mp hca
      rw [← hq1] at ha_ca; rw [← hce, ← hq1] at hb_cb
      exact hab0 ((List.mem_singleton.mp ha_ca).trans (List.mem_singleton.mp hb_cb).symm)
    have ha_end : a0 ∈ chainEnds c0[ia] := by
      obtain ⟨q1, _, hq1⟩ := List.mem_map.mp hca
      rw [← hq1] at ha_ca ⊢; rw [List.mem_singleton.mp ha_ca]; simp [chainEnds]
    have hb_end : b0 ∈ chainEnds c0[ib] := by
      obtain ⟨q1, _, hq1⟩ := List.mem_map.mp hcb
      rw [← hq1] at hb_cb ⊢; rw [List.mem_singleton.mp hb_cb]; simp [chainEnds]
    have hP0_disjF : ∀ x ∈ P 0, x ∉ c0.flatten := fun x hxP hxF =>
      hPoffQ 0 x hxP ((h0_flat x).mp hxF)
    rcases hP0_att a0 ha0 b0 hb0 hab0 with ⟨haP, hbP⟩ | ⟨haP, hbP⟩
    · obtain ⟨c1, hcp1, hcl1, hfl1, hfm1, _, hns1⟩ :=
        cliqueChainPartition_merge hcp0 (by omega) hiab (hPsp 0) (hPmem 0) (hPne 0)
          hP0_disjF ha_end hb_end haP hbP
      exact ⟨c1, hcp1, by omega, by omega, fun x => by rw [hfm1, h0_flat], hns1⟩
    · have hP0r_disjF : ∀ x ∈ (P 0).reverse, x ∉ c0.flatten := fun x hx =>
        hP0_disjF x (List.mem_reverse.mp hx)
      obtain ⟨c1, hcp1, hcl1, hfl1, hfm1, _, hns1⟩ :=
        cliqueChainPartition_merge hcp0 (by omega) hiab (hPsp 0).reverse
          (fun x hx => hPmem 0 x (List.mem_reverse.mp hx)) (List.reverse_ne_nil_iff.mpr (hPne 0))
          hP0r_disjF ha_end hb_end (by rw [List.head_reverse]; exact haP)
          (by rw [List.getLast_reverse]; exact hbP)
      rw [List.length_reverse] at hfl1
      exact ⟨c1, hcp1, by omega, by omega,
        fun x => by rw [hfm1, h0_flat, List.mem_reverse], hns1⟩
  have hInt_bound : ∀ {chains : List (List V)} (hcp : IsCliqueChainPartition G S Q chains),
      chains.length < Q.card → (chainInternals Q chains).card + 1 ≤ Q.card - chains.length := by
    intro chains hcp hlt
    have hid := cliqueChainPartition_internal_identity hcp
    dsimp only at hid
    have hns_pos : 1 ≤ ((univ : Finset (Fin chains.length)).filter fun i => 2 ≤ chains[i].length).card := by
      by_contra h0; push Not at h0
      have hemp : ((univ : Finset (Fin chains.length)).filter fun i => 2 ≤ chains[i].length) = ∅ :=
        card_eq_zero.mp (by omega)
      have hlen1 : ∀ i : Fin chains.length, chains[i].length = 1 := fun i => by
        have hnot : i ∉ ((univ : Finset (Fin chains.length)).filter fun j => 2 ≤ chains[j].length) := by
          rw [hemp]; exact notMem_empty i
        have hpos : 0 < chains[i].length := List.length_pos_iff_ne_nil.mpr (hcp.2.1 _ (List.getElem_mem i.isLt)).2.2.choose
        simp only [mem_filter, mem_univ, true_and, not_le] at hnot; omega
      have hflat_eq : chains.flatten.length = chains.length := by
        rw [List.length_flatten]
        have hmap : chains.map List.length = List.replicate chains.length 1 := by
          refine List.ext_getElem (by simp) fun i h1 h2 => ?_
          simp only [List.getElem_map, List.getElem_replicate]
          exact hlen1 ⟨i, by simpa using h1⟩
        rw [hmap, List.sum_replicate, smul_eq_mul, mul_one]
      have hQle : Q.card ≤ chains.flatten.length := by
        have hsub : Q ⊆ chains.flatten.toFinset := fun q hq =>
          List.mem_toFinset.mpr (by obtain ⟨c, hc, hqc⟩ := hcp.2.2.2 q hq; exact List.mem_flatten.mpr ⟨c, hc, hqc⟩)
        exact (card_le_card hsub).trans (List.toFinset_card_le _)
      omega
    omega
  rcases hlast_ok with hLk3_5 | ⟨q0, hq0N3, hq0_in⟩
  · obtain ⟨a0, ha0⟩ := card_pos.mp (by omega : 0 < (L 0).card)
    obtain ⟨b0, hb0⟩ := card_pos.mp (by rw [card_erase_of_mem ha0]; omega : 0 < ((L 0).erase a0).card)
    obtain ⟨c1, hcp1, hcl1, hfl1, hfm1, _⟩ := hmerge_P0 a0 b0 ha0 (mem_of_mem_erase hb0) (mem_erase.mp hb0).1.symm
    have hi1 : (chainInternals Q c1).card = 0 := by have := hInt_bound hcp1 (by omega); omega
    obtain ⟨i1, j1, a1, b1, hij1, ha1, hb1, ha1E, hb1E⟩ :=
      cliqueChainPartition_pick_two hcp1 (hLQ k1) (by
        have := card_sdiff_add_card_inter (L k1) (chainInternals Q c1)
        have hle : (L k1 ∩ chainInternals Q c1).card ≤ (chainInternals Q c1).card := card_le_card inter_subset_right
        omega)
    obtain ⟨c2, hcp2, hcl2, hfl2, hfm2, _, _⟩ :=
      do_merge_sym hcp1 (by omega) hij1 hk10 ha1 hb1 ha1E hb1E fun x hxP hxF => by
        rcases (hfm1 x).mp hxF with hQ | hP0
        · exact hPoffQ k1 x hxP hQ
        · exact hPdisj k1 0 hk10 x hxP hP0
    have hi2 : (chainInternals Q c2).card ≤ 1 := by have := hInt_bound hcp2 (by omega); omega
    obtain ⟨i2, j2, a2, b2, hij2, ha2, hb2, ha2E, hb2E⟩ :=
      cliqueChainPartition_pick_two hcp2 (hLQ k2) (by
        have := card_sdiff_add_card_inter (L k2) (chainInternals Q c2)
        have hle : (L k2 ∩ chainInternals Q c2).card ≤ (chainInternals Q c2).card := card_le_card inter_subset_right
        omega)
    obtain ⟨c3, hcp3, hcl3, hfl3, hfm3, _, _⟩ :=
      do_merge_sym hcp2 (by omega) hij2 hk20 ha2 hb2 ha2E hb2E fun x hxP hxF => by
        rcases (hfm2 x).mp hxF with h1 | hP1
        · rcases (hfm1 x).mp h1 with hQ | hP0
          · exact hPoffQ k2 x hxP hQ
          · exact hPdisj k2 0 hk20 x hxP hP0
        · exact hPdisj k2 k1 hk12.symm x hxP hP1
    have hi3 : (chainInternals Q c3).card ≤ 2 := by have := hInt_bound hcp3 (by omega); omega
    obtain ⟨i3, j3, a3, b3, hij3, ha3, hb3, ha3E, hb3E⟩ :=
      cliqueChainPartition_pick_two hcp3 (hLQ k3) (by
        have hLk3_5' : 5 ≤ (L k3).card := hLk3_5
        have := card_sdiff_add_card_inter (L k3) (chainInternals Q c3)
        have hle : (L k3 ∩ chainInternals Q c3).card ≤ (chainInternals Q c3).card := card_le_card inter_subset_right
        omega)
    obtain ⟨c4, hcp4, hcl4, hfl4, _, _, _⟩ :=
      do_merge_sym hcp3 (by omega) hij3 hk30 ha3 hb3 ha3E hb3E fun x hxP hxF => by
        rcases (hfm3 x).mp hxF with h2 | hP2
        · rcases (hfm2 x).mp h2 with h1 | hP1
          · rcases (hfm1 x).mp h1 with hQ | hP0
            · exact hPoffQ k3 x hxP hQ
            · exact hPdisj k3 0 hk30 x hxP hP0
          · exact hPdisj k3 k1 hk13.symm x hxP hP1
        · exact hPdisj k3 k2 hk23.symm x hxP hP2
    exact ⟨c4, hcp4, by omega, by omega⟩
  · have hq0Q : q0 ∈ Q := by
      rcases hq0_in with h | h | h
      · exact hLQ 0 h
      · exact hLQ k1 h
      · exact hLQ k2 h
    have h0_res : ∃ c1 : List (List V),
        IsCliqueChainPartition G S Q c1 ∧ c1.length = Q.card - 1 ∧
        c1.flatten.length = Q.card + (P 0).length ∧
        (∀ x, x ∈ c1.flatten ↔ x ∈ Q ∨ x ∈ P 0) ∧
        (q0 ∈ L 0 → ∃ c ∈ c1, q0 ∈ c ∧ 2 ≤ c.length) := by
      by_cases hq00 : q0 ∈ L 0
      · obtain ⟨b0, hb0⟩ := card_pos.mp (by rw [card_erase_of_mem hq00]; omega : 0 < ((L 0).erase q0).card)
        obtain ⟨c1, hcp1, hcl1, hfl1, hfm1, hns1⟩ := hmerge_P0 q0 b0 hq00 (mem_of_mem_erase hb0) (mem_erase.mp hb0).1.symm
        exact ⟨c1, hcp1, hcl1, hfl1, hfm1, fun _ => by obtain ⟨c, hc, hq0c, _, h2⟩ := hns1; exact ⟨c, hc, hq0c, h2⟩⟩
      · obtain ⟨a0, ha0⟩ := card_pos.mp (by omega : 0 < (L 0).card)
        obtain ⟨b0, hb0⟩ := card_pos.mp (by rw [card_erase_of_mem ha0]; omega : 0 < ((L 0).erase a0).card)
        obtain ⟨c1, hcp1, hcl1, hfl1, hfm1, _⟩ := hmerge_P0 a0 b0 ha0 (mem_of_mem_erase hb0) (mem_erase.mp hb0).1.symm
        exact ⟨c1, hcp1, hcl1, hfl1, hfm1, fun h => (hq00 h).elim⟩
    obtain ⟨c1, hcp1, hcl1, hfl1, hfm1, hq0_ns1⟩ := h0_res
    have hi1 : (chainInternals Q c1).card = 0 := by have := hInt_bound hcp1 (by omega); omega
    have h1_res : ∃ c2 : List (List V),
        IsCliqueChainPartition G S Q c2 ∧ c2.length = Q.card - 2 ∧
        c2.flatten.length = Q.card + (P 0).length + (P k1).length ∧
        (∀ x, x ∈ c2.flatten ↔ x ∈ Q ∨ x ∈ P 0 ∨ x ∈ P k1) ∧
        (q0 ∈ L 0 ∨ q0 ∈ L k1 → ∃ c ∈ c2, q0 ∈ c ∧ 2 ≤ c.length) := by
      have hdisj1 : ∀ x ∈ P k1, x ∉ c1.flatten := fun x hxP hxF => by
        rcases (hfm1 x).mp hxF with hQ | hP0
        · exact hPoffQ k1 x hxP hQ
        · exact hPdisj k1 0 hk10 x hxP hP0
      have hcard1 : 3 ≤ (L k1 \ chainInternals Q c1).card := by
        have := card_sdiff_add_card_inter (L k1) (chainInternals Q c1)
        have hle : (L k1 ∩ chainInternals Q c1).card ≤ (chainInternals Q c1).card := card_le_card inter_subset_right
        omega
      by_cases hneed : q0 ∈ L k1 ∧ ¬ ∃ c ∈ c1, q0 ∈ c ∧ 2 ≤ c.length
      · obtain ⟨i1, j1, b1, hij1, hb1, hq0E, hb1E⟩ :=
          pick_with_singleton_q0 hcp1 (hLQ k1) hneed.1 hneed.2 (by omega)
        obtain ⟨c2, hcp2, hcl2, hfl2, hfm2, _, hns2⟩ :=
          do_merge_sym hcp1 (by omega) hij1 hk10 hneed.1 hb1 hq0E hb1E hdisj1
        exact ⟨c2, hcp2, by omega, by omega,
          fun x => by rw [hfm2, hfm1, or_assoc],
          fun _ => by obtain ⟨c, hc, hq0c, _, h2⟩ := hns2; exact ⟨c, hc, hq0c, h2⟩⟩
      · obtain ⟨i1, j1, a1, b1, hij1, ha1, hb1, ha1E, hb1E⟩ :=
          cliqueChainPartition_pick_two hcp1 (hLQ k1) hcard1
        obtain ⟨c2, hcp2, hcl2, hfl2, hfm2, hkeep2, _⟩ :=
          do_merge_sym hcp1 (by omega) hij1 hk10 ha1 hb1 ha1E hb1E hdisj1
        refine ⟨c2, hcp2, by omega, by omega, fun x => by rw [hfm2, hfm1, or_assoc], fun hor => ?_⟩
        rcases hor with h0 | h1
        · exact hkeep2 q0 (hq0_ns1 h0)
        · push Not at hneed; exact hkeep2 q0 (hneed h1)
    obtain ⟨c2, hcp2, hcl2, hfl2, hfm2, hq0_ns2⟩ := h1_res
    have hi2 : (chainInternals Q c2).card ≤ 1 := by have := hInt_bound hcp2 (by omega); omega
    have h2_res : ∃ c3 : List (List V),
        IsCliqueChainPartition G S Q c3 ∧ c3.length = Q.card - 3 ∧
        c3.flatten.length = Q.card + (P 0).length + (P k1).length + (P k2).length ∧
        (∀ x, x ∈ c3.flatten ↔ x ∈ Q ∨ x ∈ P 0 ∨ x ∈ P k1 ∨ x ∈ P k2) ∧
        (∃ c ∈ c3, q0 ∈ c ∧ 2 ≤ c.length) := by
      have hdisj2 : ∀ x ∈ P k2, x ∉ c2.flatten := fun x hxP hxF => by
        rcases (hfm2 x).mp hxF with hQ | hP0 | hP1
        · exact hPoffQ k2 x hxP hQ
        · exact hPdisj k2 0 hk20 x hxP hP0
        · exact hPdisj k2 k1 hk12.symm x hxP hP1
      have hcard2 : 3 ≤ (L k2 \ chainInternals Q c2).card := by
        have := card_sdiff_add_card_inter (L k2) (chainInternals Q c2)
        have hle : (L k2 ∩ chainInternals Q c2).card ≤ (chainInternals Q c2).card := card_le_card inter_subset_right
        omega
      by_cases hneed : q0 ∈ L k2 ∧ ¬ ∃ c ∈ c2, q0 ∈ c ∧ 2 ≤ c.length
      · obtain ⟨i2, j2, b2, hij2, hb2, hq0E, hb2E⟩ :=
          pick_with_singleton_q0 hcp2 (hLQ k2) hneed.1 hneed.2 (by omega)
        obtain ⟨c3, hcp3, hcl3, hfl3, hfm3, _, hns3⟩ :=
          do_merge_sym hcp2 (by omega) hij2 hk20 hneed.1 hb2 hq0E hb2E hdisj2
        exact ⟨c3, hcp3, by omega, by omega,
          fun x => by rw [hfm3, hfm2]; constructor <;> [rintro ((h | h | h) | h) <;> [exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inl h)); exact Or.inr (Or.inr (Or.inr h))]; rintro (h | h | h | h) <;> [exact Or.inl (Or.inl h); exact Or.inl (Or.inr (Or.inl h)); exact Or.inl (Or.inr (Or.inr h)); exact Or.inr h]],
          by obtain ⟨c, hc, hq0c, _, h2⟩ := hns3; exact ⟨c, hc, hq0c, h2⟩⟩
      · obtain ⟨i2, j2, a2, b2, hij2, ha2, hb2, ha2E, hb2E⟩ :=
          cliqueChainPartition_pick_two hcp2 (hLQ k2) hcard2
        obtain ⟨c3, hcp3, hcl3, hfl3, hfm3, hkeep3, _⟩ :=
          do_merge_sym hcp2 (by omega) hij2 hk20 ha2 hb2 ha2E hb2E hdisj2
        refine ⟨c3, hcp3, by omega, by omega,
          fun x => by rw [hfm3, hfm2]; constructor <;> [rintro ((h | h | h) | h) <;> [exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inl h)); exact Or.inr (Or.inr (Or.inr h))]; rintro (h | h | h | h) <;> [exact Or.inl (Or.inl h); exact Or.inl (Or.inr (Or.inl h)); exact Or.inl (Or.inr (Or.inr h)); exact Or.inr h]], ?_⟩
        rcases hq0_in with h0 | h1 | h2
        · exact hkeep3 q0 (hq0_ns2 (Or.inl h0))
        · exact hkeep3 q0 (hq0_ns2 (Or.inr h1))
        · push Not at hneed; exact hkeep3 q0 (hneed h2)
    obtain ⟨c3, hcp3, hcl3, hfl3, hfm3, hq0_ns3⟩ := h2_res
    obtain ⟨i3, j3, a3, b3, hij3, ha3, hb3, ha3E, hb3E⟩ :=
      cliqueChainPartition_pick_two_avoiding hcp3 (by omega) (hLQ k3) hLk3 hq0Q hq0N3 hq0_ns3
    obtain ⟨c4, hcp4, hcl4, hfl4, _, _, _⟩ :=
      do_merge_sym hcp3 (by omega) hij3 hk30 ha3 hb3 ha3E hb3E fun x hxP hxF => by
        rcases (hfm3 x).mp hxF with hQ | hP0 | hP1 | hP2
        · exact hPoffQ k3 x hxP hQ
        · exact hPdisj k3 0 hk30 x hxP hP0
        · exact hPdisj k3 k1 hk13.symm x hxP hP1
        · exact hPdisj k3 k2 hk23.symm x hxP hP2
    exact ⟨c4, hcp4, by omega, by omega⟩

/-! ### Restricted Bondy-Chvatal Closure Preserving Any Sub-Threshold Cap Graph -/

/-- Restricted Bondy-Chvatal closure on `U` (`Fintype.card U = n >= 3`) filling ONLY absent edges
    inside `Fsub ⊆ U`. Preserves `¬ (cycleGraph n ⊑ H)` AND stays `<= Gcap` for ANY supergraph
    `Gcap >= G0` whose absent edges inside `Fsub` all have degree sum `< n` in `Gcap`. -/
lemma exists_maximal_no_ham_cycle_in_sub {U : Type*} [Fintype U] [DecidableEq U]
    {n : ℕ} (hn : 3 ≤ n) (hcard : Fintype.card U = n) (Fsub : Finset U)
    (G0 : SimpleGraph U) (hno : ¬ (cycleGraph n ⊑ G0)) :
    ∃ H : SimpleGraph U,
      G0 ≤ H ∧ ¬ (cycleGraph n ⊑ H) ∧
      (∀ x y : U, x ∉ Fsub ∨ y ∉ Fsub → (H.Adj x y ↔ G0.Adj x y)) ∧
      (∀ u ∈ Fsub, ∀ v ∈ Fsub, u ≠ v → ¬ H.Adj u v → degIn H univ u + degIn H univ v ≤ n - 1) ∧
      (∀ Gcap : SimpleGraph U, G0 ≤ Gcap →
        (∀ u ∈ Fsub, ∀ v ∈ Fsub, u ≠ v → ¬ Gcap.Adj u v →
          degIn Gcap univ u + degIn Gcap univ v < n) →
        H ≤ Gcap) := by
  classical
  have hmain : ∀ k : ℕ, ∀ (G : SimpleGraph U),
      (Fsub.offDiag.filter fun p => ¬ G.Adj p.1 p.2).card = k → ¬ (cycleGraph n ⊑ G) →
      ∃ H : SimpleGraph U,
        G ≤ H ∧ ¬ (cycleGraph n ⊑ H) ∧
        (∀ x y : U, x ∉ Fsub ∨ y ∉ Fsub → (H.Adj x y ↔ G.Adj x y)) ∧
        (∀ u ∈ Fsub, ∀ v ∈ Fsub, u ≠ v → ¬ H.Adj u v → degIn H univ u + degIn H univ v ≤ n - 1) ∧
        (∀ Gcap : SimpleGraph U, G ≤ Gcap →
          (∀ u ∈ Fsub, ∀ v ∈ Fsub, u ≠ v → ¬ Gcap.Adj u v →
            degIn Gcap univ u + degIn Gcap univ v < n) →
          H ≤ Gcap) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro G hk hnoG
      by_cases hcl : ∀ u ∈ Fsub, ∀ v ∈ Fsub, u ≠ v → ¬ G.Adj u v → degIn G univ u + degIn G univ v ≤ n - 1
      · exact ⟨G, le_rfl, hnoG, fun _ _ _ => Iff.rfl, hcl, fun _ hle _ => hle⟩
      · push Not at hcl
        obtain ⟨u, huF, v, hvF, huv, hnadj, hsum⟩ := hcl
        let G1 := addEdge G u v huv
        have hG1le : G ≤ G1 := fun _ _ h => Or.inl h
        have hnoG1 : ¬ (cycleGraph n ⊑ G1) :=
          ordinary_add_edge_no_ham_cycle hn hcard hnoG huv hnadj (by omega)
        have hss : (Fsub.offDiag.filter fun p => ¬ G1.Adj p.1 p.2) ⊂
            (Fsub.offDiag.filter fun p => ¬ G.Adj p.1 p.2) := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨fun p hp => mem_filter.mpr
            ⟨(mem_filter.mp hp).1, fun h => (mem_filter.mp hp).2 (hG1le h)⟩, ?_⟩
          intro hEq
          have huv_in : (u, v) ∈ Fsub.offDiag.filter fun p => ¬ G.Adj p.1 p.2 :=
            mem_filter.mpr ⟨mem_offDiag.mpr ⟨huF, hvF, huv⟩, hnadj⟩
          rw [← hEq] at huv_in
          exact (mem_filter.mp huv_in).2 (Or.inr (Or.inl ⟨rfl, rfl⟩))
        have hk1 : (Fsub.offDiag.filter fun p => ¬ G1.Adj p.1 p.2).card < k := hk ▸ card_lt_card hss
        obtain ⟨H, hG1H, hnoH, houtH, hclH, hcapH⟩ := ih _ hk1 G1 rfl hnoG1
        refine ⟨H, hG1le.trans hG1H, hnoH, ?_, hclH, ?_⟩
        · intro x y hxy
          rw [houtH x y hxy]
          refine ⟨fun h => ?_, fun h => Or.inl h⟩
          rcases h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact h
          · rcases hxy with h' | h'; exact (h' huF).elim; exact (h' hvF).elim
          · rcases hxy with h' | h'; exact (h' hvF).elim; exact (h' huF).elim
        · intro Gcap hGcap hcap_deg
          have huv_cap : Gcap.Adj u v := by
            by_contra hn
            have h1 := degIn_mono_graph hGcap univ u
            have h2 := degIn_mono_graph hGcap univ v
            have hlt := hcap_deg u huF v hvF huv hn
            omega
          have hG1_cap : G1 ≤ Gcap := fun x y h => by
            rcases h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hGcap h
            · exact huv_cap
            · exact huv_cap.symm
          exact hcapH Gcap hG1_cap hcap_deg
  exact hmain _ G0 rfl hno

end GraphPrimitives

/-! ## Section 3: Deletion Remainders (`R = K_10`, `R = K_9`) and Longest-Cycle Exterior (Paper §8.3, §8.4) -/

section DeletionAndExterior

/-- Wrapper around `exists_ear_of_nonsingleton_comp` returning the interior simple path `P`
    (`2 <= P.length`, all vertices in `J`) and distinct port endpoints `p, q ∈ D`. -/
lemma exists_interior_ear_of_nonsingleton_comp [DecidableEq V] {G : SimpleGraph V}
    {S D J : Finset V} (h2c : IsTwoConnectedOn G S) (hDsub : D ⊆ S) (hD2 : 2 ≤ D.card)
    (hJ : J ∈ componentsIn G (S \ D)) (hJ2 : 2 ≤ J.card) :
    ∃ (p q : V), p ∈ D ∧ q ∈ D ∧ p ≠ q ∧
      ∃ (P : List V), IsSimplePath G P ∧ (∀ x ∈ P, x ∈ J) ∧ 2 ≤ P.length ∧
        ∃ hPne : P ≠ [], G.Adj p (P.head hPne) ∧ G.Adj (P.getLast hPne) q := by
  obtain ⟨E, hEne, hEsp, hE4, hEhd, hElast, hEhl, hEint⟩ :=
    exists_ear_of_nonsingleton_comp h2c hDsub hD2 hJ hJ2
  let P : List V := E.tail.dropLast
  have hPlen : P.length = E.length - 2 := by simp [P, List.length_dropLast, List.length_tail]; omega
  have hP2 : 2 ≤ P.length := by omega
  have hPne : P ≠ [] := by intro h; rw [h] at hPlen; simp at hPlen; omega
  have hPsp : IsSimplePath G P :=
    ⟨(hEsp.1.sublist (List.tail_sublist E)).sublist (List.dropLast_sublist _),
      (hEsp.2.suffix (List.tail_suffix E)).prefix (List.dropLast_prefix _)⟩
  have hPget : ∀ (k : ℕ) (hk : k < P.length), P[k]'hk = E[k + 1]'(by omega) := fun k hk => by
    dsimp only [P]
    rw [List.getElem_dropLast, List.getElem_tail]
  have hPmem : ∀ x ∈ P, x ∈ J := fun x hx => by
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
    rw [hPget k hk]
    exact hEint ⟨k + 1, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
  have hpP : G.Adj (E.head hEne) (P.head hPne) := by
    rw [List.head_eq_getElem hEne, List.head_eq_getElem hPne, hPget 0 (by omega)]
    exact List.isChain_iff_getElem.mp hEsp.2 0 (by omega)
  have hqP : G.Adj (P.getLast hPne) (E.getLast hEne) := by
    rw [List.getLast_eq_getElem hPne, List.getLast_eq_getElem hEne, hPget (P.length - 1) (by omega)]
    have hst := List.isChain_iff_getElem.mp hEsp.2 (E.length - 2) (by omega)
    convert hst using 2 <;> omega
  exact ⟨E.head hEne, E.getLast hEne, hEhd, hElast, hEhl, P, hPsp, hPmem, hP2, hPne, hpP, hqP⟩

/-- Insert a single ear `(p, q, P)` into a clique `Q ⊆ S` (`3 <= Q.card`) to produce a cycle of
    length `Q.card + P.length` in `S`. -/
lemma C12Rooted16_clique_insert_one_ear [DecidableEq V] {G : SimpleGraph V}
    {S Q : Finset V} (hQS : Q ⊆ S) (hQ3 : 3 ≤ Q.card)
    (hQcl : ∀ u ∈ Q, ∀ v ∈ Q, u ≠ v → G.Adj u v)
    {p q : V} (hp : p ∈ Q) (hq : q ∈ Q) (hpq : p ≠ q)
    {P : List V} (hPsp : IsSimplePath G P) (hPmem : ∀ x ∈ P, x ∈ S)
    (hPne : P ≠ []) (hPoffQ : ∀ x ∈ P, x ∉ Q)
    (hpP : G.Adj p (P.head hPne)) (hqP : G.Adj (P.getLast hPne) q) :
    HasCycleIn G S (Q.card + P.length) := by
  let a : Fin 1 → V := fun _ => p
  let b : Fin 1 → V := fun _ => q
  have hlf : IsLinearForestOn Q 1 a b := by
    refine ⟨fun _ => ⟨hp, hq, hpq⟩, fun i j hij => (hij (Subsingleton.elim i j)).elim,
      fun _ _ => (card_le_univ _).trans (by simp), fun L hL3 hC => ?_⟩
    obtain ⟨C, hinj, _, hCadj⟩ := hC
    have h01' : (pairGraph 1 a b).Adj (C ⟨0, by omega⟩) (C ⟨1, by omega⟩) := by
      convert hCadj ⟨0, by omega⟩ using 2 <;> exact Fin.ext (Nat.mod_eq_of_lt (by omega)).symm
    have h12' : (pairGraph 1 a b).Adj (C ⟨1, by omega⟩) (C ⟨2, by omega⟩) := by
      convert hCadj ⟨1, by omega⟩ using 2 <;> exact Fin.ext (Nat.mod_eq_of_lt (by omega)).symm
    obtain ⟨_, _, h1⟩ := h01'
    obtain ⟨_, _, h2⟩ := h12'
    have h02 : C ⟨0, by omega⟩ ≠ C ⟨2, by omega⟩ := fun h => by
      have := congrArg Fin.val (hinj h); dsimp only at this; omega
    dsimp only [a, b] at h1 h2
    rcases h1 with ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩ <;> rcases h2 with ⟨ha2, hb2⟩ | ⟨ha2, hb2⟩
    · exact hpq (ha2.trans hb1.symm)
    · exact h02 (ha1.symm.trans ha2)
    · exact h02 (hb1.symm.trans hb2)
    · exact hpq (ha1.trans hb2.symm)
  obtain ⟨chains, hcp, _, hfl⟩ := linearForest_to_cliqueChainPartition hQS (by omega) hlf
    (P := fun _ => P)
    (fun _ => hPsp) (fun _ => hPmem) (fun _ => hPne) (fun _ => hPoffQ)
    (fun i j hij => (hij (Subsingleton.elim i j)).elim) (fun _ => hpP) (fun _ => hqP)
  have hlen : chains.flatten.length = Q.card + P.length := by
    have huniv : (univ : Finset (Fin 1)) = {0} := by ext x; fin_cases x; simp
    rw [hfl, huniv, sum_singleton]
  obtain ⟨C, h1, h2, h3, _⟩ := cliqueChainPartition_to_cycle hQcl hcp (by omega)
  exact hlen ▸ (⟨C, h1, h2, h3⟩ : HasCycleIn G S chains.flatten.length)

/-- Insert two internally disjoint ears `(p1, q1, P1)` and `(p2, q2, P2)` with different unordered
    end pairs into a clique `Q ⊆ S` (`4 <= Q.card`) to produce a cycle of length
    `Q.card + P1.length + P2.length` in `S`. -/
lemma C12Rooted16_clique_insert_two_ears [DecidableEq V] {G : SimpleGraph V}
    {S Q : Finset V} (hQS : Q ⊆ S) (hQ4 : 4 ≤ Q.card)
    (hQcl : ∀ u ∈ Q, ∀ v ∈ Q, u ≠ v → G.Adj u v)
    {p1 q1 p2 q2 : V} (hp1 : p1 ∈ Q) (hq1 : q1 ∈ Q) (hpq1 : p1 ≠ q1)
    (hp2 : p2 ∈ Q) (hq2 : q2 ∈ Q) (hpq2 : p2 ≠ q2)
    (hdiff : ({p1, q1} : Finset V) ≠ {p2, q2})
    {P1 P2 : List V} (h1sp : IsSimplePath G P1) (h2sp : IsSimplePath G P2)
    (h1mem : ∀ x ∈ P1, x ∈ S) (h2mem : ∀ x ∈ P2, x ∈ S)
    (h1ne : P1 ≠ []) (h2ne : P2 ≠ [])
    (h1offQ : ∀ x ∈ P1, x ∉ Q) (h2offQ : ∀ x ∈ P2, x ∉ Q)
    (hdisj : ∀ x ∈ P1, x ∉ P2)
    (hp1P : G.Adj p1 (P1.head h1ne)) (hq1P : G.Adj (P1.getLast h1ne) q1)
    (hp2P : G.Adj p2 (P2.head h2ne)) (hq2P : G.Adj (P2.getLast h2ne) q2) :
    HasCycleIn G S (Q.card + P1.length + P2.length) := by
  let a : Fin 2 → V := fun i => if i.val = 0 then p1 else p2
  let b : Fin 2 → V := fun i => if i.val = 0 then q1 else q2
  let Pvec : Fin 2 → List V := fun i => if i.val = 0 then P1 else P2
  have hlf : IsLinearForestOn Q 2 a b := by
    refine ⟨fun i => by fin_cases i <;> simp [a, b, hp1, hq1, hpq1, hp2, hq2, hpq2],
      fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all [a, b, hdiff.symm],
      fun _ _ => (card_le_univ _).trans (by simp), fun L hL3 hC => ?_⟩
    obtain ⟨C, hinj, _, hCadj⟩ := hC
    have hedge_idx : ∀ u v, (pairGraph 2 a b).Adj u v →
        ∃ i : Fin 2, ({u, v} : Finset V) = {a i, b i} := by
      rintro u v ⟨_, i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact ⟨i, rfl⟩
      · exact ⟨i, pair_comm _ _⟩
    have he01 : (pairGraph 2 a b).Adj (C ⟨0, by omega⟩) (C ⟨1, by omega⟩) := by
      convert hCadj ⟨0, by omega⟩ using 2 <;> exact Fin.ext (Nat.mod_eq_of_lt (by omega)).symm
    have he12 : (pairGraph 2 a b).Adj (C ⟨1, by omega⟩) (C ⟨2, by omega⟩) := by
      convert hCadj ⟨1, by omega⟩ using 2 <;> exact Fin.ext (Nat.mod_eq_of_lt (by omega)).symm
    have heL0 : (pairGraph 2 a b).Adj (C ⟨L - 1, by omega⟩) (C ⟨0, by omega⟩) := by
      convert hCadj ⟨L - 1, by omega⟩ using 2 <;>
        (apply Fin.ext; dsimp only; rw [show L - 1 + 1 = L by omega, Nat.mod_self])
    obtain ⟨i1, hi1⟩ := hedge_idx _ _ he01
    obtain ⟨i2, hi2⟩ := hedge_idx _ _ he12
    obtain ⟨i3, hi3⟩ := hedge_idx _ _ heL0
    have hcne : ∀ x y : Fin L, x.val ≠ y.val → C x ≠ C y := fun x y hxy hEq =>
      hxy (congrArg Fin.val (hinj hEq))
    have h01_ne_12 : ({C ⟨0, by omega⟩, C ⟨1, by omega⟩} : Finset V) ≠ {C ⟨1, by omega⟩, C ⟨2, by omega⟩} := by
      intro hEq
      have h0 : C ⟨0, by omega⟩ ∈ ({C ⟨1, by omega⟩, C ⟨2, by omega⟩} : Finset V) :=
        hEq ▸ mem_insert_self _ _
      rcases mem_insert.mp h0 with h | h
      · exact hcne ⟨0, by omega⟩ ⟨1, by omega⟩ (by dsimp only; omega) h
      · exact hcne ⟨0, by omega⟩ ⟨2, by omega⟩ (by dsimp only; omega) (mem_singleton.mp h)
    have h01_ne_L0 : ({C ⟨0, by omega⟩, C ⟨1, by omega⟩} : Finset V) ≠ {C ⟨L - 1, by omega⟩, C ⟨0, by omega⟩} := by
      intro hEq
      have h1 : C ⟨1, by omega⟩ ∈ ({C ⟨L - 1, by omega⟩, C ⟨0, by omega⟩} : Finset V) :=
        hEq ▸ mem_insert_of_mem (mem_singleton_self _)
      rcases mem_insert.mp h1 with h | h
      · exact hcne ⟨1, by omega⟩ ⟨L - 1, by omega⟩ (by dsimp only; omega) h
      · exact hcne ⟨1, by omega⟩ ⟨0, by omega⟩ (by dsimp only; omega) (mem_singleton.mp h)
    have h12_ne_L0 : ({C ⟨1, by omega⟩, C ⟨2, by omega⟩} : Finset V) ≠ {C ⟨L - 1, by omega⟩, C ⟨0, by omega⟩} := by
      intro hEq
      have h0 : C ⟨0, by omega⟩ ∈ ({C ⟨1, by omega⟩, C ⟨2, by omega⟩} : Finset V) :=
        hEq.symm ▸ mem_insert_of_mem (mem_singleton_self _)
      rcases mem_insert.mp h0 with h | h
      · exact hcne ⟨0, by omega⟩ ⟨1, by omega⟩ (by dsimp only; omega) h
      · exact hcne ⟨0, by omega⟩ ⟨2, by omega⟩ (by dsimp only; omega) (mem_singleton.mp h)
    fin_cases i1 <;> fin_cases i2 <;> fin_cases i3
    · exact h01_ne_12 (hi1.trans hi2.symm)
    · exact h01_ne_12 (hi1.trans hi2.symm)
    · exact h01_ne_L0 (hi1.trans hi3.symm)
    · exact h12_ne_L0 (hi2.trans hi3.symm)
    · exact h12_ne_L0 (hi2.trans hi3.symm)
    · exact h01_ne_L0 (hi1.trans hi3.symm)
    · exact h01_ne_12 (hi1.trans hi2.symm)
    · exact h01_ne_12 (hi1.trans hi2.symm)
  obtain ⟨chains, hcp, _, hfl⟩ := linearForest_to_cliqueChainPartition hQS (by omega) hlf
    (P := Pvec)
    (fun i => by fin_cases i; exact h1sp; exact h2sp)
    (fun i => by fin_cases i; exact h1mem; exact h2mem)
    (fun i => by fin_cases i; exact h1ne; exact h2ne)
    (fun i => by fin_cases i; exact h1offQ; exact h2offQ)
    (fun i j hij x hxi hxj => by
      fin_cases i <;> fin_cases j
      · exact hij rfl
      · exact hdisj x hxi hxj
      · exact hdisj x hxj hxi
      · exact hij rfl)
    (fun i => by fin_cases i; exact hp1P; exact hp2P)
    (fun i => by fin_cases i; exact hq1P; exact hq2P)
  have hlen : chains.flatten.length = Q.card + P1.length + P2.length := by
    have huniv : (univ : Finset (Fin 2)) = {0, 1} := by ext x; fin_cases x <;> simp
    rw [hfl, huniv, sum_pair (by decide)]; simp [Pvec, Nat.add_assoc]
  obtain ⟨C, h1, h2, h3, _⟩ := cliqueChainPartition_to_cycle hQcl hcp (by omega)
  exact hlen ▸ (⟨C, h1, h2, h3⟩ : HasCycleIn G S chains.flatten.length)

/-- Split a cycle `C : Fin c -> V` (`3 <= c`) at two distinct indices `i1 ≠ i2` into two internally
    disjoint `C i1 - C i2` simple paths `P1, P2` with vertex-lengths `cycFwd c i1 i2 + 1` and
    `c - cycFwd c i1 i2 + 1`. -/
lemma cycle_to_two_pq_arcs [DecidableEq V] {G : SimpleGraph V} {S : Finset V}
    {c : ℕ} (hc3 : 3 ≤ c) {C : Fin c → V}
    (hinj : Function.Injective C) (hCmem : ∀ i, C i ∈ S)
    (hCadj : ∀ i : Fin c, G.Adj (C i) (C ⟨(i.val + 1) % c, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩))
    {i1 i2 : Fin c} (h12 : i1 ≠ i2) :
    let d := cycFwd c i1 i2
    ∃ (P1 P2 : List V) (h1ne : P1 ≠ []) (h2ne : P2 ≠ []),
      IsSimplePath G P1 ∧ IsSimplePath G P2 ∧
      (∀ x ∈ P1, x ∈ univ.image C) ∧ (∀ x ∈ P2, x ∈ univ.image C) ∧
      (∀ x ∈ P1, x ∈ S) ∧ (∀ x ∈ P2, x ∈ S) ∧
      P1.length = d + 1 ∧ P2.length = c - d + 1 ∧
      P1.head h1ne = C i1 ∧ P1.getLast h1ne = C i2 ∧
      P2.head h2ne = C i1 ∧ P2.getLast h2ne = C i2 ∧
      (∀ (a : Fin P1.length) (b : Fin P2.length),
        0 < a.val → a.val + 1 < P1.length → 0 < b.val → b.val + 1 < P2.length → P1[a] ≠ P2[b]) := by
  intro d
  obtain ⟨hdp, hdlt⟩ := cycFwd_pos_and_lt h12
  obtain ⟨hinj', hC'mem, hC'adj⟩ := HasCycleIn.rotate (by omega) hinj hCmem hCadj i1.val
  let C' : Fin c → V := fun k => C ⟨(k.val + i1.val) % c, Nat.mod_lt _ (by omega)⟩
  have hC'0 : C' ⟨0, by omega⟩ = C i1 := by
    dsimp only [C']; congr 1; apply Fin.ext; dsimp only; rw [Nat.zero_add, Nat.mod_eq_of_lt i1.isLt]
  have hC'd : C' ⟨d, hdlt⟩ = C i2 := by
    dsimp only [C']; congr 1; apply Fin.ext; dsimp only [d]
    have hi1 := i1.isLt; have hi2 := i2.isLt
    by_cases hle : i1.val ≤ i2.val
    · rw [cycFwd_eq_sub_of_le hle, show i2.val - i1.val + i1.val = i2.val by omega, Nat.mod_eq_of_lt hi2]
    · rw [cycFwd_eq_of_gt (by omega), show i2.val + c - i1.val + i1.val = i2.val + c by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hi2]
  let P1 : List V := (List.range (d + 1)).map fun k => C' ⟨k % c, Nat.mod_lt _ (by omega)⟩
  let P2 : List V := (List.range (c - d + 1)).map fun k => C' ⟨(c - k) % c, Nat.mod_lt _ (by omega)⟩
  have h1len : P1.length = d + 1 := by simp [P1]
  have h2len : P2.length = c - d + 1 := by simp [P2]
  have h1ne : P1 ≠ [] := by intro h; rw [h] at h1len; simp at h1len
  have h2ne : P2 ≠ [] := by intro h; rw [h] at h2len; simp at h2len
  have h1get : ∀ (k : ℕ) (hk : k < P1.length), P1[k]'hk = C' ⟨k, by rw [h1len] at hk; omega⟩ := fun k hk => by
    have hk' : k < d + 1 := h1len ▸ hk
    dsimp only [P1]; rw [List.getElem_map, List.getElem_range]
    congr 1; apply Fin.ext; exact Nat.mod_eq_of_lt (by omega)
  have h2get : ∀ (k : ℕ) (hk : k < P2.length),
      P2[k]'hk = C' ⟨(c - k) % c, Nat.mod_lt _ (by omega)⟩ := fun k hk => by
    dsimp only [P2]; rw [List.getElem_map, List.getElem_range]
  have h1sp : IsSimplePath G P1 := by
    refine ⟨List.nodup_iff_injective_getElem.mpr fun a b hEq => ?_,
      List.isChain_iff_getElem.mpr fun k hk => ?_⟩
    · dsimp only at hEq; rw [h1get a.val a.isLt, h1get b.val b.isLt] at hEq
      have := congrArg Fin.val (hinj' hEq); dsimp only at this; exact Fin.ext this
    · rw [h1get k (by omega), h1get (k + 1) hk]
      have hk' : k + 1 < d + 1 := h1len ▸ hk
      have hst := hC'adj ⟨k, by omega⟩
      convert hst using 2 <;> (apply Fin.ext; dsimp only; exact (Nat.mod_eq_of_lt (by omega)).symm)
  have h2sp : IsSimplePath G P2 := by
    refine ⟨List.nodup_iff_injective_getElem.mpr fun a b hEq => ?_,
      List.isChain_iff_getElem.mpr fun k hk => ?_⟩
    · dsimp only at hEq; rw [h2get a.val a.isLt, h2get b.val b.isLt] at hEq
      have ha : a.val < c - d + 1 := h2len ▸ a.isLt
      have hb : b.val < c - d + 1 := h2len ▸ b.isLt
      have hmod := congrArg Fin.val (hinj' hEq); dsimp only at hmod
      apply Fin.ext
      by_cases ha0 : a.val = 0 <;> by_cases hb0 : b.val = 0
      · omega
      · rw [ha0, Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hmod; omega
      · rw [hb0, Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hmod; omega
      · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod; omega
    · rw [h2get k (by omega), h2get (k + 1) hk]
      have hk' : k + 1 < c - d + 1 := h2len ▸ hk
      have hst := (hC'adj ⟨c - (k + 1), by omega⟩).symm
      have h1 : (c - (k + 1)) % c = c - (k + 1) := Nat.mod_eq_of_lt (by omega)
      have h2 : ((c - (k + 1)) + 1) % c = (c - k) % c := by
        rw [show c - (k + 1) + 1 = c - k by omega]
      convert hst using 2
      · apply Fin.ext; exact h2.symm
      · apply Fin.ext; exact h1
  refine ⟨P1, P2, h1ne, h2ne, h1sp, h2sp, ?_, ?_, ?_, ?_, h1len, h2len, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx; obtain ⟨k, _, rfl⟩ := List.mem_map.mp hx; exact mem_image_of_mem C (mem_univ _)
  · intro x hx; obtain ⟨k, _, rfl⟩ := List.mem_map.mp hx; exact mem_image_of_mem C (mem_univ _)
  · intro x hx; obtain ⟨k, _, rfl⟩ := List.mem_map.mp hx; exact hC'mem _
  · intro x hx; obtain ⟨k, _, rfl⟩ := List.mem_map.mp hx; exact hC'mem _
  · rw [List.head_eq_getElem, h1get 0 (by omega)]; exact hC'0
  · rw [List.getLast_eq_getElem, h1get (P1.length - 1) (by omega)]
    have : (⟨P1.length - 1, by omega⟩ : Fin c) = ⟨d, hdlt⟩ := Fin.ext (by dsimp only; omega)
    rw [this, hC'd]
  · rw [List.head_eq_getElem, h2get 0 (by omega)]
    have : (⟨(c - 0) % c, Nat.mod_lt _ (by omega)⟩ : Fin c) = ⟨0, by omega⟩ := Fin.ext (by simp)
    rw [this, hC'0]
  · rw [List.getLast_eq_getElem, h2get (P2.length - 1) (by omega)]
    have hsub : c - (P2.length - 1) = d := by rw [h2len]; omega
    have : (⟨(c - (P2.length - 1)) % c, Nat.mod_lt _ (by omega)⟩ : Fin c) = ⟨d, hdlt⟩ :=
      Fin.ext (by dsimp only; rw [hsub, Nat.mod_eq_of_lt hdlt])
    rw [this, hC'd]
  · intro a b ha0 hal hb0 hbl hEq
    change P1[a.val]'a.isLt = P2[b.val]'b.isLt at hEq
    rw [h1get a.val a.isLt, h2get b.val b.isLt] at hEq
    have hmod := congrArg Fin.val (hinj' hEq); dsimp only at hmod
    have ha : a.val < d := by have : a.val + 1 < d + 1 := h1len ▸ hal; omega
    have hb : b.val < c - d := by have : b.val + 1 < c - d + 1 := h2len ▸ hbl; omega
    rw [Nat.mod_eq_of_lt (by omega)] at hmod; omega

/-- Helper: given a clean crossing `R` between the interiors of `PA` and `PB` avoiding `PC`,
    combine `PA, PB, R` via `two_pq_arcs_link_long_path` into a simple `p-q` path `Q` internally
    disjoint from `PC` (`A[x] ∈ Q`, `B[y] ∈ Q`, `PA.length + PB.length <= 2 * (Q.length - 1)`). -/
lemma clean_crossing_to_third_avoiding_pq [DecidableEq V] {G : SimpleGraph V} {S : Finset V}
    {p q : V} {PA PB PC : List V}
    (hAsp : IsSimplePath G PA) (hBsp : IsSimplePath G PB)
    (hA3 : 3 ≤ PA.length) (hB3 : 3 ≤ PB.length)
    (hAne : PA ≠ []) (hBne : PB ≠ []) (_hCne : PC ≠ [])
    (hAhd : PA.head hAne = p) (hAlast : PA.getLast hAne = q)
    (hBhd : PB.head hBne = p) (hBlast : PB.getLast hBne = q)
    (hAmem : ∀ x ∈ PA, x ∈ S) (hBmem : ∀ x ∈ PB, x ∈ S)
    (hAB : ∀ (i : Fin PA.length) (j : Fin PB.length),
      0 < i.val → i.val + 1 < PA.length → 0 < j.val → j.val + 1 < PB.length → PA[i] ≠ PB[j])
    (hAC : ∀ (i : Fin PA.length) (j : Fin PC.length),
      0 < i.val → i.val + 1 < PA.length → 0 < j.val → j.val + 1 < PC.length → PA[i] ≠ PC[j])
    (hBC : ∀ (i : Fin PB.length) (j : Fin PC.length),
      0 < i.val → i.val + 1 < PB.length → 0 < j.val → j.val + 1 < PC.length → PB[i] ≠ PC[j])
    {R : List V} (hRne : R ≠ []) (hRsp : IsSimplePath G R)
    (hRmem : ∀ x ∈ R, x ∈ S \ {p, q}) (hR2 : 2 ≤ R.length)
    (hRint : ∀ k : Fin R.length, 0 < k.val → k.val + 1 < R.length → R[k] ∉ PA ∧ R[k] ∉ PB ∧ R[k] ∉ PC)
    (hRhd : R.head hRne ∈ PA.toFinset \ {p, q})
    (hRlast : R.getLast hRne ∈ PB.toFinset \ {p, q}) :
    ∃ (Q : List V) (hQne : Q ≠ []),
      IsSimplePath G Q ∧ (∀ v ∈ Q, v ∈ S) ∧
      Q.head hQne = p ∧ Q.getLast hQne = q ∧
      PA.length + PB.length ≤ 2 * (Q.length - 1) ∧
      (∃ xa : Fin PA.length, 0 < xa.val ∧ xa.val + 1 < PA.length ∧ PA[xa] ∈ Q) ∧
      (∃ yb : Fin PB.length, 0 < yb.val ∧ yb.val + 1 < PB.length ∧ PB[yb] ∈ Q) ∧
      (∀ (i : Fin Q.length) (j : Fin PC.length),
        0 < i.val → i.val + 1 < Q.length → 0 < j.val → j.val + 1 < PC.length → Q[i] ≠ PC[j]) := by
  have hmem_idx : ∀ (P : List V) (hPne : P ≠ []) (_ : P.head hPne = p) (_ : P.getLast hPne = q)
      (v : V), v ∈ P.toFinset \ {p, q} → ∃ i : Fin P.length, 0 < i.val ∧ i.val + 1 < P.length ∧ P[i] = v := by
    intro P hPne hPhd hPlast v hv
    obtain ⟨hvP, hvNPQ⟩ := mem_sdiff.mp hv
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hvP)
    refine ⟨⟨i, hi⟩, ?_, ?_, rfl⟩
    · dsimp only; by_contra h0; have : i = 0 := by omega
      subst this; rw [← List.head_eq_getElem hPne, hPhd] at hvNPQ; exact hvNPQ (mem_insert_self _ _)
    · dsimp only; by_contra hl; have : i = P.length - 1 := by omega
      subst this; rw [← List.getLast_eq_getElem hPne, hPlast] at hvNPQ
      exact hvNPQ (mem_insert_of_mem (mem_singleton_self _))
  obtain ⟨ix, hix0, hixl, hix_eq⟩ := hmem_idx PA hAne hAhd hAlast _ hRhd
  obtain ⟨iy, hiy0, hiyl, hiy_eq⟩ := hmem_idx PB hBne hBhd hBlast _ hRlast
  obtain ⟨Q, hQne, hQsp, hQmem, hQhd, hQlast, hQx, hQy, hQlen, _⟩ :=
    two_pq_arcs_link_long_path hAsp hBsp hRsp hA3 hB3 hR2 hAne hBne hRne
      hAhd hAlast hBhd hBlast hAB hix0 hixl hiy0 hiyl hix_eq.symm hiy_eq.symm
      (fun k hk0 hkl => (hRint k hk0 hkl).1) (fun k hk0 hkl => (hRint k hk0 hkl).2.1)
  have hQmemS : ∀ v ∈ Q, v ∈ S := fun v hv => by
    rcases hQmem v hv with hA | hB | hR
    · exact hAmem v hA
    · exact hBmem v hB
    · exact (mem_sdiff.mp (hRmem v hR)).1
  have hQC : ∀ (i : Fin Q.length) (j : Fin PC.length),
      0 < i.val → i.val + 1 < Q.length → 0 < j.val → j.val + 1 < PC.length → Q[i] ≠ PC[j] := by
    intro i j hi0 hil hj0 hjl hEq
    have hQv_ne_pq : Q[i] ≠ p ∧ Q[i] ≠ q := by
      constructor <;> intro h
      · have h0 : Q[0]'(by omega) = Q[i] := by rw [← List.head_eq_getElem hQne, hQhd, h]
        have := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hQsp.1) (a₁ := ⟨0, by omega⟩) (a₂ := i) h0)
        dsimp only at this; omega
      · have hl : Q[Q.length - 1]'(by omega) = Q[i] := by rw [← List.getLast_eq_getElem hQne, hQlast, h]
        have := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hQsp.1) (a₁ := ⟨Q.length - 1, by omega⟩) (a₂ := i) hl)
        dsimp only at this; omega
    rcases hQmem Q[i] (List.getElem_mem i.isLt) with hA | hB | hR
    · obtain ⟨ia, hia, hia_eq⟩ := List.getElem_of_mem hA
      have hia0 : 0 < ia := by
        by_contra h0; have : ia = 0 := by omega
        have hpa : PA[ia]'hia = p := by
          have : PA[ia]'hia = PA[0]'(by omega) := by congr 1
          rw [this, ← List.head_eq_getElem hAne, hAhd]
        exact hQv_ne_pq.1 (hia_eq.symm.trans hpa)
      have hial : ia + 1 < PA.length := by
        by_contra hl; have : ia = PA.length - 1 := by omega
        have hqa : PA[ia]'hia = q := by
          have : PA[ia]'hia = PA[PA.length - 1]'(by omega) := by congr 1
          rw [this, ← List.getLast_eq_getElem hAne, hAlast]
        exact hQv_ne_pq.2 (hia_eq.symm.trans hqa)
      exact hAC ⟨ia, hia⟩ j hia0 hial hj0 hjl (hia_eq.trans hEq)
    · obtain ⟨ib, hib, hib_eq⟩ := List.getElem_of_mem hB
      have hib0 : 0 < ib := by
        by_contra h0; have : ib = 0 := by omega
        have hpb : PB[ib]'hib = p := by
          have : PB[ib]'hib = PB[0]'(by omega) := by congr 1
          rw [this, ← List.head_eq_getElem hBne, hBhd]
        exact hQv_ne_pq.1 (hib_eq.symm.trans hpb)
      have hibl : ib + 1 < PB.length := by
        by_contra hl; have : ib = PB.length - 1 := by omega
        have hqb : PB[ib]'hib = q := by
          have : PB[ib]'hib = PB[PB.length - 1]'(by omega) := by congr 1
          rw [this, ← List.getLast_eq_getElem hBne, hBlast]
        exact hQv_ne_pq.2 (hib_eq.symm.trans hqb)
      exact hBC ⟨ib, hib⟩ j hib0 hibl hj0 hjl (hib_eq.trans hEq)
    · obtain ⟨ir, hir, hir_eq⟩ := List.getElem_of_mem hR
      by_cases hir0 : ir = 0
      · have : R[ir]'hir = PA[ix] := by
          have : R[ir]'hir = R[0]'(by omega) := by congr 1
          rw [this, ← List.head_eq_getElem hRne, hix_eq]
        exact hAC ix j hix0 hixl hj0 hjl (this.symm.trans (hir_eq.trans hEq))
      · by_cases hirl : ir + 1 = R.length
        · have : R[ir]'hir = PB[iy] := by
            have : R[ir]'hir = R[R.length - 1]'(by omega) := by congr 1; omega
            rw [this, ← List.getLast_eq_getElem hRne, hiy_eq]
          exact hBC iy j hiy0 hiyl hj0 hjl (this.symm.trans (hir_eq.trans hEq))
        · exact (hRint ⟨ir, hir⟩ (by dsimp only; omega) (by dsimp only; omega)).2.2
            (hir_eq ▸ hEq ▸ List.getElem_mem j.isLt)
  exact ⟨Q, hQne, hQsp, hQmemS, hQhd, hQlast, hQlen, ⟨ix, hix0, hixl, hQx⟩, ⟨iy, hiy0, hiyl, hQy⟩, hQC⟩

/-- Three pairwise internally disjoint `p-q` paths `P1, P2, P3` in `S` (each of vertex-length `>= 5`)
    with no clean crossing `R` between any two interiors yield `RootedOutcome16 G S r` via
    `outcome_of_two_ports_three_comps`. -/
lemma outcome_of_three_pq_no_crossing [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} (hS : S.card = 16) {p q : V} (hpS : p ∈ S) (hqS : q ∈ S) (hpq : p ≠ q)
    {P1 P2 P3 : List V} (h1sp : IsSimplePath G P1) (h2sp : IsSimplePath G P2) (h3sp : IsSimplePath G P3)
    (h1mem : ∀ x ∈ P1, x ∈ S) (h2mem : ∀ x ∈ P2, x ∈ S) (h3mem : ∀ x ∈ P3, x ∈ S)
    (h15 : 5 ≤ P1.length) (h25 : 5 ≤ P2.length) (h35 : 5 ≤ P3.length)
    (h1ne : P1 ≠ []) (h2ne : P2 ≠ []) (h3ne : P3 ≠ [])
    (h1hd : P1.head h1ne = p) (h1last : P1.getLast h1ne = q)
    (h2hd : P2.head h2ne = p) (h2last : P2.getLast h2ne = q)
    (h3hd : P3.head h3ne = p) (h3last : P3.getLast h3ne = q)
    (h12 : ∀ (i : Fin P1.length) (j : Fin P2.length),
      0 < i.val → i.val + 1 < P1.length → 0 < j.val → j.val + 1 < P2.length → P1[i] ≠ P2[j])
    (h13 : ∀ (i : Fin P1.length) (j : Fin P3.length),
      0 < i.val → i.val + 1 < P1.length → 0 < j.val → j.val + 1 < P3.length → P1[i] ≠ P3[j])
    (h23 : ∀ (i : Fin P2.length) (j : Fin P3.length),
      0 < i.val → i.val + 1 < P2.length → 0 < j.val → j.val + 1 < P3.length → P2[i] ≠ P3[j])
    (hno_cross : ∀ (R : List V) (hRne : R ≠ []),
      IsSimplePath G R → (∀ x ∈ R, x ∈ S \ {p, q}) → 2 ≤ R.length →
      (∀ k : Fin R.length, 0 < k.val → k.val + 1 < R.length → R[k] ∉ P1 ∧ R[k] ∉ P2 ∧ R[k] ∉ P3) →
      ¬ ((R.head hRne ∈ P1.toFinset \ {p, q} ∧ R.getLast hRne ∈ P2.toFinset \ {p, q}) ∨
         (R.head hRne ∈ P1.toFinset \ {p, q} ∧ R.getLast hRne ∈ P3.toFinset \ {p, q}) ∨
         (R.head hRne ∈ P2.toFinset \ {p, q} ∧ R.getLast hRne ∈ P3.toFinset \ {p, q}))) :
    ∀ r ∈ S, RootedOutcome16 G S r := by
  intro r hr
  let I1 := P1.toFinset \ {p, q}
  let I2 := P2.toFinset \ {p, q}
  let I3 := P3.toFinset \ {p, q}
  have hmem_idx : ∀ (P : List V) (hPne : P ≠ []) (_ : P.head hPne = p) (_ : P.getLast hPne = q)
      (v : V), v ∈ P.toFinset \ {p, q} → ∃ i : Fin P.length, 0 < i.val ∧ i.val + 1 < P.length ∧ P[i] = v := by
    intro P hPne hPhd hPlast v hv
    obtain ⟨hvP, hvNPQ⟩ := mem_sdiff.mp hv
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hvP)
    refine ⟨⟨i, hi⟩, ?_, ?_, rfl⟩
    · dsimp only; by_contra h0; have : i = 0 := by omega
      subst this; rw [← List.head_eq_getElem hPne, hPhd] at hvNPQ; exact hvNPQ (mem_insert_self _ _)
    · dsimp only; by_contra hl; have : i = P.length - 1 := by omega
      subst this; rw [← List.getLast_eq_getElem hPne, hPlast] at hvNPQ
      exact hvNPQ (mem_insert_of_mem (mem_singleton_self _))
  have hI_card : ∀ (P : List V) (hPsp : IsSimplePath G P) (hPne : P ≠ [])
      (_ : P.head hPne = p) (_ : P.getLast hPne = q),
      (P.toFinset \ {p, q}).card = P.length - 2 := fun P hPsp hPne hPhd hPlast => by
    have hsub : ({p, q} : Finset V) ⊆ P.toFinset := fun z hz => List.mem_toFinset.mpr (by
      rcases mem_insert.mp hz with rfl | hz'
      · exact hPhd ▸ List.head_mem hPne
      · exact (mem_singleton.mp hz') ▸ (hPlast ▸ List.getLast_mem hPne))
    have h1 := card_sdiff_add_card_eq_card hsub
    rw [card_pair hpq, List.toFinset_card_of_nodup hPsp.1] at h1; omega
  have hI1c : 3 ≤ I1.card := by rw [hI_card P1 h1sp h1ne h1hd h1last]; omega
  have hI2c : 3 ≤ I2.card := by rw [hI_card P2 h2sp h2ne h2hd h2last]; omega
  have hI3c : 3 ≤ I3.card := by rw [hI_card P3 h3sp h3ne h3hd h3last]; omega
  have hI_sub : ∀ (P : List V) (_ : ∀ x ∈ P, x ∈ S), P.toFinset \ {p, q} ⊆ S \ {p, q} :=
    fun P hP x hx => mem_sdiff.mpr ⟨hP x (List.mem_toFinset.mp (mem_sdiff.mp hx).1), (mem_sdiff.mp hx).2⟩
  have hI_conn_sub : ∀ (P : List V) (hPsp : IsSimplePath G P) (hPmem : ∀ x ∈ P, x ∈ S)
      (hPne : P ≠ []) (hPhd : P.head hPne = p) (hPlast : P.getLast hPne = q)
      (v : V), v ∈ P.toFinset \ {p, q} → P.toFinset \ {p, q} ⊆ compIn G (S \ {p, q}) v := by
    intro P hPsp hPmem hPne hPhd hPlast v hv u hu
    obtain ⟨iv, hiv0, hivl, hiv_eq⟩ := hmem_idx P hPne hPhd hPlast v hv
    obtain ⟨iu, hiu0, hiul, hiu_eq⟩ := hmem_idx P hPne hPhd hPlast u hu
    have hsub_seg : ∀ (a b : Fin P.length), 0 < a.val → a.val ≤ b.val → b.val + 1 < P.length →
        reachableIn G (S \ {p, q}) P[a] P[b] := by
      intro a b ha0 hab hbl
      let seg := (P.drop a.val).take (b.val - a.val + 1)
      have hseglen : seg.length = b.val - a.val + 1 := by
        dsimp only [seg]; rw [List.length_take, List.length_drop]; omega
      have hsegne : seg ≠ [] := by intro h; rw [h] at hseglen; simp at hseglen
      refine ⟨seg, ⟨(hPsp.1.sublist (List.drop_sublist _ _)).sublist (List.take_sublist _ _),
        (hPsp.2.suffix (List.drop_suffix _ _)).prefix (List.take_prefix _ _)⟩, ?_, hsegne, ?_, ?_⟩
      · intro x hx
        obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hx
        have hk' : k < b.val - a.val + 1 := hseglen ▸ hk
        dsimp only [seg] at hget; rw [List.getElem_take, List.getElem_drop] at hget
        have idx_lt : a.val + k < P.length := by omega
        refine mem_sdiff.mpr ⟨hPmem x (hget ▸ List.getElem_mem idx_lt), ?_⟩
        intro hxpq
        rcases mem_insert.mp hxpq with rfl | hq'
        · have h0 : P[0]'(by omega) = P[a.val + k]'idx_lt := by rw [← List.head_eq_getElem hPne, hPhd, ← hget]
          have := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hPsp.1) (a₁ := ⟨0, by omega⟩) (a₂ := ⟨a.val + k, idx_lt⟩) h0)
          dsimp only at this; omega
        · rw [mem_singleton.mp hq'] at hget
          have hl : P[P.length - 1]'(by omega) = P[a.val + k]'idx_lt := by
            rw [← List.getLast_eq_getElem hPne, hPlast, ← hget]
          have := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hPsp.1) (a₁ := ⟨P.length - 1, by omega⟩) (a₂ := ⟨a.val + k, idx_lt⟩) hl)
          dsimp only at this; omega
      · rw [List.head_eq_getElem]; dsimp only [seg]
        rw [List.getElem_take, List.getElem_drop]; congr 1
      · rw [List.getLast_eq_getElem]; dsimp only [seg]
        rw [List.getElem_take, List.getElem_drop]; congr 1; rw [hseglen]; omega
    refine mem_filter.mpr ⟨hI_sub P hPmem hu, ?_⟩
    rw [← hiv_eq, ← hiu_eq]
    by_cases hle : iv.val ≤ iu.val
    · exact hsub_seg iv iu hiv0 hle hiul
    · exact reachableIn_symm (hsub_seg iu iv hiu0 (by omega) hivl)
  obtain ⟨v1, hv1⟩ := card_pos.mp (show 0 < I1.card by omega)
  obtain ⟨v2, hv2⟩ := card_pos.mp (show 0 < I2.card by omega)
  obtain ⟨v3, hv3⟩ := card_pos.mp (show 0 < I3.card by omega)
  let K1 := compIn G (S \ {p, q}) v1
  let K2 := compIn G (S \ {p, q}) v2
  let K3 := compIn G (S \ {p, q}) v3
  have hK1_ge3 : 3 ≤ K1.card := hI1c.trans (card_le_card (hI_conn_sub P1 h1sp h1mem h1ne h1hd h1last v1 hv1))
  have hK2_ge3 : 3 ≤ K2.card := hI2c.trans (card_le_card (hI_conn_sub P2 h2sp h2mem h2ne h2hd h2last v2 hv2))
  have hK3_ge3 : 3 ≤ K3.card := hI3c.trans (card_le_card (hI_conn_sub P3 h3sp h3mem h3ne h3hd h3last v3 hv3))
  have hno_reach_I : ∀ u1 u2,
      (u1 ∈ I1 ∨ u1 ∈ I2 ∨ u1 ∈ I3) → (u2 ∈ I1 ∨ u2 ∈ I2 ∨ u2 ∈ I3) →
      ¬ (u1 ∈ I1 ∧ u2 ∈ I1) → ¬ (u1 ∈ I2 ∧ u2 ∈ I2) → ¬ (u1 ∈ I3 ∧ u2 ∈ I3) →
      ¬ reachableIn G (S \ {p, q}) u1 u2 := by
    intro u1 u2 h1 h2 hn1 hn2 hn3 ⟨L, hLsp, hLmem, hLne, hLhd, hLlast⟩
    obtain ⟨R, hRne, hRsp, hRmem, hR2, hRint, hRends⟩ :=
      exists_clean_crossing_of_three_pq h1sp h2sp h3sp (by omega) (by omega) (by omega)
        h1ne h2ne h3ne h1hd h1last h2hd h2last h3hd h3last h12 h13 h23
        hLsp hLmem hLne (hLhd.symm ▸ h1) (hLlast.symm ▸ h2)
        ⟨by rw [hLhd, hLlast]; exact hn1, by rw [hLhd, hLlast]; exact hn2, by rw [hLhd, hLlast]; exact hn3⟩
    exact hno_cross R hRne hRsp hRmem hR2 hRint hRends
  have hI_disj12 : ∀ z, ¬ (z ∈ I1 ∧ z ∈ I2) := fun z ⟨h1, h2⟩ => by
    obtain ⟨i1, hi10, hi1l, hi1_eq⟩ := hmem_idx P1 h1ne h1hd h1last z h1
    obtain ⟨i2, hi20, hi2l, hi2_eq⟩ := hmem_idx P2 h2ne h2hd h2last z h2
    exact h12 i1 i2 hi10 hi1l hi20 hi2l (hi1_eq.trans hi2_eq.symm)
  have hI_disj13 : ∀ z, ¬ (z ∈ I1 ∧ z ∈ I3) := fun z ⟨h1, h3⟩ => by
    obtain ⟨i1, hi10, hi1l, hi1_eq⟩ := hmem_idx P1 h1ne h1hd h1last z h1
    obtain ⟨i3, hi30, hi3l, hi3_eq⟩ := hmem_idx P3 h3ne h3hd h3last z h3
    exact h13 i1 i3 hi10 hi1l hi30 hi3l (hi1_eq.trans hi3_eq.symm)
  have hI_disj23 : ∀ z, ¬ (z ∈ I2 ∧ z ∈ I3) := fun z ⟨h2, h3⟩ => by
    obtain ⟨i2, hi20, hi2l, hi2_eq⟩ := hmem_idx P2 h2ne h2hd h2last z h2
    obtain ⟨i3, hi30, hi3l, hi3_eq⟩ := hmem_idx P3 h3ne h3hd h3last z h3
    exact h23 i2 i3 hi20 hi2l hi30 hi3l (hi2_eq.trans hi3_eq.symm)
  have hK12 : K1 ≠ K2 := fun hEq => by
    have hv2_in : v2 ∈ K1 := hEq ▸ mem_compIn_self (hI_sub P2 h2mem hv2)
    exact hno_reach_I v1 v2 (Or.inl hv1) (Or.inr (Or.inl hv2))
      (fun ⟨_, h⟩ => hI_disj12 v2 ⟨h, hv2⟩) (fun ⟨h, _⟩ => hI_disj12 v1 ⟨hv1, h⟩)
      (fun ⟨h, _⟩ => hI_disj13 v1 ⟨hv1, h⟩) (mem_filter.mp hv2_in).2
  have hK13 : K1 ≠ K3 := fun hEq => by
    have hv3_in : v3 ∈ K1 := hEq ▸ mem_compIn_self (hI_sub P3 h3mem hv3)
    exact hno_reach_I v1 v3 (Or.inl hv1) (Or.inr (Or.inr hv3))
      (fun ⟨_, h⟩ => hI_disj13 v3 ⟨h, hv3⟩) (fun ⟨h, _⟩ => hI_disj12 v1 ⟨hv1, h⟩)
      (fun ⟨h, _⟩ => hI_disj13 v1 ⟨hv1, h⟩) (mem_filter.mp hv3_in).2
  have hK23 : K2 ≠ K3 := fun hEq => by
    have hv3_in : v3 ∈ K2 := hEq ▸ mem_compIn_self (hI_sub P3 h3mem hv3)
    exact hno_reach_I v2 v3 (Or.inr (Or.inl hv2)) (Or.inr (Or.inr hv3))
      (fun ⟨h, _⟩ => hI_disj12 v2 ⟨h, hv2⟩) (fun ⟨_, h⟩ => hI_disj23 v3 ⟨h, hv3⟩)
      (fun ⟨h, _⟩ => hI_disj23 v2 ⟨hv2, h⟩) (mem_filter.mp hv3_in).2
  have hPsub : ({p, q} : Finset V) ⊆ S := fun z hz => by
    rcases mem_insert.mp hz with rfl | hz'; exact hpS; exact (mem_singleton.mp hz') ▸ hqS
  exact outcome_of_two_ports_three_comps hS hPsub (card_pair hpq)
    (mem_image_of_mem _ (hI_sub P1 h1mem hv1))
    (mem_image_of_mem _ (hI_sub P2 h2mem hv2))
    (mem_image_of_mem _ (hI_sub P3 h3mem hv3))
    hK12 hK13 hK23 hK1_ge3 hK2_ge3 hK3_ge3 r hr

/-- Paper §8.3 (`j = 10`): if `R ⊆ S` is a `K_10` in a 2-connected `C_{>=12}`-free graph on 16
    vertices, then `RootedOutcome16 G S r` holds for every `r ∈ S`. -/
lemma rooted_case_R10 [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S R : Finset V} (hS : S.card = 16) (h2c : IsTwoConnectedOn G S)
    (hnoLong : ∀ L, 12 ≤ L → ¬ HasCycleIn G S L)
    (hRS : R ⊆ S) (hR10 : R.card = 10)
    (hRcl : ∀ u ∈ R, ∀ v ∈ R, u ≠ v → G.Adj u v)
    (r : V) (hr : r ∈ S) :
    RootedOutcome16 G S r := by
  let W := S \ R
  have hWcard : W.card = 6 := by
    have := card_sdiff_add_card_eq_card hRS; dsimp only [W]; omega
  have hW_indep : ∀ u ∈ W, ∀ v ∈ W, ¬ G.Adj u v := by
    intro u hu v hv huv
    let J := compIn G W u
    have hJ : J ∈ componentsIn G W := mem_image_of_mem _ hu
    have huJ : u ∈ J := mem_compIn_self hu
    have hvJ : v ∈ J := mem_filter.mpr ⟨hv, reachableIn_of_adj hu hv huv⟩
    have hJ2 : 2 ≤ J.card := by
      have hsub : ({u, v} : Finset V) ⊆ J := fun x hx => by
        rcases mem_insert.mp hx with rfl | hx'; exact huJ; exact (mem_singleton.mp hx') ▸ hvJ
      exact (card_pair huv.ne).symm ▸ card_le_card hsub
    obtain ⟨p, q, hpR, hqR, hpq, P, hPsp, hPmemJ, hP2, hPne, hpP, hqP⟩ :=
      exists_interior_ear_of_nonsingleton_comp h2c hRS (by omega) hJ hJ2
    have hPmemS : ∀ x ∈ P, x ∈ S := fun x hx => (mem_sdiff.mp (componentsIn_subset hJ (hPmemJ x hx))).1
    have hPoffR : ∀ x ∈ P, x ∉ R := fun x hx => (mem_sdiff.mp (componentsIn_subset hJ (hPmemJ x hx))).2
    have hcyc := C12Rooted16_clique_insert_one_ear hRS (by omega) hRcl hpR hqR hpq hPsp hPmemS hPne hPoffR hpP hqP
    exact hnoLong _ (by omega) hcyc
  have hdegR : ∀ w ∈ W, 2 ≤ degIn G R w := fun w hw => by
    have h2 := twoConnected_deg_ge_two h2c (mem_sdiff.mp hw).1
    have hsub : S.filter (G.Adj w) ⊆ R.filter (G.Adj w) := fun x hx => by
      obtain ⟨hxS, hwx⟩ := mem_filter.mp hx
      refine mem_filter.mpr ⟨?_, hwx⟩
      by_contra hxNR
      exact hW_indep w hw x (mem_sdiff.mpr ⟨hxS, hxNR⟩) hwx
    exact h2.trans (card_le_card hsub)
  obtain ⟨w0, hw0⟩ := card_pos.mp (show 0 < W.card by omega)
  obtain ⟨p, hp, q, hq, hpq⟩ := one_lt_card.mp (show 1 < (R.filter (G.Adj w0)).card by
    have := hdegR w0 hw0; unfold degIn at this; omega)
  have hpR : p ∈ R := (mem_filter.mp hp).1
  have hqR : q ∈ R := (mem_filter.mp hq).1
  have hw0p : G.Adj w0 p := (mem_filter.mp hp).2
  have hw0q : G.Adj w0 q := (mem_filter.mp hq).2
  have hno_two_pairs : ∀ x ∈ W, ∀ y ∈ W, x ≠ y →
      ∀ a1 ∈ R, ∀ b1 ∈ R, a1 ≠ b1 → G.Adj x a1 → G.Adj x b1 →
      ∀ a2 ∈ R, ∀ b2 ∈ R, a2 ≠ b2 → G.Adj y a2 → G.Adj y b2 →
      ({a1, b1} : Finset V) = {a2, b2} := by
    intro x hx y hy hxy a1 ha1 b1 hb1 hab1 hxa1 hxb1 a2 ha2 b2 hb2 hab2 hya2 hyb2
    by_contra hdiff
    have hcyc := C12Rooted16_clique_insert_two_ears hRS (by omega) hRcl ha1 hb1 hab1 ha2 hb2 hab2 hdiff
      (P1 := [x]) (P2 := [y])
      ⟨List.nodup_singleton _, List.isChain_singleton _⟩
      ⟨List.nodup_singleton _, List.isChain_singleton _⟩
      (fun z hz => (List.mem_singleton.mp hz) ▸ (mem_sdiff.mp hx).1)
      (fun z hz => (List.mem_singleton.mp hz) ▸ (mem_sdiff.mp hy).1)
      (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)
      (fun z hz => (List.mem_singleton.mp hz) ▸ (mem_sdiff.mp hx).2)
      (fun z hz => (List.mem_singleton.mp hz) ▸ (mem_sdiff.mp hy).2)
      (fun z hz1 hz2 => hxy ((List.mem_singleton.mp hz1).symm.trans (List.mem_singleton.mp hz2)))
      hxa1.symm hxb1 hya2.symm hyb2
    exact hnoLong _ (by simp [hR10]) hcyc
  have hall_pq : ∀ w ∈ W, ∀ u ∈ S, G.Adj w u → u ∈ ({p, q} : Finset V) := by
    intro w hw u huS hwu
    have huR : u ∈ R := by
      by_contra huNR; exact hW_indep w hw u (mem_sdiff.mpr ⟨huS, huNR⟩) hwu
    by_contra hu_not
    have hup : u ≠ p := fun h => hu_not (h ▸ mem_insert_self _ _)
    have huq : u ≠ q := fun h => hu_not (h ▸ mem_insert_of_mem (mem_singleton_self _))
    by_cases hww0 : w = w0
    · rw [hww0] at hwu
      obtain ⟨w1, hw1⟩ := card_pos.mp (show 0 < (W.erase w0).card by rw [card_erase_of_mem hw0, hWcard]; omega)
      have hw1W : w1 ∈ W := mem_of_mem_erase hw1
      have hw10 : w1 ≠ w0 := ne_of_mem_erase hw1
      obtain ⟨a1, ha1, b1, hb1, hab1⟩ := one_lt_card.mp (show 1 < (R.filter (G.Adj w1)).card by
        have := hdegR w1 hw1W; unfold degIn at this; omega)
      have hEq1 := hno_two_pairs w0 hw0 w1 hw1W hw10.symm p hpR u huR hup.symm hw0p hwu
        a1 (mem_filter.mp ha1).1 b1 (mem_filter.mp hb1).1 hab1 (mem_filter.mp ha1).2 (mem_filter.mp hb1).2
      have hEq2 := hno_two_pairs w0 hw0 w1 hw1W hw10.symm q hqR u huR huq.symm hw0q hwu
        a1 (mem_filter.mp ha1).1 b1 (mem_filter.mp hb1).1 hab1 (mem_filter.mp ha1).2 (mem_filter.mp hb1).2
      have hp_in : p ∈ ({q, u} : Finset V) := (hEq1.trans hEq2.symm) ▸ mem_insert_self _ _
      rcases mem_insert.mp hp_in with h | h
      · exact hpq h
      · exact hup (mem_singleton.mp h).symm
    · obtain ⟨v, hv⟩ := card_pos.mp (show 0 < ((R.filter (G.Adj w)).erase u).card by
        rw [card_erase_of_mem (mem_filter.mpr ⟨huR, hwu⟩)]
        have := hdegR w hw; unfold degIn at this; omega)
      have hvu : v ≠ u := ne_of_mem_erase hv
      have hvR : v ∈ R := (mem_filter.mp (mem_of_mem_erase hv)).1
      have hwv : G.Adj w v := (mem_filter.mp (mem_of_mem_erase hv)).2
      have hEq := hno_two_pairs w0 hw0 w hw (Ne.symm hww0) p hpR q hqR hpq hw0p hw0q
        u huR v hvR hvu.symm hwu hwv
      exact hu_not (hEq ▸ mem_insert_self _ _)
  obtain ⟨A, hAW, hA5⟩ := exists_subset_card_eq (show 5 ≤ W.card by omega)
  exact outcome_of_five_four_ports hS (hAW.trans sdiff_subset) (by omega)
    (by rw [card_pair hpq]; omega) (fun a ha u huS hau => hall_pq a (hAW ha) u huS hau) r hr

/-- Helper for `rooted_case_R9`: rule out `>= 2` edge components in `S \ R`. -/
lemma rooted_case_R9_no_two_edges [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S R : Finset V} (h2c : IsTwoConnectedOn G S)
    (hnoLong : ∀ L, 12 ≤ L → ¬ HasCycleIn G S L)
    (hR9 : R.card = 9) (hRcl : ∀ u ∈ R, ∀ v ∈ R, u ≠ v → G.Adj u v)
    (hdel : IsDegDeletion G S R 3)
    (hWcard : (S \ R).card = 7)
    (hW_contrib : 20 ≤ edgeCountIn G (S \ R) + crossEdges G (S \ R) R)
    (hE2 : 2 ≤ ((componentsIn G (S \ R)).filter (fun J => J.card = 2)).card) : False := by
  have hRS : R ⊆ S := hdel.1
  let W := S \ R
  let Comps := componentsIn G W
  let Edges := Comps.filter (fun J => J.card = 2)
  have hsum_card : ∑ J ∈ Comps, J.card = 7 := by rw [componentsIn_card_sum G W, hWcard]
  have hsum_contrib : ∑ J ∈ Comps, (edgeCountIn G J + crossEdges G J R) =
      edgeCountIn G W + crossEdges G W R := by
    rw [sum_add_distrib, ← componentsIn_edgeCountIn_sum G W]
    have hcr : ∑ J ∈ Comps, crossEdges G J R = crossEdges G W R := by
      rw [crossEdges_comm, componentsIn_crossEdges_sum G R W]
      exact sum_congr rfl fun J _ => crossEdges_comm G J R
    rw [hcr]
  have hJ_cap : ∀ J ∈ Comps, edgeCountIn G J + crossEdges G J R ≤ 3 * J.card := fun J hJ =>
    IsDegDeletion.subset_edges_le hdel (componentsIn_subset hJ)
  obtain ⟨J1, hJ1E, J2, hJ2E, hJ12⟩ := one_lt_card.mp (show 1 < Edges.card by exact hE2)
  have hJ1C : J1 ∈ Comps := (mem_filter.mp hJ1E).1
  have hJ2C : J2 ∈ Comps := (mem_filter.mp hJ2E).1
  have hJ1c : J1.card = 2 := (mem_filter.mp hJ1E).2
  have hJ2c : J2.card = 2 := (mem_filter.mp hJ2E).2
  have hno_diff_pair : ∀ J ∈ Edges, ∀ K ∈ Edges, J ≠ K →
      ∀ p1 q1 p2 q2, p1 ∈ R → q1 ∈ R → p1 ≠ q1 → p2 ∈ R → q2 ∈ R → p2 ≠ q2 →
      ∀ P1 P2 : List V, IsSimplePath G P1 → IsSimplePath G P2 →
      (∀ x ∈ P1, x ∈ J) → (∀ x ∈ P2, x ∈ K) →
      2 ≤ P1.length → 2 ≤ P2.length →
      ∀ (h1ne : P1 ≠ []) (h2ne : P2 ≠ []),
      G.Adj p1 (P1.head h1ne) → G.Adj (P1.getLast h1ne) q1 →
      G.Adj p2 (P2.head h2ne) → G.Adj (P2.getLast h2ne) q2 →
      ({p1, q1} : Finset V) = {p2, q2} := by
    intro J hJE K hKE hJK p1 q1 p2 q2 hp1 hq1 hpq1 hp2 hq2 hpq2 P1 P2 h1sp h2sp h1J h2K h12 h22 h1ne h2ne h1a h1b h2a h2b
    by_contra hdiff
    have hJC : J ∈ Comps := (mem_filter.mp hJE).1
    have hKC : K ∈ Comps := (mem_filter.mp hKE).1
    have hdisjJK : Disjoint J K := componentsIn_pairwiseDisjoint G W hJC hKC hJK
    have hcyc := C12Rooted16_clique_insert_two_ears hRS (by omega) hRcl hp1 hq1 hpq1 hp2 hq2 hpq2 hdiff
      h1sp h2sp
      (fun x hx => (mem_sdiff.mp (componentsIn_subset hJC (h1J x hx))).1)
      (fun x hx => (mem_sdiff.mp (componentsIn_subset hKC (h2K x hx))).1)
      h1ne h2ne
      (fun x hx => (mem_sdiff.mp (componentsIn_subset hJC (h1J x hx))).2)
      (fun x hx => (mem_sdiff.mp (componentsIn_subset hKC (h2K x hx))).2)
      (fun x hx1 hx2 => Finset.disjoint_left.mp hdisjJK (h1J x hx1) (h2K x hx2))
      h1a h1b h2a h2b
    exact hnoLong _ (by omega) hcyc
  obtain ⟨p0, q0, hp0R, hq0R, hpq0, P0, hP0sp, hP0J1, hP02, hP0ne, hp0P, hq0P⟩ :=
    exists_interior_ear_of_nonsingleton_comp h2c hRS (by omega) hJ1C (by omega)
  obtain ⟨p2, q2, hp2R, hq2R, hpq2, P2, hP2sp, hP2J2, hP22, hP2ne, hp2P, hq2P⟩ :=
    exists_interior_ear_of_nonsingleton_comp h2c hRS (by omega) hJ2C (by omega)
  have hpair_eq : ({p0, q0} : Finset V) = {p2, q2} :=
    hno_diff_pair J1 hJ1E J2 hJ2E hJ12 p0 q0 p2 q2 hp0R hq0R hpq0 hp2R hq2R hpq2
      P0 P2 hP0sp hP2sp hP0J1 hP2J2 hP02 hP22 hP0ne hP2ne hp0P hq0P hp2P hq2P
  have hedge_le5 : ∀ J ∈ Edges, edgeCountIn G J + crossEdges G J R ≤ 5 := by
    intro J hJE
    have hJC : J ∈ Comps := (mem_filter.mp hJE).1
    have hJc : J.card = 2 := (mem_filter.mp hJE).2
    obtain ⟨x, y, hxy, hJxy⟩ := card_eq_two.mp hJc
    have hxJ : x ∈ J := hJxy ▸ mem_insert_self _ _
    have hyJ : y ∈ J := hJxy ▸ mem_insert_of_mem (mem_singleton_self _)
    have hAdjxy : G.Adj x y := by
      obtain ⟨L, hLsp, hLmem, hLne, hLhd, hLlast⟩ := componentsIn_connected hJC x hxJ y hyJ
      have hLsub : L.toFinset ⊆ J := fun z hz => hLmem z (List.mem_toFinset.mp hz)
      have hLle2 : L.length ≤ 2 := by
        have := List.toFinset_card_of_nodup hLsp.1; have := card_le_card hLsub; omega
      have hLge2 : 2 ≤ L.length := by
        by_contra hlt; have hpos := List.length_pos_iff_ne_nil.mpr hLne
        have : L.head hLne = L.getLast hLne := by
          rw [List.head_eq_getElem, List.getLast_eq_getElem]; congr 1; omega
        exact hxy (hLhd.symm.trans (this.trans hLlast))
      have hL2 : L.length = 2 := by omega
      have hst := List.isChain_iff_getElem.mp hLsp.2 0 (by omega)
      have h0 : L[0]'(by omega) = x := by rw [← List.head_eq_getElem hLne, hLhd]
      have h1 : L[1]'(by omega) = y := by
        have hEq1 : L[1]'(by omega) = L[L.length - 1]'(by omega) := by congr 1; omega
        rw [hEq1, ← List.getLast_eq_getElem hLne, hLlast]
      rwa [h0, h1] at hst
    have hsub_pq : ∀ a ∈ J, ∀ b ∈ J, a ≠ b → ∀ u ∈ R, G.Adj a u → u ∈ ({p0, q0} : Finset V) := by
      intro a ha b hb hab u huR hau
      by_contra hu_not
      have hAab : G.Adj a b := by
        rw [hJxy] at ha hb
        rcases mem_insert.mp ha with rfl | ha' <;> rcases mem_insert.mp hb with rfl | hb'
        · exact (hab rfl).elim
        · rw [mem_singleton.mp hb']; exact hAdjxy
        · rw [mem_singleton.mp ha']; exact hAdjxy.symm
        · exact (hab ((mem_singleton.mp ha').trans (mem_singleton.mp hb').symm)).elim
      have hpair_bad : ∀ v ∈ R, v ≠ u → G.Adj b v → False := fun v hvR hvu hbv => by
        have hPsp : IsSimplePath G [a, b] :=
          ⟨by simp [hab], List.isChain_cons_cons.mpr ⟨hAab, List.isChain_singleton _⟩⟩
        have hPmem : ∀ z ∈ [a, b], z ∈ J := fun z hz => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl; exact ha; exact hb
        by_cases hJ1eq : J = J1
        · have hEq := hno_diff_pair J hJE J2 hJ2E (hJ1eq ▸ hJ12) u v p2 q2 huR hvR hvu.symm hp2R hq2R hpq2
            [a, b] P2 hPsp hP2sp hPmem hP2J2 (by simp) hP22 (List.cons_ne_nil _ _) hP2ne hau.symm hbv hp2P hq2P
          exact hu_not ((hpair_eq.trans hEq.symm) ▸ mem_insert_self _ _)
        · have hEq := hno_diff_pair J hJE J1 hJ1E hJ1eq u v p0 q0 huR hvR hvu.symm hp0R hq0R hpq0
            [a, b] P0 hPsp hP0sp hPmem hP0J1 (by simp) hP02 (List.cons_ne_nil _ _) hP0ne hau.symm hbv hp0P hq0P
          exact hu_not (hEq ▸ mem_insert_self _ _)
      have hb_deg : 2 ≤ degIn G S b := twoConnected_deg_ge_two h2c (mem_sdiff.mp (componentsIn_subset hJC hb)).1
      have hb_has_R : ∃ v ∈ R, G.Adj b v := by
        by_contra hnone; push Not at hnone
        have hsub : S.filter (G.Adj b) ⊆ {a} := fun z hz => by
          obtain ⟨hzS, hbz⟩ := mem_filter.mp hz
          have hzW : z ∈ W := mem_sdiff.mpr ⟨hzS, fun hzR => hnone z hzR hbz⟩
          have hzJ : z ∈ J := componentsIn_no_edge_out hJC hb hzW hbz
          rw [hJxy] at ha hb hzJ
          rcases mem_insert.mp ha with rfl | ha' <;> rcases mem_insert.mp hb with rfl | hb'
          · exact (hab rfl).elim
          · rw [mem_singleton.mp hb'] at hbz
            rcases mem_insert.mp hzJ with rfl | hz'; exact mem_singleton_self _; exact (hbz.ne (mem_singleton.mp hz').symm).elim
          · rw [mem_singleton.mp ha']
            rcases mem_insert.mp hzJ with rfl | hz'; exact (hbz.ne rfl).elim; exact mem_singleton.mpr (mem_singleton.mp hz')
          · exact (hab ((mem_singleton.mp ha').trans (mem_singleton.mp hb').symm)).elim
        have hle := card_le_card hsub; unfold degIn at hb_deg; simp at hle; omega
      obtain ⟨v, hvR, hbv⟩ := hb_has_R
      have hvu : v = u := by by_contra hne; exact hpair_bad v hvR hne hbv
      rw [hvu] at hbv
      obtain ⟨u1, hu1R, u2, hu2R, hu12, ⟨x1, hx1J, hx1u1⟩, ⟨x2, hx2J, hx2u2⟩⟩ :=
        comp_has_two_ports h2c hRS (by omega) hJC
      have hJ_ab : ∀ z ∈ J, z = a ∨ z = b := fun z hz => by
        rw [hJxy] at ha hb hz
        rcases mem_insert.mp ha with rfl | ha' <;> rcases mem_insert.mp hb with rfl | hb'
        · exact (hab rfl).elim
        · rw [mem_singleton.mp hb']; rcases mem_insert.mp hz with rfl | hz'; exact Or.inl rfl; exact Or.inr (mem_singleton.mp hz')
        · rw [mem_singleton.mp ha']; rcases mem_insert.mp hz with rfl | hz'; exact Or.inr rfl; exact Or.inl (mem_singleton.mp hz')
        · exact (hab ((mem_singleton.mp ha').trans (mem_singleton.mp hb').symm)).elim
      have hne_u : ∃ w ∈ R, w ≠ u ∧ G.Adj a w := by
        by_cases h1 : u1 = u
        · have hu2ne : u2 ≠ u := h1 ▸ hu12.symm
          have hx2a : x2 = a := by
            rcases hJ_ab x2 hx2J with h | h
            · exact h
            · exact (hpair_bad u2 hu2R hu2ne (h ▸ hx2u2.symm)).elim
          exact ⟨u2, hu2R, hu2ne, hx2a ▸ hx2u2.symm⟩
        · have hx1a : x1 = a := by
            rcases hJ_ab x1 hx1J with h | h
            · exact h
            · exact (hpair_bad u1 hu1R h1 (h ▸ hx1u1.symm)).elim
          exact ⟨u1, hu1R, h1, hx1a ▸ hx1u1.symm⟩
      obtain ⟨w, hwR, hwu, haw⟩ := hne_u
      have hPsp : IsSimplePath G [a, b] :=
        ⟨by simp [hab], List.isChain_cons_cons.mpr ⟨hAab, List.isChain_singleton _⟩⟩
      have hPmem : ∀ z ∈ [a, b], z ∈ J := fun z hz => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl; exact ha; exact hb
      by_cases hJ1eq : J = J1
      · have hEq := hno_diff_pair J hJE J2 hJ2E (hJ1eq ▸ hJ12) w u p2 q2 hwR huR hwu hp2R hq2R hpq2
          [a, b] P2 hPsp hP2sp hPmem hP2J2 (by simp) hP22 (List.cons_ne_nil _ _) hP2ne haw.symm hbv hp2P hq2P
        exact hu_not ((hpair_eq.trans hEq.symm) ▸ mem_insert_of_mem (mem_singleton_self _))
      · have hEq := hno_diff_pair J hJE J1 hJ1E hJ1eq w u p0 q0 hwR huR hwu hp0R hq0R hpq0
          [a, b] P0 hPsp hP0sp hPmem hP0J1 (by simp) hP02 (List.cons_ne_nil _ _) hP0ne haw.symm hbv hp0P hq0P
        exact hu_not (hEq ▸ mem_insert_of_mem (mem_singleton_self _))
    have hEJ1 : edgeCountIn G J ≤ 1 := by
      have := edgeCountIn_le_choose_two G J; rw [hJc] at this; omega
    have hdeg_le2 : ∀ z ∈ J, degIn G R z ≤ 2 := fun z hz => by
      have hsub : R.filter (G.Adj z) ⊆ {p0, q0} := fun u hu => by
        obtain ⟨huR, hzu⟩ := mem_filter.mp hu
        by_cases hzx : z = x
        · exact hsub_pq x hxJ y hyJ hxy u huR (hzx ▸ hzu)
        · have hzy : z = y := by rw [hJxy] at hz; rcases mem_insert.mp hz with h | h; exact (hzx h).elim; exact mem_singleton.mp h
          exact hsub_pq y hyJ x hxJ hxy.symm u huR (hzy ▸ hzu)
      exact (card_le_card hsub).trans (by rw [card_pair hpq0])
    have hCR4 : crossEdges G J R ≤ 4 := by
      rw [crossEdges_eq_sum_degIn]
      calc ∑ z ∈ J, degIn G R z ≤ ∑ _z ∈ J, 2 := sum_le_sum hdeg_le2
        _ = 4 := by rw [sum_const, smul_eq_mul, hJc]
    omega
  have hsum_le : ∑ J ∈ Comps, (edgeCountIn G J + crossEdges G J R) + Edges.card ≤ 21 := by
    have hsplit : ∑ J ∈ Comps, (edgeCountIn G J + crossEdges G J R) =
        ∑ J ∈ Edges, (edgeCountIn G J + crossEdges G J R) +
        ∑ J ∈ Comps \ Edges, (edgeCountIn G J + crossEdges G J R) := by
      rw [← sum_union disjoint_sdiff, union_sdiff_of_subset (filter_subset _ _)]
    have hE_sum : ∑ J ∈ Edges, (edgeCountIn G J + crossEdges G J R) + Edges.card ≤
        ∑ J ∈ Edges, 3 * J.card := by
      have h1 : ∀ J ∈ Edges, edgeCountIn G J + crossEdges G J R + 1 ≤ 3 * J.card := fun J hJ => by
        have h5 := hedge_le5 J hJ; have hc := (mem_filter.mp hJ).2; omega
      have h2 := sum_le_sum h1
      rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one] at h2; exact h2
    have hR_sum : ∑ J ∈ Comps \ Edges, (edgeCountIn G J + crossEdges G J R) ≤
        ∑ J ∈ Comps \ Edges, 3 * J.card :=
      sum_le_sum fun J hJ => hJ_cap J (mem_sdiff.mp hJ).1
    have htot3 : ∑ J ∈ Edges, 3 * J.card + ∑ J ∈ Comps \ Edges, 3 * J.card = 21 := by
      rw [← sum_union disjoint_sdiff, union_sdiff_of_subset (filter_subset _ _), ← mul_sum, hsum_card]
      rfl
    omega
  dsimp only [W, Comps, Edges] at hsum_contrib hsum_le; omega

/-- Paper §8.3 (`j = 9`): if `R ⊆ S` is a `K_9` with `IsDegDeletion G S R 3` and `56 <= e(G)`,
    then `RootedOutcome16 G S r` holds for every `r ∈ S`. -/
lemma rooted_case_R9 [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S R : Finset V} (hS : S.card = 16) (h2c : IsTwoConnectedOn G S)
    (hE : 56 ≤ edgeCountIn G S) (hnoLong : ∀ L, 12 ≤ L → ¬ HasCycleIn G S L)
    (hR9 : R.card = 9) (hRcl : ∀ u ∈ R, ∀ v ∈ R, u ≠ v → G.Adj u v)
    (hdel : IsDegDeletion G S R 3)
    (r : V) (hr : r ∈ S) :
    RootedOutcome16 G S r := by
  have hRS : R ⊆ S := hdel.1
  let W := S \ R
  have hWcard : W.card = 7 := by have := card_sdiff_add_card_eq_card hRS; dsimp only [W]; omega
  have hER : edgeCountIn G R = 36 := by
    have h2 := two_mul_edgeCountIn_eq_sum_degIn G R
    have hd8 : ∀ u ∈ R, degIn G R u = 8 := fun u hu => by
      have hEq : R.filter (G.Adj u) = R.erase u := by
        ext v; simp only [mem_filter, mem_erase]
        exact ⟨fun ⟨hv, h⟩ => ⟨h.ne.symm, hv⟩, fun ⟨hne, hv⟩ => ⟨hv, hRcl u hu v hv hne.symm⟩⟩
      unfold degIn; rw [hEq, card_erase_of_mem hu, hR9]
    rw [sum_congr rfl hd8, sum_const, smul_eq_mul, hR9] at h2; omega
  have hS_eq : S = W ∪ R := (sdiff_union_of_subset hRS).symm
  have hWR_disj : Disjoint W R := disjoint_sdiff_self_left
  have hW_contrib : 20 ≤ edgeCountIn G W + crossEdges G W R := by
    have hsp := edgeCountIn_union_disjoint G hWR_disj
    rw [← hS_eq, hER] at hsp; omega
  let Comps := componentsIn G W
  have hsum_card : ∑ J ∈ Comps, J.card = 7 := by rw [componentsIn_card_sum G W, hWcard]
  have hsum_contrib : ∑ J ∈ Comps, (edgeCountIn G J + crossEdges G J R) =
      edgeCountIn G W + crossEdges G W R := by
    rw [sum_add_distrib, ← componentsIn_edgeCountIn_sum G W]
    have hcr : ∑ J ∈ Comps, crossEdges G J R = crossEdges G W R := by
      rw [crossEdges_comm, componentsIn_crossEdges_sum G R W]
      exact sum_congr rfl fun J _ => crossEdges_comm G J R
    rw [hcr]
  have hJ_cap : ∀ J ∈ Comps, edgeCountIn G J + crossEdges G J R ≤ 3 * J.card := fun J hJ =>
    IsDegDeletion.subset_edges_le hdel (componentsIn_subset hJ)
  have hno_3ear : ∀ J ∈ Comps, ∀ L : List V, IsSimplePath G L → (∀ x ∈ L, x ∈ J) → 3 ≤ L.length →
      ∀ h : L ≠ [], ∀ w1 ∈ R, ∀ w2 ∈ R, G.Adj w1 (L.head h) → G.Adj w2 (L.getLast h) → w1 = w2 := by
    intro J hJ L hLsp hLmem hL3 hLne w1 hw1 w2 hw2 h1 h2
    by_contra hne
    have hLmemS : ∀ x ∈ L, x ∈ S := fun x hx => (mem_sdiff.mp (componentsIn_subset hJ (hLmem x hx))).1
    have hLoffR : ∀ x ∈ L, x ∉ R := fun x hx => (mem_sdiff.mp (componentsIn_subset hJ (hLmem x hx))).2
    exact hnoLong _ (by omega)
      (C12Rooted16_clique_insert_one_ear hRS (by omega) hRcl hw1 hw2 hne hLsp hLmemS hLne hLoffR h1 h2.symm)
  have hJ_le2 : ∀ J ∈ Comps, J.card = 1 ∨ J.card = 2 := by
    intro J hJ
    rcases port_component_classification h2c hRS (by omega) hJ (hno_3ear J hJ) with h1 | h2 | ⟨hJ3, ctr, hctrJ, w0, hw0R, _, hleaf_ind, hleaf_port⟩
    · exact Or.inl h1
    · exact Or.inr h2
    · exfalso
      have hEJ : edgeCountIn G J ≤ J.card - 1 := by
        have h2 := two_mul_edgeCountIn_eq_sum_degIn G J
        have hsum_er : ∑ v ∈ J, degIn G J v = degIn G J ctr + ∑ u ∈ J.erase ctr, degIn G J u := by
          rw [← add_sum_erase _ _ hctrJ]
        have hctr_le : degIn G J ctr ≤ J.card - 1 := degIn_le_card_sub_one G J hctrJ
        have hleaf_le : ∀ u ∈ J.erase ctr, degIn G J u ≤ 1 := fun u hu => by
          have hsub : J.filter (G.Adj u) ⊆ {ctr} := fun v hv => by
            obtain ⟨hvJ, huv⟩ := mem_filter.mp hv
            by_contra hvc
            exact hleaf_ind u hu v (mem_erase.mpr ⟨mem_singleton.not.mp hvc, hvJ⟩) huv
          exact (card_le_card hsub).trans (by simp)
        have hsum_l : ∑ u ∈ J.erase ctr, degIn G J u ≤ J.card - 1 := by
          have := sum_le_sum hleaf_le
          rw [sum_const, smul_eq_mul, mul_one, card_erase_of_mem hctrJ] at this; exact this
        omega
      have hCR : crossEdges G J R ≤ 3 + (J.card - 1) := by
        rw [crossEdges_eq_sum_degIn, ← add_sum_erase _ _ hctrJ]
        have hctrR : degIn G R ctr ≤ 3 := IsDegDeletion.degIn_base_le hdel (componentsIn_subset hJ hctrJ)
        have hleafR : ∀ u ∈ J.erase ctr, degIn G R u ≤ 1 := fun u hu => by
          have hsub : R.filter (G.Adj u) ⊆ {w0} := fun w hw => by
            obtain ⟨hwR, huw⟩ := mem_filter.mp hw
            exact mem_singleton.mpr ((hleaf_port u hu w hwR).mp huw)
          exact (card_le_card hsub).trans (by simp)
        have hsum_l : ∑ u ∈ J.erase ctr, degIn G R u ≤ J.card - 1 := by
          have := sum_le_sum hleafR
          rw [sum_const, smul_eq_mul, mul_one, card_erase_of_mem hctrJ] at this; exact this
        omega
      have hloss : edgeCountIn G J + crossEdges G J R + 2 ≤ 3 * J.card := by omega
      have hrest : ∑ K ∈ Comps.erase J, (edgeCountIn G K + crossEdges G K R) ≤
          ∑ K ∈ Comps.erase J, 3 * K.card :=
        sum_le_sum fun K hK => hJ_cap K (mem_of_mem_erase hK)
      have htot := add_le_add hloss hrest
      have h1 : (edgeCountIn G J + crossEdges G J R) +
          ∑ K ∈ Comps.erase J, (edgeCountIn G K + crossEdges G K R) =
          edgeCountIn G W + crossEdges G W R := by
        rw [add_sum_erase Comps (fun K => edgeCountIn G K + crossEdges G K R) hJ, hsum_contrib]
      have h2 : 3 * J.card + ∑ K ∈ Comps.erase J, 3 * K.card = 21 := by
        rw [← mul_sum, ← Nat.mul_add, add_sum_erase Comps Finset.card hJ, hsum_card]
      omega
  let Edges := Comps.filter (fun J => J.card = 2)
  by_cases hE0 : Edges.card = 0
  · have hW_indep : ∀ u ∈ W, ∀ v ∈ W, ¬ G.Adj u v := by
      intro u hu v hv huv
      let J := compIn G W u
      have hJ : J ∈ Comps := mem_image_of_mem _ hu
      have hJ2 : 2 ≤ J.card := by
        have hsub : ({u, v} : Finset V) ⊆ J := fun x hx => by
          rcases mem_insert.mp hx with rfl | hx'
          · exact mem_compIn_self hu
          · exact (mem_singleton.mp hx') ▸ mem_filter.mpr ⟨hv, reachableIn_of_adj hu hv huv⟩
        exact (card_pair huv.ne).symm ▸ card_le_card hsub
      rcases hJ_le2 J hJ with h1 | h2
      · omega
      · have hpos : 0 < Edges.card := card_pos.mpr ⟨J, mem_filter.mpr ⟨hJ, h2⟩⟩
        omega
    have hEW0 : edgeCountIn G W = 0 := (edgeCountIn_eq_zero_iff G W).mpr hW_indep
    let W3 := W.filter (fun w => degIn G R w = 3)
    have hW3_card : 6 ≤ W3.card := by
      have hsum : ∑ w ∈ W, degIn G R w = crossEdges G W R := (crossEdges_eq_sum_degIn G W R).symm
      have hle_split : ∑ w ∈ W, degIn G R w ≤ 3 * W3.card + 2 * (W \ W3).card := by
        have hWsplit : W = W3 ∪ (W \ W3) := (union_sdiff_of_subset (filter_subset _ _)).symm
        conv_lhs => rw [hWsplit]
        rw [sum_union (disjoint_sdiff : Disjoint W3 (W \ W3))]
        have h1 : ∑ w ∈ W3, degIn G R w = 3 * W3.card := by
          calc ∑ w ∈ W3, degIn G R w = ∑ _w ∈ W3, 3 := sum_congr rfl fun w hw => (mem_filter.mp hw).2
            _ = 3 * W3.card := by rw [sum_const, smul_eq_mul, mul_comm]
        have h2 : ∑ w ∈ W \ W3, degIn G R w ≤ 2 * (W \ W3).card := by
          have hle2 : ∀ w ∈ W \ W3, degIn G R w ≤ 2 := fun w hw => by
            have hwW : w ∈ W := (mem_sdiff.mp hw).1
            have hne3 : degIn G R w ≠ 3 := fun h => (mem_sdiff.mp hw).2 (mem_filter.mpr ⟨hwW, h⟩)
            have hle3 := IsDegDeletion.degIn_base_le hdel hwW
            omega
          calc ∑ w ∈ W \ W3, degIn G R w ≤ ∑ _w ∈ W \ W3, 2 := sum_le_sum hle2
            _ = 2 * (W \ W3).card := by rw [sum_const, smul_eq_mul, mul_comm]
        omega
      have hadd := card_sdiff_add_card_eq_card (filter_subset (fun w => degIn G R w = 3) W)
      dsimp only [W3] at hle_split ⊢; omega
    let L : V → Finset V := fun w => R.filter (G.Adj w)
    obtain ⟨w0, hw0⟩ := card_pos.mp (show 0 < W3.card by omega)
    let Same := W3.filter (fun w => L w = L w0)
    by_cases hSame4 : 4 ≤ Same.card
    · obtain ⟨A, hASame, hA4⟩ := exists_subset_card_eq hSame4
      have hAW : A ⊆ W := hASame.trans ((filter_subset _ _).trans (filter_subset _ _))
      have hP3 : (L w0).card = 3 := (mem_filter.mp hw0).2
      exact outcome_of_four_three_ports (P := L w0) hS (hAW.trans sdiff_subset) (by omega) (by omega)
        (fun a ha u huS hau => by
          have haSame := hASame ha
          have huR : u ∈ R := by
            by_contra huNR; exact hW_indep a (hAW ha) u (mem_sdiff.mpr ⟨huS, huNR⟩) hau
          rw [← (mem_filter.mp haSame).2]
          exact mem_filter.mpr ⟨huR, hau⟩) r hr
    · have hDiff_pos : 0 < (W3 \ Same).card := by
        have := card_sdiff_add_card_eq_card (filter_subset (fun w => L w = L w0) W3)
        dsimp only [Same] at hSame4 ⊢; omega
      obtain ⟨w1, hw1⟩ := card_pos.mp hDiff_pos
      have hw1W3 : w1 ∈ W3 := (mem_sdiff.mp hw1).1
      have hL10 : L w1 ≠ L w0 := fun h => (mem_sdiff.mp hw1).2 (mem_filter.mpr ⟨hw1W3, h⟩)
      have hw10 : w1 ≠ w0 := fun h => hL10 (congrArg L h)
      have hrem : 0 < ((W3.erase w0).erase w1).card := by
        rw [card_erase_of_mem (mem_erase.mpr ⟨hw10, hw1W3⟩), card_erase_of_mem hw0]; omega
      obtain ⟨w2, hw2⟩ := card_pos.mp hrem
      have hw21 : w2 ≠ w1 := ne_of_mem_erase hw2
      have hw20 : w2 ≠ w0 := ne_of_mem_erase (mem_of_mem_erase hw2)
      have hw2W3 : w2 ∈ W3 := mem_of_mem_erase (mem_of_mem_erase hw2)
      have hL0c : (L w0).card = 3 := (mem_filter.mp hw0).2
      have hL1c : (L w1).card = 3 := (mem_filter.mp hw1W3).2
      have hL2c : (L w2).card = 3 := (mem_filter.mp hw2W3).2
      have hnot_sub : ¬ L w0 ⊆ L w1 := fun hsub =>
        hL10 (eq_of_subset_of_card_le hsub (by omega)).symm
      obtain ⟨a0, ha00, ha01⟩ := not_subset.mp hnot_sub
      obtain ⟨b0, hb0⟩ := card_pos.mp (show 0 < ((L w0).erase a0).card by
        rw [card_erase_of_mem ha00, hL0c]; omega)
      have hb00 : b0 ∈ L w0 := mem_of_mem_erase hb0
      have hab0 : a0 ≠ b0 := (ne_of_mem_erase hb0).symm
      have hunion4 : 4 ≤ (({a0, b0} : Finset V) ∪ L w1 ∪ L w2).card := by
        have hsub : insert a0 (L w1) ⊆ ({a0, b0} : Finset V) ∪ L w1 ∪ L w2 := by
          intro x hx
          rcases mem_insert.mp hx with rfl | hx1
          · exact mem_union_left _ (mem_union_left _ (mem_insert_self _ _))
          · exact mem_union_left _ (mem_union_right _ hx1)
        have h4 : (insert a0 (L w1)).card = 4 := by rw [card_insert_of_notMem ha01, hL1c]
        exact h4 ▸ card_le_card hsub
      obtain ⟨a1, b1, a2, b2, ha1m, hb1m, ha2m, hb2m, hlf⟩ :=
        rule1_three_pairs (K := R) (L1 := L w1) (L2 := L w2)
          (mem_filter.mp ha00).1 (mem_filter.mp hb00).1 hab0
          (filter_subset _ _) (filter_subset _ _) (by omega) (by omega) hunion4
      let Pvec : Fin 3 → List V := vec3 [w0] [w1] [w2]
      have hw0W : w0 ∈ W := (mem_filter.mp hw0).1
      have hw1W : w1 ∈ W := (mem_filter.mp hw1W3).1
      have hw2W : w2 ∈ W := (mem_filter.mp hw2W3).1
      obtain ⟨chains, hcp, _, hfl⟩ := linearForest_to_cliqueChainPartition hRS (by omega) hlf
        (P := Pvec)
        (fun i => by fin_cases i <;> exact ⟨List.nodup_singleton _, List.isChain_singleton _⟩)
        (fun i x hx => by
          fin_cases i
          · exact (List.mem_singleton.mp hx) ▸ (mem_sdiff.mp hw0W).1
          · exact (List.mem_singleton.mp hx) ▸ (mem_sdiff.mp hw1W).1
          · exact (List.mem_singleton.mp hx) ▸ (mem_sdiff.mp hw2W).1)
        (fun i => by fin_cases i <;> exact List.cons_ne_nil _ _)
        (fun i x hx => by
          fin_cases i
          · exact (List.mem_singleton.mp hx) ▸ (mem_sdiff.mp hw0W).2
          · exact (List.mem_singleton.mp hx) ▸ (mem_sdiff.mp hw1W).2
          · exact (List.mem_singleton.mp hx) ▸ (mem_sdiff.mp hw2W).2)
        (fun i j hij x hxi hxj => by
          fin_cases i <;> fin_cases j <;> simp only [Pvec, vec3, List.mem_singleton] at hxi hxj
          · exact hij rfl
          · exact hw10 (hxj.symm.trans hxi)
          · exact hw20 (hxj.symm.trans hxi)
          · exact hw10 (hxi.symm.trans hxj)
          · exact hij rfl
          · exact hw21 (hxj.symm.trans hxi)
          · exact hw20 (hxi.symm.trans hxj)
          · exact hw21 (hxi.symm.trans hxj)
          · exact hij rfl)
        (fun i => by
          fin_cases i
          · exact (mem_filter.mp ha00).2.symm
          · exact (mem_filter.mp ha1m).2.symm
          · exact (mem_filter.mp ha2m).2.symm)
        (fun i => by
          fin_cases i
          · exact (mem_filter.mp hb00).2
          · exact (mem_filter.mp hb1m).2
          · exact (mem_filter.mp hb2m).2)
      have hlen12 : chains.flatten.length = 12 := by
        have huniv : (univ : Finset (Fin 3)) = {0, 1, 2} := by ext x; fin_cases x <;> simp
        rw [hfl, huniv, sum_insert (by decide), sum_pair (by decide)]; simp [Pvec, vec3, hR9]
      obtain ⟨C, h1, h2, h3, _⟩ := cliqueChainPartition_to_cycle hRcl hcp (by omega)
      exact (hnoLong 12 le_rfl (hlen12 ▸ (⟨C, h1, h2, h3⟩ : HasCycleIn G S chains.flatten.length))).elim
  · by_cases hE2 : 2 ≤ Edges.card
    · exact (rooted_case_R9_no_two_edges h2c hnoLong hR9 hRcl hdel hWcard hW_contrib hE2).elim
    · exfalso
      have hEeq1 : Edges.card = 1 := by omega
      obtain ⟨J0, hJ0_eq⟩ := card_eq_one.mp hEeq1
      have hJ0E : J0 ∈ Edges := hJ0_eq ▸ mem_singleton_self J0
      have hJ0C : J0 ∈ Comps := (mem_filter.mp hJ0E).1
      have hJ0c : J0.card = 2 := (mem_filter.mp hJ0E).2
      obtain ⟨p0, q0, hp0R, hq0R, hpq0, P0, hP0sp, hP0J0, hP02, hP0ne, hp0P, hq0P⟩ :=
        exists_interior_ear_of_nonsingleton_comp h2c hRS (by omega) hJ0C (by omega)
      let Sing := W \ J0
      have hSing_card : Sing.card = 5 := by
        have := card_sdiff_add_card_eq_card (componentsIn_subset hJ0C); dsimp only [Sing]; omega
      have hSing_indep : ∀ u ∈ Sing, ∀ v ∈ Sing, ¬ G.Adj u v := by
        intro u hu v hv huv
        let J := compIn G W u
        have hJC : J ∈ Comps := mem_image_of_mem _ (mem_sdiff.mp hu).1
        have huJ : u ∈ J := mem_compIn_self (mem_sdiff.mp hu).1
        have hvJ : v ∈ J := mem_filter.mpr ⟨(mem_sdiff.mp hv).1, reachableIn_of_adj (mem_sdiff.mp hu).1 (mem_sdiff.mp hv).1 huv⟩
        have hJ2 : 2 ≤ J.card := by
          have hsub : ({u, v} : Finset V) ⊆ J := fun z hz => by
            rcases mem_insert.mp hz with rfl | hz'; exact huJ; exact (mem_singleton.mp hz') ▸ hvJ
          exact (card_pair huv.ne).symm ▸ card_le_card hsub
        rcases hJ_le2 J hJC with h1 | h2
        · omega
        · have hJE : J ∈ Edges := mem_filter.mpr ⟨hJC, h2⟩
          rw [hJ0_eq, mem_singleton] at hJE
          exact (mem_sdiff.mp hu).2 (hJE ▸ huJ)
      have hSing_sum : 14 ≤ ∑ w ∈ Sing, degIn G R w := by
        have hJ0_le6 : edgeCountIn G J0 + crossEdges G J0 R ≤ 6 := by
          have := hJ_cap J0 hJ0C; omega
        have hEW_eq : edgeCountIn G W = edgeCountIn G J0 := by
          have hsp := edgeCountIn_union_disjoint G (disjoint_sdiff : Disjoint J0 Sing)
          rw [union_sdiff_of_subset (componentsIn_subset hJ0C)] at hsp
          have hES0 : edgeCountIn G Sing = 0 := (edgeCountIn_eq_zero_iff G Sing).mpr hSing_indep
          have hcross0 : crossEdges G J0 Sing = 0 := (crossEdges_eq_zero_iff G J0 Sing).mpr fun a ha b hb hab =>
            (mem_sdiff.mp hb).2 (componentsIn_no_edge_out hJ0C ha (mem_sdiff.mp hb).1 hab)
          dsimp only [Sing] at hES0 hcross0; omega
        have hCR_eq : crossEdges G W R = crossEdges G J0 R + crossEdges G Sing R := by
          rw [crossEdges_eq_sum_degIn, crossEdges_eq_sum_degIn, crossEdges_eq_sum_degIn,
            ← sum_union (disjoint_sdiff : Disjoint J0 Sing), union_sdiff_of_subset (componentsIn_subset hJ0C)]
        rw [← crossEdges_eq_sum_degIn]; omega
      have hex_w : ∃ w ∈ Sing, 3 ≤ degIn G R w := by
        by_contra hno; push Not at hno
        have hle : ∑ w ∈ Sing, degIn G R w ≤ 10 := by
          calc ∑ w ∈ Sing, degIn G R w ≤ ∑ _w ∈ Sing, 2 := sum_le_sum fun w hw => by have := hno w hw; omega
            _ = 10 := by rw [sum_const, smul_eq_mul, hSing_card]
        omega
      obtain ⟨w, hwSing, hw3⟩ := hex_w
      have hdiff_pos : 0 < ((R.filter (G.Adj w)) \ {p0, q0}).card := by
        have h1 := card_sdiff_add_card_inter (R.filter (G.Adj w)) {p0, q0}
        have h2 : ((R.filter (G.Adj w)) ∩ {p0, q0}).card ≤ 2 :=
          (card_le_card inter_subset_right).trans (by rw [card_pair hpq0])
        unfold degIn at hw3; omega
      obtain ⟨u, hu⟩ := card_pos.mp hdiff_pos
      have huR : u ∈ R := (mem_filter.mp (mem_sdiff.mp hu).1).1
      have hwu : G.Adj w u := (mem_filter.mp (mem_sdiff.mp hu).1).2
      have hu_not : u ∉ ({p0, q0} : Finset V) := (mem_sdiff.mp hu).2
      obtain ⟨v, hv⟩ := card_pos.mp (show 0 < ((R.filter (G.Adj w)).erase u).card by
        rw [card_erase_of_mem (mem_sdiff.mp hu).1]; unfold degIn at hw3; omega)
      have hvu : v ≠ u := ne_of_mem_erase hv
      have hvR : v ∈ R := (mem_filter.mp (mem_of_mem_erase hv)).1
      have hwv : G.Adj w v := (mem_filter.mp (mem_of_mem_erase hv)).2
      have hdiff_pair : ({p0, q0} : Finset V) ≠ {u, v} := fun h => hu_not (h ▸ mem_insert_self _ _)
      have hcyc := C12Rooted16_clique_insert_two_ears hRS (by omega) hRcl hp0R hq0R hpq0 huR hvR hvu.symm hdiff_pair
        hP0sp ⟨List.nodup_singleton w, List.isChain_singleton w⟩
        (fun x hx => (mem_sdiff.mp (componentsIn_subset hJ0C (hP0J0 x hx))).1)
        (fun x hx => (List.mem_singleton.mp hx) ▸ (mem_sdiff.mp (mem_sdiff.mp hwSing).1).1)
        hP0ne (List.cons_ne_nil _ _)
        (fun x hx => (mem_sdiff.mp (componentsIn_subset hJ0C (hP0J0 x hx))).2)
        (fun x hx => (List.mem_singleton.mp hx) ▸ (mem_sdiff.mp (mem_sdiff.mp hwSing).1).2)
        (fun x hx1 hx2 => (mem_sdiff.mp hwSing).2 ((List.mem_singleton.mp hx2) ▸ hP0J0 x hx1))
        hp0P hq0P hwu.symm hwv
      exact hnoLong _ (by simp [hR9]; omega) hcyc

/-- Paper §8.4, Branch 1: exterior singleton `{x}` off longest cycle `C` (`c = 10` or `c = 11`)
    with 5 cycle ports yields `RootedOutcome16 G S r`. -/
lemma rooted_of_exterior_singleton [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} (hS : S.card = 16) (h2c : IsTwoConnectedOn G S) (hE : 56 ≤ edgeCountIn G S)
    {c : ℕ} {C : Fin c → V} (hc1011 : c = 10 ∨ c = 11)
    (hinj : Function.Injective C) (hCmem : ∀ i, C i ∈ S)
    (hCadj : ∀ i : Fin c, G.Adj (C i) (C ⟨(i.val + 1) % c, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩))
    (hmax : ∀ L, c < L → ¬ HasCycleIn G S L)
    {x : V} (hxS : x ∈ S) (hxNC : ∀ i : Fin c, x ≠ C i)
    {Uidx : Finset (Fin c)} (hUcard : Uidx.card = 5)
    (hUadj : ∀ i : Fin c, G.Adj x (C i) ↔ i ∈ Uidx)
    (r : V) (hr : r ∈ S) :
    RootedOutcome16 G S r := by
  let U : Finset V := Uidx.image C
  let Comps := componentsIn G (S \ U)
  let Nontriv := Comps.filter (fun J => 2 ≤ J.card)
  have hfps := five_port_singleton_structure h2c hc1011 hinj hCmem hCadj hmax
    hxS hxNC hUcard hUadj
  change U ⊆ S ∧ U.card = 5 ∧
    (∀ J ∈ Comps, J.card = 1 ∨ J.card = 2 ∨
      (3 ≤ J.card ∧ ∃ ctr ∈ J, ∃ w0 ∈ U,
        (∀ u ∈ J.erase ctr, G.Adj ctr u) ∧
        (∀ u ∈ J.erase ctr, ∀ v ∈ J.erase ctr, ¬ G.Adj u v) ∧
        (∀ u ∈ J.erase ctr, ∀ w ∈ U, G.Adj u w ↔ w = w0))) ∧
    (Nontriv.card = 0 → edgeCountIn G S ≤ 5 * S.card - 15) ∧
    (Nontriv.card = 1 → ∀ J ∈ Nontriv,
      (J.card = 2 → edgeCountIn G S ≤ 5 * S.card - 14) ∧
      (3 ≤ J.card → edgeCountIn G S + 3 * (J.card - 1) ≤ 5 * S.card - 15)) ∧
    (2 ≤ Nontriv.card → ∃ a ∈ U, ∃ b ∈ U, a ≠ b ∧
      (∀ J ∈ Nontriv, ∀ v ∈ J, ∀ w ∈ U, G.Adj v w → w = a ∨ w = b) ∧
      edgeCountIn G S + ∑ J ∈ Nontriv, (if J.card = 2 then 5 else 3 * J.card) ≤ 5 * S.card - 15) at hfps
  obtain ⟨hUS, hU5, hJclass, _, hnt1, hnt2⟩ := hfps
  have hSU11 : (S \ U).card = 11 := by have := card_sdiff_add_card_eq_card hUS; omega
  by_cases hnt_ge2 : 2 ≤ Nontriv.card
  · exfalso
    obtain ⟨_, _, _, _, _, _, hbd⟩ := hnt2 hnt_ge2
    have hge10 : 10 ≤ ∑ J ∈ Nontriv, (if J.card = 2 then 5 else 3 * J.card) := by
      have h5 : ∀ J ∈ Nontriv, 5 ≤ (if J.card = 2 then 5 else 3 * J.card) := fun J hJ => by
        have := (mem_filter.mp hJ).2; split_ifs <;> omega
      calc 10 ≤ 5 * Nontriv.card := by omega
        _ = ∑ _J ∈ Nontriv, 5 := by rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ _ := sum_le_sum h5
    omega
  · by_cases hnt0 : Nontriv.card = 0
    · have hE0 : edgeCountIn G (S \ U) = 0 := by
        rw [componentsIn_edgeCountIn_sum G (S \ U)]
        apply sum_eq_zero; intro J hJ
        have hJle1 : J.card ≤ 1 := by
          by_contra h2; push Not at h2
          have hpos : 0 < Nontriv.card := card_pos.mpr ⟨J, mem_filter.mpr ⟨hJ, h2⟩⟩
          omega
        have hmul : J.card * (J.card - 1) = 0 := by
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hJle1 with h | h <;> simp [h]
        have := edgeCountIn_le_choose_two G J; omega
      exact Or.inl (sparse10_of_eleven_edgeCount_le_one sdiff_subset hSU11 (by omega) r hr)
    · have hnt_eq1 : Nontriv.card = 1 := by omega
      obtain ⟨J, hJ_eq⟩ := card_eq_one.mp hnt_eq1
      have hJN : J ∈ Nontriv := hJ_eq ▸ mem_singleton_self J
      have hJC : J ∈ Comps := (mem_filter.mp hJN).1
      have hJ2 : 2 ≤ J.card := (mem_filter.mp hJN).2
      have hESU_eq : edgeCountIn G (S \ U) = edgeCountIn G J := by
        rw [componentsIn_edgeCountIn_sum G (S \ U), ← add_sum_erase Comps (edgeCountIn G) hJC]
        have h0 : ∑ K ∈ Comps.erase J, edgeCountIn G K = 0 := by
          apply sum_eq_zero; intro K hK
          have hK1 : K.card ≤ 1 := by
            by_contra h2; push Not at h2
            have hKN : K ∈ Nontriv := mem_filter.mpr ⟨mem_of_mem_erase hK, h2⟩
            rw [hJ_eq, mem_singleton] at hKN
            exact ne_of_mem_erase hK hKN
          have hmul : K.card * (K.card - 1) = 0 := by
            rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hK1 with h | h <;> simp [h]
          have := edgeCountIn_le_choose_two G K; omega
        omega
      rcases hJclass J hJC with h1 | h2 | ⟨hJ3, ctr, hctrJ, w0, hw0U, _, hleaf_ind, hleaf_port⟩
      · omega
      · have hEJ1 : edgeCountIn G J ≤ 1 := by
          have := edgeCountIn_le_choose_two G J; rw [h2] at this; omega
        exact Or.inl (sparse10_of_eleven_edgeCount_le_one sdiff_subset hSU11 (by omega) r hr)
      · have hbd := (hnt1 hnt_eq1 J hJN).2 hJ3
        have hJle4 : J.card ≤ 4 := by omega
        have hSU_no_off_ctr : ∀ a ∈ S \ U, ∀ b ∈ S \ U, a ≠ ctr → b ≠ ctr → ¬ G.Adj a b := by
          intro a ha b hb hac hbc hab
          let K := compIn G (S \ U) a
          have hKC : K ∈ Comps := mem_image_of_mem _ ha
          have haK : a ∈ K := mem_compIn_self ha
          have hbK : b ∈ K := mem_filter.mpr ⟨hb, reachableIn_of_adj ha hb hab⟩
          have hK2 : 2 ≤ K.card := by
            have hsub : ({a, b} : Finset V) ⊆ K := fun z hz => by
              rcases mem_insert.mp hz with rfl | hz'; exact haK; exact (mem_singleton.mp hz') ▸ hbK
            exact (card_pair hab.ne).symm ▸ card_le_card hsub
          have hKJ : K = J := by
            have hKN : K ∈ Nontriv := mem_filter.mpr ⟨hKC, hK2⟩
            rw [hJ_eq, mem_singleton] at hKN; exact hKN
          rw [hKJ] at haK hbK
          exact hleaf_ind a (mem_erase.mpr ⟨hac, haK⟩) b (mem_erase.mpr ⟨hbc, hbK⟩) hab
        by_cases hJ3eq : J.card = 3
        · have hdeg_ctr : degIn G (S \ U) ctr ≤ 2 := by
            have hsub : (S \ U).filter (G.Adj ctr) ⊆ J.erase ctr := fun v hv => by
              obtain ⟨hvSU, hcv⟩ := mem_filter.mp hv
              exact mem_erase.mpr ⟨hcv.ne.symm, componentsIn_no_edge_out hJC hctrJ hvSU hcv⟩
            unfold degIn; exact (card_le_card hsub).trans (by rw [card_erase_of_mem hctrJ, hJ3eq])
          exact Or.inl (sparse10_of_eleven_star sdiff_subset hSU11 (componentsIn_subset hJC hctrJ)
            hSU_no_off_ctr hdeg_ctr r hr)
        · have hJ4 : J.card = 4 := by omega
          let L := J.erase ctr
          have hL3 : L.card = 3 := by rw [card_erase_of_mem hctrJ, hJ4]
          by_cases hr_uc : r ∈ U ∨ r = ctr
          · let T := (S \ U).erase ctr
            have hTsub : T ⊆ S.erase r := fun x hx => by
              have hxne : x ≠ ctr := ne_of_mem_erase hx
              have hxSU : x ∈ S \ U := mem_of_mem_erase hx
              refine mem_erase.mpr ⟨fun h => ?_, (mem_sdiff.mp hxSU).1⟩
              rcases hr_uc with hrU | rfl
              · exact (mem_sdiff.mp hxSU).2 (h ▸ hrU)
              · exact hxne h
            have hT10 : T.card = 10 := by rw [card_erase_of_mem (componentsIn_subset hJC hctrJ), hSU11]
            have hTE0 : edgeCountIn G T = 0 := (edgeCountIn_eq_zero_iff G T).mpr fun a ha b hb =>
              hSU_no_off_ctr a (mem_of_mem_erase ha) b (mem_of_mem_erase hb) (ne_of_mem_erase ha) (ne_of_mem_erase hb)
            exact Or.inl (sparse10_of_edgeCount_le_one hTsub hT10 (by omega))
          · push Not at hr_uc
            by_cases hrL : r ∈ L
            · let T := (S \ U).erase r
              have hrSU : r ∈ S \ U := componentsIn_subset hJC (mem_of_mem_erase hrL)
              have hTsub : T ⊆ S.erase r := erase_subset_erase r sdiff_subset
              have hT10 : T.card = 10 := by rw [card_erase_of_mem hrSU, hSU11]
              have hctrT : ctr ∈ T := mem_erase.mpr ⟨hr_uc.2.symm, componentsIn_subset hJC hctrJ⟩
              have hctr_le2 : degIn G T ctr ≤ 2 := by
                have hsub : T.filter (G.Adj ctr) ⊆ L.erase r := fun v hv => by
                  obtain ⟨hvT, hcv⟩ := mem_filter.mp hv
                  have hvJ : v ∈ J := componentsIn_no_edge_out hJC hctrJ (mem_of_mem_erase hvT) hcv
                  exact mem_erase.mpr ⟨ne_of_mem_erase hvT, mem_erase.mpr ⟨hcv.ne.symm, hvJ⟩⟩
                unfold degIn; exact (card_le_card hsub).trans (by rw [card_erase_of_mem hrL, hL3])
              exact Or.inl ⟨T, ctr, hctrT, hTsub, hT10,
                fun a ha b hb hac hbc => hSU_no_off_ctr a (mem_of_mem_erase ha) b (mem_of_mem_erase hb) hac hbc,
                hctr_le2⟩
            · let A0 := ((S.erase r) \ L) \ {ctr, w0}
              have hLsub : L ⊆ S.erase r := fun x hx =>
                mem_erase.mpr ⟨fun h => hrL (h ▸ hx), (mem_sdiff.mp (componentsIn_subset hJC (mem_of_mem_erase hx))).1⟩
              have hA0card : 9 ≤ A0.card := by
                have hSr : (S.erase r).card = 15 := by rw [card_erase_of_mem hr, hS]
                have h1 : ((S.erase r) \ L).card = 12 := by
                  have := card_sdiff_add_card_eq_card hLsub; omega
                have h2 := card_sdiff_add_card_inter ((S.erase r) \ L) {ctr, w0}
                have h3 : (((S.erase r) \ L) ∩ {ctr, w0}).card ≤ 2 :=
                  (card_le_card inter_subset_right).trans card_le_two
                dsimp only [A0]; omega
              obtain ⟨A, hAA0, hA9⟩ := exists_subset_card_eq hA0card
              refine Or.inr ⟨A, L, hAA0.trans (sdiff_subset.trans sdiff_subset), hLsub,
                disjoint_sdiff_self_left.mono_left (hAA0.trans sdiff_subset), Or.inl ⟨hA9, hL3⟩, fun a ha l hl hal => ?_⟩
              have haS : a ∈ S := mem_of_mem_erase (mem_sdiff.mp (mem_sdiff.mp (hAA0 ha)).1).1
              have ha_ncw : a ∉ ({ctr, w0} : Finset V) := (mem_sdiff.mp (hAA0 ha)).2
              have ha_nL : a ∉ L := (mem_sdiff.mp (mem_sdiff.mp (hAA0 ha)).1).2
              by_cases haU : a ∈ U
              · exact ha_ncw (mem_insert_of_mem (mem_singleton.mpr ((hleaf_port l hl a haU).mp hal.symm)))
              · have haJ : a ∈ J := componentsIn_no_edge_out hJC (mem_of_mem_erase hl)
                  (mem_sdiff.mpr ⟨haS, haU⟩) hal.symm
                exact ha_ncw (mem_insert.mpr (Or.inl (by
                  by_contra hne; exact ha_nL (mem_erase.mpr ⟨hne, haJ⟩))))

/-- Paper §8.4, Branch 2: exterior `K_4` component `H` off longest cycle `C` (`c = 10` or `c = 11`)
    with two ports at cyclic distance 5 yields `RootedOutcome16 G S r`. -/
lemma rooted_of_exterior_K4 [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S F : Finset V} (hS : S.card = 16) (hFS : F ⊆ S)
    {c : ℕ} {C : Fin c → V} (hc1011 : c = 10 ∨ c = 11)
    (hinj : Function.Injective C) (hCmem : ∀ i, C i ∈ S)
    (hCadj : ∀ i : Fin c, G.Adj (C i) (C ⟨(i.val + 1) % c, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩))
    (hmax : ∀ L, c < L → ¬ HasCycleIn G S L)
    {H : Finset V} (hH : H ∈ componentsIn G (F \ univ.image C))
    (hH4 : H.card = 4) (hHcl : ∀ u ∈ H, ∀ v ∈ H, u ≠ v → G.Adj u v)
    {i1 i2 : Fin c} (hdist5 : cycDist c i1 i2 = 5)
    (hHadj : ∀ v ∈ H, ∀ i : Fin c, G.Adj v (C i) ↔ i = i1 ∨ i = i2)
    (r : V) (hr : r ∈ S) :
    RootedOutcome16 G S r := by
  have hc3 : 3 ≤ c := by omega
  have h12 : i1 ≠ i2 := fun h => by rw [h, cycDist_self] at hdist5; omega
  let p := C i1
  let q := C i2
  have hpq : p ≠ q := fun h => h12 (hinj h)
  have hpS : p ∈ S := hCmem i1
  have hqS : q ∈ S := hCmem i2
  obtain ⟨P1, P2, h1ne, h2ne, h1sp, h2sp, h1img, h2img, h1memS, h2memS, h1len, h2len,
    h1hd, h1last, h2hd, h2last, h12int⟩ := cycle_to_two_pq_arcs hc3 hinj hCmem hCadj h12
  have hd_ge5 : 5 ≤ cycFwd c i1 i2 ∧ 5 ≤ c - cycFwd c i1 i2 := by
    have hcd : cycDist c i1 i2 = min (cycFwd c i1 i2) (c - cycFwd c i1 i2) := by
      unfold cycDist
      have hadd := cycFwd_add_rev h12
      rw [show cycFwd c i2 i1 = c - cycFwd c i1 i2 by omega]
    rw [hcd] at hdist5; omega
  let HL := H.toList
  have hHLlen : HL.length = 4 := by rw [length_toList, hH4]
  have hHLnd : HL.Nodup := nodup_toList H
  have hHLne : HL ≠ [] := by intro h; rw [h] at hHLlen; simp at hHLlen
  have hH_offC : ∀ v ∈ H, v ∉ univ.image C := fun v hv => (mem_sdiff.mp (componentsIn_subset hH hv)).2
  have hH_subS : ∀ v ∈ H, v ∈ S := fun v hv => hFS (mem_sdiff.mp (componentsIn_subset hH hv)).1
  let P3 : List V := (p :: HL) ++ [q]
  have h3len : P3.length = 6 := by simp [P3, hHLlen]
  have h3ne : P3 ≠ [] := by simp [P3]
  have h3hd : P3.head h3ne = p := rfl
  have h3last : P3.getLast h3ne = q := by simp [P3]
  have h3sp : IsSimplePath G P3 := by
    have hp_not_HL : p ∉ HL := fun h => hH_offC p (mem_toList.mp h) (mem_image_of_mem C (mem_univ i1))
    have hq_not_HL : q ∉ HL := fun h => hH_offC q (mem_toList.mp h) (mem_image_of_mem C (mem_univ i2))
    have hnd3 : P3.Nodup := by
      dsimp only [P3]; rw [List.nodup_append]
      refine ⟨List.nodup_cons.mpr ⟨hp_not_HL, hHLnd⟩, List.nodup_singleton q, fun a ha b hb hEq => ?_⟩
      rw [List.mem_singleton.mp hb] at hEq; subst hEq
      rcases List.mem_cons.mp ha with h | h; exact hpq h.symm; exact hq_not_HL h
    have hHLch : HL.IsChain G.Adj := List.isChain_iff_getElem.mpr fun k hk => by
      have hne : HL[k]'(by omega) ≠ HL[k + 1]'hk := fun hEq => by
        have := (List.nodup_iff_injective_getElem.mp hHLnd)
          (a₁ := ⟨k, by omega⟩) (a₂ := ⟨k + 1, hk⟩) hEq
        have hv := congrArg Fin.val this; dsimp only at hv; omega
      exact hHcl _ (mem_toList.mp (List.getElem_mem _)) _ (mem_toList.mp (List.getElem_mem _)) hne
    have hpHL : (p :: HL).IsChain G.Adj := by
      rw [List.isChain_cons]
      exact ⟨fun y hy => by
        rw [List.head?_eq_some_head hHLne, Option.mem_def, Option.some.injEq] at hy
        rw [← hy]
        exact ((hHadj _ (mem_toList.mp (List.head_mem hHLne)) i1).mpr (Or.inl rfl)).symm, hHLch⟩
    have hch3 : P3.IsChain G.Adj := by
      dsimp only [P3]; rw [List.isChain_append]
      refine ⟨hpHL, List.isChain_singleton q, fun a ha b hb => ?_⟩
      rw [List.getLast?_eq_some_getLast (List.cons_ne_nil p HL), Option.mem_def, Option.some.injEq] at ha
      rw [List.head?_singleton, Option.mem_def, Option.some.injEq] at hb
      rw [← ha, List.getLast_cons hHLne, ← hb]
      exact (hHadj _ (mem_toList.mp (List.getLast_mem hHLne)) i2).mpr (Or.inr rfl)
    exact ⟨hnd3, hch3⟩
  have h3memS : ∀ x ∈ P3, x ∈ S := fun x hx => by
    simp only [P3, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with (rfl | hxH) | rfl; exact hpS; exact hH_subS x (mem_toList.mp hxH); exact hqS
  have h3int_H : ∀ k : Fin P3.length, 0 < k.val → k.val + 1 < P3.length → P3[k] ∈ H := by
    rintro ⟨kv, hkv⟩ hk0 hkl
    have hkl' : kv + 1 < 6 := h3len ▸ hkl
    cases kv with
    | zero => dsimp only at hk0; omega
    | succ m =>
      have hm : m < HL.length := by omega
      have hget : P3[m + 1]'hkv = HL[m]'hm := by
        change ((p :: HL) ++ [q])[m + 1]'hkv = HL[m]'hm
        rw [List.getElem_append_left (by simp [hHLlen]; omega)]
        rfl
      change P3[m + 1]'hkv ∈ H
      rw [hget]; exact mem_toList.mp (List.getElem_mem hm)
  have h13int : ∀ (a : Fin P1.length) (b : Fin P3.length),
      0 < a.val → a.val + 1 < P1.length → 0 < b.val → b.val + 1 < P3.length → P1[a] ≠ P3[b] :=
    fun a b _ _ hb0 hbl hEq => hH_offC _ (h3int_H b hb0 hbl) (hEq ▸ h1img _ (List.getElem_mem a.isLt))
  have h23int : ∀ (a : Fin P2.length) (b : Fin P3.length),
      0 < a.val → a.val + 1 < P2.length → 0 < b.val → b.val + 1 < P3.length → P2[a] ≠ P3[b] :=
    fun a b _ _ hb0 hbl hEq => hH_offC _ (h3int_H b hb0 hbl) (hEq ▸ h2img _ (List.getElem_mem a.isLt))
  refine outcome_of_three_pq_no_crossing hS hpS hqS hpq h1sp h2sp h3sp h1memS h2memS h3memS
    (by omega) (by omega) (by omega) h1ne h2ne h3ne h1hd h1last h2hd h2last h3hd h3last
    h12int h13int h23int (fun R hRne hRsp hRmem hR2 hRint hRends => ?_) r hr
  rcases hRends with ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩
  · obtain ⟨Q, hQne, hQsp, hQmemS, hQhd, hQlast, hQlen, _, _, hQC⟩ :=
      clean_crossing_to_third_avoiding_pq h1sp h2sp (by omega) (by omega) h1ne h2ne h3ne
        h1hd h1last h2hd h2last h1memS h2memS h12int h13int h23int hRne hRsp hRmem hR2 hRint hA hB
    exact hmax _ (by omega) (cycle_of_two_pq_paths hQsp h3sp hQmemS h3memS (by omega) (by omega)
      hQne h3ne hQhd hQlast h3hd h3last hQC)
  · obtain ⟨Q, hQne, hQsp, hQmemS, hQhd, hQlast, hQlen, _, _, hQC⟩ :=
      clean_crossing_to_third_avoiding_pq h1sp h3sp (by omega) (by omega) h1ne h3ne h2ne
        h1hd h1last h3hd h3last h1memS h3memS h13int h12int
        (fun i j hi0 hil hj0 hjl => (h23int j i hj0 hjl hi0 hil).symm)
        hRne hRsp hRmem hR2
        (fun k hk0 hkl => ⟨(hRint k hk0 hkl).1, (hRint k hk0 hkl).2.2, (hRint k hk0 hkl).2.1⟩) hA hB
    exact hmax _ (by omega) (cycle_of_two_pq_paths hQsp h2sp hQmemS h2memS (by omega) (by omega)
      hQne h2ne hQhd hQlast h2hd h2last hQC)
  · obtain ⟨Q, hQne, hQsp, hQmemS, hQhd, hQlast, hQlen, _, _, hQC⟩ :=
      clean_crossing_to_third_avoiding_pq h2sp h3sp (by omega) (by omega) h2ne h3ne h1ne
        h2hd h2last h3hd h3last h2memS h3memS h23int
        (fun i j hi0 hil hj0 hjl => (h12int j i hj0 hjl hi0 hil).symm)
        (fun i j hi0 hil hj0 hjl => (h13int j i hj0 hjl hi0 hil).symm)
        hRne hRsp hRmem hR2
        (fun k hk0 hkl => ⟨(hRint k hk0 hkl).2.1, (hRint k hk0 hkl).2.2, (hRint k hk0 hkl).1⟩) hA hB
    exact hmax _ (by omega) (cycle_of_two_pq_paths hQsp h1sp hQmemS h1memS (by omega) (by omega)
      hQne h1ne hQhd hQlast h1hd h1last hQC)

/-- Paper §8.4: if a longest cycle `C` (`3 <= c <= 11`) of `G` misses at least one vertex of the
    5-core `F` (`degIn G F v >= 5`), then `RootedOutcome16 G S r` holds for every `r ∈ S`. -/
lemma rooted_of_longest_cycle_missing_F [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S F : Finset V} (hS : S.card = 16) (h2c : IsTwoConnectedOn G S)
    (hE : 56 ≤ edgeCountIn G S) (hFS : F ⊆ S) (hFdeg : ∀ v ∈ F, 5 ≤ degIn G F v)
    {c : ℕ} {C : Fin c → V} (hc3 : 3 ≤ c) (hc11 : c ≤ 11)
    (hinj : Function.Injective C) (hCmem : ∀ i, C i ∈ S)
    (hCadj : ∀ i : Fin c, G.Adj (C i) (C ⟨(i.val + 1) % c, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩))
    (hmax : ∀ L, c < L → ¬ HasCycleIn G S L)
    (hmiss : ¬ F ⊆ univ.image C) (r : V) (hr : r ∈ S) :
    RootedOutcome16 G S r := by
  obtain ⟨x0, hx0F, hx0NC⟩ := not_subset.mp hmiss
  let H := compIn G (F \ univ.image C) x0
  have hH : H ∈ componentsIn G (F \ univ.image C) :=
    mem_image_of_mem _ (mem_sdiff.mpr ⟨hx0F, hx0NC⟩)
  rcases deg4_deletion_exterior_classification h2c hFS hFdeg hc3 hc11 hinj hCmem hCadj hmax hH with
    ⟨_, hc1011, x, hHx, Uidx, hUcard, hUadj, _⟩ |
    ⟨hH4, hc1011, hHcl, i1, i2, hdist5, _, _, hHadj⟩
  · have hxH : x ∈ H := hHx ▸ mem_singleton_self x
    have hxF : x ∈ F := (mem_sdiff.mp (componentsIn_subset hH hxH)).1
    have hxNC : ∀ i : Fin c, x ≠ C i := fun i h =>
      (mem_sdiff.mp (componentsIn_subset hH hxH)).2 (h ▸ mem_image_of_mem C (mem_univ i))
    exact rooted_of_exterior_singleton hS h2c hE hc1011 hinj hCmem hCadj hmax (hFS hxF) hxNC hUcard hUadj r hr
  · exact rooted_of_exterior_K4 hS hFS hc1011 hinj hCmem hCadj hmax hH hH4 hHcl hdist5 hHadj r hr

end DeletionAndExterior

/-! ## Section 4: Core Sizes 11, 10, and 9 (Paper §8.5, §8.6) -/

section Core11_10_9

/-- Index congruence for functions on `Fin n`. -/
lemma fin_fun_congr {α : Type*} {n : ℕ} (f : Fin n → α) {x y : ℕ} (hx : x < n) (hy : y < n)
    (h : x = y) : f ⟨x, hx⟩ = f ⟨y, hy⟩ := by subst h; rfl

/-- Reverse-orientation version of `gap_exchange_edge_forbidden`:
    if `y` outside `C` sees `C q1` and `C (q2 % c)` with `0 < a < q1 < b < q2 <= c`,
    `(q1 - a) + (q2 - b) <= 3`, every vertex in `(a < k < q1) ∨ (b < k < q2)` lies in `F`,
    and `G.Adj (C a) (C b)`, contradiction. -/
lemma gap_exchange_rev [DecidableEq V] {G : SimpleGraph V} {S F : Finset V}
    {c : ℕ} (hc3 : 3 ≤ c) {C : Fin c → V} (hinj : Function.Injective C)
    (hCmem : ∀ i, C i ∈ S)
    (hCadj : ∀ i : Fin c, G.Adj (C i) (C ⟨(i.val + 1) % c, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩))
    (hmax : ∀ L, c < L → ¬ HasCycleIn G S L)
    (hno_omit : ∀ m ∈ F, ∀ L, c ≤ L → ¬ HasCycleIn G (S.erase m) L)
    {y : V} (hyS : y ∈ S) (hyNC : ∀ r : Fin c, y ≠ C r)
    {a q1 b q2 : ℕ} (ha0 : 0 < a) (haq1 : a < q1) (hq1b : q1 < b) (hbq2 : b < q2) (hq2c : q2 ≤ c)
    (hyq1 : G.Adj y (C ⟨q1, by omega⟩)) (hyq2 : G.Adj y (C ⟨q2 % c, Nat.mod_lt _ (by omega)⟩))
    (hsum : (q1 - a) + (q2 - b) ≤ 3)
    (hdispF : ∀ k : Fin c, (a < k.val ∧ k.val < q1) ∨ (b < k.val ∧ k.val < q2) → C k ∈ F)
    (hab : G.Adj (C ⟨a, by omega⟩) (C ⟨b, by omega⟩)) : False := by
  -- Rotate by 1 so `q2 <= c` maps to `q2 - 1 < c`, then reverse!
  obtain ⟨hinjR, hmemR, hadjR⟩ := HasCycleIn.rotate (by omega) hinj hCmem hCadj 1
  let CR : Fin c → V := fun i => C ⟨(i.val + 1) % c, Nat.mod_lt _ (by omega)⟩
  let C' : Fin c → V := fun i => CR ⟨c - 1 - i.val, by omega⟩
  have hinj' : Function.Injective C' := fun i j hEq => by
    have := congrArg Fin.val (hinjR hEq); dsimp only at this; exact Fin.ext (by omega)
  have hmem' : ∀ i, C' i ∈ S := fun i => hmemR _
  have hadj' : ∀ i : Fin c, G.Adj (C' i) (C' ⟨(i.val + 1) % c, Nat.mod_lt _ (by omega)⟩) := fun i => by
    dsimp only [C']
    by_cases hlast : i.val + 1 < c
    · have hst := (hadjR ⟨c - 1 - (i.val + 1), by omega⟩).symm
      convert hst using 2
      · apply Fin.ext; dsimp only
        rw [show c - 1 - (i.val + 1) + 1 = c - 1 - i.val by omega, Nat.mod_eq_of_lt (by omega)]
      · apply Fin.ext; dsimp only; rw [Nat.mod_eq_of_lt hlast]
    · have hi : i.val = c - 1 := by have := i.isLt; omega
      have hmod : (i.val + 1) % c = 0 := by rw [show i.val + 1 = c by omega, Nat.mod_self]
      have hst := (hadjR ⟨c - 1, by omega⟩).symm
      convert hst using 2
      · apply Fin.ext; dsimp only; rw [hi, Nat.sub_self, show c - 1 + 1 = c by omega, Nat.mod_self]
      · apply Fin.ext; dsimp only; rw [hmod, Nat.sub_zero]
  have hyNC' : ∀ r : Fin c, y ≠ C' r := fun r => hyNC _
  have hCR_eq : ∀ (t : ℕ) (ht0 : 0 < t) (htc : t ≤ c), CR ⟨t - 1, by omega⟩ = C ⟨t % c, Nat.mod_lt _ (by omega)⟩ := fun t ht0 htc => by
    dsimp only [CR]; congr 1; apply Fin.ext; dsimp only; rw [show t - 1 + 1 = t by omega]
  have hC'_val : ∀ (t : ℕ) (ht0 : 0 < t) (htc : t ≤ c), C' ⟨c - t, by omega⟩ = C ⟨t % c, Nat.mod_lt _ (by omega)⟩ := fun t ht0 htc => by
    dsimp only [C']
    have hidx : (⟨c - 1 - (c - t), by omega⟩ : Fin c) = ⟨t - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [hidx, hCR_eq t ht0 htc]
  have hp1_eq : C' ⟨c - q2, by omega⟩ = C ⟨q2 % c, Nat.mod_lt _ (by omega)⟩ := hC'_val q2 (by omega) hq2c
  have hb_eq : C' ⟨c - b, by omega⟩ = C ⟨b, by omega⟩ := by
    rw [hC'_val b (by omega) (by omega)]; congr 1; apply Fin.ext; exact Nat.mod_eq_of_lt (by omega)
  have hp2_eq : C' ⟨c - q1, by omega⟩ = C ⟨q1, by omega⟩ := by
    rw [hC'_val q1 (by omega) (by omega)]; congr 1; apply Fin.ext; exact Nat.mod_eq_of_lt (by omega)
  have ha_eq : C' ⟨c - a, by omega⟩ = C ⟨a, by omega⟩ := by
    rw [hC'_val a ha0 (by omega)]; congr 1; apply Fin.ext; exact Nat.mod_eq_of_lt (by omega)
  refine gap_exchange_edge_forbidden (C := C') hinj' hmem' hadj' hmax hno_omit hyS hyNC'
    (p1 := c - q2) (a := c - b) (p2 := c - q1) (b := c - a)
    (by omega) (by omega) (by omega) (by omega)
    (hp1_eq.symm ▸ hyq2) (hp2_eq.symm ▸ hyq1) (by omega) ?_ (hb_eq.symm ▸ ha_eq.symm ▸ hab.symm)
  intro k hk
  have hk_lt := k.isLt
  have ht_pos : 0 < c - k.val := by omega
  have ht_lt : c - k.val < c := by omega
  have hCk : C' k = C ⟨c - k.val, ht_lt⟩ := by
    have hk_eq : k = ⟨c - (c - k.val), by omega⟩ := Fin.ext (by dsimp only; omega)
    conv_lhs => rw [hk_eq]
    rw [hC'_val (c - k.val) ht_pos (by omega)]
    congr 1; apply Fin.ext; exact Nat.mod_eq_of_lt ht_lt
  rw [hCk]
  exact hdispF ⟨c - k.val, ht_lt⟩ (by dsimp only; omega)

/-- Helper: on a cycle `C : Fin c -> V` (`3 <= c`), an exterior vertex `y` seeing `C i` and `C j`
    (`i ≠ j`) with `C ((i+1)%c) ∈ F` and `C ((j+1)%c) ∈ F` (in particular when `F = univ.image C`)
    has `3 <= cycDist c i j`. -/
lemma exterior_vertex_port_dist_ge_three [DecidableEq V] {G : SimpleGraph V} {S F : Finset V}
    {c : ℕ} (hc3 : 3 ≤ c) {C : Fin c → V} (hinj : Function.Injective C)
    (hCmem : ∀ i, C i ∈ S)
    (hCadj : ∀ i : Fin c, G.Adj (C i) (C ⟨(i.val + 1) % c, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩))
    (hmax : ∀ L, c < L → ¬ HasCycleIn G S L)
    (hno_omit : ∀ m ∈ F, ∀ L, c ≤ L → ¬ HasCycleIn G (S.erase m) L)
    {y : V} (hyS : y ∈ S) (hyNC : ∀ r : Fin c, y ≠ C r)
    {i j : Fin c} (hij : i ≠ j) (hyi : G.Adj y (C i)) (hyj : G.Adj y (C j))
    (hiF : C ⟨(i.val + 1) % c, Nat.mod_lt _ (by omega)⟩ ∈ F)
    (hjF : C ⟨(j.val + 1) % c, Nat.mod_lt _ (by omega)⟩ ∈ F) :
    3 ≤ cycDist c i j := by
  have h2 : 2 ≤ cycDist c i j := by
    have hCiCj : C i ≠ C j := fun h => hij (hinj h)
    have hPsp : IsSimplePath G [C i, y, C j] :=
      ⟨by simp [hyNC j, hCiCj, (hyNC i).symm],
        List.isChain_cons_cons.mpr ⟨hyi.symm, List.isChain_cons_cons.mpr ⟨hyj, List.isChain_singleton _⟩⟩⟩
    have hPmem : ∀ x ∈ [C i, y, C j], x ∈ S := fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl; exact hCmem i; exact hyS; exact hCmem j
    have hPint : ∀ k : Fin [C i, y, C j].length, 0 < k.val → k.val + 1 < [C i, y, C j].length →
        ∀ r : Fin c, [C i, y, C j][k] ≠ C r := by
      rintro ⟨kv, hkv⟩ hk0 hkl r; dsimp only at hk0 hkl
      cases kv with | zero => omega | succ m => cases m with | zero => exact hyNC r | succ _ => simp at hkl; omega
    simpa using ear_length_le_cycDist hc3 hinj hCmem hCadj hmax hij hPsp hPmem (by simp)
      (List.cons_ne_nil _ _) rfl rfl hPint
  by_contra hlt
  have hd2 : cycDist c i j = 2 := by omega
  have hcheck_fwd : ∀ (a b : Fin c), a ≠ b → G.Adj y (C a) → G.Adj y (C b) →
      C ⟨(a.val + 1) % c, Nat.mod_lt _ (by omega)⟩ ∈ F → cycFwd c a b ≠ 2 := by
    intro a b hab hya hyb haF hfwd2
    have hCaCb : C a ≠ C b := fun h => hab (hinj h)
    have hPsp : IsSimplePath G [C a, y, C b] :=
      ⟨by simp [hyNC b, hCaCb, (hyNC a).symm],
        List.isChain_cons_cons.mpr ⟨hya.symm, List.isChain_cons_cons.mpr ⟨hyb, List.isChain_singleton _⟩⟩⟩
    have hPmem : ∀ x ∈ [C a, y, C b], x ∈ S := fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl; exact hCmem a; exact hyS; exact hCmem b
    have hPint : ∀ k : Fin [C a, y, C b].length, 0 < k.val → k.val + 1 < [C a, y, C b].length →
        ∀ r : Fin c, [C a, y, C b][k] ≠ C r := by
      rintro ⟨kv, hkv⟩ hk0 hkl r; dsimp only at hk0 hkl
      cases kv with | zero => omega | succ m => cases m with | zero => exact hyNC r | succ _ => simp at hkl; omega
    have hb_eq : C b = C ⟨(a.val + 2) % c, Nat.mod_lt _ (by omega)⟩ := by
      congr 1; apply Fin.ext; dsimp only
      have ha := a.isLt; have hb := b.isLt
      by_cases hle : a.val ≤ b.val
      · rw [cycFwd_eq_sub_of_le hle] at hfwd2
        rw [show a.val + 2 = b.val by omega, Nat.mod_eq_of_lt hb]
      · rw [cycFwd_eq_of_gt (by omega)] at hfwd2
        rw [show a.val + 2 = b.val + c by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hb]
    have hcyc := cycle_replace_arc_omitting hc3 hinj hCmem hCadj a 2 le_rfl (by omega)
      hPsp hPmem (by simp) (List.cons_ne_nil _ _) rfl (by simp [hb_eq]) hPint
    exact hno_omit _ haF _ (by simp; omega) hcyc
  unfold cycDist at hd2
  by_cases hle : cycFwd c i j ≤ cycFwd c j i
  · rw [min_eq_left hle] at hd2; exact hcheck_fwd i j hij hyi hyj hiF hd2
  · rw [min_eq_right (by omega)] at hd2; exact hcheck_fwd j i hij.symm hyj hyi hjF hd2

/-- Paper §8.5, Step 1: when `F = univ.image C` (`c = 11`, `degIn G F v >= 5`), no vertex `y ∈ S \ F`
    can have `>= 3` neighbors on `C`. -/
lemma f11_no_three_ports [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S F : Finset V} {C : Fin 11 → V}
    (hinj : Function.Injective C) (hCmem : ∀ i, C i ∈ S)
    (hCadj : ∀ i : Fin 11, G.Adj (C i) (C ⟨(i.val + 1) % 11, Nat.mod_lt _ (by omega)⟩))
    (hFeq : F = univ.image C) (hFdeg : ∀ v ∈ F, 5 ≤ degIn G F v)
    (hmax : ∀ L, 11 < L → ¬ HasCycleIn G S L)
    (hno_omit : ∀ m ∈ F, ∀ L, 11 ≤ L → ¬ HasCycleIn G (S.erase m) L)
    {y : V} (hyS : y ∈ S) (hyNF : y ∉ F) :
    degIn G F y ≤ 2 := by
  by_contra h3
  have hyNC : ∀ r : Fin 11, y ≠ C r := fun r h => hyNF (hFeq ▸ h ▸ mem_image_of_mem C (mem_univ r))
  have hCiF : ∀ i : Fin 11, C i ∈ F := fun i => hFeq ▸ mem_image_of_mem C (mem_univ i)
  let M : Finset (Fin 11) := univ.filter fun i => G.Adj y (C i)
  have hMcard : 3 ≤ M.card := by
    have hEq : F.filter (G.Adj y) = M.image C := by
      ext v; simp only [M, mem_filter, mem_image, mem_univ, true_and, hFeq]
      constructor
      · rintro ⟨⟨i, rfl⟩, hadj⟩; exact ⟨i, hadj, rfl⟩
      · rintro ⟨i, hadj, rfl⟩; exact ⟨⟨i, rfl⟩, hadj⟩
    have hdeg : degIn G F y = M.card := by unfold degIn; rw [hEq, card_image_of_injective _ hinj]
    omega
  -- Helper: rule out normalized `(3, 4, 4)` (`y` sees `C' 0, C' 3, C' 7`).
  have hno_344 : ∀ (C' : Fin 11 → V), Function.Injective C' → (∀ i, C' i ∈ S) →
      (∀ i : Fin 11, G.Adj (C' i) (C' ⟨(i.val + 1) % 11, Nat.mod_lt _ (by omega)⟩)) →
      F = univ.image C' →
      G.Adj y (C' ⟨0, by omega⟩) → G.Adj y (C' ⟨3, by omega⟩) → G.Adj y (C' ⟨7, by omega⟩) → False := by
    intro C' hinj' hmem' hadj' hFeq' h0 h3' h7
    have hyNC' : ∀ r : Fin 11, y ≠ C' r := fun r h => hyNF (hFeq' ▸ h ▸ mem_image_of_mem C' (mem_univ r))
    have hF' : ∀ r : Fin 11, C' r ∈ F := fun r => hFeq' ▸ mem_image_of_mem C' (mem_univ r)
    have hsub : F.filter (G.Adj (C' ⟨1, by omega⟩)) ⊆
        {C' ⟨0, by omega⟩, C' ⟨2, by omega⟩, C' ⟨3, by omega⟩, C' ⟨7, by omega⟩} := by
      intro v hv
      obtain ⟨hvF, hadj⟩ := mem_filter.mp hv
      rw [hFeq'] at hvF; obtain ⟨k, _, rfl⟩ := mem_image.mp hvF
      have hk := k.isLt
      have hne1 : k.val ≠ 1 := fun h => hadj.ne (congrArg C' (Fin.ext h.symm))
      have hbad : ∀ t : ℕ, (ht : t < 11) → k.val = t →
          ¬ G.Adj (C' ⟨1, by omega⟩) (C' ⟨t, ht⟩) → False := fun t ht hkt hno =>
        hno (by convert hadj using 2 <;> exact Fin.ext hkt.symm)
      by_cases h4 : k.val = 4
      · exact (hbad 4 (by omega) h4 (gap_exchange_edge_forbidden hinj' hmem' hadj' hmax hno_omit hyS hyNC'
          (p1 := 0) (a := 1) (p2 := 3) (b := 4) (by omega) (by omega) (by omega) (by omega) h0 h3' (by omega) (fun r _ => hF' r))).elim
      by_cases h5 : k.val = 5
      · exact (hbad 5 (by omega) h5 (gap_exchange_edge_forbidden hinj' hmem' hadj' hmax hno_omit hyS hyNC'
          (p1 := 0) (a := 1) (p2 := 3) (b := 5) (by omega) (by omega) (by omega) (by omega) h0 h3' (by omega) (fun r _ => hF' r))).elim
      by_cases h6 : k.val = 6
      · exact (hbad 6 (by omega) h6 (gap_exchange_rev (by omega) hinj' hmem' hadj' hmax hno_omit hyS hyNC'
          (a := 1) (q1 := 3) (b := 6) (q2 := 7) (by omega) (by omega) (by omega) (by omega) (by omega) h3' h7 (by omega) (fun r _ => hF' r))).elim
      by_cases h8 : k.val = 8
      · exact (hbad 8 (by omega) h8 (gap_exchange_edge_forbidden hinj' hmem' hadj' hmax hno_omit hyS hyNC'
          (p1 := 0) (a := 1) (p2 := 7) (b := 8) (by omega) (by omega) (by omega) (by omega) h0 h7 (by omega) (fun r _ => hF' r))).elim
      by_cases h9 : k.val = 9
      · exact (hbad 9 (by omega) h9 (gap_exchange_edge_forbidden hinj' hmem' hadj' hmax hno_omit hyS hyNC'
          (p1 := 0) (a := 1) (p2 := 7) (b := 9) (by omega) (by omega) (by omega) (by omega) h0 h7 (by omega) (fun r _ => hF' r))).elim
      by_cases h10 : k.val = 10
      · exact (hbad 10 (by omega) h10 (gap_exchange_rev (by omega) hinj' hmem' hadj' hmax hno_omit hyS hyNC'
          (a := 1) (q1 := 3) (b := 10) (q2 := 11) (by omega) (by omega) (by omega) (by omega) (by omega) h3' h0 (by omega) (fun r _ => hF' r))).elim
      have hcases : k.val = 0 ∨ k.val = 2 ∨ k.val = 3 ∨ k.val = 7 := by omega
      rcases hcases with h | h | h | h <;>
        simp [show k = ⟨_, by omega⟩ from Fin.ext h]
    have hdeg5 := hFdeg (C' ⟨1, by omega⟩) (hF' ⟨1, by omega⟩)
    have hle4 : degIn G F (C' ⟨1, by omega⟩) ≤ 4 := (card_le_card hsub).trans (by
      exact (card_insert_le _ _).trans (by
        have := card_insert_le (C' ⟨2, by omega⟩) {C' ⟨3, by omega⟩, C' ⟨7, by omega⟩}
        have := card_le_two (a := C' ⟨3, by omega⟩) (b := C' ⟨7, by omega⟩)
        omega))
    omega
  -- Helper: rule out normalized `(3, 3, 5)` (`y` sees `C' 0, C' 3, C' 6`).
  have hno_335 : ∀ (C' : Fin 11 → V), Function.Injective C' → (∀ i, C' i ∈ S) →
      (∀ i : Fin 11, G.Adj (C' i) (C' ⟨(i.val + 1) % 11, Nat.mod_lt _ (by omega)⟩)) →
      F = univ.image C' →
      G.Adj y (C' ⟨0, by omega⟩) → G.Adj y (C' ⟨3, by omega⟩) → G.Adj y (C' ⟨6, by omega⟩) → False := by
    intro C' hinj' hmem' hadj' hFeq' h0 h3' h6
    have hyNC' : ∀ r : Fin 11, y ≠ C' r := fun r h => hyNF (hFeq' ▸ h ▸ mem_image_of_mem C' (mem_univ r))
    have hF' : ∀ r : Fin 11, C' r ∈ F := fun r => hFeq' ▸ mem_image_of_mem C' (mem_univ r)
    -- `C' 1` has at most 5 possible neighbors `{0, 2, 3, 6, 9}`, hence MUST see `C' 3`!
    let S1 : Finset V := {C' ⟨0, by omega⟩, C' ⟨2, by omega⟩, C' ⟨3, by omega⟩, C' ⟨6, by omega⟩, C' ⟨9, by omega⟩}
    have hsub1 : F.filter (G.Adj (C' ⟨1, by omega⟩)) ⊆ S1 := by
      intro v hv
      obtain ⟨hvF, hadj⟩ := mem_filter.mp hv
      rw [hFeq'] at hvF; obtain ⟨k, _, rfl⟩ := mem_image.mp hvF
      have hk := k.isLt
      have hne1 : k.val ≠ 1 := fun h => hadj.ne (congrArg C' (Fin.ext h.symm))
      have hbad : ∀ t : ℕ, (ht : t < 11) → k.val = t →
          ¬ G.Adj (C' ⟨1, by omega⟩) (C' ⟨t, ht⟩) → False := fun t ht hkt hno =>
        hno (by convert hadj using 2 <;> exact Fin.ext hkt.symm)
      by_cases h4 : k.val = 4
      · exact (hbad 4 (by omega) h4 (gap_exchange_edge_forbidden hinj' hmem' hadj' hmax hno_omit hyS hyNC'
          (p1 := 0) (a := 1) (p2 := 3) (b := 4) (by omega) (by omega) (by omega) (by omega) h0 h3' (by omega) (fun r _ => hF' r))).elim
      by_cases h5 : k.val = 5
      · exact (hbad 5 (by omega) h5 (gap_exchange_edge_forbidden hinj' hmem' hadj' hmax hno_omit hyS hyNC'
          (p1 := 0) (a := 1) (p2 := 3) (b := 5) (by omega) (by omega) (by omega) (by omega) h0 h3' (by omega) (fun r _ => hF' r))).elim
      by_cases h7 : k.val = 7
      · exact (hbad 7 (by omega) h7 (gap_exchange_edge_forbidden hinj' hmem' hadj' hmax hno_omit hyS hyNC'
          (p1 := 0) (a := 1) (p2 := 6) (b := 7) (by omega) (by omega) (by omega) (by omega) h0 h6 (by omega) (fun r _ => hF' r))).elim
      by_cases h8 : k.val = 8
      · exact (hbad 8 (by omega) h8 (gap_exchange_edge_forbidden hinj' hmem' hadj' hmax hno_omit hyS hyNC'
          (p1 := 0) (a := 1) (p2 := 6) (b := 8) (by omega) (by omega) (by omega) (by omega) h0 h6 (by omega) (fun r _ => hF' r))).elim
      by_cases h10 : k.val = 10
      · exact (hbad 10 (by omega) h10 (gap_exchange_rev (by omega) hinj' hmem' hadj' hmax hno_omit hyS hyNC'
          (a := 1) (q1 := 3) (b := 10) (q2 := 11) (by omega) (by omega) (by omega) (by omega) (by omega) h3' h0 (by omega) (fun r _ => hF' r))).elim
      have hcases : k.val = 0 ∨ k.val = 2 ∨ k.val = 3 ∨ k.val = 6 ∨ k.val = 9 := by omega
      rcases hcases with h | h | h | h | h <;> simp [S1, show k = ⟨_, by omega⟩ from Fin.ext h]
    have hS1_le5 : S1.card ≤ 5 := by
      dsimp only [S1]
      exact (card_insert_le _ _).trans (Nat.add_le_add_right ((card_insert_le _ _).trans
        (Nat.add_le_add_right ((card_insert_le _ _).trans (Nat.add_le_add_right card_le_two 1)) 1)) 1)
    have hEq1 : F.filter (G.Adj (C' ⟨1, by omega⟩)) = S1 :=
      eq_of_subset_of_card_le hsub1 (hS1_le5.trans (hFdeg (C' ⟨1, by omega⟩) (hF' ⟨1, by omega⟩)))
    have h13 : G.Adj (C' ⟨1, by omega⟩) (C' ⟨3, by omega⟩) :=
      (mem_filter.mp (hEq1.symm ▸ (by simp [S1] : C' ⟨3, of_decide_eq_true rfl⟩ ∈ S1))).2
    -- `C' 2` has at most 5 possible neighbors `{0, 1, 3, 6, 8}`, hence MUST see `C' 0` and `C' 8`!
    let S2 : Finset V := {C' ⟨0, by omega⟩, C' ⟨1, by omega⟩, C' ⟨3, by omega⟩, C' ⟨6, by omega⟩, C' ⟨8, by omega⟩}
    have hsub2 : F.filter (G.Adj (C' ⟨2, by omega⟩)) ⊆ S2 := by
      intro v hv
      obtain ⟨hvF, hadj⟩ := mem_filter.mp hv
      rw [hFeq'] at hvF; obtain ⟨k, _, rfl⟩ := mem_image.mp hvF
      have hk := k.isLt
      have hne2 : k.val ≠ 2 := fun h => hadj.ne (congrArg C' (Fin.ext h.symm))
      have hbad : ∀ t : ℕ, (ht : t < 11) → k.val = t →
          ¬ G.Adj (C' ⟨2, by omega⟩) (C' ⟨t, ht⟩) → False := fun t ht hkt hno =>
        hno (by convert hadj using 2 <;> exact Fin.ext hkt.symm)
      by_cases h4 : k.val = 4
      · exact (hbad 4 (by omega) h4 (gap_exchange_rev (by omega) hinj' hmem' hadj' hmax hno_omit hyS hyNC'
          (a := 2) (q1 := 3) (b := 4) (q2 := 6) (by omega) (by omega) (by omega) (by omega) (by omega) h3' h6 (by omega) (fun r _ => hF' r))).elim
      by_cases h5 : k.val = 5
      · exact (hbad 5 (by omega) h5 (gap_exchange_rev (by omega) hinj' hmem' hadj' hmax hno_omit hyS hyNC'
          (a := 2) (q1 := 3) (b := 5) (q2 := 6) (by omega) (by omega) (by omega) (by omega) (by omega) h3' h6 (by omega) (fun r _ => hF' r))).elim
      by_cases h7 : k.val = 7
      · exact (hbad 7 (by omega) h7 (gap_exchange_edge_forbidden hinj' hmem' hadj' hmax hno_omit hyS hyNC'
          (p1 := 0) (a := 2) (p2 := 6) (b := 7) (by omega) (by omega) (by omega) (by omega) h0 h6 (by omega) (fun r _ => hF' r))).elim
      by_cases h9 : k.val = 9
      · exact (hbad 9 (by omega) h9 (gap_exchange_rev (by omega) hinj' hmem' hadj' hmax hno_omit hyS hyNC'
          (a := 2) (q1 := 3) (b := 9) (q2 := 11) (by omega) (by omega) (by omega) (by omega) (by omega) h3' h0 (by omega) (fun r _ => hF' r))).elim
      by_cases h10 : k.val = 10
      · exact (hbad 10 (by omega) h10 (gap_exchange_rev (by omega) hinj' hmem' hadj' hmax hno_omit hyS hyNC'
          (a := 2) (q1 := 3) (b := 10) (q2 := 11) (by omega) (by omega) (by omega) (by omega) (by omega) h3' h0 (by omega) (fun r _ => hF' r))).elim
      have hcases : k.val = 0 ∨ k.val = 1 ∨ k.val = 3 ∨ k.val = 6 ∨ k.val = 8 := by omega
      rcases hcases with h | h | h | h | h <;> simp [S2, show k = ⟨_, by omega⟩ from Fin.ext h]
    have hS2_le5 : S2.card ≤ 5 := by
      dsimp only [S2]
      exact (card_insert_le _ _).trans (Nat.add_le_add_right ((card_insert_le _ _).trans
        (Nat.add_le_add_right ((card_insert_le _ _).trans (Nat.add_le_add_right card_le_two 1)) 1)) 1)
    have hEq2 : F.filter (G.Adj (C' ⟨2, by omega⟩)) = S2 :=
      eq_of_subset_of_card_le hsub2 (hS2_le5.trans (hFdeg (C' ⟨2, by omega⟩) (hF' ⟨2, by omega⟩)))
    have h20 : G.Adj (C' ⟨2, by omega⟩) (C' ⟨0, by omega⟩) :=
      (mem_filter.mp (hEq2.symm ▸ (by simp [S2] : C' ⟨0, of_decide_eq_true rfl⟩ ∈ S2))).2
    have h28 : G.Adj (C' ⟨2, by omega⟩) (C' ⟨8, by omega⟩) :=
      (mem_filter.mp (hEq2.symm ▸ (by simp [S2] : C' ⟨8, of_decide_eq_true rfl⟩ ∈ S2))).2
    -- Swap `C' 1` and `C' 2` to get a new 11-cycle `C''` on `F`, then `C'' 1 - C'' 8` violates gap exchange!
    let swap12 : Fin 11 → Fin 11 := fun i =>
      if i.val = 1 then ⟨2, by omega⟩ else if i.val = 2 then ⟨1, by omega⟩ else i
    let C'' : Fin 11 → V := fun i => C' (swap12 i)
    have hsw_inj : Function.Injective swap12 := fun i j hEq => by
      dsimp only [swap12] at hEq
      have hv := congrArg Fin.val hEq
      by_cases hi1 : i.val = 1 <;> by_cases hi2 : i.val = 2 <;>
        by_cases hj1 : j.val = 1 <;> by_cases hj2 : j.val = 2 <;>
        simp [hi1, hi2, hj1, hj2] at hv <;> exact Fin.ext (by omega)
    have hinj'' : Function.Injective C'' := hinj'.comp hsw_inj
    have hmem'' : ∀ i, C'' i ∈ S := fun i => hmem' _
    have hF'' : ∀ i, C'' i ∈ F := fun i => hF' _
    have hyNC'' : ∀ i, y ≠ C'' i := fun i => hyNC' _
    have hadj'' : ∀ i : Fin 11, G.Adj (C'' i) (C'' ⟨(i.val + 1) % 11, Nat.mod_lt _ (by omega)⟩) := fun i => by
      fin_cases i
      · exact h20.symm
      · exact (hadj' ⟨1, by omega⟩).symm
      · exact h13
      all_goals exact hadj' _
    exact gap_exchange_edge_forbidden (C := C'') hinj'' hmem'' hadj'' hmax hno_omit hyS hyNC''
      (p1 := 0) (a := 1) (p2 := 6) (b := 8) (by omega) (by omega) (by omega) (by omega)
      h0 h6 (by omega) (fun r _ => hF'' r) h28
  -- Pick 3 ports in `M`, rotate the first to `0`, sort the other two `0 < a < b < 11`, and dispatch!
  obtain ⟨M3, hM3sub, hM3card⟩ := exists_subset_card_eq hMcard
  obtain ⟨i0, i1, i2, h01, h02, h12, hM3eq⟩ := card_eq_three.mp hM3card
  have hi0M : i0 ∈ M := hM3sub (hM3eq ▸ mem_insert_self _ _)
  have hi1M : i1 ∈ M := hM3sub (hM3eq ▸ mem_insert_of_mem (mem_insert_self _ _))
  have hi2M : i2 ∈ M := hM3sub (hM3eq ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
  have hrot_img : ∀ r : ℕ, F = univ.image (fun i : Fin 11 => C ⟨(i.val + r) % 11, Nat.mod_lt _ (by omega)⟩) := fun r => by
    rw [hFeq]; ext v; simp only [mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨k, rfl⟩
      refine ⟨⟨(k.val + 11 - r % 11) % 11, Nat.mod_lt _ (by omega)⟩, ?_⟩
      congr 1; apply Fin.ext; dsimp only
      have hk := k.isLt; have hr := Nat.mod_lt r (show 0 < 11 by omega)
      have hdiv := Nat.div_add_mod r 11
      have hsum : ((k.val + 11 - r % 11) % 11 + r) % 11 = (k.val + 11 - r % 11 + r) % 11 := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [hsum, show k.val + 11 - r % 11 + r = k.val + 11 * (r / 11 + 1) by omega,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hk]
    · rintro ⟨k, rfl⟩; exact ⟨_, rfl⟩
  let CR0 : Fin 11 → V := fun i => C ⟨(i.val + i0.val) % 11, Nat.mod_lt _ (by omega)⟩
  obtain ⟨hinj0, hmem0, hadj0⟩ := HasCycleIn.rotate (by omega) hinj hCmem hCadj i0.val
  have hFeq0 : F = univ.image CR0 := hrot_img i0.val
  have hCR0_0 : CR0 ⟨0, by omega⟩ = C i0 := by
    dsimp only [CR0]; congr 1; apply Fin.ext; dsimp only; rw [Nat.zero_add, Nat.mod_eq_of_lt i0.isLt]
  let d1 := cycFwd 11 i0 i1
  let d2 := cycFwd 11 i0 i2
  obtain ⟨hd1p, hd1lt⟩ := cycFwd_pos_and_lt h01
  obtain ⟨hd2p, hd2lt⟩ := cycFwd_pos_and_lt h02
  have hCR0_d : ∀ (j : Fin 11), CR0 ⟨cycFwd 11 i0 j, by
      by_cases hj : i0 = j; subst hj; simp [cycFwd]; exact (cycFwd_pos_and_lt hj).2⟩ = C j := fun j => by
    dsimp only [CR0]; congr 1; apply Fin.ext; dsimp only
    have h1 := i0.isLt; have h2 := j.isLt
    by_cases hle : i0.val ≤ j.val
    · rw [cycFwd_eq_sub_of_le hle, show j.val - i0.val + i0.val = j.val by omega, Nat.mod_eq_of_lt h2]
    · rw [cycFwd_eq_of_gt (by omega), show j.val + 11 - i0.val + i0.val = j.val + 11 by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt h2]
  have hd12_ne : d1 ≠ d2 := fun h => h12 (cycFwd_inj i0 h)
  let a := min d1 d2
  let b := max d1 d2
  have ha_lt_b : a < b := by dsimp only [a, b]; omega
  have hb_lt11 : b < 11 := by dsimp only [b]; omega
  have hy_0 : G.Adj y (CR0 ⟨0, by omega⟩) := hCR0_0.symm ▸ (mem_filter.mp hi0M).2
  have hy_a : G.Adj y (CR0 ⟨a, by omega⟩) := by
    by_cases hle : d1 ≤ d2
    · have ha1 : a = d1 := min_eq_left hle
      have hidx : (⟨a, by omega⟩ : Fin 11) = ⟨d1, hd1lt⟩ := Fin.ext ha1
      rw [hidx]; convert (mem_filter.mp hi1M).2 using 1 <;> exact hCR0_d i1
    · have ha2 : a = d2 := min_eq_right (by omega)
      have hidx : (⟨a, by omega⟩ : Fin 11) = ⟨d2, hd2lt⟩ := Fin.ext ha2
      rw [hidx]; convert (mem_filter.mp hi2M).2 using 1 <;> exact hCR0_d i2
  have hy_b : G.Adj y (CR0 ⟨b, by omega⟩) := by
    by_cases hle : d1 ≤ d2
    · have hb2 : b = d2 := max_eq_right hle
      have hidx : (⟨b, by omega⟩ : Fin 11) = ⟨d2, hd2lt⟩ := Fin.ext hb2
      rw [hidx]; convert (mem_filter.mp hi2M).2 using 1 <;> exact hCR0_d i2
    · have hb1 : b = d1 := max_eq_left (by omega)
      have hidx : (⟨b, by omega⟩ : Fin 11) = ⟨d1, hd1lt⟩ := Fin.ext hb1
      rw [hidx]; convert (mem_filter.mp hi1M).2 using 1 <;> exact hCR0_d i1
  have hyNC0 : ∀ r : Fin 11, y ≠ CR0 r := fun r => hyNC _
  have hF0 : ∀ r : Fin 11, CR0 r ∈ F := fun r => hFeq0 ▸ mem_image_of_mem CR0 (mem_univ r)
  have hdist0a : 3 ≤ cycDist 11 ⟨0, by omega⟩ ⟨a, by omega⟩ :=
    exterior_vertex_port_dist_ge_three (by omega) hinj0 hmem0 hadj0 hmax hno_omit hyS hyNC0
      (fun h => by have := congrArg Fin.val h; dsimp only [a] at this; omega) hy_0 hy_a (hF0 _) (hF0 _)
  have hdist0b : 3 ≤ cycDist 11 ⟨0, by omega⟩ ⟨b, by omega⟩ :=
    exterior_vertex_port_dist_ge_three (by omega) hinj0 hmem0 hadj0 hmax hno_omit hyS hyNC0
      (fun h => by have := congrArg Fin.val h; dsimp only [b] at this; omega) hy_0 hy_b (hF0 _) (hF0 _)
  have hdistab : 3 ≤ cycDist 11 ⟨a, by omega⟩ ⟨b, by omega⟩ :=
    exterior_vertex_port_dist_ge_three (by omega) hinj0 hmem0 hadj0 hmax hno_omit hyS hyNC0
      (fun h => by have := congrArg Fin.val h; dsimp only at this; omega) hy_a hy_b (hF0 _) (hF0 _)
  have hgaps : 3 ≤ a ∧ 3 ≤ b - a ∧ 3 ≤ 11 - b := by
    have h1 : cycDist 11 ⟨0, by omega⟩ ⟨a, by omega⟩ ≤ a := by
      calc cycDist 11 ⟨0, by omega⟩ ⟨a, by omega⟩ ≤ cycFwd 11 ⟨0, by omega⟩ ⟨a, by omega⟩ := cycDist_le_cycFwd _ _
        _ = a := by rw [cycFwd_eq_sub_of_le (by dsimp only; omega)]; dsimp only; omega
    have h2 : cycDist 11 ⟨a, by omega⟩ ⟨b, by omega⟩ ≤ b - a := by
      calc cycDist 11 ⟨a, by omega⟩ ⟨b, by omega⟩ ≤ cycFwd 11 ⟨a, by omega⟩ ⟨b, by omega⟩ := cycDist_le_cycFwd _ _
        _ = b - a := by rw [cycFwd_eq_sub_of_le (by dsimp only; omega)]
    have h3 : cycDist 11 ⟨0, by omega⟩ ⟨b, by omega⟩ ≤ 11 - b := by
      rw [cycDist_symm]
      calc cycDist 11 ⟨b, by omega⟩ ⟨0, by omega⟩ ≤ cycFwd 11 ⟨b, by omega⟩ ⟨0, by omega⟩ := cycDist_le_cycFwd _ _
        _ = 11 - b := by rw [cycFwd_eq_of_gt (by dsimp only; omega)]
    omega
  have hrot_use : ∀ (s p q : ℕ) (hp : p < 11) (hq : q < 11),
      (∀ (C' : Fin 11 → V), Function.Injective C' → (∀ i, C' i ∈ S) →
        (∀ i : Fin 11, G.Adj (C' i) (C' ⟨(i.val + 1) % 11, Nat.mod_lt _ (by omega)⟩)) →
        F = univ.image C' →
        G.Adj y (C' ⟨0, by omega⟩) → G.Adj y (C' ⟨p, hp⟩) → G.Adj y (C' ⟨q, hq⟩) → False) →
      G.Adj y (CR0 ⟨s % 11, Nat.mod_lt _ (by omega)⟩) →
      G.Adj y (CR0 ⟨(p + s) % 11, Nat.mod_lt _ (by omega)⟩) →
      G.Adj y (CR0 ⟨(q + s) % 11, Nat.mod_lt _ (by omega)⟩) → False := by
    intro s p q hp hq hkill hs1 hs2 hs3
    obtain ⟨hinjS, hmemS, hadjS⟩ := HasCycleIn.rotate (by omega) hinj0 hmem0 hadj0 s
    have hFeqS : F = univ.image (fun i : Fin 11 => CR0 ⟨(i.val + s) % 11, Nat.mod_lt _ (by omega)⟩) := by
      rw [hFeq0]; ext v; simp only [mem_image, mem_univ, true_and]
      constructor
      · rintro ⟨k, rfl⟩
        refine ⟨⟨(k.val + 11 - s % 11) % 11, Nat.mod_lt _ (by omega)⟩, ?_⟩
        congr 1; apply Fin.ext; dsimp only
        have hk := k.isLt; have hr := Nat.mod_lt s (show 0 < 11 by omega); have hdiv := Nat.div_add_mod s 11
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
          show k.val + 11 - s % 11 + s = k.val + 11 * (s / 11 + 1) by omega,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hk]
      · rintro ⟨k, rfl⟩; exact ⟨_, rfl⟩
    exact hkill _ hinjS hmemS hadjS hFeqS (by convert hs1 using 2 <;> (apply Fin.ext; simp)) hs2 hs3
  have hcases : (a = 3 ∧ b = 7) ∨ (a = 4 ∧ b = 7) ∨ (a = 4 ∧ b = 8) ∨
                (a = 3 ∧ b = 6) ∨ (a = 3 ∧ b = 8) ∨ (a = 5 ∧ b = 8) := by omega
  have hya_at : ∀ t : ℕ, (ht : t < 11) → a = t → G.Adj y (CR0 ⟨t, ht⟩) := fun t ht hat => by
    convert hy_a using 2 <;> exact Fin.ext hat.symm
  have hyb_at : ∀ t : ℕ, (ht : t < 11) → b = t → G.Adj y (CR0 ⟨t, ht⟩) := fun t ht hbt => by
    convert hy_b using 2 <;> exact Fin.ext hbt.symm
  rcases hcases with ⟨ha3, hb7⟩ | ⟨ha4, hb7⟩ | ⟨ha4, hb8⟩ | ⟨ha3, hb6⟩ | ⟨ha3, hb8⟩ | ⟨ha5, hb8⟩
  · exact hno_344 CR0 hinj0 hmem0 hadj0 hFeq0 hy_0 (hya_at 3 (by omega) ha3) (hyb_at 7 (by omega) hb7)
  · exact hrot_use 4 3 7 (by omega) (by omega) hno_344 (hya_at 4 (by omega) ha4) (hyb_at 7 (by omega) hb7) hy_0
  · exact hrot_use 8 3 7 (by omega) (by omega) hno_344 (hyb_at 8 (by omega) hb8) hy_0 (hya_at 4 (by omega) ha4)
  · exact hno_335 CR0 hinj0 hmem0 hadj0 hFeq0 hy_0 (hya_at 3 (by omega) ha3) (hyb_at 6 (by omega) hb6)
  · exact hrot_use 8 3 6 (by omega) (by omega) hno_335 (hyb_at 8 (by omega) hb8) hy_0 (hya_at 3 (by omega) ha3)
  · exact hrot_use 5 3 6 (by omega) (by omega) hno_335 (hya_at 5 (by omega) ha5) (hyb_at 8 (by omega) hb8) hy_0

/-- Paper §8.5: core size `f = 11` (`c = 11`, `F = univ.image C`, `edgeCountIn G F <= 41`). -/
lemma rooted_case_f11 [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S F : Finset V} (hS : S.card = 16) (h2c : IsTwoConnectedOn G S)
    (hE : 56 ≤ edgeCountIn G S) (hFS : F ⊆ S) (hF11 : F.card = 11)
    (hFdeg : ∀ v ∈ F, 5 ≤ degIn G F v) (hEF41 : edgeCountIn G F ≤ 41)
    {c : ℕ} {C : Fin c → V} (hc11 : c ≤ 11) (hinj : Function.Injective C)
    (hCmem : ∀ i, C i ∈ S)
    (hCadj : ∀ i : Fin c, G.Adj (C i) (C ⟨(i.val + 1) % c, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩))
    (hFinC : F ⊆ univ.image C)
    (hmax : ∀ L, c < L → ¬ HasCycleIn G S L)
    (hno_omit : ∀ m ∈ F, ∀ L, c ≤ L → ¬ HasCycleIn G (S.erase m) L)
    (r : V) (hr : r ∈ S) :
    RootedOutcome16 G S r := by
  have hc_eq : c = 11 := by
    have h1 := card_le_card hFinC
    rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin] at h1; omega
  subst hc_eq
  have hFeq : F = univ.image C :=
    eq_of_subset_of_card_le hFinC (by rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin, hF11])
  let W := S \ F
  have hWcard : W.card = 5 := by have := card_sdiff_add_card_eq_card hFS; dsimp only [W]; omega
  -- Every `w ∈ W` has `degIn G F w <= 2`.
  have hdegF_le2 : ∀ w ∈ W, degIn G F w ≤ 2 := fun w hw =>
    f11_no_three_ports hinj hCmem hCadj hFeq hFdeg hmax hno_omit (mem_sdiff.mp hw).1 (mem_sdiff.mp hw).2
  -- No `F`-ear inside `W` has `>= 4` internal vertices (`edge-length >= 5`).
  have hno_4ear : ∀ (P : List V) (hPne : P ≠ []), IsSimplePath G P → (∀ x ∈ P, x ∈ W) → 4 ≤ P.length →
      ∀ (p q : V), p ∈ F → q ∈ F → p ≠ q → G.Adj p (P.head hPne) → G.Adj (P.getLast hPne) q → False := by
    intro P hPne hPsp hPmemW hP4 p q hpF hqF hpq hpP hqP
    rw [hFeq] at hpF hqF
    obtain ⟨ip, _, rfl⟩ := mem_image.mp hpF
    obtain ⟨iq, _, rfl⟩ := mem_image.mp hqF
    have hipq : ip ≠ iq := fun h => hpq (congrArg C h)
    let E : List V := (C ip :: P) ++ [C iq]
    have hElen : E.length = P.length + 2 := by simp [E]
    have hEne : E ≠ [] := by simp [E]
    have hEsp : IsSimplePath G E := by
      have hpNP : C ip ∉ P := fun h => (mem_sdiff.mp (hPmemW _ h)).2 (hFeq ▸ mem_image_of_mem C (mem_univ ip))
      have hqNP : C iq ∉ P := fun h => (mem_sdiff.mp (hPmemW _ h)).2 (hFeq ▸ mem_image_of_mem C (mem_univ iq))
      have hnd : E.Nodup := by
        dsimp only [E]; rw [List.nodup_append]
        refine ⟨List.nodup_cons.mpr ⟨hpNP, hPsp.1⟩, List.nodup_singleton _, fun a ha b hb hEq => ?_⟩
        rw [List.mem_singleton.mp hb] at hEq; subst hEq
        rcases List.mem_cons.mp ha with h | h; exact hpq h.symm; exact hqNP h
      have hch1 : (C ip :: P).IsChain G.Adj := by
        rw [List.isChain_cons]
        exact ⟨fun y hy => by rw [List.head?_eq_some_head hPne, Option.mem_def, Option.some.injEq] at hy; rw [← hy]; exact hpP, hPsp.2⟩
      have hch : E.IsChain G.Adj := by
        dsimp only [E]; rw [List.isChain_append]
        refine ⟨hch1, List.isChain_singleton _, fun a ha b hb => ?_⟩
        rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ P), Option.mem_def, Option.some.injEq] at ha
        rw [List.head?_singleton, Option.mem_def, Option.some.injEq] at hb
        rw [← ha, List.getLast_cons hPne, ← hb]; exact hqP
      exact ⟨hnd, hch⟩
    have hEmemS : ∀ x ∈ E, x ∈ S := fun x hx => by
      simp only [E, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with (rfl | hxP) | rfl; exact hCmem ip; exact (mem_sdiff.mp (hPmemW x hxP)).1; exact hCmem iq
    have hEint : ∀ k : Fin E.length, 0 < k.val → k.val + 1 < E.length → ∀ t : Fin 11, E[k] ≠ C t := by
      rintro ⟨kv, hkv⟩ hk0 hkl t
      cases kv with
      | zero => dsimp only at hk0; omega
      | succ m =>
        have hm : m < P.length := by dsimp only at hkl; omega
        have hget : E[m + 1]'hkv = P[m]'hm := by
          change ((C ip :: P) ++ [C iq])[m + 1]'hkv = P[m]'hm
          rw [List.getElem_append_left (by simp; omega)]; rfl
        intro hEq; change E[m + 1]'hkv = C t at hEq; rw [hget] at hEq
        exact (mem_sdiff.mp (hPmemW _ (List.getElem_mem hm))).2 (hFeq ▸ hEq ▸ mem_image_of_mem C (mem_univ t))
    have hdist_ge := ear_length_le_cycDist (by omega) hinj hCmem hCadj hmax hipq hEsp hEmemS (by omega) hEne rfl (by simp [E]) hEint
    have hdist_le5 : cycDist 11 ip iq ≤ 5 := by have := two_mul_cycDist_le ip iq; omega
    have hP4eq : P.length = 4 := by omega
    have hdist5 : cycDist 11 ip iq = 5 := by omega
    -- Replace the shorter arc (length 5) by `E` (edge-length 5), omitting a vertex of `F`!
    unfold cycDist at hdist5
    by_cases hle : cycFwd 11 ip iq ≤ cycFwd 11 iq ip
    · rw [min_eq_left hle] at hdist5
      have hiq_eq : C iq = C ⟨(ip.val + 5) % 11, Nat.mod_lt _ (by omega)⟩ := by
        congr 1; apply Fin.ext; dsimp only
        have h1 := ip.isLt; have h2 := iq.isLt
        by_cases hle' : ip.val ≤ iq.val
        · rw [cycFwd_eq_sub_of_le hle'] at hdist5; rw [show ip.val + 5 = iq.val by omega, Nat.mod_eq_of_lt h2]
        · rw [cycFwd_eq_of_gt (by omega)] at hdist5; rw [show ip.val + 5 = iq.val + 11 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt h2]
      have hcyc := cycle_replace_arc_omitting (by omega) hinj hCmem hCadj ip 5 (by omega) (by omega)
        hEsp hEmemS (by omega) hEne rfl (by simp [E, hiq_eq]) hEint
      exact hno_omit _ (hFeq ▸ mem_image_of_mem C (mem_univ _)) _ (by omega) hcyc
    · rw [min_eq_right (by omega)] at hdist5
      have hip_eq : C ip = C ⟨(iq.val + 5) % 11, Nat.mod_lt _ (by omega)⟩ := by
        congr 1; apply Fin.ext; dsimp only
        have h1 := iq.isLt; have h2 := ip.isLt
        by_cases hle' : iq.val ≤ ip.val
        · rw [cycFwd_eq_sub_of_le hle'] at hdist5; rw [show iq.val + 5 = ip.val by omega, Nat.mod_eq_of_lt h2]
        · rw [cycFwd_eq_of_gt (by omega)] at hdist5; rw [show iq.val + 5 = ip.val + 11 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt h2]
      have hEr_ne : E.reverse ≠ [] := List.reverse_ne_nil_iff.mpr hEne
      have hEr_int : ∀ k : Fin E.reverse.length, 0 < k.val → k.val + 1 < E.reverse.length → ∀ t : Fin 11, E.reverse[k] ≠ C t := by
        intro k hk0 hkl t
        have hlt : k.val < E.length := by simpa using k.isLt
        have hkl' : k.val + 1 < E.length := by simpa using hkl
        change E.reverse[k.val]'k.isLt ≠ C t; rw [List.getElem_reverse]
        exact hEint ⟨E.length - 1 - k.val, by omega⟩ (by dsimp only; omega) (by dsimp only; omega) t
      have hcyc := cycle_replace_arc_omitting (by omega) hinj hCmem hCadj iq 5 (by omega) (by omega)
        hEsp.reverse (fun x hx => hEmemS x (List.mem_reverse.mp hx)) (by simp; omega) hEr_ne
        (by rw [List.head_reverse]; simp [E]) (by rw [List.getLast_reverse]; exact hip_eq) hEr_int
      exact hno_omit _ (hFeq ▸ mem_image_of_mem C (mem_univ _)) _ (by simp [hElen, hP4eq]) hcyc
  -- Check whether there is a 3-interior `F`-ear inside `W`!
  by_cases hex3 : ∃ (P : List V) (hPne : P ≠ []), IsSimplePath G P ∧ (∀ x ∈ P, x ∈ W) ∧ P.length = 3 ∧
      ∃ (p q : V), p ∈ F ∧ q ∈ F ∧ p ≠ q ∧ G.Adj p (P.head hPne) ∧ G.Adj (P.getLast hPne) q
  · obtain ⟨P, hPne, hPsp, hPmemW, hP3, p, q, hpF, hqF, hpq, hpP, hqP⟩ := hex3
    rw [hFeq] at hpF hqF
    obtain ⟨ip, _, rfl⟩ := mem_image.mp hpF
    obtain ⟨iq, _, rfl⟩ := mem_image.mp hqF
    have hipq : ip ≠ iq := fun h => hpq (congrArg C h)
    let P3 : List V := (C ip :: P) ++ [C iq]
    have h3len : P3.length = 5 := by simp [P3, hP3]
    have h3ne : P3 ≠ [] := by simp [P3]
    have h3hd : P3.head h3ne = C ip := rfl
    have h3last : P3.getLast h3ne = C iq := by simp [P3]
    have h3sp : IsSimplePath G P3 := by
      have hpNP : C ip ∉ P := fun h => (mem_sdiff.mp (hPmemW _ h)).2 (hFeq ▸ mem_image_of_mem C (mem_univ ip))
      have hqNP : C iq ∉ P := fun h => (mem_sdiff.mp (hPmemW _ h)).2 (hFeq ▸ mem_image_of_mem C (mem_univ iq))
      have hnd : P3.Nodup := by
        dsimp only [P3]; rw [List.nodup_append]
        refine ⟨List.nodup_cons.mpr ⟨hpNP, hPsp.1⟩, List.nodup_singleton _, fun a ha b hb hEq => ?_⟩
        rw [List.mem_singleton.mp hb] at hEq; subst hEq
        rcases List.mem_cons.mp ha with h | h; exact hpq h.symm; exact hqNP h
      have hch1 : (C ip :: P).IsChain G.Adj := by
        rw [List.isChain_cons]
        exact ⟨fun y hy => by rw [List.head?_eq_some_head hPne, Option.mem_def, Option.some.injEq] at hy; rw [← hy]; exact hpP, hPsp.2⟩
      have hch : P3.IsChain G.Adj := by
        dsimp only [P3]; rw [List.isChain_append]
        refine ⟨hch1, List.isChain_singleton _, fun a ha b hb => ?_⟩
        rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ P), Option.mem_def, Option.some.injEq] at ha
        rw [List.head?_singleton, Option.mem_def, Option.some.injEq] at hb
        rw [← ha, List.getLast_cons hPne, ← hb]; exact hqP
      exact ⟨hnd, hch⟩
    have h3memS : ∀ x ∈ P3, x ∈ S := fun x hx => by
      simp only [P3, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with (rfl | hxP) | rfl; exact hCmem ip; exact (mem_sdiff.mp (hPmemW x hxP)).1; exact hCmem iq
    have h3int_W : ∀ k : Fin P3.length, 0 < k.val → k.val + 1 < P3.length → P3[k] ∈ W := by
      rintro ⟨kv, hkv⟩ hk0 hkl
      cases kv with
      | zero => dsimp only at hk0; omega
      | succ m =>
        have hm : m < P.length := by dsimp only at hkl; omega
        have hget : P3[m + 1]'hkv = P[m]'hm := by
          change ((C ip :: P) ++ [C iq])[m + 1]'hkv = P[m]'hm
          rw [List.getElem_append_left (by simp; omega)]; rfl
        change P3[m + 1]'hkv ∈ W; rw [hget]; exact hPmemW _ (List.getElem_mem hm)
    have h3int_offC : ∀ k : Fin P3.length, 0 < k.val → k.val + 1 < P3.length → ∀ t : Fin 11, P3[k] ≠ C t :=
      fun k hk0 hkl t hEq => (mem_sdiff.mp (h3int_W k hk0 hkl)).2 (hFeq ▸ hEq ▸ mem_image_of_mem C (mem_univ t))
    -- Show `cycDist 11 ip iq = 5` (since `<= 3` gives `C_{>=12}`, `= 4` gives `C_{11}` omitting `F`!).
    have hdist_ge4 := ear_length_le_cycDist (by omega) hinj hCmem hCadj hmax hipq h3sp h3memS (by omega) h3ne h3hd h3last h3int_offC
    have hdist_le5 : cycDist 11 ip iq ≤ 5 := by have := two_mul_cycDist_le ip iq; omega
    have hdist5 : cycDist 11 ip iq = 5 := by
      by_contra hne5
      have hd4 : cycDist 11 ip iq = 4 := by omega
      unfold cycDist at hd4
      by_cases hle : cycFwd 11 ip iq ≤ cycFwd 11 iq ip
      · rw [min_eq_left hle] at hd4
        have hiq_eq : C iq = C ⟨(ip.val + 4) % 11, Nat.mod_lt _ (by omega)⟩ := by
          congr 1; apply Fin.ext; dsimp only; have h1 := ip.isLt; have h2 := iq.isLt
          by_cases hle' : ip.val ≤ iq.val
          · rw [cycFwd_eq_sub_of_le hle'] at hd4; rw [show ip.val + 4 = iq.val by omega, Nat.mod_eq_of_lt h2]
          · rw [cycFwd_eq_of_gt (by omega)] at hd4; rw [show ip.val + 4 = iq.val + 11 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt h2]
        have hcyc := cycle_replace_arc_omitting (by omega) hinj hCmem hCadj ip 4 (by omega) (by omega)
          h3sp h3memS (by omega) h3ne h3hd (by rw [h3last, hiq_eq]) h3int_offC
        exact hno_omit _ (hFeq ▸ mem_image_of_mem C (mem_univ _)) _ (by omega) hcyc
      · rw [min_eq_right (by omega)] at hd4
        have hip_eq : C ip = C ⟨(iq.val + 4) % 11, Nat.mod_lt _ (by omega)⟩ := by
          congr 1; apply Fin.ext; dsimp only; have h1 := iq.isLt; have h2 := ip.isLt
          by_cases hle' : iq.val ≤ ip.val
          · rw [cycFwd_eq_sub_of_le hle'] at hd4; rw [show iq.val + 4 = ip.val by omega, Nat.mod_eq_of_lt h2]
          · rw [cycFwd_eq_of_gt (by omega)] at hd4; rw [show iq.val + 4 = ip.val + 11 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt h2]
        have h3r_ne : P3.reverse ≠ [] := List.reverse_ne_nil_iff.mpr h3ne
        have h3r_int : ∀ k : Fin P3.reverse.length, 0 < k.val → k.val + 1 < P3.reverse.length → ∀ t : Fin 11, P3.reverse[k] ≠ C t := by
          intro k hk0 hkl t
          have hlt : k.val < P3.length := by simpa using k.isLt
          have hkl' : k.val + 1 < P3.length := by simpa using hkl
          change P3.reverse[k.val]'k.isLt ≠ C t; rw [List.getElem_reverse]
          exact h3int_offC ⟨P3.length - 1 - k.val, by omega⟩ (by dsimp only; omega) (by dsimp only; omega) t
        have hcyc := cycle_replace_arc_omitting (by omega) hinj hCmem hCadj iq 4 (by omega) (by omega)
          h3sp.reverse (fun x hx => h3memS x (List.mem_reverse.mp hx)) (by simp; omega) h3r_ne
          (by rw [List.head_reverse]; exact h3last) (by rw [List.getLast_reverse]; rw [h3hd, hip_eq]) h3r_int
        exact hno_omit _ (hFeq ▸ mem_image_of_mem C (mem_univ _)) _ (by simp [h3len]) hcyc
    -- Now `P1, P2` (along `C`, lengths `{6, 7}`) and `P3` (length `5`) have NO clean crossing -> 3-comp cut!
    obtain ⟨P1, P2, h1ne, h2ne, h1sp, h2sp, h1img, h2img, h1memS, h2memS, h1len, h2len,
      h1hd, h1last, h2hd, h2last, h12int⟩ := cycle_to_two_pq_arcs (by omega) hinj hCmem hCadj hipq
    have hd_56 : (cycFwd 11 ip iq = 5 ∧ 11 - cycFwd 11 ip iq = 6) ∨
        (cycFwd 11 ip iq = 6 ∧ 11 - cycFwd 11 ip iq = 5) := by
      have hcd : cycDist 11 ip iq = min (cycFwd 11 ip iq) (11 - cycFwd 11 ip iq) := by
        unfold cycDist; have hadd := cycFwd_add_rev hipq; rw [show cycFwd 11 iq ip = 11 - cycFwd 11 ip iq by omega]
      rw [hcd] at hdist5; omega
    have h13int : ∀ (a : Fin P1.length) (b : Fin P3.length),
        0 < a.val → a.val + 1 < P1.length → 0 < b.val → b.val + 1 < P3.length → P1[a] ≠ P3[b] :=
      fun a b _ _ hb0 hbl hEq => (mem_sdiff.mp (h3int_W b hb0 hbl)).2 (hFeq ▸ hEq ▸ h1img _ (List.getElem_mem a.isLt))
    have h23int : ∀ (a : Fin P2.length) (b : Fin P3.length),
        0 < a.val → a.val + 1 < P2.length → 0 < b.val → b.val + 1 < P3.length → P2[a] ≠ P3[b] :=
      fun a b _ _ hb0 hbl hEq => (mem_sdiff.mp (h3int_W b hb0 hbl)).2 (hFeq ▸ hEq ▸ h2img _ (List.getElem_mem a.isLt))
    refine outcome_of_three_pq_no_crossing hS (hCmem ip) (hCmem iq) hpq h1sp h2sp h3sp h1memS h2memS h3memS
      (by omega) (by omega) (by omega) h1ne h2ne h3ne h1hd h1last h2hd h2last h3hd h3last
      h12int h13int h23int (fun R hRne hRsp hRmem hR2 hRint hRends => ?_) r hr
    -- Helper: closing `Q` with `P3` (`len 5`) when `2*(Q.length - 1) >= 13` (so `Q.length >= 8`, sum >= 11).
    have hkill_arc_arc : ∀ (Q : List V) (hQne : Q ≠ []), IsSimplePath G Q → (∀ v ∈ Q, v ∈ S) →
        Q.head hQne = C ip → Q.getLast hQne = C iq → 8 ≤ Q.length →
        (∀ (i : Fin Q.length) (j : Fin P3.length), 0 < i.val → i.val + 1 < Q.length → 0 < j.val → j.val + 1 < P3.length → Q[i] ≠ P3[j]) → False := by
      intro Q hQne hQsp hQmemS hQhd hQlast hQ8 hQ3
      by_cases hQ9 : 9 ≤ Q.length
      · exact hmax _ (by omega) (cycle_of_two_pq_paths hQsp h3sp hQmemS h3memS (by omega) (by omega) hQne h3ne hQhd hQlast h3hd h3last hQ3)
      · have hnotF : ¬ F ⊆ Q.toFinset := fun hsub => by
          have := (card_le_card hsub).trans (List.toFinset_card_le Q); omega
        obtain ⟨z, hzF, hzNQ⟩ := not_subset.mp hnotF
        have hzp : z ≠ C ip := fun h => hzNQ (List.mem_toFinset.mpr (h ▸ hQhd ▸ List.head_mem hQne))
        have hzq : z ≠ C iq := fun h => hzNQ (List.mem_toFinset.mpr (h ▸ hQlast ▸ List.getLast_mem hQne))
        have hzNP3 : z ∉ P3 := fun hz3 => by
          obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hz3
          by_cases hk0 : k = 0
          · exact hzp (by rw [← h3hd, List.head_eq_getElem h3ne]; congr 1)
          · by_cases hkl : k + 1 = P3.length
            · exact hzq (by rw [← h3last, List.getLast_eq_getElem h3ne]; congr 1; omega)
            · exact (mem_sdiff.mp (h3int_W ⟨k, hk⟩ (by dsimp only; omega) (by dsimp only; omega))).2 hzF
        exact hno_omit z hzF _ (by omega) (cycle_of_two_pq_paths (S := S.erase z) hQsp h3sp
          (fun x hx => mem_erase.mpr ⟨fun h => hzNQ (List.mem_toFinset.mpr (h ▸ hx)), hQmemS x hx⟩)
          (fun x hx => mem_erase.mpr ⟨fun h => hzNP3 (h ▸ hx), h3memS x hx⟩)
          (by omega) (by omega) hQne h3ne hQhd hQlast h3hd h3last hQ3)
    -- Helper: closing `Q` (formed from a `C`-arc `PA` and `P3`, containing `P3[yb] ∈ W`) with the other `C`-arc `PC`.
    have hkill_arc_ear : ∀ (PA PC : List V) (hAne : PA ≠ []) (hCne : PC ≠ []),
        IsSimplePath G PA → IsSimplePath G PC → (∀ x ∈ PA, x ∈ univ.image C) → (∀ x ∈ PC, x ∈ S) →
        PA.head hAne = C ip → PA.getLast hAne = C iq → PC.head hCne = C ip → PC.getLast hCne = C iq →
        (∀ (i : Fin PA.length) (j : Fin PC.length), 0 < i.val → i.val + 1 < PA.length → 0 < j.val → j.val + 1 < PC.length → PA[i] ≠ PC[j]) →
        PA.length + PC.length = 13 → 6 ≤ PA.length → 6 ≤ PC.length →
        ∀ (Q : List V) (hQne : Q ≠ []), IsSimplePath G Q → (∀ v ∈ Q, v ∈ S) →
        Q.head hQne = C ip → Q.getLast hQne = C iq →
        PA.length + 5 ≤ 2 * (Q.length - 1) →
        (∃ yb : Fin P3.length, 0 < yb.val ∧ yb.val + 1 < P3.length ∧ P3[yb] ∈ Q) →
        (∀ (i : Fin Q.length) (j : Fin PC.length), 0 < i.val → i.val + 1 < Q.length → 0 < j.val → j.val + 1 < PC.length → Q[i] ≠ PC[j]) →
        False := by
      intro PA PC hAne hCne hAsp hCsp hAimg hCmemS hAhd hAlast hChd hClast hAC hsum13 hA6 hC6
        Q hQne hQsp hQmemS hQhd hQlast hQlen ⟨yb, hyb0, hybl, hybQ⟩ hQC
      by_cases hgt : 12 ≤ (Q.length - 1) + (PC.length - 1)
      · exact hmax _ (by omega) (cycle_of_two_pq_paths hQsp hCsp hQmemS hCmemS (by omega) (by omega) hQne hCne hQhd hQlast hChd hClast hQC)
      · -- Only possible when `PA.length = 7, PC.length = 6, Q.length = 7`!
        have hA7 : PA.length = 7 := by omega
        have hQ7 : Q.length = 7 := by omega
        have hyb_notA : P3[yb] ∉ PA := fun h => (mem_sdiff.mp (h3int_W yb hyb0 hybl)).2 (hFeq ▸ hAimg _ h)
        have hnot_sub : ¬ PA.toFinset ⊆ Q.toFinset := fun hsub => by
          have hsub' : insert P3[yb] PA.toFinset ⊆ Q.toFinset := insert_subset (List.mem_toFinset.mpr hybQ) hsub
          have hc := card_le_card hsub'
          rw [card_insert_of_notMem (fun h => hyb_notA (List.mem_toFinset.mp h)),
            List.toFinset_card_of_nodup hAsp.1, List.toFinset_card_of_nodup hQsp.1] at hc
          omega
        obtain ⟨z, hzA, hzNQ⟩ := not_subset.mp hnot_sub
        have hzF : z ∈ F := hFeq ▸ hAimg z (List.mem_toFinset.mp hzA)
        have hzp : z ≠ C ip := fun h => hzNQ (List.mem_toFinset.mpr (h ▸ hQhd ▸ List.head_mem hQne))
        have hzq : z ≠ C iq := fun h => hzNQ (List.mem_toFinset.mpr (h ▸ hQlast ▸ List.getLast_mem hQne))
        have hzNPC : z ∉ PC := fun hzC => by
          obtain ⟨ia, hia, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hzA)
          obtain ⟨ic, hic, hEq⟩ := List.getElem_of_mem hzC
          have hia0 : 0 < ia := by
            by_contra h0; have hia_eq : ia = 0 := by omega
            have : PA[ia]'hia = C ip := by
              have h1 : PA[ia]'hia = PA[0]'(by omega) := by congr 1
              rw [h1, ← List.head_eq_getElem hAne, hAhd]
            exact hzp this
          have hial : ia + 1 < PA.length := by
            by_contra hl; have hia_eq : ia = PA.length - 1 := by omega
            have : PA[ia]'hia = C iq := by
              have h1 : PA[ia]'hia = PA[PA.length - 1]'(by omega) := by congr 1
              rw [h1, ← List.getLast_eq_getElem hAne, hAlast]
            exact hzq this
          have hic0 : 0 < ic := by
            by_contra h0; have hic_eq : ic = 0 := by omega
            have : PC[ic]'hic = C ip := by
              have h1 : PC[ic]'hic = PC[0]'(by omega) := by congr 1
              rw [h1, ← List.head_eq_getElem hCne, hChd]
            exact hzp (hEq.symm.trans this)
          have hicl : ic + 1 < PC.length := by
            by_contra hl; have hic_eq : ic = PC.length - 1 := by omega
            have : PC[ic]'hic = C iq := by
              have h1 : PC[ic]'hic = PC[PC.length - 1]'(by omega) := by congr 1
              rw [h1, ← List.getLast_eq_getElem hCne, hClast]
            exact hzq (hEq.symm.trans this)
          exact hAC ⟨ia, hia⟩ ⟨ic, hic⟩ hia0 hial hic0 hicl hEq.symm
        exact hno_omit z hzF _ (by omega) (cycle_of_two_pq_paths (S := S.erase z) hQsp hCsp
          (fun x hx => mem_erase.mpr ⟨fun h => hzNQ (List.mem_toFinset.mpr (h ▸ hx)), hQmemS x hx⟩)
          (fun x hx => mem_erase.mpr ⟨fun h => hzNPC (h ▸ hx), hCmemS x hx⟩)
          (by omega) (by omega) hQne hCne hQhd hQlast hChd hClast hQC)
    rcases hRends with ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩
    · obtain ⟨Q, hQne, hQsp, hQmemS, hQhd, hQlast, hQlen, _, _, hQ3⟩ :=
        clean_crossing_to_third_avoiding_pq h1sp h2sp (by omega) (by omega) h1ne h2ne h3ne
          h1hd h1last h2hd h2last h1memS h2memS h12int h13int h23int hRne hRsp hRmem hR2 hRint hA hB
      exact hkill_arc_arc Q hQne hQsp hQmemS hQhd hQlast (by omega) hQ3
    · obtain ⟨Q, hQne, hQsp, hQmemS, hQhd, hQlast, hQlen, _, hyb, hQ2⟩ :=
        clean_crossing_to_third_avoiding_pq h1sp h3sp (by omega) (by omega) h1ne h3ne h2ne
          h1hd h1last h3hd h3last h1memS h3memS h13int h12int
          (fun i j hi0 hil hj0 hjl => (h23int j i hj0 hjl hi0 hil).symm)
          hRne hRsp hRmem hR2
          (fun k hk0 hkl => ⟨(hRint k hk0 hkl).1, (hRint k hk0 hkl).2.2, (hRint k hk0 hkl).2.1⟩) hA hB
      exact hkill_arc_ear P1 P2 h1ne h2ne h1sp h2sp h1img h2memS h1hd h1last h2hd h2last h12int
        (by omega) (by omega) (by omega) Q hQne hQsp hQmemS hQhd hQlast (by omega) hyb hQ2
    · obtain ⟨Q, hQne, hQsp, hQmemS, hQhd, hQlast, hQlen, _, hyb, hQ1⟩ :=
        clean_crossing_to_third_avoiding_pq h2sp h3sp (by omega) (by omega) h2ne h3ne h1ne
          h2hd h2last h3hd h3last h2memS h3memS h23int
          (fun i j hi0 hil hj0 hjl => (h12int j i hj0 hjl hi0 hil).symm)
          (fun i j hi0 hil hj0 hjl => (h13int j i hj0 hjl hi0 hil).symm)
          hRne hRsp hRmem hR2
          (fun k hk0 hkl => ⟨(hRint k hk0 hkl).2.1, (hRint k hk0 hkl).2.2, (hRint k hk0 hkl).1⟩) hA hB
      exact hkill_arc_ear P2 P1 h2ne h1ne h2sp h1sp h2img h1memS h2hd h2last h1hd h1last
        (fun i j hi0 hil hj0 hjl => (h12int j i hj0 hjl hi0 hil).symm)
        (by omega) (by omega) (by omega) Q hQne hQsp hQmemS hQhd hQlast (by omega) hyb hQ1
  · -- No `>= 3`-interior ear in `W`: every component of `W` is a forest (`<= |J| - 1`), so `e(S) <= 41 + 4 + 10 = 55 < 56`!
    exfalso
    let Comps := componentsIn G W
    have hno_3ear : ∀ J ∈ Comps, ∀ L : List V, IsSimplePath G L → (∀ x ∈ L, x ∈ J) → 3 ≤ L.length →
        ∀ h : L ≠ [], ∀ w1 ∈ F, ∀ w2 ∈ F, G.Adj w1 (L.head h) → G.Adj w2 (L.getLast h) → w1 = w2 := by
      intro J hJ L hLsp hLmem hL3 hLne w1 hw1 w2 hw2 h1 h2
      by_contra hne
      by_cases hL4 : 4 ≤ L.length
      · exact hno_4ear L hLne hLsp (fun x hx => componentsIn_subset hJ (hLmem x hx)) hL4 w1 w2 hw1 hw2 hne h1 h2.symm
      · exact hex3 ⟨L, hLne, hLsp, fun x hx => componentsIn_subset hJ (hLmem x hx), by omega, w1, w2, hw1, hw2, hne, h1, h2.symm⟩
    have hJ_edges : ∀ J ∈ Comps, edgeCountIn G J + 1 ≤ J.card := by
      intro J hJ
      rcases port_component_classification h2c hFS (by omega) hJ (hno_3ear J hJ) with
        h1 | h2 | ⟨hJ3, ctr, hctrJ, _, _, _, hleaf_ind, _⟩
      · have h0 := edgeCountIn_le_choose_two G J; rw [h1] at h0; omega
      · have h1 := edgeCountIn_le_choose_two G J; rw [h2] at h1; omega
      · have h2 := two_mul_edgeCountIn_eq_sum_degIn G J
        rw [← add_sum_erase _ _ hctrJ] at h2
        have hc := degIn_le_card_sub_one G J hctrJ
        have hl : ∑ u ∈ J.erase ctr, degIn G J u ≤ J.card - 1 := by
          have h1 : ∀ u ∈ J.erase ctr, degIn G J u ≤ 1 := fun u hu => by
            have hsub : J.filter (G.Adj u) ⊆ {ctr} := fun v hv => by
              obtain ⟨hvJ, huv⟩ := mem_filter.mp hv; by_contra hvc
              exact hleaf_ind u hu v (mem_erase.mpr ⟨mem_singleton.not.mp hvc, hvJ⟩) huv
            exact (card_le_card hsub).trans (by simp)
          have := sum_le_sum h1; rw [sum_const, smul_eq_mul, mul_one, card_erase_of_mem hctrJ] at this; exact this
        omega
    have hComps_pos : 1 ≤ Comps.card := by
      obtain ⟨w0, hw0⟩ := card_pos.mp (show 0 < W.card by omega)
      exact card_pos.mpr ⟨compIn G W w0, mem_image_of_mem _ hw0⟩
    have hEW_le4 : edgeCountIn G W ≤ 4 := by
      have h1 := sum_le_sum hJ_edges
      rw [sum_add_distrib, ← componentsIn_edgeCountIn_sum G W, sum_const, smul_eq_mul, mul_one,
        componentsIn_card_sum G W, hWcard] at h1
      omega
    have hCross_le10 : crossEdges G W F ≤ 10 := by
      rw [crossEdges_eq_sum_degIn]
      calc ∑ w ∈ W, degIn G F w ≤ ∑ _w ∈ W, 2 := sum_le_sum hdegF_le2
        _ = 10 := by rw [sum_const, smul_eq_mul, hWcard]
    have hsp := edgeCountIn_union_disjoint G (disjoint_sdiff_self_left : Disjoint W F)
    rw [sdiff_union_of_subset hFS] at hsp
    dsimp only [W] at hEW_le4 hCross_le10; omega

/-- General spanning-path closure helper (`f = 9, 8, 7`): if `3 <= F.card` and
    `∀ v ∈ F, F.card < 2 * degIn G F v`, then EVERY two distinct `a, b ∈ F` have a spanning path
    of length `F.card - 1` inside `F`. -/
lemma spanning_path_of_min_deg_gt_half [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {F : Finset V} (hF3 : 3 ≤ F.card) (hdeg : ∀ v ∈ F, F.card < 2 * degIn G F v)
    {a b : V} (ha : a ∈ F) (hb : b ∈ F) (hab : a ≠ b) :
    HasPathIn G F (F.card - 1) a b := by
  let U := {v : V // v ∈ F}
  have hUcard : Fintype.card U = F.card := Fintype.card_coe F
  let Gsub : SimpleGraph U :=
    { Adj := fun x y => G.Adj x.1 y.1
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun x h => h.ne rfl⟩ }
  have hdeg_sub : ∀ x : U, degIn Gsub univ x = degIn G F x.1 := fun x => by
    unfold degIn
    refine Finset.card_bij (fun y _ => y.1) (fun y hy => mem_filter.mpr ⟨y.2, (mem_filter.mp hy).2⟩)
      (fun y1 _ y2 _ hEq => Subtype.ext hEq) (fun v hv => ?_)
    obtain ⟨hvF, hxv⟩ := mem_filter.mp hv
    exact ⟨⟨v, hvF⟩, mem_filter.mpr ⟨mem_univ _, hxv⟩, rfl⟩
  by_contra hno
  have hno_sub : ¬ HasPathIn Gsub univ (F.card - 1) ⟨a, ha⟩ ⟨b, hb⟩ := by
    rintro ⟨f, hfinj, _, hf0, hflast, hfadj⟩
    exact hno ⟨fun i => (f i).1, fun i j hEq => hfinj (Subtype.ext hEq), fun i => (f i).2,
      congrArg Subtype.val hf0, congrArg Subtype.val hflast, hfadj⟩
  obtain ⟨H, hGH, hnoH, hclH⟩ := exists_maximal_no_ham_path (V := U) hF3 hUcard Gsub
    (a := ⟨a, ha⟩) (b := ⟨b, hb⟩) (fun h => hab (congrArg Subtype.val h)) hno_sub
  have hHcomplete : ∀ x y : U, x ≠ y → H.Adj x y := fun x y hxy => by
    by_contra hn
    have hsum := hclH x y hxy hn
    have hx := (hdeg_sub x) ▸ degIn_mono_graph hGH univ x
    have hy := (hdeg_sub y) ▸ degIn_mono_graph hGH univ y
    have h1 := hdeg x.1 x.2; have h2 := hdeg y.1 y.2; omega
  -- Complete graph on `F.card` vertices has a spanning path from `⟨a, ha⟩` to `⟨b, hb⟩`!
  let rest : List U := ((univ : Finset U).erase ⟨a, ha⟩ |>.erase ⟨b, hb⟩).toList
  have hrest_nd : rest.Nodup := nodup_toList _
  have ha_nrest : ⟨a, ha⟩ ∉ rest := fun h => by
    have := mem_toList.mp h; exact ne_of_mem_erase (mem_of_mem_erase this) rfl
  have hb_nrest : ⟨b, hb⟩ ∉ rest := fun h => by
    have := mem_toList.mp h; exact ne_of_mem_erase this rfl
  have hrest_len : rest.length = F.card - 2 := by
    rw [length_toList, card_erase_of_mem (mem_erase.mpr ⟨fun h => hab (congrArg Subtype.val h).symm, mem_univ _⟩),
      card_erase_of_mem (mem_univ _), card_univ, hUcard]; omega
  let L : List U := (⟨a, ha⟩ :: rest) ++ [⟨b, hb⟩]
  have hLlen : L.length = F.card := by simp [L, hrest_len]; omega
  have hLnd : L.Nodup := by
    dsimp only [L]; rw [List.nodup_append]
    refine ⟨List.nodup_cons.mpr ⟨ha_nrest, hrest_nd⟩, List.nodup_singleton _, fun x hx y hy hEq => ?_⟩
    rw [List.mem_singleton.mp hy] at hEq; subst hEq
    rcases List.mem_cons.mp hx with h | h
    · exact hab (congrArg Subtype.val h.symm)
    · exact hb_nrest h
  have hLch : L.IsChain H.Adj := List.isChain_iff_getElem.mpr fun k hk => by
    refine hHcomplete _ _ fun hEq => ?_
    have := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hLnd) (a₁ := ⟨k, by omega⟩) (a₂ := ⟨k + 1, hk⟩) hEq)
    dsimp only at this; omega
  have hLne : L ≠ [] := by simp [L]
  have hp := IsSimplePath.to_hasPathIn (G := H) (S := univ) ⟨hLnd, hLch⟩ (fun _ _ => mem_univ _) hLne
  have hLhd : L.head hLne = ⟨a, ha⟩ := rfl
  have hLlast : L.getLast hLne = ⟨b, hb⟩ := by simp [L]
  rw [hLlen, hLhd, hLlast] at hp
  exact hnoH hp

/-- Helper for `f10_path_len_ge_8`: rule out `Sup.card = 6` (`K_{6,4}` + 3-matching on 10 vertices
    always admits a spanning 9-path between any two distinct vertices `a, b`). -/
lemma f10_no_sup6 {U : Type*} [Fintype U] [DecidableEq U] {H : SimpleGraph U} [DecidableRel H.Adj]
    (hUcard : Fintype.card U = 10) {a b : U} (hab : a ≠ b)
    (hnoH : ¬ HasPathIn H univ 9 a b)
    {Sup : Finset U} (hSup6 : Sup.card = 6)
    (hnon_card4 : ∀ u ∈ Sup, (Sup.filter fun v => v ≠ u ∧ ¬ H.Adj u v).card = 4)
    (hHX : ∀ u ∈ Sup, ∀ x ∈ (univ \ Sup), H.Adj u x) : False := by
  let X : Finset U := univ \ Sup
  have hX4 : X.card = 4 := by
    have := card_sdiff_add_card_eq_card (subset_univ Sup); rw [card_univ, hUcard, hSup6] at this; dsimp only [X]; omega
  have hSup_deg1 : ∀ u ∈ Sup, (Sup.filter (H.Adj u)).card = 1 := fun u hu => by
    have hdisj : Disjoint (Sup.filter (H.Adj u)) (Sup.filter fun v => v ≠ u ∧ ¬ H.Adj u v) :=
      Finset.disjoint_left.mpr fun v h1 h2 => (mem_filter.mp h2).2.2 (mem_filter.mp h1).2
    have hunion : Sup.filter (H.Adj u) ∪ Sup.filter (fun v => v ≠ u ∧ ¬ H.Adj u v) = Sup.erase u := by
      ext v; simp only [mem_union, mem_filter, mem_erase]
      constructor
      · rintro (⟨hv, hadj⟩ | ⟨hv, hne, _⟩); exact ⟨hadj.ne.symm, hv⟩; exact ⟨hne, hv⟩
      · rintro ⟨hne, hv⟩; by_cases h : H.Adj u v; exact Or.inl ⟨hv, h⟩; exact Or.inr ⟨hv, hne, h⟩
    have hc := card_union_of_disjoint hdisj
    rw [hunion, card_erase_of_mem hu, hSup6, hnon_card4 u hu] at hc; omega
  have hmatch3 : ∃ p0 q0 p1 q1 p2 q2 : U,
      ({p0, q0, p1, q1, p2, q2} : Finset U) = Sup ∧
      [p0, q0, p1, q1, p2, q2].Nodup ∧
      H.Adj p0 q0 ∧ H.Adj p1 q1 ∧ H.Adj p2 q2 := by
    have hstep : ∀ (T : Finset U), T ⊆ Sup → (∀ u ∈ T, ∀ v ∈ Sup, H.Adj u v → v ∈ T) → 2 ≤ T.card →
        ∃ p q : U, p ∈ T ∧ q ∈ T ∧ p ≠ q ∧ H.Adj p q ∧
          ∀ u ∈ T \ {p, q}, ∀ v ∈ Sup, H.Adj u v → v ∈ T \ {p, q} := by
      intro T hTS hTcl hT2
      obtain ⟨p, hpT⟩ := card_pos.mp (by omega : 0 < T.card)
      obtain ⟨q, hq_eq⟩ := card_eq_one.mp (hSup_deg1 p (hTS hpT))
      have hqS : q ∈ Sup := (mem_filter.mp (hq_eq ▸ mem_singleton_self q)).1
      have hpq_adj : H.Adj p q := (mem_filter.mp (hq_eq ▸ mem_singleton_self q)).2
      have hqT : q ∈ T := hTcl p hpT q hqS hpq_adj
      refine ⟨p, q, hpT, hqT, hpq_adj.ne, hpq_adj, fun u hu v hvS huv => ?_⟩
      refine mem_sdiff.mpr ⟨hTcl u (mem_sdiff.mp hu).1 v hvS huv, fun hv_pq => ?_⟩
      rcases mem_insert.mp hv_pq with hvp | hvq
      · rw [hvp] at huv
        have hu_in : u ∈ Sup.filter (H.Adj p) := mem_filter.mpr ⟨hTS (mem_sdiff.mp hu).1, huv.symm⟩
        rw [hq_eq, mem_singleton] at hu_in
        exact (mem_sdiff.mp hu).2 (hu_in ▸ mem_insert_of_mem (mem_singleton_self _))
      · rw [mem_singleton.mp hvq] at huv
        have hq_uniq : Sup.filter (H.Adj q) = {p} := by
          obtain ⟨w, hw_eq⟩ := card_eq_one.mp (hSup_deg1 q hqS)
          have hp_in : p ∈ Sup.filter (H.Adj q) := mem_filter.mpr ⟨hTS hpT, hpq_adj.symm⟩
          rw [hw_eq, mem_singleton] at hp_in; rw [hw_eq, hp_in]
        have hu_in : u ∈ Sup.filter (H.Adj q) := mem_filter.mpr ⟨hTS (mem_sdiff.mp hu).1, huv.symm⟩
        rw [hq_uniq, mem_singleton] at hu_in
        exact (mem_sdiff.mp hu).2 (hu_in ▸ mem_insert_self _ _)
    obtain ⟨p0, q0, hp0, hq0, hpq0, ha0, hcl1⟩ := hstep Sup Subset.rfl (fun _ _ _ hv _ => hv) (by omega)
    let T1 := Sup \ {p0, q0}
    have hT1c : T1.card = 4 := by
      have hsub : ({p0, q0} : Finset U) ⊆ Sup := fun z hz => by rcases mem_insert.mp hz with rfl | hz'; exact hp0; exact (mem_singleton.mp hz') ▸ hq0
      have := card_sdiff_add_card_eq_card hsub; rw [card_pair hpq0, hSup6] at this; dsimp only [T1]; omega
    obtain ⟨p1, q1, hp1, hq1, hpq1, ha1, hcl2⟩ := hstep T1 sdiff_subset hcl1 (by omega)
    let T2 := T1 \ {p1, q1}
    have hT2c : T2.card = 2 := by
      have hsub : ({p1, q1} : Finset U) ⊆ T1 := fun z hz => by rcases mem_insert.mp hz with rfl | hz'; exact hp1; exact (mem_singleton.mp hz') ▸ hq1
      have := card_sdiff_add_card_eq_card hsub; rw [card_pair hpq1, hT1c] at this; dsimp only [T2]; omega
    obtain ⟨p2, q2, hp2, hq2, hpq2, ha2, _⟩ := hstep T2 (sdiff_subset.trans sdiff_subset) hcl2 (by omega)
    have hnd : [p0, q0, p1, q1, p2, q2].Nodup := by
      have hp1n : p1 ≠ p0 ∧ p1 ≠ q0 := by have := (mem_sdiff.mp hp1).2; simp [not_or] at this; exact this
      have hq1n : q1 ≠ p0 ∧ q1 ≠ q0 := by have := (mem_sdiff.mp hq1).2; simp [not_or] at this; exact this
      have hp2n1 : p2 ≠ p1 ∧ p2 ≠ q1 := by have := (mem_sdiff.mp hp2).2; simp [not_or] at this; exact this
      have hq2n1 : q2 ≠ p1 ∧ q2 ≠ q1 := by have := (mem_sdiff.mp hq2).2; simp [not_or] at this; exact this
      have hp2n0 : p2 ≠ p0 ∧ p2 ≠ q0 := by have := (mem_sdiff.mp (mem_sdiff.mp hp2).1).2; simp [not_or] at this; exact this
      have hq2n0 : q2 ≠ p0 ∧ q2 ≠ q0 := by have := (mem_sdiff.mp (mem_sdiff.mp hq2).1).2; simp [not_or] at this; exact this
      simp [hpq0, hpq1, hpq2, hp1n.1.symm, hp1n.2.symm, hq1n.1.symm, hq1n.2.symm,
        hp2n0.1.symm, hp2n0.2.symm, hq2n0.1.symm, hq2n0.2.symm, hp2n1.1.symm, hp2n1.2.symm, hq2n1.1.symm, hq2n1.2.symm]
    have hEqS : ({p0, q0, p1, q1, p2, q2} : Finset U) = Sup := by
      refine eq_of_subset_of_card_le (fun z hz => by
        simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
        · exact hp0
        · exact hq0
        · exact (mem_sdiff.mp hp1).1
        · exact (mem_sdiff.mp hq1).1
        · exact (mem_sdiff.mp (mem_sdiff.mp hp2).1).1
        · exact (mem_sdiff.mp (mem_sdiff.mp hq2).1).1) ?_
      have h6 : [p0, q0, p1, q1, p2, q2].toFinset.card = 6 := List.toFinset_card_of_nodup hnd
      have hto : [p0, q0, p1, q1, p2, q2].toFinset = {p0, q0, p1, q1, p2, q2} := by ext z; simp
      rw [← hto, h6, hSup6]
    exact ⟨p0, q0, p1, q1, p2, q2, hEqS, hnd, ha0, ha1, ha2⟩
  have hkill_list : ∀ (L : List U), L.length = 10 → L.Nodup → L.IsChain H.Adj →
      ∀ hne : L ≠ [], L.head hne = a → L.getLast hne = b → False := by
    intro L hlen hnd hch hne hhd hlast
    have hp := IsSimplePath.to_hasPathIn (G := H) (S := univ) ⟨hnd, hch⟩ (fun _ _ => mem_univ _) hne
    rw [hlen, hhd, hlast] at hp; exact hnoH hp
  obtain ⟨p0, q0, p1, q1, p2, q2, hSupEq, hMnd, ha0, ha1, ha2⟩ := hmatch3
  have hdisjSX : ∀ u ∈ Sup, ∀ x ∈ X, u ≠ x := fun u hu x hx h => (mem_sdiff.mp hx).2 (h ▸ hu)
  have hnodup_of_cov : ∀ (B L : List U), B.Nodup → L.length = B.length →
      (∀ z ∈ B, z ∈ L) → L.Nodup := fun B L hBnd hlen hcov => by
    rw [← List.dedup_eq_self]
    have hsub : B.toFinset ⊆ L.dedup.toFinset := fun z hz =>
      List.mem_toFinset.mpr (List.mem_dedup.mpr (hcov z (List.mem_toFinset.mp hz)))
    have hc := card_le_card hsub
    rw [List.toFinset_card_of_nodup hBnd, List.toFinset_card_of_nodup (List.nodup_dedup L)] at hc
    exact (List.dedup_sublist L).eq_of_length (le_antisymm (List.dedup_sublist L).length_le (by omega))
  have hcov6 : ∀ (a0 a1 a2 a3 a4 a5 : U) (L : List U),
      a0 ∈ L → a1 ∈ L → a2 ∈ L → a3 ∈ L → a4 ∈ L → a5 ∈ L →
      ∀ z ∈ [a0, a1, a2, a3, a4, a5], z ∈ L := fun a0 a1 a2 a3 a4 a5 L h0 h1 h2 h3 h4 h5 z hz => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have hcov10 : ∀ (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : U) (L : List U),
      a0 ∈ L → a1 ∈ L → a2 ∈ L → a3 ∈ L → a4 ∈ L →
      a5 ∈ L → a6 ∈ L → a7 ∈ L → a8 ∈ L → a9 ∈ L →
      ∀ z ∈ [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9], z ∈ L :=
    fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 L h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 z hz => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have henumX : ∀ (x0 x1 x2 x3 : U), [x0, x1, x2, x3].Nodup → (∀ z ∈ [x0, x1, x2, x3], z ∈ X) →
      ∀ (u0 v0 u1 v1 u2 v2 : U), [u0, v0, u1, v1, u2, v2].Nodup → (∀ z ∈ [u0, v0, u1, v1, u2, v2], z ∈ Sup) →
      H.Adj u0 v0 → H.Adj u1 v1 → H.Adj u2 v2 →
      (a = x0 ∧ b = x3) ∨ (a = x0 ∧ b = v2) ∨ (a = u0 ∧ b = v2) ∨ (a = u0 ∧ b = v0) → False := by
    intro x0 x1 x2 x3 hXnd hXmem u0 v0 u1 v1 u2 v2 hUnd hUmem hu0 hu1 hu2 hcase
    have hSX : ∀ u ∈ [u0, v0, u1, v1, u2, v2], ∀ x ∈ [x0, x1, x2, x3], H.Adj u x ∧ u ≠ x := fun u hu x hx =>
      ⟨hHX u (hUmem u hu) x (hXmem x hx), hdisjSX u (hUmem u hu) x (hXmem x hx)⟩
    have hbase_nd : [x0, x1, x2, x3, u0, v0, u1, v1, u2, v2].Nodup := by
      change ([x0, x1, x2, x3] ++ [u0, v0, u1, v1, u2, v2]).Nodup
      rw [List.nodup_append]
      exact ⟨hXnd, hUnd, fun x hx u hu hEq => (hSX u hu x hx).2 hEq.symm⟩
    rcases hcase with ⟨haE, hbE⟩ | ⟨haE, hbE⟩ | ⟨haE, hbE⟩ | ⟨haE, hbE⟩
    · let L : List U := [x0, u0, v0, x1, u1, v1, x2, u2, v2, x3]
      refine hkill_list L rfl (hnodup_of_cov _ L hbase_nd rfl
        (hcov10 _ _ _ _ _ _ _ _ _ _ L (by simp [L]) (by simp [L]) (by simp [L]) (by simp [L])
          (by simp [L]) (by simp [L]) (by simp [L]) (by simp [L]) (by simp [L]) (by simp [L])))
        ?_ (List.cons_ne_nil _ _) haE.symm hbE.symm
      dsimp only [L]
      exact List.isChain_cons_cons.mpr ⟨(hSX u0 (by simp) x0 (by simp)).1.symm,
        List.isChain_cons_cons.mpr ⟨hu0,
        List.isChain_cons_cons.mpr ⟨(hSX v0 (by simp) x1 (by simp)).1,
        List.isChain_cons_cons.mpr ⟨(hSX u1 (by simp) x1 (by simp)).1.symm,
        List.isChain_cons_cons.mpr ⟨hu1,
        List.isChain_cons_cons.mpr ⟨(hSX v1 (by simp) x2 (by simp)).1,
        List.isChain_cons_cons.mpr ⟨(hSX u2 (by simp) x2 (by simp)).1.symm,
        List.isChain_cons_cons.mpr ⟨hu2,
        List.isChain_cons_cons.mpr ⟨(hSX v2 (by simp) x3 (by simp)).1, List.isChain_singleton _⟩⟩⟩⟩⟩⟩⟩⟩⟩
    · let L : List U := [x0, u0, v0, x1, u1, v1, x2, u2, x3, v2]
      refine hkill_list L rfl (hnodup_of_cov _ L hbase_nd rfl
        (hcov10 _ _ _ _ _ _ _ _ _ _ L (by simp [L]) (by simp [L]) (by simp [L]) (by simp [L])
          (by simp [L]) (by simp [L]) (by simp [L]) (by simp [L]) (by simp [L]) (by simp [L])))
        ?_ (List.cons_ne_nil _ _) haE.symm hbE.symm
      dsimp only [L]
      exact List.isChain_cons_cons.mpr ⟨(hSX u0 (by simp) x0 (by simp)).1.symm,
        List.isChain_cons_cons.mpr ⟨hu0,
        List.isChain_cons_cons.mpr ⟨(hSX v0 (by simp) x1 (by simp)).1,
        List.isChain_cons_cons.mpr ⟨(hSX u1 (by simp) x1 (by simp)).1.symm,
        List.isChain_cons_cons.mpr ⟨hu1,
        List.isChain_cons_cons.mpr ⟨(hSX v1 (by simp) x2 (by simp)).1,
        List.isChain_cons_cons.mpr ⟨(hSX u2 (by simp) x2 (by simp)).1.symm,
        List.isChain_cons_cons.mpr ⟨(hSX u2 (by simp) x3 (by simp)).1,
        List.isChain_cons_cons.mpr ⟨(hSX v2 (by simp) x3 (by simp)).1.symm, List.isChain_singleton _⟩⟩⟩⟩⟩⟩⟩⟩⟩
    · let L : List U := [u0, x0, v0, x1, u1, v1, x2, u2, x3, v2]
      refine hkill_list L rfl (hnodup_of_cov _ L hbase_nd rfl
        (hcov10 _ _ _ _ _ _ _ _ _ _ L (by simp [L]) (by simp [L]) (by simp [L]) (by simp [L])
          (by simp [L]) (by simp [L]) (by simp [L]) (by simp [L]) (by simp [L]) (by simp [L])))
        ?_ (List.cons_ne_nil _ _) haE.symm hbE.symm
      dsimp only [L]
      exact List.isChain_cons_cons.mpr ⟨(hSX u0 (by simp) x0 (by simp)).1,
        List.isChain_cons_cons.mpr ⟨(hSX v0 (by simp) x0 (by simp)).1.symm,
        List.isChain_cons_cons.mpr ⟨(hSX v0 (by simp) x1 (by simp)).1,
        List.isChain_cons_cons.mpr ⟨(hSX u1 (by simp) x1 (by simp)).1.symm,
        List.isChain_cons_cons.mpr ⟨hu1,
        List.isChain_cons_cons.mpr ⟨(hSX v1 (by simp) x2 (by simp)).1,
        List.isChain_cons_cons.mpr ⟨(hSX u2 (by simp) x2 (by simp)).1.symm,
        List.isChain_cons_cons.mpr ⟨(hSX u2 (by simp) x3 (by simp)).1,
        List.isChain_cons_cons.mpr ⟨(hSX v2 (by simp) x3 (by simp)).1.symm, List.isChain_singleton _⟩⟩⟩⟩⟩⟩⟩⟩⟩
    · let L : List U := [u0, x0, u1, v1, x1, u2, x2, v2, x3, v0]
      refine hkill_list L rfl (hnodup_of_cov _ L hbase_nd rfl
        (hcov10 _ _ _ _ _ _ _ _ _ _ L (by simp [L]) (by simp [L]) (by simp [L]) (by simp [L])
          (by simp [L]) (by simp [L]) (by simp [L]) (by simp [L]) (by simp [L]) (by simp [L])))
        ?_ (List.cons_ne_nil _ _) haE.symm hbE.symm
      dsimp only [L]
      exact List.isChain_cons_cons.mpr ⟨(hSX u0 (by simp) x0 (by simp)).1,
        List.isChain_cons_cons.mpr ⟨(hSX u1 (by simp) x0 (by simp)).1.symm,
        List.isChain_cons_cons.mpr ⟨hu1,
        List.isChain_cons_cons.mpr ⟨(hSX v1 (by simp) x1 (by simp)).1,
        List.isChain_cons_cons.mpr ⟨(hSX u2 (by simp) x1 (by simp)).1.symm,
        List.isChain_cons_cons.mpr ⟨(hSX u2 (by simp) x2 (by simp)).1,
        List.isChain_cons_cons.mpr ⟨(hSX v2 (by simp) x2 (by simp)).1.symm,
        List.isChain_cons_cons.mpr ⟨(hSX v2 (by simp) x3 (by simp)).1,
        List.isChain_cons_cons.mpr ⟨(hSX v0 (by simp) x3 (by simp)).1.symm, List.isChain_singleton _⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hX_list : ∀ (S1 : Finset U), S1.card = 4 → ∃ x0 x1 x2 x3 : U,
      [x0, x1, x2, x3].Nodup ∧ (∀ z ∈ [x0, x1, x2, x3], z ∈ S1) ∧ ({x0, x1, x2, x3} : Finset U) = S1 := by
    intro S1 h4
    obtain ⟨x0, hx0⟩ := card_pos.mp (by omega : 0 < S1.card)
    obtain ⟨x1, x2, x3, h12, h13, h23, heq3⟩ := card_eq_three.mp (show (S1.erase x0).card = 3 by rw [card_erase_of_mem hx0, h4])
    have h0n : x0 ≠ x1 ∧ x0 ≠ x2 ∧ x0 ≠ x3 := ⟨fun h => (ne_of_mem_erase (heq3 ▸ mem_insert_self _ _)) h.symm,
      fun h => (ne_of_mem_erase (heq3 ▸ mem_insert_of_mem (mem_insert_self _ _))) h.symm,
      fun h => (ne_of_mem_erase (heq3 ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))) h.symm⟩
    have hnd : [x0, x1, x2, x3].Nodup := by simp [h0n.1, h0n.2.1, h0n.2.2, h12, h13, h23]
    have hEq : ({x0, x1, x2, x3} : Finset U) = S1 := by rw [← insert_erase hx0, heq3]
    exact ⟨x0, x1, x2, x3, hnd, fun z hz => hEq ▸ (by simpa using hz), hEq⟩
  have hUmem0 : ∀ z ∈ [p0, q0, p1, q1, p2, q2], z ∈ Sup := fun z hz => hSupEq ▸ (by simpa using hz)
  have hplace_one : ∀ w ∈ Sup, ∃ u0 v0 u1 v1 u2 v2 : U,
      [u0, v0, u1, v1, u2, v2].Nodup ∧ (∀ z ∈ [u0, v0, u1, v1, u2, v2], z ∈ Sup) ∧
      H.Adj u0 v0 ∧ H.Adj u1 v1 ∧ H.Adj u2 v2 ∧ v2 = w := by
    intro w hw
    rw [← hSupEq] at hw; simp only [mem_insert, mem_singleton] at hw
    have hmk : ∀ a0 a1 a2 a3 a4 a5 : U,
        p0 ∈ [a0, a1, a2, a3, a4, a5] → q0 ∈ [a0, a1, a2, a3, a4, a5] →
        p1 ∈ [a0, a1, a2, a3, a4, a5] → q1 ∈ [a0, a1, a2, a3, a4, a5] →
        p2 ∈ [a0, a1, a2, a3, a4, a5] → q2 ∈ [a0, a1, a2, a3, a4, a5] →
        a0 ∈ Sup → a1 ∈ Sup → a2 ∈ Sup → a3 ∈ Sup → a4 ∈ Sup → a5 ∈ Sup →
        [a0, a1, a2, a3, a4, a5].Nodup ∧ ∀ z ∈ [a0, a1, a2, a3, a4, a5], z ∈ Sup :=
      fun a0 a1 a2 a3 a4 a5 hp0 hq0 hp1 hq1 hp2 hq2 m0 m1 m2 m3 m4 m5 =>
        ⟨hnodup_of_cov _ _ hMnd rfl (hcov6 _ _ _ _ _ _ _ hp0 hq0 hp1 hq1 hp2 hq2), fun z hz => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption⟩
    have mp0 : p0 ∈ Sup := hUmem0 p0 (by simp)
    have mq0 : q0 ∈ Sup := hUmem0 q0 (by simp)
    have mp1 : p1 ∈ Sup := hUmem0 p1 (by simp)
    have mq1 : q1 ∈ Sup := hUmem0 q1 (by simp)
    have mp2 : p2 ∈ Sup := hUmem0 p2 (by simp)
    have mq2 : q2 ∈ Sup := hUmem0 q2 (by simp)
    rcases hw with h | h | h | h | h | h
    · have h' := hmk p1 q1 p2 q2 q0 p0 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) mp1 mq1 mp2 mq2 mq0 mp0
      exact ⟨p1, q1, p2, q2, q0, p0, h'.1, h'.2, ha1, ha2, ha0.symm, h.symm⟩
    · have h' := hmk p1 q1 p2 q2 p0 q0 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) mp1 mq1 mp2 mq2 mp0 mq0
      exact ⟨p1, q1, p2, q2, p0, q0, h'.1, h'.2, ha1, ha2, ha0, h.symm⟩
    · have h' := hmk p0 q0 p2 q2 q1 p1 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) mp0 mq0 mp2 mq2 mq1 mp1
      exact ⟨p0, q0, p2, q2, q1, p1, h'.1, h'.2, ha0, ha2, ha1.symm, h.symm⟩
    · have h' := hmk p0 q0 p2 q2 p1 q1 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) mp0 mq0 mp2 mq2 mp1 mq1
      exact ⟨p0, q0, p2, q2, p1, q1, h'.1, h'.2, ha0, ha2, ha1, h.symm⟩
    · have h' := hmk p0 q0 p1 q1 q2 p2 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) mp0 mq0 mp1 mq1 mq2 mp2
      exact ⟨p0, q0, p1, q1, q2, p2, h'.1, h'.2, ha0, ha1, ha2.symm, h.symm⟩
    · exact ⟨p0, q0, p1, q1, p2, q2, hMnd, hUmem0, ha0, ha1, ha2, h.symm⟩
  have hplace_two : ∀ w1 ∈ Sup, ∀ w2 ∈ Sup, w1 ≠ w2 → ∃ u0 v0 u1 v1 u2 v2 : U,
      [u0, v0, u1, v1, u2, v2].Nodup ∧ (∀ z ∈ [u0, v0, u1, v1, u2, v2], z ∈ Sup) ∧
      H.Adj u0 v0 ∧ H.Adj u1 v1 ∧ H.Adj u2 v2 ∧ u0 = w1 ∧ (v2 = w2 ∨ v0 = w2) := by
    intro w1 hw1 w2 hw2 h12
    obtain ⟨u0, v0, u1, v1, u2, v2, hnd, hmem, hb0, hb1, hb2, hv2⟩ := hplace_one w2 hw2
    have hEqU : ({u0, v0, u1, v1, u2, v2} : Finset U) = Sup :=
      eq_of_subset_of_card_le (fun z hz => hmem z (by simpa using hz)) (by
        have hc := List.toFinset_card_of_nodup hnd
        have hto : [u0, v0, u1, v1, u2, v2].toFinset = {u0, v0, u1, v1, u2, v2} := by ext z; simp
        rw [← hto, hc, hSup6]; simp)
    rw [← hEqU] at hw1; simp only [mem_insert, mem_singleton] at hw1
    have hmk : ∀ a0 a1 a2 a3 a4 a5 : U,
        u0 ∈ [a0, a1, a2, a3, a4, a5] → v0 ∈ [a0, a1, a2, a3, a4, a5] →
        u1 ∈ [a0, a1, a2, a3, a4, a5] → v1 ∈ [a0, a1, a2, a3, a4, a5] →
        u2 ∈ [a0, a1, a2, a3, a4, a5] → v2 ∈ [a0, a1, a2, a3, a4, a5] →
        a0 ∈ Sup → a1 ∈ Sup → a2 ∈ Sup → a3 ∈ Sup → a4 ∈ Sup → a5 ∈ Sup →
        [a0, a1, a2, a3, a4, a5].Nodup ∧ ∀ z ∈ [a0, a1, a2, a3, a4, a5], z ∈ Sup :=
      fun a0 a1 a2 a3 a4 a5 hu0 hv0 hu1 hv1 hu2 hv2 m0 m1 m2 m3 m4 m5 =>
        ⟨hnodup_of_cov _ _ hnd rfl (hcov6 _ _ _ _ _ _ _ hu0 hv0 hu1 hv1 hu2 hv2), fun z hz => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption⟩
    have mu0 : u0 ∈ Sup := hmem u0 (by simp)
    have mv0 : v0 ∈ Sup := hmem v0 (by simp)
    have mu1 : u1 ∈ Sup := hmem u1 (by simp)
    have mv1 : v1 ∈ Sup := hmem v1 (by simp)
    have mu2 : u2 ∈ Sup := hmem u2 (by simp)
    have mv2 : v2 ∈ Sup := hmem v2 (by simp)
    rcases hw1 with h | h | h | h | h | h
    · exact ⟨u0, v0, u1, v1, u2, v2, hnd, hmem, hb0, hb1, hb2, h.symm, Or.inl hv2⟩
    · have h' := hmk v0 u0 u1 v1 u2 v2 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) mv0 mu0 mu1 mv1 mu2 mv2
      exact ⟨v0, u0, u1, v1, u2, v2, h'.1, h'.2, hb0.symm, hb1, hb2, h.symm, Or.inl hv2⟩
    · have h' := hmk u1 v1 u0 v0 u2 v2 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) mu1 mv1 mu0 mv0 mu2 mv2
      exact ⟨u1, v1, u0, v0, u2, v2, h'.1, h'.2, hb1, hb0, hb2, h.symm, Or.inl hv2⟩
    · have h' := hmk v1 u1 u0 v0 u2 v2 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) mv1 mu1 mu0 mv0 mu2 mv2
      exact ⟨v1, u1, u0, v0, u2, v2, h'.1, h'.2, hb1.symm, hb0, hb2, h.symm, Or.inl hv2⟩
    · have h' := hmk u2 v2 u0 v0 u1 v1 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) mu2 mv2 mu0 mv0 mu1 mv1
      exact ⟨u2, v2, u0, v0, u1, v1, h'.1, h'.2, hb2, hb0, hb1, h.symm, Or.inr hv2⟩
    · exact (h12 (h.trans hv2)).elim
  by_cases haS : a ∈ Sup <;> by_cases hbS : b ∈ Sup
  · obtain ⟨x0, x1, x2, x3, hXnd, hXmem, _⟩ := hX_list X hX4
    obtain ⟨u0, v0, u1, v1, u2, v2, hUnd, hUmem, hu0, hu1, hu2, h1, h2⟩ := hplace_two a haS b hbS hab
    rcases h2 with h2 | h2
    · exact henumX x0 x1 x2 x3 hXnd hXmem u0 v0 u1 v1 u2 v2 hUnd hUmem hu0 hu1 hu2 (Or.inr (Or.inr (Or.inl ⟨h1.symm, h2.symm⟩)))
    · exact henumX x0 x1 x2 x3 hXnd hXmem u0 v0 u1 v1 u2 v2 hUnd hUmem hu0 hu1 hu2 (Or.inr (Or.inr (Or.inr ⟨h1.symm, h2.symm⟩)))
  · have hbX : b ∈ X := mem_sdiff.mpr ⟨mem_univ _, hbS⟩
    obtain ⟨y1, y2, y3, h12, h13, h23, heq3⟩ := card_eq_three.mp (show (X.erase b).card = 3 by rw [card_erase_of_mem hbX, hX4])
    have hbn : b ≠ y1 ∧ b ≠ y2 ∧ b ≠ y3 :=
      ⟨fun h => (ne_of_mem_erase (heq3 ▸ mem_insert_self _ _)) h.symm,
       fun h => (ne_of_mem_erase (heq3 ▸ mem_insert_of_mem (mem_insert_self _ _))) h.symm,
       fun h => (ne_of_mem_erase (heq3 ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))) h.symm⟩
    have hXnd : [b, y1, y2, y3].Nodup := by simp [hbn.1, hbn.2.1, hbn.2.2, h12, h13, h23]
    have hXmem : ∀ z ∈ [b, y1, y2, y3], z ∈ X := fun z hz => by
      have hEq : ({b, y1, y2, y3} : Finset U) = X := by rw [← insert_erase hbX, heq3]
      exact hEq ▸ (by simpa using hz)
    obtain ⟨u0, v0, u1, v1, u2, v2, hUnd, hUmem, hu0, hu1, hu2, hv2⟩ := hplace_one a haS
    have hno_rev : ¬ HasPathIn H univ 9 b a := fun hp => hnoH hp.symm
    let L : List U := [b, u0, v0, y1, u1, v1, y2, u2, y3, v2]
    have hLnd : L.Nodup := by
      have hbase : ([b, y1, y2, y3] ++ [u0, v0, u1, v1, u2, v2]).Nodup := by
        rw [List.nodup_append]
        exact ⟨hXnd, hUnd, fun x hx u hu hEq => hdisjSX u (hUmem u hu) x (hXmem x hx) hEq.symm⟩
      exact hnodup_of_cov _ L hbase rfl
        (hcov10 _ _ _ _ _ _ _ _ _ _ L (by simp [L]) (by simp [L]) (by simp [L]) (by simp [L])
          (by simp [L]) (by simp [L]) (by simp [L]) (by simp [L]) (by simp [L]) (by simp [L]))
    have hSX : ∀ u ∈ [u0, v0, u1, v1, u2, v2], ∀ x ∈ [b, y1, y2, y3], H.Adj u x := fun u hu x hx =>
      hHX u (hUmem u hu) x (hXmem x hx)
    have hLch : L.IsChain H.Adj := by
      dsimp only [L]
      exact List.isChain_cons_cons.mpr ⟨(hSX u0 (by simp) b (by simp)).symm,
        List.isChain_cons_cons.mpr ⟨hu0,
        List.isChain_cons_cons.mpr ⟨hSX v0 (by simp) y1 (by simp),
        List.isChain_cons_cons.mpr ⟨(hSX u1 (by simp) y1 (by simp)).symm,
        List.isChain_cons_cons.mpr ⟨hu1,
        List.isChain_cons_cons.mpr ⟨hSX v1 (by simp) y2 (by simp),
        List.isChain_cons_cons.mpr ⟨(hSX u2 (by simp) y2 (by simp)).symm,
        List.isChain_cons_cons.mpr ⟨hSX u2 (by simp) y3 (by simp),
        List.isChain_cons_cons.mpr ⟨(hSX v2 (by simp) y3 (by simp)).symm, List.isChain_singleton _⟩⟩⟩⟩⟩⟩⟩⟩⟩
    have hp := IsSimplePath.to_hasPathIn (G := H) (S := univ) ⟨hLnd, hLch⟩ (fun _ _ => mem_univ _) (List.cons_ne_nil _ _)
    have hLlast : L.getLast (List.cons_ne_nil _ _) = a := by simp [L, hv2]
    rw [hLlast] at hp; exact hno_rev hp
  · have haX : a ∈ X := mem_sdiff.mpr ⟨mem_univ _, haS⟩
    obtain ⟨y1, y2, y3, h12, h13, h23, heq3⟩ := card_eq_three.mp (show (X.erase a).card = 3 by rw [card_erase_of_mem haX, hX4])
    have han : a ≠ y1 ∧ a ≠ y2 ∧ a ≠ y3 :=
      ⟨fun h => (ne_of_mem_erase (heq3 ▸ mem_insert_self _ _)) h.symm,
       fun h => (ne_of_mem_erase (heq3 ▸ mem_insert_of_mem (mem_insert_self _ _))) h.symm,
       fun h => (ne_of_mem_erase (heq3 ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))) h.symm⟩
    have hXnd : [a, y1, y2, y3].Nodup := by simp [han.1, han.2.1, han.2.2, h12, h13, h23]
    have hXmem : ∀ z ∈ [a, y1, y2, y3], z ∈ X := fun z hz => by
      have hEq : ({a, y1, y2, y3} : Finset U) = X := by rw [← insert_erase haX, heq3]
      exact hEq ▸ (by simpa using hz)
    obtain ⟨u0, v0, u1, v1, u2, v2, hUnd, hUmem, hu0, hu1, hu2, hv2⟩ := hplace_one b hbS
    exact henumX a y1 y2 y3 hXnd hXmem u0 v0 u1 v1 u2 v2 hUnd hUmem hu0 hu1 hu2 (Or.inr (Or.inl ⟨rfl, hv2.symm⟩))
  · have haX : a ∈ X := mem_sdiff.mpr ⟨mem_univ _, haS⟩
    have hbX : b ∈ X := mem_sdiff.mpr ⟨mem_univ _, hbS⟩
    obtain ⟨y1, y2, h12, heq2⟩ := card_eq_two.mp (show ((X.erase a).erase b).card = 2 by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hab.symm, hbX⟩), card_erase_of_mem haX, hX4])
    have hy1_ne : y1 ≠ a ∧ y1 ≠ b :=
      ⟨ne_of_mem_erase (mem_of_mem_erase (heq2 ▸ mem_insert_self _ _)), ne_of_mem_erase (heq2 ▸ mem_insert_self _ _)⟩
    have hy2_ne : y2 ≠ a ∧ y2 ≠ b :=
      ⟨ne_of_mem_erase (mem_of_mem_erase (heq2 ▸ mem_insert_of_mem (mem_singleton_self _))),
       ne_of_mem_erase (heq2 ▸ mem_insert_of_mem (mem_singleton_self _))⟩
    have hXnd : [a, y1, y2, b].Nodup := by
      simp [hab, hy1_ne.1.symm, hy2_ne.1.symm, h12, hy1_ne.2, hy2_ne.2]
    have hXmem : ∀ z ∈ [a, y1, y2, b], z ∈ X := fun z hz => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · exact haX
      · exact mem_of_mem_erase (mem_of_mem_erase (heq2 ▸ mem_insert_self _ _))
      · exact mem_of_mem_erase (mem_of_mem_erase (heq2 ▸ mem_insert_of_mem (mem_singleton_self _)))
      · exact hbX
    exact henumX a y1 y2 b hXnd hXmem p0 q0 p1 q1 p2 q2 hMnd hUmem0 ha0 ha1 ha2 (Or.inl ⟨rfl, rfl⟩)

/-- Paper §8.6 (`f = 10` path lemma): if `F.card = 10`, `∀ v ∈ F, 5 <= degIn G F v`, and
    `32 <= edgeCountIn G F`, then every two distinct `a, b ∈ F` have a path of length `9` OR `8`
    inside `F`. -/
lemma f10_path_len_ge_8 [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {F : Finset V} (hF10 : F.card = 10) (hdeg : ∀ v ∈ F, 5 ≤ degIn G F v)
    (hEF32 : 32 ≤ edgeCountIn G F)
    {a b : V} (ha : a ∈ F) (hb : b ∈ F) (hab : a ≠ b) :
    HasPathIn G F 9 a b ∨ HasPathIn G F 8 a b := by
  by_cases h9 : HasPathIn G F 9 a b
  · exact Or.inl h9
  let U := {v : V // v ∈ F}
  have hUcard : Fintype.card U = 10 := by rw [Fintype.card_coe, hF10]
  let Gsub : SimpleGraph U :=
    { Adj := fun x y => G.Adj x.1 y.1
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun x h => h.ne rfl⟩ }
  have hdeg_sub : ∀ x : U, degIn Gsub univ x = degIn G F x.1 := fun x => by
    unfold degIn
    refine Finset.card_bij (fun y _ => y.1) (fun y hy => mem_filter.mpr ⟨y.2, (mem_filter.mp hy).2⟩)
      (fun y1 _ y2 _ hEq => Subtype.ext hEq) (fun v hv => ?_)
    obtain ⟨hvF, hxv⟩ := mem_filter.mp hv
    exact ⟨⟨v, hvF⟩, mem_filter.mpr ⟨mem_univ _, hxv⟩, rfl⟩
  have hEG_sub : edgeCountIn Gsub univ = edgeCountIn G F := by
    have h1 := two_mul_edgeCountIn_eq_sum_degIn Gsub univ
    have h2 := two_mul_edgeCountIn_eq_sum_degIn G F
    have hsum : ∑ x : U, degIn Gsub univ x = ∑ v ∈ F, degIn G F v := by
      refine Finset.sum_bij (fun x _ => x.1) (fun x _ => x.2) (fun x1 _ x2 _ h => Subtype.ext h)
        (fun v hv => ⟨⟨v, hv⟩, mem_univ _, rfl⟩) (fun x _ => hdeg_sub x)
    omega
  have hno_sub : ¬ HasPathIn Gsub univ 9 ⟨a, ha⟩ ⟨b, hb⟩ := by
    rintro ⟨f, hfinj, _, hf0, hflast, hfadj⟩
    exact h9 ⟨fun i => (f i).1, fun i j hEq => hfinj (Subtype.ext hEq), fun i => (f i).2,
      congrArg Subtype.val hf0, congrArg Subtype.val hflast, hfadj⟩
  obtain ⟨H, hGH, hnoH, hclH⟩ := exists_maximal_no_ham_path (V := U) (n := 10) (by omega) hUcard Gsub
    (a := ⟨a, ha⟩) (b := ⟨b, hb⟩) (fun h => hab (congrArg Subtype.val h)) hno_sub
  classical
  let Sup : Finset U := univ.filter fun u => ∃ v : U, v ≠ u ∧ ¬ H.Adj u v
  have hSup_deg5 : ∀ u ∈ Sup, degIn H univ u = 5 := fun u hu => by
    obtain ⟨v, hvu, hnuv⟩ := (mem_filter.mp hu).2
    have hsum := hclH u v hvu.symm hnuv
    have hdu : 5 ≤ degIn H univ u := (hdeg u.1 u.2).trans ((hdeg_sub u) ▸ degIn_mono_graph hGH univ u)
    have hdv : 5 ≤ degIn H univ v := (hdeg v.1 v.2).trans ((hdeg_sub v) ▸ degIn_mono_graph hGH univ v)
    omega
  have hSup_orig : ∀ u ∈ Sup, ∀ v : U, H.Adj u v ↔ G.Adj u.1 v.1 := fun u hu v => by
    have hsub : univ.filter (Gsub.Adj u) ⊆ univ.filter (H.Adj u) := fun w hw =>
      mem_filter.mpr ⟨mem_univ _, hGH (mem_filter.mp hw).2⟩
    have hcard_le : (univ.filter (H.Adj u)).card ≤ (univ.filter (Gsub.Adj u)).card := by
      change degIn H univ u ≤ degIn Gsub univ u
      rw [hSup_deg5 u hu, hdeg_sub u]; exact hdeg u.1 u.2
    have hEq := eq_of_subset_of_card_le hsub hcard_le
    constructor
    · intro hadj
      exact show Gsub.Adj u v from (mem_filter.mp (hEq.symm ▸ mem_filter.mpr ⟨mem_univ v, hadj⟩)).2
    · intro hadj; exact hGH hadj
  have hSup_nonempty : Sup.Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    have hHcl : ∀ x y : U, x ≠ y → H.Adj x y := fun x y hxy => by
      by_contra hn
      have hx : x ∈ Sup := mem_filter.mpr ⟨mem_univ _, y, hxy.symm, hn⟩
      rw [hemp] at hx; exact notMem_empty x hx
    let rest : List U := ((univ : Finset U).erase ⟨a, ha⟩ |>.erase ⟨b, hb⟩).toList
    have hrest_len : rest.length = 8 := by
      rw [length_toList, card_erase_of_mem (mem_erase.mpr ⟨fun h => hab (congrArg Subtype.val h).symm, mem_univ _⟩),
        card_erase_of_mem (mem_univ _), card_univ, hUcard]
    let L : List U := (⟨a, ha⟩ :: rest) ++ [⟨b, hb⟩]
    have hLnd : L.Nodup := by
      dsimp only [L]; rw [List.nodup_append]
      refine ⟨List.nodup_cons.mpr ⟨fun h => ne_of_mem_erase (mem_of_mem_erase (mem_toList.mp h)) rfl, nodup_toList _⟩,
        List.nodup_singleton _, fun x hx y hy hEq => ?_⟩
      rw [List.mem_singleton.mp hy] at hEq; subst hEq
      rcases List.mem_cons.mp hx with h | h
      · exact hab (congrArg Subtype.val h.symm)
      · exact ne_of_mem_erase (mem_toList.mp h) rfl
    have hLch : L.IsChain H.Adj := List.isChain_iff_getElem.mpr fun k hk => hHcl _ _ fun hEq => by
      have := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hLnd) (a₁ := ⟨k, by omega⟩) (a₂ := ⟨k + 1, hk⟩) hEq)
      dsimp only at this; omega
    have hLne : L ≠ [] := by simp [L]
    have hp := IsSimplePath.to_hasPathIn (G := H) (S := univ) ⟨hLnd, hLch⟩ (fun _ _ => mem_univ _) hLne
    have hLlen : L.length = 10 := by simp [L, hrest_len]
    have hLhd : L.head hLne = ⟨a, ha⟩ := rfl
    have hLlast : L.getLast hLne = ⟨b, hb⟩ := by simp [L]
    rw [hLlen, hLhd, hLlast] at hp; exact hnoH hp
  have hnon_in_Sup : ∀ u ∈ Sup, ∀ v : U, v ≠ u → ¬ H.Adj u v → v ∈ Sup := fun u _ v hvu hnuv =>
    mem_filter.mpr ⟨mem_univ _, u, hvu.symm, fun h => hnuv h.symm⟩
  have hnon_card4 : ∀ u ∈ Sup, (Sup.filter fun v => v ≠ u ∧ ¬ H.Adj u v).card = 4 := fun u hu => by
    have hEq : Sup.filter (fun v => v ≠ u ∧ ¬ H.Adj u v) = (univ.erase u) \ (univ.filter (H.Adj u)) := by
      ext v; simp only [mem_filter, mem_sdiff, mem_erase, mem_univ, true_and, and_true]
      constructor
      · rintro ⟨_, hvu, hnuv⟩; exact ⟨hvu, hnuv⟩
      · rintro ⟨hvu, hnuv⟩; exact ⟨hnon_in_Sup u hu v hvu hnuv, hvu, hnuv⟩
    have hsub : univ.filter (H.Adj u) ⊆ univ.erase u := fun v hv =>
      mem_erase.mpr ⟨(mem_filter.mp hv).2.ne.symm, mem_univ _⟩
    have h1 := card_sdiff_add_card_eq_card hsub
    rw [card_erase_of_mem (mem_univ u), card_univ, hUcard] at h1
    have hd5 : (univ.filter (H.Adj u)).card = 5 := hSup_deg5 u hu
    rw [hEq]; omega
  have hSup_ge5 : 5 ≤ Sup.card := by
    obtain ⟨u0, hu0⟩ := hSup_nonempty
    have hsub : Sup.filter (fun v => v ≠ u0 ∧ ¬ H.Adj u0 v) ⊆ Sup.erase u0 := fun v hv =>
      mem_erase.mpr ⟨(mem_filter.mp hv).2.1, (mem_filter.mp hv).1⟩
    have h1 := card_le_card hsub
    rw [hnon_card4 u0 hu0, card_erase_of_mem hu0] at h1; omega
  have hSup_le6 : Sup.card ≤ 6 := by
    have hsumH : ∑ u : U, degIn H univ u = 2 * edgeCountIn H univ := (two_mul_edgeCountIn_eq_sum_degIn H univ).symm
    have hEH_ge32 : 32 ≤ edgeCountIn H univ := hEF32.trans (hEG_sub ▸ edgeCountIn_mono_graph hGH univ)
    have hsum_non : ∑ u : U, (9 - degIn H univ u) = 90 - 2 * edgeCountIn H univ := by
      have h1 : ∀ u : U, degIn H univ u ≤ 9 := fun u => by
        have := degIn_le_card_sub_one H univ (mem_univ u); rw [card_univ, hUcard] at this; exact this
      have hadd : ∑ u : U, (9 - degIn H univ u) + ∑ u : U, degIn H univ u = 90 := by
        rw [← sum_add_distrib]
        calc ∑ u : U, (9 - degIn H univ u + degIn H univ u) = ∑ _u : U, 9 :=
              sum_congr rfl fun u _ => Nat.sub_add_cancel (h1 u)
          _ = 90 := by rw [sum_const, card_univ, hUcard]; rfl
      omega
    have h4Sup : 4 * Sup.card ≤ ∑ u : U, (9 - degIn H univ u) := by
      calc 4 * Sup.card = ∑ _u ∈ Sup, 4 := by rw [sum_const, smul_eq_mul, mul_comm]
        _ = ∑ u ∈ Sup, (9 - degIn H univ u) := sum_congr rfl fun u hu => by rw [hSup_deg5 u hu]
        _ ≤ ∑ u : U, (9 - degIn H univ u) := sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    omega
  let X : Finset U := univ \ Sup
  have hKX : ∀ u ∈ Sup, ∀ x ∈ X, G.Adj u.1 x.1 := fun u hu x hx => by
    rw [← hSup_orig u hu x]
    by_contra hn
    have hux : x ≠ u := fun h => (mem_sdiff.mp hx).2 (h ▸ hu)
    exact (mem_sdiff.mp hx).2 (hnon_in_Sup u hu x hux hn)
  by_cases hSup5 : Sup.card = 5
  · have hX5 : X.card = 5 := by
      have := card_sdiff_add_card_eq_card (subset_univ Sup); rw [card_univ, hUcard, hSup5] at this; dsimp only [X]; omega
    have henum5_start : ∀ (A : Finset U), A.card = 5 → ∀ x0 ∈ A,
        ∃ f : Fin 5 → U, Function.Injective f ∧ (∀ i, f i ∈ A) ∧ f 0 = x0 := by
      intro A hA5 x0 hx0
      let L := (A.erase x0).toList
      have hLlen : L.length = 4 := by rw [length_toList, card_erase_of_mem hx0, hA5]
      let M := x0 :: L
      have hMlen : M.length = 5 := by simp [M, hLlen]
      have hMnd : M.Nodup := List.nodup_cons.mpr ⟨fun h => ne_of_mem_erase (mem_toList.mp h) rfl, nodup_toList _⟩
      refine ⟨fun i => M[i.val]'(by omega), fun i j hEq => ?_, fun i => ?_, rfl⟩
      · have := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hMnd) (a₁ := ⟨i.val, by omega⟩) (a₂ := ⟨j.val, by omega⟩) hEq)
        exact Fin.ext this
      · have hm : M[i.val]'(by omega) ∈ M := List.getElem_mem _
        dsimp only; rcases List.mem_cons.mp hm with h | h; rw [h]; exact hx0; exact mem_of_mem_erase (mem_toList.mp h)
    have henum5_both : ∀ (A : Finset U), A.card = 5 → ∀ x0 ∈ A, ∀ x4 ∈ A, x0 ≠ x4 →
        ∃ f : Fin 5 → U, Function.Injective f ∧ (∀ i, f i ∈ A) ∧ f 0 = x0 ∧ f 4 = x4 := by
      intro A hA5 x0 hx0 x4 hx4 h04
      let L := ((A.erase x0).erase x4).toList
      have hLlen : L.length = 3 := by
        rw [length_toList, card_erase_of_mem (mem_erase.mpr ⟨h04.symm, hx4⟩), card_erase_of_mem hx0, hA5]
      let M := (x0 :: L) ++ [x4]
      have hMlen : M.length = 5 := by simp [M, hLlen]
      have hMnd : M.Nodup := by
        dsimp only [M]; rw [List.nodup_append]
        refine ⟨List.nodup_cons.mpr ⟨fun h => ne_of_mem_erase (mem_of_mem_erase (mem_toList.mp h)) rfl, nodup_toList _⟩,
          List.nodup_singleton _, fun x hx y hy hEq => ?_⟩
        rw [List.mem_singleton.mp hy] at hEq; subst hEq
        rcases List.mem_cons.mp hx with h | h; exact h04 h.symm; exact ne_of_mem_erase (mem_toList.mp h) rfl
      refine ⟨fun i => M[i.val]'(by omega), fun i j hEq => ?_, fun i => ?_, rfl, ?_⟩
      · have := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hMnd) (a₁ := ⟨i.val, by omega⟩) (a₂ := ⟨j.val, by omega⟩) hEq)
        exact Fin.ext this
      · have hm : M[i.val]'(by omega) ∈ M := List.getElem_mem _
        simp only [M, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm
        dsimp only [M]
        rcases hm with (h | h) | h
        · rw [h]; exact hx0
        · exact mem_of_mem_erase (mem_of_mem_erase (mem_toList.mp h))
        · rw [h]; exact hx4
      · change ((x0 :: L) ++ [x4])[4]'(by simp [hLlen]) = x4
        rw [List.getElem_append_right (by simp [hLlen])]; simp [hLlen]
    have hdisjSX : ∀ u ∈ Sup, ∀ x ∈ X, u ≠ x := fun u hu x hx h => (mem_sdiff.mp hx).2 (h ▸ hu)
    by_cases haS : (⟨a, ha⟩ : U) ∈ Sup <;> by_cases hbS : (⟨b, hb⟩ : U) ∈ Sup
    · right
      obtain ⟨sf, hsfinj, hsfmem, hsf0, hsf4⟩ := henum5_both Sup hSup5 ⟨a, ha⟩ haS ⟨b, hb⟩ hbS (fun h => hab (congrArg Subtype.val h))
      obtain ⟨x0, hx0⟩ := card_pos.mp (by omega : 0 < X.card)
      obtain ⟨xf, hxfinj, hxfmem, _⟩ := henum5_start X hX5 x0 hx0
      let P : List V := [(sf 0).1, (xf 0).1, (sf 1).1, (xf 1).1, (sf 2).1, (xf 2).1, (sf 3).1, (xf 3).1, (sf 4).1]
      have hPsp : IsSimplePath G P := by
        have hnd : P.Nodup := by
          have hne_sx : ∀ i j : Fin 5, (sf i).1 ≠ (xf j).1 := fun i j h => hdisjSX _ (hsfmem i) _ (hxfmem j) (Subtype.ext h)
          have hne_ss : ∀ i j : Fin 5, i ≠ j → (sf i).1 ≠ (sf j).1 := fun i j hij h => hij (hsfinj (Subtype.ext h))
          have hne_xx : ∀ i j : Fin 5, i ≠ j → (xf i).1 ≠ (xf j).1 := fun i j hij h => hij (hxfinj (Subtype.ext h))
          simp [P, hne_sx, fun i j => (hne_sx j i).symm, hne_ss, hne_xx]
        have hch : P.IsChain G.Adj := by
          dsimp only [P]
          repeat (refine List.isChain_cons_cons.mpr ⟨?_, ?_⟩; first | exact hKX _ (hsfmem _) _ (hxfmem _) | exact (hKX _ (hsfmem _) _ (hxfmem _)).symm)
          exact List.isChain_singleton _
        exact ⟨hnd, hch⟩
      have hp := hPsp.to_hasPathIn (S := F) (fun v hv => by
        simp only [P, List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact Subtype.prop _) (List.cons_ne_nil _ _)
      simpa [P, hsf0, hsf4] using hp
    · left
      have hbX : (⟨b, hb⟩ : U) ∈ X := mem_sdiff.mpr ⟨mem_univ _, hbS⟩
      obtain ⟨sf, hsfinj, hsfmem, hsf0⟩ := henum5_start Sup hSup5 ⟨a, ha⟩ haS
      obtain ⟨xf, hxfinj, hxfmem, hxf0⟩ := henum5_start X hX5 ⟨b, hb⟩ hbX
      let P : List V := [(sf 0).1, (xf 1).1, (sf 1).1, (xf 2).1, (sf 2).1, (xf 3).1, (sf 3).1, (xf 4).1, (sf 4).1, (xf 0).1]
      have hPsp : IsSimplePath G P := by
        have hnd : P.Nodup := by
          have hne_sx : ∀ i j : Fin 5, (sf i).1 ≠ (xf j).1 := fun i j h => hdisjSX _ (hsfmem i) _ (hxfmem j) (Subtype.ext h)
          have hne_ss : ∀ i j : Fin 5, i ≠ j → (sf i).1 ≠ (sf j).1 := fun i j hij h => hij (hsfinj (Subtype.ext h))
          have hne_xx : ∀ i j : Fin 5, i ≠ j → (xf i).1 ≠ (xf j).1 := fun i j hij h => hij (hxfinj (Subtype.ext h))
          simp [P, hne_sx, fun i j => (hne_sx j i).symm, hne_ss, hne_xx]
        have hch : P.IsChain G.Adj := by
          dsimp only [P]
          repeat (refine List.isChain_cons_cons.mpr ⟨?_, ?_⟩; first | exact hKX _ (hsfmem _) _ (hxfmem _) | exact (hKX _ (hsfmem _) _ (hxfmem _)).symm)
          exact List.isChain_singleton _
        exact ⟨hnd, hch⟩
      have hp := hPsp.to_hasPathIn (S := F) (fun v hv => by
        simp only [P, List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact Subtype.prop _) (List.cons_ne_nil _ _)
      simpa [P, hsf0, hxf0] using hp
    · left
      have haX : (⟨a, ha⟩ : U) ∈ X := mem_sdiff.mpr ⟨mem_univ _, haS⟩
      obtain ⟨sf, hsfinj, hsfmem, hsf0⟩ := henum5_start Sup hSup5 ⟨b, hb⟩ hbS
      obtain ⟨xf, hxfinj, hxfmem, hxf0⟩ := henum5_start X hX5 ⟨a, ha⟩ haX
      let P : List V := [(xf 0).1, (sf 1).1, (xf 1).1, (sf 2).1, (xf 2).1, (sf 3).1, (xf 3).1, (sf 4).1, (xf 4).1, (sf 0).1]
      have hPsp : IsSimplePath G P := by
        have hnd : P.Nodup := by
          have hne_sx : ∀ i j : Fin 5, (sf i).1 ≠ (xf j).1 := fun i j h => hdisjSX _ (hsfmem i) _ (hxfmem j) (Subtype.ext h)
          have hne_ss : ∀ i j : Fin 5, i ≠ j → (sf i).1 ≠ (sf j).1 := fun i j hij h => hij (hsfinj (Subtype.ext h))
          have hne_xx : ∀ i j : Fin 5, i ≠ j → (xf i).1 ≠ (xf j).1 := fun i j hij h => hij (hxfinj (Subtype.ext h))
          simp [P, hne_sx, fun i j => (hne_sx j i).symm, hne_ss, hne_xx]
        have hch : P.IsChain G.Adj := by
          dsimp only [P]
          repeat (refine List.isChain_cons_cons.mpr ⟨?_, ?_⟩; first | exact hKX _ (hsfmem _) _ (hxfmem _) | exact (hKX _ (hsfmem _) _ (hxfmem _)).symm)
          exact List.isChain_singleton _
        exact ⟨hnd, hch⟩
      have hp := hPsp.to_hasPathIn (S := F) (fun v hv => by
        simp only [P, List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact Subtype.prop _) (List.cons_ne_nil _ _)
      simpa [P, hsf0, hxf0] using hp
    · right
      have haX : (⟨a, ha⟩ : U) ∈ X := mem_sdiff.mpr ⟨mem_univ _, haS⟩
      have hbX : (⟨b, hb⟩ : U) ∈ X := mem_sdiff.mpr ⟨mem_univ _, hbS⟩
      obtain ⟨xf, hxfinj, hxfmem, hxf0, hxf4⟩ := henum5_both X hX5 ⟨a, ha⟩ haX ⟨b, hb⟩ hbX (fun h => hab (congrArg Subtype.val h))
      obtain ⟨s0, hs0⟩ := hSup_nonempty
      obtain ⟨sf, hsfinj, hsfmem, _⟩ := henum5_start Sup hSup5 s0 hs0
      let P : List V := [(xf 0).1, (sf 0).1, (xf 1).1, (sf 1).1, (xf 2).1, (sf 2).1, (xf 3).1, (sf 3).1, (xf 4).1]
      have hPsp : IsSimplePath G P := by
        have hnd : P.Nodup := by
          have hne_sx : ∀ i j : Fin 5, (sf i).1 ≠ (xf j).1 := fun i j h => hdisjSX _ (hsfmem i) _ (hxfmem j) (Subtype.ext h)
          have hne_ss : ∀ i j : Fin 5, i ≠ j → (sf i).1 ≠ (sf j).1 := fun i j hij h => hij (hsfinj (Subtype.ext h))
          have hne_xx : ∀ i j : Fin 5, i ≠ j → (xf i).1 ≠ (xf j).1 := fun i j hij h => hij (hxfinj (Subtype.ext h))
          simp [P, hne_sx, fun i j => (hne_sx j i).symm, hne_ss, hne_xx]
        have hch : P.IsChain G.Adj := by
          dsimp only [P]
          repeat (refine List.isChain_cons_cons.mpr ⟨?_, ?_⟩; first | exact hKX _ (hsfmem _) _ (hxfmem _) | exact (hKX _ (hsfmem _) _ (hxfmem _)).symm)
          exact List.isChain_singleton _
        exact ⟨hnd, hch⟩
      have hp := hPsp.to_hasPathIn (S := F) (fun v hv => by
        simp only [P, List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact Subtype.prop _) (List.cons_ne_nil _ _)
      simpa [P, hxf0, hxf4] using hp
  · exact (f10_no_sup6 hUcard (fun h => hab (congrArg Subtype.val h)) hnoH (by omega) hnon_card4
      (fun u hu x hx => (hSup_orig u hu x).mpr (hKX u hu x hx))).elim

/-- Helper: sort a 4-subset `M ⊆ Fin c` (`3 <= c`) of `F`-ports seen by an exterior vertex `y`
    into `p0 < p1 < p2 < p3 < c`, giving gap lower bounds `>= 2` and forcing every 2-gap middle
    to lie outside `F`. -/
lemma four_ports_on_cycle_gaps [DecidableEq V] {G : SimpleGraph V} {S F : Finset V}
    {c : ℕ} (hc3 : 3 ≤ c) {C : Fin c → V} (hinj : Function.Injective C)
    (hCmem : ∀ i, C i ∈ S)
    (hCadj : ∀ i : Fin c, G.Adj (C i) (C ⟨(i.val + 1) % c, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩))
    (hmax : ∀ L, c < L → ¬ HasCycleIn G S L)
    (hno_omit : ∀ m ∈ F, ∀ L, c ≤ L → ¬ HasCycleIn G (S.erase m) L)
    {y : V} (hyS : y ∈ S) (hyNC : ∀ r : Fin c, y ≠ C r)
    {M : Finset (Fin c)} (hM4 : M.card = 4)
    (hMadj : ∀ i ∈ M, C i ∈ F ∧ G.Adj y (C i)) :
    ∃ p0 p1 p2 p3 : Fin c,
      p0.val < p1.val ∧ p1.val < p2.val ∧ p2.val < p3.val ∧
      M = {p0, p1, p2, p3} ∧
      2 ≤ p1.val - p0.val ∧ 2 ≤ p2.val - p1.val ∧ 2 ≤ p3.val - p2.val ∧ 2 ≤ p0.val + c - p3.val ∧
      (p1.val - p0.val = 2 → C ⟨(p0.val + 1) % c, Nat.mod_lt _ (by omega)⟩ ∉ F) ∧
      (p2.val - p1.val = 2 → C ⟨(p1.val + 1) % c, Nat.mod_lt _ (by omega)⟩ ∉ F) ∧
      (p3.val - p2.val = 2 → C ⟨(p2.val + 1) % c, Nat.mod_lt _ (by omega)⟩ ∉ F) ∧
      (p0.val + c - p3.val = 2 → C ⟨(p3.val + 1) % c, Nat.mod_lt _ (by omega)⟩ ∉ F) := by
  let p0 := M.min' (card_pos.mp (by omega))
  have hp0 : p0 ∈ M := min'_mem M _
  let M1 := M.erase p0
  have hM1c : M1.card = 3 := by rw [card_erase_of_mem hp0, hM4]
  let p1 := M1.min' (card_pos.mp (by omega))
  have hp1_1 : p1 ∈ M1 := min'_mem M1 _
  have hp1 : p1 ∈ M := mem_of_mem_erase hp1_1
  have h01 : p0.val < p1.val := lt_of_le_of_ne (min'_le M p1 hp1) (fun h => ne_of_mem_erase hp1_1 (Fin.ext h.symm))
  let M2 := M1.erase p1
  have hM2c : M2.card = 2 := by rw [card_erase_of_mem hp1_1, hM1c]
  let p2 := M2.min' (card_pos.mp (by omega))
  have hp2_2 : p2 ∈ M2 := min'_mem M2 _
  have hp2_1 : p2 ∈ M1 := mem_of_mem_erase hp2_2
  have hp2 : p2 ∈ M := mem_of_mem_erase hp2_1
  have h12 : p1.val < p2.val := lt_of_le_of_ne (min'_le M1 p2 hp2_1) (fun h => ne_of_mem_erase hp2_2 (Fin.ext h.symm))
  let M3 := M2.erase p2
  have hM3c : M3.card = 1 := by rw [card_erase_of_mem hp2_2, hM2c]
  let p3 := M3.min' (card_pos.mp (by omega))
  have hp3_3 : p3 ∈ M3 := min'_mem M3 _
  have hp3_2 : p3 ∈ M2 := mem_of_mem_erase hp3_3
  have hp3 : p3 ∈ M := mem_of_mem_erase (mem_of_mem_erase hp3_2)
  have h23 : p2.val < p3.val := lt_of_le_of_ne (min'_le M2 p3 hp3_2) (fun h => ne_of_mem_erase hp3_3 (Fin.ext h.symm))
  have hMeq : M = {p0, p1, p2, p3} := by
    have hsub : ({p0, p1, p2, p3} : Finset (Fin c)) ⊆ M := fun x hx => by
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl; exact hp0; exact hp1; exact hp2; exact hp3
    have hc4 : ({p0, p1, p2, p3} : Finset (Fin c)).card = 4 := by
      have hne : ∀ a b : Fin c, a.val < b.val → a ≠ b := fun a b h hEq => by subst hEq; omega
      rw [card_insert_of_notMem (by simp [hne p0 p1 h01, hne p0 p2 (by omega), hne p0 p3 (by omega)]),
        card_insert_of_notMem (by simp [hne p1 p2 h12, hne p1 p3 (by omega)]),
        card_pair (hne p2 p3 h23)]
    exact (eq_of_subset_of_card_le hsub (by omega)).symm
  have hdist2 : ∀ a ∈ M, ∀ b ∈ M, a ≠ b → 2 ≤ cycDist c a b := by
    intro a ha b hb hab
    have hCaCb : C a ≠ C b := fun h => hab (hinj h)
    have hPsp : IsSimplePath G [C a, y, C b] :=
      ⟨by simp [hyNC b, hCaCb, (hyNC a).symm],
        List.isChain_cons_cons.mpr ⟨(hMadj a ha).2.symm,
          List.isChain_cons_cons.mpr ⟨(hMadj b hb).2, List.isChain_singleton _⟩⟩⟩
    have hPmem : ∀ x ∈ [C a, y, C b], x ∈ S := fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl; exact hCmem a; exact hyS; exact hCmem b
    have hPint : ∀ k : Fin [C a, y, C b].length, 0 < k.val → k.val + 1 < [C a, y, C b].length →
        ∀ r : Fin c, [C a, y, C b][k] ≠ C r := by
      rintro ⟨kv, hkv⟩ hk0 hkl r; dsimp only at hk0 hkl
      cases kv with | zero => omega | succ m => cases m with | zero => exact hyNC r | succ _ => simp at hkl; omega
    simpa using ear_length_le_cycDist hc3 hinj hCmem hCadj hmax hab hPsp hPmem (by simp)
      (List.cons_ne_nil _ _) rfl rfl hPint
  have hgap2_notF : ∀ a ∈ M, ∀ b ∈ M, cycFwd c a b = 2 →
      C ⟨(a.val + 1) % c, Nat.mod_lt _ (by omega)⟩ ∉ F := by
    intro a ha b hb hfwd2 hmidF
    have hab : a ≠ b := fun h => by subst h; rw [cycFwd_self] at hfwd2; omega
    have hCaCb : C a ≠ C b := fun h => hab (hinj h)
    have hPsp : IsSimplePath G [C a, y, C b] :=
      ⟨by simp [hyNC b, hCaCb, (hyNC a).symm],
        List.isChain_cons_cons.mpr ⟨(hMadj a ha).2.symm,
          List.isChain_cons_cons.mpr ⟨(hMadj b hb).2, List.isChain_singleton _⟩⟩⟩
    have hPmem : ∀ x ∈ [C a, y, C b], x ∈ S := fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl; exact hCmem a; exact hyS; exact hCmem b
    have hPint : ∀ k : Fin [C a, y, C b].length, 0 < k.val → k.val + 1 < [C a, y, C b].length →
        ∀ r : Fin c, [C a, y, C b][k] ≠ C r := by
      rintro ⟨kv, hkv⟩ hk0 hkl r; dsimp only at hk0 hkl
      cases kv with | zero => omega | succ m => cases m with | zero => exact hyNC r | succ _ => simp at hkl; omega
    have hb_eq : C b = C ⟨(a.val + 2) % c, Nat.mod_lt _ (by omega)⟩ := by
      congr 1; apply Fin.ext; dsimp only; have ha' := a.isLt; have hb' := b.isLt
      by_cases hle : a.val ≤ b.val
      · rw [cycFwd_eq_sub_of_le hle] at hfwd2; rw [show a.val + 2 = b.val by omega, Nat.mod_eq_of_lt hb']
      · rw [cycFwd_eq_of_gt (by omega)] at hfwd2; rw [show a.val + 2 = b.val + c by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hb']
    have hcyc := cycle_replace_arc_omitting hc3 hinj hCmem hCadj a 2 le_rfl (by omega)
      hPsp hPmem (by simp) (List.cons_ne_nil _ _) rfl (by simp [hb_eq]) hPint
    exact hno_omit _ hmidF _ (by simp; omega) hcyc
  have hg01 : 2 ≤ p1.val - p0.val := by
    have := (hdist2 p0 hp0 p1 hp1 (fun h => by have := congrArg Fin.val h; omega)).trans (cycDist_le_cycFwd p0 p1)
    rwa [cycFwd_eq_sub_of_le (by omega)] at this
  have hg12 : 2 ≤ p2.val - p1.val := by
    have := (hdist2 p1 hp1 p2 hp2 (fun h => by have := congrArg Fin.val h; omega)).trans (cycDist_le_cycFwd p1 p2)
    rwa [cycFwd_eq_sub_of_le (by omega)] at this
  have hg23 : 2 ≤ p3.val - p2.val := by
    have := (hdist2 p2 hp2 p3 hp3 (fun h => by have := congrArg Fin.val h; omega)).trans (cycDist_le_cycFwd p2 p3)
    rwa [cycFwd_eq_sub_of_le (by omega)] at this
  have hg30 : 2 ≤ p0.val + c - p3.val := by
    have := (hdist2 p3 hp3 p0 hp0 (fun h => by have := congrArg Fin.val h; omega)).trans (cycDist_le_cycFwd p3 p0)
    rwa [cycFwd_eq_of_gt (by omega)] at this
  exact ⟨p0, p1, p2, p3, h01, h12, h23, hMeq, hg01, hg12, hg23, hg30,
    fun h => hgap2_notF p0 hp0 p1 hp1 (by rw [cycFwd_eq_sub_of_le (by omega)]; exact h),
    fun h => hgap2_notF p1 hp1 p2 hp2 (by rw [cycFwd_eq_sub_of_le (by omega)]; exact h),
    fun h => hgap2_notF p2 hp2 p3 hp3 (by rw [cycFwd_eq_sub_of_le (by omega)]; exact h),
    fun h => hgap2_notF p3 hp3 p0 hp0 (by rw [cycFwd_eq_of_gt (by omega)]; exact h)⟩

/-- Helper: on a cycle `C` of length `c <= 10` with at most 1 noncore vertex (`((univ.image C) \ F).card <= 1`),
    no exterior vertex `y` can have `4 <= degIn G F y`. -/
lemma no_four_ports_on_short_cycle [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S F : Finset V} {c : ℕ} (hc3 : 3 ≤ c) (hc10 : c ≤ 10)
    {C : Fin c → V} (hinj : Function.Injective C) (hCmem : ∀ i, C i ∈ S)
    (hCadj : ∀ i : Fin c, G.Adj (C i) (C ⟨(i.val + 1) % c, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩))
    (hFinC : F ⊆ univ.image C) (hnc1 : ((univ.image C) \ F).card ≤ 1)
    (hmax : ∀ L, c < L → ¬ HasCycleIn G S L)
    (hno_omit : ∀ m ∈ F, ∀ L, c ≤ L → ¬ HasCycleIn G (S.erase m) L)
    {y : V} (hyS : y ∈ S) (hyNC : ∀ r : Fin c, y ≠ C r) (hdeg4 : 4 ≤ degIn G F y) : False := by
  let Mall : Finset (Fin c) := univ.filter fun i => C i ∈ F ∧ G.Adj y (C i)
  have hMall_ge4 : 4 ≤ Mall.card := by
    have hEq : F.filter (G.Adj y) = Mall.image C := by
      ext v; simp only [Mall, mem_filter, mem_image, mem_univ, true_and]
      constructor
      · rintro ⟨hvF, hadj⟩; obtain ⟨i, _, rfl⟩ := mem_image.mp (hFinC hvF); exact ⟨i, ⟨hvF, hadj⟩, rfl⟩
      · rintro ⟨i, ⟨hiF, hadj⟩, rfl⟩; exact ⟨hiF, hadj⟩
    have : degIn G F y = Mall.card := by unfold degIn; rw [hEq, card_image_of_injective _ hinj]
    omega
  obtain ⟨M, hMsub, hM4⟩ := exists_subset_card_eq hMall_ge4
  obtain ⟨p0, p1, p2, p3, h01, h12, h23, _, hg01, hg12, hg23, hg30, hm0, hm1, hm2, hm3⟩ :=
    four_ports_on_cycle_gaps hc3 hinj hCmem hCadj hmax hno_omit hyS hyNC hM4
      (fun i hi => (mem_filter.mp (hMsub hi)).2)
  have hp3lt := p3.isLt
  -- Count how many of the 4 gaps equal 2: since sum = `c <= 10`, at least TWO gaps equal 2!
  -- Their two middles are DISTINCT vertices of `(univ.image C) \ F`, contradicting `hnc1`!
  have hmid_ne : ∀ (a b : Fin c), a ≠ b →
      C ⟨(a.val + 1) % c, Nat.mod_lt _ (by omega)⟩ ≠ C ⟨(b.val + 1) % c, Nat.mod_lt _ (by omega)⟩ := by
    intro a b hab hEq
    have hmod := congrArg Fin.val (hinj hEq); dsimp only at hmod
    have ha := a.isLt; have hb := b.isLt
    by_cases ha1 : a.val + 1 < c <;> by_cases hb1 : b.val + 1 < c
    · rw [Nat.mod_eq_of_lt ha1, Nat.mod_eq_of_lt hb1] at hmod; exact hab (Fin.ext (by omega))
    · rw [Nat.mod_eq_of_lt ha1, show b.val + 1 = c by omega, Nat.mod_self] at hmod; omega
    · rw [show a.val + 1 = c by omega, Nat.mod_self, Nat.mod_eq_of_lt hb1] at hmod; omega
    · exact hab (Fin.ext (by omega))
  have hnot_two : ∀ (a b : Fin c), a ≠ b →
      C ⟨(a.val + 1) % c, Nat.mod_lt _ (by omega)⟩ ∉ F →
      C ⟨(b.val + 1) % c, Nat.mod_lt _ (by omega)⟩ ∉ F → False := by
    intro a b hab hna hnb
    have hsub : ({C ⟨(a.val + 1) % c, Nat.mod_lt _ (by omega)⟩,
        C ⟨(b.val + 1) % c, Nat.mod_lt _ (by omega)⟩} : Finset V) ⊆ (univ.image C) \ F := fun z hz => by
      rcases mem_insert.mp hz with rfl | hz'
      · exact mem_sdiff.mpr ⟨mem_image_of_mem C (mem_univ _), hna⟩
      · exact (mem_singleton.mp hz') ▸ mem_sdiff.mpr ⟨mem_image_of_mem C (mem_univ _), hnb⟩
    have hc := card_le_card hsub; rw [card_pair (hmid_ne a b hab)] at hc; omega
  have hne : ∀ a b : Fin c, a.val < b.val → a ≠ b := fun a b h hEq => by subst hEq; omega
  by_cases d0 : p1.val - p0.val = 2 <;> by_cases d1 : p2.val - p1.val = 2 <;>
    by_cases d2 : p3.val - p2.val = 2 <;> by_cases d3 : p0.val + c - p3.val = 2
  · exact hnot_two p0 p1 (hne p0 p1 h01) (hm0 d0) (hm1 d1)
  · exact hnot_two p0 p1 (hne p0 p1 h01) (hm0 d0) (hm1 d1)
  · exact hnot_two p0 p1 (hne p0 p1 h01) (hm0 d0) (hm1 d1)
  · exact hnot_two p0 p1 (hne p0 p1 h01) (hm0 d0) (hm1 d1)
  · exact hnot_two p0 p2 (hne p0 p2 (by omega)) (hm0 d0) (hm2 d2)
  · exact hnot_two p0 p2 (hne p0 p2 (by omega)) (hm0 d0) (hm2 d2)
  · exact hnot_two p0 p3 (hne p0 p3 (by omega)) (hm0 d0) (hm3 d3)
  · omega
  · exact hnot_two p1 p2 (hne p1 p2 h12) (hm1 d1) (hm2 d2)
  · exact hnot_two p1 p2 (hne p1 p2 h12) (hm1 d1) (hm2 d2)
  · exact hnot_two p1 p3 (hne p1 p3 (by omega)) (hm1 d1) (hm3 d3)
  · omega
  · exact hnot_two p2 p3 (hne p2 p3 h23) (hm2 d2) (hm3 d3)
  · omega
  · omega
  · omega

/-- Helper for `rooted_case_f10`: on `C : Fin 11 -> V` with unique noncore vertex `C 1 ∉ F`,
    every exterior vertex `y` with `4 <= degIn G F y` has `F.filter (G.Adj y) = {C 0, C 2, C 5, C 8}`. -/
lemma f10_unique_ports [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S F : Finset V} {C : Fin 11 → V} (hinj : Function.Injective C)
    (hCmem : ∀ i, C i ∈ S)
    (hCadj : ∀ i : Fin 11, G.Adj (C i) (C ⟨(i.val + 1) % 11, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩))
    (hFinC : F ⊆ univ.image C) (_hC1_notF : C ⟨1, by omega⟩ ∉ F)
    (hC_otherF : ∀ k : Fin 11, k.val ≠ 1 → C k ∈ F)
    (hmax : ∀ L, 11 < L → ¬ HasCycleIn G S L)
    (hno_omit : ∀ m ∈ F, ∀ L, 11 ≤ L → ¬ HasCycleIn G (S.erase m) L)
    {y : V} (hyS : y ∈ S) (hyNC : ∀ r : Fin 11, y ≠ C r) (hdeg4 : degIn G F y = 4) :
    F.filter (G.Adj y) = {C ⟨0, by omega⟩, C ⟨2, by omega⟩, C ⟨5, by omega⟩, C ⟨8, by omega⟩} := by
  let M : Finset (Fin 11) := univ.filter fun i => C i ∈ F ∧ G.Adj y (C i)
  have hFeq : F.filter (G.Adj y) = M.image C := by
    ext v; simp only [M, mem_filter, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨hvF, hadj⟩; obtain ⟨i, _, rfl⟩ := mem_image.mp (hFinC hvF); exact ⟨i, ⟨hvF, hadj⟩, rfl⟩
    · rintro ⟨i, ⟨hiF, hadj⟩, rfl⟩; exact ⟨hiF, hadj⟩
  have hM4 : M.card = 4 := by
    have : degIn G F y = M.card := by unfold degIn; rw [hFeq, card_image_of_injective _ hinj]
    omega
  obtain ⟨p0, p1, p2, p3, h01, h12, h23, hMeq, hg01, hg12, hg23, hg30, hm0, hm1, hm2, hm3⟩ :=
    four_ports_on_cycle_gaps (by omega) hinj hCmem hCadj hmax hno_omit hyS hyNC hM4
      (fun i hi => (mem_filter.mp hi).2)
  have honly1 : ∀ (a : Fin 11), C ⟨(a.val + 1) % 11, Nat.mod_lt _ (by omega)⟩ ∉ F → a.val = 0 := fun a hna => by
    have h1 : (a.val + 1) % 11 = 1 := by by_contra hne; exact hna (hC_otherF _ hne)
    have ha := a.isLt
    by_cases ha1 : a.val + 1 < 11
    · rw [Nat.mod_eq_of_lt ha1] at h1; omega
    · rw [show a.val + 1 = 11 by omega, Nat.mod_self] at h1; omega
  have hp3lt := p3.isLt
  have hnot1 : p2.val - p1.val ≠ 2 := fun h => by have := honly1 p1 (hm1 h); omega
  have hnot2 : p3.val - p2.val ≠ 2 := fun h => by have := honly1 p2 (hm2 h); omega
  have hnot3 : p0.val + 11 - p3.val ≠ 2 := fun h => by have := honly1 p3 (hm3 h); omega
  have h0eq : p0.val = 0 := honly1 p0 (hm0 (by omega))
  have h1eq : p1.val = 2 := by omega
  have h2eq : p2.val = 5 := by omega
  have h3eq : p3.val = 8 := by omega
  have hM0258 : M = {⟨0, by omega⟩, ⟨2, by omega⟩, ⟨5, by omega⟩, ⟨8, by omega⟩} := by
    rw [hMeq, show p0 = ⟨0, by omega⟩ from Fin.ext h0eq, show p1 = ⟨2, by omega⟩ from Fin.ext h1eq,
      show p2 = ⟨5, by omega⟩ from Fin.ext h2eq, show p3 = ⟨8, by omega⟩ from Fin.ext h3eq]
  rw [hFeq, hM0258]; simp

/-- Paper §8.6 (`f = 10`): core size 10 (`edgeCountIn G F <= 36`, `F ⊆ univ.image C`). -/
lemma rooted_case_f10 [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S F : Finset V} (hS : S.card = 16) (h2c : IsTwoConnectedOn G S)
    (hE : 56 ≤ edgeCountIn G S) (hFdel : IsDegDeletion G S F 4) (hF10 : F.card = 10)
    (hFdeg : ∀ v ∈ F, 5 ≤ degIn G F v) (hEF36 : edgeCountIn G F ≤ 36)
    {c : ℕ} {C : Fin c → V} (hc3 : 3 ≤ c) (hc11 : c ≤ 11) (hinj : Function.Injective C)
    (hCmem : ∀ i, C i ∈ S)
    (hCadj : ∀ i : Fin c, G.Adj (C i) (C ⟨(i.val + 1) % c, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩))
    (hFinC : F ⊆ univ.image C)
    (hmax : ∀ L, c < L → ¬ HasCycleIn G S L)
    (hno_omit : ∀ m ∈ F, ∀ L, c ≤ L → ¬ HasCycleIn G (S.erase m) L)
    (r : V) (hr : r ∈ S) :
    RootedOutcome16 G S r := by
  have hFS : F ⊆ S := hFdel.1
  let W := S \ F
  have hWcard : W.card = 6 := by have := card_sdiff_add_card_eq_card hFS; dsimp only [W]; omega
  have hspS : edgeCountIn G S = edgeCountIn G F + edgeCountIn G W + crossEdges G W F := by
    have h := edgeCountIn_union_disjoint G (disjoint_sdiff_self_left : Disjoint W F)
    rw [sdiff_union_of_subset hFS] at h; dsimp only [W] at h ⊢; omega
  have hWcap : edgeCountIn G W + crossEdges G W F ≤ 24 := by
    have := IsDegDeletion.subset_edges_le hFdel (Subset.rfl : S \ F ⊆ S \ F)
    dsimp only [W] at hWcard ⊢; omega
  have hEF32 : 32 ≤ edgeCountIn G F := by omega
  -- Step 1: `W` is independent (any nontrivial component gives a `>= 2`-interior ear -> `C_{>=12}` or `C_{11}` omitting `F`).
  have hW_indep : ∀ u ∈ W, ∀ v ∈ W, ¬ G.Adj u v := by
    intro u hu v hv huv
    let J := compIn G W u
    have hJC : J ∈ componentsIn G W := mem_image_of_mem _ hu
    have hJ2 : 2 ≤ J.card := by
      have hsub : ({u, v} : Finset V) ⊆ J := fun z hz => by
        rcases mem_insert.mp hz with rfl | hz'
        · exact mem_compIn_self hu
        · exact (mem_singleton.mp hz') ▸ mem_filter.mpr ⟨hv, reachableIn_of_adj hu hv huv⟩
      exact (card_pair huv.ne).symm ▸ card_le_card hsub
    obtain ⟨p, q, hpF, hqF, hpq, P, hPsp, hPmemJ, hP2, hPne, hpP, hqP⟩ :=
      exists_interior_ear_of_nonsingleton_comp h2c hFS (by omega) hJC hJ2
    -- Build the full ear `E = (p :: P) ++ [q]` with interior in `W`.
    let E : List V := (p :: P) ++ [q]
    have hElen : E.length = P.length + 2 := by simp [E]
    have hEne : E ≠ [] := by simp [E]
    have hEsp : IsSimplePath G E := by
      have hpNP : p ∉ P := fun h => (mem_sdiff.mp (componentsIn_subset hJC (hPmemJ p h))).2 hpF
      have hqNP : q ∉ P := fun h => (mem_sdiff.mp (componentsIn_subset hJC (hPmemJ q h))).2 hqF
      have hnd : E.Nodup := by
        dsimp only [E]; rw [List.nodup_append]
        refine ⟨List.nodup_cons.mpr ⟨hpNP, hPsp.1⟩, List.nodup_singleton _, fun x hx y hy hEq => ?_⟩
        rw [List.mem_singleton.mp hy] at hEq; subst hEq
        rcases List.mem_cons.mp hx with h | h; exact hpq h.symm; exact hqNP h
      have hch1 : (p :: P).IsChain G.Adj := by
        rw [List.isChain_cons]
        exact ⟨fun y hy => by rw [List.head?_eq_some_head hPne, Option.mem_def, Option.some.injEq] at hy; rw [← hy]; exact hpP, hPsp.2⟩
      have hch : E.IsChain G.Adj := by
        dsimp only [E]; rw [List.isChain_append]
        refine ⟨hch1, List.isChain_singleton _, fun x hx y hy => ?_⟩
        rw [List.getLast?_eq_some_getLast (List.cons_ne_nil p P), Option.mem_def, Option.some.injEq] at hx
        rw [List.head?_singleton, Option.mem_def, Option.some.injEq] at hy
        rw [← hx, List.getLast_cons hPne, ← hy]; exact hqP
      exact ⟨hnd, hch⟩
    have hEmemS : ∀ x ∈ E, x ∈ S := fun x hx => by
      simp only [E, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with (rfl | hxP) | rfl; exact hFS hpF; exact (mem_sdiff.mp (componentsIn_subset hJC (hPmemJ x hxP))).1; exact hFS hqF
    have hEint_offF : ∀ k : Fin E.length, 0 < k.val → k.val + 1 < E.length → E[k] ∉ F := by
      rintro ⟨kv, hkv⟩ hk0 hkl
      cases kv with
      | zero => dsimp only at hk0; omega
      | succ m =>
        have hm : m < P.length := by dsimp only at hkl; omega
        have hget : E[m + 1]'hkv = P[m]'hm := by
          change ((p :: P) ++ [q])[m + 1]'hkv = P[m]'hm; rw [List.getElem_append_left (by simp; omega)]; rfl
        change E[m + 1]'hkv ∉ F; rw [hget]; exact (mem_sdiff.mp (componentsIn_subset hJC (hPmemJ _ (List.getElem_mem hm)))).2
    rcases f10_path_len_ge_8 hF10 hFdeg hEF32 hpF hqF hpq with h9 | h8
    · obtain ⟨Q, hQsp, hQmemF, hQlen, hQne, hQhd, hQlast⟩ := h9.to_isSimplePath
      have hcyc := cycle_of_two_pq_paths hQsp hEsp (fun x hx => hFS (hQmemF x hx)) hEmemS
        (by omega) (by omega) hQne hEne hQhd hQlast rfl (by simp [E])
        (fun i j _ _ hj0 hjl hEq => hEint_offF j hj0 hjl (hEq ▸ hQmemF _ (List.getElem_mem i.isLt)))
      exact hmax _ (by omega) hcyc
    · obtain ⟨Q, hQsp, hQmemF, hQlen, hQne, hQhd, hQlast⟩ := h8.to_isSimplePath
      have hnot_sub : ¬ F ⊆ Q.toFinset := fun hsub => by
        have := (card_le_card hsub).trans (List.toFinset_card_le Q); omega
      obtain ⟨z, hzF, hzNQ⟩ := not_subset.mp hnot_sub
      have hzp : z ≠ p := fun h => hzNQ (List.mem_toFinset.mpr (h ▸ hQhd ▸ List.head_mem hQne))
      have hzq : z ≠ q := fun h => hzNQ (List.mem_toFinset.mpr (h ▸ hQlast ▸ List.getLast_mem hQne))
      have hzNE : z ∉ E := fun hzE => by
        simp only [E, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hzE
        rcases hzE with (rfl | hzP) | rfl
        · exact hzp rfl
        · exact (mem_sdiff.mp (componentsIn_subset hJC (hPmemJ z hzP))).2 hzF
        · exact hzq rfl
      have hcyc := cycle_of_two_pq_paths (S := S.erase z) hQsp hEsp
        (fun x hx => mem_erase.mpr ⟨fun h => hzNQ (List.mem_toFinset.mpr (h ▸ hx)), hFS (hQmemF x hx)⟩)
        (fun x hx => mem_erase.mpr ⟨fun h => hzNE (h ▸ hx), hEmemS x hx⟩)
        (by omega) (by omega) hQne hEne hQhd hQlast rfl (by simp [E])
        (fun i j _ _ hj0 hjl hEq => hEint_offF j hj0 hjl (hEq ▸ hQmemF _ (List.getElem_mem i.isLt)))
      exact hno_omit z hzF _ (by omega) hcyc
  have hEW0 : edgeCountIn G W = 0 := (edgeCountIn_eq_zero_iff G W).mpr hW_indep
  let W4 := W.filter (fun w => degIn G F w = 4)
  have hW4_bound : crossEdges G W F ≤ 18 + W4.card := by
    rw [crossEdges_eq_sum_degIn]
    have hsplit : W = W4 ∪ (W \ W4) := (union_sdiff_of_subset (filter_subset _ _)).symm
    conv_lhs => rw [hsplit]
    rw [sum_union disjoint_sdiff]
    have h1 : ∑ w ∈ W4, degIn G F w = 4 * W4.card := by
      calc ∑ w ∈ W4, degIn G F w = ∑ _w ∈ W4, 4 := sum_congr rfl fun w hw => (mem_filter.mp hw).2
        _ = 4 * W4.card := by rw [sum_const, smul_eq_mul, mul_comm]
    have h2 : ∑ w ∈ W \ W4, degIn G F w ≤ 3 * (W \ W4).card := by
      have hle3 : ∀ w ∈ W \ W4, degIn G F w ≤ 3 := fun w hw => by
        have hwW := (mem_sdiff.mp hw).1
        have hne4 : degIn G F w ≠ 4 := fun h => (mem_sdiff.mp hw).2 (mem_filter.mpr ⟨hwW, h⟩)
        have hle4 := IsDegDeletion.degIn_base_le hFdel hwW
        omega
      calc ∑ w ∈ W \ W4, degIn G F w ≤ ∑ _w ∈ W \ W4, 3 := sum_le_sum hle3
        _ = 3 * (W \ W4).card := by rw [sum_const, smul_eq_mul, mul_comm]
    have hadd := card_sdiff_add_card_eq_card (filter_subset (fun w => degIn G F w = 4) W)
    dsimp only [W4] at h1 h2 ⊢; omega
  have hW4_ge2 : 2 ≤ W4.card := by omega
  -- Step 2: `c = 11` (else `c = 10` and `F = univ.image C`, contradicting `no_four_ports_on_short_cycle`).
  have hc_ge10 : 10 ≤ c := by
    have := card_le_card hFinC; rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin] at this; omega
  have hc11_eq : c = 11 := by
    by_contra hne
    have hc10 : c = 10 := by omega
    have hnc0 : ((univ.image C) \ F).card = 0 := by
      have := card_sdiff_add_card_eq_card hFinC; rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin] at this; omega
    obtain ⟨y, hy⟩ := card_pos.mp (by omega : 0 < W4.card)
    have hyW : y ∈ W := (mem_filter.mp hy).1
    have hyNC : ∀ i : Fin c, y ≠ C i := fun i h => by
      have hCiF : C i ∈ F := by
        by_contra hnf
        have hpos : 0 < ((univ.image C) \ F).card := card_pos.mpr ⟨C i, mem_sdiff.mpr ⟨mem_image_of_mem C (mem_univ i), hnf⟩⟩
        omega
      exact (mem_sdiff.mp hyW).2 (h ▸ hCiF)
    exact no_four_ports_on_short_cycle hc3 (by omega) hinj hCmem hCadj hFinC (by omega) hmax hno_omit
      (mem_sdiff.mp hyW).1 hyNC (by have := (mem_filter.mp hy).2; omega)
  subst hc11_eq
  -- Step 3: Find the unique noncore index `iu`, rotate it to index `1`, prove `e(F) <= 33`, `W4.card >= 5`!
  have hnc1 : ((univ.image C) \ F).card = 1 := by
    have := card_sdiff_add_card_eq_card hFinC; rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin] at this; omega
  obtain ⟨u0, hu0_eq⟩ := card_eq_one.mp hnc1
  have hu0_mem : u0 ∈ (univ.image C) \ F := hu0_eq ▸ mem_singleton_self u0
  obtain ⟨iu, _, hCiu⟩ := mem_image.mp (mem_sdiff.mp hu0_mem).1
  -- Rotate `C` by `(iu + 10) % 11` so `C' 1 = C iu = u0`!
  let rot := (iu.val + 10) % 11
  let C' : Fin 11 → V := fun i => C ⟨(i.val + rot) % 11, Nat.mod_lt _ (by omega)⟩
  obtain ⟨hinj', hmem', hadj'⟩ := HasCycleIn.rotate (by omega) hinj hCmem hCadj rot
  have himg_eq : univ.image C' = univ.image C := by
    ext v; simp only [C', mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨k, rfl⟩; exact ⟨_, rfl⟩
    · rintro ⟨k, rfl⟩
      refine ⟨⟨(k.val + 11 - rot % 11) % 11, Nat.mod_lt _ (by omega)⟩, ?_⟩
      congr 1; apply Fin.ext; dsimp only
      have hk := k.isLt; have hrl := Nat.mod_lt rot (show 0 < 11 by omega); have hdiv := Nat.div_add_mod rot 11
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
        show k.val + 11 - rot % 11 + rot = k.val + 11 * (rot / 11 + 1) by omega,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hk]
  have hFinC' : F ⊆ univ.image C' := himg_eq.symm ▸ hFinC
  have hC'1 : C' ⟨1, by omega⟩ = u0 := by
    rw [← hCiu]; dsimp only [C', rot]; congr 1; apply Fin.ext; dsimp only
    have hiu := iu.isLt
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show 1 + (iu.val + 10) = iu.val + 11 by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hiu]
  have hC'1_notF : C' ⟨1, by omega⟩ ∉ F := hC'1 ▸ (mem_sdiff.mp hu0_mem).2
  have hC'_otherF : ∀ k : Fin 11, k.val ≠ 1 → C' k ∈ F := fun k hk1 => by
    by_contra hnf
    have hmem : C' k ∈ (univ.image C) \ F := mem_sdiff.mpr ⟨himg_eq ▸ mem_image_of_mem C' (mem_univ k), hnf⟩
    rw [hu0_eq, mem_singleton, ← hC'1] at hmem
    exact hk1 (congrArg Fin.val (hinj' hmem))
  -- Pick `y0 ∈ W4.erase u0` (outside `C'`).
  obtain ⟨y0, hy0⟩ := card_pos.mp (show 0 < (W4.erase u0).card by
    by_cases h : u0 ∈ W4; rw [card_erase_of_mem h]; omega; rw [erase_eq_of_notMem h]; omega)
  have hy0_ne : y0 ≠ u0 := ne_of_mem_erase hy0
  have hy0W4 : y0 ∈ W4 := mem_of_mem_erase hy0
  have hy0W : y0 ∈ W := (mem_filter.mp hy0W4).1
  have hy0NC : ∀ k : Fin 11, y0 ≠ C' k := fun k h => by
    by_cases hk1 : k.val = 1
    · have : k = ⟨1, by omega⟩ := Fin.ext hk1; rw [this, hC'1] at h; exact hy0_ne h
    · exact (mem_sdiff.mp hy0W).2 (h ▸ hC'_otherF k hk1)
  have hy0_ports := f10_unique_ports hinj' hmem' hadj' hFinC' hC'1_notF hC'_otherF hmax hno_omit
    (mem_sdiff.mp hy0W).1 hy0NC (mem_filter.mp hy0W4).2
  have hy0_adj : ∀ t ∈ ({0, 2, 5, 8} : Finset ℕ), ∀ (ht : t < 11), G.Adj y0 (C' ⟨t, ht⟩) := fun t ht ht11 => by
    have hmem : C' ⟨t, ht11⟩ ∈ F.filter (G.Adj y0) := by
      rw [hy0_ports]; simp only [mem_insert, mem_singleton] at ht ⊢
      rcases ht with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
    exact (mem_filter.mp hmem).2
  -- All 12 edges across `{3, 4}`, `{6, 7}`, `{9, 10}` are absent in `G`, so `edgeCountIn G F <= 33`!
  have hno_cross_3gaps : ∀ a b : Fin 11,
      ((a.val ∈ ({3, 4} : Finset ℕ) ∧ b.val ∈ ({6, 7} : Finset ℕ)) ∨
       (a.val ∈ ({3, 4} : Finset ℕ) ∧ b.val ∈ ({9, 10} : Finset ℕ)) ∨
       (a.val ∈ ({6, 7} : Finset ℕ) ∧ b.val ∈ ({9, 10} : Finset ℕ))) →
      ¬ G.Adj (C' a) (C' b) := by
    intro a b hpair hab
    have hfwd : ∀ (p1 pa p2 pb : ℕ) (hpa : pa < 11) (hpb : pb < 11),
        a.val = pa → b.val = pb → p1 < pa → pa < p2 → p2 < pb → pb < 11 →
        (pa - p1) + (pb - p2) ≤ 3 → p1 ∈ ({0, 2, 5, 8} : Finset ℕ) → p2 ∈ ({0, 2, 5, 8} : Finset ℕ) →
        (∀ k : Fin 11, (p1 < k.val ∧ k.val < pa) ∨ (p2 < k.val ∧ k.val < pb) → k.val ≠ 1) → False := by
      intro p1 pa p2 pb hpa hpb hae hbe h1 h2' h3 h4 hsum hp1 hp2 hnk1
      exact gap_exchange_edge_forbidden hinj' hmem' hadj' hmax hno_omit (mem_sdiff.mp hy0W).1 hy0NC
        h1 h2' h3 h4 (hy0_adj p1 hp1 (by omega)) (hy0_adj p2 hp2 (by omega)) hsum
        (fun k hk => hC'_otherF k (hnk1 k hk))
        (by have ha' : a = ⟨pa, hpa⟩ := Fin.ext hae; have hb' : b = ⟨pb, hpb⟩ := Fin.ext hbe
            rw [ha', hb'] at hab; exact hab)
    have hrev : ∀ (pa q1 pb q2 : ℕ) (hpa : pa < 11) (hpb : pb < 11),
        a.val = pa → b.val = pb → 0 < pa → pa < q1 → q1 < pb → pb < q2 → q2 ≤ 11 →
        (q1 - pa) + (q2 - pb) ≤ 3 → q1 ∈ ({0, 2, 5, 8} : Finset ℕ) → (q2 % 11) ∈ ({0, 2, 5, 8} : Finset ℕ) →
        (∀ k : Fin 11, (pa < k.val ∧ k.val < q1) ∨ (pb < k.val ∧ k.val < q2) → k.val ≠ 1) → False := by
      intro pa q1 pb q2 hpa hpb hae hbe h0' h1 h2' h3 h4 hsum hq1 hq2 hnk1
      exact gap_exchange_rev (by omega) hinj' hmem' hadj' hmax hno_omit (mem_sdiff.mp hy0W).1 hy0NC
        h0' h1 h2' h3 h4 (hy0_adj q1 hq1 (by omega)) (hy0_adj (q2 % 11) hq2 (Nat.mod_lt _ (by omega))) hsum
        (fun k hk => hC'_otherF k (hnk1 k hk))
        (by have ha' : a = ⟨pa, hpa⟩ := Fin.ext hae; have hb' : b = ⟨pb, hpb⟩ := Fin.ext hbe
            rw [ha', hb'] at hab; exact hab)
    rcases hpair with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
      simp only [mem_insert, mem_singleton] at ha hb <;>
      rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact hfwd 2 3 5 6 (by omega) (by omega) ha hb (by omega) (by omega) (by omega) (by omega) (by omega) (by simp) (by simp) (fun k hk => by omega)
    · exact hfwd 2 3 5 7 (by omega) (by omega) ha hb (by omega) (by omega) (by omega) (by omega) (by omega) (by simp) (by simp) (fun k hk => by omega)
    · exact hfwd 2 4 5 6 (by omega) (by omega) ha hb (by omega) (by omega) (by omega) (by omega) (by omega) (by simp) (by simp) (fun k hk => by omega)
    · exact hrev 4 5 7 8 (by omega) (by omega) ha hb (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simp) (by simp) (fun k hk => by omega)
    · exact hfwd 2 3 8 9 (by omega) (by omega) ha hb (by omega) (by omega) (by omega) (by omega) (by omega) (by simp) (by simp) (fun k hk => by omega)
    · exact hfwd 2 3 8 10 (by omega) (by omega) ha hb (by omega) (by omega) (by omega) (by omega) (by omega) (by simp) (by simp) (fun k hk => by omega)
    · exact hfwd 2 4 8 9 (by omega) (by omega) ha hb (by omega) (by omega) (by omega) (by omega) (by omega) (by simp) (by simp) (fun k hk => by omega)
    · exact hrev 4 5 10 11 (by omega) (by omega) ha hb (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simp) (by simp) (fun k hk => by omega)
    · exact hfwd 5 6 8 9 (by omega) (by omega) ha hb (by omega) (by omega) (by omega) (by omega) (by omega) (by simp) (by simp) (fun k hk => by omega)
    · exact hfwd 5 6 8 10 (by omega) (by omega) ha hb (by omega) (by omega) (by omega) (by omega) (by omega) (by simp) (by simp) (fun k hk => by omega)
    · exact hfwd 5 7 8 9 (by omega) (by omega) ha hb (by omega) (by omega) (by omega) (by omega) (by omega) (by simp) (by simp) (fun k hk => by omega)
    · exact hrev 7 8 10 11 (by omega) (by omega) ha hb (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simp) (by simp) (fun k hk => by omega)
  have hEF33 : edgeCountIn G F ≤ 33 := by
    -- Each of the 6 vertices in `{3, 4, 6, 7, 9, 10}` misses 4 other vertices in `F`, so `degIn G F <= 5`.
    -- The other 4 vertices have `degIn G F <= 9`. Sum of degrees `<= 6*5 + 4*9 = 66`.
    have hForb_ok : ∀ a ∈ ({3, 4, 6, 7, 9, 10} : Finset (Fin 11)),
        ∀ b ∈ (if a.val ∈ ({3, 4} : Finset ℕ) then ({6, 7, 9, 10} : Finset (Fin 11))
          else if a.val ∈ ({6, 7} : Finset ℕ) then ({3, 4, 9, 10} : Finset (Fin 11))
          else ({3, 4, 6, 7} : Finset (Fin 11))),
        b ≠ a ∧ b.val ≠ 1 ∧
        ((a.val ∈ ({3, 4} : Finset ℕ) ∧ b.val ∈ ({6, 7} : Finset ℕ)) ∨
         (a.val ∈ ({3, 4} : Finset ℕ) ∧ b.val ∈ ({9, 10} : Finset ℕ)) ∨
         (a.val ∈ ({6, 7} : Finset ℕ) ∧ b.val ∈ ({9, 10} : Finset ℕ)) ∨
         (b.val ∈ ({3, 4} : Finset ℕ) ∧ a.val ∈ ({6, 7} : Finset ℕ)) ∨
         (b.val ∈ ({3, 4} : Finset ℕ) ∧ a.val ∈ ({9, 10} : Finset ℕ)) ∨
         (b.val ∈ ({6, 7} : Finset ℕ) ∧ a.val ∈ ({9, 10} : Finset ℕ))) := by decide
    have hForb_card : ∀ a ∈ ({3, 4, 6, 7, 9, 10} : Finset (Fin 11)),
        (if a.val ∈ ({3, 4} : Finset ℕ) then ({6, 7, 9, 10} : Finset (Fin 11))
          else if a.val ∈ ({6, 7} : Finset ℕ) then ({3, 4, 9, 10} : Finset (Fin 11))
          else ({3, 4, 6, 7} : Finset (Fin 11))).card = 4 := by decide
    have hSix_ok : ∀ a ∈ ({3, 4, 6, 7, 9, 10} : Finset (Fin 11)), a.val ≠ 1 := by decide
    let Six : Finset V := ({3, 4, 6, 7, 9, 10} : Finset (Fin 11)).image C'
    have hSix_sub : Six ⊆ F := fun v hv => by
      obtain ⟨k, hk, rfl⟩ := mem_image.mp hv
      exact hC'_otherF k (hSix_ok k hk)
    have hSix_card : Six.card = 6 := by rw [card_image_of_injective _ hinj']; decide
    have hdeg_six : ∀ v ∈ Six, degIn G F v ≤ 5 := by
      intro v hv
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hv
      let Forb : Finset (Fin 11) :=
        if a.val ∈ ({3, 4} : Finset ℕ) then ({6, 7, 9, 10} : Finset (Fin 11))
        else if a.val ∈ ({6, 7} : Finset ℕ) then ({3, 4, 9, 10} : Finset (Fin 11))
        else ({3, 4, 6, 7} : Finset (Fin 11))
      have hFok : ∀ b ∈ Forb, _ := hForb_ok a ha
      have hFc : Forb.card = 4 := hForb_card a ha
      have hForb_sub : Forb.image C' ⊆ F.erase (C' a) := fun w hw => by
        obtain ⟨b, hb, rfl⟩ := mem_image.mp hw
        have hb' := hFok b hb
        exact mem_erase.mpr ⟨fun h => hb'.1 (hinj' h), hC'_otherF b hb'.2.1⟩
      have hdisj : Disjoint (F.filter (G.Adj (C' a))) (Forb.image C') :=
        Finset.disjoint_left.mpr fun w hw1 hw2 => by
          obtain ⟨b, hb, rfl⟩ := mem_image.mp hw2
          have hadj := (mem_filter.mp hw1).2
          rcases (hFok b hb).2.2 with h | h | h | h | h | h
          · exact hno_cross_3gaps a b (Or.inl h) hadj
          · exact hno_cross_3gaps a b (Or.inr (Or.inl h)) hadj
          · exact hno_cross_3gaps a b (Or.inr (Or.inr h)) hadj
          · exact hno_cross_3gaps b a (Or.inl h) hadj.symm
          · exact hno_cross_3gaps b a (Or.inr (Or.inl h)) hadj.symm
          · exact hno_cross_3gaps b a (Or.inr (Or.inr h)) hadj.symm
      have hunion_sub : F.filter (G.Adj (C' a)) ∪ Forb.image C' ⊆ F.erase (C' a) :=
        union_subset (fun w hw => mem_erase.mpr ⟨(mem_filter.mp hw).2.ne.symm, (mem_filter.mp hw).1⟩) hForb_sub
      have hc := (card_union_of_disjoint hdisj).symm.trans_le (card_le_card hunion_sub)
      rw [card_image_of_injective _ hinj', hFc, card_erase_of_mem (hSix_sub hv), hF10] at hc
      unfold degIn; omega
    have h2 := two_mul_edgeCountIn_eq_sum_degIn G F
    have hsplit := sum_sdiff hSix_sub (f := fun v => degIn G F v)
    have h1 : ∑ v ∈ Six, degIn G F v ≤ 30 := by
      calc ∑ v ∈ Six, degIn G F v ≤ ∑ _v ∈ Six, 5 := sum_le_sum hdeg_six
        _ = 30 := by rw [sum_const, smul_eq_mul, hSix_card]
    have h2' : ∑ v ∈ F \ Six, degIn G F v ≤ 36 := by
      have hcard4 : (F \ Six).card = 4 := by have := card_sdiff_add_card_eq_card hSix_sub; omega
      calc ∑ v ∈ F \ Six, degIn G F v ≤ ∑ _v ∈ F \ Six, 9 :=
            sum_le_sum fun v hv => by have := degIn_le_card_sub_one G F (mem_sdiff.mp hv).1; omega
        _ = 36 := by rw [sum_const, smul_eq_mul, hcard4]
    omega
  have hW4_ge5 : 5 ≤ W4.card := by omega
  let P4 : Finset V := {C' ⟨0, by omega⟩, C' ⟨2, by omega⟩, C' ⟨5, by omega⟩, C' ⟨8, by omega⟩}
  have hP4_le4 : P4.card ≤ 4 := by
    dsimp only [P4]
    exact (card_insert_le _ _).trans (Nat.add_le_add_right ((card_insert_le _ _).trans
      (Nat.add_le_add_right card_le_two 1)) 1)
  -- Every `w ∈ W4` has ALL `S`-neighbors inside `P4`!
  have hall_P4 : ∀ w ∈ W4, ∀ x ∈ S, G.Adj w x → x ∈ P4 := by
    intro w hwW4 x hxS hwx
    have hwW : w ∈ W := (mem_filter.mp hwW4).1
    have hxF : x ∈ F := by by_contra hxNF; exact hW_indep w hwW x (mem_sdiff.mpr ⟨hxS, hxNF⟩) hwx
    by_cases hwu0 : w = u0
    · -- Swap `C' 1 = u0` with `y0` to get a new 11-cycle `C''` with `u0` outside!
      let C'' : Fin 11 → V := fun i => if i.val = 1 then y0 else C' i
      have hinj'' : Function.Injective C'' := fun i j hEq => by
        dsimp only [C''] at hEq
        by_cases hi : i.val = 1 <;> by_cases hj : j.val = 1
        · exact Fin.ext (hi.trans hj.symm)
        · rw [ite_eq_left hi, ite_eq_right hj] at hEq; exact (hy0NC j hEq).elim
        · rw [ite_eq_right hi, ite_eq_left hj] at hEq; exact (hy0NC i hEq.symm).elim
        · rw [ite_eq_right hi, ite_eq_right hj] at hEq; exact hinj' hEq
      have hmem'' : ∀ i : Fin 11, C'' i ∈ S := fun i => by
        dsimp only [C'']; split_ifs; exact (mem_sdiff.mp hy0W).1; exact hmem' i
      have hadj'' : ∀ i : Fin 11, G.Adj (C'' i) (C'' ⟨(i.val + 1) % 11, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩) := fun i => by
        dsimp only [C'']
        have hi := i.isLt
        by_cases hi0 : i.val = 0
        · have hmod : (i.val + 1) % 11 = 1 := by simp [hi0]
          rw [ite_eq_right (by omega), ite_eq_left hmod]
          exact (show C' i = C' ⟨0, by omega⟩ from congrArg C' (Fin.ext hi0)) ▸ (hy0_adj 0 (by simp) (by omega)).symm
        · by_cases hi1 : i.val = 1
          · have hmod : (i.val + 1) % 11 = 2 := by simp [hi1]
            rw [ite_eq_left hi1, ite_eq_right (by omega)]
            exact (show C' ⟨(i.val + 1) % 11, _⟩ = C' ⟨2, by omega⟩ from congrArg C' (Fin.ext hmod)) ▸ (hy0_adj 2 (by simp) (by omega))
          · have hmod : (i.val + 1) % 11 ≠ 1 := by
              by_cases hlt : i.val + 1 < 11
              · rw [Nat.mod_eq_of_lt hlt]; omega
              · rw [show i.val + 1 = 11 by omega, Nat.mod_self]; omega
            rw [ite_eq_right hi1, ite_eq_right hmod]; exact hadj' i
      have hFinC'' : F ⊆ univ.image C'' := fun v hvF => by
        obtain ⟨k, _, rfl⟩ := mem_image.mp (hFinC' hvF)
        have hk1 : k.val ≠ 1 := fun h => hC'1_notF ((show k = ⟨1, by omega⟩ from Fin.ext h) ▸ hvF)
        exact mem_image.mpr ⟨k, mem_univ k, by simp [C'', hk1]⟩
      have hC''1_notF : C'' ⟨1, by omega⟩ ∉ F := by simp [C'', (mem_sdiff.mp hy0W).2]
      have hC''_otherF : ∀ k : Fin 11, k.val ≠ 1 → C'' k ∈ F := fun k hk1 => by simp [C'', hk1, hC'_otherF k hk1]
      have hwNC'' : ∀ k : Fin 11, w ≠ C'' k := fun k => by
        dsimp only [C'']; split_ifs with hk1
        · rw [hwu0]; exact hy0_ne.symm
        · intro h; exact (mem_sdiff.mp hwW).2 (h ▸ hC'_otherF k hk1)
      have hw_ports := f10_unique_ports hinj'' hmem'' hadj'' hFinC'' hC''1_notF hC''_otherF hmax hno_omit
        (mem_sdiff.mp hwW).1 hwNC'' (mem_filter.mp hwW4).2
      have hx_in : x ∈ F.filter (G.Adj w) := mem_filter.mpr ⟨hxF, hwx⟩
      rw [hw_ports] at hx_in
      simpa [P4, C''] using hx_in
    · have hwNC : ∀ k : Fin 11, w ≠ C' k := fun k h => by
        by_cases hk1 : k.val = 1
        · exact hwu0 (h.trans ((show k = ⟨1, by omega⟩ from Fin.ext hk1).symm ▸ hC'1))
        · exact (mem_sdiff.mp hwW).2 (h ▸ hC'_otherF k hk1)
      have hw_ports := f10_unique_ports hinj' hmem' hadj' hFinC' hC'1_notF hC'_otherF hmax hno_omit
        (mem_sdiff.mp hwW).1 hwNC (mem_filter.mp hwW4).2
      have hx_in : x ∈ F.filter (G.Adj w) := mem_filter.mpr ⟨hxF, hwx⟩
      rwa [hw_ports] at hx_in
  exact outcome_of_five_four_ports hS ((filter_subset _ _).trans sdiff_subset) hW4_ge5 hP4_le4 hall_P4 r hr

/-- Helper for `rooted_case_f9`: rule out a `{2, 3, 3, 3}` gap pattern for an exterior vertex `y`
    with 4 ports on `C : Fin 11 -> V` (`F.card = 9`, `F ⊆ univ.image C`, `degIn G F >= 5`). -/
lemma f9_no_2333 [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S F : Finset V} {C : Fin 11 → V} (hinj : Function.Injective C)
    (hCmem : ∀ i, C i ∈ S)
    (hCadj : ∀ i : Fin 11, G.Adj (C i) (C ⟨(i.val + 1) % 11, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩))
    (hFinC : F ⊆ univ.image C) (hF9 : F.card = 9) (hFdeg : ∀ v ∈ F, 5 ≤ degIn G F v)
    (hmax : ∀ L, 11 < L → ¬ HasCycleIn G S L)
    (hno_omit : ∀ m ∈ F, ∀ L, 11 ≤ L → ¬ HasCycleIn G (S.erase m) L)
    {y : V} (hyS : y ∈ S) (hyNC : ∀ r : Fin 11, y ≠ C r)
    {a b : ℕ} (ha : a < 11) (hb : b < 11)
    (hy0 : G.Adj y (C ⟨0, by omega⟩)) (hy3 : G.Adj y (C ⟨3, by omega⟩))
    (hya : G.Adj y (C ⟨a, ha⟩)) (hyb : G.Adj y (C ⟨b, hb⟩))
    (hC1F : C ⟨1, by omega⟩ ∈ F) (hC2NF : C ⟨2, by omega⟩ ∉ F)
    (hab_case : (a = 5 ∧ b = 8) ∨ (a = 6 ∧ b = 8) ∨ (a = 6 ∧ b = 9)) : False := by
  -- Find the unique second noncore vertex (in the 2-gap!), so ALL interiors of the other two 3-gaps lie in `F`!
  have hnc2 : ((univ.image C) \ F).card = 2 := by
    have := card_sdiff_add_card_eq_card hFinC; rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin] at this; omega
  have h2gap_nf : ∀ (t : ℕ) (ht : t < 11),
      G.Adj y (C ⟨t, ht⟩) → G.Adj y (C ⟨(t + 2) % 11, Nat.mod_lt _ (by omega)⟩) →
      C ⟨(t + 1) % 11, Nat.mod_lt _ (by omega)⟩ ∉ F := by
    intro t ht hyt1 hyt2 hmidF
    have hne : C ⟨t, ht⟩ ≠ C ⟨(t + 2) % 11, Nat.mod_lt _ (by omega)⟩ := fun h => by
      have hv := congrArg Fin.val (hinj h); dsimp only at hv
      by_cases hlt : t + 2 < 11; rw [Nat.mod_eq_of_lt hlt] at hv; omega
      rw [show t + 2 = (t + 2 - 11) + 11 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hv; omega
    have hPsp : IsSimplePath G [C ⟨t, ht⟩, y, C ⟨(t + 2) % 11, Nat.mod_lt _ (by omega)⟩] :=
      ⟨by simp [hyNC _, hne, (hyNC _).symm],
        List.isChain_cons_cons.mpr ⟨hyt1.symm, List.isChain_cons_cons.mpr ⟨hyt2, List.isChain_singleton _⟩⟩⟩
    have hPmem : ∀ x ∈ [C ⟨t, ht⟩, y, C ⟨(t + 2) % 11, Nat.mod_lt _ (by omega)⟩], x ∈ S := fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl; exact hCmem _; exact hyS; exact hCmem _
    have hPint : ∀ k : Fin [C ⟨t, ht⟩, y, C ⟨(t + 2) % 11, Nat.mod_lt _ (by omega)⟩].length,
        0 < k.val → k.val + 1 < [C ⟨t, ht⟩, y, C ⟨(t + 2) % 11, Nat.mod_lt _ (by omega)⟩].length →
        ∀ r : Fin 11, [C ⟨t, ht⟩, y, C ⟨(t + 2) % 11, Nat.mod_lt _ (by omega)⟩][k] ≠ C r := by
      rintro ⟨kv, hkv⟩ hk0 hkl r; dsimp only at hk0 hkl
      cases kv with | zero => omega | succ m => cases m with | zero => exact hyNC r | succ _ => simp at hkl; omega
    have hcyc := cycle_replace_arc_omitting (by omega) hinj hCmem hCadj ⟨t, ht⟩ 2 le_rfl (by omega)
      hPsp hPmem (by simp) (List.cons_ne_nil _ _) rfl (by simp) hPint
    exact hno_omit _ hmidF _ (by simp) hcyc
  -- Helper: given the unique second noncore index `m2 ≠ 2` and two other 3-gap starts `g1, g2`,
  -- `C 1` has all `F`-neighbors inside `{C 0, C 3, C a, C b}` (card <= 4), contradicting `deg_F(C 1) >= 5`!
  have hkill : ∀ (m2 : Fin 11), m2.val ≠ 2 → C m2 ∉ F →
      ∀ (g1 g2 : ℕ) (_hg1 : 3 ≤ g1) (_hg12 : g1 + 2 < g2) (_hg2 : g2 + 2 < 11),
      m2.val ≠ g1 + 1 → m2.val ≠ g2 + 1 →
      G.Adj y (C ⟨g1, by omega⟩) → G.Adj y (C ⟨g2, by omega⟩) →
      (∀ k : Fin 11, k.val ≠ 1 → k.val ≠ 2 → k.val ≠ m2.val →
        k.val ≠ g1 + 1 → k.val ≠ g1 + 2 → k.val ≠ g2 + 1 → k.val ≠ g2 + 2 →
        C k ∈ ({C ⟨0, by omega⟩, C ⟨3, by omega⟩, C ⟨a, ha⟩, C ⟨b, hb⟩} : Finset V)) → False := by
    intro m2 hm2_ne hm2NF g1 g2 hg1 hg12 hg2 hm2_g1 hm2_g2 hyg1 hyg2 hrem
    have hotherF : ∀ k : Fin 11, k.val ≠ 2 → k.val ≠ m2.val → C k ∈ F := fun k hk2 hkm2 => by
      by_contra hnf
      have hsub : ({C ⟨2, by omega⟩, C m2, C k} : Finset V) ⊆ (univ.image C) \ F := fun z hz => by
        simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact mem_sdiff.mpr ⟨mem_image_of_mem C (mem_univ _), hC2NF⟩
        · exact mem_sdiff.mpr ⟨mem_image_of_mem C (mem_univ _), hm2NF⟩
        · exact mem_sdiff.mpr ⟨mem_image_of_mem C (mem_univ _), hnf⟩
      have h3 : ({C ⟨2, by omega⟩, C m2, C k} : Finset V).card = 3 := by
        have hne : ∀ x y : Fin 11, x.val ≠ y.val → C x ≠ C y := fun x y h hEq => h (congrArg Fin.val (hinj hEq))
        have h2m : C ⟨2, by omega⟩ ≠ C m2 := hne _ _ (by dsimp only; omega)
        have h2k : C ⟨2, by omega⟩ ≠ C k := hne _ _ (by dsimp only; omega)
        rw [card_insert_of_notMem (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨h2m, h2k⟩),
          card_pair (hne m2 k (by omega))]
      have := card_le_card hsub; omega
    have hsub4 : F.filter (G.Adj (C ⟨1, by omega⟩)) ⊆ {C ⟨0, by omega⟩, C ⟨3, by omega⟩, C ⟨a, ha⟩, C ⟨b, hb⟩} := by
      intro v hv
      obtain ⟨hvF, hadj⟩ := mem_filter.mp hv
      obtain ⟨k, _, rfl⟩ := mem_image.mp (hFinC hvF)
      have hk1 : k.val ≠ 1 := fun h => hadj.ne (congrArg C (Fin.ext h.symm))
      have hk2 : k.val ≠ 2 := fun h => hC2NF ((show k = ⟨2, by omega⟩ from Fin.ext h) ▸ hvF)
      have hkm2 : k.val ≠ m2.val := fun h => hm2NF ((Fin.ext h) ▸ hvF)
      have hno_at : ∀ (g p : ℕ) (_hg : 3 ≤ g) (_hgp : g < p) (_hpg2 : p ≤ g + 2) (_hp11 : p < 11),
          G.Adj y (C ⟨g, by omega⟩) → k.val = p →
          (∀ r : Fin 11, g < r.val → r.val < p → r.val ≠ 2 ∧ r.val ≠ m2.val) → False := by
        intro g p hg hgp hpg2 hp11 hyg hkp hsafe
        exact gap_exchange_edge_forbidden hinj hCmem hCadj hmax hno_omit hyS hyNC
          (p1 := 0) (a := 1) (p2 := g) (b := p) (by omega) (by omega) hgp hp11 hy0 hyg (by omega)
          (fun r hr => by
            rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · omega
            · exact hotherF r (hsafe r h1 h2).1 (hsafe r h1 h2).2)
          (by convert hadj using 2 <;> exact Fin.ext hkp.symm)
      by_cases h1 : k.val = g1 + 1
      · exact (hno_at g1 (g1 + 1) hg1 (by omega) (by omega) (by omega) hyg1 h1 (fun r hr1 hr2 => by omega)).elim
      by_cases h2 : k.val = g1 + 2
      · exact (hno_at g1 (g1 + 2) hg1 (by omega) (by omega) (by omega) hyg1 h2 (fun r hr1 hr2 => by
          have : r.val = g1 + 1 := by omega
          exact ⟨by omega, by omega⟩)).elim
      by_cases h3 : k.val = g2 + 1
      · exact (hno_at g2 (g2 + 1) (by omega) (by omega) (by omega) (by omega) hyg2 h3 (fun r hr1 hr2 => by omega)).elim
      by_cases h4 : k.val = g2 + 2
      · exact (hno_at g2 (g2 + 2) (by omega) (by omega) (by omega) (by omega) hyg2 h4 (fun r hr1 hr2 => by
          have : r.val = g2 + 1 := by omega
          exact ⟨by omega, by omega⟩)).elim
      exact hrem k hk1 hk2 hkm2 h1 h2 h3 h4
    have hle4 : degIn G F (C ⟨1, by omega⟩) ≤ 4 := (card_le_card hsub4).trans (by
      exact (card_insert_le _ _).trans (Nat.add_le_add_right ((card_insert_le _ _).trans
        (Nat.add_le_add_right card_le_two 1)) 1))
    have := hFdeg (C ⟨1, by omega⟩) hC1F; omega
  -- Dispatch the 3 explicit cases `(5, 8)`, `(6, 8)`, `(6, 9)` cleanly!
  rcases hab_case with ⟨ha5, hb8⟩ | ⟨ha6, hb8⟩ | ⟨ha6, hb9⟩
  · have hm4 : C ⟨4, by omega⟩ ∉ F := h2gap_nf 3 (by omega) hy3 (by convert hya using 2 <;> exact Fin.ext ha5.symm)
    exact hkill ⟨4, by omega⟩ (by dsimp only; omega) hm4 5 8 (by omega) (by omega) (by omega) (by dsimp only; omega) (by dsimp only; omega)
      (by convert hya using 2 <;> exact Fin.ext ha5.symm) (by convert hyb using 2 <;> exact Fin.ext hb8.symm)
      (fun k hk1 hk2 hk4 hk6 hk7 hk9 hk10 => by
        dsimp only at hk4; have hk := k.isLt
        have hc : k.val = 0 ∨ k.val = 3 ∨ k.val = 5 ∨ k.val = 8 := by omega
        rcases hc with h | h | h | h
        · exact mem_insert.mpr (Or.inl (congrArg C (Fin.ext h)))
        · exact mem_insert.mpr (Or.inr (mem_insert.mpr (Or.inl (congrArg C (Fin.ext h)))))
        · exact mem_insert.mpr (Or.inr (mem_insert.mpr (Or.inr (mem_insert.mpr (Or.inl (congrArg C (Fin.ext (h.trans ha5.symm))))))))
        · exact mem_insert.mpr (Or.inr (mem_insert.mpr (Or.inr (mem_insert.mpr (Or.inr (mem_singleton.mpr (congrArg C (Fin.ext (h.trans hb8.symm))))))))))
  · have hm7 : C ⟨7, by omega⟩ ∉ F := h2gap_nf 6 (by omega) (by convert hya using 2 <;> exact Fin.ext ha6.symm)
      (by convert hyb using 2 <;> exact Fin.ext hb8.symm)
    exact hkill ⟨7, by omega⟩ (by dsimp only; omega) hm7 3 8 (by omega) (by omega) (by omega) (by dsimp only; omega) (by dsimp only; omega)
      hy3 (by convert hyb using 2 <;> exact Fin.ext hb8.symm)
      (fun k hk1 hk2 hk7 hk4 hk5 hk9 hk10 => by
        dsimp only at hk7; have hk := k.isLt
        have hc : k.val = 0 ∨ k.val = 3 ∨ k.val = 6 ∨ k.val = 8 := by omega
        rcases hc with h | h | h | h
        · exact mem_insert.mpr (Or.inl (congrArg C (Fin.ext h)))
        · exact mem_insert.mpr (Or.inr (mem_insert.mpr (Or.inl (congrArg C (Fin.ext h)))))
        · exact mem_insert.mpr (Or.inr (mem_insert.mpr (Or.inr (mem_insert.mpr (Or.inl (congrArg C (Fin.ext (h.trans ha6.symm))))))))
        · exact mem_insert.mpr (Or.inr (mem_insert.mpr (Or.inr (mem_insert.mpr (Or.inr (mem_singleton.mpr (congrArg C (Fin.ext (h.trans hb8.symm))))))))))
  · have hm10 : C ⟨10, by omega⟩ ∉ F := h2gap_nf 9 (by omega) (by convert hyb using 2 <;> exact Fin.ext hb9.symm)
      (by convert hy0 using 2)
    exact hkill ⟨10, by omega⟩ (by dsimp only; omega) hm10 3 6 (by omega) (by omega) (by omega) (by dsimp only; omega) (by dsimp only; omega)
      hy3 (by convert hya using 2 <;> exact Fin.ext ha6.symm)
      (fun k hk1 hk2 hk10 hk4 hk5 hk7 hk8 => by
        dsimp only at hk10; have hk := k.isLt
        have hc : k.val = 0 ∨ k.val = 3 ∨ k.val = 6 ∨ k.val = 9 := by omega
        rcases hc with h | h | h | h
        · exact mem_insert.mpr (Or.inl (congrArg C (Fin.ext h)))
        · exact mem_insert.mpr (Or.inr (mem_insert.mpr (Or.inl (congrArg C (Fin.ext h)))))
        · exact mem_insert.mpr (Or.inr (mem_insert.mpr (Or.inr (mem_insert.mpr (Or.inl (congrArg C (Fin.ext (h.trans ha6.symm))))))))
        · exact mem_insert.mpr (Or.inr (mem_insert.mpr (Or.inr (mem_insert.mpr (Or.inr (mem_singleton.mpr (congrArg C (Fin.ext (h.trans hb9.symm))))))))))

/-- Rotating an 11-cycle preserves the image of any filtered index set. -/
lemma rot_filter_image {α : Type*} [DecidableEq α] (C : Fin 11 → α) (g : ℕ) (P : α → Prop)
    [DecidablePred P] :
    (univ.filter fun k : Fin 11 => P (C ⟨(k.val + g) % 11, Nat.mod_lt _ (by omega)⟩)).image
      (fun k : Fin 11 => C ⟨(k.val + g) % 11, Nat.mod_lt _ (by omega)⟩) =
    (univ.filter fun i : Fin 11 => P (C i)).image C := by
  ext v; simp only [mem_image, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨k, h, rfl⟩; exact ⟨_, h, rfl⟩
  · rintro ⟨i, h, rfl⟩
    have hi := i.isLt
    have e : C ⟨((i.val + 11 - g % 11) % 11 + g) % 11, Nat.mod_lt _ (by omega)⟩ = C i :=
      fin_fun_congr C _ i.isLt (by omega)
    exact ⟨⟨(i.val + 11 - g % 11) % 11, Nat.mod_lt _ (by omega)⟩, by rw [e]; exact h, e⟩

/-- Helper for `f9_two_2gaps`: a 3-gap `(g, g + 3)` of an exterior vertex `z` with further ports
    `g + a1`, `g + a2` (`(a1, a2) ∈ {(5, 8), (6, 8), (6, 9)}`) cannot contain a noncore vertex. -/
lemma f9_kill_3gap [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S F : Finset V} {C : Fin 11 → V} (hinj : Function.Injective C)
    (hCmem : ∀ i, C i ∈ S)
    (hCadj : ∀ i : Fin 11, G.Adj (C i) (C ⟨(i.val + 1) % 11, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩))
    (hFinC : F ⊆ univ.image C) (hF9 : F.card = 9) (hFdeg : ∀ v ∈ F, 5 ≤ degIn G F v)
    (hmax : ∀ L, 11 < L → ¬ HasCycleIn G S L)
    (hno_omit : ∀ m ∈ F, ∀ L, 11 ≤ L → ¬ HasCycleIn G (S.erase m) L)
    {z : V} (hzS : z ∈ S) (hzNC : ∀ r : Fin 11, z ≠ C r)
    (g : Fin 11) (a1 a2 : ℕ) (ha12 : (a1 = 5 ∧ a2 = 8) ∨ (a1 = 6 ∧ a2 = 8) ∨ (a1 = 6 ∧ a2 = 9))
    (hg0 : G.Adj z (C g)) (hg3 : G.Adj z (C ⟨(g.val + 3) % 11, Nat.mod_lt _ (by omega)⟩))
    (hga1 : G.Adj z (C ⟨(g.val + a1) % 11, Nat.mod_lt _ (by omega)⟩))
    (hga2 : G.Adj z (C ⟨(g.val + a2) % 11, Nat.mod_lt _ (by omega)⟩))
    (hnf : C ⟨(g.val + 1) % 11, Nat.mod_lt _ (by omega)⟩ ∉ F ∨
      C ⟨(g.val + 2) % 11, Nat.mod_lt _ (by omega)⟩ ∉ F) : False := by
  have hnc2 : ((univ.image C) \ F).card = 2 := by
    have := card_sdiff_add_card_eq_card hFinC; rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin] at this; omega
  have hg := g.isLt
  obtain ⟨hinjR, hmemR, hadjR⟩ := HasCycleIn.rotate (by omega) hinj hCmem hCadj g.val
  let CR : Fin 11 → V := fun i => C ⟨(i.val + g.val) % 11, Nat.mod_lt _ (by omega)⟩
  have hCRc : ∀ (t m : ℕ) (ht : t < 11) (hm : m < 11), (t + g.val) % 11 = m → CR ⟨t, ht⟩ = C ⟨m, hm⟩ :=
    fun t m ht hm h => fin_fun_congr C _ hm h
  have himgR : univ.image CR = univ.image C := by
    ext v; simp only [CR, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨k, rfl⟩; exact ⟨_, rfl⟩
    · rintro ⟨k, rfl⟩
      refine ⟨⟨(k.val + 11 - g.val) % 11, Nat.mod_lt _ (by omega)⟩, ?_⟩
      congr 1; apply Fin.ext; dsimp only; have hk := k.isLt
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show k.val + 11 - g.val + g.val = k.val + 11 by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hk]
  have hFinCR : F ⊆ univ.image CR := himgR.symm ▸ hFinC
  have ha1 : a1 < 11 := by rcases ha12 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  have ha2 : a2 < 11 := by rcases ha12 with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  have hCR0 : G.Adj z (CR ⟨0, by omega⟩) := by
    rw [hCRc 0 g.val (by omega) hg (by omega)]; exact hg0
  have hCR3 : G.Adj z (CR ⟨3, by omega⟩) := by
    rw [hCRc 3 ((g.val + 3) % 11) (by omega) (Nat.mod_lt _ (by omega)) (by omega)]; exact hg3
  have hCRa1 : G.Adj z (CR ⟨a1, ha1⟩) := by
    rw [hCRc a1 ((g.val + a1) % 11) ha1 (Nat.mod_lt _ (by omega)) (by omega)]; exact hga1
  have hCRa2 : G.Adj z (CR ⟨a2, ha2⟩) := by
    rw [hCRc a2 ((g.val + a2) % 11) ha2 (Nat.mod_lt _ (by omega)) (by omega)]; exact hga2
  have hCR1_nf_or_2 : CR ⟨1, by omega⟩ ∉ F ∨ CR ⟨2, by omega⟩ ∉ F := by
    rw [hCRc 1 ((g.val + 1) % 11) (by omega) (Nat.mod_lt _ (by omega)) (by omega),
      hCRc 2 ((g.val + 2) % 11) (by omega) (Nat.mod_lt _ (by omega)) (by omega)]
    exact hnf
  -- `CR 1` and `CR 2` cannot BOTH be noncore (a 2-gap elsewhere would have a third noncore middle).
  have hCR12_not_both : ¬ (CR ⟨1, by omega⟩ ∉ F ∧ CR ⟨2, by omega⟩ ∉ F) := by
    rintro ⟨hn1, hn2⟩
    have h3nf : ∀ (t : ℕ) (ht : t < 11), G.Adj z (CR ⟨t, ht⟩) →
        G.Adj z (CR ⟨(t + 2) % 11, Nat.mod_lt _ (by omega)⟩) →
        (t + 1) % 11 ≠ 1 → (t + 1) % 11 ≠ 2 → False := by
      intro t ht h1 h2 hne1 hne2
      have hmidNF : CR ⟨(t + 1) % 11, Nat.mod_lt _ (by omega)⟩ ∉ F := by
        intro hmidF
        have hne : CR ⟨t, ht⟩ ≠ CR ⟨(t + 2) % 11, Nat.mod_lt _ (by omega)⟩ := fun h => by
          have hv := congrArg Fin.val (hinjR h); dsimp only at hv
          by_cases hlt : t + 2 < 11; rw [Nat.mod_eq_of_lt hlt] at hv; omega
          rw [show t + 2 = (t + 2 - 11) + 11 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hv; omega
        have hPsp : IsSimplePath G [CR ⟨t, ht⟩, z, CR ⟨(t + 2) % 11, Nat.mod_lt _ (by omega)⟩] :=
          ⟨List.nodup_cons.mpr ⟨by
              simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
              exact ⟨(hzNC _).symm, hne⟩,
            List.nodup_cons.mpr ⟨by
              simp only [List.mem_cons, List.not_mem_nil, or_false]
              exact hzNC _, List.nodup_singleton _⟩⟩,
            List.isChain_cons_cons.mpr ⟨h1.symm, List.isChain_cons_cons.mpr ⟨h2, List.isChain_singleton _⟩⟩⟩
        have hPmem : ∀ x ∈ [CR ⟨t, ht⟩, z, CR ⟨(t + 2) % 11, Nat.mod_lt _ (by omega)⟩], x ∈ S := fun x hx => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl; exact hmemR _; exact hzS; exact hmemR _
        have hPint : ∀ k : Fin [CR ⟨t, ht⟩, z, CR ⟨(t + 2) % 11, Nat.mod_lt _ (by omega)⟩].length,
            0 < k.val → k.val + 1 < [CR ⟨t, ht⟩, z, CR ⟨(t + 2) % 11, Nat.mod_lt _ (by omega)⟩].length →
            ∀ r : Fin 11, [CR ⟨t, ht⟩, z, CR ⟨(t + 2) % 11, Nat.mod_lt _ (by omega)⟩][k] ≠ CR r := by
          rintro ⟨kv, hkv⟩ hk0 hkl r; dsimp only at hk0 hkl
          cases kv with | zero => omega | succ m => cases m with | zero => exact hzNC _ | succ _ => simp at hkl; omega
        exact hno_omit _ hmidF _ (by simp) (cycle_replace_arc_omitting (by omega) hinjR hmemR hadjR ⟨t, ht⟩ 2 le_rfl (by omega)
          hPsp hPmem (by simp) (List.cons_ne_nil _ _) rfl rfl hPint)
      have hsub : ({CR ⟨1, by omega⟩, CR ⟨2, by omega⟩, CR ⟨(t + 1) % 11, Nat.mod_lt _ (by omega)⟩} : Finset V) ⊆ (univ.image CR) \ F := fun w hw => by
        simp only [mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl | rfl <;> exact mem_sdiff.mpr ⟨mem_image_of_mem CR (mem_univ _), by assumption⟩
      have h3 : ({CR ⟨1, by omega⟩, CR ⟨2, by omega⟩, CR ⟨(t + 1) % 11, Nat.mod_lt _ (by omega)⟩} : Finset V).card = 3 := by
        have hne : ∀ x y : Fin 11, x.val ≠ y.val → CR x ≠ CR y := fun x y h hEq => h (congrArg Fin.val (hinjR hEq))
        have h12' : CR ⟨1, by omega⟩ ≠ CR ⟨2, by omega⟩ := hne _ _ (by dsimp only; omega)
        have h1t : CR ⟨1, by omega⟩ ≠ CR ⟨(t + 1) % 11, Nat.mod_lt _ (by omega)⟩ := hne _ _ (by dsimp only; omega)
        rw [card_insert_of_notMem (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨h12', h1t⟩),
          card_pair (hne ⟨2, by omega⟩ ⟨(t + 1) % 11, _⟩ (by dsimp only; omega))]
      have := card_le_card hsub; rw [himgR, hnc2] at this; omega
    rcases ha12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h3nf 3 (by omega) hCR3 hCRa1 (by decide) (by decide)
    · exact h3nf 6 (by omega) hCRa1 hCRa2 (by decide) (by decide)
    · exact h3nf 9 (by omega) hCRa2 (by convert hCR0 using 2) (by decide) (by decide)
  by_cases h2nf : CR ⟨2, by omega⟩ ∉ F
  · have h1F : CR ⟨1, by omega⟩ ∈ F := by by_contra h1nf; exact hCR12_not_both ⟨h1nf, h2nf⟩
    exact f9_no_2333 hinjR hmemR hadjR hFinCR hF9 hFdeg hmax hno_omit hzS (fun r => hzNC _)
      ha1 ha2 hCR0 hCR3 hCRa1 hCRa2 h1F h2nf ha12
  · -- Flip `CR` by `k ↦ (14 - k) % 11` (`0 ↔ 3`, `1 ↔ 2`) so `C' 1 ∈ F`, `C' 2 ∉ F`.
    have h1nf : CR ⟨1, by omega⟩ ∉ F := by rcases hCR1_nf_or_2 with h | h; exact h; exact (h2nf h).elim
    have h2F : CR ⟨2, by omega⟩ ∈ F := by by_contra h; exact h2nf h
    let C' : Fin 11 → V := fun k => CR ⟨(14 - k.val) % 11, Nat.mod_lt _ (by omega)⟩
    have hC'c : ∀ (k m : ℕ) (hk : k < 11) (hm : m < 11), (14 - k) % 11 = m → C' ⟨k, hk⟩ = CR ⟨m, hm⟩ :=
      fun k m hk hm h => fin_fun_congr CR _ hm h
    have hinj' : Function.Injective C' := fun i j hEq => by
      have hv := congrArg Fin.val (hinjR hEq); dsimp only at hv
      have hi := i.isLt; have hj := j.isLt
      apply Fin.ext
      by_cases hi3 : i.val ≤ 3 <;> by_cases hj3 : j.val ≤ 3
      · rw [show 14 - i.val = (3 - i.val) + 11 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega),
          show 14 - j.val = (3 - j.val) + 11 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hv; omega
      · rw [show 14 - i.val = (3 - i.val) + 11 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)] at hv; omega
      · rw [Nat.mod_eq_of_lt (by omega),
          show 14 - j.val = (3 - j.val) + 11 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hv; omega
      · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
    have hmem' : ∀ k, C' k ∈ S := fun k => hmemR _
    have hadj' : ∀ i : Fin 11, G.Adj (C' i) (C' ⟨(i.val + 1) % 11, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩) := fun i => by
      have hi := i.isLt
      have hst := (hadjR ⟨(14 - (i.val + 1) % 11) % 11, Nat.mod_lt _ (by omega)⟩).symm
      rw [show C' i = CR ⟨((14 - (i.val + 1) % 11) % 11 + 1) % 11, Nat.mod_lt _ (by omega)⟩ from
          hC'c i.val _ i.isLt _ (by omega),
        hC'c ((i.val + 1) % 11) ((14 - (i.val + 1) % 11) % 11) (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) rfl]
      exact hst
    have hFinC' : F ⊆ univ.image C' := fun v hv => by
      obtain ⟨k, _, rfl⟩ := mem_image.mp (hFinCR hv)
      have hk := k.isLt
      refine mem_image.mpr ⟨⟨(14 - k.val) % 11, Nat.mod_lt _ (by omega)⟩, mem_univ _, ?_⟩
      exact hC'c _ k.val _ k.isLt (by omega)
    have hA : ∀ (k m : ℕ) (hk : k < 11) (hm : m < 11), (14 - k) % 11 = m →
        G.Adj z (CR ⟨m, hm⟩) → G.Adj z (C' ⟨k, hk⟩) := fun k m hk hm h hz => by
      rw [hC'c k m hk hm h]; exact hz
    have hIn : ∀ (k m : ℕ) (hk : k < 11) (hm : m < 11), (14 - k) % 11 = m →
        CR ⟨m, hm⟩ ∈ F → C' ⟨k, hk⟩ ∈ F := fun k m hk hm h hz => by
      rw [hC'c k m hk hm h]; exact hz
    have hNIn : ∀ (k m : ℕ) (hk : k < 11) (hm : m < 11), (14 - k) % 11 = m →
        CR ⟨m, hm⟩ ∉ F → C' ⟨k, hk⟩ ∉ F := fun k m hk hm h hz => by
      rw [hC'c k m hk hm h]; exact hz
    rcases ha12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact f9_no_2333 hinj' hmem' hadj' hFinC' hF9 hFdeg hmax hno_omit hzS (fun r => hzNC _)
        (a := 6) (b := 9) (by omega) (by omega) (hA 0 3 _ _ rfl hCR3) (hA 3 0 _ _ rfl hCR0)
        (hA 6 8 _ _ rfl hCRa2) (hA 9 5 _ _ rfl hCRa1) (hIn 1 2 _ _ rfl h2F) (hNIn 2 1 _ _ rfl h1nf)
        (Or.inr (Or.inr ⟨rfl, rfl⟩))
    · exact f9_no_2333 hinj' hmem' hadj' hFinC' hF9 hFdeg hmax hno_omit hzS (fun r => hzNC _)
        (a := 6) (b := 8) (by omega) (by omega) (hA 0 3 _ _ rfl hCR3) (hA 3 0 _ _ rfl hCR0)
        (hA 6 8 _ _ rfl hCRa2) (hA 8 6 _ _ rfl hCRa1) (hIn 1 2 _ _ rfl h2F) (hNIn 2 1 _ _ rfl h1nf)
        (Or.inr (Or.inl ⟨rfl, rfl⟩))
    · exact f9_no_2333 hinj' hmem' hadj' hFinC' hF9 hFdeg hmax hno_omit hzS (fun r => hzNC _)
        (a := 5) (b := 8) (by omega) (by omega) (hA 0 3 _ _ rfl hCR3) (hA 3 0 _ _ rfl hCR0)
        (hA 5 9 _ _ rfl hCRa2) (hA 8 6 _ _ rfl hCRa1) (hIn 1 2 _ _ rfl h2F) (hNIn 2 1 _ _ rfl h1nf)
        (Or.inl ⟨rfl, rfl⟩)

/-- Helper for `f9_two_2gaps`: the port gaps of an exterior vertex `z` with 4 core ports on the
    11-cycle `C` (2 noncore vertices) are never `{2, 3, 3, 3}`. -/
lemma f9_no_single2 [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S F : Finset V} {C : Fin 11 → V} (hinj : Function.Injective C)
    (hCmem : ∀ i, C i ∈ S)
    (hCadj : ∀ i : Fin 11, G.Adj (C i) (C ⟨(i.val + 1) % 11, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩))
    (hFinC : F ⊆ univ.image C) (hF9 : F.card = 9) (hFdeg : ∀ v ∈ F, 5 ≤ degIn G F v)
    (hmax : ∀ L, 11 < L → ¬ HasCycleIn G S L)
    (hno_omit : ∀ m ∈ F, ∀ L, 11 ≤ L → ¬ HasCycleIn G (S.erase m) L)
    {i1 i2 : Fin 11} (hi12 : i1 ≠ i2) (hnotF_iff : ∀ k : Fin 11, C k ∉ F ↔ k = i1 ∨ k = i2)
    {z : V} (hzS : z ∈ S) (hzNC : ∀ r : Fin 11, z ≠ C r)
    {p0 p1 p2 p3 : Fin 11} (h01 : p0.val < p1.val) (h12 : p1.val < p2.val) (h23 : p2.val < p3.val)
    (hP : ∀ p ∈ ({p0, p1, p2, p3} : Finset (Fin 11)), C p ∈ F ∧ G.Adj z (C p))
    (hm0 : p1.val - p0.val = 2 → C ⟨(p0.val + 1) % 11, Nat.mod_lt _ (by omega)⟩ ∉ F)
    (hm1 : p2.val - p1.val = 2 → C ⟨(p1.val + 1) % 11, Nat.mod_lt _ (by omega)⟩ ∉ F)
    (hm2 : p3.val - p2.val = 2 → C ⟨(p2.val + 1) % 11, Nat.mod_lt _ (by omega)⟩ ∉ F)
    (hm3 : p0.val + 11 - p3.val = 2 → C ⟨(p3.val + 1) % 11, Nat.mod_lt _ (by omega)⟩ ∉ F)
    (h2333 :
      (p1.val - p0.val = 2 ∧ p2.val - p1.val = 3 ∧ p3.val - p2.val = 3 ∧ p0.val + 11 - p3.val = 3) ∨
      (p1.val - p0.val = 3 ∧ p2.val - p1.val = 2 ∧ p3.val - p2.val = 3 ∧ p0.val + 11 - p3.val = 3) ∨
      (p1.val - p0.val = 3 ∧ p2.val - p1.val = 3 ∧ p3.val - p2.val = 2 ∧ p0.val + 11 - p3.val = 3) ∨
      (p1.val - p0.val = 3 ∧ p2.val - p1.val = 3 ∧ p3.val - p2.val = 3 ∧ p0.val + 11 - p3.val = 2)) :
    False := by
  have hp3lt := p3.isLt
  have hCi1_nf : C i1 ∉ F := (hnotF_iff i1).mpr (Or.inl rfl)
  have hCi2_nf : C i2 ∉ F := (hnotF_iff i2).mpr (Or.inr rfl)
  let M : Finset (Fin 11) := {p0, p1, p2, p3}
  have hkill_3gap : ∀ (g : Fin 11) (a1 a2 : ℕ),
      g ∈ M → (⟨(g.val + 3) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) ∈ M →
      (⟨(g.val + a1) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) ∈ M →
      (⟨(g.val + a2) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) ∈ M →
      ((a1 = 5 ∧ a2 = 8) ∨ (a1 = 6 ∧ a2 = 8) ∨ (a1 = 6 ∧ a2 = 9)) →
      (C ⟨(g.val + 1) % 11, Nat.mod_lt _ (by omega)⟩ ∉ F ∨
       C ⟨(g.val + 2) % 11, Nat.mod_lt _ (by omega)⟩ ∉ F) → False :=
    fun g a1 a2 hg0 hg3 hga1 hga2 ha12 hnf =>
      f9_kill_3gap hinj hCmem hCadj hFinC hF9 hFdeg hmax hno_omit hzS hzNC g a1 a2 ha12
        (hP _ hg0).2 (hP _ hg3).2 (hP _ hga1).2 (hP _ hga2).2 hnf
  have hM_in : p0 ∈ M ∧ p1 ∈ M ∧ p2 ∈ M ∧ p3 ∈ M := by simp [M]
  have hpick_nc : ∀ (m : Fin 11), C m ∉ F → ∃ j : Fin 11, j ≠ m ∧ C j ∉ F := fun m hm => by
    rcases (hnotF_iff m).mp hm with rfl | rfl
    · exact ⟨i2, hi12.symm, hCi2_nf⟩
    · exact ⟨i1, hi12, hCi1_nf⟩
  have hmod_eq : ∀ (x y : Fin 11) (d : ℕ), x.val + d = y.val ∨ x.val + d = y.val + 11 →
      (⟨(x.val + d) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) = y := fun x y d h => Fin.ext (by
    dsimp only; rcases h with h | h; rw [h, Nat.mod_eq_of_lt y.isLt]; rw [h, Nat.add_mod_right, Nat.mod_eq_of_lt y.isLt])
  have hin_gap : ∀ (a b j : Fin 11), a.val + 3 = b.val → a.val < j.val → j.val < b.val →
      C j ∉ F → C ⟨(a.val + 1) % 11, Nat.mod_lt _ (by omega)⟩ ∉ F ∨ C ⟨(a.val + 2) % 11, Nat.mod_lt _ (by omega)⟩ ∉ F := by
    intro a b j hab haj hjb hjnf
    have h12' : j.val = a.val + 1 ∨ j.val = a.val + 2 := by omega
    rcases h12' with h | h
    · left; have hj := j.isLt
      rw [fin_fun_congr C (Nat.mod_lt _ (by omega)) j.isLt (show (a.val + 1) % 11 = j.val by omega)]; exact hjnf
    · right; have hj := j.isLt
      rw [fin_fun_congr C (Nat.mod_lt _ (by omega)) j.isLt (show (a.val + 2) % 11 = j.val by omega)]; exact hjnf
  have hin_wrap : ∀ (a b j : Fin 11), b.val + 11 - a.val = 3 → (a.val < j.val ∨ j.val < b.val) →
      C j ∉ F → C ⟨(a.val + 1) % 11, Nat.mod_lt _ (by omega)⟩ ∉ F ∨ C ⟨(a.val + 2) % 11, Nat.mod_lt _ (by omega)⟩ ∉ F := by
    intro a b j hab hrange hjnf
    have hjlt := j.isLt; have halt := a.isLt
    have hcases : j.val = (a.val + 1) % 11 ∨ j.val = (a.val + 2) % 11 := by
      by_cases ha9 : a.val = 8
      · rw [ha9]; omega
      · by_cases ha10 : a.val = 9
        · rw [ha10]; omega
        · have : a.val = 10 := by omega
          rw [this]; omega
    rcases hcases with h | h
    · left; rw [fin_fun_congr C (Nat.mod_lt _ (by omega)) j.isLt h.symm]; exact hjnf
    · right; rw [fin_fun_congr C (Nat.mod_lt _ (by omega)) j.isLt h.symm]; exact hjnf
  rcases h2333 with ⟨d0, d1, d2, d3⟩ | ⟨d0, d1, d2, d3⟩ | ⟨d0, d1, d2, d3⟩ | ⟨d0, d1, d2, d3⟩
  · obtain ⟨j, hjm, hjnf⟩ := hpick_nc ⟨(p0.val + 1) % 11, Nat.mod_lt _ (by omega)⟩ (hm0 d0)
    have hjne : j.val ≠ p0.val ∧ j.val ≠ p1.val ∧ j.val ≠ p2.val ∧ j.val ≠ p3.val ∧ j.val ≠ p0.val + 1 :=
      ⟨fun h => hjnf (Fin.ext h ▸ (hP _ hM_in.1).1),
       fun h => hjnf (Fin.ext h ▸ (hP _ hM_in.2.1).1),
       fun h => hjnf (Fin.ext h ▸ (hP _ hM_in.2.2.1).1),
       fun h => hjnf (Fin.ext h ▸ (hP _ hM_in.2.2.2).1),
       fun h => hjm (Fin.ext (by dsimp only; rw [← h, Nat.mod_eq_of_lt j.isLt]))⟩
    by_cases hj1 : p1.val < j.val ∧ j.val < p2.val
    · exact hkill_3gap p1 6 9 hM_in.2.1 (by rw [hmod_eq p1 p2 3 (Or.inl (by omega))]; exact hM_in.2.2.1)
        (by rw [hmod_eq p1 p3 6 (Or.inl (by omega))]; exact hM_in.2.2.2) (by rw [hmod_eq p1 p0 9 (Or.inr (by omega))]; exact hM_in.1)
        (Or.inr (Or.inr ⟨rfl, rfl⟩)) (hin_gap p1 p2 j (by omega) hj1.1 hj1.2 hjnf)
    · by_cases hj2 : p2.val < j.val ∧ j.val < p3.val
      · exact hkill_3gap p2 6 8 hM_in.2.2.1 (by rw [hmod_eq p2 p3 3 (Or.inl (by omega))]; exact hM_in.2.2.2)
          (by rw [hmod_eq p2 p0 6 (Or.inr (by omega))]; exact hM_in.1) (by rw [hmod_eq p2 p1 8 (Or.inr (by omega))]; exact hM_in.2.1)
          (Or.inr (Or.inl ⟨rfl, rfl⟩)) (hin_gap p2 p3 j (by omega) hj2.1 hj2.2 hjnf)
      · exact hkill_3gap p3 5 8 hM_in.2.2.2 (by rw [hmod_eq p3 p0 3 (Or.inr (by omega))]; exact hM_in.1)
          (by rw [hmod_eq p3 p1 5 (Or.inr (by omega))]; exact hM_in.2.1) (by rw [hmod_eq p3 p2 8 (Or.inr (by omega))]; exact hM_in.2.2.1)
          (Or.inl ⟨rfl, rfl⟩) (hin_wrap p3 p0 j d3 (by omega) hjnf)
  · obtain ⟨j, hjm, hjnf⟩ := hpick_nc ⟨(p1.val + 1) % 11, Nat.mod_lt _ (by omega)⟩ (hm1 d1)
    have hjne : j.val ≠ p0.val ∧ j.val ≠ p1.val ∧ j.val ≠ p2.val ∧ j.val ≠ p3.val ∧ j.val ≠ p1.val + 1 :=
      ⟨fun h => hjnf (Fin.ext h ▸ (hP _ hM_in.1).1),
       fun h => hjnf (Fin.ext h ▸ (hP _ hM_in.2.1).1),
       fun h => hjnf (Fin.ext h ▸ (hP _ hM_in.2.2.1).1),
       fun h => hjnf (Fin.ext h ▸ (hP _ hM_in.2.2.2).1),
       fun h => hjm (Fin.ext (by dsimp only; rw [← h, Nat.mod_eq_of_lt j.isLt]))⟩
    by_cases hj0 : p0.val < j.val ∧ j.val < p1.val
    · exact hkill_3gap p0 5 8 hM_in.1 (by rw [hmod_eq p0 p1 3 (Or.inl (by omega))]; exact hM_in.2.1)
        (by rw [hmod_eq p0 p2 5 (Or.inl (by omega))]; exact hM_in.2.2.1) (by rw [hmod_eq p0 p3 8 (Or.inl (by omega))]; exact hM_in.2.2.2)
        (Or.inl ⟨rfl, rfl⟩) (hin_gap p0 p1 j (by omega) hj0.1 hj0.2 hjnf)
    · by_cases hj2 : p2.val < j.val ∧ j.val < p3.val
      · exact hkill_3gap p2 6 9 hM_in.2.2.1 (by rw [hmod_eq p2 p3 3 (Or.inl (by omega))]; exact hM_in.2.2.2)
          (by rw [hmod_eq p2 p0 6 (Or.inr (by omega))]; exact hM_in.1) (by rw [hmod_eq p2 p1 9 (Or.inr (by omega))]; exact hM_in.2.1)
          (Or.inr (Or.inr ⟨rfl, rfl⟩)) (hin_gap p2 p3 j (by omega) hj2.1 hj2.2 hjnf)
      · exact hkill_3gap p3 6 8 hM_in.2.2.2 (by rw [hmod_eq p3 p0 3 (Or.inr (by omega))]; exact hM_in.1)
          (by rw [hmod_eq p3 p1 6 (Or.inr (by omega))]; exact hM_in.2.1) (by rw [hmod_eq p3 p2 8 (Or.inr (by omega))]; exact hM_in.2.2.1)
          (Or.inr (Or.inl ⟨rfl, rfl⟩)) (hin_wrap p3 p0 j d3 (by omega) hjnf)
  · obtain ⟨j, hjm, hjnf⟩ := hpick_nc ⟨(p2.val + 1) % 11, Nat.mod_lt _ (by omega)⟩ (hm2 d2)
    have hjne : j.val ≠ p0.val ∧ j.val ≠ p1.val ∧ j.val ≠ p2.val ∧ j.val ≠ p3.val ∧ j.val ≠ p2.val + 1 :=
      ⟨fun h => hjnf (Fin.ext h ▸ (hP _ hM_in.1).1),
       fun h => hjnf (Fin.ext h ▸ (hP _ hM_in.2.1).1),
       fun h => hjnf (Fin.ext h ▸ (hP _ hM_in.2.2.1).1),
       fun h => hjnf (Fin.ext h ▸ (hP _ hM_in.2.2.2).1),
       fun h => hjm (Fin.ext (by dsimp only; rw [← h, Nat.mod_eq_of_lt j.isLt]))⟩
    by_cases hj0 : p0.val < j.val ∧ j.val < p1.val
    · exact hkill_3gap p0 6 8 hM_in.1 (by rw [hmod_eq p0 p1 3 (Or.inl (by omega))]; exact hM_in.2.1)
        (by rw [hmod_eq p0 p2 6 (Or.inl (by omega))]; exact hM_in.2.2.1) (by rw [hmod_eq p0 p3 8 (Or.inl (by omega))]; exact hM_in.2.2.2)
        (Or.inr (Or.inl ⟨rfl, rfl⟩)) (hin_gap p0 p1 j (by omega) hj0.1 hj0.2 hjnf)
    · by_cases hj1 : p1.val < j.val ∧ j.val < p2.val
      · exact hkill_3gap p1 5 8 hM_in.2.1 (by rw [hmod_eq p1 p2 3 (Or.inl (by omega))]; exact hM_in.2.2.1)
          (by rw [hmod_eq p1 p3 5 (Or.inl (by omega))]; exact hM_in.2.2.2) (by rw [hmod_eq p1 p0 8 (Or.inr (by omega))]; exact hM_in.1)
          (Or.inl ⟨rfl, rfl⟩) (hin_gap p1 p2 j (by omega) hj1.1 hj1.2 hjnf)
      · exact hkill_3gap p3 6 9 hM_in.2.2.2 (by rw [hmod_eq p3 p0 3 (Or.inr (by omega))]; exact hM_in.1)
          (by rw [hmod_eq p3 p1 6 (Or.inr (by omega))]; exact hM_in.2.1) (by rw [hmod_eq p3 p2 9 (Or.inr (by omega))]; exact hM_in.2.2.1)
          (Or.inr (Or.inr ⟨rfl, rfl⟩)) (hin_wrap p3 p0 j d3 (by omega) hjnf)
  · obtain ⟨j, hjm, hjnf⟩ := hpick_nc ⟨(p3.val + 1) % 11, Nat.mod_lt _ (by omega)⟩ (hm3 d3)
    have hjne : j.val ≠ p0.val ∧ j.val ≠ p1.val ∧ j.val ≠ p2.val ∧ j.val ≠ p3.val ∧ j.val ≠ (p3.val + 1) % 11 :=
      ⟨fun h => hjnf (Fin.ext h ▸ (hP _ hM_in.1).1),
       fun h => hjnf (Fin.ext h ▸ (hP _ hM_in.2.1).1),
       fun h => hjnf (Fin.ext h ▸ (hP _ hM_in.2.2.1).1),
       fun h => hjnf (Fin.ext h ▸ (hP _ hM_in.2.2.2).1),
       fun h => hjm (Fin.ext h)⟩
    by_cases hj0 : p0.val < j.val ∧ j.val < p1.val
    · exact hkill_3gap p0 6 9 hM_in.1 (by rw [hmod_eq p0 p1 3 (Or.inl (by omega))]; exact hM_in.2.1)
        (by rw [hmod_eq p0 p2 6 (Or.inl (by omega))]; exact hM_in.2.2.1) (by rw [hmod_eq p0 p3 9 (Or.inl (by omega))]; exact hM_in.2.2.2)
        (Or.inr (Or.inr ⟨rfl, rfl⟩)) (hin_gap p0 p1 j (by omega) hj0.1 hj0.2 hjnf)
    · by_cases hj1 : p1.val < j.val ∧ j.val < p2.val
      · exact hkill_3gap p1 6 8 hM_in.2.1 (by rw [hmod_eq p1 p2 3 (Or.inl (by omega))]; exact hM_in.2.2.1)
          (by rw [hmod_eq p1 p3 6 (Or.inl (by omega))]; exact hM_in.2.2.2) (by rw [hmod_eq p1 p0 8 (Or.inr (by omega))]; exact hM_in.1)
          (Or.inr (Or.inl ⟨rfl, rfl⟩)) (hin_gap p1 p2 j (by omega) hj1.1 hj1.2 hjnf)
      · exact hkill_3gap p2 5 8 hM_in.2.2.1 (by rw [hmod_eq p2 p3 3 (Or.inl (by omega))]; exact hM_in.2.2.2)
          (by rw [hmod_eq p2 p0 5 (Or.inr (by omega))]; exact hM_in.1) (by rw [hmod_eq p2 p1 8 (Or.inr (by omega))]; exact hM_in.2.1)
          (Or.inl ⟨rfl, rfl⟩) (hin_gap p2 p3 j (by omega) (by omega) (by omega) hjnf)

lemma fin11_gap_sum {a b c d : ℕ} (h01 : a < b) (h12 : b < c) (h23 : c < d) (hd : d < 11) :
    (b - a) + (c - b) + (d - c) + (a + 11 - d) = 11 := by omega

lemma nat_split34 {w x y z : ℕ} (_ : 2 ≤ y) (_ : 2 ≤ z) (_ : w = 2) (_ : x = 2)
    (_ : y ≠ 2) (_ : z ≠ 2) (_ : w + x + y + z = 11) :
    (y = 3 ∧ z = 4) ∨ (y = 4 ∧ z = 3) := by omega

lemma nat_split333 {w x y z : ℕ} (_ : 2 ≤ x) (_ : 2 ≤ y) (_ : 2 ≤ z) (_ : w = 2)
    (_ : x ≠ 2) (_ : y ≠ 2) (_ : z ≠ 2) (_ : w + x + y + z = 11) :
    x = 3 ∧ y = 3 ∧ z = 3 := by omega

lemma nat_no0_2 {w x y z : ℕ} (_ : 2 ≤ w) (_ : 2 ≤ x) (_ : 2 ≤ y) (_ : 2 ≤ z)
    (_ : w ≠ 2) (_ : x ≠ 2) (_ : y ≠ 2) (_ : z ≠ 2) (_ : w + x + y + z = 11) : False := by omega

/-- Helper for `f9_ports_structure`: on `C : Fin 11 -> V` with `F ⊆ univ.image C` (`F.card = 9`,
    `degIn G F >= 5`) and distinct noncore indices `i1, i2`, any exterior vertex `z` with
    `degIn G F z = 4` has port set `{p0, p1, p2, p3}` with gaps `{2, 2, 3, 4}` covering both
    `(i1 - 1, i1 + 1)` and `(i2 - 1, i2 + 1)`. -/
lemma f9_two_2gaps [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S F : Finset V} {C : Fin 11 → V} (hinj : Function.Injective C)
    (hCmem : ∀ i, C i ∈ S)
    (hCadj : ∀ i : Fin 11, G.Adj (C i) (C ⟨(i.val + 1) % 11, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩))
    (hFinC : F ⊆ univ.image C) (hF9 : F.card = 9) (hFdeg : ∀ v ∈ F, 5 ≤ degIn G F v)
    (hmax : ∀ L, 11 < L → ¬ HasCycleIn G S L)
    (hno_omit : ∀ m ∈ F, ∀ L, 11 ≤ L → ¬ HasCycleIn G (S.erase m) L)
    {i1 i2 : Fin 11} (hi12 : i1 ≠ i2) (hCi1_nf : C i1 ∉ F) (hCi2_nf : C i2 ∉ F)
    {z : V} (hzS : z ∈ S) (hzNC : ∀ r : Fin 11, z ≠ C r) (hzdeg4 : degIn G F z = 4) :
    ∃ p0 p1 p2 p3 : Fin 11,
      p0.val < p1.val ∧ p1.val < p2.val ∧ p2.val < p3.val ∧
      (univ.filter fun i : Fin 11 => C i ∈ F ∧ G.Adj z (C i)) = {p0, p1, p2, p3} ∧
      (⟨(i1.val + 10) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) ∈ ({p0, p1, p2, p3} : Finset (Fin 11)) ∧
      (⟨(i1.val + 1) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) ∈ ({p0, p1, p2, p3} : Finset (Fin 11)) ∧
      (⟨(i2.val + 10) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) ∈ ({p0, p1, p2, p3} : Finset (Fin 11)) ∧
      (⟨(i2.val + 1) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) ∈ ({p0, p1, p2, p3} : Finset (Fin 11)) ∧
      ((p1.val - p0.val = 3 ∧ p2.val - p1.val = 4) ∨
       (p1.val - p0.val = 4 ∧ p2.val - p1.val = 3) ∨
       (p1.val - p0.val = 3 ∧ p3.val - p2.val = 4) ∨
       (p1.val - p0.val = 4 ∧ p3.val - p2.val = 3) ∨
       (p1.val - p0.val = 3 ∧ p0.val + 11 - p3.val = 4) ∨
       (p1.val - p0.val = 4 ∧ p0.val + 11 - p3.val = 3) ∨
       (p2.val - p1.val = 3 ∧ p3.val - p2.val = 4) ∨
       (p2.val - p1.val = 4 ∧ p3.val - p2.val = 3) ∨
       (p2.val - p1.val = 3 ∧ p0.val + 11 - p3.val = 4) ∨
       (p2.val - p1.val = 4 ∧ p0.val + 11 - p3.val = 3) ∨
       (p3.val - p2.val = 3 ∧ p0.val + 11 - p3.val = 4) ∨
       (p3.val - p2.val = 4 ∧ p0.val + 11 - p3.val = 3)) := by
  have hnc2 : ((univ.image C) \ F).card = 2 := by
    have := card_sdiff_add_card_eq_card hFinC; rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin] at this; omega
  have hnc_eq : (univ.image C) \ F = {C i1, C i2} := by
    have hsub : ({C i1, C i2} : Finset V) ⊆ (univ.image C) \ F := fun v hv => by
      rcases mem_insert.mp hv with rfl | hv'
      · exact mem_sdiff.mpr ⟨mem_image_of_mem C (mem_univ _), hCi1_nf⟩
      · exact (mem_singleton.mp hv') ▸ mem_sdiff.mpr ⟨mem_image_of_mem C (mem_univ _), hCi2_nf⟩
    exact (eq_of_subset_of_card_le hsub (by rw [hnc2, card_pair (fun h => hi12 (hinj h))])).symm
  have hnotF_iff : ∀ k : Fin 11, C k ∉ F ↔ k = i1 ∨ k = i2 := fun k => by
    constructor
    · intro hnf
      have hm : C k ∈ (univ.image C) \ F := mem_sdiff.mpr ⟨mem_image_of_mem C (mem_univ k), hnf⟩
      rw [hnc_eq] at hm
      rcases mem_insert.mp hm with h | h
      · exact Or.inl (hinj h)
      · exact Or.inr (hinj (mem_singleton.mp h))
    · rintro (rfl | rfl); exact hCi1_nf; exact hCi2_nf
  let M : Finset (Fin 11) := univ.filter fun i => C i ∈ F ∧ G.Adj z (C i)
  have hM_eq : F.filter (G.Adj z) = M.image C := by
    ext v; simp only [M, mem_filter, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨hvF, hadj⟩; obtain ⟨i, _, rfl⟩ := mem_image.mp (hFinC hvF); exact ⟨i, ⟨hvF, hadj⟩, rfl⟩
    · rintro ⟨i, ⟨hiF, hadj⟩, rfl⟩; exact ⟨hiF, hadj⟩
  have hM4 : M.card = 4 := by
    have : degIn G F z = M.card := by unfold degIn; rw [hM_eq, card_image_of_injective _ hinj]
    omega
  obtain ⟨p0, p1, p2, p3, h01, h12, h23, hMeq, hg01, hg12, hg23, hg30, hm0, hm1, hm2, hm3⟩ :=
    four_ports_on_cycle_gaps (by omega) hinj hCmem hCadj hmax hno_omit hzS hzNC hM4
      (fun i hi => (mem_filter.mp hi).2)
  have hp3lt := p3.isLt
  have hno_single2 : ¬ (
      (p1.val - p0.val = 2 ∧ p2.val - p1.val = 3 ∧ p3.val - p2.val = 3 ∧ p0.val + 11 - p3.val = 3) ∨
      (p1.val - p0.val = 3 ∧ p2.val - p1.val = 2 ∧ p3.val - p2.val = 3 ∧ p0.val + 11 - p3.val = 3) ∨
      (p1.val - p0.val = 3 ∧ p2.val - p1.val = 3 ∧ p3.val - p2.val = 2 ∧ p0.val + 11 - p3.val = 3) ∨
      (p1.val - p0.val = 3 ∧ p2.val - p1.val = 3 ∧ p3.val - p2.val = 3 ∧ p0.val + 11 - p3.val = 2)) := fun h2333 =>
    f9_no_single2 hinj hCmem hCadj hFinC hF9 hFdeg hmax hno_omit hi12 hnotF_iff hzS hzNC h01 h12 h23
      (fun p hp => (mem_filter.mp (show p ∈ M by rw [hMeq]; exact hp)).2) hm0 hm1 hm2 hm3 h2333
  have hmid_ne : ∀ (a b : Fin 11), a ≠ b →
      (⟨(a.val + 1) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) ≠ ⟨(b.val + 1) % 11, Nat.mod_lt _ (by omega)⟩ := by
    intro a b hab hEq
    have hmod := congrArg Fin.val hEq; dsimp only at hmod; have ha := a.isLt; have hb := b.isLt
    by_cases ha1 : a.val + 1 < 11 <;> by_cases hb1 : b.val + 1 < 11
    · rw [Nat.mod_eq_of_lt ha1, Nat.mod_eq_of_lt hb1] at hmod; exact hab (Fin.ext (by omega))
    · rw [Nat.mod_eq_of_lt ha1, show b.val + 1 = 11 by omega, Nat.mod_self] at hmod; omega
    · rw [show a.val + 1 = 11 by omega, Nat.mod_self, Nat.mod_eq_of_lt hb1] at hmod; omega
    · exact hab (Fin.ext (by omega))
  have hnot_three2 : ∀ (a b d : Fin 11), a ≠ b → a ≠ d → b ≠ d →
      C ⟨(a.val + 1) % 11, Nat.mod_lt _ (by omega)⟩ ∉ F →
      C ⟨(b.val + 1) % 11, Nat.mod_lt _ (by omega)⟩ ∉ F →
      C ⟨(d.val + 1) % 11, Nat.mod_lt _ (by omega)⟩ ∉ F → False := by
    intro a b d hab had hbd ha hb hd
    rcases (hnotF_iff _).mp ha with h1 | h1 <;> rcases (hnotF_iff _).mp hb with h2 | h2 <;>
      rcases (hnotF_iff _).mp hd with h3 | h3
    · exact hmid_ne a b hab (h1.trans h2.symm)
    · exact hmid_ne a b hab (h1.trans h2.symm)
    · exact hmid_ne a d had (h1.trans h3.symm)
    · exact hmid_ne b d hbd (h2.trans h3.symm)
    · exact hmid_ne b d hbd (h2.trans h3.symm)
    · exact hmid_ne a d had (h1.trans h3.symm)
    · exact hmid_ne a b hab (h1.trans h2.symm)
    · exact hmid_ne a b hab (h1.trans h2.symm)
  have hne : ∀ a b : Fin 11, a.val < b.val → a ≠ b := fun a b h hEq => by subst hEq; omega
  have hmem_ends : ∀ (a b : Fin 11), a ∈ ({p0, p1, p2, p3} : Finset (Fin 11)) →
      b ∈ ({p0, p1, p2, p3} : Finset (Fin 11)) → cycFwd 11 a b = 2 →
      let m : Fin 11 := ⟨(a.val + 1) % 11, Nat.mod_lt _ (by omega)⟩
      (⟨(m.val + 10) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) ∈ ({p0, p1, p2, p3} : Finset (Fin 11)) ∧
      (⟨(m.val + 1) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) ∈ ({p0, p1, p2, p3} : Finset (Fin 11)) := fun a b ha hb hfwd2 => by
    have ha_eq : (⟨(((a.val + 1) % 11) + 10) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) = a := Fin.ext (by
      dsimp only; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show a.val + 1 + 10 = a.val + 11 by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt])
    have hb_eq : (⟨(((a.val + 1) % 11) + 1) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) = b := Fin.ext (by
      dsimp only; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have ha' := a.isLt; have hb' := b.isLt
      by_cases hle : a.val ≤ b.val
      · rw [cycFwd_eq_sub_of_le hle] at hfwd2; rw [show a.val + 1 + 1 = b.val by omega, Nat.mod_eq_of_lt hb']
      · rw [cycFwd_eq_of_gt (by omega)] at hfwd2; rw [show a.val + 1 + 1 = b.val + 11 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hb'])
    exact ⟨ha_eq.symm ▸ ha, hb_eq.symm ▸ hb⟩
  have hP_in : p0 ∈ ({p0, p1, p2, p3} : Finset (Fin 11)) ∧ p1 ∈ ({p0, p1, p2, p3} : Finset (Fin 11)) ∧
      p2 ∈ ({p0, p1, p2, p3} : Finset (Fin 11)) ∧ p3 ∈ ({p0, p1, p2, p3} : Finset (Fin 11)) := by simp
  have hpair_ends : ∀ (a1 b1 a2 b2 : Fin 11), a1 ≠ a2 →
      a1 ∈ ({p0, p1, p2, p3} : Finset (Fin 11)) → b1 ∈ ({p0, p1, p2, p3} : Finset (Fin 11)) →
      a2 ∈ ({p0, p1, p2, p3} : Finset (Fin 11)) → b2 ∈ ({p0, p1, p2, p3} : Finset (Fin 11)) →
      cycFwd 11 a1 b1 = 2 → cycFwd 11 a2 b2 = 2 →
      C ⟨(a1.val + 1) % 11, Nat.mod_lt _ (by omega)⟩ ∉ F →
      C ⟨(a2.val + 1) % 11, Nat.mod_lt _ (by omega)⟩ ∉ F →
      (⟨(i1.val + 10) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) ∈ ({p0, p1, p2, p3} : Finset (Fin 11)) ∧
      (⟨(i1.val + 1) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) ∈ ({p0, p1, p2, p3} : Finset (Fin 11)) ∧
      (⟨(i2.val + 10) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) ∈ ({p0, p1, p2, p3} : Finset (Fin 11)) ∧
      (⟨(i2.val + 1) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) ∈ ({p0, p1, p2, p3} : Finset (Fin 11)) := by
    intro a1 b1 a2 b2 h12' ha1 hb1 ha2 hb2 hf1 hf2 hnf1 hnf2
    have h1 := hmem_ends a1 b1 ha1 hb1 hf1
    have h2 := hmem_ends a2 b2 ha2 hb2 hf2
    rcases (hnotF_iff _).mp hnf1 with e1 | e1 <;> rcases (hnotF_iff _).mp hnf2 with e2 | e2
    · exact (hmid_ne a1 a2 h12' (e1.trans e2.symm)).elim
    · exact ⟨e1 ▸ h1.1, e1 ▸ h1.2, e2 ▸ h2.1, e2 ▸ h2.2⟩
    · exact ⟨e2 ▸ h2.1, e2 ▸ h2.2, e1 ▸ h1.1, e1 ▸ h1.2⟩
    · exact (hmid_ne a1 a2 h12' (e1.trans e2.symm)).elim
  have hne01 : p0 ≠ p1 := hne p0 p1 h01
  have hne02 : p0 ≠ p2 := hne p0 p2 (Nat.lt_trans h01 h12)
  have hne03 : p0 ≠ p3 := hne p0 p3 (Nat.lt_trans (Nat.lt_trans h01 h12) h23)
  have hne12 : p1 ≠ p2 := hne p1 p2 h12
  have hne13 : p1 ≠ p3 := hne p1 p3 (Nat.lt_trans h12 h23)
  have hne23 : p2 ≠ p3 := hne p2 p3 h23
  have hf0 : cycFwd 11 p0 p1 = p1.val - p0.val := cycFwd_eq_sub_of_le (Nat.le_of_lt h01)
  have hf1 : cycFwd 11 p1 p2 = p2.val - p1.val := cycFwd_eq_sub_of_le (Nat.le_of_lt h12)
  have hf2 : cycFwd 11 p2 p3 = p3.val - p2.val := cycFwd_eq_sub_of_le (Nat.le_of_lt h23)
  have hf3 : cycFwd 11 p3 p0 = p0.val + 11 - p3.val := cycFwd_eq_of_gt (Nat.lt_trans (Nat.lt_trans h01 h12) h23)
  have hgsum : (p1.val - p0.val) + (p2.val - p1.val) + (p3.val - p2.val) + (p0.val + 11 - p3.val) = 11 :=
    fin11_gap_sum h01 h12 h23 hp3lt
  have h_res :
      (⟨(i1.val + 10) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) ∈ ({p0, p1, p2, p3} : Finset (Fin 11)) ∧
      (⟨(i1.val + 1) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) ∈ ({p0, p1, p2, p3} : Finset (Fin 11)) ∧
      (⟨(i2.val + 10) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) ∈ ({p0, p1, p2, p3} : Finset (Fin 11)) ∧
      (⟨(i2.val + 1) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) ∈ ({p0, p1, p2, p3} : Finset (Fin 11)) ∧
      ((p1.val - p0.val = 3 ∧ p2.val - p1.val = 4) ∨
       (p1.val - p0.val = 4 ∧ p2.val - p1.val = 3) ∨
       (p1.val - p0.val = 3 ∧ p3.val - p2.val = 4) ∨
       (p1.val - p0.val = 4 ∧ p3.val - p2.val = 3) ∨
       (p1.val - p0.val = 3 ∧ p0.val + 11 - p3.val = 4) ∨
       (p1.val - p0.val = 4 ∧ p0.val + 11 - p3.val = 3) ∨
       (p2.val - p1.val = 3 ∧ p3.val - p2.val = 4) ∨
       (p2.val - p1.val = 4 ∧ p3.val - p2.val = 3) ∨
       (p2.val - p1.val = 3 ∧ p0.val + 11 - p3.val = 4) ∨
       (p2.val - p1.val = 4 ∧ p0.val + 11 - p3.val = 3) ∨
       (p3.val - p2.val = 3 ∧ p0.val + 11 - p3.val = 4) ∨
       (p3.val - p2.val = 4 ∧ p0.val + 11 - p3.val = 3)) := by
    by_cases d0 : p1.val - p0.val = 2 <;> by_cases d1 : p2.val - p1.val = 2 <;>
      by_cases d2 : p3.val - p2.val = 2 <;> by_cases d3 : p0.val + 11 - p3.val = 2
    · exact (hnot_three2 p0 p1 p2 hne01 hne02 hne12 (hm0 d0) (hm1 d1) (hm2 d2)).elim
    · exact (hnot_three2 p0 p1 p2 hne01 hne02 hne12 (hm0 d0) (hm1 d1) (hm2 d2)).elim
    · exact (hnot_three2 p0 p1 p3 hne01 hne03 hne13 (hm0 d0) (hm1 d1) (hm3 d3)).elim
    · have he := hpair_ends p0 p1 p1 p2 hne01 hP_in.1 hP_in.2.1 hP_in.2.1 hP_in.2.2.1 (hf0.trans d0) (hf1.trans d1) (hm0 d0) (hm1 d1)
      have h34 := nat_split34 hg23 hg30 d0 d1 d2 d3 hgsum
      exact ⟨he.1, he.2.1, he.2.2.1, he.2.2.2, by rcases h34 with h | h; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))); exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))))))⟩
    · exact (hnot_three2 p0 p2 p3 hne02 hne03 hne23 (hm0 d0) (hm2 d2) (hm3 d3)).elim
    · have he := hpair_ends p0 p1 p2 p3 hne02 hP_in.1 hP_in.2.1 hP_in.2.2.1 hP_in.2.2.2 (hf0.trans d0) (hf2.trans d2) (hm0 d0) (hm2 d2)
      have h34 := nat_split34 hg12 hg30 d0 d2 d1 d3 (Eq.trans (by ac_rfl) hgsum)
      exact ⟨he.1, he.2.1, he.2.2.1, he.2.2.2, by rcases h34 with h | h; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))); exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))⟩
    · have he := hpair_ends p0 p1 p3 p0 hne03 hP_in.1 hP_in.2.1 hP_in.2.2.2 hP_in.1 (hf0.trans d0) (hf3.trans d3) (hm0 d0) (hm3 d3)
      have h34 := nat_split34 hg12 hg23 d0 d3 d1 d2 (Eq.trans (by ac_rfl) hgsum)
      exact ⟨he.1, he.2.1, he.2.2.1, he.2.2.2, by rcases h34 with h | h; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))); exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))⟩
    · have ht := nat_split333 hg12 hg23 hg30 d0 d1 d2 d3 hgsum
      exact (hno_single2 (Or.inl ⟨d0, ht.1, ht.2.1, ht.2.2⟩)).elim
    · exact (hnot_three2 p1 p2 p3 hne12 hne13 hne23 (hm1 d1) (hm2 d2) (hm3 d3)).elim
    · have he := hpair_ends p1 p2 p2 p3 hne12 hP_in.2.1 hP_in.2.2.1 hP_in.2.2.1 hP_in.2.2.2 (hf1.trans d1) (hf2.trans d2) (hm1 d1) (hm2 d2)
      have h34 := nat_split34 hg01 hg30 d1 d2 d0 d3 (Eq.trans (by ac_rfl) hgsum)
      exact ⟨he.1, he.2.1, he.2.2.1, he.2.2.2, by rcases h34 with h | h; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))); exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))⟩
    · have he := hpair_ends p1 p2 p3 p0 hne13 hP_in.2.1 hP_in.2.2.1 hP_in.2.2.2 hP_in.1 (hf1.trans d1) (hf3.trans d3) (hm1 d1) (hm3 d3)
      have h34 := nat_split34 hg01 hg23 d1 d3 d0 d2 (Eq.trans (by ac_rfl) hgsum)
      exact ⟨he.1, he.2.1, he.2.2.1, he.2.2.2, by rcases h34 with h | h; exact Or.inr (Or.inr (Or.inl h)); exact Or.inr (Or.inr (Or.inr (Or.inl h)))⟩
    · have ht := nat_split333 hg01 hg23 hg30 d1 d0 d2 d3 (Eq.trans (by ac_rfl) hgsum)
      exact (hno_single2 (Or.inr (Or.inl ⟨ht.1, d1, ht.2.1, ht.2.2⟩))).elim
    · have he := hpair_ends p2 p3 p3 p0 hne23 hP_in.2.2.1 hP_in.2.2.2 hP_in.2.2.2 hP_in.1 (hf2.trans d2) (hf3.trans d3) (hm2 d2) (hm3 d3)
      have h34 := nat_split34 hg01 hg12 d2 d3 d0 d1 (Eq.trans (by ac_rfl) hgsum)
      exact ⟨he.1, he.2.1, he.2.2.1, he.2.2.2, by rcases h34 with h | h; exact Or.inl h; exact Or.inr (Or.inl h)⟩
    · have ht := nat_split333 hg01 hg12 hg30 d2 d0 d1 d3 (Eq.trans (by ac_rfl) hgsum)
      exact (hno_single2 (Or.inr (Or.inr (Or.inl ⟨ht.1, ht.2.1, d2, ht.2.2⟩)))).elim
    · have ht := nat_split333 hg01 hg12 hg23 d3 d0 d1 d2 (Eq.trans (by ac_rfl) hgsum)
      exact (hno_single2 (Or.inr (Or.inr (Or.inr ⟨ht.1, ht.2.1, ht.2.2, d3⟩)))).elim
    · exact (nat_no0_2 hg01 hg12 hg23 hg30 d0 d1 d2 d3 hgsum).elim
  exact ⟨p0, p1, p2, p3, h01, h12, h23, hMeq, h_res.1, h_res.2.1, h_res.2.2.1, h_res.2.2.2.1, h_res.2.2.2.2⟩

/-- Helper for `rooted_case_f9`: on `C : Fin 11 -> V` with `F ⊆ univ.image C` (`F.card = 9`,
    `degIn G F >= 5`), if `y` outside `C` has `degIn G F y = 4`, then:
    (1) `edgeCountIn G F <= 30`,
    (2) `y` is adjacent to BOTH cycle neighbors of EVERY noncore vertex on `C` (and those neighbors lie in `F`), and
    (3) every other exterior vertex `w` (`w ≠ y`, `degIn G F w = 4`) has `F.filter (G.Adj w) = F.filter (G.Adj y)`. -/
lemma f9_ports_structure [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S F : Finset V} {C : Fin 11 → V} (hinj : Function.Injective C)
    (hCmem : ∀ i, C i ∈ S)
    (hCadj : ∀ i : Fin 11, G.Adj (C i) (C ⟨(i.val + 1) % 11, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩))
    (hFinC : F ⊆ univ.image C) (hF9 : F.card = 9) (hFdeg : ∀ v ∈ F, 5 ≤ degIn G F v)
    (hmax : ∀ L, 11 < L → ¬ HasCycleIn G S L)
    (hno_omit : ∀ m ∈ F, ∀ L, 11 ≤ L → ¬ HasCycleIn G (S.erase m) L)
    {y : V} (hyS : y ∈ S) (hyNC : ∀ r : Fin 11, y ≠ C r) (hydeg4 : degIn G F y = 4) :
    edgeCountIn G F ≤ 30 ∧
    (∀ i : Fin 11, C i ∉ F →
      C ⟨(i.val + 10) % 11, Nat.mod_lt _ (by omega)⟩ ∈ F ∧
      C ⟨(i.val + 1) % 11, Nat.mod_lt _ (by omega)⟩ ∈ F ∧
      G.Adj y (C ⟨(i.val + 10) % 11, Nat.mod_lt _ (by omega)⟩) ∧
      G.Adj y (C ⟨(i.val + 1) % 11, Nat.mod_lt _ (by omega)⟩)) ∧
    (∀ w ∈ S, w ≠ y → (∀ r : Fin 11, w ≠ C r) → degIn G F w = 4 →
      F.filter (G.Adj w) = F.filter (G.Adj y)) := by
  have hnc2 : ((univ.image C) \ F).card = 2 := by
    have := card_sdiff_add_card_eq_card hFinC; rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin] at this; omega
  obtain ⟨u1, u2, hu12, hnc_eq⟩ := card_eq_two.mp hnc2
  obtain ⟨i1, _, hCi1⟩ := mem_image.mp (mem_sdiff.mp (hnc_eq ▸ mem_insert_self _ _)).1
  obtain ⟨i2, _, hCi2⟩ := mem_image.mp (mem_sdiff.mp (hnc_eq ▸ mem_insert_of_mem (mem_singleton_self _))).1
  have hi12 : i1 ≠ i2 := fun h => hu12 (hCi1.symm.trans (congrArg C h |>.trans hCi2))
  have hCi1_nf : C i1 ∉ F := hCi1 ▸ (mem_sdiff.mp (hnc_eq ▸ mem_insert_self _ _)).2
  have hCi2_nf : C i2 ∉ F := hCi2 ▸ (mem_sdiff.mp (hnc_eq ▸ mem_insert_of_mem (mem_singleton_self _))).2
  have hnotF_iff : ∀ k : Fin 11, C k ∉ F ↔ k = i1 ∨ k = i2 := fun k => by
    constructor
    · intro hnf
      have hm : C k ∈ (univ.image C) \ F := mem_sdiff.mpr ⟨mem_image_of_mem C (mem_univ k), hnf⟩
      rw [hnc_eq] at hm
      rcases mem_insert.mp hm with h | h
      · exact Or.inl (hinj (h.trans hCi1.symm))
      · exact Or.inr (hinj ((mem_singleton.mp h).trans hCi2.symm))
    · rintro (rfl | rfl); exact hCi1_nf; exact hCi2_nf
  obtain ⟨p0, p1, p2, p3, h01, h12, h23, hMy_eq, hi1m_y, hi1p_y, hi2m_y, hi2p_y, h34_cases⟩ :=
    f9_two_2gaps hinj hCmem hCadj hFinC hF9 hFdeg hmax hno_omit hi12 hCi1_nf hCi2_nf hyS hyNC hydeg4
  let My : Finset (Fin 11) := {p0, p1, p2, p3}
  have hMy_spec : ∀ i ∈ My, C i ∈ F ∧ G.Adj y (C i) := fun i hi =>
    (mem_filter.mp (show i ∈ univ.filter (fun i : Fin 11 => C i ∈ F ∧ G.Adj y (C i)) by rw [hMy_eq]; exact hi)).2
  -- Part 2 (immediately from `hi1m_y, hi1p_y, hi2m_y, hi2p_y`):
  have hPart2 : ∀ i : Fin 11, C i ∉ F →
      C ⟨(i.val + 10) % 11, Nat.mod_lt _ (by omega)⟩ ∈ F ∧
      C ⟨(i.val + 1) % 11, Nat.mod_lt _ (by omega)⟩ ∈ F ∧
      G.Adj y (C ⟨(i.val + 10) % 11, Nat.mod_lt _ (by omega)⟩) ∧
      G.Adj y (C ⟨(i.val + 1) % 11, Nat.mod_lt _ (by omega)⟩) := by
    intro i hinf
    rcases (hnotF_iff i).mp hinf with rfl | rfl
    · exact ⟨(hMy_spec _ hi1m_y).1, (hMy_spec _ hi1p_y).1, (hMy_spec _ hi1m_y).2, (hMy_spec _ hi1p_y).2⟩
    · exact ⟨(hMy_spec _ hi2m_y).1, (hMy_spec _ hi2p_y).1, (hMy_spec _ hi2m_y).2, (hMy_spec _ hi2p_y).2⟩
  -- Part 1: `edgeCountIn G F <= 30`.
  have hEF30 : edgeCountIn G F ≤ 30 := by
    have hkill_34 : ∀ (g3 g4 : Fin 11),
        G.Adj y (C g3) → G.Adj y (C ⟨(g3.val + 3) % 11, Nat.mod_lt _ (by omega)⟩) →
        G.Adj y (C g4) → G.Adj y (C ⟨(g4.val + 4) % 11, Nat.mod_lt _ (by omega)⟩) →
        3 ≤ cycFwd 11 g3 g4 → cycFwd 11 g3 g4 ≤ 7 →
        (∀ t : ℕ, 1 ≤ t → t ≤ 2 → C ⟨(g3.val + t) % 11, Nat.mod_lt _ (by omega)⟩ ∈ F) →
        (∀ t : ℕ, 1 ≤ t → t ≤ 3 → C ⟨(g4.val + t) % 11, Nat.mod_lt _ (by omega)⟩ ∈ F) →
        edgeCountIn G F ≤ 30 := by
      intro g3 g4 h3a h3b h4a h4b hd_lo hd_hi h3F h4F
      let d := cycFwd 11 g3 g4
      obtain ⟨hinjR, hmemR, hadjR⟩ := HasCycleIn.rotate (by omega) hinj hCmem hCadj g3.val
      let CR : Fin 11 → V := fun i => C ⟨(i.val + g3.val) % 11, Nat.mod_lt _ (by omega)⟩
      have hCR_0 : G.Adj y (CR ⟨0, by omega⟩) := by convert h3a using 2 <;> (apply Fin.ext; dsimp only; rw [Nat.zero_add, Nat.mod_eq_of_lt g3.isLt])
      have hCR_3 : G.Adj y (CR ⟨3, by omega⟩) := by convert h3b using 2 <;> (apply Fin.ext; dsimp only; rw [Nat.add_comm])
      have hCR_d : G.Adj y (CR ⟨d, by omega⟩) := by
        convert h4a using 2; apply Fin.ext; dsimp only [d]; have h1 := g3.isLt; have h2 := g4.isLt
        by_cases hle : g3.val ≤ g4.val
        · rw [cycFwd_eq_sub_of_le hle, show g4.val - g3.val + g3.val = g4.val by omega, Nat.mod_eq_of_lt h2]
        · rw [cycFwd_eq_of_gt (by omega), show g4.val + 11 - g3.val + g3.val = g4.val + 11 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt h2]
      have hCR_d4 : G.Adj y (CR ⟨(d + 4) % 11, Nat.mod_lt _ (by omega)⟩) := by
        convert h4b using 2; apply Fin.ext; dsimp only [d]; have h1 := g3.isLt; have h2 := g4.isLt
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        by_cases hle : g3.val ≤ g4.val
        · rw [cycFwd_eq_sub_of_le hle, show g4.val - g3.val + 4 + g3.val = g4.val + 4 by omega]
        · rw [cycFwd_eq_of_gt (by omega), show g4.val + 11 - g3.val + 4 + g3.val = (g4.val + 4) + 11 by omega, Nat.add_mod_right]
      have hCR_3F : ∀ t : ℕ, (ht : t < 11) → (t = 1 ∨ t = 2) → CR ⟨t, ht⟩ ∈ F := fun t ht h12' => by
        convert h3F t (by omega) (by omega) using 2 <;> (apply Fin.ext; dsimp only; rw [Nat.add_comm])
      have hCR_4F : ∀ t : ℕ, (ht : t < 11) → (t = d + 1 ∨ t = d + 2 ∨ t = d + 3) → CR ⟨t, ht⟩ ∈ F := fun t ht h123 => by
        have hstep := h4F (t - d) (by omega) (by omega)
        convert hstep using 2; apply Fin.ext; dsimp only [d] at h123 ⊢; have h1 := g3.isLt; have h2 := g4.isLt
        by_cases hle : g3.val ≤ g4.val
        · rw [cycFwd_eq_sub_of_le hle] at h123 ⊢; rw [show t + g3.val = g4.val + (t - (g4.val - g3.val)) by omega]
        · rw [cycFwd_eq_of_gt (by omega)] at h123 ⊢
          rw [show t + g3.val = g4.val + (t - (g4.val + 11 - g3.val)) + 11 by omega, Nat.add_mod_right]
      have hno6 : ∀ (ia : Fin 11) (ib : Fin 11), (ia.val = 1 ∨ ia.val = 2) →
          (ib.val = d + 1 ∨ ib.val = d + 2 ∨ ib.val = d + 3) → ¬ G.Adj (CR ia) (CR ib) := by
        intro ia ib hia hib hab
        have hia12 : (ia.val = 1 ∧ ib.val = d + 1) ∨ (ia.val = 1 ∧ ib.val = d + 2) ∨ (ia.val = 2 ∧ ib.val = d + 1) ∨
            (ia.val = 2 ∧ ib.val = d + 3) ∨ (ia.val = 2 ∧ ib.val = d + 2) ∨ (ia.val = 1 ∧ ib.val = d + 3) := by omega
        rcases hia12 with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact gap_exchange_edge_forbidden hinjR hmemR hadjR hmax hno_omit hyS (fun r => hyNC _)
            (p1 := 0) (a := 1) (p2 := d) (b := d + 1) (by omega) (by omega) (by omega) (by omega)
            hCR_0 hCR_d (by omega) (fun k hk => by omega)
            (by rw [show ia = ⟨1, by omega⟩ from Fin.ext ha, show ib = ⟨d + 1, by omega⟩ from Fin.ext hb] at hab; exact hab)
        · exact gap_exchange_edge_forbidden hinjR hmemR hadjR hmax hno_omit hyS (fun r => hyNC _)
            (p1 := 0) (a := 1) (p2 := d) (b := d + 2) (by omega) (by omega) (by omega) (by omega)
            hCR_0 hCR_d (by omega) (fun k hk => hCR_4F k.val k.isLt (by omega))
            (by rw [show ia = ⟨1, by omega⟩ from Fin.ext ha, show ib = ⟨d + 2, by omega⟩ from Fin.ext hb] at hab; exact hab)
        · exact gap_exchange_edge_forbidden hinjR hmemR hadjR hmax hno_omit hyS (fun r => hyNC _)
            (p1 := 0) (a := 2) (p2 := d) (b := d + 1) (by omega) (by omega) (by omega) (by omega)
            hCR_0 hCR_d (by omega) (fun k hk => hCR_3F k.val k.isLt (by omega))
            (by rw [show ia = ⟨2, by omega⟩ from Fin.ext ha, show ib = ⟨d + 1, by omega⟩ from Fin.ext hb] at hab; exact hab)
        · exact gap_exchange_rev (by omega) hinjR hmemR hadjR hmax hno_omit hyS (fun r => hyNC _)
            (a := 2) (q1 := 3) (b := d + 3) (q2 := d + 4) (by omega) (by omega) (by omega) (by omega) (by omega)
            hCR_3 hCR_d4 (by omega) (fun k hk => by omega)
            (by rw [show ia = ⟨2, by omega⟩ from Fin.ext ha, show ib = ⟨d + 3, by omega⟩ from Fin.ext hb] at hab; exact hab)
        · exact gap_exchange_rev (by omega) hinjR hmemR hadjR hmax hno_omit hyS (fun r => hyNC _)
            (a := 2) (q1 := 3) (b := d + 2) (q2 := d + 4) (by omega) (by omega) (by omega) (by omega) (by omega)
            hCR_3 hCR_d4 (by omega) (fun k hk => hCR_4F k.val k.isLt (by omega))
            (by rw [show ia = ⟨2, by omega⟩ from Fin.ext ha, show ib = ⟨d + 2, by omega⟩ from Fin.ext hb] at hab; exact hab)
        · exact gap_exchange_rev (by omega) hinjR hmemR hadjR hmax hno_omit hyS (fun r => hyNC _)
            (a := 1) (q1 := 3) (b := d + 3) (q2 := d + 4) (by omega) (by omega) (by omega) (by omega) (by omega)
            hCR_3 hCR_d4 (by omega) (fun k hk => hCR_3F k.val k.isLt (by omega))
            (by rw [show ia = ⟨1, by omega⟩ from Fin.ext ha, show ib = ⟨d + 3, by omega⟩ from Fin.ext hb] at hab; exact hab)
      let A2 : Finset V := {CR ⟨1, by omega⟩, CR ⟨2, by omega⟩}
      let B3 : Finset V := {CR ⟨d + 1, by omega⟩, CR ⟨d + 2, by omega⟩, CR ⟨d + 3, by omega⟩}
      have hA2F : A2 ⊆ F := fun v hv => by rcases mem_insert.mp hv with rfl | hv'; exact hCR_3F 1 _ (Or.inl rfl); exact (mem_singleton.mp hv') ▸ hCR_3F 2 _ (Or.inr rfl)
      have hB3F : B3 ⊆ F := fun v hv => by
        simp only [B3, mem_insert, mem_singleton] at hv
        rcases hv with rfl | rfl | rfl
        · exact hCR_4F (d + 1) _ (Or.inl rfl)
        · exact hCR_4F (d + 2) _ (Or.inr (Or.inl rfl))
        · exact hCR_4F (d + 3) _ (Or.inr (Or.inr rfl))
      have hAB_disj : Disjoint A2 B3 := Finset.disjoint_left.mpr fun v h1 h2 => by
        simp only [A2, B3, mem_insert, mem_singleton] at h1 h2
        rcases h1 with rfl | rfl <;> rcases h2 with h | h | h <;>
          (have := congrArg Fin.val (hinjR h); dsimp only at this; omega)
      have hA2c : A2.card = 2 := card_pair fun h => by have := congrArg Fin.val (hinjR h); dsimp only at this; omega
      have hB3c : B3.card = 3 := by
        have h12' : CR ⟨d + 1, by omega⟩ ≠ CR ⟨d + 2, by omega⟩ := fun h => by have := congrArg Fin.val (hinjR h); dsimp only at this; omega
        have h13' : CR ⟨d + 1, by omega⟩ ≠ CR ⟨d + 3, by omega⟩ := fun h => by have := congrArg Fin.val (hinjR h); dsimp only at this; omega
        have h23' : CR ⟨d + 2, by omega⟩ ≠ CR ⟨d + 3, by omega⟩ := fun h => by have := congrArg Fin.val (hinjR h); dsimp only at this; omega
        rw [card_insert_of_notMem (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨h12', h13'⟩), card_pair h23']
      have hdegA2 : ∀ v ∈ A2, degIn G F v ≤ 5 := fun v hv => by
        have hsub : F.filter (G.Adj v) ∪ B3 ⊆ F.erase v := union_subset
          (fun w hw => mem_erase.mpr ⟨(mem_filter.mp hw).2.ne.symm, (mem_filter.mp hw).1⟩)
          (fun w hw => mem_erase.mpr ⟨fun h => Finset.disjoint_left.mp hAB_disj hv (h ▸ hw), hB3F hw⟩)
        have hdj : Disjoint (F.filter (G.Adj v)) B3 := Finset.disjoint_left.mpr fun w hw1 hw2 => by
          simp only [A2, mem_insert, mem_singleton] at hv
          simp only [B3, mem_insert, mem_singleton] at hw2
          rcases hv with rfl | rfl <;> rcases hw2 with rfl | rfl | rfl
          · exact hno6 ⟨1, by omega⟩ ⟨d + 1, by omega⟩ (Or.inl rfl) (Or.inl rfl) (mem_filter.mp hw1).2
          · exact hno6 ⟨1, by omega⟩ ⟨d + 2, by omega⟩ (Or.inl rfl) (Or.inr (Or.inl rfl)) (mem_filter.mp hw1).2
          · exact hno6 ⟨1, by omega⟩ ⟨d + 3, by omega⟩ (Or.inl rfl) (Or.inr (Or.inr rfl)) (mem_filter.mp hw1).2
          · exact hno6 ⟨2, by omega⟩ ⟨d + 1, by omega⟩ (Or.inr rfl) (Or.inl rfl) (mem_filter.mp hw1).2
          · exact hno6 ⟨2, by omega⟩ ⟨d + 2, by omega⟩ (Or.inr rfl) (Or.inr (Or.inl rfl)) (mem_filter.mp hw1).2
          · exact hno6 ⟨2, by omega⟩ ⟨d + 3, by omega⟩ (Or.inr rfl) (Or.inr (Or.inr rfl)) (mem_filter.mp hw1).2
        have hc := (card_union_of_disjoint hdj).symm.trans_le (card_le_card hsub)
        rw [hB3c, card_erase_of_mem (hA2F hv), hF9] at hc; unfold degIn; omega
      have hdegB3 : ∀ v ∈ B3, degIn G F v ≤ 6 := fun v hv => by
        have hsub : F.filter (G.Adj v) ∪ A2 ⊆ F.erase v := union_subset
          (fun w hw => mem_erase.mpr ⟨(mem_filter.mp hw).2.ne.symm, (mem_filter.mp hw).1⟩)
          (fun w hw => mem_erase.mpr ⟨fun h => Finset.disjoint_left.mp hAB_disj hw (h ▸ hv), hA2F hw⟩)
        have hdj : Disjoint (F.filter (G.Adj v)) A2 := Finset.disjoint_left.mpr fun w hw1 hw2 => by
          simp only [B3, mem_insert, mem_singleton] at hv
          simp only [A2, mem_insert, mem_singleton] at hw2
          rcases hw2 with rfl | rfl <;> rcases hv with rfl | rfl | rfl
          · exact hno6 ⟨1, by omega⟩ ⟨d + 1, by omega⟩ (Or.inl rfl) (Or.inl rfl) (mem_filter.mp hw1).2.symm
          · exact hno6 ⟨1, by omega⟩ ⟨d + 2, by omega⟩ (Or.inl rfl) (Or.inr (Or.inl rfl)) (mem_filter.mp hw1).2.symm
          · exact hno6 ⟨1, by omega⟩ ⟨d + 3, by omega⟩ (Or.inl rfl) (Or.inr (Or.inr rfl)) (mem_filter.mp hw1).2.symm
          · exact hno6 ⟨2, by omega⟩ ⟨d + 1, by omega⟩ (Or.inr rfl) (Or.inl rfl) (mem_filter.mp hw1).2.symm
          · exact hno6 ⟨2, by omega⟩ ⟨d + 2, by omega⟩ (Or.inr rfl) (Or.inr (Or.inl rfl)) (mem_filter.mp hw1).2.symm
          · exact hno6 ⟨2, by omega⟩ ⟨d + 3, by omega⟩ (Or.inr rfl) (Or.inr (Or.inr rfl)) (mem_filter.mp hw1).2.symm
        have hc := (card_union_of_disjoint hdj).symm.trans_le (card_le_card hsub)
        rw [hA2c, card_erase_of_mem (hB3F hv), hF9] at hc; unfold degIn; omega
      have h2 := two_mul_edgeCountIn_eq_sum_degIn G F
      have hU_sub : A2 ∪ B3 ⊆ F := union_subset hA2F hB3F
      have hsum_le : ∑ v ∈ F, degIn G F v ≤ 60 := by
        have hsp1 := sum_sdiff hU_sub (f := fun v => degIn G F v)
        have hsp2 := sum_union hAB_disj (f := fun v => degIn G F v)
        have s1 : ∑ v ∈ A2, degIn G F v ≤ 10 := by
          calc ∑ v ∈ A2, degIn G F v ≤ ∑ _v ∈ A2, 5 := sum_le_sum hdegA2
            _ = 10 := by rw [sum_const, smul_eq_mul, hA2c]
        have s2 : ∑ v ∈ B3, degIn G F v ≤ 18 := by
          calc ∑ v ∈ B3, degIn G F v ≤ ∑ _v ∈ B3, 6 := sum_le_sum hdegB3
            _ = 18 := by rw [sum_const, smul_eq_mul, hB3c]
        have hrem4 : (F \ (A2 ∪ B3)).card = 4 := by
          have := card_sdiff_add_card_eq_card hU_sub; rw [card_union_of_disjoint hAB_disj, hA2c, hB3c, hF9] at this; omega
        have s3 : ∑ v ∈ F \ (A2 ∪ B3), degIn G F v ≤ 32 := by
          calc ∑ v ∈ F \ (A2 ∪ B3), degIn G F v ≤ ∑ _v ∈ F \ (A2 ∪ B3), 8 :=
                sum_le_sum fun v hv => by have := degIn_le_card_sub_one G F (mem_sdiff.mp hv).1; omega
            _ = 32 := by rw [sum_const, smul_eq_mul, hrem4]
        omega
      omega
    have hcycFwd_add : ∀ (a : Fin 11) (k : ℕ), k < 11 →
        cycFwd 11 a ⟨(a.val + k) % 11, Nat.mod_lt _ (by omega)⟩ = k := fun a k hk => by
      have ha := a.isLt
      by_cases hlt : a.val + k < 11
      · rw [cycFwd_eq_sub_of_le (by dsimp only; rw [Nat.mod_eq_of_lt hlt]; omega)]
        dsimp only; rw [Nat.mod_eq_of_lt hlt]; omega
      · rw [cycFwd_eq_of_gt (by
          dsimp only; rw [show a.val + k = (a.val + k - 11) + 11 by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]; omega)]
        dsimp only; rw [show a.val + k = (a.val + k - 11) + 11 by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]; omega
    have hnon2_inF : ∀ (a : Fin 11) (L : ℕ), 3 ≤ L → L ≤ 4 →
        (∀ x ∈ My, x ≠ a → L ≤ cycFwd 11 a x) →
        ∀ t : ℕ, 1 ≤ t → t < L → C ⟨(a.val + t) % 11, Nat.mod_lt _ (by omega)⟩ ∈ F := by
      intro a L hL3 hL4 hmin t ht1 htL
      by_contra hnf
      let m : Fin 11 := ⟨(a.val + t) % 11, Nat.mod_lt _ (by omega)⟩
      have hm_in : (⟨(m.val + 10) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) ∈ My ∧
          (⟨(m.val + 1) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) ∈ My := by
        rcases (hnotF_iff m).mp hnf with rfl | rfl; exact ⟨hi1m_y, hi1p_y⟩; exact ⟨hi2m_y, hi2p_y⟩
      by_cases ht2 : 2 ≤ t
      · have hprev_eq : (⟨(m.val + 10) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) =
            ⟨(a.val + (t - 1)) % 11, Nat.mod_lt _ (by omega)⟩ := Fin.ext (by
          dsimp only [m]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
            show a.val + t + 10 = a.val + (t - 1) + 11 by omega, Nat.add_mod_right])
        have hprev_in : (⟨(a.val + (t - 1)) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) ∈ My := hprev_eq ▸ hm_in.1
        have hfwd := hcycFwd_add a (t - 1) (by omega)
        have hne : (⟨(a.val + (t - 1)) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) ≠ a := fun h => by
          rw [h, cycFwd_self] at hfwd; omega
        have := hmin _ hprev_in hne; omega
      · have hnext_eq : (⟨(m.val + 1) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) =
            ⟨(a.val + (t + 1)) % 11, Nat.mod_lt _ (by omega)⟩ := Fin.ext (by
          dsimp only [m]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc])
        have hnext_in : (⟨(a.val + (t + 1)) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) ∈ My := hnext_eq ▸ hm_in.2
        have hfwd := hcycFwd_add a (t + 1) (by omega)
        have hne : (⟨(a.val + (t + 1)) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) ≠ a := fun h => by
          rw [h, cycFwd_self] at hfwd; omega
        have := hmin _ hnext_in hne; omega
    have hkill_pair : ∀ (g3 b3 g4 b4 : Fin 11), g3 ∈ My → b3 ∈ My → g4 ∈ My → b4 ∈ My →
        cycFwd 11 g3 b3 = 3 → cycFwd 11 g4 b4 = 4 →
        (∀ x ∈ My, x ≠ g3 → 3 ≤ cycFwd 11 g3 x) →
        (∀ x ∈ My, x ≠ g4 → 4 ≤ cycFwd 11 g4 x) → edgeCountIn G F ≤ 30 := by
      intro g3 b3 g4 b4 hg3 hb3 hg4 hb4 hf3 hf4 hmin3 hmin4
      have hne34 : g3 ≠ g4 := fun h => by
        subst h
        have h1 := hmin4 b3 hb3 (fun hb => by subst hb; rw [cycFwd_self] at hf3; omega)
        omega
      have hb3_eq : (⟨(g3.val + 3) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) = b3 := Fin.ext (by
        dsimp only; have h1 := g3.isLt; have h2 := b3.isLt
        by_cases hle : g3.val ≤ b3.val
        · rw [cycFwd_eq_sub_of_le hle] at hf3; rw [show g3.val + 3 = b3.val by omega, Nat.mod_eq_of_lt h2]
        · rw [cycFwd_eq_of_gt (by omega)] at hf3; rw [show g3.val + 3 = b3.val + 11 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt h2])
      have hb4_eq : (⟨(g4.val + 4) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) = b4 := Fin.ext (by
        dsimp only; have h1 := g4.isLt; have h2 := b4.isLt
        by_cases hle : g4.val ≤ b4.val
        · rw [cycFwd_eq_sub_of_le hle] at hf4; rw [show g4.val + 4 = b4.val by omega, Nat.mod_eq_of_lt h2]
        · rw [cycFwd_eq_of_gt (by omega)] at hf4; rw [show g4.val + 4 = b4.val + 11 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt h2])
      have hlo : 3 ≤ cycFwd 11 g3 g4 := hmin3 g4 hg4 hne34.symm
      have hhi : cycFwd 11 g3 g4 ≤ 7 := by
        have hrev : 4 ≤ cycFwd 11 g4 g3 := hmin4 g3 hg3 hne34
        have hsum : cycFwd 11 g3 g4 + cycFwd 11 g4 g3 = 11 := by
          have h1 := g3.isLt; have h2 := g4.isLt
          by_cases hlt : g3.val < g4.val
          · rw [cycFwd_eq_sub_of_le (by omega), cycFwd_eq_of_gt hlt]; omega
          · have hgt : g4.val < g3.val := by
              have : g3.val ≠ g4.val := fun h => hne34 (Fin.ext h)
              omega
            rw [cycFwd_eq_of_gt hgt, cycFwd_eq_sub_of_le (by omega)]; omega
        omega
      exact hkill_34 g3 g4 (hMy_spec _ hg3).2 (hb3_eq ▸ (hMy_spec _ hb3).2) (hMy_spec _ hg4).2 (hb4_eq ▸ (hMy_spec _ hb4).2)
        hlo hhi (fun t ht1 ht2 => hnon2_inF g3 3 le_rfl (by omega) hmin3 t ht1 (by omega))
        (fun t ht1 ht3 => hnon2_inF g4 4 (by omega) le_rfl hmin4 t ht1 (by omega))
    have hP_in : p0 ∈ My ∧ p1 ∈ My ∧ p2 ∈ My ∧ p3 ∈ My := by simp [My]
    have hp3lt := p3.isLt
    have hmin_p0 : ∀ x ∈ My, x ≠ p0 → p1.val - p0.val ≤ cycFwd 11 p0 x := fun x hx hne => by
      simp only [My, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (hne rfl).elim
      · rw [cycFwd_eq_sub_of_le (by omega)]
      · rw [cycFwd_eq_sub_of_le (by omega)]; omega
      · rw [cycFwd_eq_sub_of_le (by omega)]; omega
    have hmin_p1 : ∀ x ∈ My, x ≠ p1 → p2.val - p1.val ≤ cycFwd 11 p1 x := fun x hx hne => by
      simp only [My, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · rw [cycFwd_eq_of_gt h01]; omega
      · exact (hne rfl).elim
      · rw [cycFwd_eq_sub_of_le (by omega)]
      · rw [cycFwd_eq_sub_of_le (by omega)]; omega
    have hmin_p2 : ∀ x ∈ My, x ≠ p2 → p3.val - p2.val ≤ cycFwd 11 p2 x := fun x hx hne => by
      simp only [My, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · rw [cycFwd_eq_of_gt (by omega)]; omega
      · rw [cycFwd_eq_of_gt h12]; omega
      · exact (hne rfl).elim
      · rw [cycFwd_eq_sub_of_le (by omega)]
    have hmin_p3 : ∀ x ∈ My, x ≠ p3 → p0.val + 11 - p3.val ≤ cycFwd 11 p3 x := fun x hx hne => by
      simp only [My, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · rw [cycFwd_eq_of_gt (by omega)]
      · rw [cycFwd_eq_of_gt (by omega)]; omega
      · rw [cycFwd_eq_of_gt h23]; omega
      · exact (hne rfl).elim
    have hf01 : cycFwd 11 p0 p1 = p1.val - p0.val := cycFwd_eq_sub_of_le (by omega)
    have hf12 : cycFwd 11 p1 p2 = p2.val - p1.val := cycFwd_eq_sub_of_le (by omega)
    have hf23 : cycFwd 11 p2 p3 = p3.val - p2.val := cycFwd_eq_sub_of_le (by omega)
    have hf30 : cycFwd 11 p3 p0 = p0.val + 11 - p3.val := cycFwd_eq_of_gt (by omega)
    rcases h34_cases with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
        ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hkill_pair p0 p1 p1 p2 hP_in.1 hP_in.2.1 hP_in.2.1 hP_in.2.2.1 (hf01.trans h1) (hf12.trans h2) (h1 ▸ hmin_p0) (h2 ▸ hmin_p1)
    · exact hkill_pair p1 p2 p0 p1 hP_in.2.1 hP_in.2.2.1 hP_in.1 hP_in.2.1 (hf12.trans h2) (hf01.trans h1) (h2 ▸ hmin_p1) (h1 ▸ hmin_p0)
    · exact hkill_pair p0 p1 p2 p3 hP_in.1 hP_in.2.1 hP_in.2.2.1 hP_in.2.2.2 (hf01.trans h1) (hf23.trans h2) (h1 ▸ hmin_p0) (h2 ▸ hmin_p2)
    · exact hkill_pair p2 p3 p0 p1 hP_in.2.2.1 hP_in.2.2.2 hP_in.1 hP_in.2.1 (hf23.trans h2) (hf01.trans h1) (h2 ▸ hmin_p2) (h1 ▸ hmin_p0)
    · exact hkill_pair p0 p1 p3 p0 hP_in.1 hP_in.2.1 hP_in.2.2.2 hP_in.1 (hf01.trans h1) (hf30.trans h2) (h1 ▸ hmin_p0) (h2 ▸ hmin_p3)
    · exact hkill_pair p3 p0 p0 p1 hP_in.2.2.2 hP_in.1 hP_in.1 hP_in.2.1 (hf30.trans h2) (hf01.trans h1) (h2 ▸ hmin_p3) (h1 ▸ hmin_p0)
    · exact hkill_pair p1 p2 p2 p3 hP_in.2.1 hP_in.2.2.1 hP_in.2.2.1 hP_in.2.2.2 (hf12.trans h1) (hf23.trans h2) (h1 ▸ hmin_p1) (h2 ▸ hmin_p2)
    · exact hkill_pair p2 p3 p1 p2 hP_in.2.2.1 hP_in.2.2.2 hP_in.2.1 hP_in.2.2.1 (hf23.trans h2) (hf12.trans h1) (h2 ▸ hmin_p2) (h1 ▸ hmin_p1)
    · exact hkill_pair p1 p2 p3 p0 hP_in.2.1 hP_in.2.2.1 hP_in.2.2.2 hP_in.1 (hf12.trans h1) (hf30.trans h2) (h1 ▸ hmin_p1) (h2 ▸ hmin_p3)
    · exact hkill_pair p3 p0 p1 p2 hP_in.2.2.2 hP_in.1 hP_in.2.1 hP_in.2.2.1 (hf30.trans h2) (hf12.trans h1) (h2 ▸ hmin_p3) (h1 ▸ hmin_p1)
    · exact hkill_pair p2 p3 p3 p0 hP_in.2.2.1 hP_in.2.2.2 hP_in.2.2.2 hP_in.1 (hf23.trans h1) (hf30.trans h2) (h1 ▸ hmin_p2) (h2 ▸ hmin_p3)
    · exact hkill_pair p3 p0 p2 p3 hP_in.2.2.2 hP_in.1 hP_in.2.2.1 hP_in.2.2.2 (hf30.trans h2) (hf23.trans h1) (h2 ▸ hmin_p3) (h1 ▸ hmin_p2)
  -- Part 3: every other exterior `w` with `degIn G F w = 4` has `F.filter (G.Adj w) = F.filter (G.Adj y)`.
  refine ⟨hEF30, hPart2, ?_⟩
  intro w hwS hwy hwNC hwdeg4
  obtain ⟨q0, q1, q2, q3, hq01, hq12, hq23, hMw_eq, hi1m_w, hi1p_w, hi2m_w, hi2p_w, _⟩ :=
    f9_two_2gaps hinj hCmem hCadj hFinC hF9 hFdeg hmax hno_omit hi12 hCi1_nf hCi2_nf hwS hwNC hwdeg4
  let Mw : Finset (Fin 11) := {q0, q1, q2, q3}
  have hFy_eq : F.filter (G.Adj y) = My.image C := by
    ext v; simp only [My, ← hMy_eq, mem_filter, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨hvF, hadj⟩; obtain ⟨i, _, rfl⟩ := mem_image.mp (hFinC hvF); exact ⟨i, ⟨hvF, hadj⟩, rfl⟩
    · rintro ⟨i, ⟨hiF, hadj⟩, rfl⟩; exact ⟨hiF, hadj⟩
  have hFw_eq : F.filter (G.Adj w) = Mw.image C := by
    ext v; simp only [Mw, ← hMw_eq, mem_filter, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨hvF, hadj⟩; obtain ⟨i, _, rfl⟩ := mem_image.mp (hFinC hvF); exact ⟨i, ⟨hvF, hadj⟩, rfl⟩
    · rintro ⟨i, ⟨hiF, hadj⟩, rfl⟩; exact ⟨hiF, hadj⟩
  rw [hFy_eq, hFw_eq]
  suffices hMeq : Mw = My by rw [hMeq]
  let i1m : Fin 11 := ⟨(i1.val + 10) % 11, Nat.mod_lt _ (by omega)⟩
  let i1p : Fin 11 := ⟨(i1.val + 1) % 11, Nat.mod_lt _ (by omega)⟩
  let i2m : Fin 11 := ⟨(i2.val + 10) % 11, Nat.mod_lt _ (by omega)⟩
  let i2p : Fin 11 := ⟨(i2.val + 1) % 11, Nat.mod_lt _ (by omega)⟩
  have hMy_card : My.card = 4 := by
    have : degIn G F y = My.card := by unfold degIn; rw [hFy_eq, card_image_of_injective _ hinj]
    omega
  have hMw_card : Mw.card = 4 := by
    have : degIn G F w = Mw.card := by unfold degIn; rw [hFw_eq, card_image_of_injective _ hinj]
    omega
  have hE4_sub_y : ({i1m, i1p, i2m, i2p} : Finset (Fin 11)) ⊆ My := by
    intro x hx; simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl; exact hi1m_y; exact hi1p_y; exact hi2m_y; exact hi2p_y
  have hE4_sub_w : ({i1m, i1p, i2m, i2p} : Finset (Fin 11)) ⊆ Mw := by
    intro x hx; simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl; exact hi1m_w; exact hi1p_w; exact hi2m_w; exact hi2p_w
  -- Helper: if `i_a` and `i_b` are at forward distance 2 (`(i_a + 2) % 11 = i_b`), then `Mw = My` via explicit 12-cycle!
  have hadj2_agree : ∀ (ja jb : Fin 11), C ja ∉ F → C jb ∉ F →
      (ja.val + 2) % 11 = jb.val → Mw = My := by
    intro ja jb hja_nf hjb_nf hjb_eq
    have hjab : ja ≠ jb := fun h => by
      have hv := congrArg Fin.val h; rw [← hv] at hjb_eq; have := ja.isLt
      by_cases hlt : ja.val + 2 < 11
      · rw [Nat.mod_eq_of_lt hlt] at hjb_eq; omega
      · rw [show ja.val + 2 = (ja.val + 2 - 11) + 11 by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)] at hjb_eq; omega
    let g : ℕ := (ja.val + 3) % 11
    obtain ⟨hinj', hmem', hadj'⟩ := HasCycleIn.rotate (by omega) hinj hCmem hCadj g
    let C' : Fin 11 → V := fun k => C ⟨(k.val + g) % 11, Nat.mod_lt _ (by omega)⟩
    have hshift : ∀ t : ℕ, (t + g) % 11 = (ja.val + (t + 3)) % 11 := fun t => by
      dsimp only [g]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1; omega
    have hC'8_eq : (⟨(8 + g) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) = ja := Fin.ext (by
      dsimp only; rw [hshift 8, Nat.add_mod_right, Nat.mod_eq_of_lt ja.isLt])
    have hC'10_eq : (⟨(10 + g) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) = jb := Fin.ext (by
      dsimp only; rw [hshift 10, show ja.val + (10 + 3) = (ja.val + 2) + 11 by omega, Nat.add_mod_right, hjb_eq])
    have hC'0_eq : (⟨(0 + g) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) =
        ⟨(jb.val + 1) % 11, Nat.mod_lt _ (by omega)⟩ := Fin.ext (by
      dsimp only; rw [hshift 0, ← hjb_eq]; omega)
    have hC'7_eq : (⟨(7 + g) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) =
        ⟨(ja.val + 10) % 11, Nat.mod_lt _ (by omega)⟩ := Fin.ext (by
      dsimp only; rw [hshift 7])
    have hC'9_eq : (⟨(9 + g) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) =
        ⟨(ja.val + 1) % 11, Nat.mod_lt _ (by omega)⟩ := Fin.ext (by
      dsimp only; rw [hshift 9, show ja.val + (9 + 3) = (ja.val + 1) + 11 by omega, Nat.add_mod_right])
    have hC'otherF : ∀ k : Fin 11, k.val ≠ 8 → k.val ≠ 10 → C' k ∈ F := fun k hk8 hk10 => by
      by_contra hnf
      have hne_ja : (⟨(k.val + g) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) ≠ ja := fun h => by
        have hv := congrArg Fin.val (hinj' (show C' k = C' ⟨8, by omega⟩ by dsimp only [C']; rw [h, hC'8_eq]))
        dsimp only at hv; exact hk8 hv
      have hne_jb : (⟨(k.val + g) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) ≠ jb := fun h => by
        have hv := congrArg Fin.val (hinj' (show C' k = C' ⟨10, by omega⟩ by dsimp only [C']; rw [h, hC'10_eq]))
        dsimp only at hv; exact hk10 hv
      rcases (hnotF_iff _).mp hnf with h | h <;> rcases (hnotF_iff ja).mp hja_nf with ha | ha <;>
        rcases (hnotF_iff jb).mp hjb_nf with hb | hb
      · exact hne_ja (h.trans ha.symm)
      · exact hne_ja (h.trans ha.symm)
      · exact hne_jb (h.trans hb.symm)
      · exact hjab (ha.trans hb.symm)
      · exact hjab (ha.trans hb.symm)
      · exact hne_jb (h.trans hb.symm)
      · exact hne_ja (h.trans ha.symm)
      · exact hne_ja (h.trans ha.symm)
    -- Every `z ∈ {y, w}` sees `C' 0, C' 7, C' 9` and its 4th port in `C'` lies in `{3, 4}`!
    have h4th_port : ∀ (z : V) (Mz : Finset (Fin 11)), z ∈ S → (∀ r : Fin 11, z ≠ C r) →
        Mz.card = 4 → (univ.filter fun i : Fin 11 => C i ∈ F ∧ G.Adj z (C i)) = Mz →
        i1m ∈ Mz → i1p ∈ Mz → i2m ∈ Mz → i2p ∈ Mz →
        G.Adj z (C' ⟨0, by omega⟩) ∧ G.Adj z (C' ⟨7, by omega⟩) ∧ G.Adj z (C' ⟨9, by omega⟩) ∧
        (∃ q : Fin 11, (q.val = 3 ∨ q.val = 4) ∧
          (univ.filter fun k : Fin 11 => C' k ∈ F ∧ G.Adj z (C' k)) = {⟨0, by omega⟩, q, ⟨7, by omega⟩, ⟨9, by omega⟩}) := by
      intro z Mz hzS hzNC hMz4 hMz_eq hm1 hp1 hm2 hp2
      have hja_in : (⟨(ja.val + 10) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) ∈ Mz ∧
          (⟨(ja.val + 1) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) ∈ Mz := by
        rcases (hnotF_iff ja).mp hja_nf with rfl | rfl; exact ⟨hm1, hp1⟩; exact ⟨hm2, hp2⟩
      have hjb_in : (⟨(jb.val + 1) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) ∈ Mz := by
        rcases (hnotF_iff jb).mp hjb_nf with rfl | rfl; exact hp1; exact hp2
      have hMz_adj : ∀ i ∈ Mz, C i ∈ F ∧ G.Adj z (C i) := fun i hi => (mem_filter.mp (show i ∈ univ.filter (fun i : Fin 11 => C i ∈ F ∧ G.Adj z (C i)) by rw [hMz_eq]; exact hi)).2
      have hz0 : C' ⟨0, by omega⟩ ∈ F ∧ G.Adj z (C' ⟨0, by omega⟩) := by
        simpa only [C', hC'0_eq] using hMz_adj _ hjb_in
      have hz7 : C' ⟨7, by omega⟩ ∈ F ∧ G.Adj z (C' ⟨7, by omega⟩) := by
        simpa only [C', hC'7_eq] using hMz_adj _ hja_in.1
      have hz9 : C' ⟨9, by omega⟩ ∈ F ∧ G.Adj z (C' ⟨9, by omega⟩) := by
        simpa only [C', hC'9_eq] using hMz_adj _ hja_in.2
      let M' : Finset (Fin 11) := univ.filter fun k => C' k ∈ F ∧ G.Adj z (C' k)
      have hM'img : M'.image C' = Mz.image C := by
        rw [← hMz_eq]; exact rot_filter_image C g (fun v => v ∈ F ∧ G.Adj z v)
      have hM'4 : M'.card = 4 := by
        have := congrArg Finset.card hM'img
        rw [card_image_of_injective _ hinj', card_image_of_injective _ hinj] at this; omega
      obtain ⟨r0, r1, r2, r3, hr01, hr12, hr23, hM'eq, hrg01, hrg12, hrg23, hrg30, hrm0, hrm1, hrm2, hrm3⟩ :=
        four_ports_on_cycle_gaps (by omega) hinj' hmem' hadj' hmax hno_omit hzS (fun r => hzNC _) hM'4
          (fun k hk => (mem_filter.mp hk).2)
      have h0in : (⟨0, by omega⟩ : Fin 11) ∈ M' := mem_filter.mpr ⟨mem_univ _, hz0⟩
      have h7in : (⟨7, by omega⟩ : Fin 11) ∈ M' := mem_filter.mpr ⟨mem_univ _, hz7⟩
      have h9in : (⟨9, by omega⟩ : Fin 11) ∈ M' := mem_filter.mpr ⟨mem_univ _, hz9⟩
      rw [hM'eq] at h0in h7in h9in
      have hr0_0 : r0.val = 0 := by
        simp only [mem_insert, mem_singleton] at h0in
        rcases h0in with h | h | h | h
        · exact (congrArg Fin.val h).symm
        · have := congrArg Fin.val h; dsimp only at this; omega
        · have := congrArg Fin.val h; dsimp only at this; omega
        · have := congrArg Fin.val h; dsimp only at this; omega
      have hr3lt := r3.isLt
      have hr3_9 : r3.val = 9 := by
        simp only [mem_insert, mem_singleton] at h9in
        rcases h9in with h | h | h | h
        · have := congrArg Fin.val h; dsimp only at this; omega
        · have := congrArg Fin.val h; dsimp only at this; omega
        · have := congrArg Fin.val h; dsimp only at this; omega
        · exact (congrArg Fin.val h).symm
      have hr2_7 : r2.val = 7 := by
        simp only [mem_insert, mem_singleton] at h7in
        rcases h7in with h | h | h | h
        · have := congrArg Fin.val h; dsimp only at this; omega
        · have := congrArg Fin.val h; dsimp only at this; omega
        · exact (congrArg Fin.val h).symm
        · have := congrArg Fin.val h; dsimp only at this; omega
      have hr1_ne2 : r1.val ≠ 2 := fun h => hrm0 (by omega) (hC'otherF _ (by dsimp only; omega) (by dsimp only; omega))
      have hr1_ne5 : r1.val ≠ 5 := fun h => hrm1 (by omega) (hC'otherF _ (by dsimp only; omega) (by dsimp only; omega))
      have hr1_34 : r1.val = 3 ∨ r1.val = 4 := by omega
      have h0eq : r0 = ⟨0, by omega⟩ := Fin.ext hr0_0
      have h7eq : r2 = ⟨7, by omega⟩ := Fin.ext hr2_7
      have h9eq : r3 = ⟨9, by omega⟩ := Fin.ext hr3_9
      exact ⟨hz0.2, hz7.2, hz9.2, r1, hr1_34, by rw [← h0eq, ← h7eq, ← h9eq]; exact hM'eq⟩
    obtain ⟨hy0', hy7', hy9', qy, hqy34, hMy'_eq⟩ :=
      h4th_port y My hyS hyNC hMy_card hMy_eq hi1m_y hi1p_y hi2m_y hi2p_y
    obtain ⟨hw0', hw7', hw9', qw, hqw34, hMw'_eq⟩ :=
      h4th_port w Mw hwS hwNC hMw_card hMw_eq hi1m_w hi1p_w hi2m_w hi2p_w
    by_cases hqq : qy = qw
    · have himg_eq : Mw.image C = My.image C := by
        have hM'w : (univ.filter fun k : Fin 11 => C' k ∈ F ∧ G.Adj w (C' k)).image C' = Mw.image C := by
          dsimp only [Mw]; rw [← hMw_eq]; exact rot_filter_image C g (fun v => v ∈ F ∧ G.Adj w v)
        have hM'y : (univ.filter fun k : Fin 11 => C' k ∈ F ∧ G.Adj y (C' k)).image C' = My.image C := by
          dsimp only [My]; rw [← hMy_eq]; exact rot_filter_image C g (fun v => v ∈ F ∧ G.Adj y v)
        rw [← hM'w, ← hM'y, hMw'_eq, hMy'_eq, hqq]
      ext i; constructor <;> intro hi
      · have : C i ∈ My.image C := himg_eq ▸ mem_image_of_mem C hi
        obtain ⟨j, hj, hEq⟩ := mem_image.mp this; exact (hinj hEq) ▸ hj
      · have : C i ∈ Mw.image C := himg_eq.symm ▸ mem_image_of_mem C hi
        obtain ⟨j, hj, hEq⟩ := mem_image.mp this; exact (hinj hEq) ▸ hj
    · -- `qy ≠ qw`, so one sees `C' 3` and the other sees `C' 4` -> explicit 12-cycle!
      exfalso
      have hmake12 : ∀ (y3 y4 : V), y3 ∈ S → y4 ∈ S → y3 ≠ y4 →
          (∀ r : Fin 11, y3 ≠ C' r) → (∀ r : Fin 11, y4 ≠ C' r) →
          G.Adj y3 (C' ⟨3, by omega⟩) → G.Adj y3 (C' ⟨9, by omega⟩) →
          G.Adj y4 (C' ⟨4, by omega⟩) → G.Adj y4 (C' ⟨0, by omega⟩) → False := by
        intro y3 y4 hy3S hy4S hy34 hy3NC hy4NC h33 h39 h44 h40
        let L12 : List V := [C' (0 : Fin 11), C' (1 : Fin 11), C' (2 : Fin 11), C' (3 : Fin 11), y3,
          C' (9 : Fin 11), C' (8 : Fin 11), C' (7 : Fin 11), C' (6 : Fin 11), C' (5 : Fin 11), C' (4 : Fin 11), y4]
        have hL12_len : L12.length = 12 := rfl
        have hL12_nd : L12.Nodup := by
          have hC'eq : ∀ a b : Fin 11, (C' a = C' b) ↔ a = b := fun a b => hinj'.eq_iff
          have hy3r : ∀ k : Fin 11, ¬ (C' k = y3) := fun k h => hy3NC k h.symm
          have hy4r : ∀ k : Fin 11, ¬ (C' k = y4) := fun k h => hy4NC k h.symm
          have hy3l : ∀ k : Fin 11, ¬ (y3 = C' k) := hy3NC
          have h34 : ¬ (y3 = y4) := hy34
          dsimp only [L12]
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
            hC'eq, hy3l, hy3r, hy4r, h34, not_false_eq_true, and_true, List.nodup_nil]
          simp
        let f12 : Fin 12 → V := fun i => L12[i.val]'(by rw [hL12_len]; exact i.isLt)
        have hinj12 : Function.Injective f12 := fun a b hEq =>
          Fin.ext (congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hL12_nd) hEq))
        have hmem12 : ∀ i : Fin 12, f12 i ∈ S := fun i => by
          fin_cases i <;> dsimp only [f12, L12] <;> first | exact hmem' _ | exact hy3S | exact hy4S
        have hadj12 : ∀ i : Fin 12, G.Adj (f12 i) (f12 ⟨(i.val + 1) % 12, Nat.mod_lt _ (by omega)⟩) := fun i => by
          fin_cases i <;> dsimp only [f12, L12]
          · exact hadj' (0 : Fin 11)
          · exact hadj' (1 : Fin 11)
          · exact hadj' (2 : Fin 11)
          · exact h33.symm
          · exact h39
          · exact (hadj' (8 : Fin 11)).symm
          · exact (hadj' (7 : Fin 11)).symm
          · exact (hadj' (6 : Fin 11)).symm
          · exact (hadj' (5 : Fin 11)).symm
          · exact (hadj' (4 : Fin 11)).symm
          · exact h44.symm
          · exact h40
        exact hmax 12 (by omega) ⟨f12, hinj12, hmem12, hadj12⟩
      have hyq_adj : G.Adj y (C' qy) := (mem_filter.mp (show qy ∈ univ.filter (fun k : Fin 11 => C' k ∈ F ∧ G.Adj y (C' k)) by rw [hMy'_eq]; simp)).2.2
      have hwq_adj : G.Adj w (C' qw) := (mem_filter.mp (show qw ∈ univ.filter (fun k : Fin 11 => C' k ∈ F ∧ G.Adj w (C' k)) by rw [hMw'_eq]; simp)).2.2
      rcases hqy34 with hqy3 | hqy4 <;> rcases hqw34 with hqw3 | hqw4
      · exact hqq (Fin.ext (hqy3.trans hqw3.symm))
      · exact hmake12 y w hyS hwS hwy.symm (fun r => hyNC _) (fun r => hwNC _)
          (by convert hyq_adj using 2 <;> exact Fin.ext hqy3.symm) hy9'
          (by convert hwq_adj using 2 <;> exact Fin.ext hqw4.symm) hw0'
      · exact hmake12 w y hwS hyS hwy (fun r => hwNC _) (fun r => hyNC _)
          (by convert hwq_adj using 2 <;> exact Fin.ext hqw3.symm) hw9'
          (by convert hyq_adj using 2 <;> exact Fin.ext hqy4.symm) hy0'
      · exact hqq (Fin.ext (hqy4.trans hqw4.symm))
  -- Now compare `E4 = {i1m, i1p, i2m, i2p}`: either all 4 are distinct (so `Mw = E4 = My`) or `i1, i2` are at distance 2!
  by_cases hc1 : i1p = i2m
  · have h2 : (i1.val + 2) % 11 = i2.val := by
      have hv := congrArg Fin.val hc1; dsimp only [i1p, i2m] at hv
      have h1 := i1.isLt; have h2' := i2.isLt; omega
    exact hadj2_agree i1 i2 hCi1_nf hCi2_nf h2
  by_cases hc2 : i2p = i1m
  · have h2 : (i2.val + 2) % 11 = i1.val := by
      have hv := congrArg Fin.val hc2; dsimp only [i2p, i1m] at hv
      have h1 := i1.isLt; have h2' := i2.isLt; omega
    exact hadj2_agree i2 i1 hCi2_nf hCi1_nf h2
  have h1mp : i1m ≠ i1p := fun h => by
    have hv := congrArg Fin.val h; dsimp only [i1m, i1p] at hv; have := i1.isLt; omega
  have h1m2m : i1m ≠ i2m := fun h => by
    have hv := congrArg Fin.val h; dsimp only [i1m, i2m] at hv; have := i1.isLt; have := i2.isLt
    exact hi12 (Fin.ext (by omega))
  have h1p2p : i1p ≠ i2p := fun h => by
    have hv := congrArg Fin.val h; dsimp only [i1p, i2p] at hv; have := i1.isLt; have := i2.isLt
    exact hi12 (Fin.ext (by omega))
  have h2mp : i2m ≠ i2p := fun h => by
    have hv := congrArg Fin.val h; dsimp only [i2m, i2p] at hv; have := i2.isLt; omega
  have hE4_card : ({i1m, i1p, i2m, i2p} : Finset (Fin 11)).card = 4 := by
    rw [card_insert_of_notMem (by simp [h1mp, h1m2m, Ne.symm hc2]),
      card_insert_of_notMem (by simp [hc1, h1p2p]), card_pair h2mp]
  have hMy_E4 : ({i1m, i1p, i2m, i2p} : Finset (Fin 11)) = My :=
    eq_of_subset_of_card_le hE4_sub_y (by omega)
  have hMw_E4 : ({i1m, i1p, i2m, i2p} : Finset (Fin 11)) = Mw :=
    eq_of_subset_of_card_le hE4_sub_w (by omega)
  exact hMw_E4.symm.trans hMy_E4

/-- Paper §8.6 (`f = 9`): 9-vertex core `F` with `degIn G F >= 5`, `edgeCountIn G F <= 31`,
    `IsDegDeletion G S F 4`, and longest cycle `C` containing `F` with no `c`-cycle omitting
    any vertex of `F` yields `RootedOutcome16 G S r`. -/
lemma rooted_case_f9 [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S F : Finset V} (hS : S.card = 16) (h2c : IsTwoConnectedOn G S)
    (hE : 56 ≤ edgeCountIn G S) (hnoLong : ∀ L, 12 ≤ L → ¬ HasCycleIn G S L)
    (hFS : F ⊆ S) (hF9 : F.card = 9) (hFdeg : ∀ v ∈ F, 5 ≤ degIn G F v)
    (hEF_le : edgeCountIn G F ≤ 31)
    (hdel : IsDegDeletion G S F 4)
    {c : ℕ} {C : Fin c → V} (hc : 3 ≤ c) (hinj : Function.Injective C)
    (hCmem : ∀ i, C i ∈ S)
    (hCadj : ∀ i : Fin c, G.Adj (C i) (C ⟨(i.val + 1) % c, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩))
    (hmax : ∀ L, c < L → ¬ HasCycleIn G S L)
    (hFinC : F ⊆ univ.image C)
    (hno_omit : ∀ m ∈ F, ∀ L, c ≤ L → ¬ HasCycleIn G (S.erase m) L)
    (r : V) (hr : r ∈ S) :
    RootedOutcome16 G S r := by
  let W : Finset V := S \ F
  have hW_disj : Disjoint F W := disjoint_sdiff
  have hFW_eq : F ∪ W = S := union_sdiff_of_subset hFS
  have hW7 : W.card = 7 := by show (S \ F).card = 7; have := card_sdiff_add_card_eq_card hFS; omega
  have hEdge_split : edgeCountIn G S = edgeCountIn G F + edgeCountIn G W + crossEdges G F W := by
    have := edgeCountIn_union_disjoint G hW_disj; rw [hFW_eq] at this; omega
  have hc_le11 : c ≤ 11 := by by_contra h; exact hnoLong c (by omega) ⟨C, hinj, hCmem, hCadj⟩
  have h9_le_c : 9 ≤ c := by
    have := card_le_card hFinC; rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin] at this; omega
  have hW_deg4 : ∀ w ∈ W, degIn G F w ≤ 4 := fun w hw => hdel.degIn_base_le hw
  -- Every two distinct vertices in `F` have a spanning path of length 8 in `F`!
  have hspanF : ∀ p ∈ F, ∀ q ∈ F, p ≠ q → HasPathIn G F 8 p q := fun p hp q hq hpq => by
    have h := spanning_path_of_min_deg_gt_half (G := G) (F := F) (by omega) (fun v hv => by have := hFdeg v hv; omega) hp hq hpq
    rw [hF9] at h; exact h
  -- Helper: combine an ear `p - P - q` (`P ⊆ W`, `P ≠ []`) with a spanning path `q -> p` in `F`
  -- to obtain a cycle of length `9 + P.length` in `S` whose vertices are `F ∪ P`!
  have hcombine_ear : ∀ (p q : V), p ∈ F → q ∈ F → p ≠ q →
      ∀ (P : List V), IsSimplePath G P → (∀ x ∈ P, x ∈ W) → ∀ (hPne : P ≠ []),
        G.Adj p (P.head hPne) → G.Adj (P.getLast hPne) q →
        ∃ (C0 : Fin (9 + P.length) → V),
          Function.Injective C0 ∧ (∀ i, C0 i ∈ S) ∧
          (∀ i : Fin (9 + P.length), G.Adj (C0 i) (C0 ⟨(i.val + 1) % (9 + P.length), Nat.mod_lt _ (by omega)⟩)) ∧
          (∀ i : Fin (9 + P.length), i.val < 9 → C0 i ∈ F) ∧
          (∀ i : Fin (9 + P.length), 9 ≤ i.val → C0 i ∈ P) ∧
          F ⊆ univ.image C0 := by
    intro p q hp hq hpq P hPsp hPW hPne hpP hqP
    obtain ⟨f, hfinj, hfmem, hf0, hflast, hfadj⟩ := hspanF q hq p hp hpq.symm
    have hPlen : 1 ≤ P.length := List.length_pos_iff_ne_nil.mpr hPne
    let C0 : Fin (9 + P.length) → V := fun i =>
      if h : i.val < 9 then f ⟨i.val, h⟩ else P[i.val - 9]'(by omega)
    have hC0_inj : Function.Injective C0 := fun i j hEq => by
      have hi' := i.isLt; have hj' := j.isLt
      dsimp only [C0] at hEq
      by_cases hi : i.val < 9 <;> by_cases hj : j.val < 9
      · rw [dite_eq_left hi, dite_eq_left hj] at hEq
        have h' := hfinj hEq; simp only [Fin.mk.injEq] at h'; exact Fin.ext h'
      · rw [dite_eq_left hi, dite_eq_right hj] at hEq
        exact ((mem_sdiff.mp (hPW _ (List.getElem_mem _))).2 (hEq ▸ hfmem _)).elim
      · rw [dite_eq_right hi, dite_eq_left hj] at hEq
        exact ((mem_sdiff.mp (hPW _ (List.getElem_mem _))).2 (hEq.symm ▸ hfmem _)).elim
      · rw [dite_eq_right hi, dite_eq_right hj] at hEq
        have hsub := hPsp.1.getElem_inj_iff.mp hEq
        exact Fin.ext (by omega)
    have hC0_mem : ∀ i, C0 i ∈ S := fun i => by
      dsimp only [C0]; split_ifs with hi
      · exact hFS (hfmem _)
      · exact (mem_sdiff.mp (hPW _ (List.getElem_mem _))).1
    have hC0_adj : ∀ i : Fin (9 + P.length),
        G.Adj (C0 i) (C0 ⟨(i.val + 1) % (9 + P.length), Nat.mod_lt _ (by omega)⟩) := fun i => by
      have hi := i.isLt
      by_cases hlt8 : i.val < 8
      · have hm : (i.val + 1) % (9 + P.length) = i.val + 1 := Nat.mod_eq_of_lt (by omega)
        have e1 : C0 i = f ⟨i.val, by omega⟩ := by dsimp only [C0]; rw [dite_eq_left (by omega)]
        have e2 : C0 ⟨(i.val + 1) % (9 + P.length), Nat.mod_lt _ (by omega)⟩ = f ⟨i.val + 1, by omega⟩ := by
          dsimp only [C0]; rw [dite_eq_left (by rw [hm]; omega)]; exact fin_fun_congr f _ _ hm
        rw [e1, e2]; exact hfadj ⟨i.val, hlt8⟩
      · by_cases heq8 : i.val = 8
        · have hm : (i.val + 1) % (9 + P.length) = i.val + 1 := Nat.mod_eq_of_lt (by omega)
          have e1 : C0 i = p := by
            dsimp only [C0]; rw [dite_eq_left (by omega), ← hflast]; exact fin_fun_congr f _ _ heq8
          have e2 : C0 ⟨(i.val + 1) % (9 + P.length), Nat.mod_lt _ (by omega)⟩ = P.head hPne := by
            dsimp only [C0]; rw [dite_eq_right (by rw [hm]; omega), List.head_eq_getElem hPne]
            congr 1; rw [hm]; omega
          rw [e1, e2]; exact hpP
        · by_cases hlast : i.val + 1 = 9 + P.length
          · have hm : (i.val + 1) % (9 + P.length) = 0 := by rw [hlast, Nat.mod_self]
            have e1 : C0 i = P.getLast hPne := by
              dsimp only [C0]; rw [dite_eq_right (by omega), List.getLast_eq_getElem hPne]
              congr 1; omega
            have e2 : C0 ⟨(i.val + 1) % (9 + P.length), Nat.mod_lt _ (by omega)⟩ = q := by
              dsimp only [C0]; rw [dite_eq_left (by rw [hm]; omega), ← hf0]; exact fin_fun_congr f _ _ hm
            rw [e1, e2]; exact hqP
          · have hm : (i.val + 1) % (9 + P.length) = i.val + 1 := Nat.mod_eq_of_lt (by omega)
            have e1 : C0 i = P[i.val - 9]'(by omega) := by dsimp only [C0]; rw [dite_eq_right (by omega)]
            have e2 : C0 ⟨(i.val + 1) % (9 + P.length), Nat.mod_lt _ (by omega)⟩ = P[i.val - 9 + 1]'(by omega) := by
              dsimp only [C0]; rw [dite_eq_right (by rw [hm]; omega)]; congr 1; rw [hm]; omega
            rw [e1, e2]; exact List.isChain_iff_getElem.mp hPsp.2 (i.val - 9) (by omega)
    have hF_img : F ⊆ univ.image C0 := by
      have himg_f : univ.image f = F := eq_of_subset_of_card_le
        (fun v hv => by obtain ⟨k, _, rfl⟩ := mem_image.mp hv; exact hfmem k)
        (by rw [card_image_of_injective _ hfinj, card_univ, Fintype.card_fin, hF9])
      intro v hv; rw [← himg_f] at hv; obtain ⟨k, _, rfl⟩ := mem_image.mp hv
      have hk := k.isLt
      refine mem_image.mpr ⟨⟨k.val, by omega⟩, mem_univ _, ?_⟩
      dsimp only [C0]; rw [dite_eq_left k.isLt]
    exact ⟨C0, hC0_inj, hC0_mem, hC0_adj,
      fun i hi => by dsimp only [C0]; rw [dite_eq_left hi]; exact hfmem _,
      fun i hi => by have hi' := i.isLt; dsimp only [C0]; rw [dite_eq_right (by omega)]; exact List.getElem_mem _, hF_img⟩
  -- No ear off `F` has >= 3 internal vertices in `W` (else cycle of length `9 + P.length >= 12`).
  have hno_3ear : ∀ (J : Finset V), J ∈ componentsIn G W →
      ∀ L : List V, IsSimplePath G L → (∀ x ∈ L, x ∈ J) → 3 ≤ L.length →
      ∀ hLne : L ≠ [], ∀ w1 ∈ F, ∀ w2 ∈ F,
        G.Adj w1 (L.head hLne) → G.Adj (L.getLast hLne) w2 → w1 = w2 := by
    intro J hJ L hLsp hLJ hL3 hLne w1 hw1 w2 hw2 h1 h2
    by_contra hw12
    have hJW : J ⊆ W := componentsIn_subset hJ
    obtain ⟨C0, hinj0, hmem0, hadj0, _, _, _⟩ := hcombine_ear w1 w2 hw1 hw2 hw12 L hLsp (fun x hx => hJW (hLJ x hx)) hLne h1 h2
    exact hnoLong (9 + L.length) (by omega) ⟨C0, hinj0, hmem0, hadj0⟩
  -- Step A: `W` is independent (`edgeCountIn G W = 0`)!
  have hW_indep : edgeCountIn G W = 0 := by
    by_contra hEW_ne
    -- Every nontrivial component `J0` of `W` forces `degIn G F w <= 3` for ALL `w ∈ W \ J0`!
    have hdeg3_outside : ∀ (J0 : Finset V), J0 ∈ componentsIn G W → 2 ≤ J0.card →
        ∀ w ∈ W, w ∉ J0 → degIn G F w ≤ 3 := by
      intro J0 hJ0 hJ02 w hwW hwNJ0
      obtain ⟨p, q, hpF, hqF, hpq, P, hPsp, hPJ0, hP2, hPne, hpP, hqP⟩ :=
        exists_interior_ear_of_nonsingleton_comp h2c hFS (by omega) hJ0 hJ02
      have hJ0W : J0 ⊆ W := componentsIn_subset hJ0
      have hPlen2 : P.length = 2 := by
        by_contra hne
        have h3 : 3 ≤ P.length := by omega
        exact hpq (hno_3ear J0 hJ0 P hPsp hPJ0 h3 hPne p hpF q hqF hpP hqP)
      obtain ⟨C0, hinj0, hmem0, hadj0, hC0F, hC0P, hFinC0⟩ :=
        hcombine_ear p q hpF hqF hpq P hPsp (fun x hx => hJ0W (hPJ0 x hx)) hPne hpP hqP
      let C11 : Fin 11 → V := fun i => C0 ⟨i.val, by omega⟩
      have hinj11 : Function.Injective C11 := fun i j h => by
        have h' := hinj0 h; simp only [Fin.mk.injEq] at h'; exact Fin.ext h'
      have hmem11 : ∀ i, C11 i ∈ S := fun i => hmem0 _
      have hadj11 : ∀ i : Fin 11, G.Adj (C11 i) (C11 ⟨(i.val + 1) % 11, Nat.mod_lt _ (by omega)⟩) := fun i => by
        have h := hadj0 ⟨i.val, by omega⟩
        rw [show C11 ⟨(i.val + 1) % 11, Nat.mod_lt _ (by omega)⟩ = C0 ⟨(i.val + 1) % (9 + P.length), Nat.mod_lt _ (by omega)⟩ from
          fin_fun_congr C0 _ _ (by rw [hPlen2])]
        exact h
      have hFinC11 : F ⊆ univ.image C11 := fun v hv => by
        obtain ⟨k, _, rfl⟩ := mem_image.mp (hFinC0 hv)
        exact mem_image.mpr ⟨⟨k.val, by omega⟩, mem_univ _, rfl⟩
      have hc11 : c = 11 := by
        have h11_le : 11 ≤ c := by by_contra hlt; exact hmax 11 (by omega) ⟨C11, hinj11, hmem11, hadj11⟩
        omega
      have hmax11 : ∀ L, 11 < L → ¬ HasCycleIn G S L := fun L hL => hmax L (by omega)
      have hno_omit11 : ∀ m ∈ F, ∀ L, 11 ≤ L → ¬ HasCycleIn G (S.erase m) L := fun m hm L hL => hno_omit m hm L (by omega)
      have hwNC : ∀ r : Fin 11, w ≠ C11 r := fun r hEq => by
        have hr := r.isLt
        by_cases hr9 : r.val < 9
        · exact (mem_sdiff.mp hwW).2 (hEq ▸ hC0F ⟨r.val, by omega⟩ hr9)
        · exact hwNJ0 (hPJ0 _ (hEq ▸ hC0P ⟨r.val, by omega⟩ (by dsimp only; omega)))
      by_contra hge4
      let Mall : Finset (Fin 11) := univ.filter fun i => C11 i ∈ F ∧ G.Adj w (C11 i)
      have hMall4 : 4 ≤ Mall.card := by
        have hEq : F.filter (G.Adj w) = Mall.image C11 := by
          ext v; simp only [Mall, mem_filter, mem_image, mem_univ, true_and]
          constructor
          · rintro ⟨hvF, hadj⟩; obtain ⟨i, _, rfl⟩ := mem_image.mp (hFinC11 hvF); exact ⟨i, ⟨hvF, hadj⟩, rfl⟩
          · rintro ⟨i, ⟨hiF, hadj⟩, rfl⟩; exact ⟨hiF, hadj⟩
        have : degIn G F w = Mall.card := by unfold degIn; rw [hEq, card_image_of_injective _ hinj11]
        omega
      obtain ⟨M, hMsub, hM4⟩ := exists_subset_card_eq hMall4
      obtain ⟨p0, p1, p2, p3, h01, h12, h23, hMeq, hg01, hg12, hg23, hg30, hm0, hm1, hm2, hm3⟩ :=
        four_ports_on_cycle_gaps (by omega) hinj11 hmem11 hadj11 hmax11 hno_omit11 (mem_sdiff.mp hwW).1 hwNC hM4
          (fun i hi => (mem_filter.mp (hMsub hi)).2)
      -- Every index in `M` has `< 9`, so NO 2-gap middle can be `9` or `10` (impossible since `9` and `10` are adjacent)!
      have hM_lt9 : ∀ i ∈ M, i.val < 9 := fun i hi => by
        have hi' := i.isLt
        have hiF := (mem_filter.mp (hMsub hi)).2.1
        by_contra hge9; exact (mem_sdiff.mp (hJ0W (hPJ0 _ (hC0P ⟨i.val, by omega⟩ (by dsimp only; omega))))).2 hiF
      have hno2 : ∀ (a b : Fin 11), a ∈ M → b ∈ M →
          C11 ⟨(a.val + 1) % 11, Nat.mod_lt _ (by omega)⟩ ∉ F →
          cycFwd 11 a b = 2 → False := fun a b ha hb hmid_nf hfwd2 => by
        have ha9 := hM_lt9 a ha; have hb9 := hM_lt9 b hb
        have hmid9 : 9 ≤ (a.val + 1) % 11 := by
          by_contra hlt; exact hmid_nf (hC0F ⟨(a.val + 1) % 11, by omega⟩ (by dsimp only; omega))
        have ha8 : a.val = 8 := by rw [Nat.mod_eq_of_lt (by omega)] at hmid9; omega
        by_cases hle : a.val ≤ b.val
        · rw [cycFwd_eq_sub_of_le hle] at hfwd2; omega
        · rw [cycFwd_eq_of_gt (by omega)] at hfwd2; omega
      have hPin : p0 ∈ M ∧ p1 ∈ M ∧ p2 ∈ M ∧ p3 ∈ M := by rw [hMeq]; simp
      have hp3lt := p3.isLt
      have h0 : p1.val - p0.val ≠ 2 := fun h => hno2 p0 p1 hPin.1 hPin.2.1 (hm0 h) (by rw [cycFwd_eq_sub_of_le (by omega)]; exact h)
      have h1 : p2.val - p1.val ≠ 2 := fun h => hno2 p1 p2 hPin.2.1 hPin.2.2.1 (hm1 h) (by rw [cycFwd_eq_sub_of_le (by omega)]; exact h)
      have h2 : p3.val - p2.val ≠ 2 := fun h => hno2 p2 p3 hPin.2.2.1 hPin.2.2.2 (hm2 h) (by rw [cycFwd_eq_sub_of_le (by omega)]; exact h)
      have h3 : p0.val + 11 - p3.val ≠ 2 := fun h => hno2 p3 p0 hPin.2.2.2 hPin.1 (hm3 h) (by rw [cycFwd_eq_of_gt (by omega)]; exact h)
      omega
    -- Pick a nontrivial component `J0` of `W` (`edgeCountIn G W ≠ 0`).
    have hcomp_sumE := componentsIn_edgeCountIn_sum G W
    have hcomp_sumC := componentsIn_crossEdges_sum G F W
    have hcomp_card : ∑ J ∈ componentsIn G W, J.card = 7 := by
      have h := componentsIn_card_sum G W; omega
    obtain ⟨J0, hJ0, hJ0_pos⟩ : ∃ J0 ∈ componentsIn G W, 0 < edgeCountIn G J0 := by
      by_contra hall; push Not at hall
      have : ∑ J ∈ componentsIn G W, edgeCountIn G J = 0 := sum_eq_zero fun J hJ => Nat.eq_zero_of_le_zero (hall J hJ)
      omega
    have hJ02 : 2 ≤ J0.card := by
      by_contra hlt
      have h1 : J0.card ≤ 1 := by omega
      have := edgeCountIn_le_choose_two G J0
      have hz : J0.card * (J0.card - 1) = 0 := Nat.mul_eq_zero.mpr (by omega)
      omega
    have hneed25 : 25 ≤ edgeCountIn G W + crossEdges G F W := by omega
    by_cases htwo : ∃ J1 ∈ componentsIn G W, J1 ≠ J0 ∧ 2 ≤ J1.card
    · -- Subcase A1: >= 2 nontrivial components -> EVERY `w ∈ W` has `degIn G F w <= 3`,
      -- and EVERY component `J` satisfies `2 * (edgeCountIn G J + crossEdges G F J) <= 7 * J.card`!
      obtain ⟨J1, hJ1, hJ10, hJ12⟩ := htwo
      have hall3 : ∀ w ∈ W, degIn G F w ≤ 3 := fun w hw => by
        by_cases hw0 : w ∈ J0
        · exact hdeg3_outside J1 hJ1 hJ12 w hw (Finset.disjoint_left.mp (componentsIn_pairwiseDisjoint G W hJ0 hJ1 hJ10.symm) hw0)
        · exact hdeg3_outside J0 hJ0 hJ02 w hw hw0
      have hJ_bound : ∀ J ∈ componentsIn G W, 2 * (edgeCountIn G J + crossEdges G F J) ≤ 7 * J.card := by
        intro J hJ
        have hJW : J ⊆ W := componentsIn_subset hJ
        have hcross_eq : crossEdges G F J = ∑ v ∈ J, degIn G F v := by
          rw [crossEdges_comm, crossEdges_eq_sum_degIn]
        rcases port_component_classification h2c hFS (by omega) hJ (fun L hsp hLJ hL3 hne w1 hw1 w2 hw2 h1 h2 =>
            hno_3ear J hJ L hsp hLJ hL3 hne w1 hw1 w2 hw2 h1 h2.symm) with h1 | h2 | ⟨h3, ctr, hctrJ, w0, hw0F, hstar_adj, hstar_ind, hstar_port⟩
        · have he : edgeCountIn G J = 0 := by
            have := edgeCountIn_le_choose_two G J; rw [h1] at this; omega
          have hc : crossEdges G F J ≤ 3 := by
            rw [hcross_eq]; calc ∑ v ∈ J, degIn G F v ≤ ∑ _v ∈ J, 3 := sum_le_sum fun v hv => hall3 v (hJW hv)
              _ = 3 := by rw [sum_const, smul_eq_mul, h1]
          omega
        · have he : edgeCountIn G J ≤ 1 := by
            have := edgeCountIn_le_choose_two G J; rw [h2] at this; omega
          have hc : crossEdges G F J ≤ 6 := by
            rw [hcross_eq]; calc ∑ v ∈ J, degIn G F v ≤ ∑ _v ∈ J, 3 := sum_le_sum fun v hv => hall3 v (hJW hv)
              _ = 6 := by rw [sum_const, smul_eq_mul, h2]
          omega
        · have he : edgeCountIn G J ≤ J.card - 1 := by
            have h2e := two_mul_edgeCountIn_eq_sum_degIn G J
            have hsplit : ∑ v ∈ J, degIn G J v = degIn G J ctr + ∑ v ∈ J.erase ctr, degIn G J v :=
              (add_sum_erase _ _ hctrJ).symm
            have hd_ctr : degIn G J ctr ≤ J.card - 1 := degIn_le_card_sub_one G J hctrJ
            have hd_leaf : ∀ u ∈ J.erase ctr, degIn G J u ≤ 1 := fun u hu => by
              have hsub : J.filter (G.Adj u) ⊆ {ctr} := fun z hz => by
                obtain ⟨hzJ, hadj⟩ := mem_filter.mp hz
                by_contra hne; exact hstar_ind u hu z (mem_erase.mpr ⟨mem_singleton.not.mp hne, hzJ⟩) hadj
              exact (card_le_card hsub).trans (by simp)
            have hsum_leaf : ∑ u ∈ J.erase ctr, degIn G J u ≤ J.card - 1 := by
              calc ∑ u ∈ J.erase ctr, degIn G J u ≤ ∑ _u ∈ J.erase ctr, 1 := sum_le_sum hd_leaf
                _ = J.card - 1 := by rw [sum_const, smul_eq_mul, mul_one, card_erase_of_mem hctrJ]
            omega
          have hc : crossEdges G F J ≤ J.card + 2 := by
            rw [hcross_eq, ← add_sum_erase _ _ hctrJ]
            have hctr3 : degIn G F ctr ≤ 3 := hall3 ctr (hJW hctrJ)
            have hleaf1 : ∀ u ∈ J.erase ctr, degIn G F u ≤ 1 := fun u hu => by
              have hsub : F.filter (G.Adj u) ⊆ {w0} := fun z hz =>
                mem_singleton.mpr ((hstar_port u hu z (mem_filter.mp hz).1).mp (mem_filter.mp hz).2)
              exact (card_le_card hsub).trans (by simp)
            have hsum_leaf : ∑ u ∈ J.erase ctr, degIn G F u ≤ J.card - 1 := by
              calc ∑ u ∈ J.erase ctr, degIn G F u ≤ ∑ _u ∈ J.erase ctr, 1 := sum_le_sum hleaf1
                _ = J.card - 1 := by rw [sum_const, smul_eq_mul, mul_one, card_erase_of_mem hctrJ]
            omega
          omega
      have htot : 2 * (edgeCountIn G W + crossEdges G F W) ≤ 49 := by
        rw [hcomp_sumE, hcomp_sumC, ← sum_add_distrib, mul_sum]
        calc ∑ J ∈ componentsIn G W, 2 * (edgeCountIn G J + crossEdges G F J)
            ≤ ∑ J ∈ componentsIn G W, 7 * J.card := sum_le_sum hJ_bound
          _ = 7 * ∑ J ∈ componentsIn G W, J.card := (mul_sum _ _ _).symm
          _ = 49 := by rw [hcomp_card]
      omega
    · -- Subcase A2: `J0` is the UNIQUE nontrivial component of `W` -> total <= 23 < 25!
      push Not at htwo
      have hJ0_cost : edgeCountIn G J0 + crossEdges G F J0 ≤ 2 * J0.card + 4 := by
        have hJ0W : J0 ⊆ W := componentsIn_subset hJ0
        rcases port_component_classification h2c hFS (by omega) hJ0 (fun L hsp hLJ hL3 hne w1 hw1 w2 hw2 h1 h2 =>
            hno_3ear J0 hJ0 L hsp hLJ hL3 hne w1 hw1 w2 hw2 h1 h2.symm) with h1 | h2 | ⟨h3, ctr, hctrJ, w0, hw0F, _, hstar_ind, hstar_port⟩
        · omega
        · have hsub := hdel.subset_edges_le hJ0W
          rw [crossEdges_comm] at hsub; omega
        · have he : edgeCountIn G J0 ≤ J0.card - 1 := by
            have h2e := two_mul_edgeCountIn_eq_sum_degIn G J0
            have hsplit : ∑ v ∈ J0, degIn G J0 v = degIn G J0 ctr + ∑ v ∈ J0.erase ctr, degIn G J0 v :=
              (add_sum_erase _ _ hctrJ).symm
            have hd_ctr : degIn G J0 ctr ≤ J0.card - 1 := degIn_le_card_sub_one G J0 hctrJ
            have hd_leaf : ∀ u ∈ J0.erase ctr, degIn G J0 u ≤ 1 := fun u hu => by
              have hsub : J0.filter (G.Adj u) ⊆ {ctr} := fun z hz => by
                obtain ⟨hzJ, hadj⟩ := mem_filter.mp hz
                by_contra hne; exact hstar_ind u hu z (mem_erase.mpr ⟨mem_singleton.not.mp hne, hzJ⟩) hadj
              exact (card_le_card hsub).trans (by simp)
            have hsum_leaf : ∑ u ∈ J0.erase ctr, degIn G J0 u ≤ J0.card - 1 := by
              calc ∑ u ∈ J0.erase ctr, degIn G J0 u ≤ ∑ _u ∈ J0.erase ctr, 1 := sum_le_sum hd_leaf
                _ = J0.card - 1 := by rw [sum_const, smul_eq_mul, mul_one, card_erase_of_mem hctrJ]
            omega
          have hc : crossEdges G F J0 ≤ J0.card + 3 := by
            rw [crossEdges_comm, crossEdges_eq_sum_degIn, ← add_sum_erase _ _ hctrJ]
            have hctr4 : degIn G F ctr ≤ 4 := hW_deg4 ctr (hJ0W hctrJ)
            have hleaf1 : ∀ u ∈ J0.erase ctr, degIn G F u ≤ 1 := fun u hu => by
              have hsub : F.filter (G.Adj u) ⊆ {w0} := fun z hz =>
                mem_singleton.mpr ((hstar_port u hu z (mem_filter.mp hz).1).mp (mem_filter.mp hz).2)
              exact (card_le_card hsub).trans (by simp)
            have hsum_leaf : ∑ u ∈ J0.erase ctr, degIn G F u ≤ J0.card - 1 := by
              calc ∑ u ∈ J0.erase ctr, degIn G F u ≤ ∑ _u ∈ J0.erase ctr, 1 := sum_le_sum hleaf1
                _ = J0.card - 1 := by rw [sum_const, smul_eq_mul, mul_one, card_erase_of_mem hctrJ]
            omega
          omega
      have hother_cost : ∀ J ∈ (componentsIn G W).erase J0, edgeCountIn G J + crossEdges G F J ≤ 3 * J.card := by
        intro J hJ
        obtain ⟨hJne, hJmem⟩ := mem_erase.mp hJ
        have hJ1 : J.card = 1 := by
          have hpos := card_pos.mpr (componentsIn_nonempty hJmem)
          have hlt2 := htwo J hJmem hJne; omega
        have he : edgeCountIn G J = 0 := by
          have := edgeCountIn_le_choose_two G J; rw [hJ1] at this; omega
        have hJW : J ⊆ W := componentsIn_subset hJmem
        have hdj : Disjoint J J0 := componentsIn_pairwiseDisjoint G W hJmem hJ0 hJne
        have hc : crossEdges G F J ≤ 3 * J.card := by
          rw [crossEdges_comm, crossEdges_eq_sum_degIn]
          calc ∑ v ∈ J, degIn G F v ≤ ∑ _v ∈ J, 3 :=
                sum_le_sum fun v hv => hdeg3_outside J0 hJ0 hJ02 v (hJW hv) (Finset.disjoint_left.mp hdj hv)
            _ = 3 * J.card := by rw [sum_const, smul_eq_mul, mul_comm]
        omega
      have hJ0_le7 : J0.card ≤ 7 := (card_le_card (componentsIn_subset hJ0)).trans (le_of_eq hW7)
      have hsum_all : edgeCountIn G W + crossEdges G F W ≤ 23 := by
        rw [hcomp_sumE, hcomp_sumC, ← sum_add_distrib, ← add_sum_erase _ _ hJ0]
        have hrest : ∑ J ∈ (componentsIn G W).erase J0, (edgeCountIn G J + crossEdges G F J) ≤
            3 * (7 - J0.card) := by
          have hcr : ∑ J ∈ (componentsIn G W).erase J0, J.card = 7 - J0.card := by
            have := add_sum_erase _ (fun J : Finset V => J.card) hJ0; omega
          calc ∑ J ∈ (componentsIn G W).erase J0, (edgeCountIn G J + crossEdges G F J)
              ≤ ∑ J ∈ (componentsIn G W).erase J0, 3 * J.card := sum_le_sum hother_cost
            _ = 3 * ∑ J ∈ (componentsIn G W).erase J0, J.card := (mul_sum _ _ _).symm
            _ = 3 * (7 - J0.card) := by rw [hcr]
        omega
      omega
  -- Step B: `W` is independent -> count `W4 := {w ∈ W | degIn G F w = 4}`, force `c = 11`,
  -- prove `e(F) <= 30` -> `W4.card >= 5`, exchange 2 vertices for the 2 noncore middles -> 5 twins!
  let W4 : Finset V := W.filter fun w => degIn G F w = 4
  have hW4_count : ∀ eBound : ℕ, edgeCountIn G F ≤ eBound → 56 ≤ eBound + 21 + W4.card := by
    intro eBound heB
    have hsum : crossEdges G F W ≤ 21 + W4.card := by
      rw [crossEdges_comm, crossEdges_eq_sum_degIn]
      have hW4sub : W4 ⊆ W := filter_subset _ _
      have hcW4 : W4.card ≤ 7 := (card_le_card hW4sub).trans (le_of_eq hW7)
      have hcRest : (W \ W4).card = 7 - W4.card := by
        have := card_sdiff_add_card_eq_card hW4sub; omega
      have hsp := sum_sdiff hW4sub (f := fun w => degIn G F w)
      have s1 : ∑ w ∈ W4, degIn G F w = 4 * W4.card := by
        calc ∑ w ∈ W4, degIn G F w = ∑ _w ∈ W4, 4 := sum_congr rfl fun w hw => (mem_filter.mp hw).2
          _ = 4 * W4.card := by rw [sum_const, smul_eq_mul, mul_comm]
      have s2 : ∑ w ∈ W \ W4, degIn G F w ≤ 3 * (7 - W4.card) := by
        calc ∑ w ∈ W \ W4, degIn G F w ≤ ∑ _w ∈ W \ W4, 3 := sum_le_sum fun w hw => by
              obtain ⟨hwW, hwN4⟩ := mem_sdiff.mp hw
              have hle4 := hW_deg4 w hwW
              have hne4 : degIn G F w ≠ 4 := fun h => hwN4 (mem_filter.mpr ⟨hwW, h⟩)
              omega
          _ = 3 * (7 - W4.card) := by rw [sum_const, smul_eq_mul, hcRest, mul_comm]
      omega
    omega
  have hW4_ge4 : 4 ≤ W4.card := by have := hW4_count 31 hEF_le; omega
  have hnc_card : ((univ.image C) \ F).card = c - 9 := by
    have := card_sdiff_add_card_eq_card hFinC
    rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin, hF9] at this; omega
  have hW4_out_card : W4.card - (c - 9) ≤ (W4 \ univ.image C).card := by
    have hsub : W4 ∩ univ.image C ⊆ (univ.image C) \ F := fun v hv => by
      obtain ⟨hvW4, hvC⟩ := mem_inter.mp hv
      exact mem_sdiff.mpr ⟨hvC, (mem_sdiff.mp (mem_filter.mp hvW4).1).2⟩
    have h1 := card_le_card hsub
    have h2 := card_sdiff_add_card_inter W4 (univ.image C)
    omega
  obtain ⟨y0, hy0⟩ : (W4 \ univ.image C).Nonempty := card_pos.mp (by omega)
  obtain ⟨hy0W4, hy0NC_mem⟩ := mem_sdiff.mp hy0
  obtain ⟨hy0W, hy0deg4⟩ := mem_filter.mp hy0W4
  have hy0NC : ∀ i : Fin c, y0 ≠ C i := fun i h => hy0NC_mem (h ▸ mem_image_of_mem C (mem_univ i))
  -- Force `c = 11` via `no_four_ports_on_short_cycle`:
  have hc11 : c = 11 := by
    by_contra hne11
    exact no_four_ports_on_short_cycle hc (by omega) hinj hCmem hCadj hFinC (by omega) hmax hno_omit
      (mem_sdiff.mp hy0W).1 hy0NC (by omega)
  subst hc11
  obtain ⟨hEF30, hC_nbrs, hC_agree⟩ := f9_ports_structure hinj hCmem hCadj hFinC hF9 hFdeg hmax hno_omit
    (mem_sdiff.mp hy0W).1 hy0NC hy0deg4
  have hW4_ge5 : 5 ≤ W4.card := by have := hW4_count 30 hEF30; omega
  have hW4_out3 : 3 ≤ (W4 \ univ.image C).card := by omega
  obtain ⟨T3, hT3sub, hT3card⟩ := exists_subset_card_eq hW4_out3
  obtain ⟨y1, y2, y3, h12, h13, h23, hT3eq⟩ := card_eq_three.mp hT3card
  have hy1m : y1 ∈ W4 \ univ.image C := hT3sub (hT3eq ▸ mem_insert_self _ _)
  have hy2m : y2 ∈ W4 \ univ.image C := hT3sub (hT3eq ▸ mem_insert_of_mem (mem_insert_self _ _))
  have hy3m : y3 ∈ W4 \ univ.image C := hT3sub (hT3eq ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
  have hy_props : ∀ z ∈ W4 \ univ.image C, z ∈ S ∧ (∀ r : Fin 11, z ≠ C r) ∧ degIn G F z = 4 := fun z hz => by
    obtain ⟨hzW4, hzNC⟩ := mem_sdiff.mp hz
    obtain ⟨hzW, hz4⟩ := mem_filter.mp hzW4
    exact ⟨(mem_sdiff.mp hzW).1, fun r h => hzNC (h ▸ mem_image_of_mem C (mem_univ r)), hz4⟩
  obtain ⟨hy1S, hy1NC, hy1deg4⟩ := hy_props y1 hy1m
  obtain ⟨hy2S, hy2NC, hy2deg4⟩ := hy_props y2 hy2m
  obtain ⟨hy3S, hy3NC, hy3deg4⟩ := hy_props y3 hy3m
  let P : Finset V := F.filter (G.Adj y0)
  have hP4 : P.card = 4 := hy0deg4
  have hout_eqP : ∀ z ∈ W4 \ univ.image C, F.filter (G.Adj z) = P := fun z hz => by
    by_cases hzy : z = y0
    · rw [hzy]
    · obtain ⟨hzS, hzNC, hz4⟩ := hy_props z hz
      exact hC_agree z hzS hzy hzNC hz4
  have hy1_P : F.filter (G.Adj y1) = P := hout_eqP y1 hy1m
  have hy2_P : F.filter (G.Adj y2) = P := hout_eqP y2 hy2m
  have hy3_P : F.filter (G.Adj y3) = P := hout_eqP y3 hy3m
  -- Simultaneously swap `y1` into `i1` and `y2` into `i2` to produce a new 11-cycle `C'` omitting `C i1, C i2, y3`!
  obtain ⟨u1, u2, hu12, hnc_eq⟩ := card_eq_two.mp (show ((univ.image C) \ F).card = 2 by omega)
  obtain ⟨i1, _, hCi1⟩ := mem_image.mp (mem_sdiff.mp (hnc_eq ▸ mem_insert_self _ _)).1
  obtain ⟨i2, _, hCi2⟩ := mem_image.mp (mem_sdiff.mp (hnc_eq ▸ mem_insert_of_mem (mem_singleton_self _))).1
  have hi12 : i1 ≠ i2 := fun h => hu12 (hCi1.symm.trans (congrArg C h |>.trans hCi2))
  have hCi1_nf : C i1 ∉ F := hCi1 ▸ (mem_sdiff.mp (hnc_eq ▸ mem_insert_self _ _)).2
  have hCi2_nf : C i2 ∉ F := hCi2 ▸ (mem_sdiff.mp (hnc_eq ▸ mem_insert_of_mem (mem_singleton_self _))).2
  obtain ⟨hi1mF, hi1pF, hy0_i1m, hy0_i1p⟩ := hC_nbrs i1 hCi1_nf
  obtain ⟨hi2mF, hi2pF, hy0_i2m, hy0_i2p⟩ := hC_nbrs i2 hCi2_nf
  have hy1_i1m : G.Adj y1 (C ⟨(i1.val + 10) % 11, Nat.mod_lt _ (by omega)⟩) :=
    (mem_filter.mp (show C ⟨(i1.val + 10) % 11, Nat.mod_lt _ (by omega)⟩ ∈ F.filter (G.Adj y1) by
      rw [hy1_P]; exact mem_filter.mpr ⟨hi1mF, hy0_i1m⟩)).2
  have hy1_i1p : G.Adj y1 (C ⟨(i1.val + 1) % 11, Nat.mod_lt _ (by omega)⟩) :=
    (mem_filter.mp (show C ⟨(i1.val + 1) % 11, Nat.mod_lt _ (by omega)⟩ ∈ F.filter (G.Adj y1) by
      rw [hy1_P]; exact mem_filter.mpr ⟨hi1pF, hy0_i1p⟩)).2
  have hy2_i2m : G.Adj y2 (C ⟨(i2.val + 10) % 11, Nat.mod_lt _ (by omega)⟩) :=
    (mem_filter.mp (show C ⟨(i2.val + 10) % 11, Nat.mod_lt _ (by omega)⟩ ∈ F.filter (G.Adj y2) by
      rw [hy2_P]; exact mem_filter.mpr ⟨hi2mF, hy0_i2m⟩)).2
  have hy2_i2p : G.Adj y2 (C ⟨(i2.val + 1) % 11, Nat.mod_lt _ (by omega)⟩) :=
    (mem_filter.mp (show C ⟨(i2.val + 1) % 11, Nat.mod_lt _ (by omega)⟩ ∈ F.filter (G.Adj y2) by
      rw [hy2_P]; exact mem_filter.mpr ⟨hi2pF, hy0_i2p⟩)).2
  -- Note `i1` and `i2` are NOT consecutive on `C` because `C (i1 ± 1) ∈ F` and `C i2 ∉ F`!
  have hi1p_ne_i2 : (⟨(i1.val + 1) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) ≠ i2 := fun h => hCi2_nf (h ▸ hi1pF)
  have hi1m_ne_i2 : (⟨(i1.val + 10) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) ≠ i2 := fun h => hCi2_nf (h ▸ hi1mF)
  have hi2p_ne_i1 : (⟨(i2.val + 1) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) ≠ i1 := fun h => hCi1_nf (h ▸ hi2pF)
  have hi2m_ne_i1 : (⟨(i2.val + 10) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) ≠ i1 := fun h => hCi1_nf (h ▸ hi2mF)
  let C' : Fin 11 → V := fun i => if i = i1 then y1 else if i = i2 then y2 else C i
  have hinj' : Function.Injective C' := fun a b hEq => by
    dsimp only [C'] at hEq
    by_cases ha1 : a = i1
    · rw [ite_eq_left ha1] at hEq
      by_cases hb1 : b = i1
      · exact ha1.trans hb1.symm
      · rw [ite_eq_right hb1] at hEq
        by_cases hb2 : b = i2
        · rw [ite_eq_left hb2] at hEq; exact (h12 hEq).elim
        · rw [ite_eq_right hb2] at hEq; exact (hy1NC b hEq).elim
    · rw [ite_eq_right ha1] at hEq
      by_cases ha2 : a = i2
      · rw [ite_eq_left ha2] at hEq
        by_cases hb1 : b = i1
        · rw [ite_eq_left hb1] at hEq; exact (h12 hEq.symm).elim
        · rw [ite_eq_right hb1] at hEq
          by_cases hb2 : b = i2
          · exact ha2.trans hb2.symm
          · rw [ite_eq_right hb2] at hEq; exact (hy2NC b hEq).elim
      · rw [ite_eq_right ha2] at hEq
        by_cases hb1 : b = i1
        · rw [ite_eq_left hb1] at hEq; exact (hy1NC a hEq.symm).elim
        · rw [ite_eq_right hb1] at hEq
          by_cases hb2 : b = i2
          · rw [ite_eq_left hb2] at hEq; exact (hy2NC a hEq.symm).elim
          · rw [ite_eq_right hb2] at hEq; exact hinj hEq
  have hmem' : ∀ i, C' i ∈ S := fun i => by
    dsimp only [C']; split_ifs; exact hy1S; exact hy2S; exact hCmem i
  have hpred_eq : ∀ (a b : Fin 11), (⟨(a.val + 1) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) = b →
      a = ⟨(b.val + 10) % 11, Nat.mod_lt _ (by omega)⟩ := fun a b h => Fin.ext (by
    have hv := congrArg Fin.val h; dsimp only at hv ⊢; have ha := a.isLt; have hb := b.isLt; omega)
  have hsucc_ne_self : ∀ a : Fin 11, (⟨(a.val + 1) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) ≠ a := fun a h => by
    have hv := congrArg Fin.val h; dsimp only at hv; have := a.isLt; omega
  have hadj' : ∀ i : Fin 11, G.Adj (C' i) (C' ⟨(i.val + 1) % 11, Nat.mod_lt _ (by omega)⟩) := fun i => by
    let j : Fin 11 := ⟨(i.val + 1) % 11, Nat.mod_lt _ (by omega)⟩
    change G.Adj (C' i) (C' j)
    dsimp only [C']
    by_cases hi1' : i = i1
    · have hj_eq : j = ⟨(i1.val + 1) % 11, Nat.mod_lt _ (by omega)⟩ := by dsimp only [j]; rw [hi1']
      have hj1 : j ≠ i1 := hj_eq ▸ hsucc_ne_self i1
      have hj2 : j ≠ i2 := hj_eq ▸ hi1p_ne_i2
      rw [ite_eq_left hi1', ite_eq_right hj1, ite_eq_right hj2, hj_eq]; exact hy1_i1p
    · by_cases hi2' : i = i2
      · have hj_eq : j = ⟨(i2.val + 1) % 11, Nat.mod_lt _ (by omega)⟩ := by dsimp only [j]; rw [hi2']
        have hj1 : j ≠ i1 := hj_eq ▸ hi2p_ne_i1
        have hj2 : j ≠ i2 := hj_eq ▸ hsucc_ne_self i2
        rw [ite_eq_right hi1', ite_eq_left hi2', ite_eq_right hj1, ite_eq_right hj2, hj_eq]; exact hy2_i2p
      · rw [ite_eq_right hi1', ite_eq_right hi2']
        by_cases hj1 : j = i1
        · rw [ite_eq_left hj1, hpred_eq i i1 hj1]; exact hy1_i1m.symm
        · by_cases hj2 : j = i2
          · rw [ite_eq_right hj1, ite_eq_left hj2, hpred_eq i i2 hj2]; exact hy2_i2m.symm
          · rw [ite_eq_right hj1, ite_eq_right hj2]; exact hCadj i
  have hFinC' : F ⊆ univ.image C' := fun v hv => by
    obtain ⟨k, _, rfl⟩ := mem_image.mp (hFinC hv)
    have hk1 : k ≠ i1 := fun h => hCi1_nf (h ▸ hv)
    have hk2 : k ≠ i2 := fun h => hCi2_nf (h ▸ hv)
    refine mem_image.mpr ⟨k, mem_univ _, ?_⟩
    dsimp only [C']; rw [ite_eq_right hk1, ite_eq_right hk2]
  have hy3NC' : ∀ k : Fin 11, y3 ≠ C' k := fun k hEq => by
    dsimp only [C'] at hEq; split_ifs at hEq
    · exact h13.symm hEq
    · exact h23.symm hEq
    · exact hy3NC k hEq
  obtain ⟨_, _, hC'_agree⟩ := f9_ports_structure hinj' hmem' hadj' hFinC' hF9 hFdeg hmax hno_omit hy3S hy3NC' hy3deg4
  -- Now EVERY `w ∈ W4` has `F.filter (G.Adj w) = P`!
  have hall_W4_P : ∀ w ∈ W4, F.filter (G.Adj w) = P := fun w hw => by
    by_cases hwC : w ∈ univ.image C
    · obtain ⟨k, _, rfl⟩ := mem_image.mp hwC
      have hk_nf : C k ∉ F := (mem_sdiff.mp (mem_filter.mp hw).1).2
      have hk12 : k = i1 ∨ k = i2 := by
        have hm : C k ∈ (univ.image C) \ F := mem_sdiff.mpr ⟨mem_image_of_mem C (mem_univ k), hk_nf⟩
        rw [hnc_eq] at hm
        rcases mem_insert.mp hm with h | h
        · exact Or.inl (hinj (h.trans hCi1.symm))
        · exact Or.inr (hinj ((mem_singleton.mp h).trans hCi2.symm))
      have hwNC' : ∀ r : Fin 11, C k ≠ C' r := fun r hEq => by
        dsimp only [C'] at hEq; split_ifs at hEq with hr1 hr2
        · exact hy1NC k hEq.symm
        · exact hy2NC k hEq.symm
        · have hkr := hinj hEq; subst hkr
          rcases hk12 with rfl | rfl; exact hr1 rfl; exact hr2 rfl
      have hne_y3 : C k ≠ y3 := (hy3NC k).symm
      exact (hC'_agree (C k) (hCmem k) hne_y3 hwNC' (mem_filter.mp hw).2).trans hy3_P
    · exact hout_eqP w (mem_sdiff.mpr ⟨hw, hwC⟩)
  -- Pick a 5-subset `A ⊆ W4` and conclude via `outcome_of_five_four_ports`!
  obtain ⟨A, hAsub, hA5⟩ := exists_subset_card_eq hW4_ge5
  have hAS : A ⊆ S := fun v hv => (mem_sdiff.mp (mem_filter.mp (hAsub hv)).1).1
  have hAnbr : ∀ a ∈ A, ∀ u ∈ S, G.Adj a u → u ∈ P := by
    intro a ha u huS hadj
    have haW : a ∈ W := (mem_filter.mp (hAsub ha)).1
    have huF : u ∈ F := by
      by_contra huNF
      have huW : u ∈ W := mem_sdiff.mpr ⟨huS, huNF⟩
      exact (edgeCountIn_eq_zero_iff G W).mp hW_indep a haW u huW hadj
    rw [← hall_W4_P a (hAsub ha)]
    exact mem_filter.mpr ⟨huF, hadj⟩
  exact outcome_of_five_four_ports hS hAS (le_of_eq hA5.symm) (le_of_eq hP4) hAnbr r hr

end Core11_10_9

end
end C1
