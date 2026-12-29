module

public import CycleProofs.C12Common
public import CycleProofs.C12HostR9
public import CycleProofs.C12HostR10Base

@[expose] public section

/-!
# C12HostDense: Analytic Dense Tripartite Host Arrows `T(9,7,4)` and `T(9,6,6)` (§4.1)

Proves `C1.host_T974` and `C1.host_T966` (Section 4.1) completely
analytically, with zero computer certificates:
1. Shared tripartite restriction, bipartite edge counting, list 12-cycle, star, and 3-matching
   helpers.
2. Section 1.1 internal bound `e_{R,B}(H) <= h + 1` on `h >= 8` bipartite labels.
3. Section 1.2 ordinary majority case (ten-path lemma, label-star special case, row-star
   exceptional case, and ordinary closure).
4. Section 1.3 split majority case (wing partition, global blue own-wing star, `|W| >= 3`
   matching closure, and `|W| = 2` switch / no-switch closures).
5. Unified `host_tripartite_9_11` yielding both `host_T974` and `host_T966`.
-/

open SimpleGraph Finset

namespace C1

noncomputable section
open scoped Classical

/-! ## Section 1: Tripartite Restriction, Bipartite Counting, Cycles, Stars, and Matchings -/

section DenseHelpers

variable {V : Type*} [DecidableEq V]

/-- Restrict `G` to edges running strictly between distinct parts of `{P1, P2, P3}`. -/
private def restrictTripartite (G : SimpleGraph V) (P1 P2 P3 : Finset V) : SimpleGraph V where
  Adj u v := G.Adj u v ∧
    ((u ∈ P1 ∧ v ∈ P2) ∨ (u ∈ P2 ∧ v ∈ P1) ∨
     (u ∈ P1 ∧ v ∈ P3) ∨ (u ∈ P3 ∧ v ∈ P1) ∨
     (u ∈ P2 ∧ v ∈ P3) ∨ (u ∈ P3 ∧ v ∈ P2))
  symm := ⟨by
    rintro u v ⟨hadj, h⟩
    refine ⟨hadj.symm, ?_⟩
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr (Or.inl ⟨h2, h1⟩)
    · exact Or.inl ⟨h2, h1⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, h1⟩)))
    · exact Or.inr (Or.inr (Or.inl ⟨h2, h1⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h2, h1⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, h1⟩))))⟩
  loopless := ⟨fun _ ⟨h, _⟩ => h.ne rfl⟩

omit [DecidableEq V] in
private lemma restrictTripartite_le (G : SimpleGraph V) (P1 P2 P3 : Finset V) :
    restrictTripartite G P1 P2 P3 ≤ G :=
  fun _ _ h => h.1

omit [DecidableEq V] in
private lemma cycleGraph_mono {G H : SimpleGraph V} {L : ℕ} (hL : 3 ≤ L)
    (hGH : G ≤ H) (hc : cycleGraph L ⊑ G) : cycleGraph L ⊑ H := by
  obtain ⟨v, hinj, hadj⟩ := (cycle_copy_iff_mod hL G).mp hc
  exact (cycle_copy_iff_mod hL H).mpr ⟨v, hinj, fun i => hGH (hadj i)⟩

omit [DecidableEq V] in
private lemma restrictTripartite_complete {R B : SimpleGraph V} {P1 P2 P3 : Finset V}
    (hT : CompleteTripartiteOn R B P1 P2 P3) :
    CompleteTripartiteOn (restrictTripartite R P1 P2 P3) (restrictTripartite B P1 P2 P3) P1 P2 P3 := by
  refine ⟨hT.1, hT.2.1, hT.2.2.1, ?_, ?_, ?_⟩
  · intro u hu v hv
    rcases hT.2.2.2.1 u hu v hv with hR | hB
    · exact Or.inl ⟨hR, Or.inl ⟨hu, hv⟩⟩
    · exact Or.inr ⟨hB, Or.inl ⟨hu, hv⟩⟩
  · intro u hu v hv
    rcases hT.2.2.2.2.1 u hu v hv with hR | hB
    · exact Or.inl ⟨hR, Or.inr (Or.inr (Or.inl ⟨hu, hv⟩))⟩
    · exact Or.inr ⟨hB, Or.inr (Or.inr (Or.inl ⟨hu, hv⟩))⟩
  · intro u hu v hv
    rcases hT.2.2.2.2.2 u hu v hv with hR | hB
    · exact Or.inl ⟨hR, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hu, hv⟩))))⟩
    · exact Or.inr ⟨hB, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hu, hv⟩))))⟩

omit [DecidableEq V] in
private lemma restrictTripartite_no_intra {G : SimpleGraph V} {P1 P2 P3 : Finset V}
    (h12 : Disjoint P1 P2) (h13 : Disjoint P1 P3) (h23 : Disjoint P2 P3) :
    (∀ u ∈ P2, ∀ v ∈ P2, ¬ (restrictTripartite G P1 P2 P3).Adj u v) ∧
    (∀ u ∈ P3, ∀ v ∈ P3, ¬ (restrictTripartite G P1 P2 P3).Adj u v) := by
  constructor
  · intro u hu v hv ⟨_, h⟩
    rcases h with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨h1, _⟩
    · exact Finset.disjoint_left.mp h12 h1 hu
    · exact Finset.disjoint_left.mp h12 h2 hv
    · exact Finset.disjoint_left.mp h12 h1 hu
    · exact Finset.disjoint_left.mp h12 h2 hv
    · exact Finset.disjoint_left.mp h23 hv h2
    · exact Finset.disjoint_left.mp h23 hu h1
  · intro u hu v hv ⟨_, h⟩
    rcases h with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨_, h2⟩
    · exact Finset.disjoint_left.mp h13 h1 hu
    · exact Finset.disjoint_left.mp h13 h2 hv
    · exact Finset.disjoint_left.mp h13 h1 hu
    · exact Finset.disjoint_left.mp h13 h2 hv
    · exact Finset.disjoint_left.mp h23 h1 hu
    · exact Finset.disjoint_left.mp h23 h2 hv

/-- If `G` has no edges inside `A` or inside `B` (disjoint), then `edgeCountIn G (A ∪ B) = crossEdges G A B`. -/
private lemma edgeCountIn_bip_eq_crossEdges (G : SimpleGraph V) {A B : Finset V}
    (hAB : Disjoint A B)
    (hnoA : ∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v)
    (hnoB : ∀ u ∈ B, ∀ v ∈ B, ¬ G.Adj u v) :
    edgeCountIn G (A ∪ B) = crossEdges G A B := by
  rw [edgeCountIn_union_disjoint G hAB]
  have hA0 : edgeCountIn G A = 0 := by
    have h1 := two_mul_edgeCountIn G A
    have h0 : orderedEdgesIn G A = 0 := by
      unfold orderedEdgesIn; rw [card_eq_zero, filter_eq_empty_iff]
      intro p hp hadj
      exact hnoA p.1 (mem_product.mp hp).1 p.2 (mem_product.mp hp).2 hadj
    omega
  have hB0 : edgeCountIn G B = 0 := by
    have h1 := two_mul_edgeCountIn G B
    have h0 : orderedEdgesIn G B = 0 := by
      unfold orderedEdgesIn; rw [card_eq_zero, filter_eq_empty_iff]
      intro p hp hadj
      exact hnoB p.1 (mem_product.mp hp).1 p.2 (mem_product.mp hp).2 hadj
    omega
  omega

/-- For bipartite disjoint `R, B` covering `H1 × H2`, `edgeCountIn R (H1 ∪ H2) + edgeCountIn B (H1 ∪ H2) = H1.card * H2.card`. -/
private lemma bip_edgeCount_sum {R B : SimpleGraph V} (hRB : Disjoint R B)
    {H1 H2 : Finset V} (h12 : Disjoint H1 H2)
    (hnoR1 : ∀ u ∈ H1, ∀ v ∈ H1, ¬ R.Adj u v) (hnoR2 : ∀ u ∈ H2, ∀ v ∈ H2, ¬ R.Adj u v)
    (hnoB1 : ∀ u ∈ H1, ∀ v ∈ H1, ¬ B.Adj u v) (hnoB2 : ∀ u ∈ H2, ∀ v ∈ H2, ¬ B.Adj u v)
    (hcov : ∀ u ∈ H1, ∀ v ∈ H2, R.Adj u v ∨ B.Adj u v) :
    edgeCountIn R (H1 ∪ H2) + edgeCountIn B (H1 ∪ H2) = H1.card * H2.card := by
  rw [edgeCountIn_bip_eq_crossEdges R h12 hnoR1 hnoR2,
      edgeCountIn_bip_eq_crossEdges B h12 hnoB1 hnoB2]
  unfold crossEdges
  have hdisj : Disjoint ((H1 ×ˢ H2).filter fun p => R.Adj p.1 p.2)
      ((H1 ×ˢ H2).filter fun p => B.Adj p.1 p.2) := by
    rw [Finset.disjoint_left]; intro p h1 h2
    exact hRB.le_bot (⟨(mem_filter.mp h1).2, (mem_filter.mp h2).2⟩ : (R ⊓ B).Adj p.1 p.2)
  have hun : ((H1 ×ˢ H2).filter fun p => R.Adj p.1 p.2) ∪
      ((H1 ×ˢ H2).filter fun p => B.Adj p.1 p.2) = H1 ×ˢ H2 := by
    ext p; simp only [mem_union, mem_filter]
    exact ⟨fun h => h.elim And.left And.left, fun hp => by
      rcases hcov p.1 (mem_product.mp hp).1 p.2 (mem_product.mp hp).2 with hR | hB
      · exact Or.inl ⟨hp, hR⟩
      · exact Or.inr ⟨hp, hB⟩⟩
  rw [← card_union_of_disjoint hdisj, hun, card_product]

omit [DecidableEq V] in
/-- Convert any nodup 12-element cyclic list in `G` into `cycleGraph 12 ⊑ G`. -/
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

/-- In any bipartite relation on `A × B` with no two vertex-disjoint edges, all edges form a star. -/
private lemma bip_no_two_disjoint_is_star {E : V → V → Prop} {A B : Finset V}
    (hno : ∀ a1 ∈ A, ∀ a2 ∈ A, a1 ≠ a2 → ∀ b1 ∈ B, ∀ b2 ∈ B, b1 ≠ b2 → ¬ (E a1 b1 ∧ E a2 b2)) :
    (∀ a ∈ A, ∀ b ∈ B, ¬ E a b) ∨
    (∃ a0 ∈ A, ∀ a ∈ A, ∀ b ∈ B, E a b → a = a0) ∨
    (∃ b0 ∈ B, ∀ a ∈ A, ∀ b ∈ B, E a b → b = b0) := by
  by_cases hempty : ∀ a ∈ A, ∀ b ∈ B, ¬ E a b
  · exact Or.inl hempty
  · right
    push Not at hempty
    obtain ⟨a0, ha0, b0, hb0, hE0⟩ := hempty
    by_cases hallA : ∀ a ∈ A, ∀ b ∈ B, E a b → a = a0
    · exact Or.inl ⟨a0, ha0, hallA⟩
    · right
      refine ⟨b0, hb0, fun a ha b hb hEab => ?_⟩
      by_contra hbb0
      push Not at hallA
      obtain ⟨a1, ha1, b1, hb1, hEa1b1, ha10⟩ := hallA
      have hb10 : b1 = b0 := by
        by_contra hne
        exact hno a0 ha0 a1 ha1 (Ne.symm ha10) b0 hb0 b1 hb1 (Ne.symm hne) ⟨hE0, hEa1b1⟩
      have haa0 : a = a0 := by
        by_contra hne
        exact hno a0 ha0 a ha (Ne.symm hne) b0 hb0 b hb (Ne.symm hbb0) ⟨hE0, hEab⟩
      exact hno a0 ha0 a1 ha1 (Ne.symm ha10) b hb b0 hb0 hbb0 ⟨haa0 ▸ hEab, hb10 ▸ hEa1b1⟩

/-- A bipartite star on `H1 × H2` has at most `max H1.card H2.card` edges. -/
private lemma bip_star_crossEdges_le {G : SimpleGraph V} {H1 H2 : Finset V}
    (hno : ∀ a1 ∈ H1, ∀ a2 ∈ H1, a1 ≠ a2 → ∀ b1 ∈ H2, ∀ b2 ∈ H2, b1 ≠ b2 →
      ¬ (G.Adj a1 b1 ∧ G.Adj a2 b2)) :
    crossEdges G H1 H2 ≤ max H1.card H2.card := by
  rcases bip_no_two_disjoint_is_star hno with hempty | ⟨a0, ha0, hA⟩ | ⟨b0, hb0, hB⟩
  · have h0 : crossEdges G H1 H2 = 0 := by
      unfold crossEdges; rw [card_eq_zero, filter_eq_empty_iff]
      intro p hp hadj; exact hempty p.1 (mem_product.mp hp).1 p.2 (mem_product.mp hp).2 hadj
    omega
  · unfold crossEdges
    have hsub : ((H1 ×ˢ H2).filter fun p => G.Adj p.1 p.2) ⊆ H2.image (fun b => (a0, b)) := by
      intro p hp
      obtain ⟨hpm, hadj⟩ := mem_filter.mp hp
      have haEq := hA p.1 (mem_product.mp hpm).1 p.2 (mem_product.mp hpm).2 hadj
      exact mem_image.mpr ⟨p.2, (mem_product.mp hpm).2, Prod.ext haEq.symm rfl⟩
    have hle := (card_le_card hsub).trans card_image_le
    exact hle.trans (le_max_right _ _)
  · unfold crossEdges
    have hsub : ((H1 ×ˢ H2).filter fun p => G.Adj p.1 p.2) ⊆ H1.image (fun a => (a, b0)) := by
      intro p hp
      obtain ⟨hpm, hadj⟩ := mem_filter.mp hp
      have hbEq := hB p.1 (mem_product.mp hpm).1 p.2 (mem_product.mp hpm).2 hadj
      exact mem_image.mpr ⟨p.1, (mem_product.mp hpm).1, Prod.ext rfl hbEq.symm⟩
    have hle := (card_le_card hsub).trans card_image_le
    exact hle.trans (le_max_left _ _)

omit [DecidableEq V] in
/-- Extract `k` pairwise-distinct matched pairs from `A × B` whenever `k ≤ min A.card B.card`. -/
private lemma exists_k_matching {A B : Finset V} {k : ℕ} (hA : k ≤ A.card) (hB : k ≤ B.card) :
    ∃ (fa : Fin k → V) (fb : Fin k → V),
      Function.Injective fa ∧ Function.Injective fb ∧
      (∀ i, fa i ∈ A) ∧ (∀ i, fb i ∈ B) := by
  obtain ⟨A', hA'sub, hA'card⟩ := exists_subset_card_eq hA
  obtain ⟨B', hB'sub, hB'card⟩ := exists_subset_card_eq hB
  let eA : Fin k ≃ A' := (A'.equivFinOfCardEq hA'card).symm
  let eB : Fin k ≃ B' := (B'.equivFinOfCardEq hB'card).symm
  exact ⟨fun i => (eA i).1, fun i => (eB i).1,
    Subtype.val_injective.comp eA.injective, Subtype.val_injective.comp eB.injective,
    fun i => hA'sub (eA i).2, fun i => hB'sub (eB i).2⟩

/-- Cross matching of size 3 between disjoint `A, B ⊆ L1 ∪ L2` when `|A|, |B|, |(A∪B)∩L1|, |(A∪B)∩L2| >= 3`. -/
private lemma cross_matching_three {L1 L2 A B : Finset V}
    (h12 : Disjoint L1 L2) (hAB : Disjoint A B)
    (hAsub : A ⊆ L1 ∪ L2) (hBsub : B ⊆ L1 ∪ L2)
    (hA3 : 3 ≤ A.card) (hB3 : 3 ≤ B.card)
    (hL1_3 : 3 ≤ ((A ∪ B) ∩ L1).card) (hL2_3 : 3 ≤ ((A ∪ B) ∩ L2).card) :
    ∃ (a1 a2 a3 b1 b2 b3 : V),
      a1 ∈ A ∧ a2 ∈ A ∧ a3 ∈ A ∧ b1 ∈ B ∧ b2 ∈ B ∧ b3 ∈ B ∧
      a1 ≠ a2 ∧ a1 ≠ a3 ∧ a2 ≠ a3 ∧ b1 ≠ b2 ∧ b1 ≠ b3 ∧ b2 ≠ b3 ∧
      ((a1 ∈ L1 ∧ b1 ∈ L2) ∨ (a1 ∈ L2 ∧ b1 ∈ L1)) ∧
      ((a2 ∈ L1 ∧ b2 ∈ L2) ∨ (a2 ∈ L2 ∧ b2 ∈ L1)) ∧
      ((a3 ∈ L1 ∧ b3 ∈ L2) ∨ (a3 ∈ L2 ∧ b3 ∈ L1)) := by
  let A1 := A ∩ L1
  let A2 := A ∩ L2
  let B1 := B ∩ L1
  let B2 := B ∩ L2
  have hAsplit : A1.card + A2.card = A.card := by
    rw [← card_union_of_disjoint (h12.mono inter_subset_right inter_subset_right)]
    congr 1; ext x; simp only [mem_union, mem_inter]
    exact ⟨fun h => h.elim And.left And.left, fun hx => by
      rcases mem_union.mp (hAsub hx) with h1 | h2
      · exact Or.inl ⟨hx, h1⟩
      · exact Or.inr ⟨hx, h2⟩⟩
  have hBsplit : B1.card + B2.card = B.card := by
    rw [← card_union_of_disjoint (h12.mono inter_subset_right inter_subset_right)]
    congr 1; ext x; simp only [mem_union, mem_inter]
    exact ⟨fun h => h.elim And.left And.left, fun hx => by
      rcases mem_union.mp (hBsub hx) with h1 | h2
      · exact Or.inl ⟨hx, h1⟩
      · exact Or.inr ⟨hx, h2⟩⟩
  have hL1split : A1.card + B1.card = ((A ∪ B) ∩ L1).card := by
    rw [← card_union_of_disjoint (hAB.mono inter_subset_left inter_subset_left)]
    congr 1; ext x; simp only [mem_union, mem_inter]; tauto
  have hL2split : A2.card + B2.card = ((A ∪ B) ∩ L2).card := by
    rw [← card_union_of_disjoint (hAB.mono inter_subset_left inter_subset_left)]
    congr 1; ext x; simp only [mem_union, mem_inter]; tauto
  let k1 := min A1.card B2.card
  let k2 := min A2.card B1.card
  have hsum : 3 ≤ k1 + k2 := by dsimp only [k1, k2]; omega
  let m1 := min 3 k1
  let m2 := 3 - m1
  have hm1_le : m1 ≤ k1 := Nat.min_le_right 3 k1
  have hm2_le : m2 ≤ k2 := by dsimp only [m1, m2]; omega
  obtain ⟨fa1, fb1, hfa1, hfb1, hma1, hmb1⟩ := exists_k_matching
    (hm1_le.trans (Nat.min_le_left _ _)) (hm1_le.trans (Nat.min_le_right _ _))
  obtain ⟨fa2, fb2, hfa2, hfb2, hma2, hmb2⟩ := exists_k_matching
    (hm2_le.trans (Nat.min_le_left _ _)) (hm2_le.trans (Nat.min_le_right _ _))
  let fa : Fin 3 → V := fun i =>
    if hi : i.val < m1 then fa1 ⟨i.val, hi⟩ else fa2 ⟨i.val - m1, by have := i.isLt; dsimp only [m1, m2] at *; omega⟩
  let fb : Fin 3 → V := fun i =>
    if hi : i.val < m1 then fb1 ⟨i.val, hi⟩ else fb2 ⟨i.val - m1, by have := i.isLt; dsimp only [m1, m2] at *; omega⟩
  have hfa_inj : Function.Injective fa := by
    intro i j hEq; dsimp only [fa] at hEq
    split_ifs at hEq with hi hj hj
    · have hv := congrArg Fin.val (hfa1 hEq); dsimp only at hv; exact Fin.ext hv
    · exfalso
      have h1 := (mem_inter.mp (hma1 ⟨i.val, hi⟩)).2
      have h2 := (mem_inter.mp (hma2 ⟨j.val - m1, by have := j.isLt; dsimp only [m1, m2] at *; omega⟩)).2
      exact Finset.disjoint_left.mp h12 h1 (hEq ▸ h2)
    · exfalso
      have h1 := (mem_inter.mp (hma1 ⟨j.val, hj⟩)).2
      have h2 := (mem_inter.mp (hma2 ⟨i.val - m1, by have := i.isLt; dsimp only [m1, m2] at *; omega⟩)).2
      exact Finset.disjoint_left.mp h12 h1 (hEq.symm ▸ h2)
    · have hv := congrArg Fin.val (hfa2 hEq); dsimp only at hv; exact Fin.ext (by omega)
  have hfb_inj : Function.Injective fb := by
    intro i j hEq; dsimp only [fb] at hEq
    split_ifs at hEq with hi hj hj
    · have hv := congrArg Fin.val (hfb1 hEq); dsimp only at hv; exact Fin.ext hv
    · exfalso
      have h1 := (mem_inter.mp (hmb1 ⟨i.val, hi⟩)).2
      have h2 := (mem_inter.mp (hmb2 ⟨j.val - m1, by have := j.isLt; dsimp only [m1, m2] at *; omega⟩)).2
      exact Finset.disjoint_left.mp h12 h2 (hEq.symm ▸ h1)
    · exfalso
      have h1 := (mem_inter.mp (hmb1 ⟨j.val, hj⟩)).2
      have h2 := (mem_inter.mp (hmb2 ⟨i.val - m1, by have := i.isLt; dsimp only [m1, m2] at *; omega⟩)).2
      exact Finset.disjoint_left.mp h12 h2 (hEq ▸ h1)
    · have hv := congrArg Fin.val (hfb2 hEq); dsimp only at hv; exact Fin.ext (by omega)
  have hmemA : ∀ i : Fin 3, fa i ∈ A := fun i => by
    dsimp only [fa]; split_ifs
    · exact (mem_inter.mp (hma1 _)).1
    · exact (mem_inter.mp (hma2 _)).1
  have hmemB : ∀ i : Fin 3, fb i ∈ B := fun i => by
    dsimp only [fb]; split_ifs
    · exact (mem_inter.mp (hmb1 _)).1
    · exact (mem_inter.mp (hmb2 _)).1
  have hcross : ∀ i : Fin 3, (fa i ∈ L1 ∧ fb i ∈ L2) ∨ (fa i ∈ L2 ∧ fb i ∈ L1) := fun i => by
    dsimp only [fa, fb]; split_ifs
    · exact Or.inl ⟨(mem_inter.mp (hma1 _)).2, (mem_inter.mp (hmb1 _)).2⟩
    · exact Or.inr ⟨(mem_inter.mp (hma2 _)).2, (mem_inter.mp (hmb2 _)).2⟩
  exact ⟨fa 0, fa 1, fa 2, fb 0, fb 1, fb 2,
    hmemA 0, hmemA 1, hmemA 2, hmemB 0, hmemB 1, hmemB 2,
    fun h => (by decide : (0 : Fin 3) ≠ 1) (hfa_inj h),
    fun h => (by decide : (0 : Fin 3) ≠ 2) (hfa_inj h),
    fun h => (by decide : (1 : Fin 3) ≠ 2) (hfa_inj h),
    fun h => (by decide : (0 : Fin 3) ≠ 1) (hfb_inj h),
    fun h => (by decide : (0 : Fin 3) ≠ 2) (hfb_inj h),
    fun h => (by decide : (1 : Fin 3) ≠ 2) (hfb_inj h),
    hcross 0, hcross 1, hcross 2⟩

omit [DecidableEq V] in
/-- Pigeonhole: three disjoint edges in `R ∪ B` contain two disjoint edges of the same colour. -/
private lemma three_matching_two_same_color {R B : SimpleGraph V}
    {A Bset : Finset V} {a1 a2 a3 b1 b2 b3 : V}
    (ha1 : a1 ∈ A) (ha2 : a2 ∈ A) (ha3 : a3 ∈ A)
    (hb1 : b1 ∈ Bset) (hb2 : b2 ∈ Bset) (hb3 : b3 ∈ Bset)
    (h12a : a1 ≠ a2) (h13a : a1 ≠ a3) (h23a : a2 ≠ a3)
    (h12b : b1 ≠ b2) (h13b : b1 ≠ b3) (h23b : b2 ≠ b3)
    (he1 : R.Adj a1 b1 ∨ B.Adj a1 b1)
    (he2 : R.Adj a2 b2 ∨ B.Adj a2 b2)
    (he3 : R.Adj a3 b3 ∨ B.Adj a3 b3) :
    (∃ x1 x2 y1 y2, x1 ∈ A ∧ x2 ∈ A ∧ x1 ≠ x2 ∧ y1 ∈ Bset ∧ y2 ∈ Bset ∧ y1 ≠ y2 ∧
      R.Adj x1 y1 ∧ R.Adj x2 y2) ∨
    (∃ x1 x2 y1 y2, x1 ∈ A ∧ x2 ∈ A ∧ x1 ≠ x2 ∧ y1 ∈ Bset ∧ y2 ∈ Bset ∧ y1 ≠ y2 ∧
      B.Adj x1 y1 ∧ B.Adj x2 y2) := by
  rcases he1 with h1 | h1 <;> rcases he2 with h2 | h2 <;> rcases he3 with h3 | h3
  · exact Or.inl ⟨a1, a2, b1, b2, ha1, ha2, h12a, hb1, hb2, h12b, h1, h2⟩
  · exact Or.inl ⟨a1, a2, b1, b2, ha1, ha2, h12a, hb1, hb2, h12b, h1, h2⟩
  · exact Or.inl ⟨a1, a3, b1, b3, ha1, ha3, h13a, hb1, hb3, h13b, h1, h3⟩
  · exact Or.inr ⟨a2, a3, b2, b3, ha2, ha3, h23a, hb2, hb3, h23b, h2, h3⟩
  · exact Or.inl ⟨a2, a3, b2, b3, ha2, ha3, h23a, hb2, hb3, h23b, h2, h3⟩
  · exact Or.inr ⟨a1, a3, b1, b3, ha1, ha3, h13a, hb1, hb3, h13b, h1, h3⟩
  · exact Or.inr ⟨a1, a2, b1, b2, ha1, ha2, h12a, hb1, hb2, h12b, h1, h2⟩
  · exact Or.inr ⟨a1, a2, b1, b2, ha1, ha2, h12a, hb1, hb2, h12b, h1, h2⟩

omit [DecidableEq V] in
/-- Extract 2 distinct elements from a Finset of card `>= 2`. -/
private lemma extract_two {S : Finset V} (h : 2 ≤ S.card) :
    ∃ a b, a ∈ S ∧ b ∈ S ∧ a ≠ b := by
  obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp (by omega : 1 < S.card)
  exact ⟨a, b, ha, hb, hab⟩

/-- Extract 3 distinct elements from a Finset of card `>= 3`. -/
private lemma extract_three {S : Finset V} (h : 3 ≤ S.card) :
    ∃ a b c, a ∈ S ∧ b ∈ S ∧ c ∈ S ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  obtain ⟨a, ha⟩ := card_pos.mp (by omega : 0 < S.card)
  have h1 : 2 ≤ (S.erase a).card := by rw [card_erase_of_mem ha]; omega
  obtain ⟨b, c, hb, hc, hbc⟩ := extract_two h1
  exact ⟨a, b, c, ha, erase_subset _ _ hb, erase_subset _ _ hc,
    (mem_erase.mp hb).1.symm, (mem_erase.mp hc).1.symm, hbc⟩

/-- Extract 4 distinct elements from a Finset of card `>= 4`. -/
private lemma extract_four {S : Finset V} (h : 4 ≤ S.card) :
    ∃ a b c d, a ∈ S ∧ b ∈ S ∧ c ∈ S ∧ d ∈ S ∧
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  obtain ⟨a, ha⟩ := card_pos.mp (by omega : 0 < S.card)
  have h1 : 3 ≤ (S.erase a).card := by rw [card_erase_of_mem ha]; omega
  obtain ⟨b, c, d, hb, hc, hd, hbc, hbd, hcd⟩ := extract_three h1
  exact ⟨a, b, c, d, ha, erase_subset _ _ hb, erase_subset _ _ hc, erase_subset _ _ hd,
    (mem_erase.mp hb).1.symm, (mem_erase.mp hc).1.symm, (mem_erase.mp hd).1.symm, hbc, hbd, hcd⟩

end DenseHelpers

/-! ## Section 2: Two-Dummy Closures and Internal Bound `e_{R,B}(H) <= h + 1` (§4.1.1) -/

section InternalBound

variable {V : Type*} [DecidableEq V]

private def denseVec7 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 : α) : Fin 7 → α
  | ⟨0, _⟩ => a0 | ⟨1, _⟩ => a1 | ⟨2, _⟩ => a2 | ⟨3, _⟩ => a3
  | ⟨4, _⟩ => a4 | ⟨5, _⟩ => a5 | ⟨6, _⟩ => a6

private lemma dense_inj7 {α : Type*} {a0 a1 a2 a3 a4 a5 a6 : α}
    (h01 : a0 ≠ a1) (h02 : a0 ≠ a2) (h03 : a0 ≠ a3) (h04 : a0 ≠ a4) (h05 : a0 ≠ a5) (h06 : a0 ≠ a6)
    (h12 : a1 ≠ a2) (h13 : a1 ≠ a3) (h14 : a1 ≠ a4) (h15 : a1 ≠ a5) (h16 : a1 ≠ a6)
    (h23 : a2 ≠ a3) (h24 : a2 ≠ a4) (h25 : a2 ≠ a5) (h26 : a2 ≠ a6)
    (h34 : a3 ≠ a4) (h35 : a3 ≠ a5) (h36 : a3 ≠ a6)
    (h45 : a4 ≠ a5) (h46 : a4 ≠ a6) (h56 : a5 ≠ a6) :
    Function.Injective (denseVec7 a0 a1 a2 a3 a4 a5 a6) := by
  intro i j h; fin_cases i <;> fin_cases j <;> simp only [denseVec7] at h <;>
    first | rfl | exact (h01 h).elim | exact (h01 h.symm).elim | exact (h02 h).elim | exact (h02 h.symm).elim |
      exact (h03 h).elim | exact (h03 h.symm).elim | exact (h04 h).elim | exact (h04 h.symm).elim |
      exact (h05 h).elim | exact (h05 h.symm).elim | exact (h06 h).elim | exact (h06 h.symm).elim |
      exact (h12 h).elim | exact (h12 h.symm).elim | exact (h13 h).elim | exact (h13 h.symm).elim |
      exact (h14 h).elim | exact (h14 h.symm).elim | exact (h15 h).elim | exact (h15 h.symm).elim |
      exact (h16 h).elim | exact (h16 h.symm).elim | exact (h23 h).elim | exact (h23 h.symm).elim |
      exact (h24 h).elim | exact (h24 h.symm).elim | exact (h25 h).elim | exact (h25 h.symm).elim |
      exact (h26 h).elim | exact (h26 h.symm).elim | exact (h34 h).elim | exact (h34 h.symm).elim |
      exact (h35 h).elim | exact (h35 h.symm).elim | exact (h36 h).elim | exact (h36 h.symm).elim |
      exact (h45 h).elim | exact (h45 h.symm).elim | exact (h46 h).elim | exact (h46 h.symm).elim |
      exact (h56 h).elim | exact (h56 h.symm).elim

/-- Two-dummy-row bipartite relation on `(P ⊕ Fin 2) × S`. -/
private def denseAug2 (P : Finset V) {S : Finset V} (R : SimpleGraph V) (u1 v1 u2 v2 : S) :
    (P ⊕ Fin 2) → S → Prop
  | Sum.inl p, s => R.Adj p.1 s.1
  | Sum.inr ⟨0, _⟩, s => s = u1 ∨ s = v1
  | Sum.inr ⟨1, _⟩, s => s = u2 ∨ s = v2

omit [DecidableEq V] in
/-- Contract the two dummy rows in `HasBipCycle (denseAug2 P R u1 v1 u2 v2) 7` to get `cycleGraph 12 ⊑ R`. -/
private lemma denseAug2_cycle_to_c12 {R : SimpleGraph V} {P S : Finset V}
    (hP : P.card = 5) (hdisj : Disjoint P S)
    {u1 v1 u2 v2 : S} (hR1 : R.Adj u1.1 v1.1) (hR2 : R.Adj u2.1 v2.1)
    (hcyc : HasBipCycle (denseAug2 P R u1 v1 u2 v2) 7) :
    cycleGraph 12 ⊑ R := by
  obtain ⟨xs, ys, hxs, hys, hadj⟩ := hcyc
  have hcardSum : Fintype.card (P ⊕ Fin 2) = 7 := by
    rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_fin, hP]
  have hbij : Function.Bijective xs :=
    (Fintype.bijective_iff_injective_and_card xs).mpr ⟨hxs, by rw [Fintype.card_fin, hcardSum]⟩
  let mkBlk (x : P ⊕ Fin 2) (y : S) : List V := match x with | Sum.inl p => [p.1, y.1] | Sum.inr _ => [y.1]
  let blk (i : Fin 7) : List V := mkBlk (xs i) (ys i)
  let C : List V := blk 0 ++ blk 1 ++ blk 2 ++ blk 3 ++ blk 4 ++ blk 5 ++ blk 6
  have hmk_ne : ∀ (x : P ⊕ Fin 2) (y : S), mkBlk x y ≠ [] := fun x y => by cases x <;> simp [mkBlk]
  have hblk_ne : ∀ i : Fin 7, blk i ≠ [] := fun i => hmk_ne (xs i) (ys i)
  have hmk_last : ∀ (x : P ⊕ Fin 2) (y : S), (mkBlk x y).getLast (hmk_ne x y) = y.1 := fun x y => by cases x <;> rfl
  have hblk_last : ∀ i : Fin 7, (blk i).getLast (hblk_ne i) = (ys i).1 := fun i => hmk_last (xs i) (ys i)
  have hblk_len_sum : ∑ i : Fin 7, (blk i).length = 12 := by
    have hsplit : ∑ i : Fin 7, (blk i).length =
        ∑ i : Fin 7, (1 + if (xs i).isLeft then 1 else 0) :=
      sum_congr rfl fun i _ => by dsimp only [blk, mkBlk]; cases xs i <;> simp
    rw [hsplit, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one, ← card_filter]
    have hcardL : (univ.filter fun i : Fin 7 => (xs i).isLeft = true).card = 5 := by
      have hbijL : (univ : Finset P).card = (univ.filter fun i : Fin 7 => (xs i).isLeft = true).card := by
        refine card_bij (fun p _ => Function.surjInv hbij.2 (Sum.inl p)) ?_ ?_ ?_
        · intro p _; exact mem_filter.mpr ⟨mem_univ _, by rw [Function.surjInv_eq hbij.2]; rfl⟩
        · intro p1 _ p2 _ hEq
          have h := congrArg xs hEq
          rw [Function.surjInv_eq hbij.2, Function.surjInv_eq hbij.2] at h
          exact Sum.inl.inj h
        · intro i hi
          cases hx : xs i with
          | inr _ => exfalso; have := (mem_filter.mp hi).2; rw [hx] at this; exact Bool.noConfusion this
          | inl p =>
            refine ⟨p, mem_univ _, hxs ?_⟩
            rw [Function.surjInv_eq hbij.2, hx]
      rw [← hbijL, card_univ, Fintype.card_coe, hP]
    have hcardL' : (univ.filter fun i : Fin 7 => (xs i).isLeft).card = 5 := hcardL
    omega
  have hC_len : C.length = 12 := by
    have hsum' := hblk_len_sum
    rw [show (univ : Finset (Fin 7)) = {0, 1, 2, 3, 4, 5, 6} by decide] at hsum'
    simp only [sum_insert, mem_insert, mem_singleton, Fin.reduceEq, or_self, not_false_eq_true, sum_singleton] at hsum'
    simp only [C, List.length_append]; omega
  have hblk_nd : ∀ i : Fin 7, (blk i).Nodup := fun i => by
    dsimp only [blk, mkBlk]; cases xs i with
    | inr _ => exact List.nodup_singleton _
    | inl p =>
      rw [List.nodup_cons, List.mem_singleton]
      exact ⟨fun heq => Finset.disjoint_left.mp hdisj p.2 (heq ▸ (ys i).2), List.nodup_singleton _⟩
  have hblk_disj : ∀ i j : Fin 7, i ≠ j → ∀ x ∈ blk i, x ∉ blk j := by
    intro i j hij x hxi hxj
    dsimp only [blk, mkBlk] at hxi hxj
    cases hi : xs i with
    | inr _ =>
      rw [hi] at hxi; rw [List.mem_singleton.mp hxi] at hxj
      cases hj : xs j with
      | inr _ => rw [hj] at hxj; exact hij (hys (Subtype.ext (List.mem_singleton.mp hxj)))
      | inl pj =>
        rw [hj] at hxj; simp only [List.mem_cons, List.not_mem_nil, or_false] at hxj
        rcases hxj with h | h
        · exact Finset.disjoint_right.mp hdisj (ys i).2 (h ▸ pj.2)
        · exact hij (hys (Subtype.ext h))
    | inl pi =>
      rw [hi] at hxi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hxi
      cases hj : xs j with
      | inr _ =>
        rw [hj] at hxj; rw [List.mem_singleton.mp hxj] at hxi
        rcases hxi with h | h
        · exact Finset.disjoint_left.mp hdisj pi.2 (h.symm ▸ (ys j).2)
        · exact hij (hys (Subtype.ext h.symm))
      | inl pj =>
        rw [hj] at hxj; simp only [List.mem_cons, List.not_mem_nil, or_false] at hxj
        rcases hxi with rfl | rfl <;> rcases hxj with h | h
        · exact hij (hxs (hi.trans ((congrArg Sum.inl (Subtype.ext h)).trans hj.symm)))
        · exact Finset.disjoint_left.mp hdisj pi.2 (h ▸ (ys j).2)
        · exact Finset.disjoint_right.mp hdisj (ys i).2 (h ▸ pj.2)
        · exact hij (hys (Subtype.ext h))
  have hC_nd : C.Nodup := by
    have h01 : (blk 0 ++ blk 1).Nodup := List.nodup_append.mpr ⟨hblk_nd 0, hblk_nd 1, fun x hx y hy hEq => hblk_disj 0 1 (by decide) x hx (hEq ▸ hy)⟩
    have h02 : (blk 0 ++ blk 1 ++ blk 2).Nodup := List.nodup_append.mpr ⟨h01, hblk_nd 2, fun x hx y hy hEq => by
      rcases List.mem_append.mp hx with h | h; exact hblk_disj 0 2 (by decide) x h (hEq ▸ hy); exact hblk_disj 1 2 (by decide) x h (hEq ▸ hy)⟩
    have h03 : (blk 0 ++ blk 1 ++ blk 2 ++ blk 3).Nodup := List.nodup_append.mpr ⟨h02, hblk_nd 3, fun x hx y hy hEq => by
      rcases List.mem_append.mp hx with h | h
      · rcases List.mem_append.mp h with h' | h'; exact hblk_disj 0 3 (by decide) x h' (hEq ▸ hy); exact hblk_disj 1 3 (by decide) x h' (hEq ▸ hy)
      · exact hblk_disj 2 3 (by decide) x h (hEq ▸ hy)⟩
    have h04 : (blk 0 ++ blk 1 ++ blk 2 ++ blk 3 ++ blk 4).Nodup := List.nodup_append.mpr ⟨h03, hblk_nd 4, fun x hx y hy hEq => by
      rcases List.mem_append.mp hx with h | h
      · rcases List.mem_append.mp h with h1 | h1
        · rcases List.mem_append.mp h1 with h2 | h2; exact hblk_disj 0 4 (by decide) x h2 (hEq ▸ hy); exact hblk_disj 1 4 (by decide) x h2 (hEq ▸ hy)
        · exact hblk_disj 2 4 (by decide) x h1 (hEq ▸ hy)
      · exact hblk_disj 3 4 (by decide) x h (hEq ▸ hy)⟩
    have h05 : (blk 0 ++ blk 1 ++ blk 2 ++ blk 3 ++ blk 4 ++ blk 5).Nodup := List.nodup_append.mpr ⟨h04, hblk_nd 5, fun x hx y hy hEq => by
      rcases List.mem_append.mp hx with h | h
      · rcases List.mem_append.mp h with h1 | h1
        · rcases List.mem_append.mp h1 with h2 | h2
          · rcases List.mem_append.mp h2 with h3 | h3; exact hblk_disj 0 5 (by decide) x h3 (hEq ▸ hy); exact hblk_disj 1 5 (by decide) x h3 (hEq ▸ hy)
          · exact hblk_disj 2 5 (by decide) x h2 (hEq ▸ hy)
        · exact hblk_disj 3 5 (by decide) x h1 (hEq ▸ hy)
      · exact hblk_disj 4 5 (by decide) x h (hEq ▸ hy)⟩
    exact List.nodup_append.mpr ⟨h05, hblk_nd 6, fun x hx y hy hEq => by
      rcases List.mem_append.mp hx with h | h
      · rcases List.mem_append.mp h with h1 | h1
        · rcases List.mem_append.mp h1 with h2 | h2
          · rcases List.mem_append.mp h2 with h3 | h3
            · rcases List.mem_append.mp h3 with h4 | h4; exact hblk_disj 0 6 (by decide) x h4 (hEq ▸ hy); exact hblk_disj 1 6 (by decide) x h4 (hEq ▸ hy)
            · exact hblk_disj 2 6 (by decide) x h3 (hEq ▸ hy)
          · exact hblk_disj 3 6 (by decide) x h2 (hEq ▸ hy)
        · exact hblk_disj 4 6 (by decide) x h1 (hEq ▸ hy)
      · exact hblk_disj 5 6 (by decide) x h (hEq ▸ hy)⟩
  have hblk_ch : ∀ i : Fin 7, (blk i).IsChain R.Adj := fun i => by
    have h := (hadj i).1
    dsimp only [blk, mkBlk]; cases hi : xs i with
    | inr _ => exact List.isChain_singleton _
    | inl p => rw [hi] at h; exact List.isChain_cons_cons.mpr ⟨h, List.isChain_singleton _⟩
  have hblk_link : ∀ i : Fin 7,
      R.Adj ((blk i).getLast (hblk_ne i)) ((blk ⟨(i.val + 1) % 7, Nat.mod_lt _ (by decide)⟩).head (hblk_ne _)) := by
    intro i; rw [hblk_last i]
    let j : Fin 7 := ⟨(i.val + 1) % 7, Nat.mod_lt _ (by decide)⟩
    have hne_y : ys i ≠ ys j := fun heq => by
      have hv := congrArg Fin.val (hys heq); dsimp only [j] at hv; have := i.isLt; omega
    have h1 := (hadj i).2
    have h2 := (hadj j).1
    have hstep : ∀ (x : P ⊕ Fin 2), denseAug2 P R u1 v1 u2 v2 x (ys i) → denseAug2 P R u1 v1 u2 v2 x (ys j) →
        R.Adj (ys i).1 ((mkBlk x (ys j)).head (hmk_ne x (ys j))) := by
      intro x hx1 hx2
      cases x with
      | inl p => exact hx1.symm
      | inr d =>
        dsimp only [mkBlk, List.head_cons]
        fin_cases d
        · rcases hx1 with ha | ha <;> rcases hx2 with hb | hb
          · exact (hne_y (ha.trans hb.symm)).elim
          · rw [ha, hb]; exact hR1
          · rw [ha, hb]; exact hR1.symm
          · exact (hne_y (ha.trans hb.symm)).elim
        · rcases hx1 with ha | ha <;> rcases hx2 with hb | hb
          · exact (hne_y (ha.trans hb.symm)).elim
          · rw [ha, hb]; exact hR2
          · rw [ha, hb]; exact hR2.symm
          · exact (hne_y (ha.trans hb.symm)).elim
    exact hstep (xs j) h1 h2
  have happ_ch : ∀ (A1 A2 : List V) (h1 : A1 ≠ []) (h2 : A2 ≠ []),
      A1.IsChain R.Adj → A2.IsChain R.Adj → R.Adj (A1.getLast h1) (A2.head h2) → (A1 ++ A2).IsChain R.Adj := by
    intro A1 A2 h1 h2 hc1 hc2 hlink
    refine List.isChain_append.mpr ⟨hc1, hc2, fun x hx y hy => ?_⟩
    rw [List.getLast?_eq_some_getLast h1, Option.mem_def, Option.some.injEq] at hx
    rw [List.head?_eq_some_head h2, Option.mem_def, Option.some.injEq] at hy
    rw [← hx, ← hy]; exact hlink
  have hc01 : (blk 0 ++ blk 1).IsChain R.Adj :=
    happ_ch _ _ (hblk_ne 0) (hblk_ne 1) (hblk_ch 0) (hblk_ch 1) (hblk_link 0)
  have hc02 : (blk 0 ++ blk 1 ++ blk 2).IsChain R.Adj :=
    happ_ch _ _ (by simp [hblk_ne 0]) (hblk_ne 2) hc01 (hblk_ch 2) (by rw [List.getLast_append_of_ne_nil _ (hblk_ne 1)]; exact hblk_link 1)
  have hc03 : (blk 0 ++ blk 1 ++ blk 2 ++ blk 3).IsChain R.Adj :=
    happ_ch _ _ (by simp [hblk_ne 0]) (hblk_ne 3) hc02 (hblk_ch 3) (by rw [List.getLast_append_of_ne_nil _ (hblk_ne 2)]; exact hblk_link 2)
  have hc04 : (blk 0 ++ blk 1 ++ blk 2 ++ blk 3 ++ blk 4).IsChain R.Adj :=
    happ_ch _ _ (by simp [hblk_ne 0]) (hblk_ne 4) hc03 (hblk_ch 4) (by rw [List.getLast_append_of_ne_nil _ (hblk_ne 3)]; exact hblk_link 3)
  have hc05 : (blk 0 ++ blk 1 ++ blk 2 ++ blk 3 ++ blk 4 ++ blk 5).IsChain R.Adj :=
    happ_ch _ _ (by simp [hblk_ne 0]) (hblk_ne 5) hc04 (hblk_ch 5) (by rw [List.getLast_append_of_ne_nil _ (hblk_ne 4)]; exact hblk_link 4)
  have hC_ch : C.IsChain R.Adj :=
    happ_ch _ _ (by simp [hblk_ne 0]) (hblk_ne 6) hc05 (hblk_ch 6) (by rw [List.getLast_append_of_ne_nil _ (hblk_ne 5)]; exact hblk_link 5)
  have hC_wrap : R.Adj (C.getLast (by intro h; rw [h] at hC_len; simp at hC_len))
      (C.head (by intro h; rw [h] at hC_len; simp at hC_len)) := by
    have hlastC : C.getLast (by intro h; rw [h] at hC_len; simp at hC_len) = (blk 6).getLast (hblk_ne 6) := by
      dsimp only [C]; rw [List.getLast_append_of_ne_nil _ (hblk_ne 6)]
    have hheadC : C.head (by intro h; rw [h] at hC_len; simp at hC_len) = (blk 0).head (hblk_ne 0) := by
      dsimp only [C]
      rw [List.head_append_of_ne_nil (by simp [hblk_ne 0]), List.head_append_of_ne_nil (by simp [hblk_ne 0]),
          List.head_append_of_ne_nil (by simp [hblk_ne 0]), List.head_append_of_ne_nil (by simp [hblk_ne 0]),
          List.head_append_of_ne_nil (by simp [hblk_ne 0]), List.head_append_of_ne_nil (hblk_ne 0)]
    rw [hlastC, hheadC]; exact hblk_link 6
  exact cycle12_of_list C hC_len hC_nd hC_ch hC_wrap

/-- On `(P ⊕ Fin 2) × S` (`|P| = 5, |S| = 7`), complete `P × S` plus two distinct pairs `{u1, v1} ≠ {u2, v2}`
    for the two dummies always contains a `C_{14}`. -/
private lemma complete_with_2_dummies_has_cycle {P S : Finset V}
    (hP : P.card = 5) (hS : S.card = 7)
    {K : (P ⊕ Fin 2) → S → Prop} {u1 v1 u2 v2 : S}
    (huv1 : u1 ≠ v1) (huv2 : u2 ≠ v2) (hne12 : ({u1, v1} : Finset S) ≠ {u2, v2})
    (hfull : ∀ (p : P) (s : S), K (Sum.inl p) s)
    (hd0u : K (Sum.inr 0) u1) (hd0v : K (Sum.inr 0) v1)
    (hd1u : K (Sum.inr 1) u2) (hd1v : K (Sum.inr 1) v2) :
    HasBipCycle K 7 := by
  let eP : Fin 5 ≃ P := (P.equivFinOfCardEq hP).symm
  let p0 : P ⊕ Fin 2 := Sum.inl (eP 0)
  let p1 : P ⊕ Fin 2 := Sum.inl (eP 1)
  let p2 : P ⊕ Fin 2 := Sum.inl (eP 2)
  let p3 : P ⊕ Fin 2 := Sum.inl (eP 3)
  let p4 : P ⊕ Fin 2 := Sum.inl (eP 4)
  let d0 : P ⊕ Fin 2 := Sum.inr 0
  let d1 : P ⊕ Fin 2 := Sum.inr 1
  have hp_ne : ∀ i j : Fin 5, i ≠ j → (Sum.inl (eP i) : P ⊕ Fin 2) ≠ Sum.inl (eP j) :=
    fun i j hij h => hij (eP.injective (Sum.inl.inj h))
  -- Split into disjoint vs intersecting pairs `{u1, v1}`, `{u2, v2}`:
  by_cases hdisj : Disjoint ({u1, v1} : Finset S) {u2, v2}
  · have hu1u2 : u1 ≠ u2 := fun h => Finset.disjoint_left.mp hdisj (mem_insert_self _ _) (h ▸ mem_insert_self _ _)
    have hu1v2 : u1 ≠ v2 := fun h => Finset.disjoint_left.mp hdisj (mem_insert_self _ _) (h ▸ mem_insert_of_mem (mem_singleton_self _))
    have hv1u2 : v1 ≠ u2 := fun h => Finset.disjoint_left.mp hdisj (mem_insert_of_mem (mem_singleton_self _)) (h ▸ mem_insert_self _ _)
    have hv1v2 : v1 ≠ v2 := fun h => Finset.disjoint_left.mp hdisj (mem_insert_of_mem (mem_singleton_self _)) (h ▸ mem_insert_of_mem (mem_singleton_self _))
    let rest : Finset S := univ \ {u1, v1, u2, v2}
    have hrest : 3 ≤ rest.card := by
      have hsub : ({u1, v1, u2, v2} : Finset S) ⊆ univ := subset_univ _
      have hsd := card_sdiff_add_card_eq_card hsub
      have hle4 : ({u1, v1, u2, v2} : Finset S).card ≤ 4 := by
        calc ({u1, v1, u2, v2} : Finset S).card ≤ ({v1, u2, v2} : Finset S).card + 1 := card_insert_le _ _
          _ ≤ ({u2, v2} : Finset S).card + 1 + 1 := by linarith [card_insert_le v1 ({u2, v2} : Finset S)]
          _ ≤ 2 + 1 + 1 := by linarith [card_le_two (a := u2) (b := v2)]
      have huc : (univ : Finset S).card = 7 := by rw [card_univ, Fintype.card_coe, hS]
      change rest.card + _ = _ at hsd; omega
    obtain ⟨c0, c1, c2, hc0, hc1, hc2, h01, h02, h12⟩ := extract_three hrest
    have hnot : ∀ c ∈ rest, c ≠ u1 ∧ c ≠ v1 ∧ c ≠ u2 ∧ c ≠ v2 := fun c hc => by
      have hm := (mem_sdiff.mp hc).2
      simp only [mem_insert, mem_singleton, not_or] at hm
      exact ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2⟩
    have hc0n := hnot c0 hc0; have hc1n := hnot c1 hc1; have hc2n := hnot c2 hc2
    refine ⟨denseVec7 d0 p0 d1 p1 p2 p3 p4, denseVec7 v1 u2 v2 c0 c1 c2 u1, ?_, ?_, ?_⟩
    · exact dense_inj7 (by simp [d0, p0]) (by simp [d0, d1]) (by simp [d0, p1]) (by simp [d0, p2]) (by simp [d0, p3]) (by simp [d0, p4])
        (by simp [p0, d1]) (hp_ne 0 1 (by decide)) (hp_ne 0 2 (by decide)) (hp_ne 0 3 (by decide)) (hp_ne 0 4 (by decide))
        (by simp [d1, p1]) (by simp [d1, p2]) (by simp [d1, p3]) (by simp [d1, p4])
        (hp_ne 1 2 (by decide)) (hp_ne 1 3 (by decide)) (hp_ne 1 4 (by decide))
        (hp_ne 2 3 (by decide)) (hp_ne 2 4 (by decide)) (hp_ne 3 4 (by decide))
    · exact dense_inj7 hv1u2 hv1v2 hc0n.2.1.symm hc1n.2.1.symm hc2n.2.1.symm huv1.symm
        huv2 hc0n.2.2.1.symm hc1n.2.2.1.symm hc2n.2.2.1.symm hu1u2.symm
        hc0n.2.2.2.symm hc1n.2.2.2.symm hc2n.2.2.2.symm hu1v2.symm
        h01 h02 hc0n.1 h12 hc1n.1 hc2n.1
    · intro i; fin_cases i <;> simp only [denseVec7]
      · exact ⟨hd0v, hfull _ _⟩
      · exact ⟨hfull _ _, hd1u⟩
      · exact ⟨hd1v, hfull _ _⟩
      · exact ⟨hfull _ _, hfull _ _⟩
      · exact ⟨hfull _ _, hfull _ _⟩
      · exact ⟨hfull _ _, hfull _ _⟩
      · exact ⟨hfull _ _, hd0u⟩
  · -- Intersecting: extract common vertex `m` and two distinct other endpoints `a` (for `d0`), `b` (for `d1`).
    rw [Finset.not_disjoint_iff] at hdisj
    obtain ⟨m, hm1, hm2⟩ := hdisj
    have h1 : ∃ a : S, a ≠ m ∧ K d0 a ∧ K d0 m ∧ ({u1, v1} : Finset S) = {a, m} := by
      simp only [mem_insert, mem_singleton] at hm1
      rcases hm1 with hm | hm
      · exact ⟨v1, hm ▸ huv1.symm, hd0v, hm ▸ hd0u, by rw [hm, pair_comm]⟩
      · exact ⟨u1, hm ▸ huv1, hd0u, hm ▸ hd0v, by rw [hm]⟩
    have h2 : ∃ b : S, b ≠ m ∧ K d1 b ∧ K d1 m ∧ ({u2, v2} : Finset S) = {b, m} := by
      simp only [mem_insert, mem_singleton] at hm2
      rcases hm2 with hm | hm
      · exact ⟨v2, hm ▸ huv2.symm, hd1v, hm ▸ hd1u, by rw [hm, pair_comm]⟩
      · exact ⟨u2, hm ▸ huv2, hd1u, hm ▸ hd1v, by rw [hm]⟩
    obtain ⟨a, ham, hda, hdm0, heq1⟩ := h1
    obtain ⟨b, hbm, hdb, hdm1, heq2⟩ := h2
    have hab : a ≠ b := fun h => hne12 (by rw [heq1, heq2, h])
    let rest : Finset S := univ \ {a, m, b}
    have hrest : 4 ≤ rest.card := by
      have hsub : ({a, m, b} : Finset S) ⊆ univ := subset_univ _
      have hsd := card_sdiff_add_card_eq_card hsub
      have hle3 : ({a, m, b} : Finset S).card ≤ 3 := by
        calc ({a, m, b} : Finset S).card ≤ ({m, b} : Finset S).card + 1 := card_insert_le _ _
          _ ≤ 2 + 1 := by linarith [card_le_two (a := m) (b := b)]
      have huc : (univ : Finset S).card = 7 := by rw [card_univ, Fintype.card_coe, hS]
      change rest.card + _ = _ at hsd; omega
    obtain ⟨c0, c1, c2, c3, hc0, hc1, hc2, hc3, h01, h02, h03, h12, h13, h23⟩ := extract_four hrest
    have hnot : ∀ c ∈ rest, c ≠ a ∧ c ≠ m ∧ c ≠ b := fun c hc => by
      have hm := (mem_sdiff.mp hc).2; simp only [mem_insert, mem_singleton, not_or] at hm
      exact ⟨hm.1, hm.2.1, hm.2.2⟩
    have hc0n := hnot c0 hc0; have hc1n := hnot c1 hc1; have hc2n := hnot c2 hc2; have hc3n := hnot c3 hc3
    refine ⟨denseVec7 d0 d1 p0 p1 p2 p3 p4, denseVec7 m b c0 c1 c2 c3 a, ?_, ?_, ?_⟩
    · exact dense_inj7 (by simp [d0, d1]) (by simp [d0, p0]) (by simp [d0, p1]) (by simp [d0, p2]) (by simp [d0, p3]) (by simp [d0, p4])
        (by simp [d1, p0]) (by simp [d1, p1]) (by simp [d1, p2]) (by simp [d1, p3]) (by simp [d1, p4])
        (hp_ne 0 1 (by decide)) (hp_ne 0 2 (by decide)) (hp_ne 0 3 (by decide)) (hp_ne 0 4 (by decide))
        (hp_ne 1 2 (by decide)) (hp_ne 1 3 (by decide)) (hp_ne 1 4 (by decide))
        (hp_ne 2 3 (by decide)) (hp_ne 2 4 (by decide)) (hp_ne 3 4 (by decide))
    · exact dense_inj7 hbm.symm hc0n.2.1.symm hc1n.2.1.symm hc2n.2.1.symm hc3n.2.1.symm ham.symm
        hc0n.2.2.symm hc1n.2.2.symm hc2n.2.2.symm hc3n.2.2.symm hab.symm
        h01 h02 h03 hc0n.1 h12 h13 hc1n.1 h23 hc2n.1 hc3n.1
    · intro i; fin_cases i <;> simp only [denseVec7]
      · exact ⟨hdm0, hdm1⟩
      · exact ⟨hdb, hfull _ _⟩
      · exact ⟨hfull _ _, hfull _ _⟩
      · exact ⟨hfull _ _, hfull _ _⟩
      · exact ⟨hfull _ _, hfull _ _⟩
      · exact ⟨hfull _ _, hfull _ _⟩
      · exact ⟨hfull _ _, hda⟩

/-- On `(P ⊕ Fin 2) × S` (`|P| = 5, |S| = 7`), complete `(P \ {p0}) × S` plus `p0` on `{a0, b0}` and
    two disjoint dummy pairs `{u1, v1}, {u2, v2}` distinct from `{a0, b0}` always contains a `C_{14}`. -/
private lemma complete4_with_p0_and_2_dummies_has_cycle {P S : Finset V}
    (hP : P.card = 5) (hS : S.card = 7) (p0 : P)
    {K : (P ⊕ Fin 2) → S → Prop} {u1 v1 u2 v2 a0 b0 : S}
    (hab0 : a0 ≠ b0) (huv1 : u1 ≠ v1) (huv2 : u2 ≠ v2)
    (hdisj12 : Disjoint ({u1, v1} : Finset S) {u2, v2})
    (hne1 : ({a0, b0} : Finset S) ≠ {u1, v1})
    (hne2 : ({a0, b0} : Finset S) ≠ {u2, v2})
    (hfull : ∀ (p : P), p ≠ p0 → ∀ s : S, K (Sum.inl p) s)
    (hp0a : K (Sum.inl p0) a0) (hp0b : K (Sum.inl p0) b0)
    (hd0u : K (Sum.inr 0) u1) (hd0v : K (Sum.inr 0) v1)
    (hd1u : K (Sum.inr 1) u2) (hd1v : K (Sum.inr 1) v2) :
    HasBipCycle K 7 := by
  let P4 : Finset P := univ.erase p0
  have hP4 : P4.card = 4 := by rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_coe, hP]
  let eP : Fin 4 ≃ P4 := (P4.equivFinOfCardEq hP4).symm
  let r0 : P ⊕ Fin 2 := Sum.inl p0
  let r1 : P ⊕ Fin 2 := Sum.inl (eP 0).1
  let r2 : P ⊕ Fin 2 := Sum.inl (eP 1).1
  let r3 : P ⊕ Fin 2 := Sum.inl (eP 2).1
  let r4 : P ⊕ Fin 2 := Sum.inl (eP 3).1
  let d0 : P ⊕ Fin 2 := Sum.inr 0
  let d1 : P ⊕ Fin 2 := Sum.inr 1
  have hr_full : ∀ j : Fin 4, ∀ s : S, K (Sum.inl (eP j).1) s := fun j s =>
    hfull _ (mem_erase.mp (eP j).2).1 s
  have hr_ne0 : ∀ j : Fin 4, r0 ≠ Sum.inl (eP j).1 := fun j h =>
    (mem_erase.mp (eP j).2).1 (Sum.inl.inj h).symm
  have hr_ne : ∀ i j : Fin 4, i ≠ j → (Sum.inl (eP i).1 : P ⊕ Fin 2) ≠ Sum.inl (eP j).1 :=
    fun i j hij h => hij (eP.injective (Subtype.ext (Sum.inl.inj h)))
  have hu1u2 : u1 ≠ u2 := fun h => Finset.disjoint_left.mp hdisj12 (mem_insert_self _ _) (h ▸ mem_insert_self _ _)
  have hu1v2 : u1 ≠ v2 := fun h => Finset.disjoint_left.mp hdisj12 (mem_insert_self _ _) (h ▸ mem_insert_of_mem (mem_singleton_self _))
  have hv1u2 : v1 ≠ u2 := fun h => Finset.disjoint_left.mp hdisj12 (mem_insert_of_mem (mem_singleton_self _)) (h ▸ mem_insert_self _ _)
  have hv1v2 : v1 ≠ v2 := fun h => Finset.disjoint_left.mp hdisj12 (mem_insert_of_mem (mem_singleton_self _)) (h ▸ mem_insert_of_mem (mem_singleton_self _))
  let U : Finset S := {u1, v1, u2, v2}
  -- Helper for Case 2 (shared 1 vertex: `m` shared between `r0` and `da`, `y` is other end of `r0` outside `U`):
  have hcase2 : ∀ (da db : P ⊕ Fin 2) (x1 m x2 y2 y : S),
      da ≠ db → (da = d0 ∨ da = d1) → (db = d0 ∨ db = d1) →
      x1 ≠ m → x1 ≠ x2 → x1 ≠ y2 → x1 ≠ y →
      m ≠ x2 → m ≠ y2 → m ≠ y → x2 ≠ y2 → x2 ≠ y → y2 ≠ y →
      K da x1 → K da m → K r0 m → K r0 y → K db x2 → K db y2 →
      HasBipCycle K 7 := by
    intro da db x1 m x2 y2 y hdab hda hdb hx1m hx1x2 hx1y2 hx1y hmx2 hmy2 hmy hx2y2 hx2y hy2y
      hax1 ham hr0m hr0y hbx2 hby2
    let rest : Finset S := univ \ {x1, m, x2, y2, y}
    have hrest : 2 ≤ rest.card := by
      have hsub : ({x1, m, x2, y2, y} : Finset S) ⊆ univ := subset_univ _
      have hsd := card_sdiff_add_card_eq_card hsub
      have hle5 : ({x1, m, x2, y2, y} : Finset S).card ≤ 5 := by
        calc ({x1, m, x2, y2, y} : Finset S).card ≤ ({m, x2, y2, y} : Finset S).card + 1 := card_insert_le _ _
          _ ≤ ({x2, y2, y} : Finset S).card + 1 + 1 := by linarith [card_insert_le m ({x2, y2, y} : Finset S)]
          _ ≤ ({y2, y} : Finset S).card + 1 + 1 + 1 := by linarith [card_insert_le x2 ({y2, y} : Finset S)]
          _ ≤ 2 + 1 + 1 + 1 := by linarith [card_le_two (a := y2) (b := y)]
      have huc : (univ : Finset S).card = 7 := by rw [card_univ, Fintype.card_coe, hS]
      change rest.card + _ = _ at hsd; omega
    obtain ⟨c0, c1, hc0, hc1, h01⟩ := extract_two hrest
    have hnot : ∀ c ∈ rest, c ≠ x1 ∧ c ≠ m ∧ c ≠ x2 ∧ c ≠ y2 ∧ c ≠ y := fun c hc => by
      have hm := (mem_sdiff.mp hc).2; simp only [mem_insert, mem_singleton, not_or] at hm
      exact ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2⟩
    have hc0n := hnot c0 hc0; have hc1n := hnot c1 hc1
    have hd_ne_inl : ∀ (d : P ⊕ Fin 2) (p : P), (d = d0 ∨ d = d1) → d ≠ Sum.inl p := fun d p hd => by
      rcases hd with rfl | rfl <;> simp [d0, d1]
    refine ⟨denseVec7 da r0 r1 db r2 r3 r4, denseVec7 m y x2 y2 c0 c1 x1, ?_, ?_, ?_⟩
    · exact dense_inj7 (hd_ne_inl da p0 hda) (hd_ne_inl da _ hda) hdab (hd_ne_inl da _ hda) (hd_ne_inl da _ hda) (hd_ne_inl da _ hda)
        (hr_ne0 0) (hd_ne_inl db p0 hdb).symm (hr_ne0 1) (hr_ne0 2) (hr_ne0 3)
        (hd_ne_inl db _ hdb).symm (hr_ne 0 1 (by decide)) (hr_ne 0 2 (by decide)) (hr_ne 0 3 (by decide))
        (hd_ne_inl db _ hdb) (hd_ne_inl db _ hdb) (hd_ne_inl db _ hdb)
        (hr_ne 1 2 (by decide)) (hr_ne 1 3 (by decide)) (hr_ne 2 3 (by decide))
    · exact dense_inj7 hmy hmx2 hmy2 hc0n.2.1.symm hc1n.2.1.symm hx1m.symm
        hx2y.symm hy2y.symm hc0n.2.2.2.2.symm hc1n.2.2.2.2.symm hx1y.symm
        hx2y2 hc0n.2.2.1.symm hc1n.2.2.1.symm hx1x2.symm
        hc0n.2.2.2.1.symm hc1n.2.2.2.1.symm hx1y2.symm
        h01 hc0n.1 hc1n.1
    · intro i; fin_cases i <;> simp only [denseVec7]
      · exact ⟨ham, hr0m⟩
      · exact ⟨hr0y, hr_full 0 _⟩
      · exact ⟨hr_full 0 _, hbx2⟩
      · exact ⟨hby2, hr_full 1 _⟩
      · exact ⟨hr_full 1 _, hr_full 2 _⟩
      · exact ⟨hr_full 2 _, hr_full 3 _⟩
      · exact ⟨hr_full 3 _, hax1⟩
  -- Helper for Case 3 (`r0` connects one end `m1` of `d0` to one end `m2` of `d1`):
  have hcase3 : ∀ (x1 m1 m2 y2 : S),
      x1 ≠ m1 → x1 ≠ m2 → x1 ≠ y2 → m1 ≠ m2 → m1 ≠ y2 → m2 ≠ y2 →
      K d0 x1 → K d0 m1 → K r0 m1 → K r0 m2 → K d1 m2 → K d1 y2 →
      HasBipCycle K 7 := by
    intro x1 m1 m2 y2 hx1m1 hx1m2 hx1y2 hm1m2 hm1y2 hm2y2 hd0x hd0m hr0m1 hr0m2 hd1m hd1y
    let rest : Finset S := univ \ {x1, m1, m2, y2}
    have hrest : 3 ≤ rest.card := by
      have hsub : ({x1, m1, m2, y2} : Finset S) ⊆ univ := subset_univ _
      have hsd := card_sdiff_add_card_eq_card hsub
      have hle4 : ({x1, m1, m2, y2} : Finset S).card ≤ 4 := by
        calc ({x1, m1, m2, y2} : Finset S).card ≤ ({m1, m2, y2} : Finset S).card + 1 := card_insert_le _ _
          _ ≤ ({m2, y2} : Finset S).card + 1 + 1 := by linarith [card_insert_le m1 ({m2, y2} : Finset S)]
          _ ≤ 2 + 1 + 1 := by linarith [card_le_two (a := m2) (b := y2)]
      have huc : (univ : Finset S).card = 7 := by rw [card_univ, Fintype.card_coe, hS]
      change rest.card + _ = _ at hsd; omega
    obtain ⟨c0, c1, c2, hc0, hc1, hc2, h01, h02, h12⟩ := extract_three hrest
    have hnot : ∀ c ∈ rest, c ≠ x1 ∧ c ≠ m1 ∧ c ≠ m2 ∧ c ≠ y2 := fun c hc => by
      have hm := (mem_sdiff.mp hc).2; simp only [mem_insert, mem_singleton, not_or] at hm
      exact ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2⟩
    have hc0n := hnot c0 hc0; have hc1n := hnot c1 hc1; have hc2n := hnot c2 hc2
    refine ⟨denseVec7 d0 r0 d1 r1 r2 r3 r4, denseVec7 m1 m2 y2 c0 c1 c2 x1, ?_, ?_, ?_⟩
    · exact dense_inj7 (by simp [d0, r0]) (by simp [d0, d1]) (by simp [d0, r1]) (by simp [d0, r2]) (by simp [d0, r3]) (by simp [d0, r4])
        (by simp [r0, d1]) (hr_ne0 0) (hr_ne0 1) (hr_ne0 2) (hr_ne0 3)
        (by simp [d1, r1]) (by simp [d1, r2]) (by simp [d1, r3]) (by simp [d1, r4])
        (hr_ne 0 1 (by decide)) (hr_ne 0 2 (by decide)) (hr_ne 0 3 (by decide))
        (hr_ne 1 2 (by decide)) (hr_ne 1 3 (by decide)) (hr_ne 2 3 (by decide))
    · exact dense_inj7 hm1m2 hm1y2 hc0n.2.1.symm hc1n.2.1.symm hc2n.2.1.symm hx1m1.symm
        hm2y2 hc0n.2.2.1.symm hc1n.2.2.1.symm hc2n.2.2.1.symm hx1m2.symm
        hc0n.2.2.2.symm hc1n.2.2.2.symm hc2n.2.2.2.symm hx1y2.symm
        h01 h02 hc0n.1 h12 hc1n.1 hc2n.1
    · intro i; fin_cases i <;> simp only [denseVec7]
      · exact ⟨hd0m, hr0m1⟩
      · exact ⟨hr0m2, hd1m⟩
      · exact ⟨hd1y, hr_full 0 _⟩
      · exact ⟨hr_full 0 _, hr_full 1 _⟩
      · exact ⟨hr_full 1 _, hr_full 2 _⟩
      · exact ⟨hr_full 2 _, hr_full 3 _⟩
      · exact ⟨hr_full 3 _, hd0x⟩
  -- Now dispatch on membership of `a0, b0` in `U = {u1, v1, u2, v2}`:
  by_cases haU : a0 ∈ U <;> by_cases hbU : b0 ∈ U
  · -- Both `a0, b0 ∈ U`: since `{a0, b0} ≠ {u1, v1}` and `≠ {u2, v2}`, one is in `{u1, v1}` and one in `{u2, v2}`!
    simp only [U, mem_insert, mem_singleton] at haU hbU
    rcases haU with ha | ha | ha | ha <;> rcases hbU with hb | hb | hb | hb
    · exact (hab0 (ha.trans hb.symm)).elim
    · exact (hne1 (by rw [ha, hb])).elim
    · exact hcase3 v1 u1 u2 v2 huv1.symm hv1u2 hv1v2 hu1u2 hu1v2 huv2 hd0v hd0u (ha ▸ hp0a) (hb ▸ hp0b) hd1u hd1v
    · exact hcase3 v1 u1 v2 u2 huv1.symm hv1v2 hv1u2 hu1v2 hu1u2 huv2.symm hd0v hd0u (ha ▸ hp0a) (hb ▸ hp0b) hd1v hd1u
    · exact (hne1 (by rw [ha, hb, pair_comm])).elim
    · exact (hab0 (ha.trans hb.symm)).elim
    · exact hcase3 u1 v1 u2 v2 huv1 hu1u2 hu1v2 hv1u2 hv1v2 huv2 hd0u hd0v (ha ▸ hp0a) (hb ▸ hp0b) hd1u hd1v
    · exact hcase3 u1 v1 v2 u2 huv1 hu1v2 hu1u2 hv1v2 hv1u2 huv2.symm hd0u hd0v (ha ▸ hp0a) (hb ▸ hp0b) hd1v hd1u
    · exact hcase3 v1 u1 u2 v2 huv1.symm hv1u2 hv1v2 hu1u2 hu1v2 huv2 hd0v hd0u (hb ▸ hp0b) (ha ▸ hp0a) hd1u hd1v
    · exact hcase3 u1 v1 u2 v2 huv1 hu1u2 hu1v2 hv1u2 hv1v2 huv2 hd0u hd0v (hb ▸ hp0b) (ha ▸ hp0a) hd1u hd1v
    · exact (hab0 (ha.trans hb.symm)).elim
    · exact (hne2 (by rw [ha, hb])).elim
    · exact hcase3 v1 u1 v2 u2 huv1.symm hv1v2 hv1u2 hu1v2 hu1u2 huv2.symm hd0v hd0u (hb ▸ hp0b) (ha ▸ hp0a) hd1v hd1u
    · exact hcase3 u1 v1 v2 u2 huv1 hu1v2 hu1u2 hv1v2 hv1u2 huv2.symm hd0u hd0v (hb ▸ hp0b) (ha ▸ hp0a) hd1v hd1u
    · exact (hne2 (by rw [ha, hb, pair_comm])).elim
    · exact (hab0 (ha.trans hb.symm)).elim
  · -- `a0 ∈ U, b0 ∉ U`:
    have hb_not : b0 ≠ u1 ∧ b0 ≠ v1 ∧ b0 ≠ u2 ∧ b0 ≠ v2 := by
      simp only [U, mem_insert, mem_singleton, not_or] at hbU
      exact ⟨hbU.1, hbU.2.1, hbU.2.2.1, hbU.2.2.2⟩
    simp only [U, mem_insert, mem_singleton] at haU
    rcases haU with ha | ha | ha | ha
    · exact hcase2 d0 d1 v1 u1 u2 v2 b0 (by simp [d0, d1]) (Or.inl rfl) (Or.inr rfl)
        huv1.symm hv1u2 hv1v2 hb_not.2.1.symm hu1u2 hu1v2 hb_not.1.symm huv2 hb_not.2.2.1.symm hb_not.2.2.2.symm
        hd0v hd0u (ha ▸ hp0a) hp0b hd1u hd1v
    · exact hcase2 d0 d1 u1 v1 u2 v2 b0 (by simp [d0, d1]) (Or.inl rfl) (Or.inr rfl)
        huv1 hu1u2 hu1v2 hb_not.1.symm hv1u2 hv1v2 hb_not.2.1.symm huv2 hb_not.2.2.1.symm hb_not.2.2.2.symm
        hd0u hd0v (ha ▸ hp0a) hp0b hd1u hd1v
    · exact hcase2 d1 d0 v2 u2 u1 v1 b0 (by simp [d0, d1]) (Or.inr rfl) (Or.inl rfl)
        huv2.symm hu1v2.symm hv1v2.symm hb_not.2.2.2.symm hu1u2.symm hv1u2.symm hb_not.2.2.1.symm huv1 hb_not.1.symm hb_not.2.1.symm
        hd1v hd1u (ha ▸ hp0a) hp0b hd0u hd0v
    · exact hcase2 d1 d0 u2 v2 u1 v1 b0 (by simp [d0, d1]) (Or.inr rfl) (Or.inl rfl)
        huv2 hu1u2.symm hv1u2.symm hb_not.2.2.1.symm hu1v2.symm hv1v2.symm hb_not.2.2.2.symm huv1 hb_not.1.symm hb_not.2.1.symm
        hd1u hd1v (ha ▸ hp0a) hp0b hd0u hd0v
  · -- `a0 ∉ U, b0 ∈ U`:
    have ha_not : a0 ≠ u1 ∧ a0 ≠ v1 ∧ a0 ≠ u2 ∧ a0 ≠ v2 := by
      simp only [U, mem_insert, mem_singleton, not_or] at haU
      exact ⟨haU.1, haU.2.1, haU.2.2.1, haU.2.2.2⟩
    simp only [U, mem_insert, mem_singleton] at hbU
    rcases hbU with hb | hb | hb | hb
    · exact hcase2 d0 d1 v1 u1 u2 v2 a0 (by simp [d0, d1]) (Or.inl rfl) (Or.inr rfl)
        huv1.symm hv1u2 hv1v2 ha_not.2.1.symm hu1u2 hu1v2 ha_not.1.symm huv2 ha_not.2.2.1.symm ha_not.2.2.2.symm
        hd0v hd0u (hb ▸ hp0b) hp0a hd1u hd1v
    · exact hcase2 d0 d1 u1 v1 u2 v2 a0 (by simp [d0, d1]) (Or.inl rfl) (Or.inr rfl)
        huv1 hu1u2 hu1v2 ha_not.1.symm hv1u2 hv1v2 ha_not.2.1.symm huv2 ha_not.2.2.1.symm ha_not.2.2.2.symm
        hd0u hd0v (hb ▸ hp0b) hp0a hd1u hd1v
    · exact hcase2 d1 d0 v2 u2 u1 v1 a0 (by simp [d0, d1]) (Or.inr rfl) (Or.inl rfl)
        huv2.symm hu1v2.symm hv1v2.symm ha_not.2.2.2.symm hu1u2.symm hv1u2.symm ha_not.2.2.1.symm huv1 ha_not.1.symm ha_not.2.1.symm
        hd1v hd1u (hb ▸ hp0b) hp0a hd0u hd0v
    · exact hcase2 d1 d0 u2 v2 u1 v1 a0 (by simp [d0, d1]) (Or.inr rfl) (Or.inl rfl)
        huv2 hu1u2.symm hv1u2.symm ha_not.2.2.1.symm hu1v2.symm hv1v2.symm ha_not.2.2.2.symm huv1 ha_not.1.symm ha_not.2.1.symm
        hd1u hd1v (hb ▸ hp0b) hp0a hd0u hd0v
  · -- Case 1: Both `a0, b0 ∉ U`!
    have ha_not : a0 ≠ u1 ∧ a0 ≠ v1 ∧ a0 ≠ u2 ∧ a0 ≠ v2 := by
      simp only [U, mem_insert, mem_singleton, not_or] at haU
      exact ⟨haU.1, haU.2.1, haU.2.2.1, haU.2.2.2⟩
    have hb_not : b0 ≠ u1 ∧ b0 ≠ v1 ∧ b0 ≠ u2 ∧ b0 ≠ v2 := by
      simp only [U, mem_insert, mem_singleton, not_or] at hbU
      exact ⟨hbU.1, hbU.2.1, hbU.2.2.1, hbU.2.2.2⟩
    let rest : Finset S := univ \ {u1, v1, u2, v2, a0, b0}
    have hrest : 1 ≤ rest.card := by
      have hsub : ({u1, v1, u2, v2, a0, b0} : Finset S) ⊆ univ := subset_univ _
      have hsd := card_sdiff_add_card_eq_card hsub
      have hle6 : ({u1, v1, u2, v2, a0, b0} : Finset S).card ≤ 6 := by
        calc ({u1, v1, u2, v2, a0, b0} : Finset S).card ≤ ({v1, u2, v2, a0, b0} : Finset S).card + 1 := card_insert_le _ _
          _ ≤ ({u2, v2, a0, b0} : Finset S).card + 1 + 1 := by linarith [card_insert_le v1 ({u2, v2, a0, b0} : Finset S)]
          _ ≤ ({v2, a0, b0} : Finset S).card + 1 + 1 + 1 := by linarith [card_insert_le u2 ({v2, a0, b0} : Finset S)]
          _ ≤ ({a0, b0} : Finset S).card + 1 + 1 + 1 + 1 := by linarith [card_insert_le v2 ({a0, b0} : Finset S)]
          _ ≤ 2 + 1 + 1 + 1 + 1 := by linarith [card_le_two (a := a0) (b := b0)]
      have huc : (univ : Finset S).card = 7 := by rw [card_univ, Fintype.card_coe, hS]
      change rest.card + _ = _ at hsd; omega
    obtain ⟨c0, hc0⟩ := card_pos.mp hrest
    have hc0n : c0 ≠ u1 ∧ c0 ≠ v1 ∧ c0 ≠ u2 ∧ c0 ≠ v2 ∧ c0 ≠ a0 ∧ c0 ≠ b0 := by
      have hm := (mem_sdiff.mp hc0).2; simp only [mem_insert, mem_singleton, not_or] at hm
      exact ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2⟩
    refine ⟨denseVec7 d0 r1 d1 r2 r0 r3 r4, denseVec7 v1 u2 v2 a0 b0 c0 u1, ?_, ?_, ?_⟩
    · exact dense_inj7 (by simp [d0, r1]) (by simp [d0, d1]) (by simp [d0, r2]) (by simp [d0, r0]) (by simp [d0, r3]) (by simp [d0, r4])
        (by simp [r1, d1]) (hr_ne 0 1 (by decide)) (hr_ne0 0).symm (hr_ne 0 2 (by decide)) (hr_ne 0 3 (by decide))
        (by simp [d1, r2]) (by simp [d1, r0]) (by simp [d1, r3]) (by simp [d1, r4])
        (hr_ne0 1).symm (hr_ne 1 2 (by decide)) (hr_ne 1 3 (by decide))
        (hr_ne0 2) (hr_ne0 3) (hr_ne 2 3 (by decide))
    · exact dense_inj7 hv1u2 hv1v2 ha_not.2.1.symm hb_not.2.1.symm hc0n.2.1.symm huv1.symm
        huv2 ha_not.2.2.1.symm hb_not.2.2.1.symm hc0n.2.2.1.symm hu1u2.symm
        ha_not.2.2.2.symm hb_not.2.2.2.symm hc0n.2.2.2.1.symm hu1v2.symm
        hab0 hc0n.2.2.2.2.1.symm ha_not.1 hc0n.2.2.2.2.2.symm hb_not.1 hc0n.1
    · intro i; fin_cases i <;> simp only [denseVec7]
      · exact ⟨hd0v, hr_full 0 _⟩
      · exact ⟨hr_full 0 _, hd1u⟩
      · exact ⟨hd1v, hr_full 1 _⟩
      · exact ⟨hr_full 1 _, hp0a⟩
      · exact ⟨hp0b, hr_full 2 _⟩
      · exact ⟨hr_full 2 _, hr_full 3 _⟩
      · exact ⟨hr_full 3 _, hd0u⟩

/-- Case 2 of §1.1: if `|H| >= 8`, every `h ∈ H` sees `>= 2` rows of `P` in red, and every `p ∈ P`
    misses either `<= 1` label of `H` or precisely the shared pair `{a0, b0}`, then `edgeCountIn R H <= 1`. -/
private lemma red_internal_le_1_shared_miss_pair {R : SimpleGraph V} {P H : Finset V}
    (hP : P.card = 5) (hH : 8 ≤ H.card) (hPH_disj : Disjoint P H)
    (hHdegP : ∀ h ∈ H, 2 ≤ (P.filter (R.Adj h)).card)
    (hnoR : ¬ (cycleGraph 12 ⊑ R))
    {a0 b0 : V} (ha0 : a0 ∈ H) (hb0 : b0 ∈ H) (_hab0 : a0 ≠ b0)
    (hpat : ∀ p ∈ P, (H.filter fun h => ¬ R.Adj p h).card ≤ 1 ∨
      H.filter (fun h => ¬ R.Adj p h) = {a0, b0}) :
    edgeCountIn R H ≤ 1 := by
  by_contra hgt1
  have hmul := two_mul_edgeCountIn R H
  have hge4 : 4 ≤ ((H ×ˢ H).filter fun p => R.Adj p.1 p.2).card := by
    change 4 ≤ orderedEdgesIn R H; omega
  obtain ⟨⟨u1, v1⟩, h1M⟩ := card_pos.mp (by omega : 0 < ((H ×ˢ H).filter fun p => R.Adj p.1 p.2).card)
  have h1P := mem_filter.mp h1M; dsimp only at h1P
  have hu1 : u1 ∈ H := (mem_product.mp h1P.1).1; have hv1 : v1 ∈ H := (mem_product.mp h1P.1).2
  have hR1 : R.Adj u1 v1 := h1P.2
  have hsub2 : ({(u1, v1), (v1, u1)} : Finset (V × V)) ⊆ (H ×ˢ H).filter fun p => R.Adj p.1 p.2 := by
    intro p hp; simp only [mem_insert, mem_singleton] at hp; rcases hp with rfl | rfl
    · exact mem_filter.mpr ⟨mem_product.mpr ⟨hu1, hv1⟩, hR1⟩
    · exact mem_filter.mpr ⟨mem_product.mpr ⟨hv1, hu1⟩, hR1.symm⟩
  obtain ⟨⟨u2, v2⟩, h2M⟩ := card_pos.mp (by
    have hsd := card_sdiff_add_card_eq_card hsub2
    have hle2 : ({(u1, v1), (v1, u1)} : Finset (V × V)).card ≤ 2 := card_le_two
    omega : 0 < (((H ×ˢ H).filter fun p => R.Adj p.1 p.2) \ {(u1, v1), (v1, u1)}).card)
  have h2P := mem_filter.mp (mem_sdiff.mp h2M).1; dsimp only at h2P
  have hu2 : u2 ∈ H := (mem_product.mp h2P.1).1; have hv2 : v2 ∈ H := (mem_product.mp h2P.1).2
  have hR2 : R.Adj u2 v2 := h2P.2
  have hne12 : ({u1, v1} : Finset V) ≠ {u2, v2} := fun hEq => by
    have hnot := (mem_sdiff.mp h2M).2; simp only [mem_insert, mem_singleton, not_or] at hnot
    have hu2in : u2 ∈ ({u1, v1} : Finset V) := hEq ▸ mem_insert_self _ _
    have hv2in : v2 ∈ ({u1, v1} : Finset V) := hEq ▸ mem_insert_of_mem (mem_singleton_self _)
    simp only [mem_insert, mem_singleton] at hu2in hv2in
    rcases hu2in with h1 | h1 <;> rcases hv2in with h2 | h2
    · exact hR2.ne (h1.trans h2.symm)
    · exact hnot.1 (Prod.ext h1 h2)
    · exact hnot.2 (Prod.ext h1 h2)
    · exact hR2.ne (h1.trans h2.symm)
  let ends : Finset V := {u1, v1, u2, v2}
  -- If `a0 ∉ ends` or `b0 ∉ ends`, omit that vertex to get `H'` of size `>= 7` where every `p ∈ P` misses `<= 1`!
  have homit : ∀ x ∈ H, x ∉ ends → (x = a0 ∨ x = b0) → False := by
    intro x hxH hxE hxab
    let H' := H.erase x
    have hH' : 7 ≤ H'.card := by rw [card_erase_of_mem hxH]; omega
    have hreg' : ∀ p ∈ P, (H'.filter fun h => ¬ R.Adj p h).card ≤ 1 := by
      intro p hp
      rcases hpat p hp with h1 | h2
      · exact (card_le_card fun h hh => mem_filter.mpr ⟨erase_subset _ _ (mem_filter.mp hh).1, (mem_filter.mp hh).2⟩).trans h1
      · have hsub' : (H'.filter fun h => ¬ R.Adj p h) ⊆ ({a0, b0} : Finset V).erase x := by
          intro h hh
          have hmem := mem_filter.mp hh
          have hin : h ∈ ({a0, b0} : Finset V) := h2 ▸ mem_filter.mpr ⟨erase_subset _ _ hmem.1, hmem.2⟩
          exact mem_erase.mpr ⟨(mem_erase.mp hmem.1).1, hin⟩
        have hxpair : x ∈ ({a0, b0} : Finset V) := by
          rcases hxab with rfl | rfl; exact mem_insert_self _ _; exact mem_insert_of_mem (mem_singleton_self _)
        have hle := card_le_card hsub'
        rw [card_erase_of_mem hxpair] at hle
        have hle2 : ({a0, b0} : Finset V).card ≤ 2 := card_le_two
        omega
    obtain ⟨p5, hp5⟩ := card_pos.mp (by omega : 0 < P.card)
    have hdeg4 : 4 ≤ (H'.filter (R.Adj p5)).card := by
      have hp := Finset.card_filter_add_card_filter_not (s := H') (p := R.Adj p5)
      have := hreg' p5 hp5; omega
    have hle1 := red_internal_le_1_of_4_reg_and_deg4 hP hH' (hPH_disj.mono_right (erase_subset _ _))
      (fun h hh => hHdegP h (erase_subset _ _ hh)) hnoR hp5 (fun p hp _ => hreg' p hp) hdeg4
    have hm1 : u1 ∈ H' := mem_erase.mpr ⟨fun h => hxE (h ▸ mem_insert_self _ _), hu1⟩
    have hm2 : v1 ∈ H' := mem_erase.mpr ⟨fun h => hxE (h ▸ mem_insert_of_mem (mem_insert_self _ _)), hv1⟩
    have hm3 : u2 ∈ H' := mem_erase.mpr ⟨fun h => hxE (h ▸ mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))), hu2⟩
    have hm4 : v2 ∈ H' := mem_erase.mpr ⟨fun h => hxE (h ▸ mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))), hv2⟩
    have h4sub : ({(u1, v1), (v1, u1), (u2, v2), (v2, u2)} : Finset (V × V)) ⊆ (H' ×ˢ H').filter fun p => R.Adj p.1 p.2 := by
      intro q hq; simp only [mem_insert, mem_singleton] at hq
      rcases hq with rfl | rfl | rfl | rfl
      · exact mem_filter.mpr ⟨mem_product.mpr ⟨hm1, hm2⟩, hR1⟩
      · exact mem_filter.mpr ⟨mem_product.mpr ⟨hm2, hm1⟩, hR1.symm⟩
      · exact mem_filter.mpr ⟨mem_product.mpr ⟨hm3, hm4⟩, hR2⟩
      · exact mem_filter.mpr ⟨mem_product.mpr ⟨hm4, hm3⟩, hR2.symm⟩
    have h4card : ({(u1, v1), (v1, u1), (u2, v2), (v2, u2)} : Finset (V × V)).card = 4 := by
      have hne_a : (u1, v1) ≠ (v1, u1) := fun h => hR1.ne (Prod.mk.inj h).1
      have hne_b : (u2, v2) ≠ (v2, u2) := fun h => hR2.ne (Prod.mk.inj h).1
      have hne_13 : (u1, v1) ≠ (u2, v2) := fun h => hne12 (by rw [(Prod.mk.inj h).1, (Prod.mk.inj h).2])
      have hne_14 : (u1, v1) ≠ (v2, u2) := fun h => hne12 (by rw [(Prod.mk.inj h).1, (Prod.mk.inj h).2, pair_comm])
      have hne_23 : (v1, u1) ≠ (u2, v2) := fun h => hne12 (by rw [← (Prod.mk.inj h).1, ← (Prod.mk.inj h).2, pair_comm])
      have hne_24 : (v1, u1) ≠ (v2, u2) := fun h => hne12 (by rw [← (Prod.mk.inj h).1, ← (Prod.mk.inj h).2])
      rw [card_insert_of_notMem (by simp [hne_a, hne_13, hne_14]),
          card_insert_of_notMem (by simp [hne_23, hne_24]),
          card_pair hne_b]
    have hle := card_le_card h4sub
    rw [h4card] at hle
    have h2 := two_mul_edgeCountIn R H'
    change 4 ≤ orderedEdgesIn R H' at hle; omega
  by_cases haE : a0 ∈ ends
  · by_cases hbE : b0 ∈ ends
    · -- Both `a0, b0 ∈ ends`: pick 7-subset `S ⊆ H` containing `ends`, run `7 × 7` closure on `denseAug2`!
      have hends_sub : ends ⊆ H := by
        intro x hx; simp only [ends, mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> assumption
      have hends_le : ends.card ≤ 4 := by
        calc ends.card ≤ ({v1, u2, v2} : Finset V).card + 1 := card_insert_le _ _
          _ ≤ ({u2, v2} : Finset V).card + 1 + 1 := by linarith [card_insert_le v1 ({u2, v2} : Finset V)]
          _ ≤ 2 + 1 + 1 := by linarith [card_le_two (a := u2) (b := v2)]
      obtain ⟨T, hTsub, hTcard⟩ := exists_subset_card_eq (show 7 - ends.card ≤ (H \ ends).card by
        have := card_sdiff_add_card_eq_card hends_sub; omega)
      let S := ends ∪ T
      have hSsub : S ⊆ H := union_subset hends_sub (hTsub.trans sdiff_subset)
      have hScard : S.card = 7 := by
        rw [card_union_of_disjoint (Finset.disjoint_left.mpr fun x hxE hxT => (mem_sdiff.mp (hTsub hxT)).2 hxE), hTcard]
        omega
      have hu1S : u1 ∈ S := mem_union_left _ (mem_insert_self _ _)
      have hv1S : v1 ∈ S := mem_union_left _ (mem_insert_of_mem (mem_insert_self _ _))
      have hu2S : u2 ∈ S := mem_union_left _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))
      have hv2S : v2 ∈ S := mem_union_left _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))))
      let u1s : S := ⟨u1, hu1S⟩; let v1s : S := ⟨v1, hv1S⟩
      let u2s : S := ⟨u2, hu2S⟩; let v2s : S := ⟨v2, hv2S⟩
      have hnoC : ¬ HasBipCycle (denseAug2 P R u1s v1s u2s v2s) 7 := fun hc =>
        hnoR (denseAug2_cycle_to_c12 hP (hPH_disj.mono_right hSsub) hR1 hR2 hc)
      have hcardA : Fintype.card (P ⊕ Fin 2) = 7 := by rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_fin, hP]
      have hcardB : Fintype.card S = 7 := by rw [Fintype.card_coe, hScard]
      obtain ⟨K, hRK, hnoK, hcl⟩ := exists_maximal_bip_no_cycle (k := 7) (by decide) hcardA hcardB
        (denseAug2 P R u1s v1s u2s v2s) hnoC
      -- Every `s : S` has `deg_K(s) >= 2` (and `>= 3` if `s.1 ∈ ends`!).
      have hds_ge2 : ∀ s : S, 2 ≤ (univ.filter fun a : P ⊕ Fin 2 => K a s).card := fun s =>
        (hHdegP s.1 (hSsub s.2)).trans (card_le_card_of_injOn
          (fun p => if hp : p ∈ P then Sum.inl ⟨p, hp⟩ else Sum.inr 0)
          (fun p hp => by
            obtain ⟨hpP, hRp⟩ := mem_filter.mp (mem_coe.mp hp)
            rw [mem_coe]; dsimp only; rw [dite_eq_left hpP]
            exact mem_filter.mpr ⟨mem_univ _, hRK (Sum.inl ⟨p, hpP⟩) s hRp.symm⟩)
          (fun p1 hp1 p2 hp2 hEq => by
            dsimp only at hEq
            rw [dite_eq_left (mem_filter.mp (mem_coe.mp hp1)).1, dite_eq_left (mem_filter.mp (mem_coe.mp hp2)).1] at hEq
            exact congrArg Subtype.val (Sum.inl.inj hEq)))
      have hds_ge3 : ∀ s : S, s.1 ∈ ends → 3 ≤ (univ.filter fun a : P ⊕ Fin 2 => K a s).card := by
        intro s hsE
        have hPset : (P.filter (R.Adj s.1)).image (fun p => if hp : p ∈ P then Sum.inl ⟨p, hp⟩ else (Sum.inr 0 : P ⊕ Fin 2)) ⊆
            univ.filter fun a : P ⊕ Fin 2 => K a s := by
          intro a ha; obtain ⟨p, hp, rfl⟩ := mem_image.mp ha
          obtain ⟨hpP, hRp⟩ := mem_filter.mp hp; rw [dite_eq_left hpP]
          exact mem_filter.mpr ⟨mem_univ _, hRK (Sum.inl ⟨p, hpP⟩) s hRp.symm⟩
        have hPcard : 2 ≤ ((P.filter (R.Adj s.1)).image (fun p => if hp : p ∈ P then Sum.inl ⟨p, hp⟩ else (Sum.inr 0 : P ⊕ Fin 2))).card := by
          rw [card_image_of_injOn (fun p1 hp1 p2 hp2 hEq => by
            rw [dite_eq_left (mem_filter.mp hp1).1, dite_eq_left (mem_filter.mp hp2).1] at hEq
            exact congrArg Subtype.val (Sum.inl.inj hEq))]
          exact hHdegP s.1 (hSsub s.2)
        have hex_d : ∃ d : Fin 2, K (Sum.inr d) s := by
          simp only [ends, mem_insert, mem_singleton] at hsE
          rcases hsE with h | h | h | h
          · exact ⟨0, hRK (Sum.inr 0) s (Or.inl (Subtype.ext h))⟩
          · exact ⟨0, hRK (Sum.inr 0) s (Or.inr (Subtype.ext h))⟩
          · exact ⟨1, hRK (Sum.inr 1) s (Or.inl (Subtype.ext h))⟩
          · exact ⟨1, hRK (Sum.inr 1) s (Or.inr (Subtype.ext h))⟩
        obtain ⟨d, hd⟩ := hex_d
        have hnot : (Sum.inr d : P ⊕ Fin 2) ∉ (P.filter (R.Adj s.1)).image
            (fun p => if hp : p ∈ P then Sum.inl ⟨p, hp⟩ else (Sum.inr 0 : P ⊕ Fin 2)) := by
          intro hm; obtain ⟨p, hp, hEq⟩ := mem_image.mp hm
          rw [dite_eq_left (mem_filter.mp hp).1] at hEq; cases hEq
        have hsub : insert (Sum.inr d : P ⊕ Fin 2) ((P.filter (R.Adj s.1)).image
            (fun p => if hp : p ∈ P then Sum.inl ⟨p, hp⟩ else (Sum.inr 0 : P ⊕ Fin 2))) ⊆
            univ.filter fun a : P ⊕ Fin 2 => K a s :=
          insert_subset (mem_filter.mpr ⟨mem_univ _, hd⟩) hPset
        have hle := card_le_card hsub; rw [card_insert_of_notMem hnot] at hle; omega
      have hdp_miss : ∀ p : P, (S.filter (R.Adj p.1)).card ≤ (univ.filter (K (Sum.inl p))).card := fun p =>
        card_le_card_of_injOn (fun x => if hx : x ∈ S then ⟨x, hx⟩ else u1s)
          (fun x hx => by
            obtain ⟨hxS, hRx⟩ := mem_filter.mp (mem_coe.mp hx)
            rw [mem_coe]; dsimp only; rw [dite_eq_left hxS]
            exact mem_filter.mpr ⟨mem_univ _, hRK (Sum.inl p) ⟨x, hxS⟩ hRx⟩)
          (fun x1 hx1 x2 hx2 hEq => by
            dsimp only at hEq
            rw [dite_eq_left (mem_filter.mp (mem_coe.mp hx1)).1, dite_eq_left (mem_filter.mp (mem_coe.mp hx2)).1] at hEq
            exact congrArg Subtype.val hEq)
      -- Every `(Sum.inl p, s)` fills in `K`!
      have hall : ∀ (p : P) (s : S), K (Sum.inl p) s := by
        intro p s; by_contra hnot
        have hle := hcl (Sum.inl p) s hnot
        have hdp := hdp_miss p
        have hpart := Finset.card_filter_add_card_filter_not (s := S) (p := R.Adj p.1)
        rw [hScard] at hpart
        rcases hpat p.1 p.2 with h1 | h2
        · have hm1 : (S.filter fun x => ¬ R.Adj p.1 x).card ≤ 1 :=
            (card_le_card fun x hx => mem_filter.mpr ⟨hSsub (mem_filter.mp hx).1, (mem_filter.mp hx).2⟩).trans h1
          have := hds_ge2 s; omega
        · have hms : s.1 ∈ ({a0, b0} : Finset V) := by
            have hnR : ¬ R.Adj p.1 s.1 := fun hR => hnot (hRK (Sum.inl p) s hR)
            exact h2 ▸ mem_filter.mpr ⟨hSsub s.2, hnR⟩
          have hsE : s.1 ∈ ends := by
            simp only [mem_insert, mem_singleton] at hms
            rcases hms with h | h; exact h ▸ haE; exact h ▸ hbE
          have hm2 : (S.filter fun x => ¬ R.Adj p.1 x).card ≤ 2 := by
            have hle' := card_le_card (show S.filter (fun x => ¬ R.Adj p.1 x) ⊆ H.filter (fun x => ¬ R.Adj p.1 x) from
              fun x hx => mem_filter.mpr ⟨hSsub (mem_filter.mp hx).1, (mem_filter.mp hx).2⟩)
            rw [h2] at hle'; exact hle'.trans card_le_two
          have := hds_ge3 s hsE; omega
      have hne12s : ({u1s, v1s} : Finset S) ≠ {u2s, v2s} := fun hEq =>
        hne12 (by simpa [Finset.image_insert, Finset.image_singleton, u1s, v1s, u2s, v2s] using
          congrArg (Finset.image Subtype.val) hEq)
      exact hnoK (complete_with_2_dummies_has_cycle hP hScard
        (fun h => hR1.ne (congrArg Subtype.val h)) (fun h => hR2.ne (congrArg Subtype.val h)) hne12s
        hall (hRK (Sum.inr 0) u1s (Or.inl rfl)) (hRK (Sum.inr 0) v1s (Or.inr rfl))
        (hRK (Sum.inr 1) u2s (Or.inl rfl)) (hRK (Sum.inr 1) v2s (Or.inr rfl)))
    · exact homit b0 hb0 hbE (Or.inr rfl)
  · exact homit a0 ha0 haE (Or.inl rfl)

/-- Case 3b of §1.1: if `R` is bipartite on `H = H1 ∪ H2` (`|H| >= 8`), `P \ {p0}` misses `<= 1` per row,
    and `p0` sees `>= 2` labels of `H` in red, then `edgeCountIn R H <= H.card`. -/
private lemma red_internal_le_card_of_4_reg_and_deg2 {R : SimpleGraph V} {P H1 H2 : Finset V}
    (hP : P.card = 5) (h12 : Disjoint H1 H2) (hH : 8 ≤ (H1 ∪ H2).card)
    (hPH_disj : Disjoint P (H1 ∪ H2))
    (hnoR1 : ∀ u ∈ H1, ∀ v ∈ H1, ¬ R.Adj u v) (hnoR2 : ∀ u ∈ H2, ∀ v ∈ H2, ¬ R.Adj u v)
    (hHdegP : ∀ h ∈ H1 ∪ H2, 2 ≤ (P.filter (R.Adj h)).card)
    (hnoR : ¬ (cycleGraph 12 ⊑ R))
    {p0 : V} (hp0 : p0 ∈ P)
    (hreg : ∀ p ∈ P, p ≠ p0 → ((H1 ∪ H2).filter fun h => ¬ R.Adj p h).card ≤ 1)
    (hdeg2 : 2 ≤ ((H1 ∪ H2).filter (R.Adj p0)).card) :
    edgeCountIn R (H1 ∪ H2) ≤ (H1 ∪ H2).card := by
  set H := H1 ∪ H2
  obtain ⟨a0, b0, ha0M, hb0M, hab0⟩ := extract_two hdeg2
  have ha0 : a0 ∈ H := (mem_filter.mp ha0M).1; have hRa0 : R.Adj p0 a0 := (mem_filter.mp ha0M).2
  have hb0 : b0 ∈ H := (mem_filter.mp hb0M).1; have hRb0 : R.Adj p0 b0 := (mem_filter.mp hb0M).2
  -- Define `R'` = `R` minus the single potential edge `{a0, b0}`!
  let R' : SimpleGraph V :=
    { Adj := fun u v => R.Adj u v ∧ ({u, v} : Finset V) ≠ {a0, b0}
      symm := ⟨fun _ _ ⟨h, hne⟩ => ⟨h.symm, by rwa [pair_comm]⟩⟩
      loopless := ⟨fun _ ⟨h, _⟩ => h.ne rfl⟩ }
  -- Claim: `R'` has NO two disjoint edges between `H1` and `H2`!
  have hno_disj : ∀ u1 ∈ H1, ∀ u2 ∈ H1, u1 ≠ u2 → ∀ v1 ∈ H2, ∀ v2 ∈ H2, v1 ≠ v2 →
      ¬ (R'.Adj u1 v1 ∧ R'.Adj u2 v2) := by
    intro u1 hu1 u2 hu2 hu12 v1 hv1 v2 hv2 hv12 ⟨⟨hR1, hne1⟩, ⟨hR2, hne2⟩⟩
    have hu1H : u1 ∈ H := mem_union_left _ hu1; have hv1H : v1 ∈ H := mem_union_right _ hv1
    have hu2H : u2 ∈ H := mem_union_left _ hu2; have hv2H : v2 ∈ H := mem_union_right _ hv2
    let req : Finset V := {a0, b0, u1, v1, u2, v2}
    have hreq_sub : req ⊆ H := by
      intro x hx; simp only [req, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    have hreq_le : req.card ≤ 6 := by
      calc req.card ≤ ({b0, u1, v1, u2, v2} : Finset V).card + 1 := card_insert_le _ _
        _ ≤ ({u1, v1, u2, v2} : Finset V).card + 1 + 1 := by linarith [card_insert_le b0 ({u1, v1, u2, v2} : Finset V)]
        _ ≤ ({v1, u2, v2} : Finset V).card + 1 + 1 + 1 := by linarith [card_insert_le u1 ({v1, u2, v2} : Finset V)]
        _ ≤ ({u2, v2} : Finset V).card + 1 + 1 + 1 + 1 := by linarith [card_insert_le v1 ({u2, v2} : Finset V)]
        _ ≤ 2 + 1 + 1 + 1 + 1 := by linarith [card_le_two (a := u2) (b := v2)]
    obtain ⟨T, hTsub, hTcard⟩ := exists_subset_card_eq (show 7 - req.card ≤ (H \ req).card by
      have := card_sdiff_add_card_eq_card hreq_sub; omega)
    let S := req ∪ T
    have hSsub : S ⊆ H := union_subset hreq_sub (hTsub.trans sdiff_subset)
    have hScard : S.card = 7 := by
      rw [card_union_of_disjoint (Finset.disjoint_left.mpr fun x hxR hxT => (mem_sdiff.mp (hTsub hxT)).2 hxR), hTcard]
      omega
    have ha0S : a0 ∈ S := mem_union_left _ (mem_insert_self _ _)
    have hb0S : b0 ∈ S := mem_union_left _ (mem_insert_of_mem (mem_insert_self _ _))
    have hu1S : u1 ∈ S := mem_union_left _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))
    have hv1S : v1 ∈ S := mem_union_left _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))))
    have hu2S : u2 ∈ S := mem_union_left _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))))
    have hv2S : v2 ∈ S := mem_union_left _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))))))
    let a0s : S := ⟨a0, ha0S⟩; let b0s : S := ⟨b0, hb0S⟩
    let u1s : S := ⟨u1, hu1S⟩; let v1s : S := ⟨v1, hv1S⟩
    let u2s : S := ⟨u2, hu2S⟩; let v2s : S := ⟨v2, hv2S⟩
    have hnoC : ¬ HasBipCycle (denseAug2 P R u1s v1s u2s v2s) 7 := fun hc =>
      hnoR (denseAug2_cycle_to_c12 hP (hPH_disj.mono_right hSsub) hR1 hR2 hc)
    have hcardA : Fintype.card (P ⊕ Fin 2) = 7 := by rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_fin, hP]
    have hcardB : Fintype.card S = 7 := by rw [Fintype.card_coe, hScard]
    obtain ⟨K, hRK, hnoK, hcl⟩ := exists_maximal_bip_no_cycle (k := 7) (by decide) hcardA hcardB
      (denseAug2 P R u1s v1s u2s v2s) hnoC
    -- Every `s : S` has `deg_K(s) >= 2`, and every `p ∈ P \ {p0}` has `deg_K(p) >= 6` -> fills `(P \ {p0}) × S`!
    have hds_ge2 : ∀ s : S, 2 ≤ (univ.filter fun a : P ⊕ Fin 2 => K a s).card := fun s =>
      (hHdegP s.1 (hSsub s.2)).trans (card_le_card_of_injOn
        (fun p => if hp : p ∈ P then Sum.inl ⟨p, hp⟩ else Sum.inr 0)
        (fun p hp => by
          obtain ⟨hpP, hRp⟩ := mem_filter.mp (mem_coe.mp hp)
          rw [mem_coe]; dsimp only; rw [dite_eq_left hpP]
          exact mem_filter.mpr ⟨mem_univ _, hRK (Sum.inl ⟨p, hpP⟩) s hRp.symm⟩)
        (fun p1 hp1 p2 hp2 hEq => by
          dsimp only at hEq
          rw [dite_eq_left (mem_filter.mp (mem_coe.mp hp1)).1, dite_eq_left (mem_filter.mp (mem_coe.mp hp2)).1] at hEq
          exact congrArg Subtype.val (Sum.inl.inj hEq)))
    have hfull4 : ∀ (p : P), p ≠ ⟨p0, hp0⟩ → ∀ s : S, K (Sum.inl p) s := by
      intro p hpne s; by_contra hnot
      have hle := hcl (Sum.inl p) s hnot
      have hdp : (S.filter (R.Adj p.1)).card ≤ (univ.filter (K (Sum.inl p))).card :=
        card_le_card_of_injOn (fun x => if hx : x ∈ S then ⟨x, hx⟩ else u1s)
          (fun x hx => by
            obtain ⟨hxS, hRx⟩ := mem_filter.mp (mem_coe.mp hx)
            rw [mem_coe]; dsimp only; rw [dite_eq_left hxS]
            exact mem_filter.mpr ⟨mem_univ _, hRK (Sum.inl p) ⟨x, hxS⟩ hRx⟩)
          (fun x1 hx1 x2 hx2 hEq => by
            dsimp only at hEq
            rw [dite_eq_left (mem_filter.mp (mem_coe.mp hx1)).1, dite_eq_left (mem_filter.mp (mem_coe.mp hx2)).1] at hEq
            exact congrArg Subtype.val hEq)
      have hpart := Finset.card_filter_add_card_filter_not (s := S) (p := R.Adj p.1)
      rw [hScard] at hpart
      have hm1 : (S.filter fun x => ¬ R.Adj p.1 x).card ≤ 1 :=
        (card_le_card fun x hx => mem_filter.mpr ⟨hSsub (mem_filter.mp hx).1, (mem_filter.mp hx).2⟩).trans
          (hreg p.1 p.2 (fun h => hpne (Subtype.ext h)))
      have := hds_ge2 s; omega
    have hdisj12s : Disjoint ({u1s, v1s} : Finset S) {u2s, v2s} := by
      rw [Finset.disjoint_left]; intro s hs1 hs2
      simp only [mem_insert, mem_singleton] at hs1 hs2
      rcases hs1 with rfl | rfl <;> rcases hs2 with h | h
      · exact hu12 (congrArg Subtype.val h)
      · have hv : u1 = v2 := congrArg Subtype.val h
        exact Finset.disjoint_left.mp h12 hu1 (hv ▸ hv2)
      · have hv : u2 = v1 := (congrArg Subtype.val h).symm
        exact Finset.disjoint_left.mp h12 hu2 (hv ▸ hv1)
      · exact hv12 (congrArg Subtype.val h)
    have hne1s : ({a0s, b0s} : Finset S) ≠ {u1s, v1s} := fun hEq =>
      hne1 (by simpa [Finset.image_insert, Finset.image_singleton, a0s, b0s, u1s, v1s] using
        (congrArg (Finset.image Subtype.val) hEq).symm)
    have hne2s : ({a0s, b0s} : Finset S) ≠ {u2s, v2s} := fun hEq =>
      hne2 (by simpa [Finset.image_insert, Finset.image_singleton, a0s, b0s, u2s, v2s] using
        (congrArg (Finset.image Subtype.val) hEq).symm)
    exact hnoK (complete4_with_p0_and_2_dummies_has_cycle hP hScard ⟨p0, hp0⟩
      (fun h => hab0 (congrArg Subtype.val h))
      (fun h => hR1.ne (congrArg Subtype.val h)) (fun h => hR2.ne (congrArg Subtype.val h))
      hdisj12s hne1s hne2s hfull4
      (hRK (Sum.inl ⟨p0, hp0⟩) a0s hRa0) (hRK (Sum.inl ⟨p0, hp0⟩) b0s hRb0)
      (hRK (Sum.inr 0) u1s (Or.inl rfl)) (hRK (Sum.inr 0) v1s (Or.inr rfl))
      (hRK (Sum.inr 1) u2s (Or.inl rfl)) (hRK (Sum.inr 1) v2s (Or.inr rfl)))
  -- Hence `crossEdges R' H1 H2 <= max H1.card H2.card`!
  have hstar := bip_star_crossEdges_le hno_disj
  -- And `crossEdges R H1 H2 <= crossEdges R' H1 H2 + 1` (at most one ordered pair in `H1 × H2` has `{u, v} = {a0, b0}`)!
  have hdiff : crossEdges R H1 H2 ≤ crossEdges R' H1 H2 + 1 := by
    unfold crossEdges
    have hex_one : (((H1 ×ˢ H2).filter fun p => R.Adj p.1 p.2) \ ((H1 ×ˢ H2).filter fun p => R'.Adj p.1 p.2)).card ≤ 1 := by
      by_cases h1 : a0 ∈ H1 ∧ b0 ∈ H2
      · have hsub : (((H1 ×ˢ H2).filter fun p => R.Adj p.1 p.2) \ ((H1 ×ˢ H2).filter fun p => R'.Adj p.1 p.2)) ⊆ {(a0, b0)} := by
          intro p hp; obtain ⟨hR, hnR'⟩ := mem_sdiff.mp hp
          obtain ⟨hpm, hRp⟩ := mem_filter.mp hR
          have hpair : ({p.1, p.2} : Finset V) = {a0, b0} := by
            by_contra hne; exact hnR' (mem_filter.mpr ⟨hpm, hRp, hne⟩)
          have hp1 : p.1 ∈ ({a0, b0} : Finset V) := hpair ▸ mem_insert_self _ _
          have hp2 : p.2 ∈ ({a0, b0} : Finset V) := hpair ▸ mem_insert_of_mem (mem_singleton_self _)
          simp only [mem_insert, mem_singleton] at hp1 hp2
          rcases hp1 with hA | hA <;> rcases hp2 with hB | hB
          · exact (hRp.ne (hA.trans hB.symm)).elim
          · exact mem_singleton.mpr (Prod.ext hA hB)
          · exact (Finset.disjoint_left.mp h12 (hA ▸ (mem_product.mp hpm).1) h1.2).elim
          · exact (hRp.ne (hA.trans hB.symm)).elim
        exact (card_le_card hsub).trans (by simp)
      · by_cases h2 : b0 ∈ H1 ∧ a0 ∈ H2
        · have hsub : (((H1 ×ˢ H2).filter fun p => R.Adj p.1 p.2) \ ((H1 ×ˢ H2).filter fun p => R'.Adj p.1 p.2)) ⊆ {(b0, a0)} := by
            intro p hp; obtain ⟨hR, hnR'⟩ := mem_sdiff.mp hp
            obtain ⟨hpm, hRp⟩ := mem_filter.mp hR
            have hpair : ({p.1, p.2} : Finset V) = {a0, b0} := by
              by_contra hne; exact hnR' (mem_filter.mpr ⟨hpm, hRp, hne⟩)
            have hp1 : p.1 ∈ ({a0, b0} : Finset V) := hpair ▸ mem_insert_self _ _
            have hp2 : p.2 ∈ ({a0, b0} : Finset V) := hpair ▸ mem_insert_of_mem (mem_singleton_self _)
            simp only [mem_insert, mem_singleton] at hp1 hp2
            rcases hp1 with hA | hA <;> rcases hp2 with hB | hB
            · exact (hRp.ne (hA.trans hB.symm)).elim
            · exact (Finset.disjoint_left.mp h12 (hA ▸ (mem_product.mp hpm).1) h2.2).elim
            · exact mem_singleton.mpr (Prod.ext hA hB)
            · exact (hRp.ne (hA.trans hB.symm)).elim
          exact (card_le_card hsub).trans (by simp)
        · have hempty : (((H1 ×ˢ H2).filter fun p => R.Adj p.1 p.2) \ ((H1 ×ˢ H2).filter fun p => R'.Adj p.1 p.2)) = ∅ := by
            rw [eq_empty_iff_forall_notMem]; intro p hp
            obtain ⟨hR, hnR'⟩ := mem_sdiff.mp hp; obtain ⟨hpm, hRp⟩ := mem_filter.mp hR
            have hpair : ({p.1, p.2} : Finset V) = {a0, b0} := by
              by_contra hne; exact hnR' (mem_filter.mpr ⟨hpm, hRp, hne⟩)
            have hp1 : p.1 ∈ ({a0, b0} : Finset V) := hpair ▸ mem_insert_self _ _
            have hp2 : p.2 ∈ ({a0, b0} : Finset V) := hpair ▸ mem_insert_of_mem (mem_singleton_self _)
            simp only [mem_insert, mem_singleton] at hp1 hp2
            rcases hp1 with hA | hA <;> rcases hp2 with hB | hB
            · exact hRp.ne (hA.trans hB.symm)
            · exact h1 ⟨hA ▸ (mem_product.mp hpm).1, hB ▸ (mem_product.mp hpm).2⟩
            · exact h2 ⟨hA ▸ (mem_product.mp hpm).1, hB ▸ (mem_product.mp hpm).2⟩
            · exact hRp.ne (hA.trans hB.symm)
          rw [hempty]; simp
    have hsub : ((H1 ×ˢ H2).filter fun p => R'.Adj p.1 p.2) ⊆ ((H1 ×ˢ H2).filter fun p => R.Adj p.1 p.2) :=
      fun p hp => mem_filter.mpr ⟨(mem_filter.mp hp).1, (mem_filter.mp hp).2.1⟩
    have hsd := card_sdiff_add_card_eq_card hsub
    omega
  have hle_max : crossEdges R H1 H2 ≤ max H1.card H2.card + 1 :=
    hdiff.trans (Nat.add_le_add_right (by convert hstar) 1)
  rw [edgeCountIn_bip_eq_crossEdges R h12 hnoR1 hnoR2]
  by_cases h10 : H1.card = 0
  · have h0 : crossEdges R H1 H2 = 0 := by
      unfold crossEdges; rw [card_eq_zero.mp h10]; simp
    omega
  · by_cases h20 : H2.card = 0
    · have h0 : crossEdges R H1 H2 = 0 := by
        unfold crossEdges; rw [card_eq_zero.mp h20]; simp
      omega
    · have hcu : H.card = H1.card + H2.card := card_union_of_disjoint h12
      omega

/-- **Inequality (1) of Section 4.1.1:**
    For bipartite `H = H1 ∪ H2` of size `h >= 8` with `Q` (`|Q| = 4`) missing `<= 1` blue per row,
    each `h ∈ H` seeing `>= 2` blue in `Q`, each `p ∈ P` (`|P| = 5`) seeing `>= 2` red in `H`, and
    each `h ∈ H` seeing `>= 2` red in `P`, we have `edgeCountIn R H + edgeCountIn B H <= H.card + 1`. -/
private lemma internal_bound_h_ge_8 {R B : SimpleGraph V} (hRB : Disjoint R B)
    {P Q H1 H2 : Finset V} (hP : P.card = 5) (hQ : Q.card = 4)
    (h12 : Disjoint H1 H2) (hH : 8 ≤ (H1 ∪ H2).card)
    (hPQ : Disjoint P Q) (hPH_disj : Disjoint P (H1 ∪ H2)) (hQH_disj : Disjoint Q (H1 ∪ H2))
    (hPH : ∀ p ∈ P, ∀ h ∈ H1 ∪ H2, R.Adj p h ∨ B.Adj p h)
    (hnoR1 : ∀ u ∈ H1, ∀ v ∈ H1, ¬ R.Adj u v) (hnoR2 : ∀ u ∈ H2, ∀ v ∈ H2, ¬ R.Adj u v)
    (hQmiss : ∀ q ∈ Q, ((H1 ∪ H2).filter fun h => ¬ B.Adj q h).card ≤ 1)
    (hHdegQ : ∀ h ∈ H1 ∪ H2, 2 ≤ (Q.filter (B.Adj h)).card)
    (hPdegR : ∀ p ∈ P, 2 ≤ ((H1 ∪ H2).filter (R.Adj p)).card)
    (hHdegP : ∀ h ∈ H1 ∪ H2, 2 ≤ (P.filter (R.Adj h)).card)
    (hnoR : ¬ (cycleGraph 12 ⊑ R)) (hnoB : ¬ (cycleGraph 12 ⊑ B)) :
    edgeCountIn R (H1 ∪ H2) + edgeCountIn B (H1 ∪ H2) ≤ (H1 ∪ H2).card + 1 := by
  set H := H1 ∪ H2
  have hB_le : edgeCountIn B H ≤ H.card :=
    blue_internal_le_card hQ hH hQH_disj hQmiss hHdegQ hnoB
  have hB_iff : ∀ p ∈ P, ∀ h ∈ H, B.Adj p h ↔ ¬ R.Adj p h := fun p hp h hh =>
    ⟨fun hB hR => hRB.le_bot (⟨hR, hB⟩ : (R ⊓ B).Adj p h), fun hR => (hPH p hp h hh).resolve_left hR⟩
  have hBdeg_eq : ∀ p ∈ P, H.filter (B.Adj p) = H.filter fun h => ¬ R.Adj p h := fun p hp => by
    ext h; simp only [mem_filter]; exact and_congr_right fun hh => hB_iff p hp h hh
  let Brows : Finset V := P.filter fun p => 2 ≤ (H.filter fun h => ¬ R.Adj p h).card
  by_cases hB0 : Brows.card = 0
  · -- Case 1: every `p ∈ P` misses `<= 1` red contact on `H`.
    obtain ⟨p5, hp5⟩ := card_pos.mp (by omega : 0 < P.card)
    have hreg : ∀ p ∈ P, (H.filter fun h => ¬ R.Adj p h).card ≤ 1 := fun p hp => by
      by_contra hgt
      have hm : p ∈ Brows := mem_filter.mpr ⟨hp, by omega⟩
      rw [card_eq_zero.mp hB0] at hm; exact notMem_empty _ hm
    have hdeg4 : 4 ≤ (H.filter (R.Adj p5)).card := by
      have hp := Finset.card_filter_add_card_filter_not (s := H) (p := R.Adj p5)
      have := hreg p5 hp5; omega
    have hR1 := red_internal_le_1_of_4_reg_and_deg4 hP (by omega) hPH_disj hHdegP hnoR hp5
      (fun p hp _ => hreg p hp) hdeg4
    omega
  · by_cases hB1 : Brows.card = 1
    · -- Case 3: exactly one row `p0 ∈ P` misses `>= 2` red contacts on `H`.
      obtain ⟨p0, hp0Eq⟩ := card_eq_one.mp hB1
      have hp0P : p0 ∈ P := (mem_filter.mp (hp0Eq.symm ▸ mem_singleton_self _)).1
      have hreg : ∀ p ∈ P, p ≠ p0 → (H.filter fun h => ¬ R.Adj p h).card ≤ 1 := fun p hp hne => by
        by_contra hgt
        have hm : p ∈ Brows := mem_filter.mpr ⟨hp, by omega⟩
        rw [hp0Eq, mem_singleton] at hm; exact hne hm
      by_cases hdeg4 : 4 ≤ (H.filter (R.Adj p0)).card
      · have hR1 := red_internal_le_1_of_4_reg_and_deg4 hP (by omega) hPH_disj hHdegP hnoR hp0P hreg hdeg4
        omega
      · -- `p0` sees `<= 3` red in `H`, so `p0` sees `>= |H| - 3 >= 5 >= 4` blue in `H`!
        have hBdeg4 : 4 ≤ (H.filter (B.Adj p0)).card := by
          rw [hBdeg_eq p0 hp0P]
          have hp := Finset.card_filter_add_card_filter_not (s := H) (p := R.Adj p0)
          omega
        have hB1' : edgeCountIn B H ≤ 1 :=
          (blue_deg3_and_4_internal hQ (by omega) hQH_disj hQmiss hHdegQ hnoB
            (Finset.disjoint_left.mp hPQ hp0P) (Finset.disjoint_left.mp hPH_disj hp0P)).2 hBdeg4
        have hR_le : edgeCountIn R H ≤ H.card :=
          red_internal_le_card_of_4_reg_and_deg2 hP h12 hH hPH_disj hnoR1 hnoR2 hHdegP hnoR
            hp0P hreg (hPdegR p0 hp0P)
        omega
    · -- Case 2: `Brows.card >= 2` -> all `p ∈ Brows` miss the exact same pair `{a0, b0}`!
      obtain ⟨p1, hp1B, p2, hp2B, hp12⟩ := one_lt_card.mp (by omega : 1 < Brows.card)
      have hp1P : p1 ∈ P := (mem_filter.mp hp1B).1; have hp2P : p2 ∈ P := (mem_filter.mp hp2B).1
      have hpair12 := blue_two_outside_deg2 hQ (by omega) hQH_disj hQmiss hHdegQ hnoB hp12
        (Finset.disjoint_left.mp hPQ hp1P) (Finset.disjoint_left.mp hPH_disj hp1P)
        (Finset.disjoint_left.mp hPQ hp2P) (Finset.disjoint_left.mp hPH_disj hp2P)
        (by rw [hBdeg_eq p1 hp1P]; exact (mem_filter.mp hp1B).2)
        (by rw [hBdeg_eq p2 hp2P]; exact (mem_filter.mp hp2B).2)
      obtain ⟨a0, b0, hab0, hpair_eq⟩ := card_eq_two.mp hpair12.2
      have ha0 : a0 ∈ H := (mem_filter.mp (hpair_eq.symm ▸ mem_insert_self _ _)).1
      have hb0 : b0 ∈ H := (mem_filter.mp (hpair_eq.symm ▸ mem_insert_of_mem (mem_singleton_self _))).1
      have hR1 := red_internal_le_1_shared_miss_pair hP hH hPH_disj hHdegP hnoR ha0 hb0 hab0 fun p hp => by
        by_cases hpB : p ∈ Brows
        · right; rw [← hBdeg_eq p hp]
          by_cases hpp1 : p = p1
          · rw [hpp1, hpair_eq]
          · have h := blue_two_outside_deg2 hQ (by omega) hQH_disj hQmiss hHdegQ hnoB hpp1
              (Finset.disjoint_left.mp hPQ hp) (Finset.disjoint_left.mp hPH_disj hp)
              (Finset.disjoint_left.mp hPQ hp1P) (Finset.disjoint_left.mp hPH_disj hp1P)
              (by rw [hBdeg_eq p hp]; exact (mem_filter.mp hpB).2)
              (by rw [hBdeg_eq p1 hp1P]; exact (mem_filter.mp hp1B).2)
            rw [h.1, hpair_eq]
        · left; by_contra hgt; exact hpB (mem_filter.mpr ⟨hp, by omega⟩)
      omega

/-- Corollary of Inequality (1): under the hypotheses of `internal_bound_h_ge_8` plus full bipartite
    `R ∪ B` coverage on `H1 × H2`, we cannot have both `2 <= H1.card` and `2 <= H2.card`. -/
private lemma internal_bound_contra {R B : SimpleGraph V} (hRB : Disjoint R B)
    {P Q H1 H2 : Finset V} (hP : P.card = 5) (hQ : Q.card = 4)
    (h12 : Disjoint H1 H2) (hH : 8 ≤ (H1 ∪ H2).card)
    (h1_ge2 : 2 ≤ H1.card) (h2_ge2 : 2 ≤ H2.card)
    (hPQ : Disjoint P Q) (hPH_disj : Disjoint P (H1 ∪ H2)) (hQH_disj : Disjoint Q (H1 ∪ H2))
    (hPH : ∀ p ∈ P, ∀ h ∈ H1 ∪ H2, R.Adj p h ∨ B.Adj p h)
    (hcov : ∀ u ∈ H1, ∀ v ∈ H2, R.Adj u v ∨ B.Adj u v)
    (hnoR1 : ∀ u ∈ H1, ∀ v ∈ H1, ¬ R.Adj u v) (hnoR2 : ∀ u ∈ H2, ∀ v ∈ H2, ¬ R.Adj u v)
    (hnoB1 : ∀ u ∈ H1, ∀ v ∈ H1, ¬ B.Adj u v) (hnoB2 : ∀ u ∈ H2, ∀ v ∈ H2, ¬ B.Adj u v)
    (hQmiss : ∀ q ∈ Q, ((H1 ∪ H2).filter fun h => ¬ B.Adj q h).card ≤ 1)
    (hHdegQ : ∀ h ∈ H1 ∪ H2, 2 ≤ (Q.filter (B.Adj h)).card)
    (hPdegR : ∀ p ∈ P, 2 ≤ ((H1 ∪ H2).filter (R.Adj p)).card)
    (hHdegP : ∀ h ∈ H1 ∪ H2, 2 ≤ (P.filter (R.Adj h)).card)
    (hnoR : ¬ (cycleGraph 12 ⊑ R)) (hnoB : ¬ (cycleGraph 12 ⊑ B)) :
    False := by
  have hle := internal_bound_h_ge_8 hRB hP hQ h12 hH hPQ hPH_disj hQH_disj hPH hnoR1 hnoR2
    hQmiss hHdegQ hPdegR hHdegP hnoR hnoB
  have hsum := bip_edgeCount_sum hRB h12 hnoR1 hnoR2 hnoB1 hnoB2 hcov
  have hcu := card_union_of_disjoint h12
  rw [hsum, hcu] at hle
  -- `(H1.card - 2) * (H2.card - 2) >= 0` implies `H1.card * H2.card >= 2 * (H1.card + H2.card) - 4 > H1.card + H2.card + 1`!
  nlinarith

end InternalBound

/-! ## Section 3: Ordinary Majority Case (§4.1.2) -/

section OrdinaryMajority

variable {V : Type*} [DecidableEq V]

private def denseVec5 {α : Type*} (a0 a1 a2 a3 a4 : α) : Fin 5 → α
  | ⟨0, _⟩ => a0 | ⟨1, _⟩ => a1 | ⟨2, _⟩ => a2 | ⟨3, _⟩ => a3 | ⟨4, _⟩ => a4

private def denseVec6 {α : Type*} (a0 a1 a2 a3 a4 a5 : α) : Fin 6 → α
  | ⟨0, _⟩ => a0 | ⟨1, _⟩ => a1 | ⟨2, _⟩ => a2 | ⟨3, _⟩ => a3 | ⟨4, _⟩ => a4 | ⟨5, _⟩ => a5

private lemma dense_inj5 {α : Type*} {a0 a1 a2 a3 a4 : α}
    (h01 : a0 ≠ a1) (h02 : a0 ≠ a2) (h03 : a0 ≠ a3) (h04 : a0 ≠ a4)
    (h12 : a1 ≠ a2) (h13 : a1 ≠ a3) (h14 : a1 ≠ a4)
    (h23 : a2 ≠ a3) (h24 : a2 ≠ a4) (h34 : a3 ≠ a4) :
    Function.Injective (denseVec5 a0 a1 a2 a3 a4) := by
  intro i j h; fin_cases i <;> fin_cases j <;> simp only [denseVec5] at h <;>
    first | rfl | exact (h01 h).elim | exact (h01 h.symm).elim | exact (h02 h).elim | exact (h02 h.symm).elim |
      exact (h03 h).elim | exact (h03 h.symm).elim | exact (h04 h).elim | exact (h04 h.symm).elim |
      exact (h12 h).elim | exact (h12 h.symm).elim | exact (h13 h).elim | exact (h13 h.symm).elim |
      exact (h14 h).elim | exact (h14 h.symm).elim | exact (h23 h).elim | exact (h23 h.symm).elim |
      exact (h24 h).elim | exact (h24 h.symm).elim | exact (h34 h).elim | exact (h34 h.symm).elim

private lemma dense_inj6 {α : Type*} {a0 a1 a2 a3 a4 a5 : α}
    (h01 : a0 ≠ a1) (h02 : a0 ≠ a2) (h03 : a0 ≠ a3) (h04 : a0 ≠ a4) (h05 : a0 ≠ a5)
    (h12 : a1 ≠ a2) (h13 : a1 ≠ a3) (h14 : a1 ≠ a4) (h15 : a1 ≠ a5)
    (h23 : a2 ≠ a3) (h24 : a2 ≠ a4) (h25 : a2 ≠ a5)
    (h34 : a3 ≠ a4) (h35 : a3 ≠ a5) (h45 : a4 ≠ a5) :
    Function.Injective (denseVec6 a0 a1 a2 a3 a4 a5) := by
  intro i j h; fin_cases i <;> fin_cases j <;> simp only [denseVec6] at h <;>
    first | rfl | exact (h01 h).elim | exact (h01 h.symm).elim | exact (h02 h).elim | exact (h02 h.symm).elim |
      exact (h03 h).elim | exact (h03 h.symm).elim | exact (h04 h).elim | exact (h04 h.symm).elim |
      exact (h05 h).elim | exact (h05 h.symm).elim | exact (h12 h).elim | exact (h12 h.symm).elim |
      exact (h13 h).elim | exact (h13 h.symm).elim | exact (h14 h).elim | exact (h14 h.symm).elim |
      exact (h15 h).elim | exact (h15 h.symm).elim | exact (h23 h).elim | exact (h23 h.symm).elim |
      exact (h24 h).elim | exact (h24 h.symm).elim | exact (h25 h).elim | exact (h25 h.symm).elim |
      exact (h34 h).elim | exact (h34 h.symm).elim | exact (h35 h).elim | exact (h35 h.symm).elim |
      exact (h45 h).elim | exact (h45 h.symm).elim

/-- Explicit red 10-path on `P × S` (`|P| = 5, |S| = 6`) from `u` to `v` when `P \ {p0}` is full
    to `S` and `p0` sees a pair `{a1, a2} ≠ {u, v}` in `S`. Used in both §1.2 and §1.3! -/
private lemma explicit_ten_path_4full_1pair {R : SimpleGraph V} {P S : Finset V}
    (hP : P.card = 5) (hS : S.card = 6)
    {p0 : V} (hp0 : p0 ∈ P)
    (hfull : ∀ p ∈ P, p ≠ p0 → ∀ s ∈ S, R.Adj p s)
    {u v a1 a2 : V} (hu : u ∈ S) (hv : v ∈ S) (huv : u ≠ v)
    (ha1 : a1 ∈ S) (ha2 : a2 ∈ S) (ha12 : a1 ≠ a2)
    (hne : ({a1, a2} : Finset V) ≠ {u, v})
    (hRa1 : R.Adj p0 a1) (hRa2 : R.Adj p0 a2) :
    HasBipPath (fun (p : P) (s : S) => R.Adj p.1 s.1) 5 ⟨u, hu⟩ ⟨v, hv⟩ := by
  let P4 := P.erase p0
  have hP4 : P4.card = 4 := by rw [card_erase_of_mem hp0, hP]
  let eP : Fin 4 ≃ P4 := (P4.equivFinOfCardEq hP4).symm
  let r0 : P := ⟨p0, hp0⟩
  let r1 : P := ⟨(eP 0).1, erase_subset _ _ (eP 0).2⟩
  let r2 : P := ⟨(eP 1).1, erase_subset _ _ (eP 1).2⟩
  let r3 : P := ⟨(eP 2).1, erase_subset _ _ (eP 2).2⟩
  let r4 : P := ⟨(eP 3).1, erase_subset _ _ (eP 3).2⟩
  have hr_full : ∀ j : Fin 4, ∀ s ∈ S, R.Adj (eP j).1 s := fun j s hs =>
    hfull _ (erase_subset _ _ (eP j).2) (mem_erase.mp (eP j).2).1 s hs
  have hr_ne0 : ∀ j : Fin 4, r0 ≠ ⟨(eP j).1, erase_subset _ _ (eP j).2⟩ := fun j h =>
    (mem_erase.mp (eP j).2).1 (congrArg Subtype.val h).symm
  have hr_ne : ∀ i j : Fin 4, i ≠ j →
      (⟨(eP i).1, erase_subset _ _ (eP i).2⟩ : P) ≠ ⟨(eP j).1, erase_subset _ _ (eP j).2⟩ :=
    fun i j hij h => hij (eP.injective (Subtype.ext (Subtype.mk.inj h)))
  -- Helper when `x1 = u`, `x2 ∉ {u, v}`, `R.Adj p0 u`, `R.Adj p0 x2`:
  have hcase_u : ∀ x2 : V, x2 ∈ S → x2 ≠ u → x2 ≠ v → R.Adj p0 u → R.Adj p0 x2 →
      HasBipPath (fun (p : P) (s : S) => R.Adj p.1 s.1) 5 ⟨u, hu⟩ ⟨v, hv⟩ := by
    intro x2 hx2 hx2u hx2v hRu hRx2
    let rest := ((S.erase u).erase v).erase x2
    have hrest : rest.card = 3 := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hx2v, mem_erase.mpr ⟨hx2u, hx2⟩⟩),
          card_erase_of_mem (mem_erase.mpr ⟨huv.symm, hv⟩), card_erase_of_mem hu, hS]
    obtain ⟨c1, c2, c3, hc1, hc2, hc3, h12, h13, h23⟩ := extract_three (by omega : 3 ≤ rest.card)
    have hmem : ∀ c ∈ rest, c ∈ S ∧ c ≠ u ∧ c ≠ v ∧ c ≠ x2 := fun c hc => by
      obtain ⟨hcx, hc'⟩ := mem_erase.mp hc
      obtain ⟨hcv, hc''⟩ := mem_erase.mp hc'
      obtain ⟨hcu, hcS⟩ := mem_erase.mp hc''
      exact ⟨hcS, hcu, hcv, hcx⟩
    have h1 := hmem c1 hc1; have h2 := hmem c2 hc2; have h3 := hmem c3 hc3
    refine ⟨denseVec5 r0 r1 r2 r3 r4,
      denseVec6 ⟨u, hu⟩ ⟨x2, hx2⟩ ⟨c1, h1.1⟩ ⟨c2, h2.1⟩ ⟨c3, h3.1⟩ ⟨v, hv⟩, ?_, ?_, rfl, rfl, ?_⟩
    · exact dense_inj5 (hr_ne0 0) (hr_ne0 1) (hr_ne0 2) (hr_ne0 3)
        (hr_ne 0 1 (by decide)) (hr_ne 0 2 (by decide)) (hr_ne 0 3 (by decide))
        (hr_ne 1 2 (by decide)) (hr_ne 1 3 (by decide)) (hr_ne 2 3 (by decide))
    · exact dense_inj6
        (fun h => hx2u (congrArg Subtype.val h).symm) (fun h => h1.2.1 (congrArg Subtype.val h).symm)
        (fun h => h2.2.1 (congrArg Subtype.val h).symm) (fun h => h3.2.1 (congrArg Subtype.val h).symm)
        (fun h => huv (congrArg Subtype.val h))
        (fun h => h1.2.2.2 (congrArg Subtype.val h).symm) (fun h => h2.2.2.2 (congrArg Subtype.val h).symm)
        (fun h => h3.2.2.2 (congrArg Subtype.val h).symm) (fun h => hx2v (congrArg Subtype.val h))
        (fun h => h12 (congrArg Subtype.val h)) (fun h => h13 (congrArg Subtype.val h))
        (fun h => h1.2.2.1 (congrArg Subtype.val h)) (fun h => h23 (congrArg Subtype.val h))
        (fun h => h2.2.2.1 (congrArg Subtype.val h)) (fun h => h3.2.2.1 (congrArg Subtype.val h))
    · intro i; fin_cases i <;> simp only [denseVec5, denseVec6]
      · exact ⟨hRu, hRx2⟩
      · exact ⟨hr_full 0 _ hx2, hr_full 0 _ h1.1⟩
      · exact ⟨hr_full 1 _ h1.1, hr_full 1 _ h2.1⟩
      · exact ⟨hr_full 2 _ h2.1, hr_full 2 _ h3.1⟩
      · exact ⟨hr_full 3 _ h3.1, hr_full 3 _ hv⟩
  -- Helper when `x1 = v`, `x2 ∉ {u, v}`, `R.Adj p0 v`, `R.Adj p0 x2`:
  have hcase_v : ∀ x2 : V, x2 ∈ S → x2 ≠ u → x2 ≠ v → R.Adj p0 v → R.Adj p0 x2 →
      HasBipPath (fun (p : P) (s : S) => R.Adj p.1 s.1) 5 ⟨u, hu⟩ ⟨v, hv⟩ := by
    intro x2 hx2 hx2u hx2v hRv hRx2
    let rest := ((S.erase u).erase v).erase x2
    have hrest : rest.card = 3 := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hx2v, mem_erase.mpr ⟨hx2u, hx2⟩⟩),
          card_erase_of_mem (mem_erase.mpr ⟨huv.symm, hv⟩), card_erase_of_mem hu, hS]
    obtain ⟨c1, c2, c3, hc1, hc2, hc3, h12, h13, h23⟩ := extract_three (by omega : 3 ≤ rest.card)
    have hmem : ∀ c ∈ rest, c ∈ S ∧ c ≠ u ∧ c ≠ v ∧ c ≠ x2 := fun c hc => by
      obtain ⟨hcx, hc'⟩ := mem_erase.mp hc
      obtain ⟨hcv, hc''⟩ := mem_erase.mp hc'
      obtain ⟨hcu, hcS⟩ := mem_erase.mp hc''
      exact ⟨hcS, hcu, hcv, hcx⟩
    have h1 := hmem c1 hc1; have h2 := hmem c2 hc2; have h3 := hmem c3 hc3
    refine ⟨denseVec5 r1 r2 r3 r4 r0,
      denseVec6 ⟨u, hu⟩ ⟨c1, h1.1⟩ ⟨c2, h2.1⟩ ⟨c3, h3.1⟩ ⟨x2, hx2⟩ ⟨v, hv⟩, ?_, ?_, rfl, rfl, ?_⟩
    · exact dense_inj5 (hr_ne 0 1 (by decide)) (hr_ne 0 2 (by decide)) (hr_ne 0 3 (by decide)) (hr_ne0 0).symm
        (hr_ne 1 2 (by decide)) (hr_ne 1 3 (by decide)) (hr_ne0 1).symm
        (hr_ne 2 3 (by decide)) (hr_ne0 2).symm (hr_ne0 3).symm
    · exact dense_inj6
        (fun h => h1.2.1 (congrArg Subtype.val h).symm) (fun h => h2.2.1 (congrArg Subtype.val h).symm)
        (fun h => h3.2.1 (congrArg Subtype.val h).symm) (fun h => hx2u (congrArg Subtype.val h).symm)
        (fun h => huv (congrArg Subtype.val h))
        (fun h => h12 (congrArg Subtype.val h)) (fun h => h13 (congrArg Subtype.val h))
        (fun h => h1.2.2.2 (congrArg Subtype.val h)) (fun h => h1.2.2.1 (congrArg Subtype.val h))
        (fun h => h23 (congrArg Subtype.val h)) (fun h => h2.2.2.2 (congrArg Subtype.val h))
        (fun h => h2.2.2.1 (congrArg Subtype.val h)) (fun h => h3.2.2.2 (congrArg Subtype.val h))
        (fun h => h3.2.2.1 (congrArg Subtype.val h)) (fun h => hx2v (congrArg Subtype.val h))
    · intro i; fin_cases i <;> simp only [denseVec5, denseVec6]
      · exact ⟨hr_full 0 _ hu, hr_full 0 _ h1.1⟩
      · exact ⟨hr_full 1 _ h1.1, hr_full 1 _ h2.1⟩
      · exact ⟨hr_full 2 _ h2.1, hr_full 2 _ h3.1⟩
      · exact ⟨hr_full 3 _ h3.1, hr_full 3 _ hx2⟩
      · exact ⟨hRx2, hRv⟩
  by_cases h1u : a1 = u
  · have h2v : a2 ≠ v := fun h => hne (by rw [h1u, h])
    exact hcase_u a2 ha2 (h1u ▸ ha12.symm) h2v (h1u ▸ hRa1) hRa2
  · by_cases h2u : a2 = u
    · have h1v : a1 ≠ v := fun h => hne (by rw [h2u, h, pair_comm])
      exact hcase_u a1 ha1 (h2u ▸ ha12) h1v (h2u ▸ hRa2) hRa1
    · by_cases h1v : a1 = v
      · exact hcase_v a2 ha2 h2u (h1v ▸ ha12.symm) (h1v ▸ hRa1) hRa2
      · by_cases h2v : a2 = v
        · exact hcase_v a1 ha1 h1u (h2v ▸ ha12) (h2v ▸ hRa2) hRa1
        · -- Disjoint `{a1, a2}` and `{u, v}`:
          let rest := (((S.erase u).erase v).erase a1).erase a2
          have hrest : rest.card = 2 := by
            rw [card_erase_of_mem (mem_erase.mpr ⟨ha12.symm, mem_erase.mpr ⟨h2v, mem_erase.mpr ⟨h2u, ha2⟩⟩⟩),
                card_erase_of_mem (mem_erase.mpr ⟨h1v, mem_erase.mpr ⟨h1u, ha1⟩⟩),
                card_erase_of_mem (mem_erase.mpr ⟨huv.symm, hv⟩), card_erase_of_mem hu, hS]
          obtain ⟨c1, c2, hc1, hc2, h12⟩ := extract_two (by omega : 2 ≤ rest.card)
          have hmem : ∀ c ∈ rest, c ∈ S ∧ c ≠ u ∧ c ≠ v ∧ c ≠ a1 ∧ c ≠ a2 := fun c hc => by
            obtain ⟨hca2, hc1'⟩ := mem_erase.mp hc
            obtain ⟨hca1, hc2'⟩ := mem_erase.mp hc1'
            obtain ⟨hcv, hc3'⟩ := mem_erase.mp hc2'
            obtain ⟨hcu, hcS⟩ := mem_erase.mp hc3'
            exact ⟨hcS, hcu, hcv, hca1, hca2⟩
          have h1 := hmem c1 hc1; have h2 := hmem c2 hc2
          refine ⟨denseVec5 r1 r0 r2 r3 r4,
            denseVec6 ⟨u, hu⟩ ⟨a1, ha1⟩ ⟨a2, ha2⟩ ⟨c1, h1.1⟩ ⟨c2, h2.1⟩ ⟨v, hv⟩, ?_, ?_, rfl, rfl, ?_⟩
          · exact dense_inj5 (hr_ne0 0).symm (hr_ne 0 1 (by decide)) (hr_ne 0 2 (by decide)) (hr_ne 0 3 (by decide))
              (hr_ne0 1) (hr_ne0 2) (hr_ne0 3)
              (hr_ne 1 2 (by decide)) (hr_ne 1 3 (by decide)) (hr_ne 2 3 (by decide))
          · exact dense_inj6
              (fun h => h1u (congrArg Subtype.val h).symm) (fun h => h2u (congrArg Subtype.val h).symm)
              (fun h => h1.2.1 (congrArg Subtype.val h).symm) (fun h => h2.2.1 (congrArg Subtype.val h).symm)
              (fun h => huv (congrArg Subtype.val h))
              (fun h => ha12 (congrArg Subtype.val h)) (fun h => h1.2.2.2.1 (congrArg Subtype.val h).symm)
              (fun h => h2.2.2.2.1 (congrArg Subtype.val h).symm) (fun h => h1v (congrArg Subtype.val h))
              (fun h => h1.2.2.2.2 (congrArg Subtype.val h).symm) (fun h => h2.2.2.2.2 (congrArg Subtype.val h).symm)
              (fun h => h2v (congrArg Subtype.val h)) (fun h => h12 (congrArg Subtype.val h))
              (fun h => h1.2.2.1 (congrArg Subtype.val h)) (fun h => h2.2.2.1 (congrArg Subtype.val h))
          · intro i; fin_cases i <;> simp only [denseVec5, denseVec6]
            · exact ⟨hr_full 0 _ hu, hr_full 0 _ ha1⟩
            · exact ⟨hRa1, hRa2⟩
            · exact ⟨hr_full 1 _ ha2, hr_full 1 _ h1.1⟩
            · exact ⟨hr_full 2 _ h1.1, hr_full 2 _ h2.1⟩
            · exact ⟨hr_full 3 _ h2.1, hr_full 3 _ hv⟩

/-- Complete `(some P) × S` plus `none` seeing `{u, v}` has a 6-bipartite cycle on `Option P × S`. -/
private lemma complete_option5_has_cycle {P S : Finset V} (hP : P.card = 5) (hS : S.card = 6)
    {K : Option P → S → Prop} {u v : S} (huv : u ≠ v)
    (hfull : ∀ (p : P) (s : S), K (some p) s)
    (hnu : K none u) (hnv : K none v) :
    HasBipCycle K 6 := by
  let eP : Fin 5 ≃ P := (P.equivFinOfCardEq hP).symm
  let rest : Finset S := (univ.erase u).erase v
  have hrest : rest.card = 4 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨huv.symm, mem_univ _⟩), card_erase_of_mem (mem_univ _),
        card_univ, Fintype.card_coe, hS]
  obtain ⟨c0, c1, c2, c3, hc0, hc1, hc2, hc3, h01, h02, h03, h12, h13, h23⟩ := extract_four (by omega : 4 ≤ rest.card)
  have hmem : ∀ c ∈ rest, c ≠ u ∧ c ≠ v := fun c hc =>
    ⟨(mem_erase.mp (mem_erase.mp hc).2).1, (mem_erase.mp hc).1⟩
  have h0 := hmem c0 hc0; have h1 := hmem c1 hc1; have h2 := hmem c2 hc2; have h3 := hmem c3 hc3
  have hp_ne : ∀ i j : Fin 5, i ≠ j → (some (eP i) : Option P) ≠ some (eP j) :=
    fun i j hij h => hij (eP.injective (Option.some.inj h))
  refine ⟨denseVec6 none (some (eP 0)) (some (eP 1)) (some (eP 2)) (some (eP 3)) (some (eP 4)),
    denseVec6 v c0 c1 c2 c3 u, ?_, ?_, ?_⟩
  · exact dense_inj6 (by simp) (by simp) (by simp) (by simp) (by simp)
      (hp_ne 0 1 (by decide)) (hp_ne 0 2 (by decide)) (hp_ne 0 3 (by decide)) (hp_ne 0 4 (by decide))
      (hp_ne 1 2 (by decide)) (hp_ne 1 3 (by decide)) (hp_ne 1 4 (by decide))
      (hp_ne 2 3 (by decide)) (hp_ne 2 4 (by decide)) (hp_ne 3 4 (by decide))
  · exact dense_inj6 h0.2.symm h1.2.symm h2.2.symm h3.2.symm huv.symm
      h01 h02 h03 h0.1 h12 h13 h1.1 h23 h2.1 h3.1
  · intro i; fin_cases i <;> simp only [denseVec6]
    · exact ⟨hnv, hfull _ _⟩
    · exact ⟨hfull _ _, hfull _ _⟩
    · exact ⟨hfull _ _, hfull _ _⟩
    · exact ⟨hfull _ _, hfull _ _⟩
    · exact ⟨hfull _ _, hfull _ _⟩
    · exact ⟨hfull _ _, hnu⟩

/-- **6x6 Closure Ten-Path Lemma (§4.1.2, lines 1110-1120):**
    On `P × S` (`|P| = 5, |S| = 6`) with `<= 4` red omissions, no label missing 4 rows, and not the
    exceptional 4-omission row-star whose only 2 neighbours are `{u, v}`, there is a red 10-path
    from `u` to `v` in `P × S`. -/
private lemma ten_path_of_le4_omissions {R : SimpleGraph V} {P S : Finset V}
    (hP : P.card = 5) (hS : S.card = 6)
    (hom : ((P ×ˢ S).filter fun e => ¬ R.Adj e.1 e.2).card ≤ 4)
    (hno_lbl4 : ∀ s ∈ S, (P.filter fun p => ¬ R.Adj p s).card ≤ 3)
    {u v : V} (hu : u ∈ S) (hv : v ∈ S) (huv : u ≠ v)
    (hno_exc : ¬ ∃ p0 ∈ P, (S.filter fun s => ¬ R.Adj p0 s).card = 4 ∧ S.filter (R.Adj p0) = {u, v}) :
    HasBipPath (fun (p : P) (s : S) => R.Adj p.1 s.1) 5 ⟨u, hu⟩ ⟨v, hv⟩ := by
  -- First handle any row `p0 ∈ P` with 4 omissions on `S` via `explicit_ten_path_4full_1pair`!
  by_cases hex_row4 : ∃ p0 ∈ P, (S.filter fun s => ¬ R.Adj p0 s).card = 4
  · obtain ⟨p0, hp0, hm4⟩ := hex_row4
    have hfull : ∀ p ∈ P, p ≠ p0 → ∀ s ∈ S, R.Adj p s := by
      intro p hp hne s hs; by_contra hnR
      have hsub : insert (p, s) ((S.filter fun x => ¬ R.Adj p0 x).image (fun x => (p0, x))) ⊆
          (P ×ˢ S).filter fun e => ¬ R.Adj e.1 e.2 := by
        intro e he; rcases mem_insert.mp he with rfl | he'
        · exact mem_filter.mpr ⟨mem_product.mpr ⟨hp, hs⟩, hnR⟩
        · obtain ⟨x, hx, rfl⟩ := mem_image.mp he'
          exact mem_filter.mpr ⟨mem_product.mpr ⟨hp0, (mem_filter.mp hx).1⟩, (mem_filter.mp hx).2⟩
      have hnot : (p, s) ∉ (S.filter fun x => ¬ R.Adj p0 x).image (fun x => (p0, x)) := by
        intro hm; obtain ⟨x, _, hEq⟩ := mem_image.mp hm; exact hne (Prod.mk.inj hEq).1.symm
      have hle := card_le_card hsub
      rw [card_insert_of_notMem hnot,
          card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2), hm4] at hle
      omega
    have hdeg2 : (S.filter (R.Adj p0)).card = 2 := by
      have hp := Finset.card_filter_add_card_filter_not (s := S) (p := R.Adj p0)
      omega
    obtain ⟨a1, a2, ha12, hEq⟩ := card_eq_two.mp hdeg2
    have ha1M : a1 ∈ S.filter (R.Adj p0) := hEq.symm ▸ mem_insert_self _ _
    have ha2M : a2 ∈ S.filter (R.Adj p0) := hEq.symm ▸ mem_insert_of_mem (mem_singleton_self _)
    have hne : ({a1, a2} : Finset V) ≠ {u, v} := fun h => hno_exc ⟨p0, hp0, hm4, hEq.trans h⟩
    exact explicit_ten_path_4full_1pair hP hS hp0 hfull hu hv huv
      (mem_filter.mp ha1M).1 (mem_filter.mp ha2M).1 ha12 hne (mem_filter.mp ha1M).2 (mem_filter.mp ha2M).2
  · -- No row has 4 omissions (and every row has `<= 4` omissions since total `<= 4`, so `<= 3`)!
    have hno_row4 : ∀ p ∈ P, (S.filter fun s => ¬ R.Adj p s).card ≤ 3 := by
      intro p hp
      have hle4 : (S.filter fun s => ¬ R.Adj p s).card ≤ 4 := by
        have hsub : (S.filter fun s => ¬ R.Adj p s).image (fun s => (p, s)) ⊆
            (P ×ˢ S).filter fun e => ¬ R.Adj e.1 e.2 := by
          intro e he; obtain ⟨s, hs, rfl⟩ := mem_image.mp he
          exact mem_filter.mpr ⟨mem_product.mpr ⟨hp, (mem_filter.mp hs).1⟩, (mem_filter.mp hs).2⟩
        have hle := card_le_card hsub
        rw [card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)] at hle; omega
      have hne4 : (S.filter fun s => ¬ R.Adj p s).card ≠ 4 := fun h4 => hex_row4 ⟨p, hp, h4⟩
      omega
    let R' : Option P → S → Prop := fun a b =>
      match a with
      | none => b.1 = u ∨ b.1 = v
      | some p => R.Adj p.1 b.1
    have hcyc : HasBipCycle R' 6 := by
      by_contra hno
      have hcardA : Fintype.card (Option P) = 6 := by rw [Fintype.card_option, Fintype.card_coe, hP]
      have hcardB : Fintype.card S = 6 := by rw [Fintype.card_coe, hS]
      obtain ⟨K, hRK, hnoK, hcl⟩ := exists_maximal_bip_no_cycle (k := 6) (by decide) hcardA hcardB R' hno
      -- Every missing `(p, s)` in `K` must intersect ALL other missing edges in `K`!
      let M : Finset (V × V) := (P ×ˢ S).filter fun e => ∃ (hp : e.1 ∈ P) (hs : e.2 ∈ S), ¬ K (some ⟨e.1, hp⟩) ⟨e.2, hs⟩
      have hM_sub : M ⊆ (P ×ˢ S).filter fun e => ¬ R.Adj e.1 e.2 := by
        intro e he; obtain ⟨heP, hp, hs, hnK⟩ := mem_filter.mp he
        exact mem_filter.mpr ⟨heP, fun hR => hnK (hRK (some ⟨e.1, hp⟩) ⟨e.2, hs⟩ hR)⟩
      have hM_le4 : M.card ≤ 4 := (card_le_card hM_sub).trans hom
      -- No two edges in `M` are disjoint!
      have hM_star : ∀ p1 ∈ P, ∀ p2 ∈ P, p1 ≠ p2 → ∀ s1 ∈ S, ∀ s2 ∈ S, s1 ≠ s2 →
          ¬ ((p1, s1) ∈ M ∧ (p2, s2) ∈ M) := by
        intro p1 hp1 p2 hp2 hp12 s1 hs1 s2 hs2 hs12 ⟨h1, h2⟩
        have hnK1 : ¬ K (some ⟨p1, hp1⟩) ⟨s1, hs1⟩ := by
          obtain ⟨_, _, _, hn⟩ := mem_filter.mp h1; exact hn
        have hle := hcl (some ⟨p1, hp1⟩) ⟨s1, hs1⟩ hnK1
        -- Count misses at `p1` and at `s1` inside `M`:
        let Mp : Finset V := S.filter fun s => (p1, s) ∈ M
        let Ms : Finset V := P.filter fun p => (p, s1) ∈ M
        have hdp : (univ.filter (K (some ⟨p1, hp1⟩))).card + Mp.card = 6 := by
          have hp := Finset.card_filter_add_card_filter_not (s := (univ : Finset S)) (p := K (some ⟨p1, hp1⟩))
          rw [card_univ, hcardB] at hp
          have hbij : Mp.card = (univ.filter fun s : S => ¬ K (some ⟨p1, hp1⟩) s).card := by
            refine card_bij (fun s hs => ⟨s, (mem_filter.mp hs).1⟩) ?_ ?_ ?_
            · intro s hs; obtain ⟨hsS, hM⟩ := mem_filter.mp hs
              obtain ⟨_, _, _, hn⟩ := mem_filter.mp hM
              exact mem_filter.mpr ⟨mem_univ _, hn⟩
            · intro _ _ _ _ h; exact congrArg Subtype.val h
            · intro s hs; refine ⟨s.1, mem_filter.mpr ⟨s.2, mem_filter.mpr ⟨mem_product.mpr ⟨hp1, s.2⟩, hp1, s.2, (mem_filter.mp hs).2⟩⟩, rfl⟩
          omega
        have hds : (univ.filter fun a : Option P => K a ⟨s1, hs1⟩).card + Ms.card ≥ 5 := by
          have hp := Finset.card_filter_add_card_filter_not (s := (univ : Finset P)) (p := fun p : P => K (some p) ⟨s1, hs1⟩)
          rw [card_univ, Fintype.card_coe, hP] at hp
          have hle_opt : (univ.filter fun p : P => K (some p) ⟨s1, hs1⟩).card ≤
              (univ.filter fun a : Option P => K a ⟨s1, hs1⟩).card :=
            card_le_card_of_injOn some (fun p hp' => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hp').2⟩)
              (fun _ _ _ _ h => Option.some.inj h)
          have hbij : Ms.card = (univ.filter fun p : P => ¬ K (some p) ⟨s1, hs1⟩).card := by
            refine card_bij (fun p hp' => ⟨p, (mem_filter.mp hp').1⟩) ?_ ?_ ?_
            · intro p hp'; obtain ⟨hpP, hM⟩ := mem_filter.mp hp'
              obtain ⟨_, _, _, hn⟩ := mem_filter.mp hM
              exact mem_filter.mpr ⟨mem_univ _, hn⟩
            · intro _ _ _ _ h; exact congrArg Subtype.val h
            · intro p hp'; refine ⟨p.1, mem_filter.mpr ⟨p.2, mem_filter.mpr ⟨mem_product.mpr ⟨p.2, hs1⟩, p.2, hs1, (mem_filter.mp hp').2⟩⟩, rfl⟩
          omega
        -- `(Mp.image (p1, ·)) ∪ (Ms.image (·, s1)) ∪ {(p2, s2)} ⊆ M`, and `(p2, s2)` is disjoint from the union!
        let U1 := Mp.image (fun s => (p1, s))
        let U2 := Ms.image (fun p => (p, s1))
        have hU1_sub : U1 ⊆ M := fun e he => by
          obtain ⟨s, hs, rfl⟩ := mem_image.mp he; exact (mem_filter.mp hs).2
        have hU2_sub : U2 ⊆ M := fun e he => by
          obtain ⟨p, hp', rfl⟩ := mem_image.mp he; exact (mem_filter.mp hp').2
        have hinter_sub : U1 ∩ U2 ⊆ {(p1, s1)} := by
          intro e he; obtain ⟨hU1, hU2⟩ := mem_inter.mp he
          obtain ⟨s, _, rfl⟩ := mem_image.mp hU1
          obtain ⟨p, _, hEq⟩ := mem_image.mp hU2
          exact mem_singleton.mpr (Prod.ext rfl (Prod.mk.inj hEq).2.symm)
        have hnot_in : (p2, s2) ∉ U1 ∪ U2 := by
          intro hm; rcases mem_union.mp hm with hU1 | hU2
          · obtain ⟨s, _, hEq⟩ := mem_image.mp hU1; exact hp12 (Prod.mk.inj hEq).1
          · obtain ⟨p, _, hEq⟩ := mem_image.mp hU2; exact hs12 (Prod.mk.inj hEq).2
        have hbig : insert (p2, s2) (U1 ∪ U2) ⊆ M := insert_subset h2 (union_subset hU1_sub hU2_sub)
        have hcard_big := (card_le_card hbig).trans hM_le4
        rw [card_insert_of_notMem hnot_in] at hcard_big
        have hcu := card_union_add_card_inter U1 U2
        have hc1 : U1.card = Mp.card := card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).2
        have hc2 : U2.card = Ms.card := card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).1
        have hci : (U1 ∩ U2).card ≤ 1 := (card_le_card hinter_sub).trans (by simp)
        omega
      -- If `M` is nonempty, `bip_no_two_disjoint_is_star` makes `M` a star; any `(p, s) ∈ M` needs `mK_P + mK_S >= 5`,
      -- forcing `M.card >= 4` on a single row or single label, contradicting `hno_row4` / `hno_lbl4`!
      have hM_empty : ∀ (p : P) (s : S), K (some p) s := by
        intro p s; by_contra hnK
        have hpM : (p.1, s.1) ∈ M := mem_filter.mpr ⟨mem_product.mpr ⟨p.2, s.2⟩, p.2, s.2, hnK⟩
        -- Every `(p0, s0) ∈ M` has `Mp.card + Ms.card >= 5`, hence `M.card >= 4`!
        have hM_ge4 : 4 ≤ M.card := by
          have hle := hcl (some p) s hnK
          let Mp : Finset V := S.filter fun x => (p.1, x) ∈ M
          let Ms : Finset V := P.filter fun q => (q, s.1) ∈ M
          have hdp : (univ.filter (K (some p))).card + Mp.card = 6 := by
            have hp := Finset.card_filter_add_card_filter_not (s := (univ : Finset S)) (p := K (some p))
            rw [card_univ, hcardB] at hp
            have hbij : Mp.card = (univ.filter fun x : S => ¬ K (some p) x).card := by
              refine card_bij (fun x hx => ⟨x, (mem_filter.mp hx).1⟩) ?_ ?_ ?_
              · intro x hx; obtain ⟨_, hM⟩ := mem_filter.mp hx; obtain ⟨_, _, _, hn⟩ := mem_filter.mp hM
                exact mem_filter.mpr ⟨mem_univ _, hn⟩
              · intro _ _ _ _ h; exact congrArg Subtype.val h
              · intro x hx; refine ⟨x.1, mem_filter.mpr ⟨x.2, mem_filter.mpr ⟨mem_product.mpr ⟨p.2, x.2⟩, p.2, x.2, (mem_filter.mp hx).2⟩⟩, rfl⟩
            omega
          have hds : (univ.filter fun a : Option P => K a s).card + Ms.card ≥ 5 := by
            have hp := Finset.card_filter_add_card_filter_not (s := (univ : Finset P)) (p := fun q : P => K (some q) s)
            rw [card_univ, Fintype.card_coe, hP] at hp
            have hle_opt : (univ.filter fun q : P => K (some q) s).card ≤
                (univ.filter fun a : Option P => K a s).card :=
              card_le_card_of_injOn some (fun q hq => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hq).2⟩)
                (fun _ _ _ _ h => Option.some.inj h)
            have hbij : Ms.card = (univ.filter fun q : P => ¬ K (some q) s).card := by
              refine card_bij (fun q hq => ⟨q, (mem_filter.mp hq).1⟩) ?_ ?_ ?_
              · intro q hq; obtain ⟨_, hM⟩ := mem_filter.mp hq; obtain ⟨_, _, _, hn⟩ := mem_filter.mp hM
                exact mem_filter.mpr ⟨mem_univ _, hn⟩
              · intro _ _ _ _ h; exact congrArg Subtype.val h
              · intro q hq; refine ⟨q.1, mem_filter.mpr ⟨q.2, mem_filter.mpr ⟨mem_product.mpr ⟨q.2, s.2⟩, q.2, s.2, (mem_filter.mp hq).2⟩⟩, rfl⟩
            omega
          let U1 := Mp.image (fun x => (p.1, x))
          let U2 := Ms.image (fun q => (q, s.1))
          have hU12 : U1 ∪ U2 ⊆ M := union_subset
            (fun e he => by obtain ⟨x, hx, rfl⟩ := mem_image.mp he; exact (mem_filter.mp hx).2)
            (fun e he => by obtain ⟨q, hq, rfl⟩ := mem_image.mp he; exact (mem_filter.mp hq).2)
          have hinter_sub : U1 ∩ U2 ⊆ {(p.1, s.1)} := by
            intro e he; obtain ⟨hU1, hU2⟩ := mem_inter.mp he
            obtain ⟨x, _, rfl⟩ := mem_image.mp hU1; obtain ⟨q, _, hEq⟩ := mem_image.mp hU2
            exact mem_singleton.mpr (Prod.ext rfl (Prod.mk.inj hEq).2.symm)
          have hcu := card_union_add_card_inter U1 U2
          have hc1 : U1.card = Mp.card := card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).2
          have hc2 : U2.card = Ms.card := card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).1
          have hci : (U1 ∩ U2).card ≤ 1 := (card_le_card hinter_sub).trans (by simp)
          have hleM := card_le_card hU12
          omega
        rcases bip_no_two_disjoint_is_star (E := fun x y => (x, y) ∈ M) hM_star with hempty | ⟨p0, hp0, hallP⟩ | ⟨s0, hs0, hallS⟩
        · exact hempty p.1 p.2 s.1 s.2 hpM
        · have hsub : M ⊆ (S.filter fun x => ¬ R.Adj p0 x).image (fun x => (p0, x)) := by
            intro e he
            have heR := mem_filter.mp (hM_sub he)
            have hpEq := hallP e.1 (mem_product.mp heR.1).1 e.2 (mem_product.mp heR.1).2 he
            exact mem_image.mpr ⟨e.2, mem_filter.mpr ⟨(mem_product.mp heR.1).2, hpEq ▸ heR.2⟩, Prod.ext hpEq.symm rfl⟩
          have hle := (card_le_card hsub).trans card_image_le
          have := hno_row4 p0 hp0; omega
        · have hsub : M ⊆ (P.filter fun q => ¬ R.Adj q s0).image (fun q => (q, s0)) := by
            intro e he
            have heR := mem_filter.mp (hM_sub he)
            have hsEq := hallS e.1 (mem_product.mp heR.1).1 e.2 (mem_product.mp heR.1).2 he
            exact mem_image.mpr ⟨e.1, mem_filter.mpr ⟨(mem_product.mp heR.1).1, hsEq ▸ heR.2⟩, Prod.ext rfl hsEq.symm⟩
          have hle := (card_le_card hsub).trans card_image_le
          have := hno_lbl4 s0 hs0; omega
      exact hnoK (complete_option5_has_cycle hP hS (fun h => huv (congrArg Subtype.val h)) hM_empty
        (hRK none ⟨u, hu⟩ (Or.inl rfl)) (hRK none ⟨v, hv⟩ (Or.inr rfl)))
    exact bipPath_of_dummy_cycle (by omega) hP hS hu hv huv hcyc

/-- Select 4 elements with minimal total weight from `A'` (`|A'| >= 5`, total weight `<= 4`). -/
private lemma choose_four_least_omissions {A' : Finset V} (hA' : 5 ≤ A'.card)
    (m : V → ℕ) (hsum : ∑ a ∈ A', m a ≤ 4) :
    ∃ M ⊆ A', M.card = 4 ∧ (∑ a ∈ M, m a ≤ 3) ∧ (∀ a ∈ M, m a ≤ 2) ∧
      (∑ a ∈ M, m a = 3 → ∑ a ∈ A', m a = 4 ∧ ∀ a ∈ M, m a ≤ 1) := by
  obtain ⟨a_max, ha_max, hmax⟩ := Finset.exists_max_image A' m (card_pos.mp (by omega))
  obtain ⟨M, hMsub, hMcard⟩ := exists_subset_card_eq (show 4 ≤ (A'.erase a_max).card by
    rw [card_erase_of_mem ha_max]; omega)
  have hMsubA : M ⊆ A' := hMsub.trans (erase_subset _ _)
  have hsum_er : ∑ a ∈ M, m a ≤ ∑ a ∈ A'.erase a_max, m a := sum_le_sum_of_subset hMsub
  have hadd : ∑ a ∈ A'.erase a_max, m a + m a_max = ∑ a ∈ A', m a := sum_erase_add A' m ha_max
  refine ⟨M, hMsubA, hMcard, ?_, ?_, ?_⟩
  · by_cases h0 : m a_max = 0
    · have hall0 : ∀ a ∈ M, m a = 0 := fun a ha => by have := hmax a (hMsubA ha); omega
      rw [sum_eq_zero hall0]; omega
    · omega
  · intro a ha
    have hle_max := hmax a (hMsubA ha)
    have hle_sum : m a + m a_max ≤ ∑ x ∈ A', m x := by
      have hsub2 : ({a, a_max} : Finset V) ⊆ A' := insert_subset (hMsubA ha) (singleton_subset_iff.mpr ha_max)
      have hne : a ≠ a_max := (mem_erase.mp (hMsub ha)).1
      have h1 := sum_le_sum_of_subset (f := m) hsub2
      rw [sum_pair hne] at h1; exact h1
    omega
  · intro h3
    have hm_pos : 1 ≤ m a_max := by
      by_contra h0; push Not at h0
      have hall0 : ∀ a ∈ M, m a = 0 := fun a ha => by have := hmax a (hMsubA ha); omega
      rw [sum_eq_zero hall0] at h3; omega
    have hm1 : m a_max = 1 := by omega
    exact ⟨by omega, fun a ha => by have := hmax a (hMsubA ha); omega⟩

/-- Select 4 elements with minimal total weight from `A` (`|A| >= 6`, total weight `<= 4`):
    drops the two heaviest elements, leaving total `<= 2` and each `<= 1`! -/
private lemma choose_four_from_six_omissions {A : Finset V} (hA : 6 ≤ A.card)
    (m : V → ℕ) (hsum : ∑ a ∈ A, m a ≤ 4) :
    ∃ M ⊆ A, M.card = 4 ∧ (∑ a ∈ M, m a ≤ 2) ∧ (∀ a ∈ M, m a ≤ 1) := by
  obtain ⟨a1, ha1, hmax1⟩ := Finset.exists_max_image A m (card_pos.mp (by omega))
  let A1 := A.erase a1
  have hA1 : 5 ≤ A1.card := by rw [card_erase_of_mem ha1]; omega
  obtain ⟨a2, ha2, hmax2⟩ := Finset.exists_max_image A1 m (card_pos.mp (by omega))
  obtain ⟨M, hMsub, hMcard⟩ := exists_subset_card_eq (show 4 ≤ (A1.erase a2).card by
    rw [card_erase_of_mem ha2]; omega)
  have hMsubA1 : M ⊆ A1 := hMsub.trans (erase_subset _ _)
  have hMsubA : M ⊆ A := hMsubA1.trans (erase_subset _ _)
  have hadd1 : ∑ a ∈ A1, m a + m a1 = ∑ a ∈ A, m a := sum_erase_add A m ha1
  have hadd2 : ∑ a ∈ A1.erase a2, m a + m a2 = ∑ a ∈ A1, m a := sum_erase_add A1 m ha2
  have hsum_er : ∑ a ∈ M, m a ≤ ∑ a ∈ A1.erase a2, m a := sum_le_sum_of_subset hMsub
  have ha2_le_a1 : m a2 ≤ m a1 := hmax1 a2 (erase_subset _ _ ha2)
  refine ⟨M, hMsubA, hMcard, ?_, ?_⟩
  · by_cases h0 : m a2 = 0
    · have hall0 : ∀ a ∈ M, m a = 0 := fun a ha => by have := hmax2 a (hMsubA1 ha); omega
      rw [sum_eq_zero hall0]; omega
    · omega
  · intro a ha
    have hle2 := hmax2 a (hMsubA1 ha)
    have hle1 : m a ≤ m a1 := hmax1 a (hMsubA ha)
    have ha_ne1 : a ≠ a1 := (mem_erase.mp (hMsubA1 ha)).1
    have ha_ne2 : a ≠ a2 := (mem_erase.mp (hMsub ha)).1
    have h12 : a1 ≠ a2 := (mem_erase.mp ha2).1.symm
    have hsub3 : ({a, a1, a2} : Finset V) ⊆ A :=
      insert_subset (hMsubA ha) (insert_subset ha1 (singleton_subset_iff.mpr (erase_subset _ _ ha2)))
    have h3 := sum_le_sum_of_subset (f := m) hsub3
    rw [sum_insert (by simp [ha_ne1, ha_ne2]), sum_pair h12] at h3
    omega

/-- Build a red 10-path from `u` to `v` through `P` using 4 internal labels `M` matched into the
    4 gaps of an ordering `ps : Fin 5 → P` with `R.Adj (ps 0) u` and `R.Adj (ps 4) v`. -/
private lemma bipPath5_from_gaps {R : SimpleGraph V} {P M : Finset V} {u v : V}
    (hM : M.card = 4) (huv : u ≠ v) (huM : u ∉ M) (hvM : v ∉ M)
    (ps : Fin 5 → P) (hps : Function.Injective ps)
    (hRu : R.Adj (ps 0).1 u) (hRv : R.Adj (ps 4).1 v)
    (g : M → Fin 4) (hg : Function.Injective g)
    (hgap : ∀ a : M, R.Adj (ps ⟨(g a).val, by omega⟩).1 a.1 ∧
      R.Adj (ps ⟨(g a).val + 1, by omega⟩).1 a.1) :
    HasBipPath (fun (p : P) (a : ↥(insert u (insert v M))) => R.Adj p.1 a.1) 5
      ⟨u, mem_insert_self _ _⟩ ⟨v, mem_insert_of_mem (mem_insert_self _ _)⟩ := by
  have hbij : Function.Bijective g :=
    (Fintype.bijective_iff_injective_and_card g).mpr ⟨hg, by rw [Fintype.card_coe, hM, Fintype.card_fin]⟩
  let ginv : Fin 4 → M := Function.surjInv hbij.2
  have hginv_r : ∀ k : Fin 4, g (ginv k) = k := fun k => Function.surjInv_eq hbij.2 k
  have hginv_inj : Function.Injective ginv := fun a b h => by
    have := congrArg g h; rwa [hginv_r a, hginv_r b] at this
  let L := insert u (insert v M)
  let ys : Fin 6 → L := fun i =>
    if h0 : i.val = 0 then ⟨u, mem_insert_self _ _⟩
    else if h5 : i.val = 5 then ⟨v, mem_insert_of_mem (mem_insert_self _ _)⟩
    else ⟨(ginv ⟨i.val - 1, by omega⟩).1, mem_insert_of_mem (mem_insert_of_mem (ginv ⟨i.val - 1, by omega⟩).2)⟩
  refine ⟨ps, ys, hps, ?_, rfl, rfl, ?_⟩
  · intro a b hEq; dsimp only [ys] at hEq
    split_ifs at hEq with ha0 hb0 hb5 hb0 hb5 ha5 hb0 hb5
    · exact Fin.ext (by omega)
    · exact (huv (congrArg Subtype.val hEq)).elim
    · have hv : u = (ginv ⟨b.val - 1, by omega⟩).1 := congrArg Subtype.val hEq
      exact (huM (hv ▸ (ginv _).2)).elim
    · exact (huv (congrArg Subtype.val hEq).symm).elim
    · exact Fin.ext (by omega)
    · have hv : v = (ginv ⟨b.val - 1, by omega⟩).1 := congrArg Subtype.val hEq
      exact (hvM (hv ▸ (ginv _).2)).elim
    · have hv : (ginv ⟨a.val - 1, by omega⟩).1 = u := congrArg Subtype.val hEq
      exact (huM (hv ▸ (ginv _).2)).elim
    · have hv : (ginv ⟨a.val - 1, by omega⟩).1 = v := congrArg Subtype.val hEq
      exact (hvM (hv ▸ (ginv _).2)).elim
    · have hv := hginv_inj (Subtype.ext (Subtype.mk.inj hEq))
      have hv' := congrArg Fin.val hv; dsimp only at hv'
      exact Fin.ext (by omega)
  · intro i
    have hi := i.isLt
    constructor
    · dsimp only [ys]
      by_cases h0 : i.val = 0
      · rw [dite_eq_left h0]
        have hi0 : i = 0 := Fin.ext h0; rw [hi0]; exact hRu
      · rw [dite_eq_right h0, dite_eq_right (by omega)]
        have h := (hgap (ginv ⟨i.val - 1, by omega⟩)).2
        have hg_eq : (g (ginv ⟨i.val - 1, by omega⟩)).val = i.val - 1 := congrArg Fin.val (hginv_r _)
        have h1 : ps ⟨(g (ginv ⟨i.val - 1, by omega⟩)).val + 1, by omega⟩ = ps i :=
          congrArg ps (Fin.ext (by dsimp only; omega))
        rw [h1] at h; exact h
    · dsimp only [ys]
      rw [dite_eq_right (by omega : ¬ (i.val + 1 = 0))]
      by_cases h4 : i.val = 4
      · rw [dite_eq_left (by omega)]
        have hi4 : i = 4 := Fin.ext h4; rw [hi4]; exact hRv
      · rw [dite_eq_right (by omega)]
        have h := (hgap (ginv ⟨i.val, by omega⟩)).1
        have hg_eq : (g (ginv ⟨i.val, by omega⟩)).val = i.val := congrArg Fin.val (hginv_r _)
        have h1 : ps ⟨(g (ginv ⟨i.val, by omega⟩)).val, by omega⟩ = ps i :=
          congrArg ps (Fin.ext (by dsimp only; omega))
        have h2 : (⟨i.val + 1 - 1, by omega⟩ : Fin 4) = ⟨i.val, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [h1] at h; rw [h2]; exact h

/-- **Hall Gap-Matching Ten-Path Lemma (§4.1.2, lines 1122-1136):**
    Given `P` (`|P| = 5`), `u ≠ v` each seeing `>= 2` rows of `P`, and 4 internal labels `M` with
    `sum m <= 3`, `all m <= 2`, and (if `sum m = 3`) `all m <= 1` and `u` full to `P`, constructs
    a red 10-path from `u` to `v` through `P` using `M`. -/
private lemma ten_path_from_four {R : SimpleGraph V} {P M : Finset V} {u v : V}
    (hP : P.card = 5) (hM : M.card = 4) (huv : u ≠ v) (huM : u ∉ M) (hvM : v ∉ M)
    (hdu : 2 ≤ (P.filter (R.Adj u)).card) (hdv : 2 ≤ (P.filter (R.Adj v)).card)
    (hsum : ∑ a ∈ M, (P.filter fun p => ¬ R.Adj p a).card ≤ 3)
    (hle2 : ∀ a ∈ M, (P.filter fun p => ¬ R.Adj p a).card ≤ 2)
    (hsum3 : ∑ a ∈ M, (P.filter fun p => ¬ R.Adj p a).card = 3 →
      (∀ a ∈ M, (P.filter fun p => ¬ R.Adj p a).card ≤ 1) ∧ ∀ p ∈ P, R.Adj p u) :
    HasBipPath (fun (p : P) (a : ↥(insert u (insert v M))) => R.Adj p.1 a.1) 5
      ⟨u, mem_insert_self _ _⟩ ⟨v, mem_insert_of_mem (mem_insert_self _ _)⟩ := by
  let m (a : V) : ℕ := (P.filter fun p => ¬ R.Adj p a).card
  have hsum_m : ∑ a ∈ M, m a ≤ 3 := hsum
  have hle2_m : ∀ a ∈ M, m a ≤ 2 := hle2
  have hsum3_m : ∑ a ∈ M, m a = 3 → (∀ a ∈ M, m a ≤ 1) ∧ ∀ p ∈ P, R.Adj p u := hsum3
  -- Helper: pick distinct `p0, p4 ∈ P` with `R.Adj p0 u` and `R.Adj p4 v`.
  have hex_ends : ∃ p0 p4, p0 ∈ P ∧ p4 ∈ P ∧ p0 ≠ p4 ∧ R.Adj p0 u ∧ R.Adj p4 v := by
    obtain ⟨p0, hp0M⟩ := card_pos.mp (by omega : 0 < (P.filter (R.Adj u)).card)
    have hle : 1 ≤ ((P.filter (R.Adj v)).erase p0).card := by
      have := card_erase_le (s := P.filter (R.Adj v)) (a := p0)
      by_cases hm : p0 ∈ P.filter (R.Adj v)
      · rw [card_erase_of_mem hm]; omega
      · rw [erase_eq_of_notMem hm]; omega
    obtain ⟨p4, hp4M⟩ := card_pos.mp hle
    exact ⟨p0, p4, (mem_filter.mp hp0M).1, (mem_filter.mp (erase_subset _ _ hp4M)).1,
      (mem_erase.mp hp4M).1.symm, (mem_filter.mp hp0M).2.symm, (mem_filter.mp (erase_subset _ _ hp4M)).2.symm⟩
  -- Helper: order `P` from `(p0, p1, p2, p3, p4)` distinct in `P`:
  have mk_ps : ∀ p0 p1 p2 p3 p4 : V,
      p0 ∈ P → p1 ∈ P → p2 ∈ P → p3 ∈ P → p4 ∈ P →
      p0 ≠ p1 → p0 ≠ p2 → p0 ≠ p3 → p0 ≠ p4 →
      p1 ≠ p2 → p1 ≠ p3 → p1 ≠ p4 → p2 ≠ p3 → p2 ≠ p4 → p3 ≠ p4 →
      ∃ ps : Fin 5 → P, Function.Injective ps ∧
        (ps 0).1 = p0 ∧ (ps 1).1 = p1 ∧ (ps 2).1 = p2 ∧ (ps 3).1 = p3 ∧ (ps 4).1 = p4 := by
    intro p0 p1 p2 p3 p4 h0 h1 h2 h3 h4 h01 h02 h03 h04 h12 h13 h14 h23 h24 h34
    refine ⟨denseVec5 ⟨p0, h0⟩ ⟨p1, h1⟩ ⟨p2, h2⟩ ⟨p3, h3⟩ ⟨p4, h4⟩, ?_, rfl, rfl, rfl, rfl, rfl⟩
    exact dense_inj5
      (fun h => h01 (congrArg Subtype.val h)) (fun h => h02 (congrArg Subtype.val h))
      (fun h => h03 (congrArg Subtype.val h)) (fun h => h04 (congrArg Subtype.val h))
      (fun h => h12 (congrArg Subtype.val h)) (fun h => h13 (congrArg Subtype.val h))
      (fun h => h14 (congrArg Subtype.val h)) (fun h => h23 (congrArg Subtype.val h))
      (fun h => h24 (congrArg Subtype.val h)) (fun h => h34 (congrArg Subtype.val h))
  -- Subcase A: some `a0 ∈ M` has `m a0 = 2` (so the other 3 elements of `M` are FULL to `P`!).
  by_cases hex2 : ∃ a0 ∈ M, m a0 = 2
  · obtain ⟨a0, ha0M, hma0⟩ := hex2
    have hfull3 : ∀ a ∈ M, a ≠ a0 → ∀ p ∈ P, R.Adj p a := by
      intro a ha hne p hp; by_contra hnR
      have hm1 : 1 ≤ m a := card_pos.mpr ⟨p, mem_filter.mpr ⟨hp, hnR⟩⟩
      have hpair : ({a0, a} : Finset V) ⊆ M := insert_subset ha0M (singleton_subset_iff.mpr ha)
      have hle := sum_le_sum_of_subset (f := m) hpair
      rw [sum_pair hne.symm] at hle
      have h3 : ∑ x ∈ M, m x = 3 := by omega
      have := (hsum3_m h3).1 a0 ha0M; omega
    obtain ⟨p0, p4, hp0P, hp4P, hp04, hRp0, hRp4⟩ := hex_ends
    let Mid := (P.erase p0).erase p4
    have hMid : Mid.card = 3 := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hp04.symm, hp4P⟩), card_erase_of_mem hp0P, hP]
    let T := P.filter fun p => R.Adj p a0
    have hT : T.card = 3 := by
      have hp := Finset.card_filter_add_card_filter_not (s := P) (p := fun p => R.Adj p a0)
      change T.card + m a0 = P.card at hp; omega
    -- Build an ordering `ps` where `a0` fits in gap `0` (`{p0, p1}`) or gap `1` (`{p1, p2}`):
    have hex_ord : ∃ (ps : Fin 5 → P) (k0 : Fin 4), Function.Injective ps ∧
        R.Adj (ps 0).1 u ∧ R.Adj (ps 4).1 v ∧
        R.Adj (ps ⟨k0.val, by omega⟩).1 a0 ∧ R.Adj (ps ⟨k0.val + 1, by omega⟩).1 a0 := by
      by_cases hTM2 : 2 ≤ (T ∩ Mid).card
      · obtain ⟨p1, p2, hp1, hp2, hp12⟩ := extract_two hTM2
        have hp1M := (mem_inter.mp hp1).2; have hp2M := (mem_inter.mp hp2).2
        have hrem : 1 ≤ ((Mid.erase p1).erase p2).card := by
          rw [card_erase_of_mem (mem_erase.mpr ⟨hp12.symm, hp2M⟩), card_erase_of_mem hp1M, hMid]
        obtain ⟨p3, hp3M⟩ := card_pos.mp hrem
        have hmMid : ∀ q ∈ Mid, q ∈ P ∧ q ≠ p0 ∧ q ≠ p4 := fun q hq =>
          ⟨erase_subset _ _ (erase_subset _ _ hq), (mem_erase.mp (erase_subset _ _ hq)).1, (mem_erase.mp hq).1⟩
        have h1 := hmMid p1 hp1M; have h2 := hmMid p2 hp2M
        have h3 := hmMid p3 (erase_subset _ _ (erase_subset _ _ hp3M))
        obtain ⟨ps, hps, hs0, hs1, hs2, hs3, hs4⟩ := mk_ps p0 p1 p2 p3 p4 hp0P h1.1 h2.1 h3.1 hp4P
          h1.2.1.symm h2.2.1.symm h3.2.1.symm hp04 hp12
          (mem_erase.mp (erase_subset _ _ hp3M)).1.symm h1.2.2
          (mem_erase.mp hp3M).1.symm h2.2.2 h3.2.2
        exact ⟨ps, 1, hps, hs0.symm ▸ hRp0, hs4.symm ▸ hRp4,
          hs1.symm ▸ (mem_filter.mp (mem_inter.mp hp1).1).2,
          hs2.symm ▸ (mem_filter.mp (mem_inter.mp hp2).1).2⟩
      · -- `|(T ∩ Mid)| <= 1` and `|T| = 3`, `|P \ Mid| = 2`, so `p0 ∈ T` and `∃ p1 ∈ T ∩ Mid`!
        have hTM1 : 1 ≤ (T ∩ Mid).card := by
          have hsub : T \ Mid ⊆ {p0, p4} := by
            intro q hq; obtain ⟨hqT, hqnM⟩ := mem_sdiff.mp hq
            have hqP : q ∈ P := (mem_filter.mp hqT).1
            by_contra hnot; simp only [mem_insert, mem_singleton, not_or] at hnot
            exact hqnM (mem_erase.mpr ⟨hnot.2, mem_erase.mpr ⟨hnot.1, hqP⟩⟩)
          have hle2' : (T \ Mid).card ≤ 2 := (card_le_card hsub).trans card_le_two
          have hsd := card_inter_add_card_sdiff T Mid; omega
        have hp0T : p0 ∈ T := by
          by_contra hnot
          have hsub : T \ Mid ⊆ {p4} := by
            intro q hq; obtain ⟨hqT, hqnM⟩ := mem_sdiff.mp hq
            have hqP : q ∈ P := (mem_filter.mp hqT).1
            rw [mem_singleton]; by_contra hqp4
            exact hqnM (mem_erase.mpr ⟨hqp4, mem_erase.mpr ⟨fun h => hnot (h ▸ hqT), hqP⟩⟩)
          have hle1 : (T \ Mid).card ≤ 1 := (card_le_card hsub).trans (by simp)
          have hsd := card_inter_add_card_sdiff T Mid; omega
        obtain ⟨p1, hp1⟩ := card_pos.mp hTM1
        have hp1M := (mem_inter.mp hp1).2
        have hrem : 2 ≤ (Mid.erase p1).card := by rw [card_erase_of_mem hp1M, hMid]
        obtain ⟨p2, p3, hp2M, hp3M, hp23⟩ := extract_two hrem
        have hmMid : ∀ q ∈ Mid, q ∈ P ∧ q ≠ p0 ∧ q ≠ p4 := fun q hq =>
          ⟨erase_subset _ _ (erase_subset _ _ hq), (mem_erase.mp (erase_subset _ _ hq)).1, (mem_erase.mp hq).1⟩
        have h1 := hmMid p1 hp1M
        have h2 := hmMid p2 (erase_subset _ _ hp2M)
        have h3 := hmMid p3 (erase_subset _ _ hp3M)
        obtain ⟨ps, hps, hs0, hs1, hs2, hs3, hs4⟩ := mk_ps p0 p1 p2 p3 p4 hp0P h1.1 h2.1 h3.1 hp4P
          h1.2.1.symm h2.2.1.symm h3.2.1.symm hp04
          (mem_erase.mp hp2M).1.symm (mem_erase.mp hp3M).1.symm h1.2.2
          hp23 h2.2.2 h3.2.2
        exact ⟨ps, 0, hps, hs0.symm ▸ hRp0, hs4.symm ▸ hRp4,
          hs0.symm ▸ (mem_filter.mp hp0T).2,
          hs1.symm ▸ (mem_filter.mp (mem_inter.mp hp1).1).2⟩
    obtain ⟨ps, k0, hps, hRu, hRv, hRa0L, hRa0R⟩ := hex_ord
    -- Match `a0 ↦ k0` and the other 3 elements of `M.erase a0` bijectively into `(univ : Finset (Fin 4)).erase k0`!
    let M3 := M.erase a0
    have hM3 : M3.card = 3 := by rw [card_erase_of_mem ha0M, hM]
    let G3 : Finset (Fin 4) := univ.erase k0
    have hG3 : G3.card = 3 := by rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
    let eMG : M3 ≃ G3 := (M3.equivFinOfCardEq hM3).trans (G3.equivFinOfCardEq hG3).symm
    let g : M → Fin 4 := fun a =>
      if h : a.1 = a0 then k0 else (eMG ⟨a.1, mem_erase.mpr ⟨h, a.2⟩⟩).1
    have hg : Function.Injective g := by
      intro a b hEq; dsimp only [g] at hEq
      split_ifs at hEq with ha hb hb
      · exact Subtype.ext (ha.trans hb.symm)
      · exact ((mem_erase.mp (eMG _).2).1 hEq.symm).elim
      · exact ((mem_erase.mp (eMG _).2).1 hEq).elim
      · exact Subtype.ext (Subtype.mk.inj (eMG.injective (Subtype.ext hEq)))
    exact bipPath5_from_gaps hM huv huM hvM ps hps hRu hRv g hg fun a => by
      dsimp only [g]; split_ifs with ha
      · exact ⟨ha ▸ hRa0L, ha ▸ hRa0R⟩
      · exact ⟨hfull3 a.1 a.2 ha _ (ps _).2, hfull3 a.1 a.2 ha _ (ps _).2⟩
  · -- Subcase B: every `a ∈ M` has `m a <= 1`!
    push Not at hex2
    have hle1 : ∀ a ∈ M, m a ≤ 1 := fun a ha => by
      have := hle2_m a ha; have := hex2 a ha; omega
    -- At least one `a_full ∈ M` has `m a_full = 0` (since `M.card = 4` and `sum m <= 3`)!
    have hex_full : ∃ a_full ∈ M, m a_full = 0 := by
      by_contra hall; push Not at hall
      have hge4 : 4 ≤ ∑ a ∈ M, m a := by
        calc 4 = ∑ _a ∈ M, 1 := by rw [sum_const, hM, smul_eq_mul, mul_one]
          _ ≤ ∑ a ∈ M, m a := sum_le_sum fun a ha => by have := hall a ha; omega
      omega
    obtain ⟨a_full, hafM, hmaf⟩ := hex_full
    have hfull_af : ∀ p ∈ P, R.Adj p a_full := fun p hp => by
      by_contra hnR
      have : 1 ≤ m a_full := card_pos.mpr ⟨p, mem_filter.mpr ⟨hp, hnR⟩⟩; omega
    -- Check if `sum m = 3` AND all 3 elements of `M.erase a_full` miss the SAME row `q0 ∈ P`:
    by_cases hsame3 : ∑ a ∈ M, m a = 3 ∧ ∃ q0 ∈ P, ∀ a ∈ M.erase a_full, ¬ R.Adj q0 a
    · obtain ⟨h3, q0, hq0P, hmiss_q0⟩ := hsame3
      have hRu_all : ∀ p ∈ P, R.Adj p u := (hsum3_m h3).2
      have hq0_only : ∀ a ∈ M.erase a_full, ∀ p ∈ P, p ≠ q0 → R.Adj p a := by
        intro a ha p hp hpq; by_contra hnR
        have hsub : ({q0, p} : Finset V) ⊆ P.filter fun x => ¬ R.Adj x a := by
          intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl
          · exact mem_filter.mpr ⟨hq0P, hmiss_q0 a ha⟩
          · exact mem_filter.mpr ⟨hp, hnR⟩
        have hle := card_le_card hsub; rw [card_pair hpq.symm] at hle
        have := hle1 a (erase_subset _ _ ha); change (P.filter fun x => ¬ R.Adj x a).card ≤ 1 at this; omega
      have hle_p4 : 1 ≤ ((P.filter (R.Adj v)).erase q0).card := by
        by_cases hm : q0 ∈ P.filter (R.Adj v)
        · rw [card_erase_of_mem hm]; omega
        · rw [erase_eq_of_notMem hm]; omega
      obtain ⟨p4, hp4M⟩ := card_pos.mp hle_p4
      have hp4P : p4 ∈ P := (mem_filter.mp (erase_subset _ _ hp4M)).1
      have hp4q0 : p4 ≠ q0 := (mem_erase.mp hp4M).1
      have hRp4v : R.Adj p4 v := (mem_filter.mp (erase_subset _ _ hp4M)).2.symm
      let Mid := (P.erase q0).erase p4
      have hMid : Mid.card = 3 := by
        rw [card_erase_of_mem (mem_erase.mpr ⟨hp4q0, hp4P⟩), card_erase_of_mem hq0P, hP]
      obtain ⟨p1, p2, p3, hp1, hp2, hp3, h12, h13, h23⟩ := extract_three (by omega : 3 ≤ Mid.card)
      have hmMid : ∀ q ∈ Mid, q ∈ P ∧ q ≠ q0 ∧ q ≠ p4 := fun q hq =>
        ⟨erase_subset _ _ (erase_subset _ _ hq), (mem_erase.mp (erase_subset _ _ hq)).1, (mem_erase.mp hq).1⟩
      have h1 := hmMid p1 hp1; have h2 := hmMid p2 hp2; have h3' := hmMid p3 hp3
      obtain ⟨ps, hps, hs0, hs1, hs2, hs3, hs4⟩ := mk_ps q0 p1 p2 p3 p4 hq0P h1.1 h2.1 h3'.1 hp4P
        h1.2.1.symm h2.2.1.symm h3'.2.1.symm hp4q0.symm h12 h13 h1.2.2 h23 h2.2.2 h3'.2.2
      -- Assign `a_full ↦ 0` and `M.erase a_full` bijectively to `{1, 2, 3}`!
      let M3 := M.erase a_full
      have hM3 : M3.card = 3 := by rw [card_erase_of_mem hafM, hM]
      let G3 : Finset (Fin 4) := univ.erase 0
      have hG3 : G3.card = 3 := by rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
      let eMG : M3 ≃ G3 := (M3.equivFinOfCardEq hM3).trans (G3.equivFinOfCardEq hG3).symm
      let g : M → Fin 4 := fun a =>
        if h : a.1 = a_full then 0 else (eMG ⟨a.1, mem_erase.mpr ⟨h, a.2⟩⟩).1
      have hg : Function.Injective g := by
        intro a b hEq; dsimp only [g] at hEq
        split_ifs at hEq with ha hb hb
        · exact Subtype.ext (ha.trans hb.symm)
        · exact ((mem_erase.mp (eMG _).2).1 hEq.symm).elim
        · exact ((mem_erase.mp (eMG _).2).1 hEq).elim
        · exact Subtype.ext (Subtype.mk.inj (eMG.injective (Subtype.ext hEq)))
      exact bipPath5_from_gaps hM huv huM hvM ps hps (hs0.symm ▸ hRu_all q0 hq0P) (hs4.symm ▸ hRp4v) g hg fun a => by
        rcases a with ⟨a, haM⟩
        dsimp only [g]; split_ifs with ha
        · subst ha; exact ⟨hfull_af _ (ps _).2, hfull_af _ (ps _).2⟩
        · have hk_ne0 : (eMG ⟨a, mem_erase.mpr ⟨ha, haM⟩⟩).1 ≠ 0 := (mem_erase.mp (eMG _).2).1
          have hk_pos : 0 < (eMG ⟨a, mem_erase.mpr ⟨ha, haM⟩⟩).1.val := Nat.pos_of_ne_zero (fun h => hk_ne0 (Fin.ext h))
          have hne_q0 : ∀ j : Fin 5, 0 < j.val → (ps j).1 ≠ q0 := fun j hj hEq => by
            have h0 := hps (Subtype.ext (hEq.trans hs0.symm))
            have := congrArg Fin.val h0; omega
          exact ⟨hq0_only a (mem_erase.mpr ⟨ha, haM⟩) _ (ps _).2 (hne_q0 _ hk_pos),
            hq0_only a (mem_erase.mpr ⟨ha, haM⟩) _ (ps _).2 (hne_q0 _ (Nat.succ_pos _))⟩
    · -- Subcase B2: arbitrary ordering of `P` works via `hall_sdr`!
      obtain ⟨p0, p4, hp0P, hp4P, hp04, hRp0, hRp4⟩ := hex_ends
      let Mid := (P.erase p0).erase p4
      have hMid : Mid.card = 3 := by
        rw [card_erase_of_mem (mem_erase.mpr ⟨hp04.symm, hp4P⟩), card_erase_of_mem hp0P, hP]
      obtain ⟨p1, p2, p3, hp1, hp2, hp3, h12, h13, h23⟩ := extract_three (by omega : 3 ≤ Mid.card)
      have hmMid : ∀ q ∈ Mid, q ∈ P ∧ q ≠ p0 ∧ q ≠ p4 := fun q hq =>
        ⟨erase_subset _ _ (erase_subset _ _ hq), (mem_erase.mp (erase_subset _ _ hq)).1, (mem_erase.mp hq).1⟩
      have h1 := hmMid p1 hp1; have h2 := hmMid p2 hp2; have h3' := hmMid p3 hp3
      obtain ⟨ps, hps, hs0, _, _, _, hs4⟩ := mk_ps p0 p1 p2 p3 p4 hp0P h1.1 h2.1 h3'.1 hp4P
        h1.2.1.symm h2.2.1.symm h3'.2.1.symm hp04 h12 h13 h1.2.2 h23 h2.2.2 h3'.2.2
      have hps_bij : Function.Bijective ps :=
        (Fintype.bijective_iff_injective_and_card ps).mpr ⟨hps, by rw [Fintype.card_fin, Fintype.card_coe, hP]⟩
      let t : M → Finset (Fin 4) := fun a =>
        univ.filter fun i : Fin 4 => R.Adj (ps ⟨i.val, by omega⟩).1 a.1 ∧ R.Adj (ps ⟨i.val + 1, by omega⟩).1 a.1
      have hfin5_1 : ∀ r : Fin 5,
          2 ≤ ((univ : Finset (Fin 4)).filter fun i => i.val ≠ r.val ∧ i.val + 1 ≠ r.val).card := by decide
      have hfin5_2 : ∀ r1 r2 : Fin 5, r1 ≠ r2 →
          3 ≤ ((univ : Finset (Fin 4)).filter fun i =>
            (i.val ≠ r1.val ∧ i.val + 1 ≠ r1.val) ∨ (i.val ≠ r2.val ∧ i.val + 1 ≠ r2.val)).card := by decide
      have ht_ge2 : ∀ a : M, 2 ≤ (t a).card := by
        intro a
        by_cases h0 : m a = 0
        · have hall : t a = univ := by
            ext i; simp only [t, mem_filter, mem_univ, true_and, iff_true]
            have hfull_a : ∀ p ∈ P, R.Adj p a.1 := fun p hp => by
              by_contra hnR; have : 1 ≤ m a.1 := card_pos.mpr ⟨p, mem_filter.mpr ⟨hp, hnR⟩⟩; omega
            exact ⟨hfull_a _ (ps _).2, hfull_a _ (ps _).2⟩
          rw [hall, card_univ, Fintype.card_fin]; omega
        · have hm1 : m a.1 = 1 := by have := hle1 a.1 a.2; omega
          obtain ⟨q, hqEq⟩ := card_eq_one.mp hm1
          have hqP : q ∈ P := (mem_filter.mp (hqEq.symm ▸ mem_singleton_self _)).1
          obtain ⟨r, hr⟩ := hps_bij.2 ⟨q, hqP⟩
          have hsub : ((univ : Finset (Fin 4)).filter fun i => i.val ≠ r.val ∧ i.val + 1 ≠ r.val) ⊆ t a := by
            intro i hi; obtain ⟨_, h1', h2'⟩ := mem_filter.mp hi
            refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
            · by_contra hnR
              have hq' : (ps ⟨i.val, by omega⟩).1 = q :=
                mem_singleton.mp (hqEq ▸ mem_filter.mpr ⟨(ps _).2, hnR⟩)
              have := hps (Subtype.ext hq' |>.trans hr.symm)
              exact h1' (congrArg Fin.val this)
            · by_contra hnR
              have hq' : (ps ⟨i.val + 1, by omega⟩).1 = q :=
                mem_singleton.mp (hqEq ▸ mem_filter.mpr ⟨(ps _).2, hnR⟩)
              have := hps (Subtype.ext hq' |>.trans hr.symm)
              exact h2' (congrArg Fin.val this)
          exact (hfin5_1 r).trans (card_le_card hsub)
      have ht_full : ∀ a : M, m a.1 = 0 → (t a).card = 4 := by
        intro a h0
        have hall : t a = univ := by
          ext i; simp only [t, mem_filter, mem_univ, true_and, iff_true]
          have hfull_a : ∀ p ∈ P, R.Adj p a.1 := fun p hp => by
            by_contra hnR; have : 1 ≤ m a.1 := card_pos.mpr ⟨p, mem_filter.mpr ⟨hp, hnR⟩⟩; omega
          exact ⟨hfull_a _ (ps _).2, hfull_a _ (ps _).2⟩
        rw [hall, card_univ, Fintype.card_fin]
      have hHall : ∀ s : Finset M, s.card ≤ (s.biUnion t).card := by
        intro s
        by_cases hs0' : s.card = 0
        · omega
        · by_cases hs2 : s.card ≤ 2
          · obtain ⟨a, ha⟩ := card_pos.mp (by omega : 0 < s.card)
            exact hs2.trans ((ht_ge2 a).trans (card_le_card (subset_biUnion_of_mem t ha)))
          · by_cases hex0 : ∃ a ∈ s, m a.1 = 0
            · obtain ⟨a, ha, h0⟩ := hex0
              have h4 := ht_full a h0
              have hle4 : s.card ≤ 4 := (card_le_univ s).trans (by rw [Fintype.card_coe, hM])
              have hle_bi := card_le_card (subset_biUnion_of_mem t ha)
              omega
            · -- `s.card >= 3` and every `a ∈ s` has `m a = 1`: forces `s.card = 3`, `sum m = 3`, `a_full ∉ s`!
              push Not at hex0
              have hs_eq1 : ∀ a ∈ s, m a.1 = 1 := fun a ha => by
                have := hle1 a.1 a.2; have := hex0 a ha; omega
              have hsum_s : ∑ a ∈ s.image Subtype.val, m a = s.card := by
                rw [sum_image (fun _ _ _ _ h => Subtype.ext h)]
                calc ∑ a ∈ s, m a.1 = ∑ _a ∈ s, 1 := sum_congr rfl fun a ha => hs_eq1 a ha
                  _ = s.card := by simp
              have hsubM : s.image Subtype.val ⊆ M := fun x hx => by
                obtain ⟨a, _, rfl⟩ := mem_image.mp hx; exact a.2
              have hsum_le' := sum_le_sum_of_subset (f := m) hsubM
              have hs3 : s.card = 3 := by omega
              have hsum_eq3 : ∑ a ∈ M, m a = 3 := by omega
              have h_af_not : (⟨a_full, hafM⟩ : M) ∉ s := fun hm => hex0 _ hm hmaf
              have h_img_eq : s.image Subtype.val = M.erase a_full := by
                apply eq_of_subset_of_card_le
                · intro x hx; obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
                  exact mem_erase.mpr ⟨fun h => h_af_not ((show (⟨a_full, hafM⟩ : M) = a from Subtype.ext h.symm) ▸ ha), a.2⟩
                · rw [card_erase_of_mem hafM, hM, card_image_of_injective _ Subtype.val_injective]; omega
              -- By `¬ hsame3`, not all elements of `M.erase a_full` miss the same row!
              -- Pick `a1 ∈ s` (missing unique `q1 ∈ P`), then `∃ a2 ∈ s` with `R.Adj q1 a2` (so `a2` misses `q2 ≠ q1`)!
              obtain ⟨a1, ha1s⟩ := card_pos.mp (by omega : 0 < s.card)
              obtain ⟨q1, hq1Eq⟩ := card_eq_one.mp (hs_eq1 a1 ha1s)
              have hq1P : q1 ∈ P := (mem_filter.mp (hq1Eq.symm ▸ mem_singleton_self _)).1
              have hex_a2 : ∃ a2 ∈ s, R.Adj q1 a2.1 := by
                by_contra hall; push Not at hall
                apply hsame3; refine ⟨hsum_eq3, q1, hq1P, fun x hx => ?_⟩
                rw [← h_img_eq] at hx; obtain ⟨a, has, rfl⟩ := mem_image.mp hx
                exact hall a has
              obtain ⟨a2, ha2s, hRq1a2⟩ := hex_a2
              obtain ⟨q2, hq2Eq⟩ := card_eq_one.mp (hs_eq1 a2 ha2s)
              have hq2M : q2 ∈ P.filter fun p => ¬ R.Adj p a2.1 := hq2Eq.symm ▸ mem_singleton_self _
              have hq2P : q2 ∈ P := (mem_filter.mp hq2M).1
              have hq2_not : ¬ R.Adj q2 a2.1 := (mem_filter.mp hq2M).2
              have hq12 : q1 ≠ q2 := fun h => hq2_not (h ▸ hRq1a2)
              obtain ⟨r1, hr1⟩ := hps_bij.2 ⟨q1, hq1P⟩
              obtain ⟨r2, hr2⟩ := hps_bij.2 ⟨q2, hq2P⟩
              have hr12 : r1 ≠ r2 := fun h => hq12 (congrArg Subtype.val (hr1.symm.trans ((congrArg ps h).trans hr2)))
              have hsub : ((univ : Finset (Fin 4)).filter fun i =>
                  (i.val ≠ r1.val ∧ i.val + 1 ≠ r1.val) ∨ (i.val ≠ r2.val ∧ i.val + 1 ≠ r2.val)) ⊆
                  s.biUnion t := by
                intro i hi
                rcases (mem_filter.mp hi).2 with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
                · refine mem_biUnion.mpr ⟨a1, ha1s, mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩⟩
                  · by_contra hnR
                    have hq' : (ps ⟨i.val, by omega⟩).1 = q1 := mem_singleton.mp (hq1Eq ▸ mem_filter.mpr ⟨(ps _).2, hnR⟩)
                    exact h1' (congrArg Fin.val (hps (Subtype.ext hq' |>.trans hr1.symm)))
                  · by_contra hnR
                    have hq' : (ps ⟨i.val + 1, by omega⟩).1 = q1 := mem_singleton.mp (hq1Eq ▸ mem_filter.mpr ⟨(ps _).2, hnR⟩)
                    exact h2' (congrArg Fin.val (hps (Subtype.ext hq' |>.trans hr1.symm)))
                · refine mem_biUnion.mpr ⟨a2, ha2s, mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩⟩
                  · by_contra hnR
                    have hq' : (ps ⟨i.val, by omega⟩).1 = q2 := mem_singleton.mp (hq2Eq ▸ mem_filter.mpr ⟨(ps _).2, hnR⟩)
                    exact h1' (congrArg Fin.val (hps (Subtype.ext hq' |>.trans hr2.symm)))
                  · by_contra hnR
                    have hq' : (ps ⟨i.val + 1, by omega⟩).1 = q2 := mem_singleton.mp (hq2Eq ▸ mem_filter.mpr ⟨(ps _).2, hnR⟩)
                    exact h2' (congrArg Fin.val (hps (Subtype.ext hq' |>.trans hr2.symm)))
              have h3'' := (hfin5_2 r1 r2 hr12).trans (card_le_card hsub)
              omega
      obtain ⟨g, hg, hgt⟩ := hall_sdr t hHall
      exact bipPath5_from_gaps hM huv huM hvM ps hps (hs0.symm ▸ hRp0) (hs4.symm ▸ hRp4) g hg fun a =>
        (mem_filter.mp (hgt a)).2

/-- **Special Label-Star Case of §4.1.2 (lines 1138-1158):**
    When `H` (`|H| = 5`) is full red to `P` and full blue to `Q`, `w` (`w ∉ H`) is full red to `Q`
    and sees `>= 4` rows of `P` in blue, and `Y` (`|Y| = 5`, disjoint from `H ∪ {w}`) has every
    `y ∈ Y` seeing `>= 4` rows of `P` in blue, the bipartite label edges between `H` and `insert w Y`
    force a red or blue `C_{12}`. -/
private lemma ordinary_special_label_star {R B : SimpleGraph V}
    {P Q L1 L2 H Y : Finset V} {w : V}
    (hP : P.card = 5) (hQ : Q.card = 4) (hH : H.card = 5) (hY : Y.card = 5)
    (hL1 : 4 ≤ L1.card) (hL2 : 4 ≤ L2.card) (hL12 : Disjoint L1 L2)
    (hPQ : Disjoint P Q) (hPL : Disjoint P (L1 ∪ L2)) (hQL : Disjoint Q (L1 ∪ L2))
    (hHY : Disjoint H Y) (hwH : w ∉ H) (hwY : w ∉ Y)
    (hpart : insert w (H ∪ Y) = L1 ∪ L2)
    (hQL_cov : ∀ q ∈ Q, ∀ y ∈ L1 ∪ L2, R.Adj q y ∨ B.Adj q y)
    (hL_cov : ∀ u ∈ L1, ∀ v ∈ L2, R.Adj u v ∨ B.Adj u v)
    (hH_P : ∀ h ∈ H, ∀ p ∈ P, R.Adj p h)
    (hH_Q : ∀ h ∈ H, ∀ q ∈ Q, B.Adj q h)
    (hw_Q : ∀ q ∈ Q, R.Adj q w)
    (hw_P : 4 ≤ (P.filter (B.Adj w)).card)
    (hY_P : ∀ y ∈ Y, 4 ≤ (P.filter (B.Adj y)).card)
    (hnoR : ¬ (cycleGraph 12 ⊑ R)) (hnoB : ¬ (cycleGraph 12 ⊑ B)) :
    False := by
  let Yw := insert w Y
  have hdisj_PQ_H : Disjoint P H ∧ Disjoint Q H :=
    ⟨hPL.mono_right (fun x hx => hpart ▸ mem_insert_of_mem (mem_union_left _ hx)),
     hQL.mono_right (fun x hx => hpart ▸ mem_insert_of_mem (mem_union_left _ hx))⟩
  have hdisj_PQ_Yw : Disjoint P Yw ∧ Disjoint Q Yw :=
    ⟨hPL.mono_right (fun x hx => hpart ▸ (by
      rcases mem_insert.mp hx with rfl | hxY; exact mem_insert_self _ _; exact mem_insert_of_mem (mem_union_right _ hxY))),
     hQL.mono_right (fun x hx => hpart ▸ (by
      rcases mem_insert.mp hx with rfl | hxY; exact mem_insert_self _ _; exact mem_insert_of_mem (mem_union_right _ hxY)))⟩
  have hdisj_HYw : Disjoint H Yw := by
    rw [Finset.disjoint_left]; intro x hxH hxYw
    rcases mem_insert.mp hxYw with rfl | hxY; exact hwH hxH; exact Finset.disjoint_left.mp hHY hxH hxY
  -- 1. No two disjoint blue edges between `H` and `Yw`:
  have hB_no_disj : ∀ h1 ∈ H, ∀ h2 ∈ H, h1 ≠ h2 → ∀ z1 ∈ Yw, ∀ z2 ∈ Yw, z1 ≠ z2 →
      ¬ (B.Adj h1 z1 ∧ B.Adj h2 z2) := by
    intro h1 hh1 h2 hh2 hh12 z1 hz1 z2 hz2 hz12 ⟨hB1, hB2⟩
    refine blue_cross_no_two_disjoint hQ (by omega) hdisj_PQ_H.2 hdisj_HYw hdisj_PQ_Yw.2
      (fun q hq => by
        have : H.filter (fun h => ¬ B.Adj q h) = ∅ := by
          rw [filter_eq_empty_iff]; intro h hh; push Not; exact hH_Q h hh q hq
        rw [this]; simp)
      (fun h hh => by
        have : Q.filter (B.Adj h) = Q := by
          ext q; simp only [mem_filter, and_iff_left_iff_imp]; intro hq; exact (hH_Q h hh q hq).symm
        rw [this, hQ]; omega)
      (fun x1 hx1 x2 hx2 _ => by
        have hd1 : 4 ≤ (P.filter (B.Adj x1)).card := by
          rcases mem_insert.mp hx1 with rfl | h1; exact hw_P; exact hY_P x1 h1
        have hd2 : 4 ≤ (P.filter (B.Adj x2)).card := by
          rcases mem_insert.mp hx2 with rfl | h2; exact hw_P; exact hY_P x2 h2
        have hinter : ((P.filter (B.Adj x1)) ∩ (P.filter (B.Adj x2))).Nonempty := by
          rw [← card_pos]
          have hcu := card_union_add_card_inter (P.filter (B.Adj x1)) (P.filter (B.Adj x2))
          have hun : ((P.filter (B.Adj x1)) ∪ (P.filter (B.Adj x2))).card ≤ 5 :=
            (card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))).trans (by omega)
          omega
        obtain ⟨p, hp⟩ := hinter
        have hpP := (mem_filter.mp (mem_inter.mp hp).1).1
        exact ⟨p, Finset.disjoint_left.mp hPQ hpP, Finset.disjoint_left.mp hdisj_PQ_H.1 hpP,
          Finset.disjoint_left.mp hdisj_PQ_Yw.1 hpP,
          (mem_filter.mp (mem_inter.mp hp).1).2.symm, (mem_filter.mp (mem_inter.mp hp).2).2.symm⟩)
      hnoB hh1 hh2 hh12 hz1 hz2 hz12 hB1 hB2
  -- 2. Blue `Q, Y` edges have no two disjoint edges (explicit blue 12-cycle!):
  have hQY_no_disj : ∀ q1 ∈ Q, ∀ q2 ∈ Q, q1 ≠ q2 → ∀ y1 ∈ Y, ∀ y2 ∈ Y, y1 ≠ y2 →
      ¬ (B.Adj q1 y1 ∧ B.Adj q2 y2) := by
    intro q1 hq1 q2 hq2 hq12 y1 hy1 y2 hy2 hy12 ⟨hB1, hB2⟩
    obtain ⟨h1, h2, hh1, hh2, hh12⟩ := extract_two (by omega : 2 ≤ H.card)
    obtain ⟨q3, hq3M⟩ := card_pos.mp (by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hq12.symm, hq2⟩), card_erase_of_mem hq1, hQ]; omega
      : 0 < ((Q.erase q1).erase q2).card)
    have hq3Q : q3 ∈ Q := erase_subset _ _ (erase_subset _ _ hq3M)
    have hq31 : q3 ≠ q1 := (mem_erase.mp (erase_subset _ _ hq3M)).1
    have hq32 : q3 ≠ q2 := (mem_erase.mp hq3M).1
    obtain ⟨y3, y4, hy3M, hy4M, hy34⟩ := extract_two (by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hy12.symm, hy2⟩), card_erase_of_mem hy1, hY]; omega
      : 2 ≤ ((Y.erase y1).erase y2).card)
    have hy3Y : y3 ∈ Y := erase_subset _ _ (erase_subset _ _ hy3M)
    have hy31 : y3 ≠ y1 := (mem_erase.mp (erase_subset _ _ hy3M)).1
    have hy32 : y3 ≠ y2 := (mem_erase.mp hy3M).1
    have hy4Y : y4 ∈ Y := erase_subset _ _ (erase_subset _ _ hy4M)
    have hy41 : y4 ≠ y1 := (mem_erase.mp (erase_subset _ _ hy4M)).1
    have hy42 : y4 ≠ y2 := (mem_erase.mp hy4M).1
    have hcomm3 : ∀ a ∈ Y, ∀ b ∈ Y, 3 ≤ ((P.filter (B.Adj a)) ∩ (P.filter (B.Adj b))).card := by
      intro a ha b hb
      have hcu := card_union_add_card_inter (P.filter (B.Adj a)) (P.filter (B.Adj b))
      have hun : ((P.filter (B.Adj a)) ∪ (P.filter (B.Adj b))).card ≤ 5 :=
        (card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))).trans (by omega)
      have := hY_P a ha; have := hY_P b hb; omega
    obtain ⟨p1, hp1M⟩ := card_pos.mp (by have := hcomm3 y1 hy1 y3 hy3Y; omega
      : 0 < ((P.filter (B.Adj y1)) ∩ (P.filter (B.Adj y3))).card)
    have hp1P : p1 ∈ P := (mem_filter.mp (mem_inter.mp hp1M).1).1
    have hBp1y1 : B.Adj p1 y1 := (mem_filter.mp (mem_inter.mp hp1M).1).2.symm
    have hBp1y3 : B.Adj p1 y3 := (mem_filter.mp (mem_inter.mp hp1M).2).2.symm
    obtain ⟨p2, hp2M⟩ := card_pos.mp (by
      have h3 := hcomm3 y3 hy3Y y4 hy4Y
      by_cases hm : p1 ∈ (P.filter (B.Adj y3)) ∩ (P.filter (B.Adj y4))
      · rw [card_erase_of_mem hm]; omega
      · rw [erase_eq_of_notMem hm]; omega
      : 0 < (((P.filter (B.Adj y3)) ∩ (P.filter (B.Adj y4))).erase p1).card)
    have hp21 : p2 ≠ p1 := (mem_erase.mp hp2M).1
    have hp2I := erase_subset _ _ hp2M
    have hp2P : p2 ∈ P := (mem_filter.mp (mem_inter.mp hp2I).1).1
    have hBp2y3 : B.Adj p2 y3 := (mem_filter.mp (mem_inter.mp hp2I).1).2.symm
    have hBp2y4 : B.Adj p2 y4 := (mem_filter.mp (mem_inter.mp hp2I).2).2.symm
    obtain ⟨p3, hp3M⟩ := card_pos.mp (by
      have h3 := hcomm3 y4 hy4Y y2 hy2
      have hle : (((P.filter (B.Adj y4)) ∩ (P.filter (B.Adj y2))) \ {p1, p2}).card ≥ 1 := by
        have hsd := card_inter_add_card_sdiff ((P.filter (B.Adj y4)) ∩ (P.filter (B.Adj y2))) ({p1, p2} : Finset V)
        have hle2' : (((P.filter (B.Adj y4)) ∩ (P.filter (B.Adj y2))) ∩ {p1, p2}).card ≤ 2 :=
          (card_le_card inter_subset_right).trans card_le_two
        omega
      omega : 0 < (((P.filter (B.Adj y4)) ∩ (P.filter (B.Adj y2))) \ {p1, p2}).card)
    have hp3I := (mem_sdiff.mp hp3M).1
    have hp3_not : p3 ≠ p1 ∧ p3 ≠ p2 := by
      have hm := (mem_sdiff.mp hp3M).2; simp only [mem_insert, mem_singleton, not_or] at hm; exact hm
    have hp3P : p3 ∈ P := (mem_filter.mp (mem_inter.mp hp3I).1).1
    have hBp3y4 : B.Adj p3 y4 := (mem_filter.mp (mem_inter.mp hp3I).1).2.symm
    have hBp3y2 : B.Adj p3 y2 := (mem_filter.mp (mem_inter.mp hp3I).2).2.symm
    -- Disjointness helpers between `P, Q, H, Y`:
    have dPQ : ∀ p ∈ P, ∀ q ∈ Q, p ≠ q := fun p hp q hq h => Finset.disjoint_left.mp hPQ hp (h ▸ hq)
    have dPH : ∀ p ∈ P, ∀ h ∈ H, p ≠ h := fun p hp h hh hEq => Finset.disjoint_left.mp hdisj_PQ_H.1 hp (hEq ▸ hh)
    have dPY : ∀ p ∈ P, ∀ y ∈ Y, p ≠ y := fun p hp y hy hEq => Finset.disjoint_left.mp hdisj_PQ_Yw.1 hp (hEq ▸ mem_insert_of_mem hy)
    have dQH : ∀ q ∈ Q, ∀ h ∈ H, q ≠ h := fun q hq h hh hEq => Finset.disjoint_left.mp hdisj_PQ_H.2 hq (hEq ▸ hh)
    have dQY : ∀ q ∈ Q, ∀ y ∈ Y, q ≠ y := fun q hq y hy hEq => Finset.disjoint_left.mp hdisj_PQ_Yw.2 hq (hEq ▸ mem_insert_of_mem hy)
    have dHY : ∀ h ∈ H, ∀ y ∈ Y, h ≠ y := fun h hh y hy hEq => Finset.disjoint_left.mp hHY hh (hEq ▸ hy)
    let C : List V := [q1, h1, q3, h2, q2, y2, p3, y4, p2, y3, p1, y1]
    have hnd : C.Nodup := by
      simp only [C, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
      refine ⟨⟨dQH _ hq1 _ hh1, hq31.symm, dQH _ hq1 _ hh2, hq12, dQY _ hq1 _ hy2, (dPQ _ hp3P _ hq1).symm,
          dQY _ hq1 _ hy4Y, (dPQ _ hp2P _ hq1).symm, dQY _ hq1 _ hy3Y, (dPQ _ hp1P _ hq1).symm, dQY _ hq1 _ hy1⟩,
        ⟨(dQH _ hq3Q _ hh1).symm, hh12, (dQH _ hq2 _ hh1).symm, dHY _ hh1 _ hy2, (dPH _ hp3P _ hh1).symm,
          dHY _ hh1 _ hy4Y, (dPH _ hp2P _ hh1).symm, dHY _ hh1 _ hy3Y, (dPH _ hp1P _ hh1).symm, dHY _ hh1 _ hy1⟩,
        ⟨dQH _ hq3Q _ hh2, hq32, dQY _ hq3Q _ hy2, (dPQ _ hp3P _ hq3Q).symm,
          dQY _ hq3Q _ hy4Y, (dPQ _ hp2P _ hq3Q).symm, dQY _ hq3Q _ hy3Y, (dPQ _ hp1P _ hq3Q).symm, dQY _ hq3Q _ hy1⟩,
        ⟨(dQH _ hq2 _ hh2).symm, dHY _ hh2 _ hy2, (dPH _ hp3P _ hh2).symm,
          dHY _ hh2 _ hy4Y, (dPH _ hp2P _ hh2).symm, dHY _ hh2 _ hy3Y, (dPH _ hp1P _ hh2).symm, dHY _ hh2 _ hy1⟩,
        ⟨dQY _ hq2 _ hy2, (dPQ _ hp3P _ hq2).symm, dQY _ hq2 _ hy4Y, (dPQ _ hp2P _ hq2).symm,
          dQY _ hq2 _ hy3Y, (dPQ _ hp1P _ hq2).symm, dQY _ hq2 _ hy1⟩,
        ⟨(dPY _ hp3P _ hy2).symm, hy42.symm, (dPY _ hp2P _ hy2).symm, hy32.symm, (dPY _ hp1P _ hy2).symm, hy12.symm⟩,
        ⟨dPY _ hp3P _ hy4Y, hp3_not.2, dPY _ hp3P _ hy3Y, hp3_not.1, dPY _ hp3P _ hy1⟩,
        ⟨(dPY _ hp2P _ hy4Y).symm, hy34.symm, (dPY _ hp1P _ hy4Y).symm, hy41⟩,
        ⟨dPY _ hp2P _ hy3Y, hp21, dPY _ hp2P _ hy1⟩,
        ⟨(dPY _ hp1P _ hy3Y).symm, hy31⟩,
        dPY _ hp1P _ hy1⟩
    have hch : C.IsChain B.Adj := by
      simp only [C, List.isChain_cons_cons, List.isChain_singleton, and_true]
      exact ⟨hH_Q h1 hh1 q1 hq1, (hH_Q h1 hh1 q3 hq3Q).symm, hH_Q h2 hh2 q3 hq3Q,
        (hH_Q h2 hh2 q2 hq2).symm, hB2, hBp3y2.symm, hBp3y4, hBp2y4.symm, hBp2y3, hBp1y3.symm, hBp1y1⟩
    exact hnoB (cycle12_of_list C rfl hnd hch hB1.symm)
  -- 3. By `bip_no_two_disjoint_is_star`, obtain `Y_good ⊆ Y` of size 4 where every `y ∈ Y_good` sees `>= 3` red in `Q`:
  have hex_Yg : ∃ Yg ⊆ Y, Yg.card = 4 ∧ ∀ y ∈ Yg, 3 ≤ (Q.filter (R.Adj y)).card := by
    have hR_of_le1 : ∀ y ∈ Y, (Q.filter (B.Adj y)).card ≤ 1 → 3 ≤ (Q.filter (R.Adj y)).card := by
      intro y hy hB1
      have hsumQ := Finset.card_filter_add_card_filter_not (s := Q) (p := B.Adj y)
      have hsub : Q.filter (fun q => ¬ B.Adj y q) ⊆ Q.filter (R.Adj y) := fun q hq => by
        obtain ⟨hqQ, hnB⟩ := mem_filter.mp hq
        have hyL : y ∈ L1 ∪ L2 := hpart ▸ mem_insert_of_mem (mem_union_right _ hy)
        exact mem_filter.mpr ⟨hqQ, ((hQL_cov q hqQ y hyL).resolve_right (fun h => hnB h.symm)).symm⟩
      have hle := card_le_card hsub; omega
    rcases bip_no_two_disjoint_is_star hQY_no_disj with hempty | ⟨q0, _, hallQ⟩ | ⟨y0, hy0, hallY⟩
    · obtain ⟨Yg, hsub, hcard⟩ := exists_subset_card_eq (by omega : 4 ≤ Y.card)
      refine ⟨Yg, hsub, hcard, fun y hy => hR_of_le1 y (hsub hy) ?_⟩
      have : Q.filter (B.Adj y) = ∅ := by
        rw [filter_eq_empty_iff]; intro q hq hB; exact hempty q hq y (hsub hy) hB.symm
      rw [this]; simp
    · obtain ⟨Yg, hsub, hcard⟩ := exists_subset_card_eq (by omega : 4 ≤ Y.card)
      refine ⟨Yg, hsub, hcard, fun y hy => hR_of_le1 y (hsub hy) ?_⟩
      have : Q.filter (B.Adj y) ⊆ {q0} := fun q hq =>
        mem_singleton.mpr (hallQ q (mem_filter.mp hq).1 y (hsub hy) (mem_filter.mp hq).2.symm)
      exact (card_le_card this).trans (by simp)
    · refine ⟨Y.erase y0, erase_subset _ _, by rw [card_erase_of_mem hy0, hY], fun y hy => hR_of_le1 y (erase_subset _ _ hy) ?_⟩
      have : Q.filter (B.Adj y) = ∅ := by
        rw [filter_eq_empty_iff]; intro q hq hB
        exact (mem_erase.mp hy).1 (hallY q hq y (erase_subset _ _ hy) hB.symm)
      rw [this]; simp
  obtain ⟨Yg, hYg_sub, hYg_card, hYg_R⟩ := hex_Yg
  let Z := insert w Yg
  have hZ_sub : Z ⊆ Yw := insert_subset (mem_insert_self _ _) (hYg_sub.trans (subset_insert _ _))
  have hZ_card : Z.card = 5 := by rw [card_insert_of_notMem (fun h => hwY (hYg_sub h)), hYg_card]
  -- 4. Red links between `H` and `Z` ALSO have no two disjoint edges (apply `blue_cross_no_two_disjoint` to `R` with `P4 ⊆ P`)!
  obtain ⟨P4, hP4_sub, hP4_card⟩ := exists_subset_card_eq (by omega : 4 ≤ P.card)
  have hR_no_disj : ∀ h1 ∈ H, ∀ h2 ∈ H, h1 ≠ h2 → ∀ z1 ∈ Z, ∀ z2 ∈ Z, z1 ≠ z2 →
      ¬ (R.Adj h1 z1 ∧ R.Adj h2 z2) := by
    intro h1 hh1 h2 hh2 hh12 z1 hz1 z2 hz2 hz12 ⟨hR1, hR2⟩
    refine blue_cross_no_two_disjoint hP4_card (by omega)
      (hdisj_PQ_H.1.mono_left hP4_sub) (hdisj_HYw.mono_right hZ_sub)
      (hdisj_PQ_Yw.1.mono hP4_sub hZ_sub)
      (fun p hp => by
        have : H.filter (fun h => ¬ R.Adj p h) = ∅ := by
          rw [filter_eq_empty_iff]; intro h hh; push Not; exact hH_P h hh p (hP4_sub hp)
        rw [this]; simp)
      (fun h hh => by
        have : P4.filter (R.Adj h) = P4 := by
          ext p; simp only [mem_filter, and_iff_left_iff_imp]; intro hp; exact (hH_P h hh p (hP4_sub hp)).symm
        rw [this, hP4_card]; omega)
      (fun x1 hx1 x2 hx2 _ => by
        have hd1 : 3 ≤ (Q.filter (R.Adj x1)).card := by
          rcases mem_insert.mp hx1 with hx1w | h1
          · rw [hx1w]
            have : Q.filter (R.Adj w) = Q := by
              ext q; simp only [mem_filter, and_iff_left_iff_imp]; intro hq; exact (hw_Q q hq).symm
            rw [this, hQ]; omega
          · exact hYg_R x1 h1
        have hd2 : 3 ≤ (Q.filter (R.Adj x2)).card := by
          rcases mem_insert.mp hx2 with hx2w | h2
          · rw [hx2w]
            have : Q.filter (R.Adj w) = Q := by
              ext q; simp only [mem_filter, and_iff_left_iff_imp]; intro hq; exact (hw_Q q hq).symm
            rw [this, hQ]; omega
          · exact hYg_R x2 h2
        have hinter : ((Q.filter (R.Adj x1)) ∩ (Q.filter (R.Adj x2))).Nonempty := by
          rw [← card_pos]
          have hcu := card_union_add_card_inter (Q.filter (R.Adj x1)) (Q.filter (R.Adj x2))
          have hun : ((Q.filter (R.Adj x1)) ∪ (Q.filter (R.Adj x2))).card ≤ 4 :=
            (card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))).trans (by omega)
          omega
        obtain ⟨q, hq⟩ := hinter
        have hqQ := (mem_filter.mp (mem_inter.mp hq).1).1
        exact ⟨q, Finset.disjoint_right.mp (hPQ.mono_left hP4_sub) hqQ,
          Finset.disjoint_left.mp hdisj_PQ_H.2 hqQ,
          Finset.disjoint_left.mp (hdisj_PQ_Yw.2.mono_right hZ_sub) hqQ,
          (mem_filter.mp (mem_inter.mp hq).1).2.symm, (mem_filter.mp (mem_inter.mp hq).2).2.symm⟩)
      hnoR hh1 hh2 hh12 hz1 hz2 hz12 hR1 hR2
  -- 5. `H` and `Z` have a 3-matching across `L1 × L2`, forcing 2 disjoint edges of the same colour!
  have hHZ_disj : Disjoint H Z := hdisj_HYw.mono_right hZ_sub
  have hH_L : H ⊆ L1 ∪ L2 := fun x hx => hpart ▸ mem_insert_of_mem (mem_union_left _ hx)
  have hZ_L : Z ⊆ L1 ∪ L2 := fun x hx => hpart ▸ (by
    rcases mem_insert.mp hx with rfl | hxY; exact mem_insert_self _ _; exact mem_insert_of_mem (mem_union_right _ (hYg_sub hxY)))
  have hL_diff : ((L1 ∪ L2) \ (H ∪ Z)).card ≤ 1 := by
    have hHZ_card : (H ∪ Z).card = 10 := by rw [card_union_of_disjoint hHZ_disj, hH, hZ_card]
    have hL_card : (L1 ∪ L2).card = 11 := by
      rw [← hpart, card_insert_of_notMem (by simp [hwH, hwY]), card_union_of_disjoint hHY, hH, hY]
    have hsd := card_sdiff_add_card_eq_card (union_subset hH_L hZ_L)
    omega
  have hL1_3 : 3 ≤ ((H ∪ Z) ∩ L1).card := by
    have hsub : L1 \ ((H ∪ Z) ∩ L1) ⊆ (L1 ∪ L2) \ (H ∪ Z) := fun x hx => by
      obtain ⟨hx1, hxn⟩ := mem_sdiff.mp hx
      exact mem_sdiff.mpr ⟨mem_union_left _ hx1, fun h => hxn (mem_inter.mpr ⟨h, hx1⟩)⟩
    have hsd := card_sdiff_add_card_eq_card (show (H ∪ Z) ∩ L1 ⊆ L1 from inter_subset_right)
    have hle := (card_le_card hsub).trans hL_diff; omega
  have hL2_3 : 3 ≤ ((H ∪ Z) ∩ L2).card := by
    have hsub : L2 \ ((H ∪ Z) ∩ L2) ⊆ (L1 ∪ L2) \ (H ∪ Z) := fun x hx => by
      obtain ⟨hx2, hxn⟩ := mem_sdiff.mp hx
      exact mem_sdiff.mpr ⟨mem_union_right _ hx2, fun h => hxn (mem_inter.mpr ⟨h, hx2⟩)⟩
    have hsd := card_sdiff_add_card_eq_card (show (H ∪ Z) ∩ L2 ⊆ L2 from inter_subset_right)
    have hle := (card_le_card hsub).trans hL_diff; omega
  obtain ⟨a1, a2, a3, b1, b2, b3, ha1, ha2, ha3, hb1, hb2, hb3, h12a, h13a, h23a, h12b, h13b, h23b, hc1, hc2, hc3⟩ :=
    cross_matching_three hL12 hHZ_disj hH_L hZ_L (by omega) (by omega) hL1_3 hL2_3
  have hcov_pair : ∀ a b, ((a ∈ L1 ∧ b ∈ L2) ∨ (a ∈ L2 ∧ b ∈ L1)) → R.Adj a b ∨ B.Adj a b := fun a b h => by
    rcases h with ⟨h1, h2⟩ | ⟨h2, h1⟩
    · exact hL_cov a h1 b h2
    · exact (hL_cov b h1 a h2).imp SimpleGraph.Adj.symm SimpleGraph.Adj.symm
  rcases three_matching_two_same_color ha1 ha2 ha3 hb1 hb2 hb3 h12a h13a h23a h12b h13b h23b
      (hcov_pair _ _ hc1) (hcov_pair _ _ hc2) (hcov_pair _ _ hc3) with
    ⟨x1, x2, y1, y2, hx1, hx2, hx12, hy1, hy2, hy12, hR1, hR2⟩ |
    ⟨x1, x2, y1, y2, hx1, hx2, hx12, hy1, hy2, hy12, hB1, hB2⟩
  · exact hR_no_disj x1 hx1 x2 hx2 hx12 y1 hy1 y2 hy2 hy12 ⟨hR1, hR2⟩
  · exact hB_no_disj x1 hx1 x2 hx2 hx12 y1 (hZ_sub hy1) y2 (hZ_sub hy2) hy12 ⟨hB1, hB2⟩

/-- **Ordinary Majority Case (§4.1.2, lines 1083-1187):**
    Given `Rows = P ∪ Q` (`|P| = 5, |Q| = 4`), `L = L1 ∪ L2` (`4 <= |L1|, 4 <= |L2|, |L| = 11`),
    and majority-red family `A ⊆ L` (`|A| >= 6`) such that every `q ∈ Q` sees `<= 1` label of `A`
    in red, derives a contradiction from `¬ C_{12} ⊑ R` and `¬ C_{12} ⊑ B`. -/
private lemma ordinary_majority_case {R B : SimpleGraph V} (hRB : Disjoint R B)
    {Rows P L1 L2 A : Finset V}
    (hRows : Rows.card = 9) (hPsub : P ⊆ Rows) (hP : P.card = 5)
    (hL1 : 4 ≤ L1.card) (hL2 : 4 ≤ L2.card) (hLsum : L1.card + L2.card = 11)
    (hT : CompleteTripartiteOn R B Rows L1 L2)
    (hnoR1 : ∀ u ∈ L1, ∀ v ∈ L1, ¬ R.Adj u v) (hnoR2 : ∀ u ∈ L2, ∀ v ∈ L2, ¬ R.Adj u v)
    (hnoB1 : ∀ u ∈ L1, ∀ v ∈ L1, ¬ B.Adj u v) (hnoB2 : ∀ u ∈ L2, ∀ v ∈ L2, ¬ B.Adj u v)
    (hAsub : A ⊆ L1 ∪ L2) (hA6 : 6 ≤ A.card)
    (hAdef : A = (L1 ∪ L2).filter fun y => 5 ≤ (Rows.filter (R.Adj y)).card)
    (hQ1 : ∀ q ∈ Rows \ P, (A.filter (R.Adj q)).card ≤ 1)
    (hnoR : ¬ (cycleGraph 12 ⊑ R)) (hnoB : ¬ (cycleGraph 12 ⊑ B)) :
    False := by
  set Q := Rows \ P
  set L := L1 ∪ L2
  have hPQ : Disjoint P Q := disjoint_sdiff_self_right
  have hQ : Q.card = 4 := by
    have h1 := card_sdiff_add_card_eq_card hPsub
    change Q.card + P.card = Rows.card at h1; omega
  have hPQ_eq : P ∪ Q = Rows := union_sdiff_of_subset hPsub
  have hL12 : Disjoint L1 L2 := hT.2.2.1
  have hLcard : L.card = 11 := by rw [card_union_of_disjoint hL12]; omega
  have hRL_disj : Disjoint Rows L := disjoint_union_right.mpr ⟨hT.1, hT.2.1⟩
  have hPL_disj : Disjoint P L := hRL_disj.mono_left hPsub
  have hQL_disj : Disjoint Q L := hRL_disj.mono_left sdiff_subset
  have hRL_cov : ∀ r ∈ Rows, ∀ y ∈ L, R.Adj r y ∨ B.Adj r y := fun r hr y hy => by
    rcases mem_union.mp hy with h1 | h2
    · exact hT.2.2.2.1 r hr y h1
    · exact hT.2.2.2.2.1 r hr y h2
  have hR_iff_not_B : ∀ r ∈ Rows, ∀ y ∈ L, R.Adj r y ↔ ¬ B.Adj r y := fun r hr y hy =>
    ⟨fun hR hB => hRB.le_bot (⟨hR, hB⟩ : (R ⊓ B).Adj r y), fun hnB => (hRL_cov r hr y hy).resolve_right hnB⟩
  -- Degree notation: `rdeg y = |P.filter (R.Adj y)|`, `bdeg y = |Q.filter (B.Adj y)|`, `rmiss y = |P.filter (¬ R.Adj · y)|`.
  let rdeg (y : V) : ℕ := (P.filter (R.Adj y)).card
  let bdeg (y : V) : ℕ := (Q.filter (B.Adj y)).card
  let rmiss (y : V) : ℕ := (P.filter fun p => ¬ R.Adj p y).card
  have hrmiss_add : ∀ y : V, rdeg y + rmiss y = 5 := fun y => by
    have h1 := Finset.card_filter_add_card_filter_not (s := P) (p := fun p => R.Adj p y)
    have hEq : (P.filter fun p => R.Adj p y) = P.filter (R.Adj y) := by
      ext p; simp only [mem_filter]; exact and_congr_right fun _ => ⟨SimpleGraph.Adj.symm, SimpleGraph.Adj.symm⟩
    rw [hEq, hP] at h1; exact h1
  have hQdeg_add : ∀ y ∈ L, (Q.filter (R.Adj y)).card + bdeg y = 4 := fun y hy => by
    have h1 := Finset.card_filter_add_card_filter_not (s := Q) (p := fun q => B.Adj q y)
    have hEqR : (Q.filter fun q => ¬ B.Adj q y) = Q.filter (R.Adj y) := by
      ext q; simp only [mem_filter]; exact and_congr_right fun hq => by
        rw [← hR_iff_not_B q (sdiff_subset hq) y hy]; exact ⟨SimpleGraph.Adj.symm, SimpleGraph.Adj.symm⟩
    have hEqB : (Q.filter fun q => B.Adj q y) = Q.filter (B.Adj y) := by
      ext q; simp only [mem_filter]; exact and_congr_right fun _ => ⟨SimpleGraph.Adj.symm, SimpleGraph.Adj.symm⟩
    rw [hEqB, hEqR, hQ] at h1; dsimp only [bdeg]; omega
  have hRow_split : ∀ y : V, (Rows.filter (R.Adj y)).card = rdeg y + (Q.filter (R.Adj y)).card := fun y => by
    rw [← hPQ_eq, filter_union, card_union_of_disjoint (hPQ.mono (filter_subset _ _) (filter_subset _ _))]
  -- Total red edges between `Q` and `A` is `<= 4`, hence total red omissions on `P × A` is `<= 4`!
  have hQA_le4 : ∑ a ∈ A, (Q.filter (R.Adj a)).card ≤ 4 := by
    have hswap : ∑ a ∈ A, (Q.filter (R.Adj a)).card = ∑ q ∈ Q, (A.filter (R.Adj q)).card := by
      have h1 := crossEdges_eq_sum_degIn R A Q
      have h2 := crossEdges_eq_sum_degIn R Q A
      rw [crossEdges_comm] at h1
      change ∑ a ∈ A, degIn R Q a = ∑ q ∈ Q, degIn R A q
      omega
    rw [hswap]
    calc ∑ q ∈ Q, (A.filter (R.Adj q)).card ≤ ∑ _q ∈ Q, 1 := sum_le_sum fun q hq => hQ1 q hq
      _ = 4 := by rw [sum_const, hQ, smul_eq_mul, mul_one]
  have hA_in : ∀ a ∈ A, 5 ≤ rdeg a + (Q.filter (R.Adj a)).card := fun a ha => by
    rw [← hRow_split a]; rw [hAdef] at ha; exact (mem_filter.mp ha).2
  have hrmiss_le_Q : ∀ a ∈ A, rmiss a ≤ (Q.filter (R.Adj a)).card := fun a ha => by
    have := hA_in a ha; have := hrmiss_add a; omega
  have hPA_sum_le4 : ∑ a ∈ A, rmiss a ≤ 4 :=
    (sum_le_sum hrmiss_le_Q).trans hQA_le4
  have hPA_om_eq : ((P ×ˢ A).filter fun e => ¬ R.Adj e.1 e.2).card = ∑ a ∈ A, rmiss a := by
    have hbij : ((P ×ˢ A).filter fun e => ¬ R.Adj e.1 e.2).card =
        (A.biUnion fun a => (P.filter fun p => ¬ R.Adj p a).image (fun p => (p, a))).card := by
      congr 1; ext ⟨p, a⟩; simp only [mem_filter, mem_product, mem_biUnion, mem_image]
      constructor
      · rintro ⟨⟨hp, ha⟩, hnR⟩; exact ⟨a, ha, p, ⟨hp, hnR⟩, rfl⟩
      · rintro ⟨a', ha', p', ⟨hp', hnR⟩, hEq⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq; exact ⟨⟨hp', ha'⟩, hnR⟩
    rw [hbij, card_biUnion]
    · exact sum_congr rfl fun a _ => card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).1
    · intro a1 _ a2 _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro e h1 h2
      obtain ⟨_, _, rfl⟩ := mem_image.mp h1; obtain ⟨_, _, hEq⟩ := mem_image.mp h2
      exact hne (Prod.mk.inj hEq).2.symm
  -- Define `H`, `Y`, `W_bad`:
  set H := L.filter fun y => 2 ≤ rdeg y ∧ 2 ≤ bdeg y
  set Y := (L \ A).filter fun y => rdeg y ≤ 1
  set Wbad := L \ (H ∪ Y)
  have hH_sub : H ⊆ L := filter_subset _ _
  have hY_sub : Y ⊆ L := (filter_subset _ _).trans sdiff_subset
  have hW_sub : Wbad ⊆ L := sdiff_subset
  have hHY_disj : Disjoint H Y := by
    rw [Finset.disjoint_left]; intro y hyH hyY
    have h1 := (mem_filter.mp hyH).2.1; have h2 := (mem_filter.mp hyY).2; omega
  have hHW_disj : Disjoint H Wbad :=
    Finset.disjoint_left.mpr fun y hyH hyW => (mem_sdiff.mp hyW).2 (mem_union_left _ hyH)
  have hYW_disj : Disjoint Y Wbad :=
    Finset.disjoint_left.mpr fun y hyY hyW => (mem_sdiff.mp hyW).2 (mem_union_right _ hyY)
  have hYA_disj : Disjoint Y A :=
    Finset.disjoint_left.mpr fun y hyY hyA => (mem_sdiff.mp (mem_filter.mp hyY).1).2 hyA
  have hHYW_eq : H ∪ Y ∪ Wbad = L := union_sdiff_of_subset (union_subset hH_sub hY_sub)
  have hHYW_card : H.card + Y.card + Wbad.card = 11 := by
    rw [← card_union_of_disjoint hHY_disj, ← card_union_of_disjoint (disjoint_union_left.mpr ⟨hHW_disj, hYW_disj⟩),
        hHYW_eq, hLcard]
  -- Every `w ∈ Wbad` lies in `A` AND has `(Q.filter (R.Adj w)).card >= 3`!
  have hW_in_A : ∀ w ∈ Wbad, w ∈ A ∧ 3 ≤ (Q.filter (R.Adj w)).card := by
    intro w hw
    obtain ⟨hwL, hwn⟩ := mem_sdiff.mp hw
    have hwnH : w ∉ H := fun h => hwn (mem_union_left _ h)
    have hwnY : w ∉ Y := fun h => hwn (mem_union_right _ h)
    by_cases hwA : w ∈ A
    · refine ⟨hwA, ?_⟩
      by_contra hlt; push Not at hlt
      have hb2 : 2 ≤ bdeg w := by have := hQdeg_add w hwL; omega
      have hr2 : 2 ≤ rdeg w := by have := hA_in w hwA; omega
      exact hwnH (mem_filter.mpr ⟨hwL, hr2, hb2⟩)
    · exfalso
      have hle4 : rdeg w + (Q.filter (R.Adj w)).card ≤ 4 := by
        rw [← hRow_split w]
        by_contra h5; push Not at h5
        exact hwA (hAdef.symm ▸ mem_filter.mpr ⟨hwL, h5⟩)
      by_cases hr1 : rdeg w ≤ 1
      · exact hwnY (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hwL, hwA⟩, hr1⟩)
      · have hb2 : 2 ≤ bdeg w := by have := hQdeg_add w hwL; omega
        exact hwnH (mem_filter.mpr ⟨hwL, by omega, hb2⟩)
  -- Hence `Wbad.card <= 1`!
  have hW_le1 : Wbad.card ≤ 1 := by
    by_contra h2
    obtain ⟨w1, w2, hw1, hw2, hw12⟩ := extract_two (by omega : 2 ≤ Wbad.card)
    have h1 := hW_in_A w1 hw1; have h2' := hW_in_A w2 hw2
    have hsub : ({w1, w2} : Finset V) ⊆ A := insert_subset h1.1 (singleton_subset_iff.mpr h2'.1)
    have hle := sum_le_sum_of_subset (f := fun a => (Q.filter (R.Adj a)).card) hsub
    rw [sum_pair hw12] at hle; omega
  -- `A \ Wbad ⊆ H`, so `5 <= H.card`!
  have hAW_sub_H : A \ Wbad ⊆ H := by
    intro a ha; obtain ⟨haA, hnaW⟩ := mem_sdiff.mp ha
    have haL := hAsub haA
    have haHY : a ∈ H ∪ Y := by
      by_contra hn; exact hnaW (mem_sdiff.mpr ⟨haL, hn⟩)
    rcases mem_union.mp haHY with hH | hY
    · exact hH
    · exact (Finset.disjoint_left.mp hYA_disj hY haA).elim
  have hH_ge5 : 5 ≤ H.card := by
    have h1 : (A \ Wbad).card ≤ H.card := card_le_card hAW_sub_H
    have hsd := card_inter_add_card_sdiff A Wbad
    have hi : (A ∩ Wbad).card ≤ 1 := (card_le_card inter_subset_right).trans hW_le1
    omega
  -- Every `p ∈ P` sees `>= 2` labels of `H` in red!
  have hPdegR : ∀ p ∈ P, 2 ≤ (H.filter (R.Adj p)).card := by
    intro p hp
    by_cases hW0 : Wbad.card = 0
    · have hA_sub_H : A ⊆ H := fun a ha => hAW_sub_H (mem_sdiff.mpr ⟨ha, fun hw => by rw [card_eq_zero.mp hW0] at hw; exact notMem_empty _ hw⟩)
      have hmissA : (A.filter fun a => ¬ R.Adj p a).card ≤ 4 := by
        have hsub : (A.filter fun a => ¬ R.Adj p a).image (fun a => (p, a)) ⊆ (P ×ˢ A).filter fun e => ¬ R.Adj e.1 e.2 := by
          intro e he; obtain ⟨a, ha, rfl⟩ := mem_image.mp he
          exact mem_filter.mpr ⟨mem_product.mpr ⟨hp, (mem_filter.mp ha).1⟩, (mem_filter.mp ha).2⟩
        have hle := card_le_card hsub
        rw [card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2), hPA_om_eq] at hle; omega
      have hpart := Finset.card_filter_add_card_filter_not (s := A) (p := R.Adj p)
      have hleH : (A.filter (R.Adj p)).card ≤ (H.filter (R.Adj p)).card :=
        card_le_card fun a ha => mem_filter.mpr ⟨hA_sub_H (mem_filter.mp ha).1, (mem_filter.mp ha).2⟩
      omega
    · obtain ⟨w0, hw0Eq⟩ := card_eq_one.mp (by omega : Wbad.card = 1)
      have hw0W : w0 ∈ Wbad := hw0Eq.symm ▸ mem_singleton_self _
      have hw0A := hW_in_A w0 hw0W
      have hsum_er : ∑ a ∈ A.erase w0, rmiss a ≤ 1 := by
        have h1 : ∑ a ∈ A.erase w0, (Q.filter (R.Adj a)).card + (Q.filter (R.Adj w0)).card =
            ∑ a ∈ A, (Q.filter (R.Adj a)).card := sum_erase_add A _ hw0A.1
        have h2 : ∑ a ∈ A.erase w0, rmiss a ≤ ∑ a ∈ A.erase w0, (Q.filter (R.Adj a)).card :=
          sum_le_sum fun a ha => hrmiss_le_Q a (erase_subset _ _ ha)
        omega
      have hAer_sub : A.erase w0 ⊆ H := fun a ha =>
        hAW_sub_H (mem_sdiff.mpr ⟨erase_subset _ _ ha, fun hw => (mem_erase.mp ha).1 (mem_singleton.mp (hw0Eq ▸ hw))⟩)
      have hmissA : ((A.erase w0).filter fun a => ¬ R.Adj p a).card ≤ 1 := by
        have hle : ((A.erase w0).filter fun a => ¬ R.Adj p a).card ≤ ∑ a ∈ A.erase w0, rmiss a := by
          calc ((A.erase w0).filter fun a => ¬ R.Adj p a).card
              = ∑ _a ∈ (A.erase w0).filter (fun a => ¬ R.Adj p a), 1 := by simp
            _ ≤ ∑ a ∈ (A.erase w0).filter (fun a => ¬ R.Adj p a), rmiss a :=
                sum_le_sum fun a ha => card_pos.mpr ⟨p, mem_filter.mpr ⟨hp, (mem_filter.mp ha).2⟩⟩
            _ ≤ ∑ a ∈ A.erase w0, rmiss a := sum_le_sum_of_subset (filter_subset _ _)
        omega
      have hpart := Finset.card_filter_add_card_filter_not (s := A.erase w0) (p := R.Adj p)
      rw [card_erase_of_mem hw0A.1] at hpart
      have hleH : ((A.erase w0).filter (R.Adj p)).card ≤ (H.filter (R.Adj p)).card :=
        card_le_card fun a ha => mem_filter.mpr ⟨hAer_sub (mem_filter.mp ha).1, (mem_filter.mp ha).2⟩
      omega
  -- Check the special label-star case first: `A.card = 6 ∧ ∃ w ∈ A, rmiss w = 4 ∧ H = A.erase w`!
  by_cases hspec : A.card = 6 ∧ ∃ w ∈ A, rmiss w = 4 ∧ H = A.erase w
  · obtain ⟨hA6eq, w, hwA, hrmw, hHeq⟩ := hspec
    have hH5 : H.card = 5 := by rw [hHeq, card_erase_of_mem hwA, hA6eq]
    have hrm_other0 : ∀ h ∈ H, rmiss h = 0 := by
      intro h hh
      have hhA : h ∈ A := erase_subset _ _ (hHeq ▸ hh)
      have hhw : h ≠ w := (mem_erase.mp (hHeq ▸ hh)).1
      have hpair := sum_le_sum_of_subset (f := rmiss) (insert_subset hwA (singleton_subset_iff.mpr hhA))
      rw [sum_pair hhw.symm] at hpair; omega
    have hH_P : ∀ h ∈ H, ∀ p ∈ P, R.Adj p h := fun h hh p hp => by
      by_contra hnR
      have : 1 ≤ rmiss h := card_pos.mpr ⟨p, mem_filter.mpr ⟨hp, hnR⟩⟩
      have := hrm_other0 h hh; omega
    have hw_Q4 : (Q.filter (R.Adj w)).card = 4 := by
      have h1 := hrmiss_le_Q w hwA
      have h2 : (Q.filter (R.Adj w)).card ≤ 4 := (card_le_card (filter_subset _ _)).trans (by omega)
      omega
    have hw_Q : ∀ q ∈ Q, R.Adj q w := fun q hq => by
      have hEq : Q.filter (R.Adj w) = Q := eq_of_subset_of_card_le (filter_subset _ _) (by omega)
      exact (mem_filter.mp (hEq.symm ▸ hq)).2.symm
    have hH_Q : ∀ h ∈ H, ∀ q ∈ Q, B.Adj q h := fun h hh q hq => by
      have hhA : h ∈ A := erase_subset _ _ (hHeq ▸ hh)
      have hhw : h ≠ w := (mem_erase.mp (hHeq ▸ hh)).1
      have hQ0 : (Q.filter (R.Adj h)).card = 0 := by
        have hpair := sum_le_sum_of_subset (f := fun a => (Q.filter (R.Adj a)).card)
          (insert_subset hwA (singleton_subset_iff.mpr hhA))
        rw [sum_pair hhw.symm] at hpair; omega
      have hnR : ¬ R.Adj q h := fun hR => by
        have : 1 ≤ (Q.filter (R.Adj h)).card := card_pos.mpr ⟨q, mem_filter.mpr ⟨hq, hR.symm⟩⟩; omega
      exact (hRL_cov q (sdiff_subset hq) h (hH_sub hh)).resolve_left hnR
    have hw_P : 4 ≤ (P.filter (B.Adj w)).card := by
      have hsub : P.filter (fun p => ¬ R.Adj p w) ⊆ P.filter (B.Adj w) := fun p hp => by
        obtain ⟨hpP, hnR⟩ := mem_filter.mp hp
        exact mem_filter.mpr ⟨hpP, ((hRL_cov p (hPsub hpP) w (hAsub hwA)).resolve_left hnR).symm⟩
      have := card_le_card hsub; change rmiss w ≤ _ at this; omega
    have hY_P : ∀ y ∈ Y, 4 ≤ (P.filter (B.Adj y)).card := fun y hy => by
      have hsub : P.filter (fun p => ¬ R.Adj p y) ⊆ P.filter (B.Adj y) := fun p hp => by
        obtain ⟨hpP, hnR⟩ := mem_filter.mp hp
        exact mem_filter.mpr ⟨hpP, ((hRL_cov p (hPsub hpP) y (hY_sub hy)).resolve_left hnR).symm⟩
      have h1 := card_le_card hsub; have h2 := hrmiss_add y; have h3 := (mem_filter.mp hy).2
      change rmiss y ≤ _ at h1; omega
    have hwW : w ∈ Wbad := by
      refine mem_sdiff.mpr ⟨hAsub hwA, fun hm => ?_⟩
      rcases mem_union.mp hm with hh | hy
      · rw [hHeq] at hh; exact (mem_erase.mp hh).1 rfl
      · exact Finset.disjoint_left.mp hYA_disj hy hwA
    have hWeq : Wbad = {w} := eq_of_subset_of_card_le (by
      intro x hx; rw [mem_singleton]; by_contra hne
      have : 2 ≤ Wbad.card := by
        have hsub : ({w, x} : Finset V) ⊆ Wbad := insert_subset hwW (singleton_subset_iff.mpr hx)
        have := card_le_card hsub; rw [card_pair (Ne.symm hne)] at this; exact this
      omega) (by rw [card_singleton]; exact card_pos.mpr ⟨w, hwW⟩)
    have hY5 : Y.card = 5 := by rw [hWeq, card_singleton] at hHYW_card; omega
    have hpart : insert w (H ∪ Y) = L1 ∪ L2 := by
      have h1 : insert w (H ∪ Y) = (H ∪ Y) ∪ {w} := by rw [union_comm (H ∪ Y) {w}, singleton_union]
      rw [h1, ← hWeq, hHYW_eq]
    exact ordinary_special_label_star hP hQ hH5 hY5 hL1 hL2 hL12 hPQ hPL_disj hQL_disj hHY_disj
      (by rw [hHeq]; exact notMem_erase _ _) (fun h => Finset.disjoint_left.mp hYA_disj h hwA)
      hpart (fun q hq y hy => hRL_cov q (sdiff_subset hq) y hy) hT.2.2.2.2.2
      hH_P hH_Q hw_Q hw_P hY_P hnoR hnoB
  -- Now NOT in the special label-star case!
  -- Define the unique possible exceptional row-star predicate:
  let ExcPair (u v : V) : Prop :=
    A.card = 6 ∧ ∃ p0 ∈ P, (A.filter fun a => ¬ R.Adj p0 a).card = 4 ∧ A.filter (R.Adj p0) = {u, v}
  -- **Main Ten-Path Claim:** for any `u ≠ v ∈ H`, either `ExcPair u v`, OR there is a red 10-path
  -- from `u` to `v` inside `P × (H ∪ A)`!
  have hten_path : ∀ u (hu : u ∈ H) v (hv : v ∈ H), u ≠ v → ¬ ExcPair u v →
      HasBipPath (fun (p : P) (a : ↥(H ∪ A)) => R.Adj p.1 a.1) 5
        ⟨u, mem_union_left _ hu⟩ ⟨v, mem_union_left _ hv⟩ := by
    intro u hu v hv huv hnExc
    -- Lift any `HasBipPath` on a subset `S ⊆ H ∪ A` containing `u, v` to `H ∪ A`:
    have lift_path : ∀ (S : Finset V) (hSsub : S ⊆ H ∪ A) (huS : u ∈ S) (hvS : v ∈ S),
        HasBipPath (fun (p : P) (a : S) => R.Adj p.1 a.1) 5 ⟨u, huS⟩ ⟨v, hvS⟩ →
        HasBipPath (fun (p : P) (a : ↥(H ∪ A)) => R.Adj p.1 a.1) 5 ⟨u, mem_union_left _ hu⟩ ⟨v, mem_union_left _ hv⟩ := by
      rintro S hSsub huS hvS ⟨xs, ys, hxs, hys, hy0, hy5, hadj⟩
      refine ⟨xs, fun i => ⟨(ys i).1, hSsub (ys i).2⟩, hxs,
        fun a b h => hys (Subtype.ext (Subtype.mk.inj h)),
        Subtype.ext (show (ys ⟨0, by decide⟩).1 = u from congrArg Subtype.val hy0),
        Subtype.ext (show (ys ⟨5, by decide⟩).1 = v from congrArg Subtype.val hy5), hadj⟩
    have hdu : 2 ≤ (P.filter (R.Adj u)).card := (mem_filter.mp hu).2.1
    have hdv : 2 ≤ (P.filter (R.Adj v)).card := (mem_filter.mp hv).2.1
    by_cases huA : u ∈ A <;> by_cases hvA : v ∈ A
    · -- Case TP-1: both `u, v ∈ A`!
      by_cases hA6eq : A.card = 6
      · -- `|A| = 6`:
        by_cases hlbl4 : ∃ w ∈ A, rmiss w = 4
        · obtain ⟨w, hwA, hrmw⟩ := hlbl4
          have hrm_other0 : ∀ a ∈ A.erase w, rmiss a = 0 := by
            intro a ha
            have hpair := sum_le_sum_of_subset (f := rmiss) (insert_subset hwA (singleton_subset_iff.mpr (erase_subset _ _ ha)))
            rw [sum_pair (mem_erase.mp ha).1.symm] at hpair; omega
          have hfull5 : ∀ a ∈ A.erase w, ∀ p ∈ P, R.Adj p a := fun a ha p hp => by
            by_contra hnR
            have : 1 ≤ rmiss a := card_pos.mpr ⟨p, mem_filter.mpr ⟨hp, hnR⟩⟩
            have := hrm_other0 a ha; omega
          have huw : u ≠ w := fun h => by have := hrmiss_add w; dsimp only [rdeg] at this; rw [h] at hdu; omega
          have hvw : v ≠ w := fun h => by have := hrmiss_add w; dsimp only [rdeg] at this; rw [h] at hdv; omega
          -- Since NOT `hspec`, `H ≠ A.erase w`! Since `A.erase w ⊆ H`, there exists `h' ∈ H \ (A.erase w)` (and `h' ≠ w`)!
          have hAer_sub_H : A.erase w ⊆ H := fun a ha => by
            have hrm0 := hrm_other0 a ha
            have hw_Q4 : (Q.filter (R.Adj w)).card = 4 := by
              have h1 := hrmiss_le_Q w hwA
              have h2 : (Q.filter (R.Adj w)).card ≤ 4 := (card_le_card (filter_subset _ _)).trans (by omega)
              omega
            have hQ0 : (Q.filter (R.Adj a)).card = 0 := by
              have hpair := sum_le_sum_of_subset (f := fun x => (Q.filter (R.Adj x)).card)
                (insert_subset hwA (singleton_subset_iff.mpr (erase_subset _ _ ha)))
              rw [sum_pair (mem_erase.mp ha).1.symm] at hpair; omega
            have haL := hAsub (erase_subset _ _ ha)
            have hr5 : rdeg a = 5 := by have := hrmiss_add a; omega
            have hb4 : bdeg a = 4 := by have := hQdeg_add a haL; omega
            exact mem_filter.mpr ⟨haL, by omega, by omega⟩
          have hex_h' : ∃ h' ∈ H, h' ∉ A.erase w := by
            by_contra hall; push Not at hall
            exact hspec ⟨hA6eq, w, hwA, hrmw, eq_of_subset_of_card_le (fun x hx => hall x hx)
              (card_le_card hAer_sub_H)⟩
          obtain ⟨h', hh'H, hh'n⟩ := hex_h'
          have hdh' : 2 ≤ (P.filter (R.Adj h')).card := (mem_filter.mp hh'H).2.1
          obtain ⟨p1, p2, hp1M, hp2M, hp12⟩ := extract_two hdh'
          have hp1P := (mem_filter.mp hp1M).1; have hp2P := (mem_filter.mp hp2M).1
          have hRp1 := (mem_filter.mp hp1M).2.symm; have hRp2 := (mem_filter.mp hp2M).2.symm
          let P3 := (P.erase p1).erase p2
          have hP3 : P3.card = 3 := by rw [card_erase_of_mem (mem_erase.mpr ⟨hp12.symm, hp2P⟩), card_erase_of_mem hp1P, hP]
          obtain ⟨p3, p4, p5, hp3, hp4, hp5, h34, h35, h45⟩ := extract_three (by omega : 3 ≤ P3.card)
          have hmP3 : ∀ q ∈ P3, q ∈ P ∧ q ≠ p1 ∧ q ≠ p2 := fun q hq =>
            ⟨erase_subset _ _ (erase_subset _ _ hq), (mem_erase.mp (erase_subset _ _ hq)).1, (mem_erase.mp hq).1⟩
          have h3 := hmP3 p3 hp3; have h4 := hmP3 p4 hp4; have h5 := hmP3 p5 hp5
          let A3 := ((A.erase w).erase u).erase v
          have hA3 : A3.card = 3 := by
            rw [card_erase_of_mem (mem_erase.mpr ⟨huv.symm, mem_erase.mpr ⟨hvw, hvA⟩⟩),
                card_erase_of_mem (mem_erase.mpr ⟨huw, huA⟩), card_erase_of_mem hwA, hA6eq]
          obtain ⟨c1, c2, c3, hc1, hc2, hc3, hc12, hc13, hc23⟩ := extract_three (by omega : 3 ≤ A3.card)
          have hmA3 : ∀ c ∈ A3, c ∈ A.erase w ∧ c ≠ u ∧ c ≠ v := fun c hc =>
            ⟨erase_subset _ _ (erase_subset _ _ hc), (mem_erase.mp (erase_subset _ _ hc)).1, (mem_erase.mp hc).1⟩
          have ha1 := hmA3 c1 hc1; have ha2 := hmA3 c2 hc2; have ha3 := hmA3 c3 hc3
          have hh'u : h' ≠ u := fun h => hh'n (h ▸ mem_erase.mpr ⟨huw, huA⟩)
          have hh'v : h' ≠ v := fun h => hh'n (h ▸ mem_erase.mpr ⟨hvw, hvA⟩)
          have hh'c1 : h' ≠ c1 := fun h => hh'n (h ▸ ha1.1)
          have hh'c2 : h' ≠ c2 := fun h => hh'n (h ▸ ha2.1)
          have hh'c3 : h' ≠ c3 := fun h => hh'n (h ▸ ha3.1)
          refine ⟨denseVec5 ⟨p1, hp1P⟩ ⟨p2, hp2P⟩ ⟨p3, h3.1⟩ ⟨p4, h4.1⟩ ⟨p5, h5.1⟩,
            denseVec6 ⟨u, mem_union_left _ hu⟩ ⟨h', mem_union_left _ hh'H⟩
              ⟨c1, mem_union_right _ (erase_subset _ _ ha1.1)⟩ ⟨c2, mem_union_right _ (erase_subset _ _ ha2.1)⟩
              ⟨c3, mem_union_right _ (erase_subset _ _ ha3.1)⟩ ⟨v, mem_union_left _ hv⟩, ?_, ?_, rfl, rfl, ?_⟩
          · exact dense_inj5
              (fun h => hp12 (congrArg Subtype.val h)) (fun h => h3.2.1 (congrArg Subtype.val h).symm)
              (fun h => h4.2.1 (congrArg Subtype.val h).symm) (fun h => h5.2.1 (congrArg Subtype.val h).symm)
              (fun h => h3.2.2 (congrArg Subtype.val h).symm) (fun h => h4.2.2 (congrArg Subtype.val h).symm)
              (fun h => h5.2.2 (congrArg Subtype.val h).symm) (fun h => h34 (congrArg Subtype.val h))
              (fun h => h35 (congrArg Subtype.val h)) (fun h => h45 (congrArg Subtype.val h))
          · exact dense_inj6
              (fun h => hh'u (congrArg Subtype.val h).symm) (fun h => ha1.2.1 (congrArg Subtype.val h).symm)
              (fun h => ha2.2.1 (congrArg Subtype.val h).symm) (fun h => ha3.2.1 (congrArg Subtype.val h).symm)
              (fun h => huv (congrArg Subtype.val h))
              (fun h => hh'c1 (congrArg Subtype.val h)) (fun h => hh'c2 (congrArg Subtype.val h))
              (fun h => hh'c3 (congrArg Subtype.val h)) (fun h => hh'v (congrArg Subtype.val h))
              (fun h => hc12 (congrArg Subtype.val h)) (fun h => hc13 (congrArg Subtype.val h))
              (fun h => ha1.2.2 (congrArg Subtype.val h)) (fun h => hc23 (congrArg Subtype.val h))
              (fun h => ha2.2.2 (congrArg Subtype.val h)) (fun h => ha3.2.2 (congrArg Subtype.val h))
          · intro i; fin_cases i <;> simp only [denseVec5, denseVec6]
            · exact ⟨hfull5 u (mem_erase.mpr ⟨huw, huA⟩) p1 hp1P, hRp1⟩
            · exact ⟨hRp2, hfull5 c1 ha1.1 p2 hp2P⟩
            · exact ⟨hfull5 c1 ha1.1 p3 h3.1, hfull5 c2 ha2.1 p3 h3.1⟩
            · exact ⟨hfull5 c2 ha2.1 p4 h4.1, hfull5 c3 ha3.1 p4 h4.1⟩
            · exact ⟨hfull5 c3 ha3.1 p5 h5.1, hfull5 v (mem_erase.mpr ⟨hvw, hvA⟩) p5 h5.1⟩
        · -- `|A| = 6`, no label misses 4 rows, and not `ExcPair u v` -> `ten_path_of_le4_omissions` on `A`!
          push Not at hlbl4
          have hno_lbl4 : ∀ s ∈ A, (P.filter fun p => ¬ R.Adj p s).card ≤ 3 := fun s hs => by
            have hle4 : rmiss s ≤ 4 := by
              have := sum_le_sum_of_subset (f := rmiss) (singleton_subset_iff.mpr hs)
              rw [sum_singleton] at this; omega
            have hne4 := hlbl4 s hs; change rmiss s ≤ 3; omega
          exact lift_path A subset_union_right huA hvA
            (ten_path_of_le4_omissions hP hA6eq (by rw [hPA_om_eq]; exact hPA_sum_le4) hno_lbl4
              huA hvA huv (fun h => hnExc ⟨hA6eq, h⟩))
      · -- `7 <= A.card`: pick a 6-subset `S ⊆ A` containing `{u, v}` with no 4-star at a label or row!
        have hA7 : 7 ≤ A.card := by omega
        have hex_S : ∃ S ⊆ A, S.card = 6 ∧ u ∈ S ∧ v ∈ S ∧
            (∀ s ∈ S, (P.filter fun p => ¬ R.Adj p s).card ≤ 3) ∧
            (∀ p0 ∈ P, (S.filter fun s => ¬ R.Adj p0 s).card ≤ 3) := by
          by_cases hlbl4 : ∃ w ∈ A, rmiss w = 4
          · obtain ⟨w, hwA, hrmw⟩ := hlbl4
            have huw : u ≠ w := fun h => by have := hrmiss_add w; dsimp only [rdeg] at this; rw [h] at hdu; omega
            have hvw : v ≠ w := fun h => by have := hrmiss_add w; dsimp only [rdeg] at this; rw [h] at hdv; omega
            obtain ⟨T, hTsub, hTcard⟩ := exists_subset_card_eq (show 4 ≤ (((A.erase w).erase u).erase v).card by
              rw [card_erase_of_mem (mem_erase.mpr ⟨huv.symm, mem_erase.mpr ⟨hvw, hvA⟩⟩),
                  card_erase_of_mem (mem_erase.mpr ⟨huw, huA⟩), card_erase_of_mem hwA]; omega)
            let S := insert u (insert v T)
            have hSsub : S ⊆ A.erase w := insert_subset (mem_erase.mpr ⟨huw, huA⟩)
              (insert_subset (mem_erase.mpr ⟨hvw, hvA⟩) (hTsub.trans ((erase_subset _ _).trans (erase_subset _ _))))
            have hScard : S.card = 6 := by
              rw [card_insert_of_notMem (by intro hm; rcases mem_insert.mp hm with h | h; exact huv h; exact (mem_erase.mp (erase_subset _ _ (hTsub h))).1 rfl),
                  card_insert_of_notMem (fun h => (mem_erase.mp (hTsub h)).1 rfl), hTcard]
            have hrm0 : ∀ s ∈ S, rmiss s = 0 := fun s hs => by
              have hpair := sum_le_sum_of_subset (f := rmiss) (insert_subset hwA (singleton_subset_iff.mpr (erase_subset _ _ (hSsub hs))))
              rw [sum_pair (mem_erase.mp (hSsub hs)).1.symm] at hpair; omega
            refine ⟨S, hSsub.trans (erase_subset _ _), hScard, mem_insert_self _ _, mem_insert_of_mem (mem_insert_self _ _),
              fun s hs => by change rmiss s ≤ 3; rw [hrm0 s hs]; omega,
              fun p0 hp0 => by
                have : S.filter (fun s => ¬ R.Adj p0 s) = ∅ := by
                  rw [filter_eq_empty_iff]; intro s hs hnR
                  have : 1 ≤ rmiss s := card_pos.mpr ⟨p0, mem_filter.mpr ⟨hp0, hnR⟩⟩
                  have := hrm0 s hs; omega
                rw [this]; simp⟩
          · push Not at hlbl4
            have hno_lbl4 : ∀ s ∈ A, rmiss s ≤ 3 := fun s hs => by
              have hle4 : rmiss s ≤ 4 := by
                have := sum_le_sum_of_subset (f := rmiss) (singleton_subset_iff.mpr hs)
                rw [sum_singleton] at this; omega
              have := hlbl4 s hs; omega
            by_cases hrow4 : ∃ p0 ∈ P, (A.filter fun a => ¬ R.Adj p0 a).card = 4
            · obtain ⟨p0, hp0, hm4⟩ := hrow4
              -- Drop one non-neighbour `a_bad ∈ A \ {u, v}` of `p0`? Even better: since `|A| >= 7` and `p0` has 4 misses,
              -- `p0` has `>= 3` red neighbours in `A`! Pick a neighbour `c0 ∈ (A.filter (R.Adj p0)) \ {u, v}`!
              have hdeg3 : 3 ≤ (A.filter (R.Adj p0)).card := by
                have hp := Finset.card_filter_add_card_filter_not (s := A) (p := R.Adj p0); omega
              have hle_c0 : 1 ≤ (((A.filter (R.Adj p0)).erase u).erase v).card := by
                have h1 := card_erase_le (s := A.filter (R.Adj p0)) (a := u)
                have h2 : ((A.filter (R.Adj p0)).erase u).card ≥ 2 := by
                  by_cases hm : u ∈ A.filter (R.Adj p0); rw [card_erase_of_mem hm]; omega; rw [erase_eq_of_notMem hm]; omega
                by_cases hm : v ∈ (A.filter (R.Adj p0)).erase u; rw [card_erase_of_mem hm]; omega; rw [erase_eq_of_notMem hm]; omega
              obtain ⟨c0, hc0M⟩ := card_pos.mp hle_c0
              have hc0A : c0 ∈ A := (mem_filter.mp (erase_subset _ _ (erase_subset _ _ hc0M))).1
              have hRc0 : R.Adj p0 c0 := (mem_filter.mp (erase_subset _ _ (erase_subset _ _ hc0M))).2
              have hc0u : c0 ≠ u := (mem_erase.mp (erase_subset _ _ hc0M)).1
              have hc0v : c0 ≠ v := (mem_erase.mp hc0M).1
              -- Now drop one miss `a_bad` of `p0` NOT in `{u, v}` (exists since 4 misses > 2)!
              have hle_bad : 1 ≤ (((A.filter fun a => ¬ R.Adj p0 a).erase u).erase v).card := by
                have h2 : ((A.filter fun a => ¬ R.Adj p0 a).erase u).card ≥ 3 := by
                  by_cases hm : u ∈ A.filter fun a => ¬ R.Adj p0 a; rw [card_erase_of_mem hm]; omega; rw [erase_eq_of_notMem hm]; omega
                by_cases hm : v ∈ (A.filter fun a => ¬ R.Adj p0 a).erase u; rw [card_erase_of_mem hm]; omega; rw [erase_eq_of_notMem hm]; omega
              obtain ⟨abad, habM⟩ := card_pos.mp hle_bad
              have habA : abad ∈ A := (mem_filter.mp (erase_subset _ _ (erase_subset _ _ habM))).1
              have hnab : ¬ R.Adj p0 abad := (mem_filter.mp (erase_subset _ _ (erase_subset _ _ habM))).2
              have habu : abad ≠ u := (mem_erase.mp (erase_subset _ _ habM)).1
              have habv : abad ≠ v := (mem_erase.mp habM).1
              obtain ⟨T, hTsub, hTcard⟩ := exists_subset_card_eq (show 4 ≤ (((A.erase abad).erase u).erase v).card by
                rw [card_erase_of_mem (mem_erase.mpr ⟨huv.symm, mem_erase.mpr ⟨habv.symm, hvA⟩⟩),
                    card_erase_of_mem (mem_erase.mpr ⟨habu.symm, huA⟩), card_erase_of_mem habA]; omega)
              let S := insert u (insert v T)
              have hSsub : S ⊆ A.erase abad := insert_subset (mem_erase.mpr ⟨habu.symm, huA⟩)
                (insert_subset (mem_erase.mpr ⟨habv.symm, hvA⟩) (hTsub.trans ((erase_subset _ _).trans (erase_subset _ _))))
              have hScard : S.card = 6 := by
                rw [card_insert_of_notMem (by intro hm; rcases mem_insert.mp hm with h | h; exact huv h; exact (mem_erase.mp (erase_subset _ _ (hTsub h))).1 rfl),
                    card_insert_of_notMem (fun h => (mem_erase.mp (hTsub h)).1 rfl), hTcard]
              refine ⟨S, hSsub.trans (erase_subset _ _), hScard, mem_insert_self _ _, mem_insert_of_mem (mem_insert_self _ _),
                fun s hs => hno_lbl4 s (erase_subset _ _ (hSsub hs)), fun p hp => ?_⟩
              -- `((P ×ˢ S).filter (¬ R)).card <= 3` since `(p0, abad)` is omitted!
              have hSom3 : ((P ×ˢ S).filter fun e => ¬ R.Adj e.1 e.2).card ≤ 3 := by
                have hsub : insert (p0, abad) ((P ×ˢ S).filter fun e => ¬ R.Adj e.1 e.2) ⊆
                    (P ×ˢ A).filter fun e => ¬ R.Adj e.1 e.2 := by
                  intro e he; rcases mem_insert.mp he with rfl | he'
                  · exact mem_filter.mpr ⟨mem_product.mpr ⟨hp0, habA⟩, hnab⟩
                  · obtain ⟨hm, hnR⟩ := mem_filter.mp he'
                    exact mem_filter.mpr ⟨mem_product.mpr ⟨(mem_product.mp hm).1, erase_subset _ _ (hSsub (mem_product.mp hm).2)⟩, hnR⟩
                have hnot : (p0, abad) ∉ (P ×ˢ S).filter fun e => ¬ R.Adj e.1 e.2 := fun hm =>
                  (mem_erase.mp (hSsub (mem_product.mp (mem_filter.mp hm).1).2)).1 rfl
                have hle := card_le_card hsub; rw [card_insert_of_notMem hnot, hPA_om_eq] at hle; omega
              have hsub : (S.filter fun s => ¬ R.Adj p s).image (fun s => (p, s)) ⊆
                  (P ×ˢ S).filter fun e => ¬ R.Adj e.1 e.2 := fun e he => by
                obtain ⟨s, hs, rfl⟩ := mem_image.mp he
                exact mem_filter.mpr ⟨mem_product.mpr ⟨hp, (mem_filter.mp hs).1⟩, (mem_filter.mp hs).2⟩
              have hle := (card_le_card hsub).trans hSom3
              rw [card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)] at hle; exact hle
            · push Not at hrow4
              obtain ⟨T, hTsub, hTcard⟩ := exists_subset_card_eq (show 4 ≤ ((A.erase u).erase v).card by
                rw [card_erase_of_mem (mem_erase.mpr ⟨huv.symm, hvA⟩), card_erase_of_mem huA]; omega)
              let S := insert u (insert v T)
              have hSsub : S ⊆ A := insert_subset huA (insert_subset hvA (hTsub.trans ((erase_subset _ _).trans (erase_subset _ _))))
              have hScard : S.card = 6 := by
                rw [card_insert_of_notMem (by intro hm; rcases mem_insert.mp hm with h | h; exact huv h; exact (mem_erase.mp (erase_subset _ _ (hTsub h))).1 rfl),
                    card_insert_of_notMem (fun h => (mem_erase.mp (hTsub h)).1 rfl), hTcard]
              refine ⟨S, hSsub, hScard, mem_insert_self _ _, mem_insert_of_mem (mem_insert_self _ _),
                fun s hs => hno_lbl4 s (hSsub hs), fun p hp => ?_⟩
              have hle4 : (A.filter fun a => ¬ R.Adj p a).card ≤ 4 := by
                have hsub : (A.filter fun a => ¬ R.Adj p a).image (fun a => (p, a)) ⊆
                    (P ×ˢ A).filter fun e => ¬ R.Adj e.1 e.2 := fun e he => by
                  obtain ⟨a, ha, rfl⟩ := mem_image.mp he
                  exact mem_filter.mpr ⟨mem_product.mpr ⟨hp, (mem_filter.mp ha).1⟩, (mem_filter.mp ha).2⟩
                have hle := card_le_card hsub
                rw [card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2), hPA_om_eq] at hle; omega
              have hne4 := hrow4 p hp
              exact (card_le_card fun s hs => mem_filter.mpr ⟨hSsub (mem_filter.mp hs).1, (mem_filter.mp hs).2⟩).trans (by omega)
        obtain ⟨S, hSsub, hScard, huS, hvS, hno_lbl4, hno_row4⟩ := hex_S
        have hSom : ((P ×ˢ S).filter fun e => ¬ R.Adj e.1 e.2).card ≤ 4 := by
          have hle := card_le_card (show (P ×ˢ S).filter (fun e => ¬ R.Adj e.1 e.2) ⊆
              (P ×ˢ A).filter (fun e => ¬ R.Adj e.1 e.2) from fun e he =>
            mem_filter.mpr ⟨mem_product.mpr ⟨(mem_product.mp (mem_filter.mp he).1).1, hSsub (mem_product.mp (mem_filter.mp he).1).2⟩,
              (mem_filter.mp he).2⟩)
          rw [hPA_om_eq] at hle; omega
        exact lift_path S (hSsub.trans subset_union_right) huS hvS
          (ten_path_of_le4_omissions hP hScard hSom hno_lbl4 huS hvS huv fun ⟨p0, hp0, hm4, _⟩ => by
            have := hno_row4 p0 hp0; omega)
    · -- Case TP-2a: `u ∈ A`, `v ∉ A`!
      have hAer_sum : ∑ a ∈ A.erase u, rmiss a ≤ 4 :=
        (sum_le_sum_of_subset (erase_subset u A)).trans hPA_sum_le4
      obtain ⟨M, hMsub, hMcard, hMsum, hMle2, hMsum3⟩ :=
        choose_four_least_omissions (by rw [card_erase_of_mem huA]; omega) rmiss hAer_sum
      have huM : u ∉ M := fun h => (mem_erase.mp (hMsub h)).1 rfl
      have hvM : v ∉ M := fun h => hvA (erase_subset _ _ (hMsub h))
      have hp := ten_path_from_four hP hMcard huv huM hvM hdu hdv hMsum hMle2 (fun h3 => by
        obtain ⟨hAer4, hle1⟩ := hMsum3 h3
        refine ⟨hle1, fun p hp => ?_⟩
        by_contra hnR
        have h1 : 1 ≤ rmiss u := card_pos.mpr ⟨p, mem_filter.mpr ⟨hp, hnR⟩⟩
        have hadd := sum_erase_add A rmiss huA; omega)
      exact lift_path (insert u (insert v M))
        (insert_subset (mem_union_left _ hu) (insert_subset (mem_union_left _ hv)
          ((hMsub.trans (erase_subset _ _)).trans subset_union_right)))
        (mem_insert_self _ _) (mem_insert_of_mem (mem_insert_self _ _)) hp
    · -- Case TP-2b: `u ∉ A`, `v ∈ A` (symmetric via `.symm`)!
      have hAer_sum : ∑ a ∈ A.erase v, rmiss a ≤ 4 :=
        (sum_le_sum_of_subset (erase_subset v A)).trans hPA_sum_le4
      obtain ⟨M, hMsub, hMcard, hMsum, hMle2, hMsum3⟩ :=
        choose_four_least_omissions (by rw [card_erase_of_mem hvA]; omega) rmiss hAer_sum
      have hvM : v ∉ M := fun h => (mem_erase.mp (hMsub h)).1 rfl
      have huM : u ∉ M := fun h => huA (erase_subset _ _ (hMsub h))
      have hp := (ten_path_from_four hP hMcard huv.symm hvM huM hdv hdu hMsum hMle2 (fun h3 => by
        obtain ⟨hAer4, hle1⟩ := hMsum3 h3
        refine ⟨hle1, fun p hp => ?_⟩
        by_contra hnR
        have h1 : 1 ≤ rmiss v := card_pos.mpr ⟨p, mem_filter.mpr ⟨hp, hnR⟩⟩
        have hadd := sum_erase_add A rmiss hvA; omega)).symm
      exact lift_path (insert v (insert u M))
        (insert_subset (mem_union_left _ hv) (insert_subset (mem_union_left _ hu)
          ((hMsub.trans (erase_subset _ _)).trans subset_union_right)))
        (mem_insert_of_mem (mem_insert_self _ _)) (mem_insert_self _ _) hp
    · -- Case TP-3: `u ∉ A`, `v ∉ A`!
      obtain ⟨M, hMsub, hMcard, hMsum, hMle1⟩ := choose_four_from_six_omissions hA6 rmiss hPA_sum_le4
      have huM : u ∉ M := fun h => huA (hMsub h)
      have hvM : v ∉ M := fun h => hvA (hMsub h)
      have hp := ten_path_from_four hP hMcard huv huM hvM hdu hdv (by change ∑ a ∈ M, rmiss a ≤ 3; omega)
        (fun a ha => (hMle1 a ha).trans (by omega)) (fun h3 => by change ∑ a ∈ M, rmiss a = 3 at h3; omega)
      exact lift_path (insert u (insert v M))
        (insert_subset (mem_union_left _ hu) (insert_subset (mem_union_left _ hv)
          (hMsub.trans subset_union_right)))
        (mem_insert_self _ _) (mem_insert_of_mem (mem_insert_self _ _)) hp
  -- **Transfer Q bound to ALL of H:** every `q ∈ Q` misses `<= 1` blue incidence on `H`!
  have hQmiss : ∀ q ∈ Q, (H.filter fun h => ¬ B.Adj q h).card ≤ 1 := by
    intro q hq; by_contra hgt1
    obtain ⟨u, v, huM, hvM, huv⟩ := extract_two (by omega : 2 ≤ (H.filter fun h => ¬ B.Adj q h).card)
    have huH := (mem_filter.mp huM).1; have hvH := (mem_filter.mp hvM).1
    have hRqu : R.Adj q u := (hRL_cov q (sdiff_subset hq) u (hH_sub huH)).resolve_right (mem_filter.mp huM).2
    have hRqv : R.Adj q v := (hRL_cov q (sdiff_subset hq) v (hH_sub hvH)).resolve_right (mem_filter.mp hvM).2
    have hnExc : ¬ ExcPair u v := by
      rintro ⟨_, p0, _, _, hEq⟩
      have huA : u ∈ A := (mem_filter.mp (hEq.symm ▸ mem_insert_self _ _)).1
      have hvA : v ∈ A := (mem_filter.mp (hEq.symm ▸ mem_insert_of_mem (mem_singleton_self _))).1
      have hsub : ({u, v} : Finset V) ⊆ A.filter (R.Adj q) :=
        insert_subset (mem_filter.mpr ⟨huA, hRqu⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨hvA, hRqv⟩))
      have hle := card_le_card hsub; rw [card_pair huv] at hle
      have := hQ1 q hq; omega
    have hpath := hten_path u huH v hvH huv hnExc
    exact hnoR (bipPath5_with_apex_c12 (mem_union_left _ huH) (mem_union_left _ hvH)
      (hPL_disj.mono_right (union_subset hH_sub hAsub))
      (Finset.disjoint_right.mp hPQ hq)
      (Finset.disjoint_left.mp (hQL_disj.mono_right (union_subset hH_sub hAsub)) hq)
      hpath hRqu hRqv)
  -- **Blue `H, Y` links have no two disjoint edges (form a star):**
  have hB_HY_no_disj : ∀ h1 ∈ H, ∀ h2 ∈ H, h1 ≠ h2 → ∀ y1 ∈ Y, ∀ y2 ∈ Y, y1 ≠ y2 →
      ¬ (B.Adj h1 y1 ∧ B.Adj h2 y2) := by
    intro h1 hh1 h2 hh2 hh12 y1 hy1 y2 hy2 hy12 ⟨hB1, hB2⟩
    refine blue_cross_no_two_disjoint hQ hH_ge5 (hQL_disj.mono_right hH_sub) hHY_disj
      (hQL_disj.mono_right hY_sub) hQmiss (fun h hh => (mem_filter.mp hh).2.2)
      (fun x1 hx1 x2 hx2 _ => by
        have hB4 : ∀ y ∈ Y, 4 ≤ (P.filter (B.Adj y)).card := fun y hy => by
          have hsub : P.filter (fun p => ¬ R.Adj p y) ⊆ P.filter (B.Adj y) := fun p hp =>
            mem_filter.mpr ⟨(mem_filter.mp hp).1, ((hRL_cov p (hPsub (mem_filter.mp hp).1) y (hY_sub hy)).resolve_left (mem_filter.mp hp).2).symm⟩
          have h1 := card_le_card hsub; have h2 := hrmiss_add y; have h3 := (mem_filter.mp hy).2
          change rmiss y ≤ _ at h1; omega
        have hinter : ((P.filter (B.Adj x1)) ∩ (P.filter (B.Adj x2))).Nonempty := by
          rw [← card_pos]
          have hcu := card_union_add_card_inter (P.filter (B.Adj x1)) (P.filter (B.Adj x2))
          have hun : ((P.filter (B.Adj x1)) ∪ (P.filter (B.Adj x2))).card ≤ 5 :=
            (card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))).trans (by omega)
          have := hB4 x1 hx1; have := hB4 x2 hx2; omega
        obtain ⟨p, hp⟩ := hinter
        have hpP := (mem_filter.mp (mem_inter.mp hp).1).1
        exact ⟨p, Finset.disjoint_left.mp hPQ hpP,
          Finset.disjoint_left.mp (hPL_disj.mono_right hH_sub) hpP,
          Finset.disjoint_left.mp (hPL_disj.mono_right hY_sub) hpP,
          (mem_filter.mp (mem_inter.mp hp).1).2.symm, (mem_filter.mp (mem_inter.mp hp).2).2.symm⟩)
      hnoB hh1 hh2 hh12 hy1 hy2 hy12 hB1 hB2
  -- Helper: finish contradiction whenever `8 <= H.card`, `2 <= (H ∩ L1).card`, `2 <= (H ∩ L2).card`!
  have hcontra_H8 : 8 ≤ H.card → 2 ≤ (H ∩ L1).card → 2 ≤ (H ∩ L2).card → False := by
    intro hH8 h1ge2 h2ge2
    have hH_split : H ∩ L1 ∪ H ∩ L2 = H := by
      ext x; simp only [mem_union, mem_inter]
      exact ⟨fun h => h.elim And.left And.left, fun hx => by
        rcases mem_union.mp (hH_sub hx) with h1 | h2; exact Or.inl ⟨hx, h1⟩; exact Or.inr ⟨hx, h2⟩⟩
    refine internal_bound_contra hRB hP hQ (hL12.mono inter_subset_right inter_subset_right)
      (hH_split.symm ▸ hH8) h1ge2 h2ge2 hPQ
      (hH_split.symm ▸ hPL_disj.mono_right hH_sub) (hH_split.symm ▸ hQL_disj.mono_right hH_sub)
      (fun p hp h hh => hRL_cov p (hPsub hp) h (hH_sub (hH_split ▸ hh)))
      (fun u hu v hv => hT.2.2.2.2.2 u (mem_inter.mp hu).2 v (mem_inter.mp hv).2)
      (fun u hu v hv => hnoR1 u (mem_inter.mp hu).2 v (mem_inter.mp hv).2)
      (fun u hu v hv => hnoR2 u (mem_inter.mp hu).2 v (mem_inter.mp hv).2)
      (fun u hu v hv => hnoB1 u (mem_inter.mp hu).2 v (mem_inter.mp hv).2)
      (fun u hu v hv => hnoB2 u (mem_inter.mp hu).2 v (mem_inter.mp hv).2)
      (hH_split.symm ▸ hQmiss)
      (fun h hh => (mem_filter.mp (hH_split ▸ hh)).2.2)
      (hH_split.symm ▸ hPdegR)
      (fun h hh => (mem_filter.mp (hH_split ▸ hh)).2.1)
      hnoR hnoB
  -- Helper: red `H, Y` degree bound: for `y ∈ Y`, if `u ≠ v ∈ H.filter (R.Adj y)` then `ExcPair u v`!
  have hR_HY_exc : ∀ y ∈ Y, ∀ u ∈ H, ∀ v ∈ H, u ≠ v → R.Adj y u → R.Adj y v → ExcPair u v := by
    intro y hy u hu v hv huv hRyu hRyv
    by_contra hnExc
    have hpath := hten_path u hu v hv huv hnExc
    have hy_not_HA : y ∉ H ∪ A := fun hm => by
      rcases mem_union.mp hm with hH | hA
      · exact Finset.disjoint_left.mp hHY_disj hH hy
      · exact Finset.disjoint_left.mp hYA_disj hy hA
    exact hnoR (bipPath5_with_apex_c12 (mem_union_left _ hu) (mem_union_left _ hv)
      (hPL_disj.mono_right (union_subset hH_sub hAsub))
      (Finset.disjoint_right.mp (hPL_disj.mono_right hY_sub) hy) hy_not_HA hpath hRyu hRyv)
  -- Split into the Exceptional Row-Star Case (`∃ p0 ∈ P, |A| = 6, 4 misses at p0`) vs Ordinary Case!
  by_cases hex_row4 : A.card = 6 ∧ ∃ p0 ∈ P, (A.filter fun a => ¬ R.Adj p0 a).card = 4
  · -- **Exceptional Row-Star Case (lines 1168-1179):**
    obtain ⟨hA6eq, p0, hp0, hm4⟩ := hex_row4
    -- First show `A ⊆ H` and `Wbad = ∅`: every miss of `p0` in `A` uses a distinct red `Q`-edge!
    have hA_sub_H : A ⊆ H := by
      intro a ha
      -- `a` has `<= 1` omission on `P` (at most at `p0`), so `rdeg a >= 4`!
      have hrm_le1 : rmiss a ≤ 1 := by
        by_contra h2
        have hp_ne : ∃ p' ∈ P, p' ≠ p0 ∧ ¬ R.Adj p' a := by
          by_contra hall; push Not at hall
          have hsub : P.filter (fun p => ¬ R.Adj p a) ⊆ {p0} := fun p hp =>
            mem_singleton.mpr (by by_contra hne; exact (mem_filter.mp hp).2 (hall p (mem_filter.mp hp).1 hne))
          have := (card_le_card hsub).trans (by simp : ({p0} : Finset V).card ≤ 1)
          change rmiss a ≤ 1 at this; omega
        obtain ⟨p', hp'P, hp'ne, hnR'⟩ := hp_ne
        have hsub : insert (p', a) ((A.filter fun x => ¬ R.Adj p0 x).image (fun x => (p0, x))) ⊆
            (P ×ˢ A).filter fun e => ¬ R.Adj e.1 e.2 := by
          intro e he; rcases mem_insert.mp he with rfl | he'
          · exact mem_filter.mpr ⟨mem_product.mpr ⟨hp'P, ha⟩, hnR'⟩
          · obtain ⟨x, hx, rfl⟩ := mem_image.mp he'
            exact mem_filter.mpr ⟨mem_product.mpr ⟨hp0, (mem_filter.mp hx).1⟩, (mem_filter.mp hx).2⟩
        have hnot : (p', a) ∉ (A.filter fun x => ¬ R.Adj p0 x).image (fun x => (p0, x)) := by
          intro hm; obtain ⟨_, _, hEq⟩ := mem_image.mp hm; exact hp'ne (Prod.mk.inj hEq).1.symm
        have hle := card_le_card hsub
        rw [card_insert_of_notMem hnot, card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2), hm4, hPA_om_eq] at hle
        omega
      -- And `(Q.filter (R.Adj a)).card <= 1` (since the 4 misses of `p0` each need `>= 1` red `Q`-edge, totaling `>= 4`)!
      have hQ_le1 : (Q.filter (R.Adj a)).card ≤ 1 := by
        let A4 := A.filter fun x => ¬ R.Adj p0 x
        have hA4_Q : ∀ x ∈ A4, 1 ≤ (Q.filter (R.Adj x)).card := fun x hx => by
          have h1 : 1 ≤ rmiss x := card_pos.mpr ⟨p0, mem_filter.mpr ⟨hp0, (mem_filter.mp hx).2⟩⟩
          have := hrmiss_le_Q x (mem_filter.mp hx).1; omega
        have hsum4 : 4 ≤ ∑ x ∈ A4, (Q.filter (R.Adj x)).card := by
          calc 4 = ∑ _x ∈ A4, 1 := by rw [sum_const, hm4, smul_eq_mul, mul_one]
            _ ≤ ∑ x ∈ A4, (Q.filter (R.Adj x)).card := sum_le_sum hA4_Q
        by_cases ha4 : a ∈ A4
        · have h3 : 3 ≤ ∑ x ∈ A4.erase a, (Q.filter (R.Adj x)).card := by
            calc 3 = ∑ _x ∈ A4.erase a, 1 := by rw [sum_const, card_erase_of_mem ha4, hm4, smul_eq_mul, mul_one]
              _ ≤ ∑ x ∈ A4.erase a, (Q.filter (R.Adj x)).card := sum_le_sum fun x hx => hA4_Q x (erase_subset _ _ hx)
          have hadd := sum_erase_add A4 (fun x => (Q.filter (R.Adj x)).card) ha4
          have hle := sum_le_sum_of_subset (f := fun x => (Q.filter (R.Adj x)).card) (show A4 ⊆ A from filter_subset _ A)
          omega
        · have hsub : insert a A4 ⊆ A := insert_subset ha (filter_subset _ A)
          have hle := sum_le_sum_of_subset (f := fun x => (Q.filter (R.Adj x)).card) hsub
          rw [sum_insert ha4] at hle; omega
      have haL := hAsub ha
      have hr4 : 4 ≤ rdeg a := by have := hrmiss_add a; omega
      have hb3 : 3 ≤ bdeg a := by have := hQdeg_add a haL; omega
      exact mem_filter.mpr ⟨haL, by omega, by omega⟩
    have hH_ge6 : 6 ≤ H.card := hA6eq ▸ card_le_card hA_sub_H
    have hW_empty : Wbad = ∅ := by
      rw [eq_empty_iff_forall_notMem]; intro w hw
      have h1 := hW_in_A w hw
      exact (mem_sdiff.mp hw).2 (mem_union_left _ (hA_sub_H h1.1))
    -- Every `y ∈ Y` sends `<= 1` blue link to `H` (since `p0` sees `>= 4` blue in `H`, using `blue_weight2_pair_unique`)!
    have hB_Y_le1 : ∀ y ∈ Y, (H.filter (B.Adj y)).card ≤ 1 := by
      intro y hy; by_contra hgt1
      obtain ⟨b1, b2, hb1M, hb2M, hb12⟩ := extract_two (by omega : 2 ≤ (H.filter (B.Adj y)).card)
      have hb1H := (mem_filter.mp hb1M).1; have hb2H := (mem_filter.mp hb2M).1
      have hBp0_4 : 4 ≤ (H.filter (B.Adj p0)).card := by
        have hsub : A.filter (fun a => ¬ R.Adj p0 a) ⊆ H.filter (B.Adj p0) := fun a ha =>
          mem_filter.mpr ⟨hA_sub_H (mem_filter.mp ha).1, (hRL_cov p0 (hPsub hp0) a (hAsub (mem_filter.mp ha).1)).resolve_left (mem_filter.mp ha).2⟩
        have := card_le_card hsub; omega
      obtain ⟨a1, a2, ha1M, ha2M, ha12⟩ := extract_two (by
        have hsd := card_inter_add_card_sdiff (H.filter (B.Adj p0)) ({b1, b2} : Finset V)
        have hi : ((H.filter (B.Adj p0)) ∩ {b1, b2}).card ≤ 2 := (card_le_card inter_subset_right).trans card_le_two
        omega : 2 ≤ ((H.filter (B.Adj p0)) \ {b1, b2}).card)
      have ha1I := (mem_sdiff.mp ha1M).1; have ha2I := (mem_sdiff.mp ha2M).1
      have ha1_not : a1 ∉ ({b1, b2} : Finset V) := (mem_sdiff.mp ha1M).2
      have hEq := blue_weight2_pair_unique hQ hH_ge6 (hQL_disj.mono_right hH_sub) hQmiss
        (fun h hh => (mem_filter.mp hh).2.2) hnoB
        (fun (h : p0 = y) => Finset.disjoint_left.mp hPL_disj hp0 (h.symm ▸ hY_sub hy))
        (Finset.disjoint_left.mp hPQ hp0) (Finset.disjoint_left.mp (hPL_disj.mono_right hH_sub) hp0)
        (Finset.disjoint_right.mp (hQL_disj.mono_right hY_sub) hy) (Finset.disjoint_right.mp hHY_disj hy)
        (mem_filter.mp ha1I).1 (mem_filter.mp ha2I).1 ha12 (mem_filter.mp ha1I).2 (mem_filter.mp ha2I).2
        hb1H hb2H hb12 (mem_filter.mp hb1M).2 (mem_filter.mp hb2M).2
      exact ha1_not (hEq ▸ mem_insert_self _ _)
    -- Helper: any `y ∈ Y` opposite a part `H_opp ⊆ H` of size `>= 3` forces `|H_opp| = 3` and `A.filter (R.Adj p0) ⊆ H_opp`!
    have hY_opp : ∀ (y : V) (H_opp : Finset V), y ∈ Y → H_opp ⊆ H →
        (∀ h ∈ H_opp, R.Adj y h ∨ B.Adj y h) →
        3 ≤ H_opp.card →
        H_opp.card = 3 ∧ A.filter (R.Adj p0) ⊆ H_opp := by
      intro y H_opp hyY hHopp hcov_y hge3
      have hB1 : (H_opp.filter (B.Adj y)).card ≤ 1 :=
        (card_le_card fun h hh => mem_filter.mpr ⟨hHopp (mem_filter.mp hh).1, (mem_filter.mp hh).2⟩).trans (hB_Y_le1 y hyY)
      have hRB_sum : (H_opp.filter (R.Adj y)).card + (H_opp.filter (B.Adj y)).card = H_opp.card := by
        rw [← card_union_of_disjoint (Finset.disjoint_left.mpr fun h h1 h2 =>
          hRB.le_bot (⟨(mem_filter.mp h1).2, (mem_filter.mp h2).2⟩ : (R ⊓ B).Adj y h))]
        congr 1; ext h; simp only [mem_union, mem_filter]
        exact ⟨fun h' => h'.elim And.left And.left, fun hh => (hcov_y h hh).imp (And.intro hh) (And.intro hh)⟩
      have hR_ge2 : 2 ≤ (H_opp.filter (R.Adj y)).card := by omega
      obtain ⟨u, v, huM, hvM, huv⟩ := extract_two hR_ge2
      have hExc := hR_HY_exc y hyY u (hHopp (mem_filter.mp huM).1) v (hHopp (mem_filter.mp hvM).1) huv
        (mem_filter.mp huM).2 (mem_filter.mp hvM).2
      obtain ⟨_, p0', hp0', hm4', hEq'⟩ := hExc
      have hp0_eq : p0' = p0 := by
        by_contra hne
        have hdisj_img : Disjoint ((A.filter fun a => ¬ R.Adj p0 a).image (fun a => (p0, a)))
            ((A.filter fun a => ¬ R.Adj p0' a).image (fun a => (p0', a))) := by
          rw [Finset.disjoint_left]; intro e h1 h2
          obtain ⟨_, _, rfl⟩ := mem_image.mp h1; obtain ⟨_, _, hEq2⟩ := mem_image.mp h2
          exact hne (Prod.mk.inj hEq2).1
        have hsub : ((A.filter fun a => ¬ R.Adj p0 a).image (fun a => (p0, a))) ∪
            ((A.filter fun a => ¬ R.Adj p0' a).image (fun a => (p0', a))) ⊆
            (P ×ˢ A).filter fun e => ¬ R.Adj e.1 e.2 :=
          union_subset
            (fun e he => by obtain ⟨a, ha, rfl⟩ := mem_image.mp he; exact mem_filter.mpr ⟨mem_product.mpr ⟨hp0, (mem_filter.mp ha).1⟩, (mem_filter.mp ha).2⟩)
            (fun e he => by obtain ⟨a, ha, rfl⟩ := mem_image.mp he; exact mem_filter.mpr ⟨mem_product.mpr ⟨hp0', (mem_filter.mp ha).1⟩, (mem_filter.mp ha).2⟩)
        have hle := card_le_card hsub
        rw [card_union_of_disjoint hdisj_img,
            card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
            card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2), hm4, hm4', hPA_om_eq] at hle
        omega
      rw [hp0_eq] at hEq'
      -- Also `(H_opp.filter (R.Adj y)).card <= 2` (every `z ∈ H_opp.filter (R.Adj y)` must lie in `{u, v}`):
      have hR_le2 : (H_opp.filter (R.Adj y)).card ≤ 2 := by
        have hsub : H_opp.filter (R.Adj y) ⊆ {u, v} := fun z hz => by
          by_contra hnot; simp only [mem_insert, mem_singleton, not_or] at hnot
          have hExc2 := hR_HY_exc y hyY u (hHopp (mem_filter.mp huM).1) z (hHopp (mem_filter.mp hz).1)
            (Ne.symm hnot.1) (mem_filter.mp huM).2 (mem_filter.mp hz).2
          obtain ⟨_, p0'', hp0'', hm4'', hEq''⟩ := hExc2
          have hp0_eq2 : p0'' = p0 := by
            by_contra hne
            have hdisj_img : Disjoint ((A.filter fun a => ¬ R.Adj p0 a).image (fun a => (p0, a)))
                ((A.filter fun a => ¬ R.Adj p0'' a).image (fun a => (p0'', a))) := by
              rw [Finset.disjoint_left]; intro e h1 h2
              obtain ⟨_, _, rfl⟩ := mem_image.mp h1; obtain ⟨_, _, hEq2⟩ := mem_image.mp h2
              exact hne (Prod.mk.inj hEq2).1
            have hsub2 : ((A.filter fun a => ¬ R.Adj p0 a).image (fun a => (p0, a))) ∪
                ((A.filter fun a => ¬ R.Adj p0'' a).image (fun a => (p0'', a))) ⊆
                (P ×ˢ A).filter fun e => ¬ R.Adj e.1 e.2 :=
              union_subset
                (fun e he => by obtain ⟨a, ha, rfl⟩ := mem_image.mp he; exact mem_filter.mpr ⟨mem_product.mpr ⟨hp0, (mem_filter.mp ha).1⟩, (mem_filter.mp ha).2⟩)
                (fun e he => by obtain ⟨a, ha, rfl⟩ := mem_image.mp he; exact mem_filter.mpr ⟨mem_product.mpr ⟨hp0'', (mem_filter.mp ha).1⟩, (mem_filter.mp ha).2⟩)
            have hle := card_le_card hsub2
            rw [card_union_of_disjoint hdisj_img,
                card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
                card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2), hm4, hm4'', hPA_om_eq] at hle
            omega
          rw [hp0_eq2] at hEq''
          have hz_in : z ∈ ({u, v} : Finset V) := by
            rw [← hEq', hEq'']; exact mem_insert_of_mem (mem_singleton_self _)
          simp only [mem_insert, mem_singleton] at hz_in
          rcases hz_in with rfl | rfl; exact hnot.1 rfl; exact hnot.2 rfl
        exact (card_le_card hsub).trans card_le_two
      refine ⟨by omega, ?_⟩
      rw [hEq']
      exact insert_subset (mem_filter.mp huM).1 (singleton_subset_iff.mpr (mem_filter.mp hvM).1)
    -- Now compare `H1 = H ∩ L1` and `H2 = H ∩ L2` (`H1.card + H2.card = H.card >= 6`, `Wbad = ∅`)!
    have hH12_sum : (H ∩ L1).card + (H ∩ L2).card = H.card := by
      rw [← card_union_of_disjoint (hL12.mono inter_subset_right inter_subset_right)]
      congr 1; ext x; simp only [mem_union, mem_inter]
      exact ⟨fun h => h.elim And.left And.left, fun hx => (mem_union.mp (hH_sub hx)).imp (And.intro hx) (And.intro hx)⟩
    have hY1_eq : (H ∩ L1).card + (Y ∩ L1).card = L1.card := by
      rw [← card_union_of_disjoint (hHY_disj.mono inter_subset_left inter_subset_left)]
      congr 1; ext x; simp only [mem_union, mem_inter]
      constructor
      · exact fun h => h.elim And.right And.right
      · intro hx1
        have hxL : x ∈ L := mem_union_left _ hx1
        rw [← hHYW_eq, hW_empty, union_empty] at hxL
        exact (mem_union.mp hxL).imp (fun h => ⟨h, hx1⟩) (fun h => ⟨h, hx1⟩)
    have hY2_eq : (H ∩ L2).card + (Y ∩ L2).card = L2.card := by
      rw [← card_union_of_disjoint (hHY_disj.mono inter_subset_left inter_subset_left)]
      congr 1; ext x; simp only [mem_union, mem_inter]
      constructor
      · exact fun h => h.elim And.right And.right
      · intro hx2
        have hxL : x ∈ L := mem_union_right _ hx2
        rw [← hHYW_eq, hW_empty, union_empty] at hxL
        exact (mem_union.mp hxL).imp (fun h => ⟨h, hx2⟩) (fun h => ⟨h, hx2⟩)
    by_cases h14 : 4 ≤ (H ∩ L1).card
    · -- `|H1| >= 4` -> `Y ∩ L2 = ∅`, so `|H2| = |L2| >= 4`, `|H| >= 8`, contradicts (1)!
      have hY2_0 : (Y ∩ L2).card = 0 := by
        by_contra hpos; obtain ⟨y, hy⟩ := card_pos.mp (by omega : 0 < (Y ∩ L2).card)
        have h3 := (hY_opp y (H ∩ L1) (mem_inter.mp hy).1 inter_subset_left
          (fun h hh => (hT.2.2.2.2.2 h (mem_inter.mp hh).2 y (mem_inter.mp hy).2).imp SimpleGraph.Adj.symm SimpleGraph.Adj.symm)
          (by omega)).1
        omega
      exact hcontra_H8 (by omega) (by omega) (by omega)
    · by_cases h24 : 4 ≤ (H ∩ L2).card
      · have hY1_0 : (Y ∩ L1).card = 0 := by
          by_contra hpos; obtain ⟨y, hy⟩ := card_pos.mp (by omega : 0 < (Y ∩ L1).card)
          have h3 := (hY_opp y (H ∩ L2) (mem_inter.mp hy).1 inter_subset_left
            (fun h hh => hT.2.2.2.2.2 y (mem_inter.mp hy).2 h (mem_inter.mp hh).2)
            (by omega)).1
          omega
        exact hcontra_H8 (by omega) (by omega) (by omega)
      · -- `|H1| = 3` and `|H2| = 3`! Both `Y ∩ L1` and `Y ∩ L2` are nonempty, forcing `A.filter (R.Adj p0)` into BOTH `H1` and `H2`!
        obtain ⟨y1, hy1⟩ := card_pos.mp (by omega : 0 < (Y ∩ L1).card)
        obtain ⟨y2, hy2⟩ := card_pos.mp (by omega : 0 < (Y ∩ L2).card)
        have hsub1 := (hY_opp y2 (H ∩ L1) (mem_inter.mp hy2).1 inter_subset_left
          (fun h hh => (hT.2.2.2.2.2 h (mem_inter.mp hh).2 y2 (mem_inter.mp hy2).2).imp SimpleGraph.Adj.symm SimpleGraph.Adj.symm)
          (by omega)).2
        have hsub2 := (hY_opp y1 (H ∩ L2) (mem_inter.mp hy1).1 inter_subset_left
          (fun h hh => hT.2.2.2.2.2 y1 (mem_inter.mp hy1).2 h (mem_inter.mp hh).2)
          (by omega)).2
        have hpos_p0 : 0 < (A.filter (R.Adj p0)).card := by
          have hp := Finset.card_filter_add_card_filter_not (s := A) (p := R.Adj p0); omega
        obtain ⟨x, hx⟩ := card_pos.mp hpos_p0
        exact Finset.disjoint_left.mp hL12 (mem_inter.mp (hsub1 hx)).2 (mem_inter.mp (hsub2 hx)).2
  · -- **Ordinary (Non-Exceptional) Case (lines 1181-1186):**
    have hR_Y_le1 : ∀ y ∈ Y, (H.filter (R.Adj y)).card ≤ 1 := by
      intro y hy; by_contra hgt1
      obtain ⟨u, v, huM, hvM, huv⟩ := extract_two (by omega : 2 ≤ (H.filter (R.Adj y)).card)
      obtain ⟨hA6eq, p0, hp0, hm4, _⟩ := hR_HY_exc y hy u (mem_filter.mp huM).1 v (mem_filter.mp hvM).1 huv
        (mem_filter.mp huM).2 (mem_filter.mp hvM).2
      exact hex_row4 ⟨hA6eq, p0, hp0, hm4⟩
    -- Reusable symmetric closure assuming `3 <= |H ∩ La|`:
    have hclose_sym : ∀ (La Lb : Finset V),
        Disjoint La Lb → La ∪ Lb = L → 4 ≤ La.card → 4 ≤ Lb.card →
        (∀ a ∈ La, ∀ b ∈ Lb, R.Adj a b ∨ B.Adj a b) →
        (∀ u ∈ La, ∀ v ∈ La, ¬ R.Adj u v) → (∀ u ∈ Lb, ∀ v ∈ Lb, ¬ R.Adj u v) →
        (∀ u ∈ La, ∀ v ∈ La, ¬ B.Adj u v) → (∀ u ∈ Lb, ∀ v ∈ Lb, ¬ B.Adj u v) →
        3 ≤ (H ∩ La).card →
        False := by
      intro La Lb hLab hLab_eq hLa4 hLb4 hcov_ab hnoRa hnoRb hnoBa hnoBb hHa3
      set Ha := H ∩ La
      set Hb := H ∩ Lb
      set Ya := Y ∩ La
      set Yb := Y ∩ Lb
      have hH_split : Ha ∪ Hb = H := by
        ext x; simp only [Ha, Hb, mem_union, mem_inter]
        exact ⟨fun h => h.elim And.left And.left, fun hx =>
          (mem_union.mp (hLab_eq.symm ▸ hH_sub hx)).imp (And.intro hx) (And.intro hx)⟩
      have hHb_card : Hb.card + Yb.card + (Wbad ∩ Lb).card = Lb.card := by
        have hd1 : Disjoint Hb Yb := hHY_disj.mono inter_subset_left inter_subset_left
        have hd2 : Disjoint (Hb ∪ Yb) (Wbad ∩ Lb) :=
          disjoint_union_left.mpr ⟨hHW_disj.mono inter_subset_left inter_subset_left,
            hYW_disj.mono inter_subset_left inter_subset_left⟩
        rw [← card_union_of_disjoint hd1, ← card_union_of_disjoint hd2]
        congr 1; ext x; simp only [Hb, Yb, mem_union, mem_inter]
        constructor
        · rintro ((⟨_, hx⟩ | ⟨_, hx⟩) | ⟨_, hx⟩) <;> exact hx
        · intro hxb
          have hxL : x ∈ H ∪ Y ∪ Wbad := by rw [hHYW_eq, ← hLab_eq]; exact mem_union_right _ hxb
          rcases mem_union.mp hxL with hHY | hW
          · rcases mem_union.mp hHY with hH | hY; exact Or.inl (Or.inl ⟨hH, hxb⟩); exact Or.inl (Or.inr ⟨hY, hxb⟩)
          · exact Or.inr ⟨hW, hxb⟩
      have hY_sum : Ya.card + Yb.card = Y.card := by
        rw [← card_union_of_disjoint (hLab.mono inter_subset_right inter_subset_right)]
        congr 1; ext x; simp only [mem_union, mem_inter]
        exact ⟨fun h => h.elim And.left And.left, fun hx =>
          (mem_union.mp (hLab_eq.symm ▸ hY_sub hx)).imp (And.intro hx) (And.intro hx)⟩
      have hW_b_le1 : (Wbad ∩ Lb).card ≤ 1 := (card_le_card inter_subset_left).trans hW_le1
      -- Every `y ∈ Yb` has `>= 2` blue edges into `Ha`:
      have hYb_B2 : ∀ y ∈ Yb, 2 ≤ (Ha.filter (B.Adj y)).card := fun y hy => by
        have hR1 : (Ha.filter (R.Adj y)).card ≤ 1 :=
          (card_le_card fun h hh => mem_filter.mpr ⟨(mem_inter.mp (mem_filter.mp hh).1).1, (mem_filter.mp hh).2⟩).trans
            (hR_Y_le1 y (mem_inter.mp hy).1)
        have hsum : (Ha.filter (R.Adj y)).card + (Ha.filter (B.Adj y)).card = Ha.card := by
          rw [← card_union_of_disjoint (Finset.disjoint_left.mpr fun h h1 h2 =>
            hRB.le_bot (⟨(mem_filter.mp h1).2, (mem_filter.mp h2).2⟩ : (R ⊓ B).Adj y h))]
          congr 1; ext h; simp only [mem_union, mem_filter]
          exact ⟨fun h' => h'.elim And.left And.left, fun hh =>
            ((hcov_ab h (mem_inter.mp hh).2 y (mem_inter.mp hy).2).imp SimpleGraph.Adj.symm SimpleGraph.Adj.symm).imp
              (And.intro hh) (And.intro hh)⟩
        omega
      -- By the blue star rule (`hB_HY_no_disj`), `Yb.card <= 1`!
      have hYb_le1 : Yb.card ≤ 1 := by
        by_contra h2
        obtain ⟨y1, y2, hy1, hy2, hy12⟩ := extract_two (by omega : 2 ≤ Yb.card)
        obtain ⟨h1, hh1M⟩ := card_pos.mp (by have := hYb_B2 y1 hy1; omega : 0 < (Ha.filter (B.Adj y1)).card)
        have hle2 : 1 ≤ ((Ha.filter (B.Adj y2)).erase h1).card := by
          have := hYb_B2 y2 hy2
          by_cases hm : h1 ∈ Ha.filter (B.Adj y2); rw [card_erase_of_mem hm]; omega; rw [erase_eq_of_notMem hm]; omega
        obtain ⟨h2, hh2M⟩ := card_pos.mp hle2
        exact hB_HY_no_disj h1 (mem_inter.mp (mem_filter.mp hh1M).1).1
          h2 (mem_inter.mp (mem_filter.mp (erase_subset _ _ hh2M)).1).1
          (mem_erase.mp hh2M).1.symm y1 (mem_inter.mp hy1).1 y2 (mem_inter.mp hy2).1 hy12
          ⟨(mem_filter.mp hh1M).2.symm, (mem_filter.mp (erase_subset _ _ hh2M)).2.symm⟩
      -- Helper to conclude contradiction once `Y.card <= 1` and `2 <= Hb.card`:
      have hfinish : Y.card ≤ 1 → 2 ≤ Hb.card → False := fun hY1 hHb2 => by
        have hH8 : 8 ≤ (Ha ∪ Hb).card := by rw [hH_split]; omega
        have hHa2 : 2 ≤ Ha.card := by change 3 ≤ Ha.card at hHa3; omega
        exact internal_bound_contra hRB hP hQ (hLab.mono inter_subset_right inter_subset_right)
          hH8 hHa2 hHb2 hPQ (hH_split.symm ▸ hPL_disj.mono_right hH_sub)
          (hH_split.symm ▸ hQL_disj.mono_right hH_sub)
          (fun p hp h hh => hRL_cov p (hPsub hp) h (hH_sub (hH_split ▸ hh)))
          (fun u hu v hv => hcov_ab u (mem_inter.mp hu).2 v (mem_inter.mp hv).2)
          (fun u hu v hv => hnoRa u (mem_inter.mp hu).2 v (mem_inter.mp hv).2)
          (fun u hu v hv => hnoRb u (mem_inter.mp hu).2 v (mem_inter.mp hv).2)
          (fun u hu v hv => hnoBa u (mem_inter.mp hu).2 v (mem_inter.mp hv).2)
          (fun u hu v hv => hnoBb u (mem_inter.mp hu).2 v (mem_inter.mp hv).2)
          (hH_split.symm ▸ hQmiss) (fun h hh => (mem_filter.mp (hH_split ▸ hh)).2.2)
          (hH_split.symm ▸ hPdegR) (fun h hh => (mem_filter.mp (hH_split ▸ hh)).2.1)
          hnoR hnoB
      by_cases hYb1 : Yb.card = 1
      · -- Subcase O-a: `Yb = {z0}` -> `Hb.card >= 2`, and `Ya = ∅` (since `z0` has `>= 2` blue to `Ha`, blocking any blue from `Ya` to `Hb`)!
        obtain ⟨z0, hz0Eq⟩ := card_eq_one.mp hYb1
        have hz0Yb : z0 ∈ Yb := hz0Eq.symm ▸ mem_singleton_self _
        have hHb2 : 2 ≤ Hb.card := by omega
        have hYa0 : Ya.card = 0 := by
          by_contra hpos
          obtain ⟨y, hy⟩ := card_pos.mp (by omega : 0 < Ya.card)
          have hyz : y ≠ z0 := fun h => Finset.disjoint_left.mp hLab (mem_inter.mp hy).2 (h ▸ (mem_inter.mp hz0Yb).2)
          have hR1 : (Hb.filter (R.Adj y)).card ≤ 1 :=
            (card_le_card fun h hh => mem_filter.mpr ⟨(mem_inter.mp (mem_filter.mp hh).1).1, (mem_filter.mp hh).2⟩).trans
              (hR_Y_le1 y (mem_inter.mp hy).1)
          have hsum : (Hb.filter (R.Adj y)).card + (Hb.filter (B.Adj y)).card = Hb.card := by
            rw [← card_union_of_disjoint (Finset.disjoint_left.mpr fun h h1 h2 =>
              hRB.le_bot (⟨(mem_filter.mp h1).2, (mem_filter.mp h2).2⟩ : (R ⊓ B).Adj y h))]
            congr 1; ext h; simp only [mem_union, mem_filter]
            exact ⟨fun h' => h'.elim And.left And.left, fun hh =>
              (hcov_ab y (mem_inter.mp hy).2 h (mem_inter.mp hh).2).imp (And.intro hh) (And.intro hh)⟩
          obtain ⟨h1, hh1M⟩ := card_pos.mp (by omega : 0 < (Hb.filter (B.Adj y)).card)
          have h1_not_Ha : h1 ∉ Ha := fun h => Finset.disjoint_left.mp hLab (mem_inter.mp h).2 (mem_inter.mp (mem_filter.mp hh1M).1).2
          obtain ⟨h2, hh2M⟩ := card_pos.mp (by have := hYb_B2 z0 hz0Yb; omega : 0 < (Ha.filter (B.Adj z0)).card)
          have h12 : h1 ≠ h2 := fun h => h1_not_Ha (h ▸ (mem_filter.mp hh2M).1)
          exact hB_HY_no_disj h1 (mem_inter.mp (mem_filter.mp hh1M).1).1
            h2 (mem_inter.mp (mem_filter.mp hh2M).1).1 h12
            y (mem_inter.mp hy).1 z0 (mem_inter.mp hz0Yb).1 hyz
            ⟨(mem_filter.mp hh1M).2.symm, (mem_filter.mp hh2M).2.symm⟩
        exact hfinish (by omega) hHb2
      · -- Subcase O-b: `Yb.card = 0` -> `Hb.card >= 3`, so every `y ∈ Ya` has `>= 2` blue to `Hb`, hence `Ya.card <= 1`!
        have hHb3 : 3 ≤ Hb.card := by omega
        have hYa_B2 : ∀ y ∈ Ya, 2 ≤ (Hb.filter (B.Adj y)).card := fun y hy => by
          have hR1 : (Hb.filter (R.Adj y)).card ≤ 1 :=
            (card_le_card fun h hh => mem_filter.mpr ⟨(mem_inter.mp (mem_filter.mp hh).1).1, (mem_filter.mp hh).2⟩).trans
              (hR_Y_le1 y (mem_inter.mp hy).1)
          have hsum : (Hb.filter (R.Adj y)).card + (Hb.filter (B.Adj y)).card = Hb.card := by
            rw [← card_union_of_disjoint (Finset.disjoint_left.mpr fun h h1 h2 =>
              hRB.le_bot (⟨(mem_filter.mp h1).2, (mem_filter.mp h2).2⟩ : (R ⊓ B).Adj y h))]
            congr 1; ext h; simp only [mem_union, mem_filter]
            exact ⟨fun h' => h'.elim And.left And.left, fun hh =>
              (hcov_ab y (mem_inter.mp hy).2 h (mem_inter.mp hh).2).imp (And.intro hh) (And.intro hh)⟩
          omega
        have hYa_le1 : Ya.card ≤ 1 := by
          by_contra h2
          obtain ⟨y1, y2, hy1, hy2, hy12⟩ := extract_two (by omega : 2 ≤ Ya.card)
          obtain ⟨h1, hh1M⟩ := card_pos.mp (by have := hYa_B2 y1 hy1; omega : 0 < (Hb.filter (B.Adj y1)).card)
          have hle2 : 1 ≤ ((Hb.filter (B.Adj y2)).erase h1).card := by
            have := hYa_B2 y2 hy2
            by_cases hm : h1 ∈ Hb.filter (B.Adj y2); rw [card_erase_of_mem hm]; omega; rw [erase_eq_of_notMem hm]; omega
          obtain ⟨h2, hh2M⟩ := card_pos.mp hle2
          exact hB_HY_no_disj h1 (mem_inter.mp (mem_filter.mp hh1M).1).1
            h2 (mem_inter.mp (mem_filter.mp (erase_subset _ _ hh2M)).1).1
            (mem_erase.mp hh2M).1.symm y1 (mem_inter.mp hy1).1 y2 (mem_inter.mp hy2).1 hy12
            ⟨(mem_filter.mp hh1M).2.symm, (mem_filter.mp (erase_subset _ _ hh2M)).2.symm⟩
        exact hfinish (by omega) (by omega)
    have hH12_sum : (H ∩ L1).card + (H ∩ L2).card = H.card := by
      rw [← card_union_of_disjoint (hL12.mono inter_subset_right inter_subset_right)]
      congr 1; ext x; simp only [mem_union, mem_inter]
      exact ⟨fun h => h.elim And.left And.left, fun hx => (mem_union.mp (hH_sub hx)).imp (And.intro hx) (And.intro hx)⟩
    by_cases h13 : 3 ≤ (H ∩ L1).card
    · exact hclose_sym L1 L2 hL12 rfl hL1 hL2 hT.2.2.2.2.2 hnoR1 hnoR2 hnoB1 hnoB2 h13
    · exact hclose_sym L2 L1 hL12.symm (union_comm L2 L1) hL2 hL1
        (fun a ha b hb => (hT.2.2.2.2.2 b hb a ha).imp SimpleGraph.Adj.symm SimpleGraph.Adj.symm)
        hnoR2 hnoR1 hnoB2 hnoB1 (by omega)

end OrdinaryMajority

/-! ## Section 4: Split Majority Case (§4.1.3) -/

section SplitMajority

variable {V : Type*} [DecidableEq V]

/-- Helper for §4.1.3: two disjoint blue edges `(s1, r1), (s2, r2)` in `S_send × W_send` close to a
    blue `C_{12}` via the two full opposite blue rectangles `S_send × W_opp` and `S_opp × W_send`,
    whenever either `(|S_send| >= 3 ∧ |S_opp| >= 3)` or `(|S_send| >= 4 ∧ |S_opp| >= 2)`. -/
private lemma split_blue_same_wing_c12 {B : SimpleGraph V}
    {S_send S_opp W_send W_opp : Finset V}
    (hW1 : W_send.card = 4) (hW2 : W_opp.card = 4)
    (hSS : Disjoint S_send S_opp) (hWW : Disjoint W_send W_opp)
    (hSW1 : Disjoint S_send W_send) (hSW2 : Disjoint S_send W_opp)
    (hOW1 : Disjoint S_opp W_send) (hOW2 : Disjoint S_opp W_opp)
    (hfull1 : ∀ s ∈ S_send, ∀ o ∈ W_opp, B.Adj s o)
    (hfull2 : ∀ t ∈ S_opp, ∀ r ∈ W_send, B.Adj t r)
    (hsz : (3 ≤ S_send.card ∧ 3 ≤ S_opp.card) ∨ (4 ≤ S_send.card ∧ 2 ≤ S_opp.card))
    {s1 s2 r1 r2 : V} (hs1 : s1 ∈ S_send) (hs2 : s2 ∈ S_send) (hs12 : s1 ≠ s2)
    (hr1 : r1 ∈ W_send) (hr2 : r2 ∈ W_send) (hr12 : r1 ≠ r2)
    (hB1 : B.Adj s1 r1) (hB2 : B.Adj s2 r2) :
    cycleGraph 12 ⊑ B := by
  have dSS : ∀ a ∈ S_send, ∀ b ∈ S_opp, a ≠ b := fun a ha b hb h => Finset.disjoint_left.mp hSS ha (h ▸ hb)
  have dWW : ∀ a ∈ W_send, ∀ b ∈ W_opp, a ≠ b := fun a ha b hb h => Finset.disjoint_left.mp hWW ha (h ▸ hb)
  have dSW1 : ∀ a ∈ S_send, ∀ b ∈ W_send, a ≠ b := fun a ha b hb h => Finset.disjoint_left.mp hSW1 ha (h ▸ hb)
  have dSW2 : ∀ a ∈ S_send, ∀ b ∈ W_opp, a ≠ b := fun a ha b hb h => Finset.disjoint_left.mp hSW2 ha (h ▸ hb)
  have dOW1 : ∀ a ∈ S_opp, ∀ b ∈ W_send, a ≠ b := fun a ha b hb h => Finset.disjoint_left.mp hOW1 ha (h ▸ hb)
  have dOW2 : ∀ a ∈ S_opp, ∀ b ∈ W_opp, a ≠ b := fun a ha b hb h => Finset.disjoint_left.mp hOW2 ha (h ▸ hb)
  rcases hsz with ⟨hS3, hO3⟩ | ⟨hS4, hO2⟩
  · -- Length 4 in `S_send × W_opp` + length 6 in `S_opp × W_send`:
    obtain ⟨s3, hs3M⟩ := card_pos.mp (by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hs12.symm, hs2⟩), card_erase_of_mem hs1]; omega
      : 0 < ((S_send.erase s1).erase s2).card)
    have hs3 : s3 ∈ S_send := erase_subset _ _ (erase_subset _ _ hs3M)
    have hs31 : s3 ≠ s1 := (mem_erase.mp (erase_subset _ _ hs3M)).1
    have hs32 : s3 ≠ s2 := (mem_erase.mp hs3M).1
    obtain ⟨o1, o2, ho1, ho2, ho12⟩ := extract_two (by omega : 2 ≤ W_opp.card)
    obtain ⟨t1, t2, t3, ht1, ht2, ht3, ht12, ht13, ht23⟩ := extract_three hO3
    obtain ⟨r3, r4, hr3M, hr4M, hr34⟩ := extract_two (by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hr12.symm, hr2⟩), card_erase_of_mem hr1, hW1]
      : 2 ≤ ((W_send.erase r1).erase r2).card)
    have hr3 : r3 ∈ W_send := erase_subset _ _ (erase_subset _ _ hr3M)
    have hr31 : r3 ≠ r1 := (mem_erase.mp (erase_subset _ _ hr3M)).1
    have hr32 : r3 ≠ r2 := (mem_erase.mp hr3M).1
    have hr4 : r4 ∈ W_send := erase_subset _ _ (erase_subset _ _ hr4M)
    have hr41 : r4 ≠ r1 := (mem_erase.mp (erase_subset _ _ hr4M)).1
    have hr42 : r4 ≠ r2 := (mem_erase.mp hr4M).1
    let C : List V := [s1, o1, s3, o2, s2, r2, t3, r4, t2, r3, t1, r1]
    have hnd : C.Nodup := by
      simp only [C, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
      refine ⟨⟨dSW2 _ hs1 _ ho1, hs31.symm, dSW2 _ hs1 _ ho2, hs12, dSW1 _ hs1 _ hr2, dSS _ hs1 _ ht3,
          dSW1 _ hs1 _ hr4, dSS _ hs1 _ ht2, dSW1 _ hs1 _ hr3, dSS _ hs1 _ ht1, dSW1 _ hs1 _ hr1⟩,
        ⟨(dSW2 _ hs3 _ ho1).symm, ho12, (dSW2 _ hs2 _ ho1).symm, (dWW _ hr2 _ ho1).symm, (dOW2 _ ht3 _ ho1).symm,
          (dWW _ hr4 _ ho1).symm, (dOW2 _ ht2 _ ho1).symm, (dWW _ hr3 _ ho1).symm, (dOW2 _ ht1 _ ho1).symm, (dWW _ hr1 _ ho1).symm⟩,
        ⟨dSW2 _ hs3 _ ho2, hs32, dSW1 _ hs3 _ hr2, dSS _ hs3 _ ht3,
          dSW1 _ hs3 _ hr4, dSS _ hs3 _ ht2, dSW1 _ hs3 _ hr3, dSS _ hs3 _ ht1, dSW1 _ hs3 _ hr1⟩,
        ⟨(dSW2 _ hs2 _ ho2).symm, (dWW _ hr2 _ ho2).symm, (dOW2 _ ht3 _ ho2).symm,
          (dWW _ hr4 _ ho2).symm, (dOW2 _ ht2 _ ho2).symm, (dWW _ hr3 _ ho2).symm, (dOW2 _ ht1 _ ho2).symm, (dWW _ hr1 _ ho2).symm⟩,
        ⟨dSW1 _ hs2 _ hr2, dSS _ hs2 _ ht3, dSW1 _ hs2 _ hr4, dSS _ hs2 _ ht2, dSW1 _ hs2 _ hr3, dSS _ hs2 _ ht1, dSW1 _ hs2 _ hr1⟩,
        ⟨(dOW1 _ ht3 _ hr2).symm, hr42.symm, (dOW1 _ ht2 _ hr2).symm, hr32.symm, (dOW1 _ ht1 _ hr2).symm, hr12.symm⟩,
        ⟨dOW1 _ ht3 _ hr4, ht23.symm, dOW1 _ ht3 _ hr3, ht13.symm, dOW1 _ ht3 _ hr1⟩,
        ⟨(dOW1 _ ht2 _ hr4).symm, hr34.symm, (dOW1 _ ht1 _ hr4).symm, hr41⟩,
        ⟨dOW1 _ ht2 _ hr3, ht12.symm, dOW1 _ ht2 _ hr1⟩,
        ⟨(dOW1 _ ht1 _ hr3).symm, hr31⟩,
        dOW1 _ ht1 _ hr1⟩
    have hch : C.IsChain B.Adj := by
      simp only [C, List.isChain_cons_cons, List.isChain_singleton, and_true]
      exact ⟨hfull1 s1 hs1 o1 ho1, (hfull1 s3 hs3 o1 ho1).symm, hfull1 s3 hs3 o2 ho2,
        (hfull1 s2 hs2 o2 ho2).symm, hB2, (hfull2 t3 ht3 r2 hr2).symm, hfull2 t3 ht3 r4 hr4,
        (hfull2 t2 ht2 r4 hr4).symm, hfull2 t2 ht2 r3 hr3, (hfull2 t1 ht1 r3 hr3).symm, hfull2 t1 ht1 r1 hr1⟩
    exact cycle12_of_list C rfl hnd hch hB1.symm
  · -- Length 6 in `S_send × W_opp` + length 4 in `S_opp × W_send`:
    obtain ⟨s3, s4, hs3M, hs4M, hs34⟩ := extract_two (by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hs12.symm, hs2⟩), card_erase_of_mem hs1]; omega
      : 2 ≤ ((S_send.erase s1).erase s2).card)
    have hs3 : s3 ∈ S_send := erase_subset _ _ (erase_subset _ _ hs3M)
    have hs31 : s3 ≠ s1 := (mem_erase.mp (erase_subset _ _ hs3M)).1
    have hs32 : s3 ≠ s2 := (mem_erase.mp hs3M).1
    have hs4 : s4 ∈ S_send := erase_subset _ _ (erase_subset _ _ hs4M)
    have hs41 : s4 ≠ s1 := (mem_erase.mp (erase_subset _ _ hs4M)).1
    have hs42 : s4 ≠ s2 := (mem_erase.mp hs4M).1
    obtain ⟨o1, o2, o3, ho1, ho2, ho3, ho12, ho13, ho23⟩ := extract_three (by omega : 3 ≤ W_opp.card)
    obtain ⟨t1, t2, ht1, ht2, ht12⟩ := extract_two hO2
    obtain ⟨r3, hr3M⟩ := card_pos.mp (by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hr12.symm, hr2⟩), card_erase_of_mem hr1, hW1]; omega
      : 0 < ((W_send.erase r1).erase r2).card)
    have hr3 : r3 ∈ W_send := erase_subset _ _ (erase_subset _ _ hr3M)
    have hr31 : r3 ≠ r1 := (mem_erase.mp (erase_subset _ _ hr3M)).1
    have hr32 : r3 ≠ r2 := (mem_erase.mp hr3M).1
    let C : List V := [s1, o1, s3, o2, s4, o3, s2, r2, t2, r3, t1, r1]
    have hnd : C.Nodup := by
      simp only [C, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
      refine ⟨⟨dSW2 _ hs1 _ ho1, hs31.symm, dSW2 _ hs1 _ ho2, hs41.symm, dSW2 _ hs1 _ ho3, hs12,
          dSW1 _ hs1 _ hr2, dSS _ hs1 _ ht2, dSW1 _ hs1 _ hr3, dSS _ hs1 _ ht1, dSW1 _ hs1 _ hr1⟩,
        ⟨(dSW2 _ hs3 _ ho1).symm, ho12, (dSW2 _ hs4 _ ho1).symm, ho13, (dSW2 _ hs2 _ ho1).symm,
          (dWW _ hr2 _ ho1).symm, (dOW2 _ ht2 _ ho1).symm, (dWW _ hr3 _ ho1).symm, (dOW2 _ ht1 _ ho1).symm, (dWW _ hr1 _ ho1).symm⟩,
        ⟨dSW2 _ hs3 _ ho2, hs34, dSW2 _ hs3 _ ho3, hs32,
          dSW1 _ hs3 _ hr2, dSS _ hs3 _ ht2, dSW1 _ hs3 _ hr3, dSS _ hs3 _ ht1, dSW1 _ hs3 _ hr1⟩,
        ⟨(dSW2 _ hs4 _ ho2).symm, ho23, (dSW2 _ hs2 _ ho2).symm,
          (dWW _ hr2 _ ho2).symm, (dOW2 _ ht2 _ ho2).symm, (dWW _ hr3 _ ho2).symm, (dOW2 _ ht1 _ ho2).symm, (dWW _ hr1 _ ho2).symm⟩,
        ⟨dSW2 _ hs4 _ ho3, hs42, dSW1 _ hs4 _ hr2, dSS _ hs4 _ ht2, dSW1 _ hs4 _ hr3, dSS _ hs4 _ ht1, dSW1 _ hs4 _ hr1⟩,
        ⟨(dSW2 _ hs2 _ ho3).symm, (dWW _ hr2 _ ho3).symm, (dOW2 _ ht2 _ ho3).symm,
          (dWW _ hr3 _ ho3).symm, (dOW2 _ ht1 _ ho3).symm, (dWW _ hr1 _ ho3).symm⟩,
        ⟨dSW1 _ hs2 _ hr2, dSS _ hs2 _ ht2, dSW1 _ hs2 _ hr3, dSS _ hs2 _ ht1, dSW1 _ hs2 _ hr1⟩,
        ⟨(dOW1 _ ht2 _ hr2).symm, hr32.symm, (dOW1 _ ht1 _ hr2).symm, hr12.symm⟩,
        ⟨dOW1 _ ht2 _ hr3, ht12.symm, dOW1 _ ht2 _ hr1⟩,
        ⟨(dOW1 _ ht1 _ hr3).symm, hr31⟩,
        dOW1 _ ht1 _ hr1⟩
    have hch : C.IsChain B.Adj := by
      simp only [C, List.isChain_cons_cons, List.isChain_singleton, and_true]
      exact ⟨hfull1 s1 hs1 o1 ho1, (hfull1 s3 hs3 o1 ho1).symm, hfull1 s3 hs3 o2 ho2,
        (hfull1 s4 hs4 o2 ho2).symm, hfull1 s4 hs4 o3 ho3, (hfull1 s2 hs2 o3 ho3).symm,
        hB2, (hfull2 t2 ht2 r2 hr2).symm, hfull2 t2 ht2 r3 hr3, (hfull2 t1 ht1 r3 hr3).symm, hfull2 t1 ht1 r1 hr1⟩
    exact cycle12_of_list C rfl hnd hch hB1.symm

/-- Helper for §4.1.3: two disjoint cross-edges `(x1, w1), (x2, w2) ∈ X' × W` close via a 6-path in
    `X' × D'` (where `X' \ {x1}` is full to `D'` and `x1` sees `d1 ∈ D'`) and a 4-path in `W × E'`
    (full to `E'`), giving `cycleGraph 12 ⊑ G`. -/
private lemma split_cross_6_4_c12 {G : SimpleGraph V}
    {X' W D' E' : Finset V}
    (hX4 : 4 ≤ X'.card) (hW3 : 3 ≤ W.card) (hD3 : 3 ≤ D'.card) (hE2 : 2 ≤ E'.card)
    (hXW : Disjoint X' W) (hDE : Disjoint D' E')
    (hXD : Disjoint X' D') (hXE : Disjoint X' E')
    (hWD : Disjoint W D') (hWE : Disjoint W E')
    {x1 x2 w1 w2 d1 : V} (hx1 : x1 ∈ X') (hx2 : x2 ∈ X') (hx12 : x1 ≠ x2)
    (hw1 : w1 ∈ W) (hw2 : w2 ∈ W) (hw12 : w1 ≠ w2)
    (hd1 : d1 ∈ D') (hGd1 : G.Adj x1 d1)
    (hfullX : ∀ x ∈ X', x ≠ x1 → ∀ d ∈ D', G.Adj x d)
    (hfullW : ∀ w ∈ W, ∀ e ∈ E', G.Adj w e)
    (hG1 : G.Adj x1 w1) (hG2 : G.Adj x2 w2) :
    cycleGraph 12 ⊑ G := by
  obtain ⟨x3, x4, hx3M, hx4M, hx34⟩ := extract_two (by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hx12.symm, hx2⟩), card_erase_of_mem hx1]; omega
    : 2 ≤ ((X'.erase x1).erase x2).card)
  have hx3 : x3 ∈ X' := erase_subset _ _ (erase_subset _ _ hx3M)
  have hx31 : x3 ≠ x1 := (mem_erase.mp (erase_subset _ _ hx3M)).1
  have hx32 : x3 ≠ x2 := (mem_erase.mp hx3M).1
  have hx4 : x4 ∈ X' := erase_subset _ _ (erase_subset _ _ hx4M)
  have hx41 : x4 ≠ x1 := (mem_erase.mp (erase_subset _ _ hx4M)).1
  have hx42 : x4 ≠ x2 := (mem_erase.mp hx4M).1
  obtain ⟨d2, d3, hd2M, hd3M, hd23⟩ := extract_two (by
    rw [card_erase_of_mem hd1]; omega : 2 ≤ (D'.erase d1).card)
  have hd2 : d2 ∈ D' := erase_subset _ _ hd2M
  have hd21 : d2 ≠ d1 := (mem_erase.mp hd2M).1
  have hd3 : d3 ∈ D' := erase_subset _ _ hd3M
  have hd31 : d3 ≠ d1 := (mem_erase.mp hd3M).1
  obtain ⟨w3, hw3M⟩ := card_pos.mp (by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hw12.symm, hw2⟩), card_erase_of_mem hw1]; omega
    : 0 < ((W.erase w1).erase w2).card)
  have hw3 : w3 ∈ W := erase_subset _ _ (erase_subset _ _ hw3M)
  have hw31 : w3 ≠ w1 := (mem_erase.mp (erase_subset _ _ hw3M)).1
  have hw32 : w3 ≠ w2 := (mem_erase.mp hw3M).1
  obtain ⟨e1, e2, he1, he2, he12⟩ := extract_two hE2
  have dXW : ∀ a ∈ X', ∀ b ∈ W, a ≠ b := fun a ha b hb h => Finset.disjoint_left.mp hXW ha (h ▸ hb)
  have dDE : ∀ a ∈ D', ∀ b ∈ E', a ≠ b := fun a ha b hb h => Finset.disjoint_left.mp hDE ha (h ▸ hb)
  have dXD : ∀ a ∈ X', ∀ b ∈ D', a ≠ b := fun a ha b hb h => Finset.disjoint_left.mp hXD ha (h ▸ hb)
  have dXE : ∀ a ∈ X', ∀ b ∈ E', a ≠ b := fun a ha b hb h => Finset.disjoint_left.mp hXE ha (h ▸ hb)
  have dWD : ∀ a ∈ W, ∀ b ∈ D', a ≠ b := fun a ha b hb h => Finset.disjoint_left.mp hWD ha (h ▸ hb)
  have dWE : ∀ a ∈ W, ∀ b ∈ E', a ≠ b := fun a ha b hb h => Finset.disjoint_left.mp hWE ha (h ▸ hb)
  let C : List V := [x1, d1, x3, d2, x4, d3, x2, w2, e2, w3, e1, w1]
  have hnd : C.Nodup := by
    simp only [C, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
    refine ⟨⟨dXD _ hx1 _ hd1, hx31.symm, dXD _ hx1 _ hd2, hx41.symm, dXD _ hx1 _ hd3, hx12,
        dXW _ hx1 _ hw2, dXE _ hx1 _ he2, dXW _ hx1 _ hw3, dXE _ hx1 _ he1, dXW _ hx1 _ hw1⟩,
      ⟨(dXD _ hx3 _ hd1).symm, hd21.symm, (dXD _ hx4 _ hd1).symm, hd31.symm, (dXD _ hx2 _ hd1).symm,
        (dWD _ hw2 _ hd1).symm, dDE _ hd1 _ he2, (dWD _ hw3 _ hd1).symm, dDE _ hd1 _ he1, (dWD _ hw1 _ hd1).symm⟩,
      ⟨dXD _ hx3 _ hd2, hx34, dXD _ hx3 _ hd3, hx32,
        dXW _ hx3 _ hw2, dXE _ hx3 _ he2, dXW _ hx3 _ hw3, dXE _ hx3 _ he1, dXW _ hx3 _ hw1⟩,
      ⟨(dXD _ hx4 _ hd2).symm, hd23, (dXD _ hx2 _ hd2).symm,
        (dWD _ hw2 _ hd2).symm, dDE _ hd2 _ he2, (dWD _ hw3 _ hd2).symm, dDE _ hd2 _ he1, (dWD _ hw1 _ hd2).symm⟩,
      ⟨dXD _ hx4 _ hd3, hx42, dXW _ hx4 _ hw2, dXE _ hx4 _ he2, dXW _ hx4 _ hw3, dXE _ hx4 _ he1, dXW _ hx4 _ hw1⟩,
      ⟨(dXD _ hx2 _ hd3).symm, (dWD _ hw2 _ hd3).symm, dDE _ hd3 _ he2,
        (dWD _ hw3 _ hd3).symm, dDE _ hd3 _ he1, (dWD _ hw1 _ hd3).symm⟩,
      ⟨dXW _ hx2 _ hw2, dXE _ hx2 _ he2, dXW _ hx2 _ hw3, dXE _ hx2 _ he1, dXW _ hx2 _ hw1⟩,
      ⟨dWE _ hw2 _ he2, hw32.symm, dWE _ hw2 _ he1, hw12.symm⟩,
      ⟨(dWE _ hw3 _ he2).symm, he12.symm, (dWE _ hw1 _ he2).symm⟩,
      ⟨dWE _ hw3 _ he1, hw31⟩,
      (dWE _ hw1 _ he1).symm⟩
  have hch : C.IsChain G.Adj := by
    simp only [C, List.isChain_cons_cons, List.isChain_singleton, and_true]
    exact ⟨hGd1, (hfullX x3 hx3 hx31 d1 hd1).symm, hfullX x3 hx3 hx31 d2 hd2,
      (hfullX x4 hx4 hx41 d2 hd2).symm, hfullX x4 hx4 hx41 d3 hd3, (hfullX x2 hx2 hx12.symm d3 hd3).symm,
      hG2, hfullW w2 hw2 e2 he2, (hfullW w3 hw3 e2 he2).symm, hfullW w3 hw3 e1 he1, (hfullW w1 hw1 e1 he1).symm⟩
  exact cycle12_of_list C rfl hnd hch hG1.symm

/-- Shared final contradiction for §4.1.3 when `|W| = 2`, `|X| = 9`, `H ⊆ X` has `|X \ H| <= 1`,
    every `w ∈ W` sends `<= 1` `R'`-link to `H`, and `B'`-links between `H` and `W` form a star. -/
private lemma split_W2_finish {R' B' : SimpleGraph V} (hRB' : Disjoint R' B')
    {P' Q' L1 L2 X W H : Finset V}
    (hP' : P'.card = 5) (hQ' : Q'.card = 4)
    (hL1 : 4 ≤ L1.card) (hL2 : 4 ≤ L2.card) (hL12 : Disjoint L1 L2)
    (hPQ' : Disjoint P' Q') (hPL' : Disjoint P' (L1 ∪ L2)) (hQL' : Disjoint Q' (L1 ∪ L2))
    (hXW_eq : X ∪ W = L1 ∪ L2) (hX9 : X.card = 9)
    (hH_sub : H ⊆ X) (hXH_le1 : (X \ H).card ≤ 1)
    (hPH' : ∀ p ∈ P', ∀ h ∈ H, R'.Adj p h ∨ B'.Adj p h)
    (hL_cov : ∀ u ∈ L1, ∀ v ∈ L2, R'.Adj u v ∨ B'.Adj u v)
    (hnoR1 : ∀ u ∈ L1, ∀ v ∈ L1, ¬ R'.Adj u v) (hnoR2 : ∀ u ∈ L2, ∀ v ∈ L2, ¬ R'.Adj u v)
    (hnoB1 : ∀ u ∈ L1, ∀ v ∈ L1, ¬ B'.Adj u v) (hnoB2 : ∀ u ∈ L2, ∀ v ∈ L2, ¬ B'.Adj u v)
    (hQmiss : ∀ q ∈ Q', (H.filter fun h => ¬ B'.Adj q h).card ≤ 1)
    (hHdegQ : ∀ h ∈ H, 2 ≤ (Q'.filter (B'.Adj h)).card)
    (hPdegR : ∀ p ∈ P', 2 ≤ (H.filter (R'.Adj p)).card)
    (hHdegP : ∀ h ∈ H, 2 ≤ (P'.filter (R'.Adj h)).card)
    (hW_R1 : ∀ w ∈ W, (H.filter (R'.Adj w)).card ≤ 1)
    (hW_B_star : ∀ h1 ∈ H, ∀ h2 ∈ H, h1 ≠ h2 → ∀ w1 ∈ W, ∀ w2 ∈ W, w1 ≠ w2 →
      ¬ (B'.Adj h1 w1 ∧ B'.Adj h2 w2))
    (hnoR' : ¬ (cycleGraph 12 ⊑ R')) (hnoB' : ¬ (cycleGraph 12 ⊑ B')) :
    False := by
  have hH_L : H ⊆ L1 ∪ L2 := hH_sub.trans (hXW_eq ▸ subset_union_left)
  have hH8 : 8 ≤ H.card := by have := card_sdiff_add_card_eq_card hH_sub; omega
  have hfin_sym : ∀ (La Lb : Finset V),
      Disjoint La Lb → La ∪ Lb = L1 ∪ L2 → 4 ≤ Lb.card →
      (∀ a ∈ La, ∀ b ∈ Lb, R'.Adj a b ∨ B'.Adj a b) →
      (∀ u ∈ La, ∀ v ∈ La, ¬ R'.Adj u v) → (∀ u ∈ Lb, ∀ v ∈ Lb, ¬ R'.Adj u v) →
      (∀ u ∈ La, ∀ v ∈ La, ¬ B'.Adj u v) → (∀ u ∈ Lb, ∀ v ∈ Lb, ¬ B'.Adj u v) →
      4 ≤ (H ∩ La).card → False := by
    intro La Lb hLab hLab_eq hLb4 hcov hRa hRb hBa hBb hHa4
    set Ha := H ∩ La
    set Hb := H ∩ Lb
    have hH_split : Ha ∪ Hb = H := by
      ext x; simp only [Ha, Hb, mem_union, mem_inter]
      exact ⟨fun h => h.elim And.left And.left, fun hx =>
        (mem_union.mp (hLab_eq.symm ▸ hH_L hx)).imp (And.intro hx) (And.intro hx)⟩
    -- At most one `w ∈ W` can lie in `Lb` (opposite `Ha` of size `>= 4`)!
    have hWLb_le1 : (W ∩ Lb).card ≤ 1 := by
      by_contra h2
      obtain ⟨w1, w2, hw1, hw2, hw12⟩ := extract_two (by omega : 2 ≤ (W ∩ Lb).card)
      have hB_ge3 : ∀ w ∈ W ∩ Lb, 3 ≤ (Ha.filter (B'.Adj w)).card := fun w hw => by
        have hR1 : (Ha.filter (R'.Adj w)).card ≤ 1 :=
          (card_le_card fun h hh => mem_filter.mpr ⟨(mem_inter.mp (mem_filter.mp hh).1).1, (mem_filter.mp hh).2⟩).trans
            (hW_R1 w (mem_inter.mp hw).1)
        have hsum : (Ha.filter (R'.Adj w)).card + (Ha.filter (B'.Adj w)).card = Ha.card := by
          rw [← card_union_of_disjoint (Finset.disjoint_left.mpr fun h h1 h2 =>
            hRB'.le_bot (⟨(mem_filter.mp h1).2, (mem_filter.mp h2).2⟩ : (R' ⊓ B').Adj w h))]
          congr 1; ext h; simp only [mem_union, mem_filter]
          exact ⟨fun h' => h'.elim And.left And.left, fun hh =>
            ((hcov h (mem_inter.mp hh).2 w (mem_inter.mp hw).2).imp SimpleGraph.Adj.symm SimpleGraph.Adj.symm).imp
              (And.intro hh) (And.intro hh)⟩
        change 4 ≤ Ha.card at hHa4; omega
      obtain ⟨h1, hh1M⟩ := card_pos.mp (by have := hB_ge3 w1 hw1; omega : 0 < (Ha.filter (B'.Adj w1)).card)
      have hle2 : 1 ≤ ((Ha.filter (B'.Adj w2)).erase h1).card := by
        have := hB_ge3 w2 hw2
        by_cases hm : h1 ∈ Ha.filter (B'.Adj w2); rw [card_erase_of_mem hm]; omega; rw [erase_eq_of_notMem hm]; omega
      obtain ⟨h2, hh2M⟩ := card_pos.mp hle2
      exact hW_B_star h1 (mem_inter.mp (mem_filter.mp hh1M).1).1
        h2 (mem_inter.mp (mem_filter.mp (erase_subset _ _ hh2M)).1).1
        (mem_erase.mp hh2M).1.symm w1 (mem_inter.mp hw1).1 w2 (mem_inter.mp hw2).1 hw12
        ⟨(mem_filter.mp hh1M).2.symm, (mem_filter.mp (erase_subset _ _ hh2M)).2.symm⟩
    -- Hence `Hb.card >= Lb.card - 1 - 1 >= 2`!
    have hHb2 : 2 ≤ Hb.card := by
      have hsub : Lb ⊆ Hb ∪ ((X \ H) ∩ Lb) ∪ (W ∩ Lb) := by
        intro x hxb
        have hxL : x ∈ X ∪ W := by rw [hXW_eq, ← hLab_eq]; exact mem_union_right _ hxb
        rcases mem_union.mp hxL with hxX | hxW
        · by_cases hxH : x ∈ H
          · exact mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨hxH, hxb⟩))
          · exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨mem_sdiff.mpr ⟨hxX, hxH⟩, hxb⟩))
        · exact mem_union_right _ (mem_inter.mpr ⟨hxW, hxb⟩)
      have hle := card_le_card hsub
      have hu1 := card_union_le (Hb ∪ ((X \ H) ∩ Lb)) (W ∩ Lb)
      have hu2 := card_union_le Hb ((X \ H) ∩ Lb)
      have hXH_b : ((X \ H) ∩ Lb).card ≤ 1 := (card_le_card inter_subset_left).trans hXH_le1
      omega
    have hHa2 : 2 ≤ Ha.card := by change 4 ≤ Ha.card at hHa4; omega
    exact internal_bound_contra hRB' hP' hQ' (hLab.mono inter_subset_right inter_subset_right)
      (hH_split.symm ▸ hH8) hHa2 hHb2 hPQ'
      (hH_split.symm ▸ hPL'.mono_right hH_L) (hH_split.symm ▸ hQL'.mono_right hH_L)
      (fun p hp h hh => hPH' p hp h (hH_split ▸ hh))
      (fun u hu v hv => hcov u (mem_inter.mp hu).2 v (mem_inter.mp hv).2)
      (fun u hu v hv => hRa u (mem_inter.mp hu).2 v (mem_inter.mp hv).2)
      (fun u hu v hv => hRb u (mem_inter.mp hu).2 v (mem_inter.mp hv).2)
      (fun u hu v hv => hBa u (mem_inter.mp hu).2 v (mem_inter.mp hv).2)
      (fun u hu v hv => hBb u (mem_inter.mp hu).2 v (mem_inter.mp hv).2)
      (hH_split.symm ▸ hQmiss) (fun h hh => hHdegQ h (hH_split ▸ hh))
      (hH_split.symm ▸ hPdegR) (fun h hh => hHdegP h (hH_split ▸ hh))
      hnoR' hnoB'
  have hH12_sum : (H ∩ L1).card + (H ∩ L2).card = H.card := by
    rw [← card_union_of_disjoint (hL12.mono inter_subset_right inter_subset_right)]
    congr 1; ext x; simp only [mem_union, mem_inter]
    exact ⟨fun h => h.elim And.left And.left, fun hx => (mem_union.mp (hH_L hx)).imp (And.intro hx) (And.intro hx)⟩
  by_cases h14 : 4 ≤ (H ∩ L1).card
  · exact hfin_sym L1 L2 hL12 rfl hL2 hL_cov hnoR1 hnoR2 hnoB1 hnoB2 h14
  · exact hfin_sym L2 L1 hL12.symm (union_comm L2 L1) hL1
      (fun a ha b hb => (hL_cov b hb a ha).imp SimpleGraph.Adj.symm SimpleGraph.Adj.symm)
      hnoR2 hnoR1 hnoB2 hnoB1 (by omega)

/-- **Split Majority Case (§4.1.3, lines 1188-1260):**
    Given `Rows = insert z (D0 ∪ E0)` (`|D0| = |E0| = 4`, disjoint) and majority-red family
    `A ⊆ L1 ∪ L2` (`|A| >= 6`) split between `insert z D0` and `insert z E0` (each occurring
    `>= 2` times), derives a contradiction from `¬ C_{12} ⊑ R` and `¬ C_{12} ⊑ B`. -/
private lemma split_majority_case {R B : SimpleGraph V} (hRB : Disjoint R B)
    {Rows D0 E0 L1 L2 A : Finset V} {z : V}
    (hRows : Rows.card = 9)
    (hD0sub : D0 ⊆ Rows) (hE0sub : E0 ⊆ Rows) (hzRows : z ∈ Rows)
    (hD0 : D0.card = 4) (hE0 : E0.card = 4)
    (hD0E0 : Disjoint D0 E0) (hzD0 : z ∉ D0) (hzE0 : z ∉ E0)
    (hL1 : 4 ≤ L1.card) (hL2 : 4 ≤ L2.card) (hLsum : L1.card + L2.card = 11)
    (hT : CompleteTripartiteOn R B Rows L1 L2)
    (hnoR1 : ∀ u ∈ L1, ∀ v ∈ L1, ¬ R.Adj u v) (hnoR2 : ∀ u ∈ L2, ∀ v ∈ L2, ¬ R.Adj u v)
    (hnoB1 : ∀ u ∈ L1, ∀ v ∈ L1, ¬ B.Adj u v) (hnoB2 : ∀ u ∈ L2, ∀ v ∈ L2, ¬ B.Adj u v)
    (hAsub : A ⊆ L1 ∪ L2) (hA6 : 6 ≤ A.card)
    (hAsplit : ∀ a ∈ A, Rows.filter (R.Adj a) = insert z D0 ∨ Rows.filter (R.Adj a) = insert z E0)
    (hAD_ge2 : 2 ≤ (A.filter fun a => Rows.filter (R.Adj a) = insert z D0).card)
    (hAE_ge2 : 2 ≤ (A.filter fun a => Rows.filter (R.Adj a) = insert z E0).card)
    (hnoR : ¬ (cycleGraph 12 ⊑ R)) (hnoB : ¬ (cycleGraph 12 ⊑ B)) :
    False := by
  set L := L1 ∪ L2
  have hL12 : Disjoint L1 L2 := hT.2.2.1
  have hLcard : L.card = 11 := by rw [card_union_of_disjoint hL12]; omega
  have hRL_disj : Disjoint Rows L := disjoint_union_right.mpr ⟨hT.1, hT.2.1⟩
  have hRL_cov : ∀ r ∈ Rows, ∀ y ∈ L, R.Adj r y ∨ B.Adj r y := fun r hr y hy => by
    rcases mem_union.mp hy with h1 | h2
    · exact hT.2.2.2.1 r hr y h1
    · exact hT.2.2.2.2.1 r hr y h2
  have hRows_eq : insert z (D0 ∪ E0) = Rows := by
    apply eq_of_subset_of_card_le (insert_subset hzRows (union_subset hD0sub hE0sub))
    rw [card_insert_of_notMem (by simp [hzD0, hzE0]), card_union_of_disjoint hD0E0, hD0, hE0, hRows]
  -- 1. No label `v ∈ L` meets BOTH `D0` and `E0` in red (via `split_bridge_cycle`)!
  let AD0 := A.filter fun a => Rows.filter (R.Adj a) = insert z D0
  let AE0 := A.filter fun a => Rows.filter (R.Adj a) = insert z E0
  have hAD0E0_disj : Disjoint AD0 AE0 := by
    rw [Finset.disjoint_left]; intro a h1 h2
    have hEq : insert z D0 = insert z E0 := (mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2
    obtain ⟨d, hd⟩ := card_pos.mp (by omega : 0 < D0.card)
    have hd_in : d ∈ insert z E0 := hEq ▸ mem_insert_of_mem hd
    rcases mem_insert.mp hd_in with rfl | hdE
    · exact hzD0 hd
    · exact Finset.disjoint_left.mp hD0E0 hd hdE
  have hAD0E0_sum : AD0.card + AE0.card = A.card := by
    rw [← card_union_of_disjoint hAD0E0_disj]
    congr 1; ext a; simp only [AD0, AE0, mem_union, mem_filter]
    exact ⟨fun h => h.elim And.left And.left, fun ha => (hAsplit a ha).imp (And.intro ha) (And.intro ha)⟩
  have hno_both : ∀ v ∈ L, ¬ ((∃ d ∈ D0, R.Adj v d) ∧ (∃ e ∈ E0, R.Adj v e)) := by
    rintro v hvL ⟨⟨d, hd, hRvd⟩, ⟨e, he, hRve⟩⟩
    have hv_not_AD : v ∉ AD0 := fun hm => by
      have hEq := (mem_filter.mp hm).2
      have he_in : e ∈ insert z D0 := hEq ▸ mem_filter.mpr ⟨hE0sub he, hRve⟩
      rcases mem_insert.mp he_in with rfl | heD; exact hzE0 he; exact Finset.disjoint_left.mp hD0E0 heD he
    have hv_not_AE : v ∉ AE0 := fun hm => by
      have hEq := (mem_filter.mp hm).2
      have hd_in : d ∈ insert z E0 := hEq ▸ mem_filter.mpr ⟨hD0sub hd, hRvd⟩
      rcases mem_insert.mp hd_in with rfl | hdE; exact hzD0 hd; exact Finset.disjoint_left.mp hD0E0 hd hdE
    let k1 : ℕ := if 3 ≤ AD0.card then 3 else 2
    let k2 : ℕ := 5 - k1
    have hk1_le : k1 ≤ AD0.card := by dsimp only [k1]; split_ifs <;> omega
    have hk2_le : k2 ≤ AE0.card := by dsimp only [k1, k2]; split_ifs <;> omega
    obtain ⟨S1, hS1sub, hS1card⟩ := exists_subset_card_eq hk1_le
    obtain ⟨S2, hS2sub, hS2card⟩ := exists_subset_card_eq hk2_le
    have hS1_pos : 1 ≤ S1.card := by rw [hS1card]; dsimp only [k1]; split_ifs <;> omega
    have hS2_pos : 1 ≤ S2.card := by rw [hS2card]; dsimp only [k1, k2]; split_ifs <;> omega
    have hS_sum : S1.card + S2.card = 5 := by rw [hS1card, hS2card]; dsimp only [k1, k2]; split_ifs <;> omega
    exact hnoR (split_bridge_cycle hD0 hE0 hD0E0 hzD0 hzE0
      (hAD0E0_disj.mono hS1sub hS2sub) hS1_pos hS2_pos hS_sum
      (by rw [hRows_eq]; exact hRL_disj.mono_right (insert_subset hvL
        (union_subset ((hS1sub.trans (filter_subset _ _)).trans hAsub) ((hS2sub.trans (filter_subset _ _)).trans hAsub))))
      (fun h => hv_not_AD (hS1sub h)) (fun h => hv_not_AE (hS2sub h))
      (fun s hs r hr => (mem_filter.mp ((mem_filter.mp (hS1sub hs)).2.symm ▸ hr)).2)
      (fun s hs r hr => (mem_filter.mp ((mem_filter.mp (hS2sub hs)).2.symm ▸ hr)).2)
      hd he hRvd hRve)
  -- 2. Symmetric worker given wings `(D, E)` with `|F_D| >= |F_E|`:
  have hrun_oriented : ∀ (D E AD AE : Finset V),
      D ⊆ Rows → E ⊆ Rows → D.card = 4 → E.card = 4 →
      Disjoint D E → z ∉ D → z ∉ E → insert z (D ∪ E) = Rows →
      AD ⊆ L → AE ⊆ L → 2 ≤ AD.card → 2 ≤ AE.card →
      (∀ a ∈ AD, ∀ r ∈ insert z D, R.Adj a r) →
      (∀ a ∈ AE, ∀ r ∈ insert z E, R.Adj a r) →
      (∀ v ∈ L, ¬ ((∃ d ∈ D, R.Adj v d) ∧ (∃ e ∈ E, R.Adj v e))) →
      (L.filter fun v => ∃ e ∈ E, R.Adj v e).card ≤ (L.filter fun v => ∃ d ∈ D, R.Adj v d).card →
      False := by
    intro D E AD AE hDsub hEsub hD4 hE4 hDE hzD hzE hRowsDE hAD_L hAE_L hAD2 hAE2
      hAD_full hAE_full hno_bothDE hFD_ge_FE
    let FD := L.filter fun v => ∃ d ∈ D, R.Adj v d
    let FE := L.filter fun v => ∃ e ∈ E, R.Adj v e
    have hFDFE_disj : Disjoint FD FE := by
      rw [Finset.disjoint_left]; intro v h1 h2
      exact hno_bothDE v (mem_filter.mp h1).1 ⟨(mem_filter.mp h1).2, (mem_filter.mp h2).2⟩
    set W := FE
    set X := L \ W
    have hXW : Disjoint X W := disjoint_sdiff_self_left
    have hW_sub : W ⊆ L := filter_subset _ _
    have hX_sub : X ⊆ L := sdiff_subset
    have hXW_eq : X ∪ W = L := sdiff_union_of_subset hW_sub
    have hXW_sum : X.card + W.card = 11 := by rw [← card_union_of_disjoint hXW, hXW_eq, hLcard]
    have hAE_sub_W : AE ⊆ W := fun a ha => by
      obtain ⟨e, he⟩ := card_pos.mp (by omega : 0 < E.card)
      exact mem_filter.mpr ⟨hAE_L ha, e, he, hAE_full a ha e (mem_insert_of_mem he)⟩
    have hFD_sub_X : FD ⊆ X := fun v hv =>
      mem_sdiff.mpr ⟨(mem_filter.mp hv).1, fun hvW => Finset.disjoint_left.mp hFDFE_disj hv hvW⟩
    have hW_ge2 : 2 ≤ W.card := hAE2.trans (card_le_card hAE_sub_W)
    have hX_ge_W : W.card ≤ X.card := hFD_ge_FE.trans (card_le_card hFD_sub_X)
    have hX_ge6 : 6 ≤ X.card := by omega
    -- Opposite wings are FULL BLUE!
    have hXE_blue : ∀ x ∈ X, ∀ e ∈ E, B.Adj x e := fun x hx e he => by
      have hnR : ¬ R.Adj x e := fun hR => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨hX_sub hx, e, he, hR⟩)
      exact ((hRL_cov e (hEsub he) x (hX_sub hx)).resolve_left (fun h => hnR h.symm)).symm
    have hWD_blue : ∀ w ∈ W, ∀ d ∈ D, B.Adj w d := fun w hw d hd => by
      have hnR : ¬ R.Adj w d := fun hR => hno_bothDE w (hW_sub hw) ⟨⟨d, hd, hR⟩, (mem_filter.mp hw).2⟩
      exact ((hRL_cov d (hDsub hd) w (hW_sub hw)).resolve_left (fun h => hnR h.symm)).symm
    -- Disjointness helpers between `X, W, D, E`:
    have hXD : Disjoint X D := hRL_disj.symm.mono hX_sub hDsub
    have hXE : Disjoint X E := hRL_disj.symm.mono hX_sub hEsub
    have hWD : Disjoint W D := hRL_disj.symm.mono hW_sub hDsub
    have hWE : Disjoint W E := hRL_disj.symm.mono hW_sub hEsub
    -- 3. Blue own-wing incidences globally form a star!
    let Eown (v r : V) : Prop := (v ∈ X ∧ r ∈ D ∧ B.Adj v r) ∨ (v ∈ W ∧ r ∈ E ∧ B.Adj v r)
    have hown_no_disj : ∀ v1 ∈ L, ∀ v2 ∈ L, v1 ≠ v2 → ∀ r1 ∈ D ∪ E, ∀ r2 ∈ D ∪ E, r1 ≠ r2 →
        ¬ (Eown v1 r1 ∧ Eown v2 r2) := by
      intro v1 _ v2 _ hv12 r1 _ r2 _ hr12 ⟨h1, h2⟩
      have hcross_B : ∀ x1 d1 w1 e1, x1 ∈ X → d1 ∈ D → B.Adj x1 d1 → w1 ∈ W → e1 ∈ E → B.Adj w1 e1 → False := by
        intro x1 d1 w1 e1 hx1 hd1 hB1 hw1 he1 hB2
        -- `w1 ∉ AE` (since `AE` is full red to `E`), so `W.card >= 3`!
        have hw1_not_AE : w1 ∉ AE := fun hAE =>
          hRB.le_bot (⟨hAE_full w1 hAE e1 (mem_insert_of_mem he1), hB2⟩ : (R ⊓ B).Adj w1 e1)
        have hW3 : 3 ≤ W.card := by
          have hsub : insert w1 AE ⊆ W := insert_subset hw1 hAE_sub_W
          have hle := card_le_card hsub; rw [card_insert_of_notMem hw1_not_AE] at hle; omega
        obtain ⟨x2, x3, hx2M, hx3M, hx23⟩ := extract_two (by rw [card_erase_of_mem hx1]; omega : 2 ≤ (X.erase x1).card)
        have hx2 := erase_subset _ _ hx2M; have hx21 := (mem_erase.mp hx2M).1
        have hx3 := erase_subset _ _ hx3M; have hx31 := (mem_erase.mp hx3M).1
        obtain ⟨e2, e3, he2M, he3M, he23⟩ := extract_two (by rw [card_erase_of_mem he1, hE4]; omega : 2 ≤ (E.erase e1).card)
        have he2 := erase_subset _ _ he2M; have he21 := (mem_erase.mp he2M).1
        have he3 := erase_subset _ _ he3M; have he31 := (mem_erase.mp he3M).1
        obtain ⟨w2, w3, hw2M, hw3M, hw23⟩ := extract_two (by rw [card_erase_of_mem hw1]; omega : 2 ≤ (W.erase w1).card)
        have hw2 := erase_subset _ _ hw2M; have hw21 := (mem_erase.mp hw2M).1
        have hw3 := erase_subset _ _ hw3M; have hw31 := (mem_erase.mp hw3M).1
        obtain ⟨d2, d3, hd2M, hd3M, hd23⟩ := extract_two (by rw [card_erase_of_mem hd1, hD4]; omega : 2 ≤ (D.erase d1).card)
        have hd2 := erase_subset _ _ hd2M; have hd21 := (mem_erase.mp hd2M).1
        have hd3 := erase_subset _ _ hd3M; have hd31 := (mem_erase.mp hd3M).1
        have dXW : ∀ a ∈ X, ∀ b ∈ W, a ≠ b := fun a ha b hb h => Finset.disjoint_left.mp hXW ha (h ▸ hb)
        have dDE : ∀ a ∈ D, ∀ b ∈ E, a ≠ b := fun a ha b hb h => Finset.disjoint_left.mp hDE ha (h ▸ hb)
        have dXD' : ∀ a ∈ X, ∀ b ∈ D, a ≠ b := fun a ha b hb h => Finset.disjoint_left.mp hXD ha (h ▸ hb)
        have dXE' : ∀ a ∈ X, ∀ b ∈ E, a ≠ b := fun a ha b hb h => Finset.disjoint_left.mp hXE ha (h ▸ hb)
        have dWD' : ∀ a ∈ W, ∀ b ∈ D, a ≠ b := fun a ha b hb h => Finset.disjoint_left.mp hWD ha (h ▸ hb)
        have dWE' : ∀ a ∈ W, ∀ b ∈ E, a ≠ b := fun a ha b hb h => Finset.disjoint_left.mp hWE ha (h ▸ hb)
        let C : List V := [x1, e2, x2, e3, x3, e1, w1, d3, w3, d2, w2, d1]
        have hnd : C.Nodup := by
          simp only [C, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
          refine ⟨⟨dXE' _ hx1 _ he2, hx21.symm, dXE' _ hx1 _ he3, hx31.symm, dXE' _ hx1 _ he1,
              dXW _ hx1 _ hw1, dXD' _ hx1 _ hd3, dXW _ hx1 _ hw3, dXD' _ hx1 _ hd2, dXW _ hx1 _ hw2, dXD' _ hx1 _ hd1⟩,
            ⟨(dXE' _ hx2 _ he2).symm, he23, (dXE' _ hx3 _ he2).symm, he21,
              (dWE' _ hw1 _ he2).symm, (dDE _ hd3 _ he2).symm, (dWE' _ hw3 _ he2).symm, (dDE _ hd2 _ he2).symm, (dWE' _ hw2 _ he2).symm, (dDE _ hd1 _ he2).symm⟩,
            ⟨dXE' _ hx2 _ he3, hx23, dXE' _ hx2 _ he1,
              dXW _ hx2 _ hw1, dXD' _ hx2 _ hd3, dXW _ hx2 _ hw3, dXD' _ hx2 _ hd2, dXW _ hx2 _ hw2, dXD' _ hx2 _ hd1⟩,
            ⟨(dXE' _ hx3 _ he3).symm, he31, (dWE' _ hw1 _ he3).symm, (dDE _ hd3 _ he3).symm,
              (dWE' _ hw3 _ he3).symm, (dDE _ hd2 _ he3).symm, (dWE' _ hw2 _ he3).symm, (dDE _ hd1 _ he3).symm⟩,
            ⟨dXE' _ hx3 _ he1, dXW _ hx3 _ hw1, dXD' _ hx3 _ hd3, dXW _ hx3 _ hw3, dXD' _ hx3 _ hd2, dXW _ hx3 _ hw2, dXD' _ hx3 _ hd1⟩,
            ⟨(dWE' _ hw1 _ he1).symm, (dDE _ hd3 _ he1).symm, (dWE' _ hw3 _ he1).symm, (dDE _ hd2 _ he1).symm, (dWE' _ hw2 _ he1).symm, (dDE _ hd1 _ he1).symm⟩,
            ⟨dWD' _ hw1 _ hd3, hw31.symm, dWD' _ hw1 _ hd2, hw21.symm, dWD' _ hw1 _ hd1⟩,
            ⟨(dWD' _ hw3 _ hd3).symm, hd23.symm, (dWD' _ hw2 _ hd3).symm, hd31⟩,
            ⟨dWD' _ hw3 _ hd2, hw23.symm, dWD' _ hw3 _ hd1⟩,
            ⟨(dWD' _ hw2 _ hd2).symm, hd21⟩,
            dWD' _ hw2 _ hd1⟩
        have hch : C.IsChain B.Adj := by
          simp only [C, List.isChain_cons_cons, List.isChain_singleton, and_true]
          exact ⟨hXE_blue x1 hx1 e2 he2, (hXE_blue x2 hx2 e2 he2).symm, hXE_blue x2 hx2 e3 he3,
            (hXE_blue x3 hx3 e3 he3).symm, hXE_blue x3 hx3 e1 he1, hB2.symm,
            hWD_blue w1 hw1 d3 hd3, (hWD_blue w3 hw3 d3 hd3).symm, hWD_blue w3 hw3 d2 hd2,
            (hWD_blue w2 hw2 d2 hd2).symm, hWD_blue w2 hw2 d1 hd1⟩
        exact hnoB (cycle12_of_list C rfl hnd hch hB1.symm)
      rcases h1 with ⟨hx1, hd1, hB1⟩ | ⟨hw1, he1, hB1⟩ <;> rcases h2 with ⟨hx2, hd2, hB2⟩ | ⟨hw2, he2, hB2⟩
      · exact hnoB (split_blue_same_wing_c12 hD4 hE4 hXW hDE hXD hXE hWD hWE hXE_blue hWD_blue
          (Or.inr ⟨by omega, hW_ge2⟩) hx1 hx2 hv12 hd1 hd2 hr12 hB1 hB2)
      · exact hcross_B v1 r1 v2 r2 hx1 hd1 hB1 hw2 he2 hB2
      · exact hcross_B v2 r2 v1 r1 hx2 hd2 hB2 hw1 he1 hB1
      · -- Both in `W × E`: `v1, v2 ∉ AE`, so `W.card >= 4 >= 3` and `X.card >= 6 >= 3`!
        have hv1_not : v1 ∉ AE := fun hAE =>
          hRB.le_bot (⟨hAE_full v1 hAE r1 (mem_insert_of_mem he1), hB1⟩ : (R ⊓ B).Adj v1 r1)
        have hv2_not : v2 ∉ AE := fun hAE =>
          hRB.le_bot (⟨hAE_full v2 hAE r2 (mem_insert_of_mem he2), hB2⟩ : (R ⊓ B).Adj v2 r2)
        have hW3 : 3 ≤ W.card := by
          have hsub : insert v1 AE ⊆ W := insert_subset hw1 hAE_sub_W
          have hle := card_le_card hsub; rw [card_insert_of_notMem hv1_not] at hle; omega
        exact hnoB (split_blue_same_wing_c12 hE4 hD4 hXW.symm hDE.symm hWE hWD hXE hXD hWD_blue hXE_blue
          (Or.inl ⟨hW3, by omega⟩) hw1 hw2 hv12 he1 he2 hr12 hB1 hB2)
    -- **Case 1 of §4.1.3: `3 <= W.card` (lines 1212-1223):**
    by_cases hW3 : 3 ≤ W.card
    · -- Helper: two disjoint blue edges between `X` and `W` ALWAYS give a blue `C_{12}`!
      have hB_cross_contra : ∀ x1 x2 w1 w2, x1 ∈ X → x2 ∈ X → x1 ≠ x2 → w1 ∈ W → w2 ∈ W → w1 ≠ w2 →
          B.Adj x1 w1 → B.Adj x2 w2 → False := fun x1 x2 w1 w2 hx1 hx2 hx12 hw1 hw2 hw12 hB1 hB2 => by
        obtain ⟨e1, he1⟩ := card_pos.mp (by omega : 0 < E.card)
        exact hnoB (split_cross_6_4_c12 (by omega) hW3 (by omega) (by omega) hXW hDE.symm hXE hXD hWE hWD
          hx1 hx2 hx12 hw1 hw2 hw12 he1 (hXE_blue x1 hx1 e1 he1) (fun x hx _ e he => hXE_blue x hx e he)
          hWD_blue hB1 hB2)
      -- Helper: given `X' ⊆ X` (`|X'| >= 4`, `|X \ X'| <= 1`), there exist two disjoint same-colour edges in `X' × W`!
      have hex_same_color : ∀ X' ⊆ X, 4 ≤ X'.card → (X \ X').card ≤ 1 →
          (∃ x1 x2 w1 w2, x1 ∈ X' ∧ x2 ∈ X' ∧ x1 ≠ x2 ∧ w1 ∈ W ∧ w2 ∈ W ∧ w1 ≠ w2 ∧ R.Adj x1 w1 ∧ R.Adj x2 w2) := by
        intro X' hX'sub hX'4 hXX'1
        have hX'W_disj : Disjoint X' W := hXW.mono_left hX'sub
        have hL_diff : (L \ (X' ∪ W)).card ≤ 1 := by
          have hsub : L \ (X' ∪ W) ⊆ X \ X' := fun v hv => by
            obtain ⟨hvL, hvn⟩ := mem_sdiff.mp hv
            have hvXW : v ∈ X ∪ W := hXW_eq.symm ▸ hvL
            rcases mem_union.mp hvXW with hvX | hvW
            · exact mem_sdiff.mpr ⟨hvX, fun h => hvn (mem_union_left _ h)⟩
            · exact (hvn (mem_union_right _ hvW)).elim
          exact (card_le_card hsub).trans hXX'1
        have hL1_3 : 3 ≤ ((X' ∪ W) ∩ L1).card := by
          have hsub : L1 \ ((X' ∪ W) ∩ L1) ⊆ L \ (X' ∪ W) := fun v hv =>
            mem_sdiff.mpr ⟨mem_union_left _ (mem_sdiff.mp hv).1, fun h => (mem_sdiff.mp hv).2 (mem_inter.mpr ⟨h, (mem_sdiff.mp hv).1⟩)⟩
          have hsd := card_sdiff_add_card_eq_card (show (X' ∪ W) ∩ L1 ⊆ L1 from inter_subset_right)
          have hle := (card_le_card hsub).trans hL_diff; omega
        have hL2_3 : 3 ≤ ((X' ∪ W) ∩ L2).card := by
          have hsub : L2 \ ((X' ∪ W) ∩ L2) ⊆ L \ (X' ∪ W) := fun v hv =>
            mem_sdiff.mpr ⟨mem_union_right _ (mem_sdiff.mp hv).1, fun h => (mem_sdiff.mp hv).2 (mem_inter.mpr ⟨h, (mem_sdiff.mp hv).1⟩)⟩
          have hsd := card_sdiff_add_card_eq_card (show (X' ∪ W) ∩ L2 ⊆ L2 from inter_subset_right)
          have hle := (card_le_card hsub).trans hL_diff; omega
        obtain ⟨a1, a2, a3, b1, b2, b3, ha1, ha2, ha3, hb1, hb2, hb3, h12a, h13a, h23a, h12b, h13b, h23b, hc1, hc2, hc3⟩ :=
          cross_matching_three hL12 hX'W_disj (hX'sub.trans hX_sub) hW_sub (by omega) hW3 hL1_3 hL2_3
        have hcov_p : ∀ a b, ((a ∈ L1 ∧ b ∈ L2) ∨ (a ∈ L2 ∧ b ∈ L1)) → R.Adj a b ∨ B.Adj a b := fun a b h => by
          rcases h with ⟨h1, h2⟩ | ⟨h2, h1⟩
          · exact hT.2.2.2.2.2 a h1 b h2
          · exact (hT.2.2.2.2.2 b h1 a h2).imp SimpleGraph.Adj.symm SimpleGraph.Adj.symm
        rcases three_matching_two_same_color ha1 ha2 ha3 hb1 hb2 hb3 h12a h13a h23a h12b h13b h23b
            (hcov_p _ _ hc1) (hcov_p _ _ hc2) (hcov_p _ _ hc3) with hR | ⟨x1, x2, w1, w2, hx1, hx2, hx12, hw1, hw2, hw12, hB1, hB2⟩
        · exact hR
        · exact (hB_cross_contra x1 x2 w1 w2 (hX'sub hx1) (hX'sub hx2) hx12 hw1 hw2 hw12 hB1 hB2).elim
      -- Now dispatch on the global star of `Eown`!
      rcases bip_no_two_disjoint_is_star hown_no_disj with hempty | ⟨v0, hv0L, hallV⟩ | ⟨r0, hr0DE, hallR⟩
      · -- No own-wing blue edges at all: `X × D` and `W × E` are BOTH full red!
        obtain ⟨x1, x2, w1, w2, hx1, hx2, hx12, hw1, hw2, hw12, hR1, hR2⟩ :=
          hex_same_color X (Subset.refl _) (by omega) (by simp)
        obtain ⟨d1, hd1⟩ := card_pos.mp (by omega : 0 < D.card)
        have hXD_red : ∀ x ∈ X, ∀ d ∈ D, R.Adj x d := fun x hx d hd =>
          ((hRL_cov d (hDsub hd) x (hX_sub hx)).resolve_right fun hB => hempty x (hX_sub hx) d (mem_union_left _ hd) (Or.inl ⟨hx, hd, hB.symm⟩)).symm
        have hWE_red : ∀ w ∈ W, ∀ e ∈ E, R.Adj w e := fun w hw e he =>
          ((hRL_cov e (hEsub he) w (hW_sub hw)).resolve_right fun hB => hempty w (hW_sub hw) e (mem_union_right _ he) (Or.inr ⟨hw, he, hB.symm⟩)).symm
        exact hnoR (split_cross_6_4_c12 (by omega) hW3 (by omega) (by omega) hXW hDE hXD hXE hWD hWE
          hx1 hx2 hx12 hw1 hw2 hw12 hd1 (hXD_red x1 hx1 d1 hd1) (fun x hx _ d hd => hXD_red x hx d hd) hWE_red hR1 hR2)
      · -- Star at a label `v0 ∈ L = X ∪ W`!
        rcases mem_union.mp (hXW_eq.symm ▸ hv0L) with hv0X | hv0W
        · -- Star at `v0 ∈ X`: `W × E` is full red, and `(X \ {v0}) × D` is full red!
          have hWE_red : ∀ w ∈ W, ∀ e ∈ E, R.Adj w e := fun w hw e he =>
            ((hRL_cov e (hEsub he) w (hW_sub hw)).resolve_right fun hB =>
              Finset.disjoint_left.mp hXW hv0X ((hallV w (hW_sub hw) e (mem_union_right _ he) (Or.inr ⟨hw, he, hB.symm⟩)) ▸ hw)).symm
          have hXD_red : ∀ x ∈ X, x ≠ v0 → ∀ d ∈ D, R.Adj x d := fun x hx hne d hd =>
            ((hRL_cov d (hDsub hd) x (hX_sub hx)).resolve_right fun hB =>
              hne (hallV x (hX_sub hx) d (mem_union_left _ hd) (Or.inl ⟨hx, hd, hB.symm⟩))).symm
          -- Simply drop `v0` (`X' = X.erase v0` has card `>= 5 >= 4` and `(X \ X').card = 1`)!
          have hX'4 : 4 ≤ (X.erase v0).card := by rw [card_erase_of_mem hv0X]; omega
          have hXX'1 : (X \ X.erase v0).card ≤ 1 := by
            have hsub : X \ X.erase v0 ⊆ {v0} := fun x hx => by
              rw [mem_singleton]; by_contra hne; exact (mem_sdiff.mp hx).2 (mem_erase.mpr ⟨hne, (mem_sdiff.mp hx).1⟩)
            exact (card_le_card hsub).trans (by simp)
          obtain ⟨x1, x2, w1, w2, hx1, hx2, hx12, hw1, hw2, hw12, hR1, hR2⟩ :=
            hex_same_color (X.erase v0) (erase_subset _ _) hX'4 hXX'1
          obtain ⟨d1, hd1⟩ := card_pos.mp (by omega : 0 < D.card)
          exact hnoR (split_cross_6_4_c12 hX'4 hW3 (by omega) (by omega)
            (hXW.mono_left (erase_subset _ _)) hDE (hXD.mono_left (erase_subset _ _))
            (hXE.mono_left (erase_subset _ _)) hWD hWE
            hx1 hx2 hx12 hw1 hw2 hw12 hd1 (hXD_red x1 (erase_subset _ _ hx1) (mem_erase.mp hx1).1 d1 hd1)
            (fun x hx _ d hd => hXD_red x (erase_subset _ _ hx) (mem_erase.mp hx).1 d hd) hWE_red hR1 hR2)
        · -- Star at `v0 ∈ W`: `X × D` is full red, `(W \ {v0}) × E` is full red, and `v0 ∈ W = FE` sees some `e0 ∈ E` in red!
          have hXD_red : ∀ x ∈ X, ∀ d ∈ D, R.Adj x d := fun x hx d hd =>
            ((hRL_cov d (hDsub hd) x (hX_sub hx)).resolve_right fun hB =>
              Finset.disjoint_left.mp hXW hx ((hallV x (hX_sub hx) d (mem_union_left _ hd) (Or.inl ⟨hx, hd, hB.symm⟩)) ▸ hv0W)).symm
          have hWE_red : ∀ w ∈ W, w ≠ v0 → ∀ e ∈ E, R.Adj w e := fun w hw hne e he =>
            ((hRL_cov e (hEsub he) w (hW_sub hw)).resolve_right fun hB =>
              hne (hallV w (hW_sub hw) e (mem_union_right _ he) (Or.inr ⟨hw, he, hB.symm⟩))).symm
          obtain ⟨e0, he0E, hRv0e0⟩ := (mem_filter.mp hv0W).2
          obtain ⟨x1, x2, w1, w2, hx1, hx2, hx12, hw1, hw2, hw12, hR1, hR2⟩ :=
            hex_same_color X (Subset.refl _) (by omega) (by simp)
          -- Both `w1` and `w2` see `e0` in red!
          have hRw1e0 : R.Adj w1 e0 := by
            by_cases h : w1 = v0; exact h ▸ hRv0e0; exact hWE_red w1 hw1 h e0 he0E
          have hRw2e0 : R.Adj w2 e0 := by
            by_cases h : w2 = v0; exact h ▸ hRv0e0; exact hWE_red w2 hw2 h e0 he0E
          -- Build the explicit 8+2+2 red 12-cycle: `x1 - d1 - x3 - d2 - x4 - d3 - x5 - d4 - x2 - w2 - e0 - w1 - x1`!
          obtain ⟨x3, x4, x5, hx3M, hx4M, hx5M, hx34, hx35, hx45⟩ := extract_three (by
            rw [card_erase_of_mem (mem_erase.mpr ⟨hx12.symm, hx2⟩), card_erase_of_mem hx1]; omega
            : 3 ≤ ((X.erase x1).erase x2).card)
          have hx3 := erase_subset _ _ (erase_subset _ _ hx3M)
          have hx31 := (mem_erase.mp (erase_subset _ _ hx3M)).1; have hx32 := (mem_erase.mp hx3M).1
          have hx4 := erase_subset _ _ (erase_subset _ _ hx4M)
          have hx41 := (mem_erase.mp (erase_subset _ _ hx4M)).1; have hx42 := (mem_erase.mp hx4M).1
          have hx5 := erase_subset _ _ (erase_subset _ _ hx5M)
          have hx51 := (mem_erase.mp (erase_subset _ _ hx5M)).1; have hx52 := (mem_erase.mp hx5M).1
          obtain ⟨d1, d2, d3, d4, hd1, hd2, hd3, hd4, hd12, hd13, hd14, hd23, hd24, hd34⟩ :=
            extract_four (by omega : 4 ≤ D.card)
          have dXW : ∀ a ∈ X, ∀ b ∈ W, a ≠ b := fun a ha b hb h => Finset.disjoint_left.mp hXW ha (h ▸ hb)
          have dDE : ∀ a ∈ D, ∀ b ∈ E, a ≠ b := fun a ha b hb h => Finset.disjoint_left.mp hDE ha (h ▸ hb)
          have dXD' : ∀ a ∈ X, ∀ b ∈ D, a ≠ b := fun a ha b hb h => Finset.disjoint_left.mp hXD ha (h ▸ hb)
          have dXE' : ∀ a ∈ X, ∀ b ∈ E, a ≠ b := fun a ha b hb h => Finset.disjoint_left.mp hXE ha (h ▸ hb)
          have dWD' : ∀ a ∈ W, ∀ b ∈ D, a ≠ b := fun a ha b hb h => Finset.disjoint_left.mp hWD ha (h ▸ hb)
          have dWE' : ∀ a ∈ W, ∀ b ∈ E, a ≠ b := fun a ha b hb h => Finset.disjoint_left.mp hWE ha (h ▸ hb)
          let C : List V := [x1, d1, x3, d2, x4, d3, x5, d4, x2, w2, e0, w1]
          have hnd : C.Nodup := by
            simp only [C, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
            refine ⟨⟨dXD' _ hx1 _ hd1, hx31.symm, dXD' _ hx1 _ hd2, hx41.symm, dXD' _ hx1 _ hd3, hx51.symm,
                dXD' _ hx1 _ hd4, hx12, dXW _ hx1 _ hw2, dXE' _ hx1 _ he0E, dXW _ hx1 _ hw1⟩,
              ⟨(dXD' _ hx3 _ hd1).symm, hd12, (dXD' _ hx4 _ hd1).symm, hd13, (dXD' _ hx5 _ hd1).symm, hd14,
                (dXD' _ hx2 _ hd1).symm, (dWD' _ hw2 _ hd1).symm, dDE _ hd1 _ he0E, (dWD' _ hw1 _ hd1).symm⟩,
              ⟨dXD' _ hx3 _ hd2, hx34, dXD' _ hx3 _ hd3, hx35, dXD' _ hx3 _ hd4, hx32,
                dXW _ hx3 _ hw2, dXE' _ hx3 _ he0E, dXW _ hx3 _ hw1⟩,
              ⟨(dXD' _ hx4 _ hd2).symm, hd23, (dXD' _ hx5 _ hd2).symm, hd24,
                (dXD' _ hx2 _ hd2).symm, (dWD' _ hw2 _ hd2).symm, dDE _ hd2 _ he0E, (dWD' _ hw1 _ hd2).symm⟩,
              ⟨dXD' _ hx4 _ hd3, hx45, dXD' _ hx4 _ hd4, hx42, dXW _ hx4 _ hw2, dXE' _ hx4 _ he0E, dXW _ hx4 _ hw1⟩,
              ⟨(dXD' _ hx5 _ hd3).symm, hd34, (dXD' _ hx2 _ hd3).symm, (dWD' _ hw2 _ hd3).symm, dDE _ hd3 _ he0E, (dWD' _ hw1 _ hd3).symm⟩,
              ⟨dXD' _ hx5 _ hd4, hx52, dXW _ hx5 _ hw2, dXE' _ hx5 _ he0E, dXW _ hx5 _ hw1⟩,
              ⟨(dXD' _ hx2 _ hd4).symm, (dWD' _ hw2 _ hd4).symm, dDE _ hd4 _ he0E, (dWD' _ hw1 _ hd4).symm⟩,
              ⟨dXW _ hx2 _ hw2, dXE' _ hx2 _ he0E, dXW _ hx2 _ hw1⟩,
              ⟨dWE' _ hw2 _ he0E, hw12.symm⟩,
              (dWE' _ hw1 _ he0E).symm⟩
          have hch : C.IsChain R.Adj := by
            simp only [C, List.isChain_cons_cons, List.isChain_singleton, and_true]
            exact ⟨hXD_red x1 hx1 d1 hd1, (hXD_red x3 hx3 d1 hd1).symm, hXD_red x3 hx3 d2 hd2,
              (hXD_red x4 hx4 d2 hd2).symm, hXD_red x4 hx4 d3 hd3, (hXD_red x5 hx5 d3 hd3).symm,
              hXD_red x5 hx5 d4 hd4, (hXD_red x2 hx2 d4 hd4).symm, hR2, hRw2e0, hRw1e0.symm⟩
          exact hnoR (cycle12_of_list C rfl hnd hch hR1.symm)
      · -- Star at a row `r0 ∈ D ∪ E`: drop `r0`, retaining `D' ⊆ D` (`|D'| >= 3`) full red to `X` and `E' ⊆ E` (`|E'| >= 3`) full red to `W`!
        set D' := D.erase r0
        set E' := E.erase r0
        have hD'3 : 3 ≤ D'.card := by
          change 3 ≤ (D.erase r0).card
          by_cases hm : r0 ∈ D
          · rw [card_erase_of_mem hm, hD4]
          · rw [erase_eq_of_notMem hm, hD4]; omega
        have hE'3 : 3 ≤ E'.card := by
          change 3 ≤ (E.erase r0).card
          by_cases hm : r0 ∈ E
          · rw [card_erase_of_mem hm, hE4]
          · rw [erase_eq_of_notMem hm, hE4]; omega
        have hXD'_red : ∀ x ∈ X, ∀ d ∈ D', R.Adj x d := fun x hx d hd =>
          ((hRL_cov d (hDsub (erase_subset _ _ hd)) x (hX_sub hx)).resolve_right fun hB =>
            (mem_erase.mp hd).1 (hallR x (hX_sub hx) d (mem_union_left _ (erase_subset _ _ hd)) (Or.inl ⟨hx, erase_subset _ _ hd, hB.symm⟩))).symm
        have hWE'_red : ∀ w ∈ W, ∀ e ∈ E', R.Adj w e := fun w hw e he =>
          ((hRL_cov e (hEsub (erase_subset _ _ he)) w (hW_sub hw)).resolve_right fun hB =>
            (mem_erase.mp he).1 (hallR w (hW_sub hw) e (mem_union_right _ (erase_subset _ _ he)) (Or.inr ⟨hw, erase_subset _ _ he, hB.symm⟩))).symm
        obtain ⟨x1, x2, w1, w2, hx1, hx2, hx12, hw1, hw2, hw12, hR1, hR2⟩ :=
          hex_same_color X (Subset.refl _) (by omega) (by simp)
        obtain ⟨d1, hd1⟩ := card_pos.mp (by omega : 0 < D'.card)
        exact hnoR (split_cross_6_4_c12 (by omega) hW3 hD'3 (by omega : 2 ≤ E'.card) hXW
          (hDE.mono (erase_subset _ _) (erase_subset _ _))
          (hXD.mono_right (erase_subset _ _)) (hXE.mono_right (erase_subset _ _))
          (hWD.mono_right (erase_subset _ _)) (hWE.mono_right (erase_subset _ _))
          hx1 hx2 hx12 hw1 hw2 hw12 hd1 (hXD'_red x1 hx1 d1 hd1)
          (fun x hx _ d hd => hXD'_red x hx d hd) hWE'_red hR1 hR2)
    · -- **Case 2 of §4.1.3: `W.card = 2`, so `X.card = 9` and `W = AE` (lines 1225-1260):**
      have hW2 : W.card = 2 := by omega
      have hX9 : X.card = 9 := by omega
      have hW_eq_AE : W = AE := (eq_of_subset_of_card_le hAE_sub_W (by omega)).symm
      have hW_full_zE : ∀ w ∈ W, ∀ r ∈ insert z E, R.Adj w r := fun w hw r hr =>
        hAE_full w (hW_eq_AE ▸ hw) r hr
      let P0 := insert z D
      have hP0_5 : P0.card = 5 := by rw [card_insert_of_notMem hzD, hD4]
      have hP0_sub : P0 ⊆ Rows := insert_subset (hRowsDE ▸ mem_insert_self _ _) hDsub
      have hP0E_disj : Disjoint P0 E := by
        rw [Finset.disjoint_left]; intro r hrP hrE
        rcases mem_insert.mp hrP with rfl | hrD; exact hzE hrE; exact Finset.disjoint_left.mp hDE hrD hrE
      -- Split on whether some `p_big ∈ P0` sees `>= 3` labels of `X` in blue!
      by_cases hsw : ∃ p_big ∈ P0, 3 ≤ (X.filter (B.Adj p_big)).card
      · -- **Subcase SW (Switch colours `(R, B) ↦ (B, R)`, `P' = insert p_big E`, `Q' = P0.erase p_big`):**
        obtain ⟨p_big, hp_big, hpb_B3⟩ := hsw
        -- Every OTHER `q ∈ P0.erase p_big` has `<= 1` blue edge into `X` (by `blue_two_outside_deg2` on `E` and `X`)!
        have hQ'_B1 : ∀ q ∈ P0.erase p_big, (X.filter (B.Adj q)).card ≤ 1 := by
          intro q hq; by_contra hgt1
          have hqP0 : q ∈ P0 := erase_subset _ _ hq
          have hqne : q ≠ p_big := (mem_erase.mp hq).1
          have hpair := blue_two_outside_deg2 hE4 (by omega : 6 ≤ X.card) hXE.symm
            (fun e he => by
              have : X.filter (fun x => ¬ B.Adj e x) = ∅ := by
                rw [filter_eq_empty_iff]; intro x hx; push Not; exact (hXE_blue x hx e he).symm
              rw [this]; simp)
            (fun x hx => by
              have : E.filter (B.Adj x) = E := by
                ext e; simp only [mem_filter, and_iff_left_iff_imp]; intro he; exact hXE_blue x hx e he
              rw [this, hE4]; omega)
            hnoB hqne.symm
            (Finset.disjoint_left.mp hP0E_disj hp_big) (Finset.disjoint_left.mp (hRL_disj.mono hP0_sub hX_sub) hp_big)
            (Finset.disjoint_left.mp hP0E_disj hqP0) (Finset.disjoint_left.mp (hRL_disj.mono hP0_sub hX_sub) hqP0)
            (by omega) (by omega)
          omega
        let P' := insert p_big E
        let Q' := P0.erase p_big
        have hp_not_E : p_big ∉ E := Finset.disjoint_left.mp hP0E_disj hp_big
        have hP'5 : P'.card = 5 := by rw [card_insert_of_notMem hp_not_E, hE4]
        have hQ'4 : Q'.card = 4 := by rw [card_erase_of_mem hp_big, hP0_5]
        have hP'sub : P' ⊆ Rows := insert_subset (hP0_sub hp_big) hEsub
        have hQ'sub : Q' ⊆ Rows := (erase_subset _ _).trans hP0_sub
        have hP'Q' : Disjoint P' Q' := by
          rw [Finset.disjoint_left]; intro r hrP hrQ
          rcases mem_insert.mp hrP with rfl | hrE
          · exact (mem_erase.mp hrQ).1 rfl
          · exact Finset.disjoint_left.mp hP0E_disj (erase_subset _ _ hrQ) hrE
        -- Define `H := X.filter (fun x => 2 ≤ (Q'.filter (R.Adj x)).card)`!
        let H := X.filter fun x => 2 ≤ (Q'.filter (R.Adj x)).card
        have hH_sub : H ⊆ X := filter_subset _ _
        -- At most 1 vertex of `X` lies in `X \ H` (each has `>= 3` blue edges into `Q'`, while total `B` edges `Q' × X` is `<= 4`)!
        have hXH_le1 : (X \ H).card ≤ 1 := by
          have hsum_le4 : ∑ x ∈ X, (Q'.filter (B.Adj x)).card ≤ 4 := by
            have hswap : ∑ x ∈ X, (Q'.filter (B.Adj x)).card = ∑ q ∈ Q', (X.filter (B.Adj q)).card := by
              have h1 := crossEdges_eq_sum_degIn B X Q'
              have h2 := crossEdges_eq_sum_degIn B Q' X
              rw [crossEdges_comm] at h1
              change ∑ x ∈ X, degIn B Q' x = ∑ q ∈ Q', degIn B X q; omega
            rw [hswap]
            calc ∑ q ∈ Q', (X.filter (B.Adj q)).card ≤ ∑ _q ∈ Q', 1 := sum_le_sum fun q hq => hQ'_B1 q hq
              _ = 4 := by rw [sum_const, hQ'4, smul_eq_mul, mul_one]
          by_contra h2
          obtain ⟨x1, x2, hx1M, hx2M, hx12⟩ := extract_two (by omega : 2 ≤ (X \ H).card)
          have hB3 : ∀ x ∈ X \ H, 3 ≤ (Q'.filter (B.Adj x)).card := fun x hx => by
            obtain ⟨hxX, hxnH⟩ := mem_sdiff.mp hx
            have hR1 : (Q'.filter (R.Adj x)).card ≤ 1 := by
              by_contra hge2; exact hxnH (mem_filter.mpr ⟨hxX, by omega⟩)
            have hpart := Finset.card_filter_add_card_filter_not (s := Q') (p := R.Adj x)
            have hsub : Q'.filter (fun q => ¬ R.Adj x q) ⊆ Q'.filter (B.Adj x) := fun q hq =>
              mem_filter.mpr ⟨(mem_filter.mp hq).1, ((hRL_cov q (hQ'sub (mem_filter.mp hq).1) x (hX_sub hxX)).resolve_left
                (fun h => (mem_filter.mp hq).2 h.symm)).symm⟩
            have hle := card_le_card hsub; omega
          have hsub : ({x1, x2} : Finset V) ⊆ X :=
            insert_subset (mem_sdiff.mp hx1M).1 (singleton_subset_iff.mpr (mem_sdiff.mp hx2M).1)
          have hle := sum_le_sum_of_subset (f := fun x => (Q'.filter (B.Adj x)).card) hsub
          rw [sum_pair hx12] at hle
          have := hB3 x1 hx1M; have := hB3 x2 hx2M; omega
        have hH8 : 8 ≤ H.card := by have := card_sdiff_add_card_eq_card hH_sub; omega
        have hQ'miss_R : ∀ q ∈ Q', (H.filter fun h => ¬ R.Adj q h).card ≤ 1 := fun q hq => by
          have hsub : H.filter (fun h => ¬ R.Adj q h) ⊆ X.filter (B.Adj q) := fun h hh =>
            mem_filter.mpr ⟨hH_sub (mem_filter.mp hh).1,
              (hRL_cov q (hQ'sub hq) h (hX_sub (hH_sub (mem_filter.mp hh).1))).resolve_left (mem_filter.mp hh).2⟩
          exact (card_le_card hsub).trans (hQ'_B1 q hq)
        have hP'deg_B : ∀ p ∈ P', 2 ≤ (H.filter (B.Adj p)).card := fun p hp => by
          rcases mem_insert.mp hp with hpEq | hpE
          · rw [hpEq]
            have hsub : (X.filter (B.Adj p_big)) \ (X \ H) ⊆ H.filter (B.Adj p_big) := fun x hx => by
              obtain ⟨hxB, hxn⟩ := mem_sdiff.mp hx
              have hxX := (mem_filter.mp hxB).1
              have hxH : x ∈ H := by by_contra hn; exact hxn (mem_sdiff.mpr ⟨hxX, hn⟩)
              exact mem_filter.mpr ⟨hxH, (mem_filter.mp hxB).2⟩
            have hsd := card_inter_add_card_sdiff (X.filter (B.Adj p_big)) (X \ H)
            have hi : ((X.filter (B.Adj p_big)) ∩ (X \ H)).card ≤ 1 := (card_le_card inter_subset_right).trans hXH_le1
            have hle := card_le_card hsub; omega
          · have hEq : H.filter (B.Adj p) = H := by
              ext h; simp only [mem_filter, and_iff_left_iff_imp]; intro hh; exact (hXE_blue h (hH_sub hh) p hpE).symm
            rw [hEq]; omega
        have hHdeg_P' : ∀ h ∈ H, 2 ≤ (P'.filter (B.Adj h)).card := fun h hh => by
          have hsub : E ⊆ P'.filter (B.Adj h) := fun e he =>
            mem_filter.mpr ⟨mem_insert_of_mem he, hXE_blue h (hH_sub hh) e he⟩
          have := card_le_card hsub; omega
        -- Every `w ∈ W` has `<= 1` blue (`R_new`) link to `H` (explicit blue 10-path in `P' × X` via `explicit_ten_path_4full_1pair`!)!
        have hW_B1 : ∀ w ∈ W, (H.filter (B.Adj w)).card ≤ 1 := by
          intro w hw; by_contra hgt1
          obtain ⟨u, v, huM, hvM, huv⟩ := extract_two (by omega : 2 ≤ (H.filter (B.Adj w)).card)
          have huX : u ∈ X := hH_sub (mem_filter.mp huM).1
          have hvX : v ∈ X := hH_sub (mem_filter.mp hvM).1
          -- Pick `a1 ≠ a2 ∈ X.filter (B.Adj p_big)` with `{a1, a2} ≠ {u, v}` (possible since `>= 3` choices)!
          obtain ⟨a1, ha1M⟩ := card_pos.mp (by
            have hsd := card_inter_add_card_sdiff (X.filter (B.Adj p_big)) ({u, v} : Finset V)
            have hi : ((X.filter (B.Adj p_big)) ∩ {u, v}).card ≤ 2 := (card_le_card inter_subset_right).trans card_le_two
            omega : 0 < ((X.filter (B.Adj p_big)) \ {u, v}).card)
          have ha1I := (mem_sdiff.mp ha1M).1
          have ha1_not : a1 ∉ ({u, v} : Finset V) := (mem_sdiff.mp ha1M).2
          obtain ⟨a2, ha2M⟩ := card_pos.mp (by
            rw [card_erase_of_mem ha1I]; omega : 0 < ((X.filter (B.Adj p_big)).erase a1).card)
          have ha21 : a2 ≠ a1 := (mem_erase.mp ha2M).1
          have ha2I := erase_subset _ _ ha2M
          have hne_pair : ({a1, a2} : Finset V) ≠ {u, v} := fun hEq => ha1_not (hEq ▸ mem_insert_self _ _)
          let req : Finset V := {u, v, a1, a2}
          have hreq_sub : req ⊆ X := by
            intro x hx; simp only [req, mem_insert, mem_singleton] at hx
            rcases hx with rfl | rfl | rfl | rfl
            · exact huX
            · exact hvX
            · exact (mem_filter.mp ha1I).1
            · exact (mem_filter.mp ha2I).1
          have hreq_le : req.card ≤ 4 := by
            calc req.card ≤ ({v, a1, a2} : Finset V).card + 1 := card_insert_le _ _
              _ ≤ ({a1, a2} : Finset V).card + 1 + 1 := by linarith [card_insert_le v ({a1, a2} : Finset V)]
              _ ≤ 2 + 1 + 1 := by linarith [card_le_two (a := a1) (b := a2)]
          obtain ⟨T, hTsub, hTcard⟩ := exists_subset_card_eq (show 6 - req.card ≤ (X \ req).card by
            have := card_sdiff_add_card_eq_card hreq_sub; omega)
          let S := req ∪ T
          have hSsub : S ⊆ X := union_subset hreq_sub (hTsub.trans sdiff_subset)
          have hScard : S.card = 6 := by
            rw [card_union_of_disjoint (Finset.disjoint_left.mpr fun x hxR hxT => (mem_sdiff.mp (hTsub hxT)).2 hxR), hTcard]
            omega
          have huS : u ∈ S := mem_union_left _ (mem_insert_self _ _)
          have hvS : v ∈ S := mem_union_left _ (mem_insert_of_mem (mem_insert_self _ _))
          have ha1S : a1 ∈ S := mem_union_left _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))
          have ha2S : a2 ∈ S := mem_union_left _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))))
          have hpath := explicit_ten_path_4full_1pair (R := B) hP'5 hScard (mem_insert_self p_big E)
            (fun p hp hne s hs => by
              have hpE : p ∈ E := (mem_insert.mp hp).resolve_left hne
              exact (hXE_blue s (hSsub hs) p hpE).symm)
            huS hvS huv ha1S ha2S ha21.symm hne_pair (mem_filter.mp ha1I).2 (mem_filter.mp ha2I).2
          exact hnoB (bipPath5_with_apex_c12 huS hvS (hRL_disj.mono hP'sub (hSsub.trans hX_sub))
            (Finset.disjoint_right.mp (hRL_disj.mono hP'sub hW_sub) hw)
            (Finset.disjoint_right.mp (hXW.mono_left hSsub) hw)
            hpath (mem_filter.mp huM).2 (mem_filter.mp hvM).2)
        -- Red (`B_new`) links between `H` and `W` form a star (since both `w ∈ W` are full red to `E ⊆ P'`!)!
        have hW_R_star : ∀ h1 ∈ H, ∀ h2 ∈ H, h1 ≠ h2 → ∀ w1 ∈ W, ∀ w2 ∈ W, w1 ≠ w2 →
            ¬ (R.Adj h1 w1 ∧ R.Adj h2 w2) := by
          intro h1 hh1 h2 hh2 hh12 w1 hw1 w2 hw2 hw12 ⟨hR1, hR2⟩
          obtain ⟨e0, he0⟩ := card_pos.mp (by omega : 0 < E.card)
          exact blue_cross_no_two_disjoint hQ'4 (by omega) (hRL_disj.mono hQ'sub (hH_sub.trans hX_sub))
            (hXW.mono_left hH_sub) (hRL_disj.mono hQ'sub hW_sub) hQ'miss_R
            (fun h hh => (mem_filter.mp hh).2)
            (fun x1 hx1 x2 hx2 _ => ⟨e0,
              Finset.disjoint_left.mp hP'Q' (mem_insert_of_mem he0),
              Finset.disjoint_right.mp (hXE.mono_left hH_sub) he0,
              Finset.disjoint_right.mp hWE he0,
              (hW_full_zE x1 hx1 e0 (mem_insert_of_mem he0)).symm,
              (hW_full_zE x2 hx2 e0 (mem_insert_of_mem he0)).symm⟩)
            hnoR hh1 hh2 hh12 hw1 hw2 hw12 hR1 hR2
        exact split_W2_finish hRB.symm hP'5 hQ'4 hL1 hL2 hL12 hP'Q'
          (hRL_disj.mono_left hP'sub) (hRL_disj.mono_left hQ'sub) hXW_eq hX9 hH_sub hXH_le1
          (fun p hp h hh => (hRL_cov p (hP'sub hp) h (hX_sub (hH_sub hh))).symm)
          (fun u hu v hv => (hT.2.2.2.2.2 u hu v hv).symm)
          hnoB1 hnoB2 hnoR1 hnoR2 hQ'miss_R (fun h hh => (mem_filter.mp hh).2)
          hP'deg_B hHdeg_P' hW_B1 hW_R_star hnoB hnoR
      · -- **Subcase NSW (No Switch: every `p ∈ P0 = insert z D` has `<= 2` blue edges into `X`):**
        push Not at hsw
        have hP0_B2 : ∀ p ∈ P0, (X.filter (B.Adj p)).card ≤ 2 := fun p hp => by
          have := hsw p hp; omega
        let H := X.filter fun x => 2 ≤ (P0.filter (R.Adj x)).card
        have hH_sub : H ⊆ X := filter_subset _ _
        -- At most 1 vertex `x ∈ X` has `(P0.filter (R.Adj x)).card <= 1` (since such `x` has `>= 3` blue edges into `D`, contradicting the star on `X × D` for two of them!)!
        have hXH_le1 : (X \ H).card ≤ 1 := by
          by_contra h2
          obtain ⟨x1, x2, hx1M, hx2M, hx12⟩ := extract_two (by omega : 2 ≤ (X \ H).card)
          have hB3 : ∀ x ∈ X \ H, 3 ≤ (D.filter (B.Adj x)).card := fun x hx => by
            obtain ⟨hxX, hxnH⟩ := mem_sdiff.mp hx
            have hR1 : (P0.filter (R.Adj x)).card ≤ 1 := by
              by_contra hge2; exact hxnH (mem_filter.mpr ⟨hxX, by omega⟩)
            have hRD1 : (D.filter (R.Adj x)).card ≤ 1 :=
              (card_le_card fun d hd => mem_filter.mpr ⟨mem_insert_of_mem (mem_filter.mp hd).1, (mem_filter.mp hd).2⟩).trans hR1
            have hpart := Finset.card_filter_add_card_filter_not (s := D) (p := R.Adj x)
            have hsub : D.filter (fun d => ¬ R.Adj x d) ⊆ D.filter (B.Adj x) := fun d hd =>
              mem_filter.mpr ⟨(mem_filter.mp hd).1, ((hRL_cov d (hDsub (mem_filter.mp hd).1) x (hX_sub hxX)).resolve_left
                (fun h => (mem_filter.mp hd).2 h.symm)).symm⟩
            have hle := card_le_card hsub; omega
          obtain ⟨d1, hd1M⟩ := card_pos.mp (by have := hB3 x1 hx1M; omega : 0 < (D.filter (B.Adj x1)).card)
          have hle2 : 1 ≤ ((D.filter (B.Adj x2)).erase d1).card := by
            have := hB3 x2 hx2M
            by_cases hm : d1 ∈ D.filter (B.Adj x2); rw [card_erase_of_mem hm]; omega; rw [erase_eq_of_notMem hm]; omega
          obtain ⟨d2, hd2M⟩ := card_pos.mp hle2
          exact hown_no_disj x1 (hX_sub (mem_sdiff.mp hx1M).1) x2 (hX_sub (mem_sdiff.mp hx2M).1) hx12
            d1 (mem_union_left _ (mem_filter.mp hd1M).1) d2 (mem_union_left _ (mem_filter.mp (erase_subset _ _ hd2M)).1)
            (mem_erase.mp hd2M).1.symm
            ⟨Or.inl ⟨(mem_sdiff.mp hx1M).1, (mem_filter.mp hd1M).1, (mem_filter.mp hd1M).2⟩,
             Or.inl ⟨(mem_sdiff.mp hx2M).1, (mem_filter.mp (erase_subset _ _ hd2M)).1, (mem_filter.mp (erase_subset _ _ hd2M)).2⟩⟩
        have hH8 : 8 ≤ H.card := by have := card_sdiff_add_card_eq_card hH_sub; omega
        have hP0_R6 : ∀ p ∈ P0, 3 ≤ (H.filter (R.Adj p)).card := fun p hp => by
          have hpart := Finset.card_filter_add_card_filter_not (s := H) (p := R.Adj p)
          have hsub : H.filter (fun h => ¬ R.Adj p h) ⊆ X.filter (B.Adj p) := fun h hh =>
            mem_filter.mpr ⟨hH_sub (mem_filter.mp hh).1,
              (hRL_cov p (hP0_sub hp) h (hX_sub (hH_sub (mem_filter.mp hh).1))).resolve_left (mem_filter.mp hh).2⟩
          have hle := (card_le_card hsub).trans (hP0_B2 p hp); omega
        have hE_miss0 : ∀ e ∈ E, (H.filter fun h => ¬ B.Adj e h).card ≤ 1 := fun e he => by
          have : H.filter (fun h => ¬ B.Adj e h) = ∅ := by
            rw [filter_eq_empty_iff]; intro h hh; push Not; exact (hXE_blue h (hH_sub hh) e he).symm
          rw [this]; simp
        have hHdeg_E : ∀ h ∈ H, 2 ≤ (E.filter (B.Adj h)).card := fun h hh => by
          have : E.filter (B.Adj h) = E := by
            ext e; simp only [mem_filter, and_iff_left_iff_imp]; intro he; exact hXE_blue h (hH_sub hh) e he
          rw [this, hE4]; omega
        -- Every `w ∈ W` has `<= 1` red link to `H` directly by `red_outside_deg_le_one_on_H`!
        have hW_R1 : ∀ w ∈ W, (H.filter (R.Adj w)).card ≤ 1 := fun w hw =>
          red_outside_deg_le_one_on_H hRB hP0_5 hE4 (by omega) hP0E_disj
            (hRL_disj.mono hP0_sub (hH_sub.trans hX_sub)) (hXE.symm.mono_right hH_sub)
            (fun p hp h hh => hRL_cov p (hP0_sub hp) h (hX_sub (hH_sub hh)))
            hE_miss0 hHdeg_E hP0_R6 (fun h hh => (mem_filter.mp hh).2) hnoR hnoB
            (Finset.disjoint_right.mp (hRL_disj.mono hP0_sub hW_sub) hw)
            (Finset.disjoint_right.mp (hXW.mono_left hH_sub) hw)
        -- Blue links between `H` and `W` form a star (since `W` is full blue to `D ⊆ P0`)!
        have hW_B_star : ∀ h1 ∈ H, ∀ h2 ∈ H, h1 ≠ h2 → ∀ w1 ∈ W, ∀ w2 ∈ W, w1 ≠ w2 →
            ¬ (B.Adj h1 w1 ∧ B.Adj h2 w2) := by
          intro h1 hh1 h2 hh2 hh12 w1 hw1 w2 hw2 hw12 ⟨hB1, hB2⟩
          obtain ⟨d0, hd0⟩ := card_pos.mp (by omega : 0 < D.card)
          exact blue_cross_no_two_disjoint hE4 (by omega) (hXE.symm.mono_right hH_sub)
            (hXW.mono_left hH_sub) hWE.symm hE_miss0 hHdeg_E
            (fun x1 hx1 x2 hx2 _ => ⟨d0,
              Finset.disjoint_left.mp hDE hd0,
              Finset.disjoint_right.mp (hXD.mono_left hH_sub) hd0,
              Finset.disjoint_right.mp hWD hd0,
              (hWD_blue x1 hx1 d0 hd0).symm, (hWD_blue x2 hx2 d0 hd0).symm⟩)
            hnoB hh1 hh2 hh12 hw1 hw2 hw12 hB1 hB2
        exact split_W2_finish hRB hP0_5 hE4 hL1 hL2 hL12 hP0E_disj
          (hRL_disj.mono_left hP0_sub) (hRL_disj.mono_left hEsub) hXW_eq hX9 hH_sub hXH_le1
          (fun p hp h hh => hRL_cov p (hP0_sub hp) h (hX_sub (hH_sub hh)))
          hT.2.2.2.2.2 hnoR1 hnoR2 hnoB1 hnoB2 hE_miss0 hHdeg_E
          (fun p hp => (hP0_R6 p hp).trans' (by omega)) (fun h hh => (mem_filter.mp hh).2)
          hW_R1 hW_B_star hnoR hnoB
  -- Orient `(D0, E0)` so `|F_D| >= |F_E|` and call `hrun_oriented`!
  by_cases hle : (L.filter fun v => ∃ e ∈ E0, R.Adj v e).card ≤ (L.filter fun v => ∃ d ∈ D0, R.Adj v d).card
  · exact hrun_oriented D0 E0 AD0 AE0 hD0sub hE0sub hD0 hE0 hD0E0 hzD0 hzE0 hRows_eq
      ((filter_subset _ _).trans hAsub) ((filter_subset _ _).trans hAsub) hAD_ge2 hAE_ge2
      (fun a ha r hr => (mem_filter.mp ((mem_filter.mp ha).2.symm ▸ hr)).2)
      (fun a ha r hr => (mem_filter.mp ((mem_filter.mp ha).2.symm ▸ hr)).2)
      hno_both hle
  · exact hrun_oriented E0 D0 AE0 AD0 hE0sub hD0sub hE0 hD0 hD0E0.symm hzE0 hzD0
      (by rw [union_comm]; exact hRows_eq)
      ((filter_subset _ _).trans hAsub) ((filter_subset _ _).trans hAsub) hAE_ge2 hAD_ge2
      (fun a ha r hr => (mem_filter.mp ((mem_filter.mp ha).2.symm ▸ hr)).2)
      (fun a ha r hr => (mem_filter.mp ((mem_filter.mp ha).2.symm ▸ hr)).2)
      (fun v hv ⟨h1, h2⟩ => hno_both v hv ⟨h2, h1⟩) (by omega)

end SplitMajority

/-! ## Section 5: Unified Dense Tripartite Theorem and Public Exports `host_T974`, `host_T966` -/

section MainTheorems

variable {V : Type*} [DecidableEq V]

/-- Unified dense tripartite arrow: 9 rows complete to `L1 ∪ L2` (`4 <= |L1|, 4 <= |L2|, |L1| + |L2| = 11`)
    force a red or blue `C_{12}` (Section 4.1). -/
private theorem host_tripartite_9_11 {R B : SimpleGraph V} (hRB : Disjoint R B)
    {Rows L1 L2 : Finset V} (hT : CompleteTripartiteOn R B Rows L1 L2)
    (hRows : Rows.card = 9) (hL1 : 4 ≤ L1.card) (hL2 : 4 ≤ L2.card) (hLsum : L1.card + L2.card = 11) :
    cycleGraph 12 ⊑ R ∨ cycleGraph 12 ⊑ B := by
  let R' := restrictTripartite R Rows L1 L2
  let B' := restrictTripartite B Rows L1 L2
  have hR'le : R' ≤ R := restrictTripartite_le R Rows L1 L2
  have hB'le : B' ≤ B := restrictTripartite_le B Rows L1 L2
  have hRB' : Disjoint R' B' := hRB.mono hR'le hB'le
  have hT' : CompleteTripartiteOn R' B' Rows L1 L2 := restrictTripartite_complete hT
  have hnoR := restrictTripartite_no_intra (G := R) hT.1 hT.2.1 hT.2.2.1
  have hnoB := restrictTripartite_no_intra (G := B) hT.1 hT.2.1 hT.2.2.1
  suffices hsuff : cycleGraph 12 ⊑ R' ∨ cycleGraph 12 ⊑ B' by
    exact hsuff.imp (cycleGraph_mono (by decide) hR'le) (cycleGraph_mono (by decide) hB'le)
  by_contra hno
  have hnoR' : ¬ (cycleGraph 12 ⊑ R') := fun h => hno (Or.inl h)
  have hnoB' : ¬ (cycleGraph 12 ⊑ B') := fun h => hno (Or.inr h)
  set L := L1 ∪ L2
  have hLcard : L.card = 11 := by rw [card_union_of_disjoint hT.2.2.1]; omega
  -- Helper: finish once a colour `(C1, C2)` has `>= 6` majority labels!
  have hrun_maj : ∀ (C1 C2 : SimpleGraph V),
      Disjoint C1 C2 → CompleteTripartiteOn C1 C2 Rows L1 L2 →
      (∀ u ∈ L1, ∀ v ∈ L1, ¬ C1.Adj u v) → (∀ u ∈ L2, ∀ v ∈ L2, ¬ C1.Adj u v) →
      (∀ u ∈ L1, ∀ v ∈ L1, ¬ C2.Adj u v) → (∀ u ∈ L2, ∀ v ∈ L2, ¬ C2.Adj u v) →
      ¬ (cycleGraph 12 ⊑ C1) → ¬ (cycleGraph 12 ⊑ C2) →
      6 ≤ (L.filter fun y => 5 ≤ (Rows.filter (C1.Adj y)).card).card → False := by
    intro C1 C2 hC12 hTC hC1_1 hC1_2 hC2_1 hC2_2 hno1 hno2 hA6
    set A := L.filter fun y => 5 ≤ (Rows.filter (C1.Adj y)).card
    have hAsub : A ⊆ L := filter_subset _ _
    have hRA_disj : Disjoint Rows A := (disjoint_union_right.mpr ⟨hTC.1, hTC.2.1⟩).mono_right hAsub
    rcases majority_family_dichotomy hRows hA6 hRA_disj (fun a ha => (mem_filter.mp ha).2) hno1 with
      ⟨D0, E0, z, hD0sub, hE0sub, hzRows, hD0, hE0, hD0E0, hzD0, hzE0, hAsplit, hAD2, hAE2⟩ |
      ⟨P, hPsub, hP5, hQ1⟩
    · exact split_majority_case hC12 hRows hD0sub hE0sub hzRows hD0 hE0 hD0E0 hzD0 hzE0
        hL1 hL2 hLsum hTC hC1_1 hC1_2 hC2_1 hC2_2 hAsub hA6 hAsplit hAD2 hAE2 hno1 hno2
    · exact ordinary_majority_case hC12 hRows hPsub hP5 hL1 hL2 hLsum hTC
        hC1_1 hC1_2 hC2_1 hC2_2 hAsub hA6 rfl hQ1 hno1 hno2
  -- Pigeonhole on the 11 labels of `L`: either `R'` or `B'` has `>= 6` majority labels!
  set AR := L.filter fun y => 5 ≤ (Rows.filter (R'.Adj y)).card
  set AB := L.filter fun y => 5 ≤ (Rows.filter (B'.Adj y)).card
  have hun : AR ∪ AB = L := by
    ext y; simp only [AR, AB, mem_union, mem_filter]
    constructor
    · exact fun h => h.elim And.left And.left
    · intro hyL
      have hsum : (Rows.filter (R'.Adj y)).card + (Rows.filter (B'.Adj y)).card = 9 := by
        rw [← card_union_of_disjoint (Finset.disjoint_left.mpr fun r h1 h2 =>
          hRB'.le_bot (⟨(mem_filter.mp h1).2, (mem_filter.mp h2).2⟩ : (R' ⊓ B').Adj y r))]
        rw [← hRows]; congr 1; ext r; simp only [mem_union, mem_filter]
        exact ⟨fun h => h.elim And.left And.left, fun hr => by
          rcases mem_union.mp hyL with h1 | h2
          · exact ((hT'.2.2.2.1 r hr y h1).imp SimpleGraph.Adj.symm SimpleGraph.Adj.symm).imp (And.intro hr) (And.intro hr)
          · exact ((hT'.2.2.2.2.1 r hr y h2).imp SimpleGraph.Adj.symm SimpleGraph.Adj.symm).imp (And.intro hr) (And.intro hr)⟩
      by_cases h5 : 5 ≤ (Rows.filter (R'.Adj y)).card
      · exact Or.inl ⟨hyL, h5⟩
      · exact Or.inr ⟨hyL, by omega⟩
  have hsum_ge11 : 11 ≤ AR.card + AB.card := by
    have := card_union_le AR AB; rw [hun, hLcard] at this; omega
  by_cases hR6 : 6 ≤ AR.card
  · exact hrun_maj R' B' hRB' hT' hnoR.1 hnoR.2 hnoB.1 hnoB.2 hnoR' hnoB' hR6
  · exact hrun_maj B' R' hRB'.symm hT'.swap_colors hnoB.1 hnoB.2 hnoR.1 hnoR.2 hnoB' hnoR' (by change 6 ≤ AB.card; omega)

/-- **Dense Tripartite Host Arrow `T(9, 7, 4) -> (C_{12}, C_{12})` (Section 4.1).** -/
theorem host_T974 {V : Type*} [Fintype V] [DecidableEq V]
    {R B : SimpleGraph V} [DecidableRel R.Adj] [DecidableRel B.Adj]
    (hRB : Disjoint R B)
    {P1 P2 P3 : Finset V} (hT : CompleteTripartiteOn R B P1 P2 P3)
    (h1 : P1.card = 9) (h2 : P2.card = 7) (h3 : P3.card = 4) :
    cycleGraph 12 ⊑ R ∨ cycleGraph 12 ⊑ B :=
  host_tripartite_9_11 hRB hT h1 (by omega) (by omega) (by omega)

/-- **Dense Tripartite Host Arrow `T(9, 6, 6) -> (C_{12}, C_{12})` (Section 4.1).** -/
theorem host_T966 {V : Type*} [Fintype V] [DecidableEq V]
    {R B : SimpleGraph V} [DecidableRel R.Adj] [DecidableRel B.Adj]
    (hRB : Disjoint R B)
    {P1 P2 P3 : Finset V} (hT : CompleteTripartiteOn R B P1 P2 P3)
    (h1 : P1.card = 9) (h2 : P2.card = 6) (h3 : P3.card = 6) :
    cycleGraph 12 ⊑ R ∨ cycleGraph 12 ⊑ B := by
  obtain ⟨P3', hP3'sub, hP3'card⟩ := exists_subset_card_eq (by omega : 5 ≤ P3.card)
  exact host_tripartite_9_11 hRB (hT.shrink (Subset.refl _) (Subset.refl _) hP3'sub)
    h1 (by omega) (by omega) (by omega)

end MainTheorems

end
end C1
