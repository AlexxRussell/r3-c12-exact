module

public import CycleProofs.C1EvenBase
public import Mathlib.Data.List.Chain

@[expose] public section

/-!
# C1BlockCut: Elementary Connectivity & Cut-Vertex Decomposition on `Finset V`

Provides zero-black-box connectivity and 2-connectivity decomposition lemmas for Track 6B
(`R_3(C_{10}) = 20`, `R_3(C_{12}) = 24`) and Track 6A (`R_3(C_{2k}) = 4k`):
1. `IsSimplePath`, `IsConnectedOn`, `IsTwoConnectedOn` on any finite vertex subset `S : Finset V`.
2. `disconnected_cut`: if `¬ IsConnectedOn G S`, `S` splits into nonempty disjoint `A, B` with
   `crossEdges G A B = 0` (so `A × B` is completely coloured by the other two colours!).
3. `not_twoConnected_cut`: if `3 ≤ S.card` and `¬ IsTwoConnectedOn G S`, there exist a vertex
   `z ∈ S` and nonempty disjoint `A, B` with `A ∪ B = S.erase z` and `crossEdges G A B = 0`
   (giving `edges(S) = edges(insert z A) + edges(insert z B)` and complete `K_{|A|,|B|}`
   in the complementary colours!).
-/

open SimpleGraph Finset

namespace C1

variable {V : Type*}

/-- A simple path in `G` is a duplicate-free list whose consecutive vertices are adjacent. -/
def IsSimplePath (G : SimpleGraph V) (L : List V) : Prop :=
  L.Nodup ∧ L.IsChain G.Adj

/-- `G` is connected on `S` if every two vertices in `S` are joined by a simple path inside `S`. -/
def IsConnectedOn (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, ∃ L : List V, IsSimplePath G L ∧ (∀ x ∈ L, x ∈ S) ∧
    ∃ h : L ≠ [], L.head h = u ∧ L.getLast h = v

/-- `G` is 2-connected on `S` if `3 ≤ S.card` and `S.erase z` remains connected for every `z ∈ S`. -/
def IsTwoConnectedOn [DecidableEq V] (G : SimpleGraph V) (S : Finset V) : Prop :=
  3 ≤ S.card ∧ ∀ z ∈ S, IsConnectedOn G (S.erase z)

/-- Reachability component inside `S` from a base vertex `u ∈ S`. -/
private lemma reach_component [DecidableEq V] (G : SimpleGraph V) (S : Finset V) (u v : V)
    (hu : u ∈ S) (hv : v ∈ S)
    (hno : ¬ ∃ L : List V, IsSimplePath G L ∧ (∀ x ∈ L, x ∈ S) ∧
      ∃ h : L ≠ [], L.head h = u ∧ L.getLast h = v) :
    ∃ A B : Finset V, Disjoint A B ∧ A ∪ B = S ∧ u ∈ A ∧ v ∈ B ∧
      ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b := by
  classical
  let A := S.filter fun w => ∃ L : List V, IsSimplePath G L ∧ (∀ x ∈ L, x ∈ S) ∧
    ∃ h : L ≠ [], L.head h = u ∧ L.getLast h = w
  let B := S \ A
  have hA_sub : A ⊆ S := filter_subset _ _
  have huA : u ∈ A := mem_filter.mpr ⟨hu, [u], ⟨List.nodup_singleton u, List.isChain_singleton u⟩,
    fun x hx => by simpa [List.mem_singleton.mp hx] using hu, List.cons_ne_nil _ _, rfl, rfl⟩
  have hvB : v ∈ B := mem_sdiff.mpr ⟨hv, fun hvA => hno (mem_filter.mp hvA).2⟩
  refine ⟨A, B, disjoint_sdiff_self_right, union_sdiff_of_subset hA_sub, huA, hvB, ?_⟩
  intro a ha b hb hab
  obtain ⟨_, L, ⟨hnd, hch⟩, hmem, hne, hhd, hlast⟩ := mem_filter.mp ha
  obtain ⟨hbS, hbNotA⟩ := mem_sdiff.mp hb
  apply hbNotA
  refine mem_filter.mpr ⟨hbS, ?_⟩
  by_cases hbL : b ∈ L
  · -- Take the prefix of `L` ending at `b`.
    obtain ⟨L1, L2, rfl⟩ := List.append_of_mem hbL
    let P := L1 ++ [b]
    have hP_sub : P <+: L1 ++ b :: L2 := by
      refine ⟨L2, ?_⟩
      simp [P]
    have hP_nd : P.Nodup := hnd.sublist hP_sub.sublist
    have hP_ch : P.IsChain G.Adj := hch.prefix hP_sub
    have hP_mem : ∀ x ∈ P, x ∈ S := fun x hx => hmem x (hP_sub.subset hx)
    have hP_ne : P ≠ [] := by simp [P]
    have hP_hd : P.head hP_ne = u := by
      cases L1 with
      | nil =>
        simp only [List.nil_append, List.head_cons] at hhd ⊢
        exact hhd
      | cons x xs =>
        simp only [P, List.cons_append, List.head_cons] at hhd ⊢
        exact hhd
    have hP_last : P.getLast hP_ne = b := by simp [P]
    exact ⟨P, ⟨hP_nd, hP_ch⟩, hP_mem, hP_ne, hP_hd, hP_last⟩
  · -- Append `b` to the end of `L`.
    let P := L ++ [b]
    have hP_nd : P.Nodup := by
      rw [List.nodup_append]
      exact ⟨hnd, List.nodup_singleton b, fun x hx y hy heq => by
        rw [List.mem_singleton.mp hy] at heq
        exact hbL (heq ▸ hx)⟩
    have hP_ch : P.IsChain G.Adj := by
      rw [List.isChain_append]
      refine ⟨hch, List.isChain_singleton b, ?_⟩
      intro x hx y hy
      rw [List.getLast?_eq_some_getLast hne] at hx
      have hx' : x = a := (Option.some.inj hx).symm.trans hlast
      have hy' : y = b := by simp at hy; exact hy.symm
      rw [hx', hy']
      exact hab
    have hP_mem : ∀ x ∈ P, x ∈ S := by
      intro x hx
      rcases List.mem_append.mp hx with h | h
      · exact hmem x h
      · rw [List.mem_singleton.mp h]; exact hbS
    have hP_ne : P ≠ [] := by simp [P]
    have hP_hd : P.head hP_ne = u := by
      rw [List.head_append_of_ne_nil hne]
      exact hhd
    have hP_last : P.getLast hP_ne = b := by simp [P]
    exact ⟨P, ⟨hP_nd, hP_ch⟩, hP_mem, hP_ne, hP_hd, hP_last⟩

/-- A disconnected induced graph on `S` splits into two nonempty sets with zero cross-edges. -/
theorem disconnected_cut [DecidableEq V] (G : SimpleGraph V) (S : Finset V)
    (hnot : ¬ IsConnectedOn G S) :
    ∃ A B : Finset V, Disjoint A B ∧ A ∪ B = S ∧ A.Nonempty ∧ B.Nonempty ∧
      ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b := by
  unfold IsConnectedOn at hnot
  push Not at hnot
  obtain ⟨u, hu, v, hv, hno⟩ := hnot
  have hno' : ¬ ∃ L : List V, IsSimplePath G L ∧ (∀ x ∈ L, x ∈ S) ∧
      ∃ h : L ≠ [], L.head h = u ∧ L.getLast h = v := by
    rintro ⟨L, h1, h2, hne, h3, h4⟩
    exact hno L h1 h2 hne h3 h4
  obtain ⟨A, B, hd, hun, huA, hvB, hcross⟩ := reach_component G S u v hu hv hno'
  exact ⟨A, B, hd, hun, ⟨u, huA⟩, ⟨v, hvB⟩, hcross⟩

/-- A non-2-connected induced graph on `S` (`|S| ≥ 3`) admits a vertex `z ∈ S` separating
    `S.erase z` into two nonempty disjoint parts `A, B` with zero cross-edges and additive
    ordered edge counts `orderedEdgesIn G S = orderedEdgesIn G (insert z A) + orderedEdgesIn G (insert z B)`. -/
theorem not_twoConnected_cut [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (hS : 3 ≤ S.card) (hnot : ¬ IsTwoConnectedOn G S) :
    ∃ (z : V) (A B : Finset V), z ∈ S ∧ Disjoint A B ∧ A ∪ B = S.erase z ∧
      A.Nonempty ∧ B.Nonempty ∧
      (∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) ∧
      orderedEdgesIn G S = orderedEdgesIn G (insert z A) + orderedEdgesIn G (insert z B) := by
  unfold IsTwoConnectedOn at hnot
  push Not at hnot
  obtain ⟨z, hz, hdisc⟩ := hnot hS
  obtain ⟨A, B, hd, hun, hA, hB, hcross⟩ := disconnected_cut G (S.erase z) hdisc
  have hzA : z ∉ A := fun h => (mem_erase.mp (hun ▸ mem_union_left B h)).1 rfl
  have hzB : z ∉ B := fun h => (mem_erase.mp (hun ▸ mem_union_right A h)).1 rfl
  have hS_eq : S = insert z (A ∪ B) := by rw [hun, insert_erase hz]
  -- Every ordered edge in `S` lies in `(insert z A)²` or `(insert z B)²`, and those two sets are disjoint
  -- (since `G` is loopless, `(z, z)` is not an edge!).
  have hedge : orderedEdgesIn G S = orderedEdgesIn G (insert z A) + orderedEdgesIn G (insert z B) := by
    unfold orderedEdgesIn
    have hdisj_e : Disjoint
        (((insert z A) ×ˢ (insert z A)).filter fun p => G.Adj p.1 p.2)
        (((insert z B) ×ˢ (insert z B)).filter fun p => G.Adj p.1 p.2) := by
      rw [Finset.disjoint_left]
      intro ⟨x, y⟩ h1 h2
      obtain ⟨hp1, hadj⟩ := mem_filter.mp h1
      obtain ⟨hp2, _⟩ := mem_filter.mp h2
      obtain ⟨hx1, hy1⟩ := mem_product.mp hp1
      obtain ⟨hx2, hy2⟩ := mem_product.mp hp2
      dsimp only at hx1 hy1 hx2 hy2 hadj
      rcases mem_insert.mp hx1 with rfl | hxA
      · rcases mem_insert.mp hy1 with rfl | hyA
        · exact hadj.ne rfl
        · rcases mem_insert.mp hy2 with rfl | hyB
          · exact hadj.ne rfl
          · exact Finset.disjoint_left.mp hd hyA hyB
      · rcases mem_insert.mp hx2 with rfl | hxB
        · exact hzA hxA
        · exact Finset.disjoint_left.mp hd hxA hxB
    have hun_e : ((S ×ˢ S).filter fun p => G.Adj p.1 p.2) =
        (((insert z A) ×ˢ (insert z A)).filter fun p => G.Adj p.1 p.2) ∪
        (((insert z B) ×ˢ (insert z B)).filter fun p => G.Adj p.1 p.2) := by
      ext ⟨x, y⟩
      simp only [mem_filter, mem_product, mem_union, mem_insert]
      constructor
      · rintro ⟨⟨hxS, hyS⟩, hadj⟩
        rw [hS_eq] at hxS hyS
        rcases mem_insert.mp hxS with rfl | hxAB
        · rcases mem_insert.mp hyS with rfl | hyAB
          · exact (hadj.ne rfl).elim
          · rcases mem_union.mp hyAB with hyA | hyB
            · exact Or.inl ⟨⟨Or.inl rfl, Or.inr hyA⟩, hadj⟩
            · exact Or.inr ⟨⟨Or.inl rfl, Or.inr hyB⟩, hadj⟩
        · rcases mem_insert.mp hyS with rfl | hyAB
          · rcases mem_union.mp hxAB with hxA | hxB
            · exact Or.inl ⟨⟨Or.inr hxA, Or.inl rfl⟩, hadj⟩
            · exact Or.inr ⟨⟨Or.inr hxB, Or.inl rfl⟩, hadj⟩
          · rcases mem_union.mp hxAB with hxA | hxB <;> rcases mem_union.mp hyAB with hyA | hyB
            · exact Or.inl ⟨⟨Or.inr hxA, Or.inr hyA⟩, hadj⟩
            · exact (hcross x hxA y hyB hadj).elim
            · exact (hcross y hyA x hxB hadj.symm).elim
            · exact Or.inr ⟨⟨Or.inr hxB, Or.inr hyB⟩, hadj⟩
      · rintro (⟨⟨hx, hy⟩, hadj⟩ | ⟨⟨hx, hy⟩, hadj⟩)
        · refine ⟨⟨?_, ?_⟩, hadj⟩
          · rw [hS_eq]; rcases hx with rfl | hxA
            · exact mem_insert_self _ _
            · exact mem_insert_of_mem (mem_union_left _ hxA)
          · rw [hS_eq]; rcases hy with rfl | hyA
            · exact mem_insert_self _ _
            · exact mem_insert_of_mem (mem_union_left _ hyA)
        · refine ⟨⟨?_, ?_⟩, hadj⟩
          · rw [hS_eq]; rcases hx with rfl | hxB
            · exact mem_insert_self _ _
            · exact mem_insert_of_mem (mem_union_right _ hxB)
          · rw [hS_eq]; rcases hy with rfl | hyB
            · exact mem_insert_self _ _
            · exact mem_insert_of_mem (mem_union_right _ hyB)
    rw [hun_e, card_union_of_disjoint hdisj_e]
  exact ⟨z, A, B, hz, hd, hun, hA, hB, hcross, hedge⟩

end C1
