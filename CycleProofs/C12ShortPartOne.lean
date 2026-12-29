module

public import CycleProofs.C12Common

@[expose] public section

/-!
# C12Short: Analytic Short-Block Stability & Density Bounds (Paper Section 1.5, `t = 5`)

Establishes the complete zero-search analytic short-block theory for 2-connected graphs `G`
on `12 ≤ |S| ≤ 24` vertices with circumference at most 11:
1. Saturation (`short_saturate`), the 2-connected path-to-cycle bound (`path_cycle_bound`),
   degree-`≤ 5` deletion remainder (`deg5_deletion_remainder`), the edge cap
   `short_block_edge_cap_12` (`edgeCountIn G S ≤ max (2*s + 25) (5*s - 14)`),
   and the `K_8`-twin stability lemma at `r = 8, e = 4*s - 4`.
2. Menger 2-paths (`menger_two_paths`) and 2-fan (`menger_fan_two`), port-component
   classification (`port_component_classification`), and degree-`≤ 4` exterior component
   classification (`deg4_deletion_exterior_classification`).
3. Five-port singleton structure (`five_port_singleton_structure`).
4. Existence of a longest cycle with an exterior singleton and the unified stability theorem
   `short_block_stability_12`.
-/

open SimpleGraph Finset

namespace C1

noncomputable section
open scoped Classical

/-- Analytic short-block edge cap `U_s = max (2 * s + 25) (5 * s - 14)`. -/
def shortCap12 (s : ℕ) : ℕ := max (2 * s + 25) (5 * s - 14)

/-! ## Section 0: Edge Counting, Simple Paths, Components, and Cycle Splicing -/

section Primitives

variable {V : Type*}

lemma edgeCountIn_congr_dec [DecidableEq V] (G : SimpleGraph V)
    (d1 d2 : DecidableRel G.Adj) (S : Finset V) :
    @edgeCountIn V G d1 S = @edgeCountIn V G d2 S := by
  unfold edgeCountIn orderedEdgesIn
  congr 2
  ext p
  simp

lemma degIn_congr_dec [DecidableEq V] (G : SimpleGraph V)
    (d1 d2 : DecidableRel G.Adj) (S : Finset V) (u : V) :
    @degIn V G d1 S u = @degIn V G d2 S u := by
  unfold degIn
  congr 1
  ext v
  simp

lemma crossEdges_congr_dec [DecidableEq V] (G : SimpleGraph V)
    (d1 d2 : DecidableRel G.Adj) (S T : Finset V) :
    @crossEdges V G d1 S T = @crossEdges V G d2 S T := by
  unfold crossEdges
  congr 1
  ext p
  simp

lemma edgeCountIn_mono_graph [DecidableEq V] {G H : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (hGH : G ≤ H) (S : Finset V) :
    edgeCountIn G S ≤ edgeCountIn H S := by
  have h1 := two_mul_edgeCountIn G S
  have h2 := two_mul_edgeCountIn H S
  have hsub : ((S ×ˢ S).filter fun p => G.Adj p.1 p.2) ⊆
      (S ×ˢ S).filter fun p => H.Adj p.1 p.2 := fun p hp =>
    mem_filter.mpr ⟨(mem_filter.mp hp).1, hGH (mem_filter.mp hp).2⟩
  have hle : orderedEdgesIn G S ≤ orderedEdgesIn H S := card_le_card hsub
  omega

lemma degIn_mono_set [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {S T : Finset V} (hST : S ⊆ T) (u : V) :
    degIn G S u ≤ degIn G T u :=
  card_le_card fun _ hv => mem_filter.mpr ⟨hST (mem_filter.mp hv).1, (mem_filter.mp hv).2⟩

lemma degIn_mono_graph [DecidableEq V] {G H : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (hGH : G ≤ H) (S : Finset V) (u : V) :
    degIn G S u ≤ degIn H S u :=
  card_le_card fun _ hv => mem_filter.mpr ⟨(mem_filter.mp hv).1, hGH (mem_filter.mp hv).2⟩

lemma degIn_le_card [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (u : V) :
    degIn G S u ≤ S.card :=
  card_filter_le S (G.Adj u)

lemma edgeCountIn_empty [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    edgeCountIn G ∅ = 0 := by
  unfold edgeCountIn orderedEdgesIn; simp

lemma edgeCountIn_eq_zero_iff [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) :
    edgeCountIn G S = 0 ↔ ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v := by
  have h2 := two_mul_edgeCountIn G S
  constructor
  · intro h0 u hu v hv hadj
    have hpos : 0 < orderedEdgesIn G S := card_pos.mpr
      ⟨(u, v), mem_filter.mpr ⟨mem_product.mpr ⟨hu, hv⟩, hadj⟩⟩
    omega
  · intro hno
    have h0 : orderedEdgesIn G S = 0 := by
      unfold orderedEdgesIn
      rw [card_eq_zero, filter_eq_empty_iff]
      intro p hp
      exact hno p.1 (mem_product.mp hp).1 p.2 (mem_product.mp hp).2
    omega

lemma crossEdges_eq_zero_iff [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V) :
    crossEdges G A B = 0 ↔ ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b := by
  unfold crossEdges
  rw [card_eq_zero, filter_eq_empty_iff]
  constructor
  · intro h a ha b hb
    have hp : (a, b) ∈ A ×ˢ B := mem_product.mpr ⟨ha, hb⟩
    exact h hp
  · intro h p hp; exact h p.1 (mem_product.mp hp).1 p.2 (mem_product.mp hp).2

lemma crossEdges_le_mul [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V) :
    crossEdges G A B ≤ A.card * B.card := by
  unfold crossEdges
  calc ((A ×ˢ B).filter fun p => G.Adj p.1 p.2).card
      ≤ (A ×ˢ B).card := card_filter_le _ _
    _ = A.card * B.card := card_product A B

lemma IsConnectedOn.mono_graph {G H : SimpleGraph V} (hGH : G ≤ H) {S : Finset V}
    (hc : IsConnectedOn G S) : IsConnectedOn H S := by
  intro u hu v hv
  obtain ⟨L, ⟨hnd, hch⟩, hmem, hne, hhd, hlast⟩ := hc u hu v hv
  exact ⟨L, ⟨hnd, hch.imp fun _ _ h => hGH h⟩, hmem, hne, hhd, hlast⟩

lemma IsTwoConnectedOn.mono_graph [DecidableEq V] {G H : SimpleGraph V} (hGH : G ≤ H)
    {S : Finset V} (h2c : IsTwoConnectedOn G S) : IsTwoConnectedOn H S :=
  ⟨h2c.1, fun z hz => (h2c.2 z hz).mono_graph hGH⟩

lemma IsTwoConnectedOn.connected [DecidableEq V] {G : SimpleGraph V} {S : Finset V}
    (h2c : IsTwoConnectedOn G S) : IsConnectedOn G S := by
  intro u hu v hv
  obtain ⟨z, hzS, hzu, hzv⟩ : ∃ z ∈ S, z ≠ u ∧ z ≠ v := by
    have hcard : 0 < ((S.erase u).erase v).card := by
      have h1 := card_erase_of_mem hu
      have h2 := card_erase_le (s := S.erase u) (a := v)
      have h3 : ((S.erase u).erase v).card ≥ (S.erase u).card - 1 := by
        by_cases hvu : v ∈ S.erase u
        · rw [card_erase_of_mem hvu]
        · rw [erase_eq_of_notMem hvu]; omega
      have := h2c.1
      omega
    obtain ⟨z, hz⟩ := card_pos.mp hcard
    exact ⟨z, mem_of_mem_erase (mem_of_mem_erase hz),
      (mem_erase.mp (mem_of_mem_erase hz)).1, (mem_erase.mp hz).1⟩
  obtain ⟨L, hsp, hmem, hne, hhd, hlast⟩ :=
    h2c.2 z hzS u (mem_erase.mpr ⟨hzu.symm, hu⟩) v (mem_erase.mpr ⟨hzv.symm, hv⟩)
  exact ⟨L, hsp, fun x hx => mem_of_mem_erase (hmem x hx), hne, hhd, hlast⟩

lemma isChain_reverse_of_symm {G : SimpleGraph V} {L : List V}
    (h : L.IsChain G.Adj) : L.reverse.IsChain G.Adj := by
  induction L with
  | nil => simp
  | cons a t ih =>
    cases t with
    | nil => simp
    | cons b t' =>
      rw [List.isChain_cons_cons] at h
      rw [List.reverse_cons, List.isChain_append]
      refine ⟨ih h.2, List.isChain_singleton a, ?_⟩
      intro x hx y hy
      simp only [List.getLast?_reverse, List.head?_cons, Option.mem_def, Option.some.injEq] at hx
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
      rw [← hx, ← hy]
      exact h.1.symm

lemma IsSimplePath.reverse {G : SimpleGraph V} {L : List V}
    (h : IsSimplePath G L) : IsSimplePath G L.reverse :=
  ⟨List.nodup_reverse.mpr h.1, isChain_reverse_of_symm h.2⟩

/-- Extract a simple path from any nonempty walk inside `L`. -/
lemma walk_to_simplePath [DecidableEq V] {G : SimpleGraph V} (L : List V)
    (hch : L.IsChain G.Adj) (hne : L ≠ []) :
    ∃ P : List V, IsSimplePath G P ∧ (∀ x ∈ P, x ∈ L) ∧
      ∃ hP : P ≠ [], P.head hP = L.head hne ∧ P.getLast hP = L.getLast hne := by
  induction hn : L.length using Nat.strong_induction_on generalizing L with
  | _ n ih =>
    subst hn
    by_cases hnd : L.Nodup
    · exact ⟨L, ⟨hnd, hch⟩, fun _ hx => hx, hne, rfl, rfl⟩
    · -- Find a repeated element `x` and shortcut the cycle between its two occurrences.
      have hdup : ∃ L1 L2 L3 : List V, ∃ x : V, L = L1 ++ x :: L2 ++ x :: L3 := by
        clear ih hch hne
        induction L with
        | nil => exact (hnd List.nodup_nil).elim
        | cons a t iht =>
          rw [List.nodup_cons] at hnd
          by_cases ha : a ∈ t
          · obtain ⟨L2, L3, rfl⟩ := List.append_of_mem ha
            exact ⟨[], L2, L3, a, by simp⟩
          · have hnt : ¬ t.Nodup := fun ht => hnd ⟨ha, ht⟩
            obtain ⟨L1, L2, L3, x, rfl⟩ := iht hnt
            exact ⟨a :: L1, L2, L3, x, by simp⟩
      obtain ⟨L1, L2, L3, x, rfl⟩ := hdup
      let L' := L1 ++ x :: L3
      have hlen : L'.length < (L1 ++ x :: L2 ++ x :: L3).length := by
        simp [L']
      have hch' : L'.IsChain G.Adj := by
        have h1 : (L1 ++ x :: (L2 ++ x :: L3)).IsChain G.Adj := by simpa [List.append_assoc] using hch
        rw [List.isChain_append] at h1
        have h2 : (x :: L3).IsChain G.Adj := by
          have hsub : (x :: L3) <:+ (x :: L2 ++ x :: L3) := by
            refine ⟨x :: L2, ?_⟩; simp
          exact h1.2.1.suffix hsub
        rw [List.isChain_append]
        refine ⟨h1.1, h2, ?_⟩
        intro a ha b hb
        exact h1.2.2 a ha b (by simp only [List.head?_cons] at hb ⊢; exact hb)
      have hne' : L' ≠ [] := by simp [L']
      obtain ⟨P, hsp, hsub, hPne, hhd, hlast⟩ := ih L'.length hlen L' hch' hne' rfl
      refine ⟨P, hsp, fun z hz => ?_, hPne, ?_, ?_⟩
      · have hz' := hsub z hz
        simp only [L', List.mem_append, List.mem_cons] at hz' ⊢
        rcases hz' with h | rfl | h
        · exact Or.inl (Or.inl h)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr h)
      · rw [hhd]
        cases L1 with
        | nil => simp [L']
        | cons a t => simp [L']
      · rw [hlast]
        have heq1 : (L1 ++ x :: L3).getLast hne' = (x :: L3).getLast (List.cons_ne_nil _ _) :=
          List.getLast_append_of_ne_nil _ (List.cons_ne_nil x L3)
        have heq2 : ((L1 ++ x :: L2) ++ x :: L3).getLast hne =
            (x :: L3).getLast (List.cons_ne_nil _ _) :=
          List.getLast_append_of_ne_nil _ (List.cons_ne_nil x L3)
        simp only [L']
        exact heq1.trans heq2.symm

/-- Trim a nonempty simple path ending in `T` to its shortest prefix ending in `T`. -/
lemma trim_path_first_hit [DecidableEq V] {G : SimpleGraph V} {T : Finset V}
    {L : List V} (hsp : IsSimplePath G L) (hne : L ≠ []) (hlast : L.getLast hne ∈ T) :
    ∃ P : List V, IsSimplePath G P ∧ (∀ x ∈ P, x ∈ L) ∧ P.length ≤ L.length ∧
      ∃ hP : P ≠ [], P.head hP = L.head hne ∧ P.getLast hP ∈ T ∧
        ∀ x ∈ P.dropLast, x ∉ T := by
  induction L with
  | nil => exact (hne rfl).elim
  | cons a t ih =>
    by_cases ha : a ∈ T
    · refine ⟨[a], ⟨List.nodup_singleton a, List.isChain_singleton a⟩,
        fun x hx => by simp [List.mem_singleton.mp hx], by simp, List.cons_ne_nil _ _, rfl, ha, by simp⟩
    · cases t with
      | nil => simp at hlast; exact (ha hlast).elim
      | cons b t' =>
        have hsp_t : IsSimplePath G (b :: t') :=
          ⟨(List.nodup_cons.mp hsp.1).2, (List.isChain_cons_cons.mp hsp.2).2⟩
        have hlast_t : (b :: t').getLast (List.cons_ne_nil _ _) ∈ T := by simpa using hlast
        obtain ⟨P, hPsp, hPsub, hPlen, hPne, hPhd, hPlast, hPdrop⟩ :=
          ih hsp_t (List.cons_ne_nil _ _) hlast_t
        have haP : a ∉ P := fun h => (List.nodup_cons.mp hsp.1).1 (hPsub a h)
        have hab : G.Adj a (P.head hPne) := by
          rw [hPhd]; exact (List.isChain_cons_cons.mp hsp.2).1
        refine ⟨a :: P, ⟨List.nodup_cons.mpr ⟨haP, hPsp.1⟩, ?_⟩, ?_, by simp; omega,
          List.cons_ne_nil _ _, rfl, ?_, ?_⟩
        · cases P with
          | nil => exact (hPne rfl).elim
          | cons p ps => exact List.isChain_cons_cons.mpr ⟨hab, hPsp.2⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hxt
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem a (hPsub x hxt)
        · simpa [List.getLast_cons hPne] using hPlast
        · intro x hx
          cases P with
          | nil => exact (hPne rfl).elim
          | cons p ps =>
            simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil p ps), List.mem_cons] at hx
            rcases hx with rfl | hxp
            · exact ha
            · exact hPdrop x hxp

/-- Trim a simple path from `A` to `B` (`Disjoint A B`) to a subpath from `A` to `B` whose
    strictly internal vertices avoid `A ∪ B`. -/
lemma trim_path_between_disjoint [DecidableEq V] {G : SimpleGraph V} {A B : Finset V}
    (hAB : Disjoint A B) {L : List V} (hsp : IsSimplePath G L) (hne : L ≠ [])
    (hhd : L.head hne ∈ A) (hlast : L.getLast hne ∈ B) :
    ∃ P : List V, IsSimplePath G P ∧ (∀ x ∈ P, x ∈ L) ∧ 2 ≤ P.length ∧
      ∃ hP : P ≠ [], P.head hP ∈ A ∧ P.getLast hP ∈ B ∧
        ∀ i : Fin P.length, 0 < i.val → i.val + 1 < P.length →
          P[i] ∉ A ∧ P[i] ∉ B := by
  obtain ⟨P1, hP1sp, hP1sub, _, hP1ne, hP1hd, hP1last, hP1drop⟩ :=
    trim_path_first_hit hsp hne hlast
  have hrev_ne : P1.reverse ≠ [] := List.reverse_ne_nil_iff.mpr hP1ne
  have hrev_last : P1.reverse.getLast hrev_ne ∈ A := by
    rw [List.getLast_reverse, hP1hd]; exact hhd
  obtain ⟨P2, hP2sp, hP2sub, _, hP2ne, hP2hd, hP2last, hP2drop⟩ :=
    trim_path_first_hit hP1sp.reverse hrev_ne hrev_last
  let P := P2.reverse
  have hPne : P ≠ [] := List.reverse_ne_nil_iff.mpr hP2ne
  have hPhdA : P.head hPne ∈ A := by
    simpa [P, List.head_reverse] using hP2last
  have hPlastB : P.getLast hPne ∈ B := by
    have : P.getLast hPne = P1.getLast hP1ne := by
      rw [List.getLast_reverse, hP2hd, List.head_reverse]
    rw [this]; exact hP1last
  have hPlen : 2 ≤ P.length := by
    by_contra hlt
    have hpos : 0 < P.length := List.length_pos_iff_ne_nil.mpr hPne
    have h1 : P.length = 1 := by omega
    have hhd_eq : P.head hPne = P.getLast hPne := by
      rw [List.head_eq_getElem, List.getLast_eq_getElem]; congr 1; omega
    exact Finset.disjoint_left.mp hAB hPhdA (hhd_eq ▸ hPlastB)
  refine ⟨P, hP2sp.reverse, fun x hx => hP1sub x (List.mem_reverse.mp (hP2sub x (List.mem_reverse.mp hx))),
    hPlen, hPne, hPhdA, hPlastB, ?_⟩
  intro i hi0 hilt
  have hnotA : P[i] ∉ A := by
    have hmem_drop : P[i] ∈ P2.dropLast := by
      have hlen_eq : P.length = P2.length := List.length_reverse
      have hi' : P2.length - 1 - i.val < P2.dropLast.length := by
        rw [List.length_dropLast]; omega
      have hget : P[i] = P2.dropLast[P2.length - 1 - i.val] := by
        rw [List.getElem_dropLast]
        have hlt_rev : i.val < P2.reverse.length := i.isLt
        change P2.reverse[i.val]'hlt_rev = P2[P2.length - 1 - i.val]'(by omega)
        rw [List.getElem_reverse]
      rw [hget]
      exact List.getElem_mem hi'
    exact hP2drop _ hmem_drop
  have hnotB : P[i] ∉ B := by
    have hmem_P1 : P[i] ∈ P1 := List.mem_reverse.mp (hP2sub _ (List.mem_reverse.mp (List.getElem_mem i.isLt)))
    have hne_last : P[i] ≠ P1.getLast hP1ne := by
      intro heq
      have hlast_eq : P.getLast hPne = P1.getLast hP1ne := by
        rw [List.getLast_reverse, hP2hd, List.head_reverse]
      rw [← hlast_eq, List.getLast_eq_getElem] at heq
      have hlen_rev : P2.reverse.length = P.length := rfl
      have hinj := (List.nodup_iff_injective_getElem.mp hP2sp.reverse.1)
        (a₁ := ⟨i.val, i.isLt⟩) (a₂ := ⟨P.length - 1, by omega⟩) heq
      have hv := congrArg (Fin.val : Fin P2.reverse.length → ℕ) hinj; dsimp only at hv; omega
    have hmem_drop : P[i] ∈ P1.dropLast := by
      have hdecomp := List.dropLast_append_getLast hP1ne
      rw [← hdecomp, List.mem_append, List.mem_singleton] at hmem_P1
      exact hmem_P1.resolve_right hne_last
    exact hP1drop _ hmem_drop
  exact ⟨hnotA, hnotB⟩

/-- Convert a simple path `L` inside `S` to `HasPathIn G S (L.length - 1)`. -/
lemma IsSimplePath.to_hasPathIn {G : SimpleGraph V} {S : Finset V} {L : List V}
    (hsp : IsSimplePath G L) (hmem : ∀ x ∈ L, x ∈ S) (hne : L ≠ []) :
    HasPathIn G S (L.length - 1) (L.head hne) (L.getLast hne) := by
  have hpos : 0 < L.length := List.length_pos_iff_ne_nil.mpr hne
  refine ⟨fun i => L[i.val]'(by omega), ?_, fun i => hmem _ (List.getElem_mem _), ?_, ?_, ?_⟩
  · intro i j heq
    have := (List.nodup_iff_injective_getElem.mp hsp.1)
      (a₁ := ⟨i.val, by omega⟩) (a₂ := ⟨j.val, by omega⟩) heq
    exact Fin.ext (congrArg (Fin.val : Fin L.length → ℕ) this)
  · exact (List.head_eq_getElem hne).symm
  · exact (List.getLast_eq_getElem hne).symm
  · intro i
    exact List.isChain_iff_getElem.mp hsp.2 i.val (by omega)

/-- Convert `HasPathIn G S len u v` to a `List V` simple path of length `len + 1`. -/
lemma HasPathIn.to_isSimplePath {G : SimpleGraph V} {S : Finset V} {len : ℕ} {u v : V}
    (hp : HasPathIn G S len u v) :
    ∃ L : List V, IsSimplePath G L ∧ (∀ x ∈ L, x ∈ S) ∧ L.length = len + 1 ∧
      ∃ h : L ≠ [], L.head h = u ∧ L.getLast h = v := by
  obtain ⟨f, hinj, hmem, h0, hlast, hadj⟩ := hp
  let L := List.ofFn f
  have hlen : L.length = len + 1 := List.length_ofFn
  have hne : L ≠ [] := by intro h; rw [h] at hlen; simp at hlen
  refine ⟨L, ⟨?_, ?_⟩, ?_, hlen, hne, ?_, ?_⟩
  · rw [List.nodup_iff_injective_getElem]
    intro i j heq
    have hi : i.val < len + 1 := by omega
    have hj : j.val < len + 1 := by omega
    simp only [L, List.getElem_ofFn] at heq
    have := congrArg Fin.val (hinj heq)
    exact Fin.ext this
  · rw [List.isChain_iff_getElem]
    intro i hi
    have hi' : i < len := by omega
    simp only [L, List.getElem_ofFn]
    exact hadj ⟨i, hi'⟩
  · intro x hx
    rw [List.mem_ofFn] at hx
    obtain ⟨i, rfl⟩ := hx
    exact hmem i
  · rw [List.head_eq_getElem]; simp only [L, List.getElem_ofFn]; exact h0
  · rw [List.getLast_eq_getElem]; simp only [L, List.getElem_ofFn]
    convert hlast using 2 <;> exact Fin.ext (by simp)

/-- Reachability inside `T : Finset V`. -/
def reachableIn (G : SimpleGraph V) (T : Finset V) (u v : V) : Prop :=
  ∃ L : List V, IsSimplePath G L ∧ (∀ x ∈ L, x ∈ T) ∧
    ∃ h : L ≠ [], L.head h = u ∧ L.getLast h = v

lemma reachableIn_refl {G : SimpleGraph V} {T : Finset V} {u : V} (hu : u ∈ T) :
    reachableIn G T u u :=
  ⟨[u], ⟨List.nodup_singleton u, List.isChain_singleton u⟩,
    fun x hx => by rw [List.mem_singleton.mp hx]; exact hu, List.cons_ne_nil _ _, rfl, rfl⟩

lemma reachableIn_symm {G : SimpleGraph V} {T : Finset V} {u v : V}
    (h : reachableIn G T u v) : reachableIn G T v u := by
  obtain ⟨L, hsp, hmem, hne, hhd, hlast⟩ := h
  refine ⟨L.reverse, hsp.reverse, fun x hx => hmem x (List.mem_reverse.mp hx),
    List.reverse_ne_nil_iff.mpr hne, ?_, ?_⟩
  · rw [List.head_reverse]; exact hlast
  · rw [List.getLast_reverse]; exact hhd

lemma reachableIn_trans [DecidableEq V] {G : SimpleGraph V} {T : Finset V} {u v w : V}
    (h1 : reachableIn G T u v) (h2 : reachableIn G T v w) :
    reachableIn G T u w := by
  obtain ⟨L1, hsp1, hmem1, hne1, hhd1, hlast1⟩ := h1
  obtain ⟨L2, hsp2, hmem2, hne2, hhd2, hlast2⟩ := h2
  cases L2 with
  | nil => exact (hne2 rfl).elim
  | cons b t2 =>
    have hb : b = v := hhd2
    let W := L1 ++ t2
    have hWne : W ≠ [] := by simp [W, hne1]
    have hWch : W.IsChain G.Adj := by
      rw [List.isChain_append]
      refine ⟨hsp1.2, ?_, ?_⟩
      · cases t2 with
        | nil => simp
        | cons c t3 => exact (List.isChain_cons_cons.mp hsp2.2).2
      · intro x hx y hy
        rw [List.getLast?_eq_some_getLast hne1, Option.mem_def, Option.some.injEq] at hx
        cases t2 with
        | nil => simp at hy
        | cons c t3 =>
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
          rw [← hx, hlast1, ← hb, ← hy]
          exact (List.isChain_cons_cons.mp hsp2.2).1
    obtain ⟨P, hPsp, hPsub, hPne, hPhd, hPlast⟩ := walk_to_simplePath W hWch hWne
    refine ⟨P, hPsp, fun x hx => ?_, hPne, ?_, ?_⟩
    · rcases List.mem_append.mp (hPsub x hx) with h | h
      · exact hmem1 x h
      · exact hmem2 x (List.mem_cons_of_mem b h)
    · rw [hPhd, List.head_append_of_ne_nil hne1]; exact hhd1
    · rw [hPlast]
      cases t2 with
      | nil =>
        simp only [W, List.append_nil]
        rw [hlast1, ← hb]
        simpa using hlast2
      | cons c t3 =>
        rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil c t3)]
        simpa using hlast2

lemma reachableIn_of_adj {G : SimpleGraph V} {T : Finset V} {u v : V}
    (hu : u ∈ T) (hv : v ∈ T) (hadj : G.Adj u v) : reachableIn G T u v :=
  ⟨[u, v], ⟨by simp [hadj.ne], List.isChain_cons_cons.mpr ⟨hadj, List.isChain_singleton v⟩⟩,
    fun x hx => by rcases List.mem_cons.mp hx with rfl | h; exact hu; rw [List.mem_singleton.mp h]; exact hv,
    List.cons_ne_nil _ _, rfl, rfl⟩

/-- Connected component of `u` inside `T`. -/
def compIn [DecidableEq V] (G : SimpleGraph V) (T : Finset V) (u : V) : Finset V :=
  T.filter (reachableIn G T u)

/-- Set of connected components of `G` induced on `T`. -/
def componentsIn [DecidableEq V] (G : SimpleGraph V) (T : Finset V) : Finset (Finset V) :=
  T.image (compIn G T)

lemma mem_compIn_self [DecidableEq V] {G : SimpleGraph V} {T : Finset V} {u : V} (hu : u ∈ T) :
    u ∈ compIn G T u :=
  mem_filter.mpr ⟨hu, reachableIn_refl hu⟩

lemma compIn_subset [DecidableEq V] (G : SimpleGraph V) (T : Finset V) (u : V) :
    compIn G T u ⊆ T :=
  filter_subset _ _

lemma compIn_eq_of_mem [DecidableEq V] {G : SimpleGraph V} {T : Finset V} {u v : V}
    (hv : v ∈ compIn G T u) : compIn G T v = compIn G T u := by
  have hru := (mem_filter.mp hv).2
  ext w
  simp only [compIn, mem_filter]
  exact ⟨fun ⟨hw, hr⟩ => ⟨hw, reachableIn_trans hru hr⟩,
    fun ⟨hw, hr⟩ => ⟨hw, reachableIn_trans (reachableIn_symm hru) hr⟩⟩

lemma compIn_no_edge_out [DecidableEq V] {G : SimpleGraph V} {T : Finset V} {u x y : V}
    (hx : x ∈ compIn G T u) (hy : y ∈ T) (hadj : G.Adj x y) :
    y ∈ compIn G T u := by
  have hxT : x ∈ T := (mem_filter.mp hx).1
  have hrux : reachableIn G T u x := (mem_filter.mp hx).2
  exact mem_filter.mpr ⟨hy, reachableIn_trans hrux (reachableIn_of_adj hxT hy hadj)⟩

lemma compIn_connected [DecidableEq V] {G : SimpleGraph V} {T : Finset V} {u : V} :
    IsConnectedOn G (compIn G T u) := by
  intro a ha b hb
  have hra : reachableIn G T u a := (mem_filter.mp ha).2
  have hrb : reachableIn G T u b := (mem_filter.mp hb).2
  obtain ⟨L, hsp, hmem, hne, hhd, hlast⟩ := reachableIn_trans (reachableIn_symm hra) hrb
  refine ⟨L, hsp, fun x hx => ?_, hne, hhd, hlast⟩
  -- Every vertex on a path in `T` starting at `a ∈ compIn G T u` is reachable from `u` inside `T`.
  obtain ⟨L1, L2, rfl⟩ := List.append_of_mem hx
  let P := L1 ++ [x]
  have hPsub : P <+: L1 ++ x :: L2 := ⟨L2, by simp [P]⟩
  have hPne : P ≠ [] := by simp [P]
  have hPhd : P.head hPne = a := by
    cases L1 with
    | nil => simpa [P] using hhd
    | cons c cs => simpa [P] using hhd
  have hPlast : P.getLast hPne = x := by simp [P]
  have hrax : reachableIn G T a x :=
    ⟨P, ⟨hsp.1.sublist hPsub.sublist, hsp.2.prefix hPsub⟩,
      fun y hy => hmem y (hPsub.subset hy), hPne, hPhd, hPlast⟩
  exact mem_filter.mpr ⟨hmem x hx, reachableIn_trans hra hrax⟩

lemma componentsIn_subset [DecidableEq V] {G : SimpleGraph V} {T J : Finset V}
    (hJ : J ∈ componentsIn G T) : J ⊆ T := by
  obtain ⟨u, _, rfl⟩ := mem_image.mp hJ
  exact compIn_subset G T u

lemma componentsIn_nonempty [DecidableEq V] {G : SimpleGraph V} {T J : Finset V}
    (hJ : J ∈ componentsIn G T) : J.Nonempty := by
  obtain ⟨u, hu, rfl⟩ := mem_image.mp hJ
  exact ⟨u, mem_compIn_self hu⟩

lemma componentsIn_connected [DecidableEq V] {G : SimpleGraph V} {T J : Finset V}
    (hJ : J ∈ componentsIn G T) : IsConnectedOn G J := by
  obtain ⟨u, _, rfl⟩ := mem_image.mp hJ
  exact compIn_connected

lemma componentsIn_no_edge_out [DecidableEq V] {G : SimpleGraph V} {T J : Finset V}
    (hJ : J ∈ componentsIn G T) {x y : V} (hx : x ∈ J) (hy : y ∈ T) (hadj : G.Adj x y) :
    y ∈ J := by
  obtain ⟨u, _, rfl⟩ := mem_image.mp hJ
  exact compIn_no_edge_out hx hy hadj

lemma componentsIn_pairwiseDisjoint [DecidableEq V] (G : SimpleGraph V) (T : Finset V) :
    (componentsIn G T : Set (Finset V)).PairwiseDisjoint id := by
  intro J1 hJ1 J2 hJ2 hne
  obtain ⟨u1, _, rfl⟩ := mem_image.mp hJ1
  obtain ⟨u2, _, rfl⟩ := mem_image.mp hJ2
  rw [Function.onFun, id, id, Finset.disjoint_left]
  intro x hx1 hx2
  exact hne ((compIn_eq_of_mem hx1).symm.trans (compIn_eq_of_mem hx2))

lemma componentsIn_biUnion [DecidableEq V] (G : SimpleGraph V) (T : Finset V) :
    (componentsIn G T).biUnion id = T := by
  ext x
  simp only [mem_biUnion, id]
  constructor
  · rintro ⟨J, hJ, hxJ⟩; exact componentsIn_subset hJ hxJ
  · intro hx; exact ⟨compIn G T x, mem_image.mpr ⟨x, hx, rfl⟩, mem_compIn_self hx⟩

lemma componentsIn_card_sum [DecidableEq V] (G : SimpleGraph V) (T : Finset V) :
    ∑ J ∈ componentsIn G T, J.card = T.card := by
  have h := card_biUnion (componentsIn_pairwiseDisjoint G T)
  rw [componentsIn_biUnion] at h
  exact h.symm

lemma componentsIn_crossEdges_sum [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (W T : Finset V) :
    crossEdges G W T = ∑ J ∈ componentsIn G T, crossEdges G W J := by
  rw [crossEdges_comm, crossEdges_eq_sum_degIn]
  conv_lhs => rw [← componentsIn_biUnion G T]
  rw [sum_biUnion (componentsIn_pairwiseDisjoint G T)]
  refine sum_congr rfl fun J _ => ?_
  rw [crossEdges_comm, crossEdges_eq_sum_degIn]; rfl

lemma componentsIn_edgeCountIn_sum [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : Finset V) :
    edgeCountIn G T = ∑ J ∈ componentsIn G T, edgeCountIn G J := by
  have h2 : 2 * edgeCountIn G T = ∑ J ∈ componentsIn G T, 2 * edgeCountIn G J := by
    rw [two_mul_edgeCountIn_eq_sum_degIn]
    rw [show (∑ u ∈ T, degIn G T u) = ∑ u ∈ (componentsIn G T).biUnion id, degIn G T u by
      rw [componentsIn_biUnion]]
    rw [sum_biUnion (componentsIn_pairwiseDisjoint G T)]
    refine sum_congr rfl fun J hJ => ?_
    rw [two_mul_edgeCountIn_eq_sum_degIn]
    refine sum_congr rfl fun x hx => ?_
    unfold degIn; congr 1; ext y
    simp only [mem_filter]
    exact ⟨fun ⟨hyT, hadj⟩ => ⟨componentsIn_no_edge_out hJ hx hyT hadj, hadj⟩,
      fun ⟨hyJ, hadj⟩ => ⟨componentsIn_subset hJ hyJ, hadj⟩⟩
  rw [← mul_sum] at h2
  omega

/-- Every vertex in a 2-connected `S` has degree at least 2 in `S`. -/
lemma twoConnected_deg_ge_two [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} (h2c : IsTwoConnectedOn G S) {x : V} (hx : x ∈ S) :
    2 ≤ degIn G S x := by
  by_contra hlt
  push Not at hlt
  have hne_sdiff : (S.erase x).Nonempty := by
    rw [← card_pos, card_erase_of_mem hx]; have := h2c.1; omega
  by_cases h0 : degIn G S x = 0
  · obtain ⟨y, hy⟩ := hne_sdiff
    obtain ⟨L, hsp, hmem, hne, hhd, hlast⟩ := h2c.connected x hx y (mem_of_mem_erase hy)
    cases L with
    | nil => exact hne rfl
    | cons a t =>
      cases t with
      | nil =>
        have : x = y := hhd.symm.trans hlast
        exact (mem_erase.mp hy).1 this.symm
      | cons b t' =>
        have ha : a = x := hhd
        have hadj : G.Adj x b := ha ▸ (List.isChain_cons_cons.mp hsp.2).1
        have hbS : b ∈ S := hmem b (List.mem_cons_of_mem a List.mem_cons_self)
        have hpos : 0 < degIn G S x := card_pos.mpr ⟨b, mem_filter.mpr ⟨hbS, hadj⟩⟩
        omega
  · have h1 : degIn G S x = 1 := by omega
    obtain ⟨y, hy_eq⟩ := card_eq_one.mp h1
    have hy_mem : y ∈ S.filter (G.Adj x) := hy_eq ▸ mem_singleton_self y
    have hyS : y ∈ S := (mem_filter.mp hy_mem).1
    have hxy : G.Adj x y := (mem_filter.mp hy_mem).2
    have hcard_rem : 0 < ((S.erase y).erase x).card := by
      have h1' := card_erase_of_mem hyS
      have h2' := card_erase_of_mem (mem_erase.mpr ⟨hxy.ne, hx⟩)
      have := h2c.1; omega
    obtain ⟨z, hz⟩ := card_pos.mp hcard_rem
    have hz_ey : z ∈ S.erase y := mem_of_mem_erase hz
    have hzx : z ≠ x := (mem_erase.mp hz).1
    obtain ⟨L, hsp, hmem, hne, hhd, hlast⟩ :=
      h2c.2 y hyS x (mem_erase.mpr ⟨hxy.ne, hx⟩) z hz_ey
    cases L with
    | nil => exact hne rfl
    | cons a t =>
      cases t with
      | nil => exact hzx (hlast.symm.trans hhd)
      | cons b t' =>
        have ha : a = x := hhd
        have hadj : G.Adj x b := ha ▸ (List.isChain_cons_cons.mp hsp.2).1
        have hb_ey : b ∈ S.erase y := hmem b (List.mem_cons_of_mem a List.mem_cons_self)
        have hb_filt : b ∈ S.filter (G.Adj x) := mem_filter.mpr ⟨mem_of_mem_erase hb_ey, hadj⟩
        rw [hy_eq, mem_singleton] at hb_filt
        exact (mem_erase.mp hb_ey).1 hb_filt

/-- Every component `J` of `S \ W` (`W ⊆ S`, `2 ≤ W.card`) inside a 2-connected `S` has
    neighbors at two distinct vertices of `W`. -/
lemma comp_has_two_ports [DecidableEq V] {G : SimpleGraph V} {S W J : Finset V}
    (h2c : IsTwoConnectedOn G S) (hWsub : W ⊆ S) (hW : 2 ≤ W.card)
    (hJ : J ∈ componentsIn G (S \ W)) :
    ∃ w1 ∈ W, ∃ w2 ∈ W, w1 ≠ w2 ∧ (∃ x ∈ J, G.Adj w1 x) ∧ (∃ y ∈ J, G.Adj w2 y) := by
  -- First find one port `w1 ∈ W` adjacent to some `x1 ∈ J`.
  obtain ⟨u, huJ⟩ := componentsIn_nonempty hJ
  have huS : u ∈ S := (mem_sdiff.mp (componentsIn_subset hJ huJ)).1
  have huNotW : u ∉ W := (mem_sdiff.mp (componentsIn_subset hJ huJ)).2
  obtain ⟨w0, hw0W⟩ := card_pos.mp (by omega : 0 < W.card)
  obtain ⟨L1, hsp1, hmem1, hne1, hhd1, hlast1⟩ := h2c.connected u huS w0 (hWsub hw0W)
  obtain ⟨P1, hP1sp, hP1sub, _, hP1ne, hP1hd, hP1last, hP1drop⟩ :=
    trim_path_first_hit hsp1 hne1 (hlast1 ▸ hw0W)
  have hP1len : 2 ≤ P1.length := by
    cases P1 with
    | nil => exact (hP1ne rfl).elim
    | cons a t =>
      cases t with
      | nil =>
        have : a = u := hP1hd.trans hhd1
        have : u ∈ W := this ▸ hP1last
        exact (huNotW this).elim
      | cons b t' => simp
  let w1 := P1.getLast hP1ne
  have hw1W : w1 ∈ W := hP1last
  have hx1_adj : ∃ x ∈ J, G.Adj w1 x := by
    -- Every vertex of `P1.dropLast` lies in `S \ W`, so `P1.dropLast` is a path in `S \ W` starting at `u ∈ J`!
    have hdrop_in_J : ∀ i (hi : i < P1.dropLast.length), P1.dropLast[i] ∈ J := by
      intro i
      induction i with
      | zero =>
        intro hi
        have hget : P1.dropLast[0]'hi = P1.head hP1ne := by
          rw [List.getElem_dropLast, List.head_eq_getElem]
        rw [hget, hP1hd, hhd1]; exact huJ
      | succ k ih =>
        intro hi
        have hprev : P1.dropLast[k]'(by omega) ∈ J := ih (by omega)
        have hcur_notW : P1.dropLast[k + 1]'hi ∉ W := hP1drop _ (List.getElem_mem hi)
        have hcur_S : P1.dropLast[k + 1]'hi ∈ S :=
          hmem1 _ (hP1sub _ (List.mem_of_mem_dropLast (List.getElem_mem hi)))
        have hadj : G.Adj (P1.dropLast[k]'(by omega)) (P1.dropLast[k + 1]'hi) := by
          rw [List.getElem_dropLast, List.getElem_dropLast]
          exact List.isChain_iff_getElem.mp hP1sp.2 k (by rw [List.length_dropLast] at hi; omega)
        exact componentsIn_no_edge_out hJ hprev (mem_sdiff.mpr ⟨hcur_S, hcur_notW⟩) hadj
    have hpen : P1.length - 2 < P1.dropLast.length := by rw [List.length_dropLast]; omega
    let x1 := P1.dropLast[P1.length - 2]'hpen
    have hx1J : x1 ∈ J := hdrop_in_J (P1.length - 2) hpen
    have hadj : G.Adj x1 w1 := by
      dsimp only [x1, w1]
      rw [List.getElem_dropLast, List.getLast_eq_getElem]
      have hst := List.isChain_iff_getElem.mp hP1sp.2 (P1.length - 2) (by omega)
      convert hst using 2 <;> omega
    exact ⟨x1, hx1J, hadj.symm⟩
  -- Now delete `w1` and connect `u ∈ J` to any `w2_target ∈ W.erase w1` inside `S.erase w1`!
  obtain ⟨w0', hw0'W⟩ := card_pos.mp (by rw [card_erase_of_mem hw1W]; omega : 0 < (W.erase w1).card)
  have hu_e : u ∈ S.erase w1 := mem_erase.mpr ⟨fun h => huNotW (h ▸ hw1W), huS⟩
  have hw0'_e : w0' ∈ S.erase w1 := mem_erase.mpr ⟨(mem_erase.mp hw0'W).1, hWsub (mem_of_mem_erase hw0'W)⟩
  obtain ⟨L2, hsp2, hmem2, hne2, hhd2, hlast2⟩ := h2c.2 w1 (hWsub hw1W) u hu_e w0' hw0'_e
  obtain ⟨P2, hP2sp, hP2sub, _, hP2ne, hP2hd, hP2last, hP2drop⟩ :=
    trim_path_first_hit hsp2 hne2 (hlast2 ▸ mem_of_mem_erase hw0'W)
  have hP2len : 2 ≤ P2.length := by
    cases P2 with
    | nil => exact (hP2ne rfl).elim
    | cons a t =>
      cases t with
      | nil =>
        have : u ∈ W := (hP2hd.trans hhd2) ▸ hP2last
        exact (huNotW this).elim
      | cons b t' => simp
  let w2 := P2.getLast hP2ne
  have hw2W : w2 ∈ W := hP2last
  have hw2_ne : w1 ≠ w2 := fun h =>
    (mem_erase.mp (hmem2 w2 (hP2sub w2 (List.getLast_mem hP2ne)))).1 h.symm
  have hx2_adj : ∃ y ∈ J, G.Adj w2 y := by
    have hdrop_in_J : ∀ i (hi : i < P2.dropLast.length), P2.dropLast[i] ∈ J := by
      intro i
      induction i with
      | zero =>
        intro hi
        have hget : P2.dropLast[0]'hi = P2.head hP2ne := by
          rw [List.getElem_dropLast, List.head_eq_getElem]
        rw [hget, hP2hd, hhd2]; exact huJ
      | succ k ih =>
        intro hi
        have hprev : P2.dropLast[k]'(by omega) ∈ J := ih (by omega)
        have hcur_notW : P2.dropLast[k + 1]'hi ∉ W := hP2drop _ (List.getElem_mem hi)
        have hcur_S : P2.dropLast[k + 1]'hi ∈ S :=
          mem_of_mem_erase (hmem2 _ (hP2sub _ (List.mem_of_mem_dropLast (List.getElem_mem hi))))
        have hadj : G.Adj (P2.dropLast[k]'(by omega)) (P2.dropLast[k + 1]'hi) := by
          rw [List.getElem_dropLast, List.getElem_dropLast]
          exact List.isChain_iff_getElem.mp hP2sp.2 k (by rw [List.length_dropLast] at hi; omega)
        exact componentsIn_no_edge_out hJ hprev (mem_sdiff.mpr ⟨hcur_S, hcur_notW⟩) hadj
    have hpen : P2.length - 2 < P2.dropLast.length := by rw [List.length_dropLast]; omega
    let y := P2.dropLast[P2.length - 2]'hpen
    have hyJ : y ∈ J := hdrop_in_J (P2.length - 2) hpen
    have hadj : G.Adj y w2 := by
      dsimp only [y, w2]
      rw [List.getElem_dropLast, List.getLast_eq_getElem]
      have hst := List.isChain_iff_getElem.mp hP2sp.2 (P2.length - 2) (by omega)
      convert hst using 2 <;> omega
    exact ⟨y, hyJ, hadj.symm⟩
  exact ⟨w1, hw1W, w2, hw2W, hw2_ne, hx1_adj, hx2_adj⟩

/-- In a 2-connected `S`, any nonsingleton component `J` of `S \ W` (`2 ≤ W.card`) has two
    distinct attachment vertices adjacent to two distinct ports in `W`. Moreover, any
    specified port `w0 ∈ W` touching `J` can be chosen as one of the two ports! -/
lemma comp_nonsingleton_two_attachments_from [DecidableEq V] {G : SimpleGraph V}
    {S W J : Finset V} (h2c : IsTwoConnectedOn G S) (hWsub : W ⊆ S) (hW : 2 ≤ W.card)
    (hJ : J ∈ componentsIn G (S \ W)) (hJ2 : 2 ≤ J.card)
    {w0 : V} (hw0 : w0 ∈ W) {x0 : V} (hx0 : x0 ∈ J) (h0 : G.Adj w0 x0) :
    ∃ x1 ∈ J, ∃ x2 ∈ J, ∃ w2 ∈ W, x1 ≠ x2 ∧ w0 ≠ w2 ∧ G.Adj w0 x1 ∧ G.Adj w2 x2 := by
  -- Delete `x0` and find a path from any `u ∈ J.erase x0` to `W` inside `S.erase x0`.
  obtain ⟨u, hu⟩ := card_pos.mp (by rw [card_erase_of_mem hx0]; omega : 0 < (J.erase x0).card)
  have huJ : u ∈ J := mem_of_mem_erase hu
  have hux0 : u ≠ x0 := (mem_erase.mp hu).1
  have hx0S : x0 ∈ S := (mem_sdiff.mp (componentsIn_subset hJ hx0)).1
  have hu_e : u ∈ S.erase x0 := mem_erase.mpr ⟨hux0, (mem_sdiff.mp (componentsIn_subset hJ huJ)).1⟩
  have hw0_e : w0 ∈ S.erase x0 := mem_erase.mpr ⟨fun h => (mem_sdiff.mp (componentsIn_subset hJ hx0)).2 (h ▸ hw0), hWsub hw0⟩
  obtain ⟨L, hsp, hmem, hne, hhd, hlast⟩ := h2c.2 x0 hx0S u hu_e w0 hw0_e
  obtain ⟨P, hPsp, hPsub, _, hPne, hPhd, hPlast, hPdrop⟩ :=
    trim_path_first_hit hsp hne (hlast ▸ hw0)
  have hPlen : 2 ≤ P.length := by
    cases P with
    | nil => exact (hPne rfl).elim
    | cons a t =>
      cases t with
      | nil =>
        have : u ∈ W := (hPhd.trans hhd) ▸ hPlast
        exact ((mem_sdiff.mp (componentsIn_subset hJ huJ)).2 this).elim
      | cons b t' => simp
  have hdrop_in_J : ∀ i (hi : i < P.dropLast.length), P.dropLast[i] ∈ J := by
    intro i
    induction i with
    | zero =>
      intro hi
      have hget : P.dropLast[0]'hi = P.head hPne := by
        rw [List.getElem_dropLast, List.head_eq_getElem]
      rw [hget, hPhd, hhd]; exact huJ
    | succ k ih =>
      intro hi
      have hprev : P.dropLast[k]'(by omega) ∈ J := ih (by omega)
      have hcur_notW : P.dropLast[k + 1]'hi ∉ W := hPdrop _ (List.getElem_mem hi)
      have hcur_S : P.dropLast[k + 1]'hi ∈ S :=
        mem_of_mem_erase (hmem _ (hPsub _ (List.mem_of_mem_dropLast (List.getElem_mem hi))))
      have hadj : G.Adj (P.dropLast[k]'(by omega)) (P.dropLast[k + 1]'hi) := by
        rw [List.getElem_dropLast, List.getElem_dropLast]
        exact List.isChain_iff_getElem.mp hPsp.2 k (by rw [List.length_dropLast] at hi; omega)
      exact componentsIn_no_edge_out hJ hprev (mem_sdiff.mpr ⟨hcur_S, hcur_notW⟩) hadj
  have hpen : P.length - 2 < P.dropLast.length := by rw [List.length_dropLast]; omega
  let x1 := P.dropLast[P.length - 2]'hpen
  let w1 := P.getLast hPne
  have hx1J : x1 ∈ J := hdrop_in_J (P.length - 2) hpen
  have hx1_ne : x1 ≠ x0 :=
    (mem_erase.mp (hmem x1 (hPsub x1 (List.mem_of_mem_dropLast (List.getElem_mem hpen))))).1
  have hw1W : w1 ∈ W := hPlast
  have hadj1 : G.Adj w1 x1 := by
    dsimp only [x1, w1]
    rw [List.getElem_dropLast, List.getLast_eq_getElem]
    have hst := List.isChain_iff_getElem.mp hPsp.2 (P.length - 2) (by omega)
    exact (by convert hst using 2 <;> omega : G.Adj _ _).symm
  by_cases hww : w0 = w1
  · -- Both `x0` and `x1` (`x0 ≠ x1`) attach to `w0`; find another port `w2 ∈ W \ {w0}` touching `J`.
    obtain ⟨pa, hpa, pb, hpb, hpne, ⟨xa, hxa, ha⟩, ⟨xb, hxb, hb⟩⟩ :=
      comp_has_two_ports h2c hWsub hW hJ
    obtain ⟨w2, hw2W, hw2_ne, x2, hx2J, hadj2⟩ :
        ∃ w2 ∈ W, w0 ≠ w2 ∧ ∃ x2 ∈ J, G.Adj w2 x2 := by
      by_cases h1 : w0 = pa
      · exact ⟨pb, hpb, h1 ▸ hpne, xb, hxb, hb⟩
      · exact ⟨pa, hpa, h1, xa, hxa, ha⟩
    by_cases hxx : x0 = x2
    · exact ⟨x1, hx1J, x2, hx2J, w2, hw2W, hxx ▸ hx1_ne, hw2_ne, hww ▸ hadj1, hadj2⟩
    · exact ⟨x0, hx0, x2, hx2J, w2, hw2W, hxx, hw2_ne, h0, hadj2⟩
  · exact ⟨x0, hx0, x1, hx1J, w1, hw1W, hx1_ne.symm, hww, h0, hadj1⟩

/-- Rotate a cycle `C : Fin c → V` by `k` steps. -/
lemma HasCycleIn.rotate {G : SimpleGraph V} {S : Finset V} {c : ℕ}
    {C : Fin c → V} (hc : 0 < c) (hinj : Function.Injective C)
    (hmem : ∀ i, C i ∈ S)
    (hadj : ∀ i : Fin c, G.Adj (C i) (C ⟨(i.val + 1) % c, Nat.mod_lt _ hc⟩))
    (k : ℕ) :
    let C' : Fin c → V := fun i => C ⟨(i.val + k) % c, Nat.mod_lt _ hc⟩
    Function.Injective C' ∧ (∀ i, C' i ∈ S) ∧
      ∀ i : Fin c, G.Adj (C' i) (C' ⟨(i.val + 1) % c, Nat.mod_lt _ hc⟩) := by
  intro C'
  refine ⟨?_, fun i => hmem _, ?_⟩
  · intro i j heq
    have hval := congrArg Fin.val (hinj heq); dsimp only at hval
    have hmod : (i.val + k) % c = (j.val + k) % c := hval
    have hsub : i.val % c = j.val % c := by
      have h1 : (i.val + k + (c - k % c)) % c = (j.val + k + (c - k % c)) % c := by
        rw [Nat.add_mod, hmod, ← Nat.add_mod]
      have hk_lt : k % c < c := Nat.mod_lt k hc
      have h2 : ∀ a : ℕ, (a + k + (c - k % c)) % c = a % c := fun a => by
        have hq : k = c * (k / c) + k % c := (Nat.div_add_mod k c).symm
        have heq' : a + k + (c - k % c) = a + c * (k / c + 1) := by
          rw [Nat.mul_add, Nat.mul_one]; omega
        rw [heq', Nat.add_mul_mod_self_left]
      rwa [h2, h2] at h1
    rw [Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] at hsub
    exact Fin.ext hsub
  · intro i
    dsimp only [C']
    have hst := hadj ⟨(i.val + k) % c, Nat.mod_lt _ hc⟩
    convert hst using 2
    apply Fin.ext; dsimp only
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.mod_add_mod]
    congr 1; omega

/-- Reverse a cycle `C : Fin c → V`. -/
lemma HasCycleIn.reverse {G : SimpleGraph V} {S : Finset V} {c : ℕ}
    {C : Fin c → V} (hc : 0 < c) (hinj : Function.Injective C)
    (hmem : ∀ i, C i ∈ S)
    (hadj : ∀ i : Fin c, G.Adj (C i) (C ⟨(i.val + 1) % c, Nat.mod_lt _ hc⟩)) :
    let C' : Fin c → V := fun i => C ⟨(c - i.val) % c, Nat.mod_lt _ hc⟩
    Function.Injective C' ∧ (∀ i, C' i ∈ S) ∧
      ∀ i : Fin c, G.Adj (C' i) (C' ⟨(i.val + 1) % c, Nat.mod_lt _ hc⟩) := by
  intro C'
  refine ⟨?_, fun i => hmem _, ?_⟩
  · intro i j heq
    have hval := congrArg Fin.val (hinj heq); dsimp only at hval
    have hi := i.isLt; have hj := j.isLt
    by_cases h1 : i.val = 0 <;> by_cases h2 : j.val = 0
    · exact Fin.ext (by omega)
    · rw [h1, Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hval; omega
    · rw [h2, Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hval; omega
    · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hval; exact Fin.ext (by omega)
  · intro i
    dsimp only [C']
    have hi := i.isLt
    by_cases h0 : i.val = 0
    · have h1 : (c - i.val) % c = 0 := by rw [h0, Nat.sub_zero, Nat.mod_self]
      have h2 : (c - (i.val + 1) % c) % c = c - 1 := by
        by_cases hc1 : c = 1
        · subst hc1; simp
        · rw [h0, Nat.zero_add, Nat.mod_eq_of_lt (by omega : 1 < c),
            Nat.mod_eq_of_lt (by omega : c - 1 < c)]
      have hst := (hadj ⟨c - 1, by omega⟩).symm
      convert hst using 2
      · apply Fin.ext; dsimp only; rw [h1, show c - 1 + 1 = c by omega, Nat.mod_self]
      · apply Fin.ext; dsimp only; exact h2
    · by_cases hlast : i.val + 1 < c
      · have h1 : (c - i.val) % c = c - i.val := Nat.mod_eq_of_lt (by omega)
        have h2 : (c - (i.val + 1) % c) % c = c - i.val - 1 := by
          rw [Nat.mod_eq_of_lt hlast, Nat.mod_eq_of_lt (by omega)]; omega
        have hst := (hadj ⟨c - i.val - 1, by omega⟩).symm
        convert hst using 2
        · apply Fin.ext; dsimp only; rw [h1, show c - i.val - 1 + 1 = c - i.val by omega, Nat.mod_eq_of_lt (by omega)]
        · apply Fin.ext; dsimp only; exact h2
      · have h1 : (c - i.val) % c = 1 := by rw [show c - i.val = 1 by omega, Nat.mod_eq_of_lt (by omega)]
        have h2 : (c - (i.val + 1) % c) % c = 0 := by
          rw [show i.val + 1 = c by omega, Nat.mod_self, Nat.sub_zero, Nat.mod_self]
        have hst := (hadj ⟨0, hc⟩).symm
        convert hst using 2
        · apply Fin.ext; dsimp only; rw [h1]; exact (Nat.mod_eq_of_lt (by omega)).symm
        · apply Fin.ext; dsimp only; exact h2

/-- Close two internally disjoint `List V` simple paths between `u` and `v` (`2 ≤ len` each)
    into a cycle of length `(P.length - 1) + (Q.length - 1)`. -/
lemma HasCycleIn.of_two_simplePaths {G : SimpleGraph V} {S : Finset V}
    {P Q : List V} (hPsp : IsSimplePath G P) (hQsp : IsSimplePath G Q)
    (hPmem : ∀ x ∈ P, x ∈ S) (hQmem : ∀ x ∈ Q, x ∈ S)
    (hPlen : 2 ≤ P.length) (hQlen : 2 ≤ Q.length)
    (hPne : P ≠ []) (hQne : Q ≠ [])
    (hhd : P.head hPne = Q.head hQne) (hlast : P.getLast hPne = Q.getLast hQne)
    (hdisj : ∀ (i : Fin P.length) (j : Fin Q.length),
      0 < j.val → j.val + 1 < Q.length → P[i] ≠ Q[j]) :
    HasCycleIn G S ((P.length - 1) + (Q.length - 1)) := by
  let a := P.length - 1
  let b := Q.length - 1
  have ha : 1 ≤ a := by omega
  have hb : 1 ≤ b := by omega
  let f : Fin (a + 1) → V := fun i => P[i.val]'(by omega)
  let g : Fin (b + 1) → V := fun j => Q[j.val]'(by omega)
  refine HasCycleIn.of_two_paths ha hb (f := f) (g := g) ?_ ?_ ?_ ?_ rfl rfl ?_ ?_ ?_ ?_ ?_
  · intro i j heq
    have := (List.nodup_iff_injective_getElem.mp hPsp.1)
      (a₁ := ⟨i.val, by omega⟩) (a₂ := ⟨j.val, by omega⟩) heq
    exact Fin.ext (congrArg (Fin.val : Fin P.length → ℕ) this)
  · intro i j heq
    have := (List.nodup_iff_injective_getElem.mp hQsp.1)
      (a₁ := ⟨i.val, by omega⟩) (a₂ := ⟨j.val, by omega⟩) heq
    exact Fin.ext (congrArg (Fin.val : Fin Q.length → ℕ) this)
  · intro i; exact hPmem _ (List.getElem_mem _)
  · intro j; exact hQmem _ (List.getElem_mem _)
  · dsimp only [f, g]; rw [← List.head_eq_getElem hPne, ← List.head_eq_getElem hQne]; exact hhd.symm
  · dsimp only [f, g]; rw [← List.getLast_eq_getElem hPne, ← List.getLast_eq_getElem hQne]; exact hlast.symm
  · intro i; exact List.isChain_iff_getElem.mp hPsp.2 i.val (by omega)
  · intro j; exact List.isChain_iff_getElem.mp hQsp.2 j.val (by omega)
  · intro i j hj0 hjb
    exact hdisj ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)

/-- Replace the forward arc from `C i` to `C j` of length `d` (`1 ≤ d < c`) by an ear `P`
    from `C i` to `C j` of length `P.length - 1 ≥ 1` whose strict interior avoids `C`,
    producing a cycle of length `c - d + (P.length - 1)`. -/
lemma cycle_replace_arc {G : SimpleGraph V} {S : Finset V} {c : ℕ} (hc : 3 ≤ c)
    {C : Fin c → V} (hinj : Function.Injective C)
    (hmem : ∀ i, C i ∈ S)
    (hadj : ∀ i : Fin c, G.Adj (C i) (C ⟨(i.val + 1) % c, Nat.mod_lt _ (by omega)⟩))
    (i : Fin c) (d : ℕ) (hd1 : 1 ≤ d) (hdc : d < c)
    {P : List V} (hPsp : IsSimplePath G P) (hPmem : ∀ x ∈ P, x ∈ S)
    (hPlen : 2 ≤ P.length) (hPne : P ≠ [])
    (hPhd : P.head hPne = C i)
    (hPlast : P.getLast hPne = C ⟨(i.val + d) % c, Nat.mod_lt _ (by omega)⟩)
    (hPint : ∀ k : Fin P.length, 0 < k.val → k.val + 1 < P.length → ∀ r : Fin c, P[k] ≠ C r) :
    HasCycleIn G S (c - d + (P.length - 1)) := by
  -- Rotate `C` by `i.val` so that the arc is `[0 .. d]` and the remaining arc is `[d .. c]`.
  obtain ⟨hinj', hmem', hadj'⟩ := HasCycleIn.rotate (by omega) hinj hmem hadj i.val
  let C' : Fin c → V := fun r => C ⟨(r.val + i.val) % c, Nat.mod_lt _ (by omega)⟩
  let f : Fin (c - d + 1) → V := fun r => C' ⟨(d + r.val) % c, Nat.mod_lt _ (by omega)⟩
  -- `f 0 = C' d = C (i + d)` and `f (c - d) = C' 0 = C i`; use `P.reverse`!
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
  · intro r; exact hmem' _
  · intro k; exact hPmem _ (List.mem_reverse.mp (List.getElem_mem _))
  · dsimp only [f, g, C']
    rw [← List.head_eq_getElem (List.reverse_ne_nil_iff.mpr hPne), List.head_reverse, hPlast]
    congr 1; apply Fin.ext; dsimp only
    rw [Nat.add_zero, Nat.mod_eq_of_lt hdc, Nat.add_comm]
  · dsimp only [f, g, C']
    have h1 : P.reverse[P.length - 1]'(by simp; omega) = P.reverse.getLast (List.reverse_ne_nil_iff.mpr hPne) := by
      rw [List.getLast_eq_getElem]; congr 1; simp
    rw [h1, List.getLast_reverse, hPhd]
    congr 1; apply Fin.ext; dsimp only
    rw [show d + (c - d) = c by omega, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt i.isLt]
  · intro r
    dsimp only [f]
    have hr := r.isLt
    have hst := hadj' ⟨(d + r.val) % c, Nat.mod_lt _ (by omega)⟩
    convert hst using 2
    apply Fin.ext; dsimp only
    rw [Nat.mod_add_mod, Nat.add_assoc]
  · intro k
    exact List.isChain_iff_getElem.mp hPsp.reverse.2 k.val (by simp; omega)
  · intro r k hk0 hkb
    dsimp only [f, g, C']
    rw [List.getElem_reverse]
    exact (hPint ⟨P.length - 1 - k.val, by omega⟩ (by dsimp only; omega) (by dsimp only; omega) _).symm

/-- Reconnect a cycle `C : Fin c → V` by deleting two vertex-disjoint arcs `[i1 .. j1]`
    and `[i2 .. j2]` (`0 ≤ i1 < j1 < i2 < j2 < c`) and joining `C i1` to `C i2` by `P1` and
    `C j1` to `C j2` by `P2`, where `P1, P2` have mutually disjoint interiors off `C`.
    Produces a cycle of length `c - (j1 - i1) - (j2 - i2) + (P1.length - 1) + (P2.length - 1)`. -/
lemma cycle_reconnect {G : SimpleGraph V} {S : Finset V} {c : ℕ}
    {C : Fin c → V} (hinj : Function.Injective C)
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
      P1[k1] ≠ P2[k2]) :
    HasCycleIn G S (c - (j1 - i1) - (j2 - i2) + (P1.length - 1) + (P2.length - 1)) := by
  -- Path 1 (`C i1 → C j1`): `P1` from `C i1` to `C i2`, then reverse of `C[j1 .. i2]` to `C j1`.
  -- Path 2 (`C i1 → C j1`): reverse of `C[j2 .. c+i1]` from `C i1` to `C j2`, then `P2.reverse` to `C j1`.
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
  refine HasCycleIn.of_two_paths (a := a) (b := b) (by omega) (by omega)
    (u := C ⟨i1, by omega⟩) (v := C ⟨j1, by omega⟩)
    (f := f) (g := g) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · -- `f` injective
    intro r1 r2 heq
    dsimp only [f] at heq
    split_ifs at heq with h1 h2 h2
    · have := (List.nodup_iff_injective_getElem.mp hP1sp.1)
        (a₁ := ⟨r1.val, by omega⟩) (a₂ := ⟨r2.val, by omega⟩) heq
      exact Fin.ext (congrArg (Fin.val : Fin P1.length → ℕ) this)
    · by_cases h10 : r1.val = 0
      · have hP0 : P1[r1.val]'(by omega) = C ⟨i1, by omega⟩ := by
          have : P1[r1.val]'(by omega) = P1.head hP1ne := by rw [List.head_eq_getElem]; congr 1
          rw [this, hP1hd]
        rw [hP0] at heq
        have hv := congrArg Fin.val (hinj heq); dsimp only at hv; omega
      · by_cases h1a : r1.val = a1
        · have hPa : P1[r1.val]'(by omega) = C ⟨i2, by omega⟩ := by
            have : P1[r1.val]'(by omega) = P1.getLast hP1ne := by
              rw [List.getLast_eq_getElem]; congr 1
            rw [this, hP1last]
          rw [hPa] at heq
          have hv := congrArg Fin.val (hinj heq); dsimp only at hv; omega
        · exact (hP1int ⟨r1.val, by omega⟩ (by dsimp only; omega) (by dsimp only; omega) _ heq).elim
    · by_cases h20 : r2.val = 0
      · have hP0 : P1[r2.val]'(by omega) = C ⟨i1, by omega⟩ := by
          have : P1[r2.val]'(by omega) = P1.head hP1ne := by rw [List.head_eq_getElem]; congr 1
          rw [this, hP1hd]
        rw [hP0] at heq
        have hv := congrArg Fin.val (hinj heq); dsimp only at hv; omega
      · by_cases h2a : r2.val = a1
        · have hPa : P1[r2.val]'(by omega) = C ⟨i2, by omega⟩ := by
            have : P1[r2.val]'(by omega) = P1.getLast hP1ne := by
              rw [List.getLast_eq_getElem]; congr 1
            rw [this, hP1last]
          rw [hPa] at heq
          have hv := congrArg Fin.val (hinj heq); dsimp only at hv; omega
        · exact (hP1int ⟨r2.val, by omega⟩ (by dsimp only; omega) (by dsimp only; omega) _ heq.symm).elim
    · have hv := congrArg Fin.val (hinj heq); dsimp only at hv; exact Fin.ext (by omega)
  · -- `g` injective
    intro r1 r2 heq
    dsimp only [g] at heq
    split_ifs at heq with h1 h2 h2
    · have hv := congrArg Fin.val (hinj heq); dsimp only at hv
      by_cases c1 : r1.val ≤ i1 <;> by_cases c2 : r2.val ≤ i1
      · rw [show c + i1 - r1.val = c + (i1 - r1.val) by omega, Nat.add_mod_left,
            Nat.mod_eq_of_lt (by omega),
            show c + i1 - r2.val = c + (i1 - r2.val) by omega, Nat.add_mod_left,
            Nat.mod_eq_of_lt (by omega)] at hv; exact Fin.ext (by omega)
      · rw [show c + i1 - r1.val = c + (i1 - r1.val) by omega, Nat.add_mod_left,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
      · rw [Nat.mod_eq_of_lt (by omega),
            show c + i1 - r2.val = c + (i1 - r2.val) by omega, Nat.add_mod_left,
            Nat.mod_eq_of_lt (by omega)] at hv; omega
      · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv
        exact Fin.ext (by omega)
    · by_cases h2end : r2.val = b
      · have hP20 : P2[P2.length - 1 - (r2.val - m2)]'(by omega) = C ⟨j1, by omega⟩ := by
          have : P2[P2.length - 1 - (r2.val - m2)]'(by omega) = P2.head hP2ne := by
            rw [List.head_eq_getElem]; congr 1; omega
          rw [this, hP2hd]
        rw [hP20] at heq
        have hv := congrArg Fin.val (hinj heq); dsimp only at hv
        by_cases c1 : r1.val ≤ i1
        · rw [show c + i1 - r1.val = c + (i1 - r1.val) by omega, Nat.add_mod_left,
              Nat.mod_eq_of_lt (by omega)] at hv; omega
        · rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
      · exact (hP2int ⟨P2.length - 1 - (r2.val - m2), by omega⟩ (by dsimp only; omega) (by dsimp only; omega) _ heq.symm).elim
    · by_cases h1end : r1.val = b
      · have hP20 : P2[P2.length - 1 - (r1.val - m2)]'(by omega) = C ⟨j1, by omega⟩ := by
          have : P2[P2.length - 1 - (r1.val - m2)]'(by omega) = P2.head hP2ne := by
            rw [List.head_eq_getElem]; congr 1; omega
          rw [this, hP2hd]
        rw [hP20] at heq
        have hv := congrArg Fin.val (hinj heq); dsimp only at hv
        by_cases c2 : r2.val ≤ i1
        · rw [show c + i1 - r2.val = c + (i1 - r2.val) by omega, Nat.add_mod_left,
              Nat.mod_eq_of_lt (by omega)] at hv; omega
        · rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
      · exact (hP2int ⟨P2.length - 1 - (r1.val - m2), by omega⟩ (by dsimp only; omega) (by dsimp only; omega) _ heq).elim
    · have := (List.nodup_iff_injective_getElem.mp hP2sp.1)
        (a₁ := ⟨P2.length - 1 - (r1.val - m2), by omega⟩)
        (a₂ := ⟨P2.length - 1 - (r2.val - m2), by omega⟩) heq
      have hval := congrArg Fin.val this; dsimp only at hval
      exact Fin.ext (by omega)
  · intro r; dsimp only [f]; split_ifs; exact hP1mem _ (List.getElem_mem _); exact hmem _
  · intro r; dsimp only [g]; split_ifs; exact hmem _; exact hP2mem _ (List.getElem_mem _)
  · dsimp only [f]; rw [dite_eq_left (by omega)]
    rw [← List.head_eq_getElem hP1ne, hP1hd]
  · dsimp only [f]; rw [dite_eq_right (by omega)]
    congr 1; apply Fin.ext; dsimp only [a, m1]; omega
  · dsimp only [g]; rw [dite_eq_left (by omega)]
    congr 1; apply Fin.ext; dsimp only
    rw [Nat.sub_zero, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  · dsimp only [g]; rw [dite_eq_right (by omega)]
    have : P2[P2.length - 1 - (b - m2)]'(by omega) = P2.head hP2ne := by
      rw [List.head_eq_getElem]; congr 1; dsimp only [b, b2]; omega
    rw [this, hP2hd]
  · -- `f` adjacent
    intro r
    dsimp only [f]
    by_cases h1 : r.val + 1 ≤ a1
    · rw [dite_eq_left (by omega), dite_eq_left h1]
      exact List.isChain_iff_getElem.mp hP1sp.2 r.val (by omega)
    · by_cases h2 : r.val = a1
      · rw [dite_eq_left (by omega), dite_eq_right h1]
        have hPa : P1[r.val]'(by omega) = C ⟨i2, by omega⟩ := by
          have : P1[r.val]'(by omega) = P1.getLast hP1ne := by rw [List.getLast_eq_getElem]; congr 1
          rw [this, hP1last]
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
  · -- `g` adjacent
    intro r
    dsimp only [g]
    by_cases h1 : r.val + 1 ≤ m2
    · rw [dite_eq_left (by omega), dite_eq_left h1]
      have hst := (hadj ⟨(c + i1 - (r.val + 1)) % c, Nat.mod_lt _ (by omega)⟩).symm
      convert hst using 2
      apply Fin.ext; dsimp only
      rw [Nat.mod_add_mod]
      congr 1; omega
    · by_cases h2 : r.val = m2
      · rw [dite_eq_left (by omega), dite_eq_right h1]
        have hm2_mod : (c + i1 - r.val) % c = j2 := by
          rw [h2]; dsimp only [m2]; rw [show c + i1 - (c - j2 + i1) = j2 by omega, Nat.mod_eq_of_lt hj2]
        have hC : C ⟨(c + i1 - r.val) % c, Nat.mod_lt _ (by omega)⟩ = P2[P2.length - 1]'(by omega) := by
          rw [← List.getLast_eq_getElem hP2ne, hP2last]
          congr 1; exact Fin.ext hm2_mod
        rw [hC]
        have hst := (List.isChain_iff_getElem.mp hP2sp.2 (P2.length - 2) (by omega)).symm
        convert hst using 2 <;> omega
      · rw [dite_eq_right (by omega), dite_eq_right h1]
        have hst := (List.isChain_iff_getElem.mp hP2sp.2 (P2.length - 1 - (r.val + 1 - m2)) (by omega)).symm
        convert hst using 2 <;> omega
  · -- `f` and interior of `g` disjoint
    intro r1 r2 hr2_0 hr2_b
    dsimp only [f, g]
    split_ifs with h1 h2 h2
    · -- `P1[r1]` vs `C[(c + i1 - r2) % c]`
      by_cases h10 : r1.val = 0
      · have hP0 : P1[r1.val]'(by omega) = C ⟨i1, by omega⟩ := by
          have : P1[r1.val]'(by omega) = P1.head hP1ne := by rw [List.head_eq_getElem]; congr 1
          rw [this, hP1hd]
        rw [hP0]; intro heq
        have hv := congrArg Fin.val (hinj heq); dsimp only at hv
        by_cases c2 : r2.val ≤ i1
        · rw [show c + i1 - r2.val = c + (i1 - r2.val) by omega, Nat.add_mod_left,
              Nat.mod_eq_of_lt (by omega)] at hv; omega
        · rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
      · by_cases h1a : r1.val = a1
        · have hPa : P1[r1.val]'(by omega) = C ⟨i2, by omega⟩ := by
            have : P1[r1.val]'(by omega) = P1.getLast hP1ne := by
              rw [List.getLast_eq_getElem]; congr 1
            rw [this, hP1last]
          rw [hPa]; intro heq
          have hv := congrArg Fin.val (hinj heq); dsimp only at hv
          by_cases c2 : r2.val ≤ i1
          · rw [show c + i1 - r2.val = c + (i1 - r2.val) by omega, Nat.add_mod_left,
                Nat.mod_eq_of_lt (by omega)] at hv; omega
          · rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
        · exact hP1int ⟨r1.val, by omega⟩ (by dsimp only; omega) (by dsimp only; omega) _
    · -- `P1[r1]` vs `P2` interior
      by_cases h10 : r1.val = 0
      · have hP0 : P1[r1.val]'(by omega) = C ⟨i1, by omega⟩ := by
          have : P1[r1.val]'(by omega) = P1.head hP1ne := by rw [List.head_eq_getElem]; congr 1
          rw [this, hP1hd]
        rw [hP0]
        exact (hP2int ⟨P2.length - 1 - (r2.val - m2), by omega⟩ (by dsimp only; omega) (by dsimp only; omega) _).symm
      · by_cases h1a : r1.val = a1
        · have hPa : P1[r1.val]'(by omega) = C ⟨i2, by omega⟩ := by
            have : P1[r1.val]'(by omega) = P1.getLast hP1ne := by
              rw [List.getLast_eq_getElem]; congr 1
            rw [this, hP1last]
          rw [hPa]
          exact (hP2int ⟨P2.length - 1 - (r2.val - m2), by omega⟩ (by dsimp only; omega) (by dsimp only; omega) _).symm
        · exact hP12int ⟨r1.val, by omega⟩ ⟨P2.length - 1 - (r2.val - m2), by omega⟩
            (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)
    · -- `C[i2 - (r1 - a1)]` vs `C[(c + i1 - r2) % c]`
      intro heq
      have hv := congrArg Fin.val (hinj heq); dsimp only at hv
      by_cases c2 : r2.val ≤ i1
      · rw [show c + i1 - r2.val = c + (i1 - r2.val) by omega, Nat.add_mod_left,
            Nat.mod_eq_of_lt (by omega)] at hv; omega
      · rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
    · -- `C[i2 - (r1 - a1)]` vs `P2` interior
      exact (hP2int ⟨P2.length - 1 - (r2.val - m2), by omega⟩ (by dsimp only; omega) (by dsimp only; omega) _).symm

/-- Any 2-connected `S` contains a simple cycle of length at least 3. -/
lemma exists_cycle_of_twoConnected [DecidableEq V] {G : SimpleGraph V} {S : Finset V}
    (h2c : IsTwoConnectedOn G S) :
    ∃ L, 3 ≤ L ∧ HasCycleIn G S L := by
  obtain ⟨x, hx⟩ := card_pos.mp (by have := h2c.1; omega : 0 < S.card)
  have hdeg := twoConnected_deg_ge_two h2c hx
  unfold degIn at hdeg
  obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp (by omega : 1 < (S.filter (G.Adj x)).card)
  have haS := (mem_filter.mp ha).1; have hxa := (mem_filter.mp ha).2
  have hbS := (mem_filter.mp hb).1; have hxb := (mem_filter.mp hb).2
  obtain ⟨L, hsp, hmem, hne, hhd, hlast⟩ :=
    h2c.2 x hx a (mem_erase.mpr ⟨hxa.ne.symm, haS⟩) b (mem_erase.mpr ⟨hxb.ne.symm, hbS⟩)
  have hLlen : 2 ≤ L.length := by
    cases L with
    | nil => exact (hne rfl).elim
    | cons u t =>
      cases t with
      | nil => exact (hab (hhd.symm.trans hlast)).elim
      | cons v t' => simp
  let P2 : List V := [a, x, b]
  have hP2sp : IsSimplePath G P2 := by
    refine ⟨?_, ?_⟩
    · simp [P2, hxa.ne.symm, hab, hxb.ne]
    · exact List.isChain_cons_cons.mpr ⟨hxa.symm, List.isChain_cons_cons.mpr ⟨hxb, List.isChain_singleton b⟩⟩
  have hcyc := HasCycleIn.of_two_simplePaths hsp hP2sp (fun y hy => mem_of_mem_erase (hmem y hy))
    (fun y hy => by simp only [P2, List.mem_cons, List.not_mem_nil, or_false] at hy; rcases hy with rfl | rfl | rfl <;> assumption)
    hLlen (by simp [P2]) hne (by simp [P2]) (by simpa [P2] using hhd) (by simpa [P2] using hlast)
    (fun i j hj0 hjb => by
      have hj1 : j.val = 1 := by simp [P2] at hjb; omega
      have hget : P2[j] = x := by simp [P2, hj1]
      rw [hget]
      exact (mem_erase.mp (hmem _ (List.getElem_mem i.isLt))).1)
  exact ⟨(L.length - 1) + (P2.length - 1), by simp [P2]; omega, hcyc⟩


/-- Any 2-connected `S` with circumference at most 11 has a longest cycle of length `3 ≤ c ≤ 11`. -/
lemma exists_longest_cycle [DecidableEq V] {G : SimpleGraph V} {S : Finset V}
    (h2c : IsTwoConnectedOn G S) (hshort : ∀ L, 12 ≤ L → ¬ HasCycleIn G S L) :
    ∃ c, 3 ≤ c ∧ c ≤ 11 ∧ HasCycleIn G S c ∧ ∀ L, c < L → ¬ HasCycleIn G S L := by
  let Ls := (Finset.Icc 3 11).filter (HasCycleIn G S)
  have hne : Ls.Nonempty := by
    obtain ⟨L, hL3, hcyc⟩ := exists_cycle_of_twoConnected h2c
    have hL11 : L ≤ 11 := by by_contra h; exact hshort L (by omega) hcyc
    exact ⟨L, mem_filter.mpr ⟨mem_Icc.mpr ⟨hL3, hL11⟩, hcyc⟩⟩
  let c := Ls.max' hne
  have hc_mem := max'_mem Ls hne
  have hc_icc := mem_Icc.mp (mem_filter.mp hc_mem).1
  refine ⟨c, hc_icc.1, hc_icc.2, (mem_filter.mp hc_mem).2, fun L hLc hcyc => ?_⟩
  by_cases hL12 : 12 ≤ L
  · exact hshort L hL12 hcyc
  · have hLmem : L ∈ Ls := mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, hcyc⟩
    have := le_max' Ls L hLmem
    omega

end Primitives

/-! ## Section 1: Saturation, Path Bound, Degree-5 Deletion, Edge Cap, and K_8-Twin Stability -/

section Section15S1

variable {V : Type*}

/-- If adding edge `{u, v}` creates an `L`-cycle in `S` where `G` had none, removing `{u, v}`
    yields a simple path of length `L - 1` between `u` and `v` in `G` inside `S`. -/
lemma path_of_addEdge_cycle {G : SimpleGraph V} {S : Finset V} {L : ℕ} (hL : 3 ≤ L)
    {u v : V} (huv : u ≠ v) (hno : ¬ HasCycleIn G S L)
    (hcyc : HasCycleIn (addEdge G u v huv) S L) :
    HasPathIn G S (L - 1) u v := by
  obtain ⟨f, hfinj, hfmem, hfadj⟩ := hcyc
  have hex : ∃ r : Fin L, ¬ G.Adj (f r) (f ⟨(r.val + 1) % L, Nat.mod_lt _ (by omega)⟩) := by
    by_contra hall; push Not at hall
    exact hno ⟨f, hfinj, hfmem, hall⟩
  obtain ⟨r0, hr0⟩ := hex
  have hor : (f r0 = u ∧ f ⟨(r0.val + 1) % L, Nat.mod_lt _ (by omega)⟩ = v) ∨
      (f r0 = v ∧ f ⟨(r0.val + 1) % L, Nat.mod_lt _ (by omega)⟩ = u) :=
    (hfadj r0).resolve_left hr0
  let p : Fin (L - 1 + 1) → V := fun i => f ⟨(r0.val + 1 + i.val) % L, Nat.mod_lt _ (by omega)⟩
  have hpinj : Function.Injective p := by
    intro i j heq
    have hv := congrArg Fin.val (hfinj heq); dsimp only at hv
    have hi := i.isLt; have hj := j.isLt; have hr := r0.isLt
    by_cases c1 : r0.val + 1 + i.val < L <;> by_cases c2 : r0.val + 1 + j.val < L
    · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_of_lt c2] at hv; exact Fin.ext (by omega)
    · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
    · rw [Nat.mod_eq_of_lt c2, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; exact Fin.ext (by omega)
  have hpadj : ∀ i : Fin (L - 1), G.Adj (p ⟨i.val, by omega⟩) (p ⟨i.val + 1, by omega⟩) := by
    intro i
    let idx : Fin L := ⟨(r0.val + 1 + i.val) % L, Nat.mod_lt _ (by omega)⟩
    have hidx_ne : idx ≠ r0 := by
      intro heq; have hv := congrArg Fin.val heq; dsimp only [idx] at hv
      have hi := i.isLt; have hr := r0.isLt
      by_cases c : r0.val + 1 + i.val < L
      · rw [Nat.mod_eq_of_lt c] at hv; omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
    have hnext : (⟨(r0.val + 1 + (i.val + 1)) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) =
        ⟨(idx.val + 1) % L, Nat.mod_lt _ (by omega)⟩ := by
      apply Fin.ext; dsimp only [idx]; rw [Nat.mod_add_mod]; congr 1
    have hst := hfadj idx
    change G.Adj (f idx) (f ⟨(r0.val + 1 + (i.val + 1)) % L, Nat.mod_lt _ (by omega)⟩)
    rw [hnext]
    rcases hst with hG | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hG
    · exfalso
      rcases hor with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact hidx_ne (hfinj (h1.trans ha.symm))
      · have hv1 := congrArg Fin.val (hfinj (h1.trans hb.symm))
        have hv2 := congrArg Fin.val (hfinj (h2.trans ha.symm))
        dsimp only at hv1 hv2
        have := r0.isLt; have := idx.isLt
        by_cases c1 : r0.val + 1 < L <;> by_cases c2 : idx.val + 1 < L
        · rw [Nat.mod_eq_of_lt c1] at hv1; rw [Nat.mod_eq_of_lt c2] at hv2; omega
        · rw [Nat.mod_eq_of_lt c1] at hv1; rw [show idx.val + 1 = L by omega, Nat.mod_self] at hv2; omega
        · rw [show r0.val + 1 = L by omega, Nat.mod_self] at hv1; rw [Nat.mod_eq_of_lt c2] at hv2; omega
        · omega
    · exfalso
      rcases hor with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · have hv1 := congrArg Fin.val (hfinj (h1.trans hb.symm))
        have hv2 := congrArg Fin.val (hfinj (h2.trans ha.symm))
        dsimp only at hv1 hv2
        have := r0.isLt; have := idx.isLt
        by_cases c1 : r0.val + 1 < L <;> by_cases c2 : idx.val + 1 < L
        · rw [Nat.mod_eq_of_lt c1] at hv1; rw [Nat.mod_eq_of_lt c2] at hv2; omega
        · rw [Nat.mod_eq_of_lt c1] at hv1; rw [show idx.val + 1 = L by omega, Nat.mod_self] at hv2; omega
        · rw [show r0.val + 1 = L by omega, Nat.mod_self] at hv1; rw [Nat.mod_eq_of_lt c2] at hv2; omega
        · omega
      · exact hidx_ne (hfinj (h1.trans ha.symm))
  have hp0 : p ⟨0, by omega⟩ = f ⟨(r0.val + 1) % L, Nat.mod_lt _ (by omega)⟩ := rfl
  have hplast : p ⟨L - 1, by omega⟩ = f r0 := by
    dsimp only [p]; congr 1; apply Fin.ext; dsimp only
    rw [show r0.val + 1 + (L - 1) = r0.val + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt r0.isLt]
  have hp_path : HasPathIn G S (L - 1) (p ⟨0, by omega⟩) (p ⟨L - 1, by omega⟩) :=
    ⟨p, hpinj, fun i => hfmem _, rfl, rfl, hpadj⟩
  rcases hor with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · rw [hp0, hb, hplast, ha] at hp_path; exact hp_path.symm
  · rw [hp0, hb, hplast, ha] at hp_path; exact hp_path


/-- **Section 1.5.1 Saturation:** Any 2-connected circumference-`≤ 11` graph `G` on `S` extends to a
    supergraph `G' ≥ G` still 2-connected on `S` with circumference `≤ 11`, where every non-edge
    in `S` is joined by a simple path of length at least 11 (`≥ 12` vertices). -/
theorem short_saturate [DecidableEq V] {G : SimpleGraph V} {S : Finset V}
    (h2c : IsTwoConnectedOn G S) (hshort : ∀ L, 12 ≤ L → ¬ HasCycleIn G S L) :
    ∃ G' : SimpleGraph V, G ≤ G' ∧ IsTwoConnectedOn G' S ∧
      (∀ L, 12 ≤ L → ¬ HasCycleIn G' S L) ∧
      (∀ u ∈ S, ∀ v ∈ S, u ≠ v → ¬ G'.Adj u v → ∃ len, 11 ≤ len ∧ HasPathIn G' S len u v) := by
  suffices ∀ m : ℕ, ∀ H : SimpleGraph V,
      S.card * (S.card - 1) - orderedEdgesIn H S ≤ m →
      IsTwoConnectedOn H S →
      (∀ L, 12 ≤ L → ¬ HasCycleIn H S L) →
      ∃ G' : SimpleGraph V, H ≤ G' ∧ IsTwoConnectedOn G' S ∧
        (∀ L, 12 ≤ L → ¬ HasCycleIn G' S L) ∧
        (∀ u ∈ S, ∀ v ∈ S, u ≠ v → ¬ G'.Adj u v → ∃ len, 11 ≤ len ∧ HasPathIn G' S len u v) from
    this (S.card * (S.card - 1) - orderedEdgesIn G S) G (le_refl _) h2c hshort
  intro m
  induction m with
  | zero =>
    intro H hm h2cH hshortH
    refine ⟨H, le_refl _, h2cH, hshortH, fun u hu v hv huv hnadj => ?_⟩
    exfalso
    have hlt : orderedEdgesIn H S < S.card * (S.card - 1) := by
      unfold orderedEdgesIn
      have hssub : ((S ×ˢ S).filter fun p => H.Adj p.1 p.2) ⊂ S.offDiag := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun p hp => mem_offDiag.mpr ⟨(mem_product.mp (mem_filter.mp hp).1).1,
          (mem_product.mp (mem_filter.mp hp).1).2, (mem_filter.mp hp).2.ne⟩, fun heq => ?_⟩
        have hmem : (u, v) ∈ ((S ×ˢ S).filter fun p => H.Adj p.1 p.2) :=
          heq ▸ mem_offDiag.mpr ⟨hu, hv, huv⟩
        exact hnadj (mem_filter.mp hmem).2
      have := card_lt_card hssub
      rw [offDiag_card, ← Nat.mul_sub_one] at this
      exact this
    omega
  | succ m ih =>
    intro H hm h2cH hshortH
    by_cases hsat : ∀ u ∈ S, ∀ v ∈ S, ∀ huv : u ≠ v, ¬ H.Adj u v →
        ∃ L, 12 ≤ L ∧ HasCycleIn (addEdge H u v huv) S L
    · refine ⟨H, le_refl _, h2cH, hshortH, fun u hu v hv huv hnadj => ?_⟩
      obtain ⟨L, hL12, hcyc⟩ := hsat u hu v hv huv hnadj
      exact ⟨L - 1, by omega, path_of_addEdge_cycle (by omega) huv (hshortH L hL12) hcyc⟩
    · push Not at hsat
      obtain ⟨u, hu, v, hv, huv, hnadj, hno'⟩ := hsat
      let H' := addEdge H u v huv
      have hle : H ≤ H' := fun _ _ h => Or.inl h
      have hgt : orderedEdgesIn H S < orderedEdgesIn H' S := by
        unfold orderedEdgesIn
        refine card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun p hp =>
          mem_filter.mpr ⟨(mem_filter.mp hp).1, Or.inl (mem_filter.mp hp).2⟩, fun heq => ?_⟩)
        have hmem : (u, v) ∈ ((S ×ˢ S).filter fun p => H'.Adj p.1 p.2) :=
          mem_filter.mpr ⟨mem_product.mpr ⟨hu, hv⟩, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
        rw [← heq] at hmem; exact hnadj (mem_filter.mp hmem).2
      obtain ⟨G', hH'G', h2c', hshort', hpaths⟩ :=
        ih H' (by omega) (h2cH.mono_graph hle) hno'
      exact ⟨G', hle.trans hH'G', h2c', hshort', hpaths⟩

/-! ### Path Bound (`§6.S1`) -/

/-- Case 1 of the path bound: crossing end chords `i ∈ A, j ∈ D` with `j < i`. -/
lemma path_cycle_bound_crossing [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} {m : ℕ} (hm : 3 ≤ m) {f : Fin m → V}
    (hfinj : Function.Injective f) (hfmem : ∀ i, f i ∈ S)
    (hfadj : ∀ i : Fin (m - 1), G.Adj (f ⟨i.val, by omega⟩) (f ⟨i.val + 1, by omega⟩))
    (hnadj_ends : ¬ G.Adj (f ⟨0, by omega⟩) (f ⟨m - 1, by omega⟩))
    (hcross : ∃ i j : Fin m, G.Adj (f ⟨0, by omega⟩) (f i) ∧ G.Adj (f ⟨m - 1, by omega⟩) (f j) ∧ j.val < i.val) :
    ∃ L, min m (degIn G (univ.image f) (f ⟨0, by omega⟩) +
      degIn G (univ.image f) (f ⟨m - 1, by omega⟩)) ≤ L ∧ HasCycleIn G S L := by
  let A : Finset (Fin m) := univ.filter fun i => G.Adj (f ⟨0, by omega⟩) (f i)
  let D : Finset (Fin m) := univ.filter fun j => G.Adj (f ⟨m - 1, by omega⟩) (f j)
  have hAcard : degIn G (univ.image f) (f ⟨0, by omega⟩) = A.card := by
    unfold degIn
    symm
    refine card_bij (fun i _ => f i) ?_ ?_ ?_
    · intro i hi; exact mem_filter.mpr ⟨mem_image.mpr ⟨i, mem_univ _, rfl⟩, (mem_filter.mp hi).2⟩
    · intro i1 _ i2 _ heq; exact hfinj heq
    · intro x hx
      obtain ⟨i, _, rfl⟩ := mem_image.mp (mem_filter.mp hx).1
      exact ⟨i, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩, rfl⟩
  have hDcard : degIn G (univ.image f) (f ⟨m - 1, by omega⟩) = D.card := by
    unfold degIn
    symm
    refine card_bij (fun j _ => f j) ?_ ?_ ?_
    · intro j hj; exact mem_filter.mpr ⟨mem_image.mpr ⟨j, mem_univ _, rfl⟩, (mem_filter.mp hj).2⟩
    · intro j1 _ j2 _ heq; exact hfinj heq
    · intro x hx
      obtain ⟨j, _, rfl⟩ := mem_image.mp (mem_filter.mp hx).1
      exact ⟨j, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩, rfl⟩
  let pairs := (A ×ˢ D).filter fun p => p.2.val < p.1.val
  have hpne : pairs.Nonempty := by
    obtain ⟨i, j, hi, hj, hlt⟩ := hcross
    exact ⟨(i, j), mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, hi⟩,
      mem_filter.mpr ⟨mem_univ _, hj⟩⟩, hlt⟩⟩
  obtain ⟨⟨i0, j0⟩, h0mem, h0min⟩ := exists_min_image pairs (fun p => p.1.val - p.2.val) hpne
  have hi0A : i0 ∈ A := (mem_product.mp (mem_filter.mp h0mem).1).1
  have hj0D : j0 ∈ D := (mem_product.mp (mem_filter.mp h0mem).1).2
  have hj0_lt_i0 : j0.val < i0.val := (mem_filter.mp h0mem).2
  have hi0_adj : G.Adj (f ⟨0, by omega⟩) (f i0) := (mem_filter.mp hi0A).2
  have hj0_adj : G.Adj (f ⟨m - 1, by omega⟩) (f j0) := (mem_filter.mp hj0D).2
  have hj0_pos : 0 < j0.val := by
    by_contra h0
    have : j0 = ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [this] at hj0_adj; exact hnadj_ends hj0_adj.symm
  have hi0_lt : i0.val < m - 1 := by
    by_contra h1
    have := i0.isLt
    have : i0 = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [this] at hi0_adj; exact hnadj_ends hi0_adj
  -- Build the cycle `f 0 → ... → f j0 → f (m-1)` combined with `f 0 → f i0 → ... → f (m-1)`!
  let a := j0.val + 1
  let b := m - i0.val
  let p1 : Fin (a + 1) → V := fun r =>
    if hr : r.val ≤ j0.val then f ⟨r.val, by omega⟩ else f ⟨m - 1, by omega⟩
  let p2 : Fin (b + 1) → V := fun r =>
    if hr : r.val = 0 then f ⟨0, by omega⟩ else f ⟨i0.val + r.val - 1, by omega⟩
  have hcyc : HasCycleIn G S (a + b) := by
    refine HasCycleIn.of_two_paths (a := a) (b := b) (by omega) (by omega)
      (u := f ⟨0, by omega⟩) (v := f ⟨m - 1, by omega⟩)
      (f := p1) (g := p2) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro r1 r2 heq; dsimp only [p1] at heq
      split_ifs at heq with h1 h2 h2
      · exact Fin.ext (congrArg (Fin.val : Fin m → ℕ) (hfinj heq))
      · have hv := congrArg (Fin.val : Fin m → ℕ) (hfinj heq); dsimp only at hv; omega
      · have hv := congrArg (Fin.val : Fin m → ℕ) (hfinj heq); dsimp only at hv; omega
      · have := r1.isLt; have := r2.isLt; dsimp only [a] at *; exact Fin.ext (by omega)
    · intro r1 r2 heq; dsimp only [p2] at heq
      split_ifs at heq with h1 h2 h2
      · exact Fin.ext (by omega)
      · have hv := congrArg (Fin.val : Fin m → ℕ) (hfinj heq); dsimp only at hv; omega
      · have hv := congrArg (Fin.val : Fin m → ℕ) (hfinj heq); dsimp only at hv; omega
      · have hv := congrArg (Fin.val : Fin m → ℕ) (hfinj heq); dsimp only at hv; exact Fin.ext (by omega)
    · intro r; dsimp only [p1]; split_ifs <;> exact hfmem _
    · intro r; dsimp only [p2]; split_ifs <;> exact hfmem _
    · dsimp only [p1]; rw [dite_eq_left (by omega)]
    · dsimp only [p1]; rw [dite_eq_right (by dsimp only [a]; omega)]
    · dsimp only [p2]; rw [dite_eq_left rfl]
    · dsimp only [p2]; rw [dite_eq_right (by dsimp only [b]; omega)]
      congr 1; apply Fin.ext; dsimp only [b]; omega
    · intro r; dsimp only [p1]
      by_cases hr : r.val + 1 ≤ j0.val
      · rw [dite_eq_left (by omega), dite_eq_left hr]
        exact hfadj ⟨r.val, by omega⟩
      · rw [dite_eq_left (by dsimp only [a] at *; omega), dite_eq_right hr]
        have hr_eq : (⟨r.val, by omega⟩ : Fin m) = j0 := Fin.ext (by dsimp only [a] at *; have := r.isLt; omega)
        rw [hr_eq]; exact hj0_adj.symm
    · intro r; dsimp only [p2]
      by_cases hr : r.val = 0
      · rw [dite_eq_left hr, dite_eq_right (by omega)]
        have : (⟨i0.val + (r.val + 1) - 1, by omega⟩ : Fin m) = i0 := Fin.ext (by dsimp only; omega)
        rw [this]; exact hi0_adj
      · rw [dite_eq_right hr, dite_eq_right (by omega)]
        have hst := hfadj ⟨i0.val + r.val - 1, by dsimp only [b] at *; have := r.isLt; omega⟩
        convert hst using 2 <;> (apply Fin.ext; dsimp only; omega)
    · intro r1 r2 hr2_0 hr2_b; dsimp only [p1, p2]
      split_ifs with h1 h2 h2
      · omega
      · intro heq; have hv := congrArg (Fin.val : Fin m → ℕ) (hfinj heq); dsimp only at hv; omega
      · omega
      · intro heq; have hv := congrArg (Fin.val : Fin m → ℕ) (hfinj heq); dsimp only at hv
        dsimp only [b] at hr2_b; omega
  refine ⟨a + b, ?_, hcyc⟩
  rw [hAcard, hDcard]
  let h := i0.val - j0.val
  by_cases hh1 : h = 1
  · exact (min_le_left _ _).trans (by dsimp only [a, b, h] at *; omega)
  · -- For `h ≥ 2`, `A_shift` and `D_val` are disjoint in `Ico 0 (m - 1) \ Icc (j0 + 1) (i0 - 2)`.
    refine (min_le_right _ _).trans ?_
    let Ash : Finset ℕ := A.image fun i => i.val - 1
    let Dval : Finset ℕ := D.image Fin.val
    have hAsh_card : Ash.card = A.card := by
      refine card_image_of_injOn fun x hx y hy heq => ?_
      have hx0 : 0 < x.val := by
        by_contra h0; have : x = ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega)
        have hadj := (mem_filter.mp hx).2; rw [this] at hadj; exact hadj.ne rfl
      have hy0 : 0 < y.val := by
        by_contra h0; have : y = ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega)
        have hadj := (mem_filter.mp hy).2; rw [this] at hadj; exact hadj.ne rfl
      exact Fin.ext (by omega)
    have hDval_card : Dval.card = D.card := card_image_of_injective D Fin.val_injective
    have hdisj : Disjoint Ash Dval := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      obtain ⟨i, hiA, rfl⟩ := mem_image.mp hk1
      obtain ⟨j, hjD, heq⟩ := mem_image.mp hk2
      have hi0' : 0 < i.val := by
        by_contra h0; have : i = ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega)
        have hadj := (mem_filter.mp hiA).2; rw [this] at hadj; exact hadj.ne rfl
      have hp : (i, j) ∈ pairs := mem_filter.mpr ⟨mem_product.mpr ⟨hiA, hjD⟩, by dsimp only; omega⟩
      have hle := h0min (i, j) hp
      dsimp only [h] at hh1 hle; omega
    let U : Finset ℕ := Finset.Ico 0 (m - 1) \ Finset.Icc (j0.val + 1) (i0.val - 2)
    have hsub : Ash ∪ Dval ⊆ U := by
      intro k hk
      rw [mem_sdiff, mem_Ico, mem_Icc]
      rcases mem_union.mp hk with hkA | hkD
      · obtain ⟨i, hiA, rfl⟩ := mem_image.mp hkA
        have hi_lt : i.val < m - 1 := by
          by_contra h1; have := i.isLt; have : i = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
          have hadj := (mem_filter.mp hiA).2; rw [this] at hadj; exact hnadj_ends hadj
        have hi0' : 0 < i.val := by
          by_contra h0; have : i = ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega)
          have hadj := (mem_filter.mp hiA).2; rw [this] at hadj; exact hadj.ne rfl
        refine ⟨⟨Nat.zero_le _, by omega⟩, ?_⟩
        rintro ⟨hlo, hhi⟩
        have hp : (i, j0) ∈ pairs := mem_filter.mpr ⟨mem_product.mpr ⟨hiA, hj0D⟩, by dsimp only; omega⟩
        have hle := h0min (i, j0) hp
        dsimp only at hle; omega
      · obtain ⟨j, hjD, rfl⟩ := mem_image.mp hkD
        have hj_lt : j.val < m - 1 := by
          by_contra h1; have := j.isLt; have : j = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
          have hadj := (mem_filter.mp hjD).2; rw [this] at hadj; exact hadj.ne rfl
        refine ⟨⟨Nat.zero_le _, hj_lt⟩, ?_⟩
        rintro ⟨hlo, hhi⟩
        have hp : (i0, j) ∈ pairs := mem_filter.mpr ⟨mem_product.mpr ⟨hi0A, hjD⟩, by dsimp only; omega⟩
        have hle := h0min (i0, j) hp
        dsimp only at hle; omega
    have hMsub : Finset.Icc (j0.val + 1) (i0.val - 2) ⊆ Finset.Ico 0 (m - 1) := by
      intro k hk; rw [mem_Icc] at hk; rw [mem_Ico]; omega
    have hUcard : U.card = m - 1 - (i0.val - j0.val - 2) := by
      have hadd := card_sdiff_add_card_eq_card hMsub
      rw [Nat.card_Ico, Nat.card_Icc] at hadd
      dsimp only [U, h] at hh1 hadd ⊢; omega
    have hle := card_le_card hsub
    rw [card_union_of_disjoint hdisj, hAsh_card, hDval_card, hUcard] at hle
    dsimp only [a, b, h] at *; omega

/-- A detour of a simple path `f : Fin m → V` inside `S` from index `p` to index `q`. -/
structure Detour {G : SimpleGraph V} (S : Finset V) {m : ℕ} (f : Fin m → V) where
  p : ℕ
  q : ℕ
  hpq : p < q
  hqm : q < m
  path : List V
  hsp : IsSimplePath G path
  hmem : ∀ x ∈ path, x ∈ S
  hlen : 2 ≤ path.length
  hne : path ≠ []
  hhd : path.head hne = f ⟨p, by omega⟩
  hlast : path.getLast hne = f ⟨q, hqm⟩
  hint : ∀ k : Fin path.length, 0 < k.val → k.val + 1 < path.length → ∀ r : Fin m, path[k] ≠ f r

/-- For every strictly internal index `0 < z < m - 1` of a path `f` in a 2-connected `S`,
    there exists a detour `(p, q)` with `p < z < q`. -/
lemma exists_detour_crossing [DecidableEq V] {G : SimpleGraph V} {S : Finset V}
    (h2c : IsTwoConnectedOn G S) {m : ℕ} (hm : 3 ≤ m) {f : Fin m → V}
    (hfinj : Function.Injective f) (hfmem : ∀ i, f i ∈ S)
    {z : ℕ} (hz0 : 0 < z) (hzm : z + 1 < m) :
    ∃ D : Detour (G := G) S f, D.p < z ∧ z < D.q := by
  let Alo : Finset V := (univ.filter fun r : Fin m => r.val < z).image f
  let Bhi : Finset V := (univ.filter fun r : Fin m => z < r.val).image f
  have hAB : Disjoint Alo Bhi := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    obtain ⟨r1, hr1, rfl⟩ := mem_image.mp hx1
    obtain ⟨r2, hr2, heq⟩ := mem_image.mp hx2
    have h1 := (mem_filter.mp hr1).2
    have h2 := (mem_filter.mp hr2).2
    have := congrArg Fin.val (hfinj heq); omega
  have h0_e : f ⟨0, by omega⟩ ∈ S.erase (f ⟨z, by omega⟩) :=
    mem_erase.mpr ⟨fun h => by have := congrArg Fin.val (hfinj h); dsimp only at this; omega, hfmem _⟩
  have hm_e : f ⟨m - 1, by omega⟩ ∈ S.erase (f ⟨z, by omega⟩) :=
    mem_erase.mpr ⟨fun h => by have := congrArg Fin.val (hfinj h); dsimp only at this; omega, hfmem _⟩
  obtain ⟨L, hLsp, hLmem, hLne, hLhd, hLlast⟩ := h2c.2 (f ⟨z, by omega⟩) (hfmem _) _ h0_e _ hm_e
  have h0_Alo : L.head hLne ∈ Alo := by
    rw [hLhd]; exact mem_image.mpr ⟨⟨0, by omega⟩, mem_filter.mpr ⟨mem_univ _, hz0⟩, rfl⟩
  have hm_Bhi : L.getLast hLne ∈ Bhi := by
    rw [hLlast]; exact mem_image.mpr ⟨⟨m - 1, by omega⟩, mem_filter.mpr ⟨mem_univ _, by dsimp only; omega⟩, rfl⟩
  obtain ⟨P, hPsp, hPsub, hPlen, hPne, hPhd, hPlast, hPint⟩ :=
    trim_path_between_disjoint hAB hLsp hLne h0_Alo hm_Bhi
  obtain ⟨rp, hrp, hp_eq⟩ := mem_image.mp hPhd
  obtain ⟨rq, hrq, hq_eq⟩ := mem_image.mp hPlast
  have hpz : rp.val < z := (mem_filter.mp hrp).2
  have hzq : z < rq.val := (mem_filter.mp hrq).2
  refine ⟨⟨rp.val, rq.val, by omega, rq.isLt, P, hPsp,
    fun x hx => mem_of_mem_erase (hLmem x (hPsub x hx)), hPlen, hPne,
    hp_eq.symm, hq_eq.symm, ?_⟩, hpz, hzq⟩
  intro k hk0 hkl r heq
  have ⟨hnotA, hnotB⟩ := hPint k hk0 hkl
  rcases lt_trichotomy r.val z with hlt | hEq | hgt
  · exact hnotA (heq ▸ mem_image.mpr ⟨r, mem_filter.mpr ⟨mem_univ _, hlt⟩, rfl⟩)
  · have hrf : r = ⟨z, by omega⟩ := Fin.ext hEq
    have hmem_e := hLmem P[k] (hPsub P[k] (List.getElem_mem k.isLt))
    exact (mem_erase.mp hmem_e).1 (heq.trans (congrArg f hrf))
  · exact hnotB (heq ▸ mem_image.mpr ⟨r, mem_filter.mpr ⟨mem_univ _, hgt⟩, rfl⟩)

/-- Helper: build the forward subpath of `f` from index `s` to index `t` (`s ≤ t < m`). -/
def pathSeg {m : ℕ} (f : Fin m → V) (s t : ℕ) (hst : s ≤ t) (ht : t < m) : List V :=
  List.ofFn fun (i : Fin (t - s + 1)) => f ⟨s + i.val, by omega⟩

lemma pathSeg_isSimplePath {G : SimpleGraph V} {m : ℕ} {f : Fin m → V}
    (hfinj : Function.Injective f)
    (hfadj : ∀ i : Fin (m - 1), G.Adj (f ⟨i.val, by omega⟩) (f ⟨i.val + 1, by omega⟩))
    {s t : ℕ} (hst : s ≤ t) (ht : t < m) :
    IsSimplePath G (pathSeg f s t hst ht) := by
  refine ⟨?_, ?_⟩
  · rw [List.nodup_iff_injective_getElem]
    intro i j heq
    have hi : i.val < t - s + 1 := by simpa [pathSeg] using i.isLt
    have hj : j.val < t - s + 1 := by simpa [pathSeg] using j.isLt
    simp only [pathSeg, List.getElem_ofFn] at heq
    have hv := congrArg Fin.val (hfinj heq); dsimp only at hv
    exact Fin.ext (by omega)
  · rw [List.isChain_iff_getElem]
    intro i hi
    have hi' : i + 1 < t - s + 1 := by simpa [pathSeg] using hi
    simp only [pathSeg, List.getElem_ofFn]
    have hst' := hfadj ⟨s + i, by omega⟩
    convert hst' using 2 <;> (apply Fin.ext; dsimp only; omega)

lemma mem_pathSeg_iff {m : ℕ} {f : Fin m → V}
    {s t : ℕ} (hst : s ≤ t) (ht : t < m) (x : V) :
    x ∈ pathSeg f s t hst ht ↔ ∃ r : Fin m, s ≤ r.val ∧ r.val ≤ t ∧ f r = x := by
  simp only [pathSeg, List.mem_ofFn]
  constructor
  · rintro ⟨i, rfl⟩; exact ⟨⟨s + i.val, by omega⟩, by dsimp only; omega, by dsimp only; omega, rfl⟩
  · rintro ⟨r, hlo, hhi, rfl⟩
    refine ⟨⟨r.val - s, by omega⟩, congrArg f (Fin.ext (by dsimp only; omega))⟩

lemma mem_tail_ne_head {L : List V} (hnd : L.Nodup) (hne : L ≠ []) {x : V}
    (hx : x ∈ L.tail) : x ≠ L.head hne := by
  cases L with
  | nil => exact (hne rfl).elim
  | cons a t =>
    simp only [List.tail_cons, List.head_cons] at hx ⊢
    intro heq; exact (List.nodup_cons.mp hnd).1 (heq ▸ hx)

/-- Concatenate two simple paths `A` and `B` meeting ONLY at `A.getLast = B.head`. -/
lemma C12Short_concat_simplePath {G : SimpleGraph V} {A B : List V}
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

/-- Inductive core of Case 2 of the path bound: given `k ≥ 1` overlapping detours `(a_h, b_h, Q_h)`
    with `a_0 = 0`, `b_{k-1} = m - 1`, `a_h < a_{h+1} < b_h < b_{h+1}`, `b_h ≤ a_{h+2}`,
    and pairwise disjoint strict interiors off `P`, build a cycle covering every index `r : Fin m`
    outside `⋃_{h < k - 1} (a_{h+1}, b_h)`. -/
lemma detour_chain_cycle [DecidableEq V] {G : SimpleGraph V} {S : Finset V}
    {m : ℕ} (hm : 3 ≤ m) {f : Fin m → V}
    (hfinj : Function.Injective f) (hfmem : ∀ i, f i ∈ S)
    (hfadj : ∀ i : Fin (m - 1), G.Adj (f ⟨i.val, by omega⟩) (f ⟨i.val + 1, by omega⟩))
    (k : ℕ) (hk : 1 ≤ k) (D : Fin k → Detour (G := G) S f)
    (ha0 : (D ⟨0, by omega⟩).p = 0)
    (hbk : (D ⟨k - 1, by omega⟩).q = m - 1)
    (hstep : ∀ h : ℕ, ∀ hh : h + 1 < k,
      (D ⟨h, by omega⟩).p < (D ⟨h + 1, hh⟩).p ∧
      (D ⟨h + 1, hh⟩).p < (D ⟨h, by omega⟩).q ∧
      (D ⟨h, by omega⟩).q < (D ⟨h + 1, hh⟩).q)
    (hgap : ∀ h : ℕ, ∀ hh : h + 2 < k,
      (D ⟨h, by omega⟩).q ≤ (D ⟨h + 2, hh⟩).p)
    (hdisj_int : ∀ h1 h2 : Fin k, h1 ≠ h2 →
      ∀ (i1 : Fin (D h1).path.length) (i2 : Fin (D h2).path.length),
      0 < i1.val → i1.val + 1 < (D h1).path.length →
      0 < i2.val → i2.val + 1 < (D h2).path.length →
      (D h1).path[i1] ≠ (D h2).path[i2]) :
    ∃ (P1 P2 : List V) (h1 : P1 ≠ []) (h2 : P2 ≠ []),
      IsSimplePath G P1 ∧ IsSimplePath G P2 ∧
      (∀ x ∈ P1, x ∈ S) ∧ (∀ x ∈ P2, x ∈ S) ∧
      2 ≤ P1.length ∧ 2 ≤ P2.length ∧
      P1.head h1 = f ⟨0, by omega⟩ ∧ P1.getLast h1 = f ⟨m - 1, by omega⟩ ∧
      P2.head h2 = f ⟨0, by omega⟩ ∧ P2.getLast h2 = f ⟨m - 1, by omega⟩ ∧
      (∀ (i : Fin P1.length) (j : Fin P2.length), 0 < j.val → j.val + 1 < P2.length → P1[i] ≠ P2[j]) ∧
      ∀ r : Fin m, (∀ h : ℕ, ∀ hh : h + 1 < k, ¬ ((D ⟨h + 1, hh⟩).p < r.val ∧ r.val < (D ⟨h, by omega⟩).q)) →
        f r ∈ P1 ∨ f r ∈ P2 := by
  -- Helper: any element `x ∈ (D h).path` is either `f (D h).p`, `f (D h).q`, or a strict interior vertex.
  have hmem_D_cases : ∀ (h : Fin k) (x : V), x ∈ (D h).path →
      x = f ⟨(D h).p, by have := (D h).hpq; have := (D h).hqm; omega⟩ ∨
      x = f ⟨(D h).q, (D h).hqm⟩ ∨
      ∃ idx : Fin (D h).path.length, 0 < idx.val ∧ idx.val + 1 < (D h).path.length ∧ (D h).path[idx] = x := by
    intro h x hx
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hx
    by_cases h0 : idx = 0
    · left; rw [show (D h).path[idx]'hidx = (D h).path.head (D h).hne by rw [List.head_eq_getElem]; congr 1]
      exact (D h).hhd
    · by_cases hlast : idx + 1 = (D h).path.length
      · right; left
        rw [show (D h).path[idx]'hidx = (D h).path.getLast (D h).hne by rw [List.getLast_eq_getElem]; congr 1; omega]
        exact (D h).hlast
      · right; right; exact ⟨⟨idx, hidx⟩, by dsimp only; omega, by dsimp only; omega, rfl⟩
  -- Monotonicity of `q` across all indices.
  have hq_mono : ∀ i j : Fin k, i.val < j.val → (D i).q < (D j).q := by
    intro ⟨i, hi⟩ ⟨j, hj⟩ hlt
    dsimp only at hlt
    induction j with
    | zero => omega
    | succ j' ih =>
      by_cases hEq : i = j'
      · subst hEq; exact (hstep i hj).2.2
      · exact (ih (by omega) (by omega)).trans (hstep j' hj).2.2
  -- Inductive construction for `1 ≤ r ≤ k` maintaining `(U, W)` starting at `f 0`, sharing ONLY `f 0`.
  have hbuild : ∀ r : ℕ, 1 ≤ r → (hrk : r ≤ k) →
      ∃ (U W : List V) (hUne : U ≠ []) (hWne : W ≠ []),
        IsSimplePath G U ∧ IsSimplePath G W ∧
        (∀ x ∈ U, x ∈ S) ∧ (∀ x ∈ W, x ∈ S) ∧
        2 ≤ U.length ∧
        U.head hUne = f ⟨0, by omega⟩ ∧ U.getLast hUne = f ⟨(D ⟨r - 1, by omega⟩).q, (D _).hqm⟩ ∧
        W.head hWne = f ⟨0, by omega⟩ ∧
        W.getLast hWne = (if hr1 : r = 1 then f ⟨0, by omega⟩ else f ⟨(D ⟨r - 2, by omega⟩).q, (D _).hqm⟩) ∧
        (∀ x ∈ U, ∀ y ∈ W, x = y → x = f ⟨0, by omega⟩) ∧
        (∀ r0 : Fin m, f r0 ∈ U → r0.val ≤ (D ⟨r - 1, by omega⟩).p ∨ r0.val = (D ⟨r - 1, by omega⟩).q) ∧
        (∀ r0 : Fin m, f r0 ∈ W → if hr1 : r = 1 then r0.val = 0 else r0.val ≤ (D ⟨r - 2, by omega⟩).q) ∧
        (∀ x ∈ U, (∃ r0 : Fin m, f r0 = x) ∨ ∃ h : Fin k, h.val < r ∧
          ∃ idx : Fin (D h).path.length, 0 < idx.val ∧ idx.val + 1 < (D h).path.length ∧ (D h).path[idx] = x) ∧
        (∀ x ∈ W, (∃ r0 : Fin m, f r0 = x) ∨ ∃ h : Fin k, h.val < r ∧
          ∃ idx : Fin (D h).path.length, 0 < idx.val ∧ idx.val + 1 < (D h).path.length ∧ (D h).path[idx] = x) ∧
        (∀ r0 : Fin m, r0.val ≤ (D ⟨r - 1, by omega⟩).p →
          (∀ h : ℕ, ∀ hh : h + 1 < r, ¬ ((D ⟨h + 1, by omega⟩).p < r0.val ∧ r0.val < (D ⟨h, by omega⟩).q)) →
          f r0 ∈ U ∨ f r0 ∈ W) := by
    intro r hr1 hrk
    induction r with
    | zero => omega
    | succ r' ih =>
      by_cases hr0 : r' = 0
      · -- Base case `r = 1`: `U = (D 0).path`, `W = [f 0]`.
        subst hr0
        let d0 := D ⟨0, by omega⟩
        refine ⟨d0.path, [f ⟨0, by omega⟩], d0.hne, List.cons_ne_nil _ _,
          d0.hsp, ⟨List.nodup_singleton _, List.isChain_singleton _⟩,
          d0.hmem, fun x hx => by rw [List.mem_singleton.mp hx]; exact hfmem _,
          d0.hlen, ?_, d0.hlast, rfl, by simp, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [d0.hhd]; congr 1; exact Fin.ext ha0
        · intro x _ y hy heq; rw [List.mem_singleton.mp hy] at heq; exact heq
        · intro r0 hr0_mem
          rcases hmem_D_cases ⟨0, by omega⟩ (f r0) hr0_mem with h1 | h2 | ⟨idx, h1, h2, h3⟩
          · left; have := congrArg Fin.val (hfinj h1); dsimp only at this; omega
          · right; have := congrArg Fin.val (hfinj h2); dsimp only at this; exact this
          · exact (d0.hint idx h1 h2 r0 h3).elim
        · intro r0 hr0_mem
          rw [dite_eq_left rfl]
          have := congrArg Fin.val (hfinj (List.mem_singleton.mp hr0_mem)); dsimp only at this; exact this
        · intro x hx
          rcases hmem_D_cases ⟨0, by omega⟩ x hx with rfl | rfl | ⟨idx, h1, h2, h3⟩
          · exact Or.inl ⟨_, rfl⟩
          · exact Or.inl ⟨_, rfl⟩
          · exact Or.inr ⟨⟨0, by omega⟩, by dsimp only; omega, idx, h1, h2, h3⟩
        · intro x hx; rw [List.mem_singleton.mp hx]; exact Or.inl ⟨_, rfl⟩
        · intro r0 hle _; right; rw [List.mem_singleton]; congr 1; exact Fin.ext (by dsimp only; rw [ha0] at hle; omega)
      · -- Inductive step `r' → r' + 1` (with `1 ≤ r'` and `r' < k`).
        obtain ⟨U, W, hUne, hWne, hUsp, hWsp, hUmem, hWmem, hUlen, hUhd, hUlast, hWhd, hWlast,
          hUW, hUP, hWP, hUsrc, hWsrc, hcov⟩ := ih (by omega) (by omega)
        let prevEnd : ℕ := if hr1' : r' = 1 then 0 else (D ⟨r' - 2, by omega⟩).q
        let dr := D ⟨r', hrk⟩
        have hprev_le : prevEnd ≤ dr.p := by
          dsimp only [prevEnd, dr]
          split_ifs with h1
          · exact Nat.zero_le _
          · have := hgap (r' - 2) (by omega)
            have hEq : (⟨r' - 2 + 2, by omega⟩ : Fin k) = ⟨r', hrk⟩ := Fin.ext (by dsimp only; omega)
            rw [hEq] at this; exact this
        have hprev_lt_m : prevEnd < m := by
          have := dr.hpq; have := dr.hqm; omega
        have hWlast_eq : W.getLast hWne = f ⟨prevEnd, hprev_lt_m⟩ := by
          dsimp only [prevEnd]; split_ifs at hWlast ⊢ <;> exact hWlast
        have hWP' : ∀ r0 : Fin m, f r0 ∈ W → r0.val ≤ prevEnd := by
          intro r0 hr0'; have h := hWP r0 hr0'; dsimp only [prevEnd]
          split_ifs at h ⊢ <;> omega
        have hpr_lt_prevq : dr.p < (D ⟨r' - 1, by omega⟩).q := by
          have := (hstep (r' - 1) (by omega)).2.1
          have hEq : (⟨r' - 1 + 1, by omega⟩ : Fin k) = ⟨r', hrk⟩ := Fin.ext (by dsimp only; omega)
          rw [hEq] at this; exact this
        have hprevp_lt_prevEnd : r' = 1 ∨ (D ⟨r' - 1, by omega⟩).p < prevEnd := by
          by_cases h1 : r' = 1
          · left; exact h1
          · right; dsimp only [prevEnd]; rw [dite_eq_right h1]
            have := (hstep (r' - 2) (by omega)).2.1
            have hEq : (⟨r' - 2 + 1, by omega⟩ : Fin k) = ⟨r' - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
            rw [hEq] at this; exact this
        have hprevp_lt_drp : (D ⟨r' - 1, by omega⟩).p < dr.p := by
          have := (hstep (r' - 1) (by omega)).1
          have hEq : (⟨r' - 1 + 1, by omega⟩ : Fin k) = ⟨r', hrk⟩ := Fin.ext (by dsimp only; omega)
          rw [hEq] at this; exact this
        -- Step A: Extend `W` along `seg := pathSeg f prevEnd dr.p` to get `W1 := W ++ seg.tail`.
        have hdrp_lt : dr.p < m := by have := dr.hpq; have := dr.hqm; omega
        let seg := pathSeg f prevEnd dr.p hprev_le hdrp_lt
        have hseg_sp : IsSimplePath G seg := pathSeg_isSimplePath hfinj hfadj hprev_le hdrp_lt
        have hseg_ne : seg ≠ [] := by
          intro h; have := congrArg List.length h; simp [seg, pathSeg] at this
        have hseg_hd : seg.head hseg_ne = f ⟨prevEnd, hprev_lt_m⟩ := by
          rw [List.head_eq_getElem]; simp only [seg, pathSeg, List.getElem_ofFn]; rfl
        have hseg_last : seg.getLast hseg_ne = f ⟨dr.p, hdrp_lt⟩ := by
          rw [List.getLast_eq_getElem]; simp only [seg, pathSeg, List.getElem_ofFn, List.length_ofFn]
          congr 1; exact Fin.ext (by dsimp only; omega)
        have hseg_tail_gt : ∀ y ∈ seg.tail, ∃ r0 : Fin m, prevEnd < r0.val ∧ r0.val ≤ dr.p ∧ f r0 = y := by
          intro y hy
          have hyt : y ∈ seg := List.mem_of_mem_tail hy
          obtain ⟨r0, hlo, hhi, rfl⟩ := (mem_pathSeg_iff hprev_le hdrp_lt y).mp hyt
          have hne_prev : r0.val ≠ prevEnd := fun hEq =>
            mem_tail_ne_head hseg_sp.1 hseg_ne hy (by rw [hseg_hd]; congr 1; exact Fin.ext hEq)
          exact ⟨r0, by omega, hhi, rfl⟩
        have hW_disj_seg : ∀ x ∈ W, ∀ y ∈ seg.tail, x ≠ y := by
          intro x hx y hy heq; subst heq
          obtain ⟨r0, hlo, _, rfl⟩ := hseg_tail_gt x hy
          have := hWP' r0 hx; omega
        obtain ⟨hW1sp, hW1ne, hW1hd, hW1last, hW1mem_iff⟩ :=
          C12Short_concat_simplePath hWsp hseg_sp hWne hseg_ne (hWlast_eq.trans hseg_hd.symm) hW_disj_seg
        let W1 := W ++ seg.tail
        -- Step B: Append `dr.path` to `W1` to get `U' := W1 ++ dr.path.tail`, and set `W' := U`!
        have hW1_disj_dr : ∀ x ∈ W1, ∀ y ∈ dr.path.tail, x ≠ y := by
          intro x hx y hy heq; subst heq
          have hy_mem : x ∈ dr.path := List.mem_of_mem_tail hy
          have hy_ne_hd : x ≠ dr.path.head dr.hne := mem_tail_ne_head dr.hsp.1 dr.hne hy
          rcases hmem_D_cases ⟨r', hrk⟩ x hy_mem with h1 | h2 | ⟨idx, h1, h2, h3⟩
          · exact hy_ne_hd (h1.trans dr.hhd.symm)
          · -- `x = f dr.q`, but every `f r0 ∈ W1` has `r0 ≤ dr.p < dr.q`!
            rw [hW1mem_iff] at hx
            rcases hx with hxW | hxseg
            · have := hWP' ⟨dr.q, dr.hqm⟩ (h2 ▸ hxW)
              have hltq := dr.hpq
              dsimp only [dr, prevEnd] at this hltq hprev_le; omega
            · obtain ⟨r0, _, hhi, hr0eq⟩ := (mem_pathSeg_iff hprev_le hdrp_lt x).mp hxseg
              have hv := congrArg (Fin.val : Fin m → ℕ) (hfinj (hr0eq.trans h2))
              have hltq := dr.hpq
              dsimp only [dr] at hv hhi hltq; omega
          · -- `x` is a strict interior vertex of `dr.path`, so `x ∉ P` and `x` disjoint from earlier detours!
            rw [hW1mem_iff] at hx
            rcases hx with hxW | hxseg
            · rcases hWsrc x hxW with ⟨r0, rfl⟩ | ⟨h, hlt, idx', hi1, hi2, hi3⟩
              · exact dr.hint idx h1 h2 r0 h3
              · exact hdisj_int ⟨r', hrk⟩ h (fun hEq => by have := congrArg Fin.val hEq; dsimp only at this; omega)
                  idx idx' h1 h2 hi1 hi2 (h3.trans hi3.symm)
            · obtain ⟨r0, _, _, rfl⟩ := (mem_pathSeg_iff hprev_le hdrp_lt x).mp hxseg
              exact dr.hint idx h1 h2 r0 h3
        obtain ⟨hU'sp, hU'ne, hU'hd, hU'last, hU'mem_iff⟩ :=
          C12Short_concat_simplePath hW1sp dr.hsp hW1ne dr.hne (hW1last.trans (hseg_last.trans dr.hhd.symm)) hW1_disj_dr
        let U' := W1 ++ dr.path.tail
        have hU'len : 2 ≤ U'.length := by
          have : 1 ≤ W1.length := List.length_pos_iff_ne_nil.mpr hW1ne
          have hdt : 1 ≤ dr.path.tail.length := by rw [List.length_tail]; have := dr.hlen; omega
          simp only [U', List.length_append]; omega
        refine ⟨U', U, hU'ne, hUne, hU'sp, hUsp, ?_, hUmem, hU'len, hU'hd.trans (hW1hd.trans hWhd),
          hU'last.trans dr.hlast, hUhd, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro x hx
          rw [hU'mem_iff] at hx
          rcases hx with hxW1 | hxdr
          · rw [hW1mem_iff] at hxW1
            rcases hxW1 with hxW | hxseg
            · exact hWmem x hxW
            · obtain ⟨r0, _, _, rfl⟩ := (mem_pathSeg_iff hprev_le hdrp_lt x).mp hxseg; exact hfmem r0
          · exact dr.hmem x hxdr
        · rw [dite_eq_right (by omega)]; exact hUlast
        · -- `U'` and `U` share ONLY `f 0`!
          intro x hxU' y hyU heq; subst heq
          rw [hU'mem_iff] at hxU'
          rcases hxU' with hxW1 | hxdr
          · rw [hW1mem_iff] at hxW1
            rcases hxW1 with hxW | hxseg
            · exact hUW x hyU x hxW rfl
            · obtain ⟨r0, hlo, hhi, rfl⟩ := (mem_pathSeg_iff hprev_le hdrp_lt x).mp hxseg
              rcases hUP r0 hyU with hle | heq
              · rcases hprevp_lt_prevEnd with rfl | hlt
                · have h0 : r0.val = 0 := by
                    have hEq0 : (⟨1 - 1, by omega⟩ : Fin k) = ⟨0, by omega⟩ := Fin.ext rfl
                    rw [hEq0, ha0] at hle; dsimp only [prevEnd] at *; omega
                  congr 1; exact Fin.ext h0
                · omega
              · omega
          · rcases hmem_D_cases ⟨r', hrk⟩ x hxdr with h1 | h2 | ⟨idx, h1, h2, h3⟩
            · rw [h1] at hyU
              rcases hUP ⟨dr.p, hdrp_lt⟩ hyU with hle | heq <;> (dsimp only [dr] at *; omega)
            · rw [h2] at hyU
              have hqlt : (D ⟨r' - 1, by omega⟩).q < dr.q := by
                have := (hstep (r' - 1) (by omega)).2.2
                have hEq : (⟨r' - 1 + 1, by omega⟩ : Fin k) = ⟨r', hrk⟩ := Fin.ext (by dsimp only; omega)
                rw [hEq] at this; exact this
              rcases hUP ⟨dr.q, dr.hqm⟩ hyU with hle | heq <;> (have := dr.hpq; dsimp only [dr] at *; omega)
            · rcases hUsrc x hyU with ⟨r0, rfl⟩ | ⟨h, hlt, idx', hi1, hi2, hi3⟩
              · exact (dr.hint idx h1 h2 r0 h3).elim
              · exact (hdisj_int ⟨r', hrk⟩ h (fun hEq => by have := congrArg Fin.val hEq; dsimp only at this; omega)
                  idx idx' h1 h2 hi1 hi2 (h3.trans hi3.symm)).elim
        · -- `f r0 ∈ U' → r0 ≤ dr.p ∨ r0 = dr.q`
          intro r0 hr0'
          have hEqr : (⟨r' + 1 - 1, by omega⟩ : Fin k) = ⟨r', hrk⟩ := Fin.ext (by dsimp only; omega)
          rw [hEqr]
          rw [hU'mem_iff] at hr0'
          rcases hr0' with hW1 | hdr
          · rw [hW1mem_iff] at hW1
            rcases hW1 with hW | hseg
            · left; exact (hWP' r0 hW).trans hprev_le
            · left; obtain ⟨r1, _, hhi, heq⟩ := (mem_pathSeg_iff hprev_le hdrp_lt _).mp hseg
              have hv := congrArg (Fin.val : Fin m → ℕ) (hfinj heq)
              dsimp only [dr] at hhi ⊢; omega
          · rcases hmem_D_cases ⟨r', hrk⟩ (f r0) hdr with h1 | h2 | ⟨idx, h1, h2, h3⟩
            · left; have hv := congrArg (Fin.val : Fin m → ℕ) (hfinj h1); dsimp only [dr] at hv ⊢; omega
            · right; have hv := congrArg (Fin.val : Fin m → ℕ) (hfinj h2); dsimp only [dr] at hv ⊢; exact hv
            · exact (dr.hint idx h1 h2 r0 h3).elim
        · -- `f r0 ∈ U → r0 ≤ (D (r' - 1)).q`
          intro r0 hr0'
          rw [dite_eq_right (by omega)]
          rcases hUP r0 hr0' with hle | heq
          · exact hle.trans (le_of_lt (D ⟨r' - 1, by omega⟩).hpq)
          · have hEq : (⟨r' + 1 - 2, by omega⟩ : Fin k) = ⟨r' - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
            rw [hEq]; omega
        · -- Source of vertices in `U'`
          intro x hx
          rw [hU'mem_iff] at hx
          rcases hx with hW1 | hdr
          · rw [hW1mem_iff] at hW1
            rcases hW1 with hW | hseg
            · rcases hWsrc x hW with h1 | ⟨h, hlt, rest⟩
              · exact Or.inl h1
              · exact Or.inr ⟨h, by omega, rest⟩
            · obtain ⟨r0, _, _, rfl⟩ := (mem_pathSeg_iff hprev_le hdrp_lt x).mp hseg
              exact Or.inl ⟨r0, rfl⟩
          · rcases hmem_D_cases ⟨r', hrk⟩ x hdr with rfl | rfl | ⟨idx, h1, h2, h3⟩
            · exact Or.inl ⟨_, rfl⟩
            · exact Or.inl ⟨_, rfl⟩
            · exact Or.inr ⟨⟨r', hrk⟩, by dsimp only; omega, idx, h1, h2, h3⟩
        · -- Source of vertices in `U`
          intro x hx
          rcases hUsrc x hx with h1 | ⟨h, hlt, rest⟩
          · exact Or.inl h1
          · exact Or.inr ⟨h, by omega, rest⟩
        · -- Coverage of `[0 .. dr.p]` outside deleted open intervals
          intro r0 hle hnotdel
          by_cases h1 : r0.val ≤ (D ⟨r' - 1, by omega⟩).p
          · rcases hcov r0 h1 (fun h hh => hnotdel h (by omega)) with hU' | hW'
            · exact Or.inr hU'
            · exact Or.inl ((hU'mem_iff _).mpr (Or.inl ((hW1mem_iff _).mpr (Or.inl hW'))))
          · -- `(D (r'-1)).p < r0 ≤ dr.p`: if `r' = 1`, `prevEnd = 0 ≤ r0`; if `r' ≥ 2`, `r0 ≥ prevEnd` by `hnotdel (r'-2)`!
            have hge : prevEnd ≤ r0.val := by
              dsimp only [prevEnd]
              split_ifs with hr1'
              · exact Nat.zero_le _
              · have hnd := hnotdel (r' - 2) (by omega)
                have hgt' : (D ⟨r' - 2 + 1, by omega⟩).p < r0.val := by
                  have hEq : (⟨r' - 2 + 1, by omega⟩ : Fin k) = ⟨r' - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
                  rw [hEq]; omega
                omega
            left
            exact (hU'mem_iff _).mpr (Or.inl ((hW1mem_iff _).mpr (Or.inr
              ((mem_pathSeg_iff hprev_le hdrp_lt _).mpr ⟨r0, hge, hle, rfl⟩))))
  -- Instantiate `hbuild k` and close `W` to `f (m - 1)` along `segFinal := pathSeg f prevEnd (m - 1)`!
  obtain ⟨U, W, hUne, hWne, hUsp, hWsp, hUmem, hWmem, hUlen, hUhd, hUlast, hWhd, hWlast,
    hUW, hUP, hWP, _, _, hcov⟩ := hbuild k hk (le_refl k)
  let prevEnd : ℕ := if hk1 : k = 1 then 0 else (D ⟨k - 2, by omega⟩).q
  have hprev_lt : prevEnd < m - 1 := by
    dsimp only [prevEnd]
    split_ifs with h1
    · have h0 := (D ⟨0, by omega⟩).hpq; rw [ha0] at h0
      have hk0 : (⟨k - 1, by omega⟩ : Fin k) = ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [← hk0, hbk] at h0; exact h0
    · have hq := hq_mono ⟨k - 2, by omega⟩ ⟨k - 1, by omega⟩ (by dsimp only; omega)
      rw [hbk] at hq; exact hq
  have hm1_lt : m - 1 < m := by omega
  let segF := pathSeg f prevEnd (m - 1) (le_of_lt hprev_lt) hm1_lt
  have hsegF_sp : IsSimplePath G segF := pathSeg_isSimplePath hfinj hfadj (le_of_lt hprev_lt) hm1_lt
  have hsegF_ne : segF ≠ [] := by intro h; have := congrArg List.length h; simp [segF, pathSeg] at this
  have hsegF_hd : segF.head hsegF_ne = f ⟨prevEnd, by omega⟩ := by
    rw [List.head_eq_getElem]; simp only [segF, pathSeg, List.getElem_ofFn]; rfl
  have hsegF_last : segF.getLast hsegF_ne = f ⟨m - 1, hm1_lt⟩ := by
    rw [List.getLast_eq_getElem]; simp only [segF, pathSeg, List.getElem_ofFn, List.length_ofFn]
    congr 1; exact Fin.ext (by dsimp only; omega)
  have hWlast_eq : W.getLast hWne = f ⟨prevEnd, by omega⟩ := by
    dsimp only [prevEnd]; split_ifs at hWlast ⊢ <;> exact hWlast
  have hWP' : ∀ r0 : Fin m, f r0 ∈ W → r0.val ≤ prevEnd := by
    intro r0 hr0'; have h := hWP r0 hr0'; dsimp only [prevEnd]
    split_ifs at h ⊢ <;> omega
  have hW_disj_segF : ∀ x ∈ W, ∀ y ∈ segF.tail, x ≠ y := by
    intro x hx y hy heq; subst heq
    have hyt : x ∈ segF := List.mem_of_mem_tail hy
    obtain ⟨r0, hlo, _, rfl⟩ := (mem_pathSeg_iff (le_of_lt hprev_lt) hm1_lt x).mp hyt
    have hne_prev : r0.val ≠ prevEnd := fun hEq =>
      mem_tail_ne_head hsegF_sp.1 hsegF_ne hy (by rw [hsegF_hd]; congr 1; exact Fin.ext hEq)
    have := hWP' r0 hx; omega
  obtain ⟨hP2sp, hP2ne, hP2hd, hP2last, hP2mem_iff⟩ :=
    C12Short_concat_simplePath hWsp hsegF_sp hWne hsegF_ne (hWlast_eq.trans hsegF_hd.symm) hW_disj_segF
  let P2 := W ++ segF.tail
  have hP2len : 2 ≤ P2.length := by
    have : 1 ≤ W.length := List.length_pos_iff_ne_nil.mpr hWne
    have : 1 ≤ segF.tail.length := by rw [List.length_tail]; simp [segF, pathSeg]; omega
    simp only [P2, List.length_append]; omega
  have hUlast' : U.getLast hUne = f ⟨m - 1, hm1_lt⟩ := by
    rw [hUlast]; congr 1; exact Fin.ext hbk
  refine ⟨U, P2, hUne, hP2ne, hUsp, hP2sp, hUmem, ?_, hUlen, hP2len, hUhd, hUlast',
    hP2hd.trans hWhd, hP2last.trans hsegF_last, ?_, ?_⟩
  · intro x hx; rw [hP2mem_iff] at hx
    rcases hx with hxW | hxseg
    · exact hWmem x hxW
    · obtain ⟨r0, _, _, rfl⟩ := (mem_pathSeg_iff (le_of_lt hprev_lt) hm1_lt x).mp hxseg; exact hfmem r0
  · -- `U` and strict interior of `P2` are disjoint!
    intro i j hj0 hjl heq
    have hx_P2 : P2[j] ∈ P2 := List.getElem_mem j.isLt
    have hx_ne0 : P2[j] ≠ f ⟨0, by omega⟩ := by
      intro h0
      have hhd_eq : P2[0]'(by omega) = f ⟨0, by omega⟩ := by
        rw [← List.head_eq_getElem hP2ne]; exact hP2hd.trans hWhd
      have hposP2 : 0 < P2.length := by omega
      have := (List.nodup_iff_injective_getElem.mp hP2sp.1)
        (a₁ := j) (a₂ := ⟨0, hposP2⟩) (h0.trans hhd_eq.symm)
      have hv := congrArg (Fin.val : Fin P2.length → ℕ) this; dsimp only at hv; omega
    have hx_nem : P2[j] ≠ f ⟨m - 1, hm1_lt⟩ := by
      intro hm'
      have hlast_eq : P2[P2.length - 1]'(by omega) = f ⟨m - 1, hm1_lt⟩ := by
        rw [← List.getLast_eq_getElem hP2ne]; exact hP2last.trans hsegF_last
      have hlast_lt : P2.length - 1 < P2.length := by omega
      have := (List.nodup_iff_injective_getElem.mp hP2sp.1)
        (a₁ := j) (a₂ := ⟨P2.length - 1, hlast_lt⟩) (hm'.trans hlast_eq.symm)
      have hv := congrArg (Fin.val : Fin P2.length → ℕ) this; dsimp only at hv; omega
    have hxU : P2[j] ∈ U := heq ▸ List.getElem_mem i.isLt
    rw [hP2mem_iff] at hx_P2
    rcases hx_P2 with hxW | hxseg
    · exact hx_ne0 (hUW _ hxU _ hxW rfl)
    · obtain ⟨r0, hlo, _, hr0eq⟩ := (mem_pathSeg_iff (le_of_lt hprev_lt) hm1_lt _).mp hxseg
      rw [← hr0eq] at hxU hx_ne0 hx_nem
      rcases hUP r0 hxU with hle | hEq
      · dsimp only [prevEnd] at hlo
        split_ifs at hlo with hk1
        · have hpk : (D ⟨k - 1, by omega⟩).p = 0 := by
            have : (⟨k - 1, by omega⟩ : Fin k) = ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega)
            rw [this]; exact ha0
          have : r0 = ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega)
          exact hx_ne0 (congrArg f this)
        · have hstep_last := (hstep (k - 2) (by omega)).2.1
          have hEq1 : (⟨k - 2 + 1, by omega⟩ : Fin k) = ⟨k - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [hEq1] at hstep_last
          omega
      · rw [hbk] at hEq
        exact hx_nem (congrArg f (Fin.ext hEq))
  · -- Coverage of all `r : Fin m` outside the deleted open intervals!
    intro r hnotdel
    by_cases h1 : r.val ≤ (D ⟨k - 1, by omega⟩).p
    · rcases hcov r h1 (fun h hh => hnotdel h hh) with hU | hW
      · exact Or.inl hU
      · exact Or.inr ((hP2mem_iff _).mpr (Or.inl hW))
    · have hge : prevEnd ≤ r.val := by
        dsimp only [prevEnd]
        split_ifs with hk1
        · exact Nat.zero_le _
        · have hnd := hnotdel (k - 2) (by omega)
          have hEq1 : (⟨k - 2 + 1, by omega⟩ : Fin k) = ⟨k - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [hEq1] at hnd; omega
      right
      exact (hP2mem_iff _).mpr (Or.inr ((mem_pathSeg_iff (le_of_lt hprev_lt) hm1_lt _).mpr
        ⟨r, hge, by have := r.isLt; omega, rfl⟩))

/-- Case 2 of the path bound: no crossing end chords (`max A ≤ min D`). -/
lemma path_cycle_bound_noncrossing [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} (h2c : IsTwoConnectedOn G S)
    {m : ℕ} (hm : 3 ≤ m) {f : Fin m → V}
    (hfinj : Function.Injective f) (hfmem : ∀ i, f i ∈ S)
    (hfadj : ∀ i : Fin (m - 1), G.Adj (f ⟨i.val, by omega⟩) (f ⟨i.val + 1, by omega⟩))
    (hnadj_ends : ¬ G.Adj (f ⟨0, by omega⟩) (f ⟨m - 1, by omega⟩))
    (hnocross : ∀ i j : Fin m, G.Adj (f ⟨0, by omega⟩) (f i) → G.Adj (f ⟨m - 1, by omega⟩) (f j) → i.val ≤ j.val) :
    ∃ L, min m (degIn G (univ.image f) (f ⟨0, by omega⟩) +
      degIn G (univ.image f) (f ⟨m - 1, by omega⟩)) ≤ L ∧ HasCycleIn G S L := by
  let A : Finset ℕ := (univ.filter fun i : Fin m => G.Adj (f ⟨0, by omega⟩) (f i)).image Fin.val
  let Dset : Finset ℕ := (univ.filter fun j : Fin m => G.Adj (f ⟨m - 1, by omega⟩) (f j)).image Fin.val
  have h1A : 1 ∈ A := mem_image.mpr ⟨⟨1, by omega⟩, mem_filter.mpr ⟨mem_univ _, hfadj ⟨0, by omega⟩⟩, rfl⟩
  have hm2D : m - 2 ∈ Dset := mem_image.mpr ⟨⟨m - 2, by omega⟩, mem_filter.mpr ⟨mem_univ _, by
    have hst := (hfadj ⟨m - 2, by omega⟩).symm
    convert hst using 2 <;> (apply Fin.ext; dsimp only; omega)⟩, rfl⟩
  let imax := A.max' ⟨1, h1A⟩
  let jmin := Dset.min' ⟨m - 2, hm2D⟩
  have himax_mem : imax ∈ A := max'_mem A ⟨1, h1A⟩
  have hjmin_mem : jmin ∈ Dset := min'_mem Dset ⟨m - 2, hm2D⟩
  have himax_ge : 1 ≤ imax := le_max' A 1 h1A
  have hjmin_le : jmin ≤ m - 2 := min'_le Dset (m - 2) hm2D
  have himax_le_jmin : imax ≤ jmin := by
    obtain ⟨ia, hia, hia_eq⟩ := mem_image.mp himax_mem
    obtain ⟨jd, hjd, hjd_eq⟩ := mem_image.mp hjmin_mem
    have := hnocross ia jd (mem_filter.mp hia).2 (mem_filter.mp hjd).2
    omega
  -- Helper: given `0 < cur ≤ jmin`, pick a detour `(p, q)` with `p < cur` maximizing `q`.
  have hmax_detour : ∀ cur : ℕ, 0 < cur → cur ≤ jmin →
      ∃ d : Detour (G := G) S f, d.p < cur ∧ cur < d.q ∧
        ∀ d' : Detour (G := G) S f, d'.p < cur → d'.q ≤ d.q := by
    intro cur hcur0 hcurj
    let Qs := (Finset.range m).filter fun q => ∃ d : Detour (G := G) S f, d.p < cur ∧ d.q = q
    have hQne : Qs.Nonempty := by
      obtain ⟨d0, hdp, hdq⟩ := exists_detour_crossing h2c hm hfinj hfmem hcur0 (by omega)
      exact ⟨d0.q, mem_filter.mpr ⟨mem_range.mpr d0.hqm, d0, hdp, rfl⟩⟩
    let qmax := Qs.max' hQne
    have hqmax_mem := max'_mem Qs hQne
    obtain ⟨d, hdp, hdq⟩ := (mem_filter.mp hqmax_mem).2
    obtain ⟨d0, hd0p, hd0q⟩ := exists_detour_crossing h2c hm hfinj hfmem hcur0 (by omega)
    have hcur_lt : cur < qmax :=
      lt_of_lt_of_le hd0q (le_max' Qs d0.q (mem_filter.mpr ⟨mem_range.mpr d0.hqm, d0, hd0p, rfl⟩))
    refine ⟨d, hdp, hdq ▸ hcur_lt, fun d' hd'p => ?_⟩
    rw [hdq]
    exact le_max' Qs d'.q (mem_filter.mpr ⟨mem_range.mpr d'.hqm, d', hd'p, rfl⟩)
  -- Build the greedy detour list `ds : List (Detour S f)` starting from `q_0 = imax` until `q > jmin`!
  have hgreedy : ∀ (cur : ℕ), imax ≤ cur → cur ≤ jmin →
      ∃ ds : List (Detour (G := G) S f), ∃ hne : ds ≠ [],
        (ds.head hne).p < cur ∧
        (∀ d' : Detour (G := G) S f, d'.p < cur → d'.q ≤ (ds.head hne).q) ∧
        jmin < (ds.getLast hne).q ∧
        (∀ i : ℕ, ∀ hi : i + 1 < ds.length,
          (ds[i]'(by omega)).q ≤ jmin ∧
          (ds[i + 1]'hi).p < (ds[i]'(by omega)).q ∧
          (ds[i]'(by omega)).q < (ds[i + 1]'hi).q ∧
          ∀ d' : Detour (G := G) S f, d'.p < (ds[i]'(by omega)).q → d'.q ≤ (ds[i + 1]'hi).q) := by
    intro cur hlo hhi
    induction hrem : jmin + 1 - cur using Nat.strong_induction_on generalizing cur with
    | _ n ih =>
      obtain ⟨d1, hd1p, hd1q, hd1max⟩ := hmax_detour cur (by omega) hhi
      by_cases hdone : jmin < d1.q
      · exact ⟨[d1], List.cons_ne_nil _ _, hd1p, hd1max, hdone, fun i hi => by simp at hi⟩
      · have hd1_le : d1.q ≤ jmin := by omega
        obtain ⟨ds, hdsne, hdshd, hdsmax, hdslast, hdsstep⟩ :=
          ih (jmin + 1 - d1.q) (by omega) d1.q (by omega) hd1_le rfl
        refine ⟨d1 :: ds, List.cons_ne_nil _ _, hd1p, hd1max, ?_, ?_⟩
        · simpa [List.getLast_cons hdsne] using hdslast
        · intro i hi
          cases i with
          | zero =>
            simp only [List.getElem_cons_zero, List.getElem_cons_succ]
            have hhd_eq : ds[0]'(by simpa using hi) = ds.head hdsne := (List.head_eq_getElem hdsne).symm
            rw [hhd_eq]
            refine ⟨hd1_le, hdshd, ?_, hdsmax⟩
            obtain ⟨d0, hd0p, hd0q⟩ := exists_detour_crossing h2c hm hfinj hfmem (by omega : 0 < d1.q) (by omega)
            exact lt_of_lt_of_le hd0q (hdsmax d0 hd0p)
          | succ i' =>
            simp only [List.getElem_cons_succ]
            exact hdsstep i' (by simpa using hi)
  obtain ⟨ds, hdsne, hdshd_p, hdshd_max, hdslast_q, hdsstep⟩ := hgreedy imax (le_refl _) himax_le_jmin
  -- Helper: build a chord detour `(u, v, [f u, f v])`.
  let mkChord : ∀ (u v : ℕ) (huv : u < v) (hvm : v < m), G.Adj (f ⟨u, by omega⟩) (f ⟨v, hvm⟩) →
      Detour (G := G) S f := fun u v huv hvm hadj =>
    ⟨u, v, huv, hvm, [f ⟨u, by omega⟩, f ⟨v, hvm⟩],
      ⟨by simp [hadj.ne], List.isChain_cons_cons.mpr ⟨hadj, List.isChain_singleton _⟩⟩,
      fun x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> exact hfmem _,
      by simp, List.cons_ne_nil _ _, rfl, rfl,
      fun k hk0 hkl => by simp at hkl; omega⟩
  -- Check pairwise interior disjointness among `ds`!
  have hds_q_mono : ∀ i j : ℕ, (hlt : i < j) → (hj : j < ds.length) → (ds[i]'(by omega)).q < (ds[j]'hj).q := by
    intro i j hlt hj
    induction j with
    | zero => omega
    | succ j' ih =>
      by_cases hEq : i = j'
      · subst hEq; exact (hdsstep i hj).2.2.1
      · exact (ih (by omega) (by omega)).trans (hdsstep j' hj).2.2.1
  have hds_disj : ∀ i j : ℕ, (hi : i < ds.length) → (hj : j < ds.length) → i < j →
      ∀ (k1 : Fin (ds[i]'hi).path.length) (k2 : Fin (ds[j]'hj).path.length),
      0 < k1.val → k1.val + 1 < (ds[i]'hi).path.length →
      0 < k2.val → k2.val + 1 < (ds[j]'hj).path.length →
      (ds[i]'hi).path[k1] ≠ (ds[j]'hj).path[k2] := by
    intro i j hi hj hij k1 k2 hk1_0 hk1_l hk2_0 hk2_l heq
    -- Follow `ds[i]` up to `k1`, then `ds[j]` from `k2` to its end, shortcutting to a simple path!
    let di := ds[i]'hi
    let dj := ds[j]'hj
    let W := di.path.take (k1.val + 1) ++ dj.path.drop (k2.val + 1)
    have htake_ne : di.path.take (k1.val + 1) ≠ [] := by
      intro h; have hlen0 := congrArg List.length h
      rw [List.length_take] at hlen0; simp only [List.length_nil] at hlen0
      have := di.hlen; dsimp only [di] at *; omega
    have hdrop_ne : dj.path.drop (k2.val + 1) ≠ [] := by
      intro h; have hlen0 := congrArg List.length h
      rw [List.length_drop] at hlen0; simp only [List.length_nil] at hlen0
      dsimp only [dj] at *; omega
    have hWne : W ≠ [] := by simp [W, htake_ne]
    have hWch : W.IsChain G.Adj := by
      rw [List.isChain_append]
      refine ⟨di.hsp.2.prefix (List.take_prefix _ _), dj.hsp.2.suffix (List.drop_suffix _ _), ?_⟩
      intro x hx y hy
      rw [List.getLast?_eq_some_getLast htake_ne, Option.mem_def, Option.some.injEq] at hx
      rw [List.head?_eq_some_head hdrop_ne, Option.mem_def, Option.some.injEq] at hy
      have hx' : x = di.path[k1] := by
        rw [← hx, List.getLast_eq_getElem, List.getElem_take]
        congr 1; rw [List.length_take]; dsimp only [di] at *; omega
      have hy' : y = dj.path[k2.val + 1]'(by omega) := by
        rw [← hy, List.head_eq_getElem, List.getElem_drop]
      rw [hx', hy', heq]
      exact List.isChain_iff_getElem.mp dj.hsp.2 k2.val (by omega)
    obtain ⟨Q, hQsp, hQsub, hQne, hQhd, hQlast⟩ := walk_to_simplePath W hWch hWne
    have hQhd_eq : Q.head hQne = f ⟨di.p, by have := di.hpq; have := di.hqm; omega⟩ := by
      rw [hQhd, List.head_append_of_ne_nil htake_ne, List.head_eq_getElem, List.getElem_take,
        ← List.head_eq_getElem di.hne, di.hhd]
    have hQlast_eq : Q.getLast hQne = f ⟨dj.q, dj.hqm⟩ := by
      rw [hQlast, List.getLast_append_of_ne_nil _ hdrop_ne, List.getLast_eq_getElem, List.getElem_drop,
        ← dj.hlast, List.getLast_eq_getElem]
      congr 1; rw [List.length_drop]; dsimp only [dj] at *; omega
    have hdi_lt_dj : di.q < dj.q := hds_q_mono i j hij hj
    have hQlen : 2 ≤ Q.length := by
      by_contra hlt
      have hpos : 0 < Q.length := List.length_pos_iff_ne_nil.mpr hQne
      have h1 : Q.length = 1 := by omega
      have hEq : Q.head hQne = Q.getLast hQne := by
        rw [List.head_eq_getElem, List.getLast_eq_getElem]; congr 1; omega
      rw [hQhd_eq, hQlast_eq] at hEq
      have hv := congrArg Fin.val (hfinj hEq); dsimp only at hv; have := di.hpq; omega
    have hQint : ∀ k : Fin Q.length, 0 < k.val → k.val + 1 < Q.length → ∀ r : Fin m, Q[k] ≠ f r := by
      intro k hk0 hkl r hEq
      have hxW : Q[k] ∈ W := hQsub Q[k] (List.getElem_mem k.isLt)
      have hx_ne_hd : Q[k] ≠ Q.head hQne := by
        intro h0; rw [List.head_eq_getElem] at h0
        have := (List.nodup_iff_injective_getElem.mp hQsp.1) (a₁ := k) (a₂ := ⟨0, by omega⟩) h0
        have hv := congrArg (Fin.val : Fin Q.length → ℕ) this; dsimp only at hv; omega
      have hx_ne_last : Q[k] ≠ Q.getLast hQne := by
        intro h0; rw [List.getLast_eq_getElem] at h0
        have := (List.nodup_iff_injective_getElem.mp hQsp.1) (a₁ := k) (a₂ := ⟨Q.length - 1, by omega⟩) h0
        have hv := congrArg (Fin.val : Fin Q.length → ℕ) this; dsimp only at hv; omega
      rcases List.mem_append.mp hxW with h1 | h2
      · obtain ⟨t, ht, hget⟩ := List.getElem_of_mem h1
        have ht_lt : t < k1.val + 1 := by rw [List.length_take] at ht; dsimp only [di] at *; omega
        rw [List.getElem_take] at hget
        by_cases ht0 : t = 0
        · apply hx_ne_hd; rw [hQhd_eq, ← di.hhd, List.head_eq_getElem, ← hget]; congr 1
        · exact di.hint ⟨t, by dsimp only [di] at *; omega⟩ (by dsimp only; omega)
            (by dsimp only [di] at *; omega) r (hget.trans hEq)
      · obtain ⟨t, ht, hget⟩ := List.getElem_of_mem h2
        rw [List.getElem_drop] at hget
        have ht_lt : k2.val + 1 + t < dj.path.length := by rw [List.length_drop] at ht; dsimp only [dj] at *; omega
        by_cases ht_last : k2.val + 1 + t + 1 = dj.path.length
        · apply hx_ne_last; rw [hQlast_eq, ← dj.hlast, List.getLast_eq_getElem, ← hget]; congr 1; omega
        · exact dj.hint ⟨k2.val + 1 + t, ht_lt⟩ (by dsimp only; omega) (by dsimp only; omega) r (hget.trans hEq)
    let dnew : Detour (G := G) S f :=
      ⟨di.p, dj.q, by have := di.hpq; omega, dj.hqm, Q, hQsp,
        fun x hx => by
          rcases List.mem_append.mp (hQsub x hx) with h1 | h2
          · exact di.hmem x (List.mem_of_mem_take h1)
          · exact dj.hmem x (List.mem_of_mem_drop h2),
        hQlen, hQne, hQhd_eq, hQlast_eq, hQint⟩
    cases i with
    | zero =>
      have h0eq : ds[0]'hi = ds.head hdsne := (List.head_eq_getElem hdsne).symm
      have hdp : dnew.p < imax := by dsimp only [dnew, di]; rw [h0eq]; exact hdshd_p
      have hle := hdshd_max dnew hdp
      rw [← h0eq] at hle; dsimp only [dnew, di] at hle hdi_lt_dj; omega
    | succ i' =>
      have hdp : dnew.p < (ds[i']'(by omega)).q := (hdsstep i' hi).2.1
      have hle := (hdsstep i' hi).2.2.2 dnew hdp
      dsimp only [dnew, di] at hle hdi_lt_dj; omega
  -- Augment `ds` at the front if `(ds.head).p > 0` and at the back if `(ds.getLast).q < m - 1`!
  have hfront : ∃ pre : List (Detour (G := G) S f),
      (pre = [] ∧ (ds.head hdsne).p = 0) ∨
      (∃ c0 : Detour (G := G) S f, pre = [c0] ∧ c0.p = 0 ∧ 0 < (ds.head hdsne).p ∧
        (ds.head hdsne).p < c0.q ∧ c0.q ≤ imax ∧ c0.path.length = 2 ∧
        ∀ x ∈ A, ¬ ((ds.head hdsne).p < x ∧ x < c0.q)) := by
    by_cases hp0 : (ds.head hdsne).p = 0
    · exact ⟨[], Or.inl ⟨rfl, hp0⟩⟩
    · let A_gt := A.filter fun x => (ds.head hdsne).p < x
      have hAne : A_gt.Nonempty := ⟨imax, mem_filter.mpr ⟨himax_mem, hdshd_p⟩⟩
      let a0 := A_gt.min' hAne
      have ha0_mem := min'_mem A_gt hAne
      have ha0A : a0 ∈ A := (mem_filter.mp ha0_mem).1
      have ha0_gt : (ds.head hdsne).p < a0 := (mem_filter.mp ha0_mem).2
      have ha0_le : a0 ≤ imax := le_max' A a0 ha0A
      obtain ⟨ia0, hia0, ha0_eq⟩ := mem_image.mp ha0A
      have ha0_adj : G.Adj (f ⟨0, by omega⟩) (f ⟨a0, by omega⟩) := by
        have hEq : (⟨a0, by omega⟩ : Fin m) = ia0 := Fin.ext ha0_eq.symm
        rw [hEq]; exact (mem_filter.mp hia0).2
      refine ⟨[mkChord 0 a0 (by omega) (by omega) ha0_adj], Or.inr ⟨mkChord 0 a0 (by omega) (by omega) ha0_adj,
        rfl, rfl, by omega, ha0_gt, ha0_le, rfl, fun x hxA ⟨h1, h2⟩ => ?_⟩⟩
      have := min'_le A_gt x (mem_filter.mpr ⟨hxA, h1⟩)
      dsimp only [mkChord, a0] at h2; omega
  have hback : ∃ suf : List (Detour (G := G) S f),
      (suf = [] ∧ (ds.getLast hdsne).q = m - 1) ∨
      (∃ c1 : Detour (G := G) S f, suf = [c1] ∧ c1.q = m - 1 ∧ (ds.getLast hdsne).q < m - 1 ∧
        jmin ≤ c1.p ∧ c1.p < (ds.getLast hdsne).q ∧ c1.path.length = 2 ∧
        ∀ x ∈ Dset, ¬ (c1.p < x ∧ x < (ds.getLast hdsne).q)) := by
    by_cases hqm : (ds.getLast hdsne).q = m - 1
    · exact ⟨[], Or.inl ⟨rfl, hqm⟩⟩
    · have hqlt : (ds.getLast hdsne).q < m - 1 := by have := (ds.getLast hdsne).hqm; omega
      let D_lt := Dset.filter fun x => x < (ds.getLast hdsne).q
      have hDne : D_lt.Nonempty := ⟨jmin, mem_filter.mpr ⟨hjmin_mem, hdslast_q⟩⟩
      let d0 := D_lt.max' hDne
      have hd0_mem := max'_mem D_lt hDne
      have hd0D : d0 ∈ Dset := (mem_filter.mp hd0_mem).1
      have hd0_lt : d0 < (ds.getLast hdsne).q := (mem_filter.mp hd0_mem).2
      have hd0_ge : jmin ≤ d0 := min'_le Dset d0 hd0D
      obtain ⟨id0, hid0, hd0_eq⟩ := mem_image.mp hd0D
      have hd0_adj : G.Adj (f ⟨d0, by omega⟩) (f ⟨m - 1, by omega⟩) := by
        have hEq : (⟨d0, by omega⟩ : Fin m) = id0 := Fin.ext hd0_eq.symm
        rw [hEq]; exact (mem_filter.mp hid0).2.symm
      refine ⟨[mkChord d0 (m - 1) (by omega) (by omega) hd0_adj],
        Or.inr ⟨mkChord d0 (m - 1) (by omega) (by omega) hd0_adj,
        rfl, rfl, hqlt, hd0_ge, hd0_lt, rfl, fun x hxD ⟨h1, h2⟩ => ?_⟩⟩
      have := le_max' D_lt x (mem_filter.mpr ⟨hxD, h2⟩)
      dsimp only [mkChord, d0] at h1; omega
  obtain ⟨pre, hpre⟩ := hfront
  obtain ⟨suf, hsuf⟩ := hback
  let aug := pre ++ ds ++ suf
  have haug_len : 1 ≤ aug.length := by
    have : 1 ≤ ds.length := List.length_pos_iff_ne_nil.mpr hdsne
    simp only [aug, List.length_append]; omega
  let Dfn : Fin aug.length → Detour (G := G) S f := fun h => aug[h.val]
  -- Helper facts about `ds` step-2 gaps: `q_{b-1} ≤ p_{b+1}` by maximality!
  have hds_gap : ∀ i : ℕ, ∀ hi : i + 2 < ds.length, (ds[i]'(by omega)).q ≤ (ds[i + 2]'hi).p := by
    intro i hi
    by_contra hlt
    have hq_lt := hds_q_mono (i + 1) (i + 2) (by omega) hi
    have hle := (hdsstep i (by omega)).2.2.2 (ds[i + 2]'hi) (by omega)
    omega
  have hds_p_ge_imax : ∀ i : ℕ, ∀ hi : i + 1 < ds.length, imax ≤ (ds[i + 1]'hi).p := by
    intro i hi
    by_contra hlt
    have hq_lt := hds_q_mono 0 (i + 1) (by omega) hi
    have hle := hdshd_max (ds[i + 1]'hi) (by omega)
    have h0 : ds.head hdsne = ds[0]'(by omega) := List.head_eq_getElem hdsne
    rw [h0] at hle; omega
  have hds_q_le_jmin : ∀ i : ℕ, ∀ hi : i + 1 < ds.length, (ds[i]'(by omega)).q ≤ jmin := fun i hi =>
    (hdsstep i hi).1
  have hds_first_q : imax < (ds[0]'(List.length_pos_iff_ne_nil.mpr hdsne)).q := by
    obtain ⟨d0, hd0p, hd0q⟩ := exists_detour_crossing h2c hm hfinj hfmem (by omega : 0 < imax) (by omega)
    have hle := hdshd_max d0 hd0p
    rw [List.head_eq_getElem hdsne] at hle; omega
  have hds_last_p : (ds[ds.length - 1]'(by have := List.length_pos_iff_ne_nil.mpr hdsne; omega)).p < jmin := by
    have hpos := List.length_pos_iff_ne_nil.mpr hdsne
    by_cases h1 : ds.length = 1
    · have h0 : ds[ds.length - 1]'(by omega) = ds.head hdsne := by rw [List.head_eq_getElem]; congr 1; omega
      rw [h0]; omega
    · have hst := hdsstep (ds.length - 2) (by omega)
      have hEq : ds[ds.length - 2 + 1]'(by omega) = ds[ds.length - 1]'(by omega) := by congr 1; omega
      rw [hEq] at hst; omega
  -- Verify the hypotheses of `detour_chain_cycle` for `aug`!
  have ha0_aug : (Dfn ⟨0, by omega⟩).p = 0 := by
    dsimp only [Dfn, aug]
    rcases hpre with ⟨rfl, hp0⟩ | ⟨c0, rfl, hc0p, _⟩
    · simp only [List.nil_append, List.getElem_append_left (List.length_pos_iff_ne_nil.mpr hdsne)]
      rw [← List.head_eq_getElem hdsne]; exact hp0
    · simp [hc0p]
  have hbk_aug : (Dfn ⟨aug.length - 1, by omega⟩).q = m - 1 := by
    dsimp only [Dfn, aug]
    rcases hsuf with ⟨rfl, hqm⟩ | ⟨c1, rfl, hc1q, _⟩
    · simp only [List.append_nil]
      have hne_pd : pre ++ ds ≠ [] := by simp [hdsne]
      rw [← List.getLast_eq_getElem hne_pd, List.getLast_append_of_ne_nil _ hdsne]; exact hqm
    · have hget : (pre ++ ds ++ [c1])[(pre ++ ds ++ [c1]).length - 1]'(by simp) = c1 := by
        rw [List.getElem_append_right (by simp)]; simp
      rw [hget]; exact hc1q
  have hstep_aug : ∀ h : ℕ, ∀ hh : h + 1 < aug.length,
      (Dfn ⟨h, by omega⟩).p < (Dfn ⟨h + 1, hh⟩).p ∧
      (Dfn ⟨h + 1, hh⟩).p < (Dfn ⟨h, by omega⟩).q ∧
      (Dfn ⟨h, by omega⟩).q < (Dfn ⟨h + 1, hh⟩).q := by
    intro h hh
    dsimp only [Dfn, aug] at hh ⊢
    rcases hpre with ⟨rfl, _⟩ | ⟨c0, rfl, hc0p, hds0p_pos, hds0p_lt, hc0q_le, _, _⟩ <;>
    rcases hsuf with ⟨rfl, _⟩ | ⟨c1, rfl, hc1q, hdsq_lt, hjmin_le, hc1p_lt, _, _⟩
    · simp only [List.nil_append, List.append_nil] at hh ⊢
      have hst := hdsstep h hh
      have hp_lt : (ds[h]'(by omega)).p < (ds[h + 1]'hh).p := by
        cases h with
        | zero =>
          have h0 : ds[0]'(by omega) = ds.head hdsne := (List.head_eq_getElem hdsne).symm
          have := hds_p_ge_imax 0 hh; rw [h0]; omega
        | succ h' =>
          exact lt_of_lt_of_le (hdsstep h' (by omega)).2.1 (hds_gap h' hh)
      exact ⟨hp_lt, hst.2.1, hst.2.2.1⟩
    · simp only [List.nil_append] at hh ⊢
      have hpos := List.length_pos_iff_ne_nil.mpr hdsne
      by_cases hlt : h + 1 < ds.length
      · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]
        have hst := hdsstep h hlt
        have hp_lt : (ds[h]'(by omega)).p < (ds[h + 1]'hlt).p := by
          cases h with
          | zero =>
            have h0 : ds[0]'(by omega) = ds.head hdsne := (List.head_eq_getElem hdsne).symm
            have := hds_p_ge_imax 0 hlt; rw [h0]; omega
          | succ h' =>
            exact lt_of_lt_of_le (hdsstep h' (by omega)).2.1 (hds_gap h' hlt)
        exact ⟨hp_lt, hst.2.1, hst.2.2.1⟩
      · have hh_eq : h = ds.length - 1 := by simp only [List.length_append, List.length_cons, List.length_nil] at hh; omega
        rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
        have hlast_eq : ds[h]'(by omega) = ds.getLast hdsne := by rw [List.getLast_eq_getElem]; congr 1
        have hget1 : [c1][h + 1 - ds.length]'(by simp; omega) = c1 := by simp [hh_eq]
        rw [hget1]
        have hlast_p : (ds[h]'(by omega)).p < jmin := by simp only [hh_eq]; exact hds_last_p
        rw [hlast_eq] at hlast_p ⊢
        exact ⟨by omega, hc1p_lt, by omega⟩
    · simp only [List.append_nil, List.singleton_append] at hh ⊢
      cases h with
      | zero =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ]
        have h0 : ds[0]'(by simpa using hh) = ds.head hdsne := (List.head_eq_getElem hdsne).symm
        rw [h0]; exact ⟨by omega, hds0p_lt, by rw [← h0]; omega⟩
      | succ h' =>
        simp only [List.getElem_cons_succ]
        have hh' : h' + 1 < ds.length := by simpa using hh
        have hst := hdsstep h' hh'
        have hp_lt : (ds[h']'(by omega)).p < (ds[h' + 1]'hh').p := by
          cases h' with
          | zero =>
            have h0 : ds[0]'(by omega) = ds.head hdsne := (List.head_eq_getElem hdsne).symm
            have := hds_p_ge_imax 0 hh'; rw [h0]; omega
          | succ h'' =>
            exact lt_of_lt_of_le (hdsstep h'' (by omega)).2.1 (hds_gap h'' hh')
        exact ⟨hp_lt, hst.2.1, hst.2.2.1⟩
    · simp only [List.singleton_append] at hh ⊢
      have hpos := List.length_pos_iff_ne_nil.mpr hdsne
      cases h with
      | zero =>
        rw [List.getElem_append_left (by simp), List.getElem_append_left (by simp; omega)]
        simp only [List.getElem_cons_zero, List.getElem_cons_succ]
        have h0 : ds[0]'hpos = ds.head hdsne := (List.head_eq_getElem hdsne).symm
        rw [h0]; exact ⟨by omega, hds0p_lt, by rw [← h0]; omega⟩
      | succ h' =>
        by_cases hlt : h' + 1 < ds.length
        · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega)]
          simp only [List.getElem_cons_succ]
          have hst := hdsstep h' hlt
          have hp_lt : (ds[h']'(by omega)).p < (ds[h' + 1]'hlt).p := by
            cases h' with
            | zero =>
              have h0 : ds[0]'(by omega) = ds.head hdsne := (List.head_eq_getElem hdsne).symm
              have := hds_p_ge_imax 0 hlt; rw [h0]; omega
            | succ h'' =>
              exact lt_of_lt_of_le (hdsstep h'' (by omega)).2.1 (hds_gap h'' hlt)
          exact ⟨hp_lt, hst.2.1, hst.2.2.1⟩
        · have hh'_eq : h' = ds.length - 1 := by simp only [List.length_append, List.length_cons, List.length_nil] at hh; omega
          rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega)]
          simp only [List.getElem_cons_succ]
          have hlast_eq : ds[h']'(by omega) = ds.getLast hdsne := by rw [List.getLast_eq_getElem]; congr 1
          have hget1 : [c1][h' + 1 + 1 - (c0 :: ds).length]'(by simp; omega) = c1 := by simp [hh'_eq]
          rw [hget1]
          have hlast_p : (ds[h']'(by omega)).p < jmin := by simp only [hh'_eq]; exact hds_last_p
          rw [hlast_eq] at hlast_p ⊢
          exact ⟨by omega, hc1p_lt, by omega⟩
  have hgap_aug : ∀ h : ℕ, ∀ hh : h + 2 < aug.length,
      (Dfn ⟨h, by omega⟩).q ≤ (Dfn ⟨h + 2, hh⟩).p := by
    intro h hh
    dsimp only [Dfn, aug] at hh ⊢
    rcases hpre with ⟨rfl, _⟩ | ⟨c0, rfl, hc0p, hds0p_pos, hds0p_lt, hc0q_le, _, _⟩ <;>
    rcases hsuf with ⟨rfl, _⟩ | ⟨c1, rfl, hc1q, hdsq_lt, hjmin_le, hc1p_lt, _, _⟩
    · simp only [List.nil_append, List.append_nil] at hh ⊢; exact hds_gap h hh
    · simp only [List.nil_append] at hh ⊢
      by_cases hlt : h + 2 < ds.length
      · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]; exact hds_gap h hlt
      · have hh_eq : h + 2 = ds.length := by simp only [List.length_append, List.length_cons, List.length_nil] at hh; omega
        rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
        have hget1 : [c1][h + 2 - ds.length]'(by simp; omega) = c1 := by simp [hh_eq]
        rw [hget1]; exact (hds_q_le_jmin h (by omega)).trans hjmin_le
    · simp only [List.append_nil, List.singleton_append] at hh ⊢
      cases h with
      | zero =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ]
        exact hc0q_le.trans (hds_p_ge_imax 0 (by simp only [List.length_cons] at hh; omega))
      | succ h' =>
        simp only [List.getElem_cons_succ]; exact hds_gap h' (by simp only [List.length_cons] at hh; omega)
    · simp only [List.singleton_append] at hh ⊢
      have hpos := List.length_pos_iff_ne_nil.mpr hdsne
      cases h with
      | zero =>
        rw [List.getElem_append_left (by simp)]
        by_cases h1 : 1 < ds.length
        · rw [List.getElem_append_left (by simp; omega)]
          simp only [List.getElem_cons_zero, List.getElem_cons_succ]
          exact hc0q_le.trans (hds_p_ge_imax 0 h1)
        · have hd1 : ds.length = 1 := by omega
          rw [List.getElem_append_right (by simp; omega)]
          simp only [List.getElem_cons_zero]
          have hget1 : [c1][2 - (c0 :: ds).length]'(by simp; omega) = c1 := by simp [hd1]
          rw [hget1]; omega
      | succ h' =>
        by_cases hlt : h' + 2 < ds.length
        · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega)]
          simp only [List.getElem_cons_succ]; exact hds_gap h' hlt
        · have hh'_eq : h' + 2 = ds.length := by simp only [List.length_append, List.length_cons, List.length_nil] at hh; omega
          rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega)]
          simp only [List.getElem_cons_succ]
          have hget1 : [c1][h' + 1 + 2 - (c0 :: ds).length]'(by simp; omega) = c1 := by simp [hh'_eq]
          rw [hget1]; exact (hds_q_le_jmin h' (by omega)).trans hjmin_le
  have hdisj_aug : ∀ h1 h2 : Fin aug.length, h1 ≠ h2 →
      ∀ (i1 : Fin (Dfn h1).path.length) (i2 : Fin (Dfn h2).path.length),
      0 < i1.val → i1.val + 1 < (Dfn h1).path.length →
      0 < i2.val → i2.val + 1 < (Dfn h2).path.length →
      (Dfn h1).path[i1] ≠ (Dfn h2).path[i2] := by
    have h_in_ds : ∀ h : Fin aug.length, (∃ i : Fin (Dfn h).path.length, 0 < i.val ∧ i.val + 1 < (Dfn h).path.length) →
        ∃ idx : Fin ds.length, h.val = pre.length + idx.val ∧ Dfn h = ds[idx.val] := by
      intro h ⟨i, hi0, hil⟩
      dsimp only [Dfn, aug] at hil ⊢
      have hlen3 : 3 ≤ (pre ++ ds ++ suf)[h.val].path.length := by omega
      by_cases h1 : h.val < pre.length
      · exfalso
        rw [List.getElem_append_left (by simp; omega), List.getElem_append_left h1] at hlen3
        rcases hpre with ⟨rfl, _⟩ | ⟨c0, rfl, _, _, _, _, hlen2, _⟩
        · simp at h1
        · have h0 : h.val = 0 := by simp at h1; omega
          simp [h0, hlen2] at hlen3
      · by_cases h2 : h.val < pre.length + ds.length
        · refine ⟨⟨h.val - pre.length, by omega⟩, by dsimp only; omega, ?_⟩
          rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega)]
        · exfalso
          rw [List.getElem_append_right (by simp; omega)] at hlen3
          rcases hsuf with ⟨rfl, _⟩ | ⟨c1, rfl, _, _, _, _, hlen2, _⟩
          · have := h.isLt; simp only [aug, List.length_append, List.length_nil] at this; omega
          · have h0 : h.val - (pre ++ ds).length = 0 := by
              have hlt := h.isLt
              simp only [aug, List.length_append, List.length_cons, List.length_nil] at hlt
              have hlen_pd : (pre ++ ds).length = pre.length + ds.length := List.length_append
              omega
            simp only [h0, List.getElem_cons_zero, hlen2] at hlen3; omega
    intro h1 h2 hne i1 i2 hi10 hi1l hi20 hi2l
    obtain ⟨idx1, heq1, hD1⟩ := h_in_ds h1 ⟨i1, hi10, hi1l⟩
    obtain ⟨idx2, heq2, hD2⟩ := h_in_ds h2 ⟨i2, hi20, hi2l⟩
    have hidx_ne : idx1.val ≠ idx2.val := fun h => hne (Fin.ext (by omega))
    rcases lt_or_gt_of_ne hidx_ne with hlt | hgt
    · have hres := hds_disj idx1.val idx2.val idx1.isLt idx2.isLt hlt
        ⟨i1.val, hD1 ▸ i1.isLt⟩ ⟨i2.val, hD2 ▸ i2.isLt⟩
        (by dsimp only; omega) (by dsimp only; rw [← hD1]; exact hi1l)
        (by dsimp only; omega) (by dsimp only; rw [← hD2]; exact hi2l)
      simpa [hD1, hD2] using hres
    · have hres := hds_disj idx2.val idx1.val idx2.isLt idx1.isLt hgt
        ⟨i2.val, hD2 ▸ i2.isLt⟩ ⟨i1.val, hD1 ▸ i1.isLt⟩
        (by dsimp only; omega) (by dsimp only; rw [← hD2]; exact hi2l)
        (by dsimp only; omega) (by dsimp only; rw [← hD1]; exact hi1l)
      simpa [hD1, hD2] using hres.symm
  -- Apply `detour_chain_cycle` to `Dfn`!
  obtain ⟨P1, P2, hP1ne, hP2ne, hP1sp, hP2sp, hP1mem, hP2mem, hP1len, hP2len,
    hP1hd, hP1last, hP2hd, hP2last, hP12disj, hP12cov⟩ :=
    detour_chain_cycle hm hfinj hfmem hfadj aug.length haug_len Dfn ha0_aug hbk_aug
      hstep_aug hgap_aug hdisj_aug
  have hcyc : HasCycleIn G S ((P1.length - 1) + (P2.length - 1)) :=
    HasCycleIn.of_two_simplePaths hP1sp hP2sp hP1mem hP2mem hP1len hP2len hP1ne hP2ne
      (hP1hd.trans hP2hd.symm) (hP1last.trans hP2last.symm) hP12disj
  refine ⟨(P1.length - 1) + (P2.length - 1), (min_le_right _ _).trans ?_, hcyc⟩
  -- Every vertex in `{f 0, f (m-1)} ∪ N_P(f 0) ∪ N_P(f (m-1))` lies in `P1.toFinset ∪ P2.toFinset`!
  have hcov_AD : ∀ x ∈ A ∪ Dset, ∀ h : ℕ, ∀ hh : h + 1 < aug.length,
      ¬ ((Dfn ⟨h + 1, hh⟩).p < x ∧ x < (Dfn ⟨h, by omega⟩).q) := by
    intro x hx h hh ⟨hlo, hhi⟩
    dsimp only [Dfn, aug] at hh hlo hhi
    have hmid_miss : ∀ a b : ℕ, imax ≤ a → b ≤ jmin → ¬ (a < x ∧ x < b) := by
      intro a b ha hb ⟨h1, h2⟩
      rcases mem_union.mp hx with hxA | hxD
      · have := le_max' A x hxA; omega
      · have := min'_le Dset x hxD; omega
    rcases hpre with ⟨rfl, _⟩ | ⟨c0, rfl, hc0p, _, _, hc0q_le, _, hc0miss⟩ <;>
    rcases hsuf with ⟨rfl, _⟩ | ⟨c1, rfl, hc1q, _, hjmin_le, _, _, hc1miss⟩
    · simp only [List.nil_append, List.append_nil] at hh hlo hhi
      exact hmid_miss _ _ (hds_p_ge_imax h hh) (hds_q_le_jmin h hh) ⟨hlo, hhi⟩
    · simp only [List.nil_append] at hh hlo hhi
      have hpos := List.length_pos_iff_ne_nil.mpr hdsne
      by_cases hlt : h + 1 < ds.length
      · rw [List.getElem_append_left (by omega)] at hhi; rw [List.getElem_append_left hlt] at hlo
        exact hmid_miss _ _ (hds_p_ge_imax h hlt) (hds_q_le_jmin h hlt) ⟨hlo, hhi⟩
      · have hh_eq : h = ds.length - 1 := by simp only [List.length_append, List.length_cons, List.length_nil] at hh; omega
        rw [List.getElem_append_left (by omega)] at hhi; rw [List.getElem_append_right (by omega)] at hlo
        have hget1 : [c1][h + 1 - ds.length]'(by simp; omega) = c1 := by simp [hh_eq]
        have hlast_eq : ds[h]'(by omega) = ds.getLast hdsne := by rw [List.getLast_eq_getElem]; congr 1
        rw [hget1] at hlo; rw [hlast_eq] at hhi
        rcases mem_union.mp hx with hxA | hxD
        · have := le_max' A x hxA; omega
        · exact hc1miss x hxD ⟨hlo, hhi⟩
    · simp only [List.append_nil, List.singleton_append] at hh hlo hhi
      cases h with
      | zero =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hlo hhi
        have h0 : ds[0]'(by simpa using hh) = ds.head hdsne := (List.head_eq_getElem hdsne).symm
        rw [h0] at hlo
        rcases mem_union.mp hx with hxA | hxD
        · exact hc0miss x hxA ⟨hlo, hhi⟩
        · have := min'_le Dset x hxD; omega
      | succ h' =>
        simp only [List.getElem_cons_succ] at hlo hhi
        exact hmid_miss _ _ (hds_p_ge_imax h' (by simpa using hh)) (hds_q_le_jmin h' (by simpa using hh)) ⟨hlo, hhi⟩
    · simp only [List.singleton_append] at hh hlo hhi
      have hpos := List.length_pos_iff_ne_nil.mpr hdsne
      cases h with
      | zero =>
        rw [List.getElem_append_left (by simp)] at hhi
        rw [List.getElem_append_left (by simp; omega)] at hlo
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hlo hhi
        have h0 : ds[0]'hpos = ds.head hdsne := (List.head_eq_getElem hdsne).symm
        rw [h0] at hlo
        rcases mem_union.mp hx with hxA | hxD
        · exact hc0miss x hxA ⟨hlo, hhi⟩
        · have := min'_le Dset x hxD; omega
      | succ h' =>
        by_cases hlt : h' + 1 < ds.length
        · rw [List.getElem_append_left (by simp; omega)] at hhi
          rw [List.getElem_append_left (by simp; omega)] at hlo
          simp only [List.getElem_cons_succ] at hlo hhi
          exact hmid_miss _ _ (hds_p_ge_imax h' hlt) (hds_q_le_jmin h' hlt) ⟨hlo, hhi⟩
        · have hh'_eq : h' = ds.length - 1 := by simp only [List.length_append, List.length_cons, List.length_nil] at hh; omega
          rw [List.getElem_append_left (by simp; omega)] at hhi
          rw [List.getElem_append_right (by simp; omega)] at hlo
          simp only [List.getElem_cons_succ] at hhi
          have hget1 : [c1][h' + 1 + 1 - (c0 :: ds).length]'(by simp; omega) = c1 := by simp [hh'_eq]
          have hlast_eq : ds[h']'(by omega) = ds.getLast hdsne := by rw [List.getLast_eq_getElem]; congr 1
          rw [hget1] at hlo; rw [hlast_eq] at hhi
          rcases mem_union.mp hx with hxA | hxD
          · have := le_max' A x hxA; omega
          · exact hc1miss x hxD ⟨hlo, hhi⟩
  -- Count `|P1.toFinset ∪ P2.toFinset| = (P1.length - 1) + (P2.length - 1)`.
  have hunion_card : (P1.toFinset ∪ P2.toFinset).card = (P1.length - 1) + (P2.length - 1) := by
    have h1 : P1.toFinset.card = P1.length := List.toFinset_card_of_nodup hP1sp.1
    have h2 : P2.toFinset.card = P2.length := List.toFinset_card_of_nodup hP2sp.1
    have hinter : P1.toFinset ∩ P2.toFinset = {f ⟨0, by omega⟩, f ⟨m - 1, by omega⟩} := by
      ext x
      simp only [mem_inter, List.mem_toFinset, mem_insert, mem_singleton]
      constructor
      · rintro ⟨hx1, hx2⟩
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx1
        obtain ⟨j, hj, heq⟩ := List.getElem_of_mem hx2
        by_cases hj0 : j = 0
        · left; rw [← heq, show P2[j]'hj = P2.head hP2ne by rw [List.head_eq_getElem]; congr 1, hP2hd]
        · by_cases hjl : j + 1 = P2.length
          · right; rw [← heq, show P2[j]'hj = P2.getLast hP2ne by rw [List.getLast_eq_getElem]; congr 1; omega, hP2last]
          · exact (hP12disj ⟨i, hi⟩ ⟨j, hj⟩ (by dsimp only; omega) (by dsimp only; omega) heq.symm).elim
      · rintro (rfl | rfl)
        · exact ⟨hP1hd ▸ List.head_mem hP1ne, hP2hd ▸ List.head_mem hP2ne⟩
        · exact ⟨hP1last ▸ List.getLast_mem hP1ne, hP2last ▸ List.getLast_mem hP2ne⟩
    have hne_0m : f ⟨0, by omega⟩ ≠ f ⟨m - 1, by omega⟩ := fun h => by
      have := congrArg Fin.val (hfinj h); dsimp only at this; omega
    have hcu := card_union_add_card_inter P1.toFinset P2.toFinset
    rw [h1, h2, hinter, card_pair hne_0m] at hcu
    omega
  -- Map `insert 0 (insert (m - 1) (A ∪ Dset))` injectively into `P1.toFinset ∪ P2.toFinset`!
  let Covered : Finset ℕ := insert 0 (insert (m - 1) (A ∪ Dset))
  have hcov_le : Covered.card ≤ (P1.toFinset ∪ P2.toFinset).card := by
    refine card_le_card_of_injOn (fun k => if hk : k < m then f ⟨k, hk⟩ else f ⟨0, by omega⟩) ?_ ?_
    · intro k hk
      have hk' : k ∈ Covered := mem_coe.mp hk
      have hkm : k < m := by
        simp only [Covered, mem_insert, mem_union] at hk'
        rcases hk' with rfl | rfl | hkA | hkD
        · omega
        · omega
        · obtain ⟨r, _, rfl⟩ := mem_image.mp hkA; exact r.isLt
        · obtain ⟨r, _, rfl⟩ := mem_image.mp hkD; exact r.isLt
      dsimp only; rw [dite_eq_left hkm, mem_coe, mem_union, List.mem_toFinset, List.mem_toFinset]
      simp only [Covered, mem_insert] at hk'
      rcases hk' with rfl | rfl | hkAD
      · exact Or.inl (hP1hd ▸ List.head_mem hP1ne)
      · exact Or.inl (hP1last ▸ List.getLast_mem hP1ne)
      · exact hP12cov ⟨k, hkm⟩ (fun h hh => hcov_AD k hkAD h hh)
    · intro k1 hk1 k2 hk2 heq
      have hk1' : k1 ∈ Covered := mem_coe.mp hk1
      have hk2' : k2 ∈ Covered := mem_coe.mp hk2
      have hkm1 : k1 < m := by
        simp only [Covered, mem_insert, mem_union] at hk1'
        rcases hk1' with rfl | rfl | hkA | hkD
        · omega
        · omega
        · obtain ⟨r, _, rfl⟩ := mem_image.mp hkA; exact r.isLt
        · obtain ⟨r, _, rfl⟩ := mem_image.mp hkD; exact r.isLt
      have hkm2 : k2 < m := by
        simp only [Covered, mem_insert, mem_union] at hk2'
        rcases hk2' with rfl | rfl | hkA | hkD
        · omega
        · omega
        · obtain ⟨r, _, rfl⟩ := mem_image.mp hkA; exact r.isLt
        · obtain ⟨r, _, rfl⟩ := mem_image.mp hkD; exact r.isLt
      dsimp only at heq; rw [dite_eq_left hkm1, dite_eq_left hkm2] at heq
      have := congrArg Fin.val (hfinj heq); dsimp only at this; exact this
  -- Compute `Covered.card ≥ A.card + Dset.card + 1` since `0, m-1 ∉ A ∪ Dset` and `|A ∩ Dset| ≤ 1`!
  have h0_not : 0 ∉ A ∪ Dset := by
    rw [mem_union]; rintro (h | h) <;> obtain ⟨r, hr, heq⟩ := mem_image.mp h
    · have : r = ⟨0, by omega⟩ := Fin.ext heq; exact (mem_filter.mp hr).2.ne (congrArg f this.symm)
    · have : r = ⟨0, by omega⟩ := Fin.ext heq; exact hnadj_ends (this ▸ (mem_filter.mp hr).2).symm
  have hm1_not : m - 1 ∉ A ∪ Dset := by
    rw [mem_union]; rintro (h | h) <;> obtain ⟨r, hr, heq⟩ := mem_image.mp h
    · have : r = ⟨m - 1, by omega⟩ := Fin.ext heq; exact hnadj_ends (this ▸ (mem_filter.mp hr).2)
    · have : r = ⟨m - 1, by omega⟩ := Fin.ext heq; exact (mem_filter.mp hr).2.ne (congrArg f this.symm)
  have hinter_le : (A ∩ Dset).card ≤ 1 := by
    have hsub : A ∩ Dset ⊆ {imax} := by
      intro x hx
      rw [mem_singleton]
      have h1 := le_max' A x (mem_inter.mp hx).1
      have h2 := min'_le Dset x (mem_inter.mp hx).2
      omega
    exact (card_le_card hsub).trans (by simp)
  have hAcard : degIn G (univ.image f) (f ⟨0, by omega⟩) = A.card := by
    unfold degIn
    rw [card_image_of_injective _ Fin.val_injective]
    symm
    refine card_bij (fun i _ => f i)
      (fun i hi => mem_filter.mpr ⟨mem_image.mpr ⟨i, mem_univ _, rfl⟩, (mem_filter.mp hi).2⟩)
      (fun _ _ _ _ h => hfinj h)
      (fun x hx => by
        obtain ⟨i, _, rfl⟩ := mem_image.mp (mem_filter.mp hx).1
        exact ⟨i, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩, rfl⟩)
  have hDcard : degIn G (univ.image f) (f ⟨m - 1, by omega⟩) = Dset.card := by
    unfold degIn
    rw [card_image_of_injective _ Fin.val_injective]
    symm
    refine card_bij (fun j _ => f j)
      (fun j hj => mem_filter.mpr ⟨mem_image.mpr ⟨j, mem_univ _, rfl⟩, (mem_filter.mp hj).2⟩)
      (fun _ _ _ _ h => hfinj h)
      (fun x hx => by
        obtain ⟨j, _, rfl⟩ := mem_image.mp (mem_filter.mp hx).1
        exact ⟨j, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩, rfl⟩)
  have hcov_card : Covered.card = (A ∪ Dset).card + 2 := by
    dsimp only [Covered]
    rw [card_insert_of_notMem (by rw [mem_insert]; push Not; exact ⟨by omega, h0_not⟩),
      card_insert_of_notMem hm1_not]
  have hcu := card_union_add_card_inter A Dset
  omega

/-- **§6.S1 Path Bound:** In any 2-connected graph on `S`, a simple path `f : Fin m → V` (`m ≥ 3`)
    implies a simple cycle in `S` of length at least `min m (deg_P(f 0) + deg_P(f (m - 1)))`. -/
theorem path_cycle_bound [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} (h2c : IsTwoConnectedOn G S)
    {m : ℕ} (hm : 3 ≤ m) {f : Fin m → V}
    (hfinj : Function.Injective f) (hfmem : ∀ i, f i ∈ S)
    (hfadj : ∀ i : Fin (m - 1), G.Adj (f ⟨i.val, by omega⟩) (f ⟨i.val + 1, by omega⟩)) :
    ∃ L, min m (degIn G (univ.image f) (f ⟨0, by omega⟩) +
      degIn G (univ.image f) (f ⟨m - 1, by omega⟩)) ≤ L ∧ HasCycleIn G S L := by
  by_cases hadj : G.Adj (f ⟨0, by omega⟩) (f ⟨m - 1, by omega⟩)
  · have hp : HasPathIn G S (m - 1) (f ⟨0, by omega⟩) (f ⟨m - 1, by omega⟩) :=
      ⟨fun i => f ⟨i.val, by omega⟩, fun i j h => Fin.ext (congrArg (Fin.val : Fin m → ℕ) (hfinj h)),
        fun _ => hfmem _, rfl, rfl, fun i => hfadj i⟩
    exact ⟨m, min_le_left _ _, hp.to_cycleIn hm hadj.symm⟩
  · by_cases hcross : ∃ i j : Fin m, G.Adj (f ⟨0, by omega⟩) (f i) ∧
        G.Adj (f ⟨m - 1, by omega⟩) (f j) ∧ j.val < i.val
    · exact path_cycle_bound_crossing hm hfinj hfmem hfadj hadj hcross
    · push Not at hcross
      exact path_cycle_bound_noncrossing h2c hm hfinj hfmem hfadj hadj hcross

/-! ### Degree Deletion & Remainder (`§6.S1`) -/

/-- `IsDegDeletion G S R d` means `S \ R` admits a reverse deletion order where each vertex has
    at most `d` neighbors among `R` and the vertices preceding it in reverse order. -/
def IsDegDeletion [DecidableEq V] (G : SimpleGraph V) (S R : Finset V) (d : ℕ) : Prop :=
  R ⊆ S ∧ ∃ ord : List V, ord.Nodup ∧ (∀ v, v ∈ ord ↔ v ∈ S \ R) ∧
    ∀ i : Fin ord.length,
      ((R ∪ (ord.take i.val).toFinset).filter (G.Adj (ord[i]))).card ≤ d

/-- Repeatedly deleting vertices of current degree `≤ d` from `S` leaves a subset `R ⊆ S`
    with `IsDegDeletion G S R d` and minimum degree `≥ d + 1` inside `R`. -/
theorem exists_deg_deletion [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (d : ℕ) :
    ∃ R : Finset V, IsDegDeletion G S R d ∧ ∀ x ∈ R, d < degIn G R x := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    subst hn
    by_cases hmin : ∀ x ∈ S, d < degIn G S x
    · exact ⟨S, ⟨Subset.rfl, [], List.nodup_nil, by simp, fun i => Fin.elim0 i⟩, hmin⟩
    · push Not at hmin
      obtain ⟨v, hvS, hvdeg⟩ := hmin
      have hcard : (S.erase v).card < S.card := card_erase_lt_of_mem hvS
      obtain ⟨R, ⟨hRsub, ord, hnd, hmem, hdeg⟩, hRmin⟩ := ih (S.erase v).card hcard (S.erase v) rfl
      have hvR : v ∉ R := fun hv => (mem_erase.mp (hRsub hv)).1 rfl
      have hvord : v ∉ ord := fun hv => (mem_erase.mp (mem_sdiff.mp ((hmem v).mp hv)).1).1 rfl
      let ord' := ord ++ [v]
      have hnd' : ord'.Nodup := by
        rw [List.nodup_append]
        exact ⟨hnd, List.nodup_singleton v, fun x hx y hy heq => by
          rw [List.mem_singleton.mp hy] at heq; exact hvord (heq ▸ hx)⟩
      have hmem' : ∀ w, w ∈ ord' ↔ w ∈ S \ R := by
        intro w; simp only [ord', List.mem_append, List.mem_singleton, hmem, mem_sdiff, mem_erase]
        constructor
        · rintro (⟨⟨_, hwS⟩, hwR⟩ | rfl); exact ⟨hwS, hwR⟩; exact ⟨hvS, hvR⟩
        · rintro ⟨hwS, hwR⟩
          by_cases hwv : w = v
          · exact Or.inr hwv
          · exact Or.inl ⟨⟨hwv, hwS⟩, hwR⟩
      refine ⟨R, ⟨hRsub.trans (erase_subset v S), ord', hnd', hmem', ?_⟩, hRmin⟩
      intro i
      by_cases hi : i.val < ord.length
      · have hget : ord'[i] = ord[i.val]'hi := List.getElem_append_left hi
        have htake : ord'.take i.val = ord.take i.val := List.take_append_of_le_length (le_of_lt hi)
        rw [hget, htake]; exact hdeg ⟨i.val, hi⟩
      · have hi_eq : i.val = ord.length := by have := i.isLt; simp only [ord', List.length_append, List.length_singleton] at this; omega
        have hget : ord'[i] = v := by simp [ord', hi_eq]
        have htake : ord'.take i.val = ord := by simp [ord', hi_eq]
        rw [hget, htake]
        have hun : R ∪ ord.toFinset = S.erase v := by
          ext w; simp only [mem_union, List.mem_toFinset, hmem, mem_sdiff]
          constructor
          · rintro (hwR | ⟨hwe, _⟩); exact hRsub hwR; exact hwe
          · intro hwe; by_cases hwR : w ∈ R; exact Or.inl hwR; exact Or.inr ⟨hwe, hwR⟩
        rw [hun]
        have hEq : (@Finset.filter V (G.Adj v) (fun _ => Classical.propDecidable _) (S.erase v)).card = degIn G S v := by
          rw [← degIn_erase_self G S v]; unfold degIn; congr 1; ext w; simp
        exact hEq.le.trans hvdeg

/-- Edge count upper bound from a `d`-deletion order. -/
lemma IsDegDeletion.edgeCountIn_le [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S R : Finset V} {d : ℕ} (hdel : IsDegDeletion G S R d) :
    edgeCountIn G S ≤ edgeCountIn G R + d * (S.card - R.card) := by
  obtain ⟨hRsub, ord, hnd, hmem, hdeg⟩ := hdel
  have hord_len : ord.length = S.card - R.card := by
    have hto : ord.toFinset = S \ R := by ext x; simp [hmem]
    have hadd := card_sdiff_add_card_eq_card hRsub
    rw [← List.toFinset_card_of_nodup hnd, hto]; omega
  have hstep : ∀ k : ℕ, (hk : k ≤ ord.length) →
      edgeCountIn G (R ∪ (ord.take k).toFinset) ≤ edgeCountIn G R + d * k := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k' ih =>
      intro hk
      have htake_eq : (ord.take (k' + 1)).toFinset = insert (ord[k']'(by omega)) (ord.take k').toFinset := by
        rw [List.take_succ_eq_append_getElem (by omega), List.toFinset_append, List.toFinset_cons,
          List.toFinset_nil, union_comm, insert_empty_eq, singleton_union]
      have hnotmem : ord[k']'(by omega) ∉ R ∪ (ord.take k').toFinset := by
        rw [mem_union, List.mem_toFinset]; push Not
        refine ⟨(mem_sdiff.mp ((hmem _).mp (List.getElem_mem _))).2, fun h => ?_⟩
        obtain ⟨j, hj, heq⟩ := List.getElem_of_mem h
        have hjlt : j < k' := by simp at hj; omega
        rw [List.getElem_take] at heq
        have hinj := (List.nodup_iff_injective_getElem.mp hnd)
          (a₁ := ⟨j, by omega⟩) (a₂ := ⟨k', by omega⟩) heq
        have hv := congrArg (Fin.val : Fin ord.length → ℕ) hinj; dsimp only at hv; omega
      rw [htake_eq, union_insert, edgeCountIn_insert G hnotmem]
      have hd' : degIn G (R ∪ (ord.take k').toFinset) (ord[k']'(by omega)) ≤ d := by
        have := hdeg ⟨k', by omega⟩
        rw [degIn_congr_dec G _ (Classical.decRel G.Adj)]
        exact this
      have := ih (by omega)
      calc edgeCountIn G (R ∪ (ord.take k').toFinset) + degIn G (R ∪ (ord.take k').toFinset) (ord[k']'(by omega))
          ≤ edgeCountIn G R + d * k' + d := by omega
        _ = edgeCountIn G R + d * (k' + 1) := by ring
  have hfull : R ∪ (ord.take ord.length).toFinset = S := by
    rw [List.take_length]; ext x; simp only [mem_union, List.mem_toFinset, hmem, mem_sdiff]
    constructor
    · rintro (h | ⟨h, _⟩); exact hRsub h; exact h
    · intro hx; by_cases h : x ∈ R; exact Or.inl h; exact Or.inr ⟨hx, h⟩
  have hres := hstep ord.length (le_refl _)
  rw [hfull, hord_len] at hres
  exact hres

/-- Restricting a `d`-deletion order on `S` to any subset `Z ⊆ S` gives a `d`-deletion order
    from `Z` to `Z ∩ R`. -/
lemma IsDegDeletion.restrict [DecidableEq V] {G : SimpleGraph V} {S R Z : Finset V} {d : ℕ}
    (hdel : IsDegDeletion G S R d) (hZS : Z ⊆ S) :
    IsDegDeletion G Z (Z ∩ R) d := by
  obtain ⟨hRsub, ord, hnd, hmem, hdeg⟩ := hdel
  let ordZ := ord.filter (· ∈ Z)
  have hndZ : ordZ.Nodup := hnd.filter _
  have hmemZ : ∀ v, v ∈ ordZ ↔ v ∈ Z \ (Z ∩ R) := by
    intro v; simp only [ordZ, List.mem_filter, decide_eq_true_eq, hmem, mem_sdiff, mem_inter]
    constructor
    · rintro ⟨⟨_, hvR⟩, hvZ⟩; exact ⟨hvZ, fun h => hvR h.2⟩
    · rintro ⟨hvZ, hvNR⟩; exact ⟨⟨hZS hvZ, fun hvR => hvNR ⟨hvZ, hvR⟩⟩, hvZ⟩
  refine ⟨inter_subset_left, ordZ, hndZ, hmemZ, ?_⟩
  intro i
  -- Find the index `idx` of `ordZ[i]` in `ord`; then `(ordZ.take i).toFinset ⊆ (ord.take idx).toFinset`!
  have hvi_mem : ordZ[i] ∈ ord := (List.mem_filter.mp (List.getElem_mem i.isLt)).1
  obtain ⟨idx, hidx, hget_idx⟩ := List.getElem_of_mem hvi_mem
  have htake_sub : ∀ x ∈ ordZ.take i.val, x ∈ ord.take idx := by
    intro x hx
    -- In `ordZ`, `x` appears strictly before `ordZ[i]`, so in `ord` `x` also appears strictly before `ord[idx]`!
    obtain ⟨j, hj, hget_j⟩ := List.getElem_of_mem hx
    have hjlt : j < i.val := by simp at hj; omega
    rw [List.getElem_take] at hget_j
    -- Use `List.Sublist` order preservation via `List.indexOf` or `List.append_of_mem`?
    -- Actually `ord = ord.take idx ++ ord.drop idx`, so `ordZ = (ord.take idx).filter p ++ (ord.drop idx).filter p`!
    by_contra hxnot
    have hsplit : ord = ord.take idx ++ ord[idx]'hidx :: ord.drop (idx + 1) := by
      have := List.take_append_drop idx ord
      rw [← List.cons_getElem_drop_succ (h := hidx)] at this
      exact this.symm
    have hsplitZ : ordZ = (ord.take idx).filter (· ∈ Z) ++
        (ord[idx]'hidx :: ord.drop (idx + 1)).filter (· ∈ Z) := by
      dsimp only [ordZ]; conv_lhs => rw [hsplit]
      rw [List.filter_append]
    let pfx := (ord.take idx).filter (· ∈ Z)
    have hviZ : decide (ord[idx]'hidx ∈ Z) = true := by
      rw [hget_idx]; exact (List.mem_filter.mp (List.getElem_mem i.isLt)).2
    have hsplitZ' : ordZ = pfx ++ ord[idx]'hidx :: (ord.drop (idx + 1)).filter (· ∈ Z) := by
      rw [hsplitZ, List.filter_cons, hviZ]; simp [pfx]
    have hidx_eq : pfx.length = i.val := by
      have hpfx_lt : pfx.length < ordZ.length := by rw [hsplitZ']; simp
      have hget_pfx : ordZ[pfx.length]'hpfx_lt = ordZ[i] := by
        have h1 : (pfx ++ ord[idx]'hidx :: (ord.drop (idx + 1)).filter (· ∈ Z))[pfx.length]'(by simp) = ord[idx]'hidx := by
          rw [List.getElem_append_right (le_refl _)]; simp
        rw [← hget_idx]
        simpa only [hsplitZ'] using h1
      have hinj := (List.nodup_iff_injective_getElem.mp hndZ)
        (a₁ := ⟨pfx.length, hpfx_lt⟩) (a₂ := i) hget_pfx
      exact congrArg (Fin.val : Fin ordZ.length → ℕ) hinj
    have hxj_pfx : x ∈ pfx := by
      have hmem_take : ordZ[j]'(by omega) ∈ pfx := by
        have hj' : j < pfx.length := by omega
        have hget1 : (pfx ++ ord[idx]'hidx :: (ord.drop (idx + 1)).filter (· ∈ Z))[j]'(by simp; omega) = pfx[j]'hj' :=
          List.getElem_append_left hj'
        have hget2 : ordZ[j]'(by omega) = pfx[j]'hj' := by simpa only [hsplitZ'] using hget1
        rw [hget2]; exact List.getElem_mem hj'
      rw [← hget_j]; exact hmem_take
    exact hxnot (List.mem_filter.mp hxj_pfx).1
  have hsub_sets : (Z ∩ R) ∪ (ordZ.take i.val).toFinset ⊆ R ∪ (ord.take idx).toFinset := by
    intro x hx
    rw [mem_union, List.mem_toFinset] at hx ⊢
    rcases hx with hxZR | hxt
    · exact Or.inl (mem_inter.mp hxZR).2
    · exact Or.inr (htake_sub x hxt)
  have hle := card_le_card (filter_subset_filter (G.Adj (ordZ[i])) hsub_sets)
  rw [← hget_idx] at hle ⊢
  let idxF : Fin ord.length := ⟨idx, hidx⟩
  have hdeg_idx := hdeg idxF
  have hEqc : ((R ∪ (ord.take idx).toFinset).filter (G.Adj (ord[idx]'hidx))).card =
      ((R ∪ (ord.take idxF.val).toFinset).filter (G.Adj ord[idxF])).card := rfl
  exact (hle.trans_eq hEqc).trans hdeg_idx

/-- Tighter edge count when `R.card ≤ 4` and `4 ≤ S.card`: count the first 4 vertices as a clique
    (at most 6 edges), giving `edgeCountIn G S ≤ 6 + d * (S.card - 4)`. -/
lemma IsDegDeletion.edgeCountIn_le_of_card_le_four [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {S R : Finset V} {d : ℕ}
    (hdel : IsDegDeletion G S R d) (hR4 : R.card ≤ 4) (hS4 : 4 ≤ S.card) :
    edgeCountIn G S ≤ 6 + d * (S.card - 4) := by
  obtain ⟨hRsub, ord, hnd, hmem, hdeg⟩ := hdel
  have hord_len : ord.length = S.card - R.card := by
    have hto : ord.toFinset = S \ R := by ext x; simp [hmem]
    have hadd := card_sdiff_add_card_eq_card hRsub
    rw [← List.toFinset_card_of_nodup hnd, hto]; omega
  let k0 := 4 - R.card
  have hk0_le : k0 ≤ ord.length := by omega
  let R4 := R ∪ (ord.take k0).toFinset
  have hR4_card : R4.card = 4 := by
    have hdisj : Disjoint R (ord.take k0).toFinset := by
      rw [Finset.disjoint_left]
      intro x hxR hxT
      exact (mem_sdiff.mp ((hmem x).mp (List.mem_of_mem_take (List.mem_toFinset.mp hxT)))).2 hxR
    rw [card_union_of_disjoint hdisj, List.toFinset_card_of_nodup (hnd.sublist (List.take_sublist k0 ord)),
      List.length_take]
    omega
  have hR4_edges : edgeCountIn G R4 ≤ 6 := by
    have h2 := edgeCountIn_le_choose_two G R4
    rw [hR4_card] at h2; omega
  -- Now prove `IsDegDeletion G S R4 d` using `ord.drop k0`!
  have hR4_sub : R4 ⊆ S := by
    intro x hx; rw [mem_union, List.mem_toFinset] at hx
    rcases hx with h | h; exact hRsub h; exact (mem_sdiff.mp ((hmem x).mp (List.mem_of_mem_take h))).1
  have hdel4 : IsDegDeletion G S R4 d := by
    refine ⟨hR4_sub, ord.drop k0, hnd.sublist (List.drop_sublist k0 ord), ?_, ?_⟩
    · intro v
      have hsplit := List.take_append_drop k0 ord
      constructor
      · intro hv
        have hvord : v ∈ ord := List.mem_of_mem_drop hv
        have hvS := (mem_sdiff.mp ((hmem v).mp hvord)).1
        have hvR := (mem_sdiff.mp ((hmem v).mp hvord)).2
        refine mem_sdiff.mpr ⟨hvS, ?_⟩
        rw [mem_union, List.mem_toFinset]; push Not
        refine ⟨hvR, fun htake => ?_⟩
        have hnd_split : (ord.take k0 ++ ord.drop k0).Nodup := by rwa [hsplit]
        exact (List.nodup_append.mp hnd_split).2.2 v htake v hv rfl
      · intro hv
        obtain ⟨hvS, hvNR4⟩ := mem_sdiff.mp hv
        rw [mem_union, List.mem_toFinset] at hvNR4; push Not at hvNR4
        have hvord : v ∈ ord := (hmem v).mpr (mem_sdiff.mpr ⟨hvS, hvNR4.1⟩)
        rw [← hsplit, List.mem_append] at hvord
        exact hvord.resolve_left hvNR4.2
    · intro i
      have hi_lt : k0 + i.val < ord.length := by
        have h1 : i.val < (ord.drop k0).length := i.isLt
        have h2 : (ord.drop k0).length = ord.length - k0 := List.length_drop
        omega
      have hget : (ord.drop k0)[i] = ord[k0 + i.val]'hi_lt := List.getElem_drop
      have hun : R4 ∪ ((ord.drop k0).take i.val).toFinset = R ∪ (ord.take (k0 + i.val)).toFinset := by
        dsimp only [R4]
        rw [union_assoc, ← List.toFinset_append, ← List.take_add]
      rw [hget, hun]
      exact hdeg ⟨k0 + i.val, hi_lt⟩
  have hle := hdel4.edgeCountIn_le
  rw [hR4_card] at hle
  omega


/-- A clique on `R` (`2 ≤ R.card`) has a Hamiltonian path between any two distinct vertices. -/
lemma clique_ham_path [DecidableEq V] {G : SimpleGraph V} {R : Finset V}
    (hclique : ∀ u ∈ R, ∀ v ∈ R, u ≠ v → G.Adj u v)
    {u v : V} (hu : u ∈ R) (hv : v ∈ R) (huv : u ≠ v) :
    ∃ L : List V, IsSimplePath G L ∧ (∀ x ∈ L, x ∈ R) ∧ L.length = R.card ∧
      ∃ h : L ≠ [], L.head h = u ∧ L.getLast h = v := by
  let M := (R.erase u).erase v
  let L := u :: M.toList ++ [v]
  have huM : u ∉ M.toList := by simp [M]
  have hvM : v ∉ M.toList := by simp [M]
  have hnd : L.Nodup := by
    simp only [L, List.cons_append]
    rw [List.nodup_cons]
    refine ⟨by simp [huM, huv], ?_⟩
    rw [List.nodup_append]
    exact ⟨Finset.nodup_toList M, List.nodup_singleton v, fun x hx y hy heq => by
      rw [List.mem_singleton.mp hy] at heq; exact hvM (heq ▸ hx)⟩
  have hmem : ∀ x ∈ L, x ∈ R := by
    intro x hx; simp only [L, List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil,
      or_false, Finset.mem_toList] at hx
    rcases hx with rfl | hxM | rfl
    · exact hu
    · exact mem_of_mem_erase (mem_of_mem_erase hxM)
    · exact hv
  have hch : L.IsChain G.Adj := by
    rw [List.isChain_iff_getElem]
    intro i hi
    have hne : L[i]'(by omega) ≠ L[i + 1]'hi := fun h => by
      have hinj := (List.nodup_iff_injective_getElem.mp hnd)
        (a₁ := ⟨i, by omega⟩) (a₂ := ⟨i + 1, hi⟩) h
      have := congrArg (Fin.val : Fin L.length → ℕ) hinj; dsimp only at this; omega
    exact hclique _ (hmem _ (List.getElem_mem _)) _ (hmem _ (List.getElem_mem _)) hne
  have hlen : L.length = R.card := by
    have hMcard : M.card = R.card - 2 := by
      dsimp only [M]
      rw [card_erase_of_mem (mem_erase.mpr ⟨huv.symm, hv⟩), card_erase_of_mem hu]; omega
    have hR2 : 2 ≤ R.card := by
      have : ({u, v} : Finset V) ⊆ R := by intro x hx; rcases mem_insert.mp hx with rfl | h; exact hu; rw [mem_singleton.mp h]; exact hv
      have := card_le_card this; rw [card_pair huv] at this; exact this
    simp only [L, List.cons_append, List.length_cons, List.length_append, List.length_nil,
      Finset.length_toList, hMcard]; omega
  refine ⟨L, ⟨hnd, hch⟩, hmem, hlen, List.cons_ne_nil _ _, rfl, ?_⟩
  simp only [L, List.cons_append]
  rw [List.getLast_cons (by simp), List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)]
  rfl

/-- Tighter edge count when `R.card ≤ 5` and `5 ≤ S.card`: count the first 5 vertices as a clique
    (at most 10 edges), giving `edgeCountIn G S ≤ 10 + d * (S.card - 5)`. -/
lemma IsDegDeletion.edgeCountIn_le_of_card_le_five [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {S R : Finset V} {d : ℕ}
    (hdel : IsDegDeletion G S R d) (hR5 : R.card ≤ 5) (hS5 : 5 ≤ S.card) :
    edgeCountIn G S ≤ 10 + d * (S.card - 5) := by
  obtain ⟨hRsub, ord, hnd, hmem, hdeg⟩ := hdel
  have hord_len : ord.length = S.card - R.card := by
    have hto : ord.toFinset = S \ R := by ext x; simp [hmem]
    have hadd := card_sdiff_add_card_eq_card hRsub
    rw [← List.toFinset_card_of_nodup hnd, hto]; omega
  let k0 := 5 - R.card
  have hk0_le : k0 ≤ ord.length := by omega
  let R5 := R ∪ (ord.take k0).toFinset
  have hR5_card : R5.card = 5 := by
    have hdisj : Disjoint R (ord.take k0).toFinset := by
      rw [Finset.disjoint_left]
      intro x hxR hxT
      exact (mem_sdiff.mp ((hmem x).mp (List.mem_of_mem_take (List.mem_toFinset.mp hxT)))).2 hxR
    rw [card_union_of_disjoint hdisj, List.toFinset_card_of_nodup (hnd.sublist (List.take_sublist k0 ord)),
      List.length_take]
    omega
  have hR5_edges : edgeCountIn G R5 ≤ 10 := by
    have h2 := edgeCountIn_le_choose_two G R5
    rw [hR5_card] at h2; omega
  have hR5_sub : R5 ⊆ S := by
    intro x hx; rw [mem_union, List.mem_toFinset] at hx
    rcases hx with h | h; exact hRsub h; exact (mem_sdiff.mp ((hmem x).mp (List.mem_of_mem_take h))).1
  have hdel5 : IsDegDeletion G S R5 d := by
    refine ⟨hR5_sub, ord.drop k0, hnd.sublist (List.drop_sublist k0 ord), ?_, ?_⟩
    · intro v
      have hsplit := List.take_append_drop k0 ord
      constructor
      · intro hv
        have hvord : v ∈ ord := List.mem_of_mem_drop hv
        have hvS := (mem_sdiff.mp ((hmem v).mp hvord)).1
        have hvR := (mem_sdiff.mp ((hmem v).mp hvord)).2
        refine mem_sdiff.mpr ⟨hvS, ?_⟩
        rw [mem_union, List.mem_toFinset]; push Not
        refine ⟨hvR, fun htake => ?_⟩
        have hnd_split : (ord.take k0 ++ ord.drop k0).Nodup := by rwa [hsplit]
        exact (List.nodup_append.mp hnd_split).2.2 v htake v hv rfl
      · intro hv
        obtain ⟨hvS, hvNR5⟩ := mem_sdiff.mp hv
        rw [mem_union, List.mem_toFinset] at hvNR5; push Not at hvNR5
        have hvord : v ∈ ord := (hmem v).mpr (mem_sdiff.mpr ⟨hvS, hvNR5.1⟩)
        rw [← hsplit, List.mem_append] at hvord
        exact hvord.resolve_left hvNR5.2
    · intro i
      have hi_lt : k0 + i.val < ord.length := by
        have h1 : i.val < (ord.drop k0).length := i.isLt
        have h2 : (ord.drop k0).length = ord.length - k0 := List.length_drop
        omega
      have hget : (ord.drop k0)[i] = ord[k0 + i.val]'hi_lt := List.getElem_drop
      have hun : R5 ∪ ((ord.drop k0).take i.val).toFinset = R ∪ (ord.take (k0 + i.val)).toFinset := by
        dsimp only [R5]
        rw [union_assoc, ← List.toFinset_append, ← List.take_add]
      rw [hget, hun]
      exact hdeg ⟨k0 + i.val, hi_lt⟩
  have hle := hdel5.edgeCountIn_le
  rw [hR5_card] at hle
  omega

/-- If `IsDegDeletion G S R 5` with `R.card ≤ 7`, then EVERY subset `Z ⊆ S` of size `z ≥ 5`
    induces at most `5 * z - 15 + (if R.Nonempty then 1 else 0)` edges. -/
lemma IsDegDeletion.subset_edge_bound_deg5 [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S R Z : Finset V} (hdel : IsDegDeletion G S R 5) (hR7 : R.card ≤ 7)
    (hZS : Z ⊆ S) (hZ5 : 5 ≤ Z.card) :
    edgeCountIn G Z ≤ 5 * Z.card - 15 + (if R.Nonempty then 1 else 0) := by
  have hres := hdel.restrict hZS
  have hZR_le : (Z ∩ R).card ≤ 7 := (card_le_card inter_subset_right).trans hR7
  have hZR_leZ : (Z ∩ R).card ≤ Z.card := card_le_card inter_subset_left
  by_cases h5 : (Z ∩ R).card ≤ 5
  · have := hres.edgeCountIn_le_of_card_le_five h5 hZ5; omega
  · have h67 : (Z ∩ R).card = 6 ∨ (Z ∩ R).card = 7 := by omega
    have hle := hres.edgeCountIn_le
    have hch := edgeCountIn_le_choose_two G (Z ∩ R)
    rcases h67 with h6 | h7
    · rw [h6] at hle hch hZR_leZ; omega
    · have hRne : R.Nonempty := by
        obtain ⟨u, hu⟩ := card_pos.mp (by omega : 0 < (Z ∩ R).card)
        exact ⟨u, (mem_inter.mp hu).2⟩
      rw [ite_eq_left hRne]
      rw [h7] at hle hch hZR_leZ; omega

/-- **Section 1.5.1 Degree-5 Deletion Remainder:** For a saturated 2-connected circumference-`≤ 11`
    graph `G` on `S` (`12 ≤ S.card`), the degree-`≤ 5` deletion remainder `R` is either empty or
    a clique of size `7, 8, 9`, or `10`; when `R` is nonempty, `IsDegDeletion G S R (12 - R.card)`
    holds; and `edgeCountIn G S` satisfies `h_2 = 2s + 25`, `h_3 = 3s + 9`, `h_4 = 4s - 4`,
    `h_5 = 5s - 14`, or `5s - 15`. -/
theorem deg5_deletion_remainder [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S R : Finset V} (hS12 : 12 ≤ S.card)
    (h2c : IsTwoConnectedOn G S) (hshort : ∀ L, 12 ≤ L → ¬ HasCycleIn G S L)
    (hsat : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → ¬ G.Adj u v → ∃ len, 11 ≤ len ∧ HasPathIn G S len u v)
    (hdel : IsDegDeletion G S R 5) (hRmin : ∀ x ∈ R, 5 < degIn G R x) :
    (R = ∅ ∨ ((∀ u ∈ R, ∀ v ∈ R, u ≠ v → G.Adj u v) ∧
      (R.card = 7 ∨ R.card = 8 ∨ R.card = 9 ∨ R.card = 10))) ∧
    (R.Nonempty → IsDegDeletion G S R (12 - R.card)) ∧
    (R = ∅ → edgeCountIn G S ≤ 5 * S.card - 15) ∧
    (R.card = 7 → edgeCountIn G S ≤ 5 * S.card - 14) ∧
    (R.card = 8 → edgeCountIn G S ≤ 4 * S.card - 4) ∧
    (R.card = 9 → edgeCountIn G S ≤ 3 * S.card + 9) ∧
    (R.card = 10 → edgeCountIn G S ≤ 2 * S.card + 25) := by
  have hclique : ∀ u ∈ R, ∀ v ∈ R, u ≠ v → G.Adj u v := by
    by_contra hnot
    push Not at hnot
    obtain ⟨u0, hu0, v0, hv0, huv0, hnadj0⟩ := hnot
    let Lens := (Finset.Icc 1 S.card).filter fun m =>
      ∃ L : List V, IsSimplePath G L ∧ (∀ x ∈ L, x ∈ S) ∧ L.length = m ∧
        ∃ h : L ≠ [], L.head h ∈ R ∧ L.getLast h ∈ R ∧ ¬ G.Adj (L.head h) (L.getLast h)
    have hLne : Lens.Nonempty := by
      obtain ⟨len, hlen11, hp⟩ := hsat u0 (hdel.1 hu0) v0 (hdel.1 hv0) huv0 hnadj0
      obtain ⟨L, hsp, hmem, hlen, hne, hhd, hlast⟩ := hp.to_isSimplePath
      have hLcard : L.length ≤ S.card := by
        rw [← List.toFinset_card_of_nodup hsp.1]
        exact card_le_card fun x hx => hmem x (List.mem_toFinset.mp hx)
      exact ⟨L.length, mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, hLcard⟩, L, hsp, hmem, rfl, hne,
        hhd ▸ hu0, hlast ▸ hv0, hhd ▸ hlast ▸ hnadj0⟩⟩
    let m := Lens.max' hLne
    have hm_mem := max'_mem Lens hLne
    obtain ⟨L, hsp, hmem, hlen, hne, hhdR, hlastR, hnadj⟩ := (mem_filter.mp hm_mem).2
    have hm12 : 12 ≤ m := by
      obtain ⟨len, hlen11, hp⟩ := hsat u0 (hdel.1 hu0) v0 (hdel.1 hv0) huv0 hnadj0
      obtain ⟨L0, hsp0, hmem0, hlen0, hne0, hhd0, hlast0⟩ := hp.to_isSimplePath
      have hL0card : L0.length ≤ S.card := by
        rw [← List.toFinset_card_of_nodup hsp0.1]
        exact card_le_card fun x hx => hmem0 x (List.mem_toFinset.mp hx)
      have h0mem : L0.length ∈ Lens := mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, hL0card⟩,
        L0, hsp0, hmem0, rfl, hne0, hhd0 ▸ hu0, hlast0 ▸ hv0, hhd0 ▸ hlast0 ▸ hnadj0⟩
      have := le_max' Lens L0.length h0mem; omega
    have hhead_sub : R.filter (G.Adj (L.head hne)) ⊆ L.toFinset.filter (G.Adj (L.head hne)) := by
      intro x hx
      obtain ⟨hxR, hadj⟩ := mem_filter.mp hx
      refine mem_filter.mpr ⟨List.mem_toFinset.mpr ?_, hadj⟩
      by_contra hxL
      let L' := x :: L
      have hsp' : IsSimplePath G L' :=
        ⟨List.nodup_cons.mpr ⟨hxL, hsp.1⟩, by
          cases L with
          | nil => exact (hne rfl).elim
          | cons a t => exact List.isChain_cons_cons.mpr ⟨hadj.symm, hsp.2⟩⟩
      have hmem' : ∀ y ∈ L', y ∈ S := fun y hy => by
        rcases List.mem_cons.mp hy with rfl | hyL; exact hdel.1 hxR; exact hmem y hyL
      by_cases hclose : G.Adj x (L.getLast hne)
      · have hp' := hsp'.to_hasPathIn hmem' (List.cons_ne_nil x L)
        have hlast' : L'.getLast (List.cons_ne_nil x L) = L.getLast hne := List.getLast_cons hne
        have hhd' : L'.head (List.cons_ne_nil x L) = x := rfl
        rw [hhd', hlast'] at hp'
        have hcyc := hp'.to_cycleIn (L := L'.length) (by simp [L']; omega) hclose.symm
        exact hshort L'.length (by simp [L']; omega) hcyc
      · have hL'card : L'.length ≤ S.card := by
          rw [← List.toFinset_card_of_nodup hsp'.1]
          exact card_le_card fun y hy => hmem' y (List.mem_toFinset.mp hy)
        have hmem_L' : L'.length ∈ Lens := mem_filter.mpr ⟨mem_Icc.mpr ⟨by simp [L'], hL'card⟩,
          L', hsp', hmem', rfl, List.cons_ne_nil x L, hxR,
          by simpa [L', List.getLast_cons hne] using hlastR,
          by simpa [L', List.getLast_cons hne] using hclose⟩
        have := le_max' Lens L'.length hmem_L'
        simp [L'] at this; omega
    have hlast_sub : R.filter (G.Adj (L.getLast hne)) ⊆ L.toFinset.filter (G.Adj (L.getLast hne)) := by
      intro x hx
      obtain ⟨hxR, hadj⟩ := mem_filter.mp hx
      refine mem_filter.mpr ⟨List.mem_toFinset.mpr ?_, hadj⟩
      by_contra hxL
      let L' := L ++ [x]
      have hsp' : IsSimplePath G L' := by
        refine ⟨by rw [List.nodup_append]; exact ⟨hsp.1, List.nodup_singleton x, fun a ha b hb heq => by rw [List.mem_singleton.mp hb] at heq; exact hxL (heq ▸ ha)⟩, ?_⟩
        rw [List.isChain_append]
        refine ⟨hsp.2, List.isChain_singleton x, fun a ha b hb => ?_⟩
        rw [List.getLast?_eq_some_getLast hne, Option.mem_def, Option.some.injEq] at ha
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb
        rw [← ha, ← hb]; exact hadj
      have hmem' : ∀ y ∈ L', y ∈ S := fun y hy => by
        rcases List.mem_append.mp hy with hyL | hyx
        · exact hmem y hyL
        · rw [List.mem_singleton.mp hyx]; exact hdel.1 hxR
      have hne' : L' ≠ [] := by simp [L']
      have hhd' : L'.head hne' = L.head hne := List.head_append_of_ne_nil hne
      have hlast' : L'.getLast hne' = x := by simp [L']
      by_cases hclose : G.Adj (L.head hne) x
      · have hp' := hsp'.to_hasPathIn hmem' hne'
        rw [hhd', hlast'] at hp'
        exact hshort L'.length (by simp [L']; omega) (hp'.to_cycleIn (L := L'.length) (by simp [L']; omega) hclose.symm)
      · have hL'card : L'.length ≤ S.card := by
          rw [← List.toFinset_card_of_nodup hsp'.1]
          exact card_le_card fun y hy => hmem' y (List.mem_toFinset.mp hy)
        have hmem_L' : L'.length ∈ Lens := mem_filter.mpr ⟨mem_Icc.mpr ⟨by simp [L'], hL'card⟩,
          L', hsp', hmem', rfl, hne', hhd' ▸ hhdR, hlast' ▸ hxR, hhd' ▸ hlast' ▸ hclose⟩
        have := le_max' Lens L'.length hmem_L'
        simp [L'] at this; omega
    let f : Fin m → V := fun i => L[i.val]'(by omega)
    have hfinj : Function.Injective f := fun i j heq => by
      have := (List.nodup_iff_injective_getElem.mp hsp.1)
        (a₁ := ⟨i.val, by omega⟩) (a₂ := ⟨j.val, by omega⟩) heq
      exact Fin.ext (congrArg (Fin.val : Fin L.length → ℕ) this)
    have hf_img : univ.image f = L.toFinset := by
      ext x; simp only [mem_image, mem_univ, true_and, List.mem_toFinset]
      constructor
      · rintro ⟨i, rfl⟩; exact List.getElem_mem _
      · intro hx; obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx; exact ⟨⟨k, by omega⟩, rfl⟩
    have hf0 : f ⟨0, by omega⟩ = L.head hne := (List.head_eq_getElem hne).symm
    have hflast : f ⟨m - 1, by omega⟩ = L.getLast hne := by
      rw [List.getLast_eq_getElem]; dsimp only [f]; congr 1; omega
    obtain ⟨Lc, hLc_ge, hcyc⟩ := path_cycle_bound h2c (by omega) hfinj
      (fun i => hmem _ (List.getElem_mem _))
      (fun i => List.isChain_iff_getElem.mp hsp.2 i.val (by omega))
    rw [hf_img, hf0, hflast] at hLc_ge
    have hdeg1 : 6 ≤ degIn G L.toFinset (L.head hne) :=
      (hRmin _ hhdR).trans_le (card_le_card hhead_sub)
    have hdeg2 : 6 ≤ degIn G L.toFinset (L.getLast hne) :=
      (hRmin _ hlastR).trans_le (card_le_card hlast_sub)
    exact hshort Lc (by omega) hcyc
  have hRsize : R = ∅ ∨ R.card = 7 ∨ R.card = 8 ∨ R.card = 9 ∨ R.card = 10 := by
    by_cases hR0 : R = ∅
    · exact Or.inl hR0
    · right
      obtain ⟨x0, hx0⟩ := nonempty_iff_ne_empty.mpr hR0
      have hR7 : 7 ≤ R.card := by
        have h1 := hRmin x0 hx0
        have h2 := degIn_le_card_sub_one G R hx0
        omega
      have hR_lt12 : R.card < 12 := by
        by_contra h12; push Not at h12
        obtain ⟨R12, hR12sub, hR12card⟩ := exists_subset_card_eq h12
        let e : Fin 12 ≃ R12 := (R12.equivFinOfCardEq hR12card).symm
        refine hshort 12 (le_refl _) ⟨fun i => (e i).1, Subtype.val_injective.comp e.injective,
          fun i => hdel.1 (hR12sub (e i).2), fun i => hclique _ (hR12sub (e i).2) _ (hR12sub (e _).2) fun h => ?_⟩
        have hv := congrArg Fin.val (e.injective (Subtype.ext h)); dsimp only at hv
        have := i.isLt; by_cases c : i.val + 1 < 12
        · rw [Nat.mod_eq_of_lt c] at hv; omega
        · rw [show i.val + 1 = 12 by omega, Nat.mod_self] at hv; omega
      have hR_ne11 : R.card ≠ 11 := by
        intro h11
        have hsdiff_ne : (S \ R).Nonempty := by
          have hadd := card_sdiff_add_card_eq_card hdel.1
          rw [← card_pos]; omega
        obtain ⟨w, hw⟩ := hsdiff_ne
        let J := compIn G (S \ R) w
        have hJ : J ∈ componentsIn G (S \ R) := mem_image.mpr ⟨w, hw, rfl⟩
        obtain ⟨u, huR, v, hvR, huv, ⟨x, hxJ, hux⟩, ⟨y, hyJ, hvy⟩⟩ :=
          comp_has_two_ports h2c hdel.1 (by omega) hJ
        obtain ⟨P_J, hPJsp, hPJmem, hPJne, hPJhd, hPJlast⟩ := componentsIn_connected hJ x hxJ y hyJ
        let ear := u :: P_J ++ [v]
        have huPJ : u ∉ P_J := fun h => (mem_sdiff.mp (componentsIn_subset hJ (hPJmem u h))).2 huR
        have hvPJ : v ∉ P_J := fun h => (mem_sdiff.mp (componentsIn_subset hJ (hPJmem v h))).2 hvR
        have hear_sp : IsSimplePath G ear := by
          simp only [ear, List.cons_append]
          refine ⟨?_, ?_⟩
          · rw [List.nodup_cons]
            refine ⟨by simp [huPJ, huv], ?_⟩
            rw [List.nodup_append]
            exact ⟨hPJsp.1, List.nodup_singleton v, fun a ha b hb heq => by
              rw [List.mem_singleton.mp hb] at heq; exact hvPJ (heq ▸ ha)⟩
          · have h1 : (P_J ++ [v]).IsChain G.Adj := by
              rw [List.isChain_append]
              refine ⟨hPJsp.2, List.isChain_singleton v, fun a ha b hb => ?_⟩
              rw [List.getLast?_eq_some_getLast hPJne, Option.mem_def, Option.some.injEq] at ha
              simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb
              rw [← ha, hPJlast, ← hb]; exact hvy.symm
            cases P_J with
            | nil => exact (hPJne rfl).elim
            | cons a t =>
              simp only [List.cons_append] at h1 ⊢
              simp only [List.head_cons] at hPJhd
              exact List.isChain_cons_cons.mpr ⟨hPJhd.symm ▸ hux, h1⟩
        have hear_ne : ear ≠ [] := List.cons_ne_nil _ _
        have hear_len : 3 ≤ ear.length := by
          have : 1 ≤ P_J.length := List.length_pos_iff_ne_nil.mpr hPJne
          simp only [ear, List.cons_append, List.length_cons, List.length_append, List.length_nil]; omega
        obtain ⟨H_R, hHRsp, hHRmem, hHRlen, hHRne, hHRhd, hHRlast⟩ := clique_ham_path hclique huR hvR huv
        have hcyc := HasCycleIn.of_two_simplePaths hHRsp hear_sp
          (fun z hz => hdel.1 (hHRmem z hz))
          (fun z hz => by
            simp only [ear, List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hz
            rcases hz with rfl | hz | rfl
            · exact hdel.1 huR
            · exact (mem_sdiff.mp (componentsIn_subset hJ (hPJmem z hz))).1
            · exact hdel.1 hvR)
          (by omega) (by omega) hHRne hear_ne
          (by simpa [ear] using hHRhd)
          (by simp only [ear, List.cons_append, List.getLast_cons (by simp : P_J ++ [v] ≠ []),
            List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)]; exact hHRlast)
          (fun i j hj0 hjl heq => by
            have hj_in_PJ : ear[j] ∈ P_J := by
              have hj' : j.val - 1 < P_J.length := by
                simp only [ear, List.cons_append, List.length_cons, List.length_append, List.length_nil] at hjl; omega
              have hget : ear[j] = P_J[j.val - 1]'hj' := by
                have h2 : (u :: (P_J ++ [v]))[j.val]'j.isLt = (P_J ++ [v])[j.val - 1]'(by simp; omega) := by
                  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j.val ≠ 0)
                  simp only [hk, List.getElem_cons_succ, Nat.succ_sub_one]
                rw [List.getElem_append_left hj'] at h2; exact h2
              rw [hget]; exact List.getElem_mem hj'
            exact (mem_sdiff.mp (componentsIn_subset hJ (hPJmem _ hj_in_PJ))).2
              (heq ▸ hHRmem _ (List.getElem_mem i.isLt)))
        exact hshort ((H_R.length - 1) + (ear.length - 1)) (by omega) hcyc
      omega
  have hdel_tight : R.Nonempty → IsDegDeletion G S R (12 - R.card) := by
    intro hRne
    have hR78910 : R.card = 7 ∨ R.card = 8 ∨ R.card = 9 ∨ R.card = 10 :=
      hRsize.resolve_left (nonempty_iff_ne_empty.mp hRne)
    let a := 12 - R.card
    obtain ⟨R', hdel', hR'min⟩ := exists_deg_deletion G S a
    have hRsubR' : R ⊆ R' := by
      obtain ⟨hR'sub, ord', hnd', hmem', hdeg'⟩ := hdel'
      by_contra hnot
      rw [Finset.not_subset] at hnot
      obtain ⟨u, huR, huNR'⟩ := hnot
      let Idxs := (univ : Finset (Fin ord'.length)).filter fun i => ord'[i] ∈ R
      have hIne : Idxs.Nonempty := by
        obtain ⟨i, hi, hget⟩ := List.getElem_of_mem ((hmem' u).mpr (mem_sdiff.mpr ⟨hdel.1 huR, huNR'⟩))
        exact ⟨⟨i, hi⟩, mem_filter.mpr ⟨mem_univ _, hget ▸ huR⟩⟩
      let imax := Idxs.max' hIne
      have himax_R : ord'[imax] ∈ R := (mem_filter.mp (max'_mem Idxs hIne)).2
      have hsub_nbrs : R.erase ord'[imax] ⊆ (R' ∪ (ord'.take imax.val).toFinset).filter (G.Adj ord'[imax]) := by
        intro v hv
        have hvne := (mem_erase.mp hv).1
        have hvR := mem_of_mem_erase hv
        refine mem_filter.mpr ⟨?_, hclique _ himax_R _ hvR hvne.symm⟩
        rw [mem_union, List.mem_toFinset]
        by_cases hvR' : v ∈ R'
        · exact Or.inl hvR'
        · right
          obtain ⟨j, hj, hget_j⟩ := List.getElem_of_mem ((hmem' v).mpr (mem_sdiff.mpr ⟨hdel.1 hvR, hvR'⟩))
          have hj_le : (⟨j, hj⟩ : Fin ord'.length) ≤ imax :=
            le_max' Idxs ⟨j, hj⟩ (mem_filter.mpr ⟨mem_univ _, hget_j ▸ hvR⟩)
          have hj_lt : j < imax.val := by
            have hne_idx : j ≠ imax.val := fun hEq => hvne (hget_j ▸ by congr 1)
            have : j ≤ imax.val := hj_le; omega
          have : ord'[j]'hj = (ord'.take imax.val)[j]'(by simp; omega) := by rw [List.getElem_take]
          rw [← hget_j, this]; exact List.getElem_mem _
      have hcongr1 : ((R' ∪ (ord'.take imax.val).toFinset).filter (G.Adj ord'[imax])).card =
          (@Finset.filter V (G.Adj ord'[imax]) (fun _ => Classical.propDecidable _)
            (R' ∪ (ord'.take imax.val).toFinset)).card := by congr 1; ext y; simp
      have hle := ((card_le_card hsub_nbrs).trans_eq hcongr1).trans (hdeg' imax)
      rw [card_erase_of_mem himax_R] at hle
      dsimp only [a] at hle; omega
    have hR'eqR : R' = R := by
      by_contra hne
      have hex : (R' \ R).Nonempty := by
        rw [Finset.sdiff_nonempty]; intro hsub; exact hne (Subset.antisymm hsub hRsubR')
      have hmiss : ∀ w ∈ R' \ R, ∃ u ∈ R, ¬ G.Adj u w := by
        intro w hw
        obtain ⟨_, ord, _, hmem, hdeg⟩ := hdel
        have hwSR : w ∈ S \ R := mem_sdiff.mpr ⟨hdel'.1 (mem_sdiff.mp hw).1, (mem_sdiff.mp hw).2⟩
        obtain ⟨i, hi, hget⟩ := List.getElem_of_mem ((hmem w).mpr hwSR)
        have hle5 : (R.filter (G.Adj w)).card ≤ 5 := by
          have hsub : R.filter (G.Adj w) ⊆ (R ∪ (ord.take i).toFinset).filter (G.Adj ord[i]) := by
            rw [hget]; exact filter_subset_filter _ subset_union_left
          let iF : Fin ord.length := ⟨i, hi⟩
          have hcongr2 : ((R ∪ (ord.take i).toFinset).filter (G.Adj (ord[i]'hi))).card =
              (@Finset.filter V (G.Adj ord[iF]) (fun _ => Classical.propDecidable _)
                (R ∪ (ord.take iF.val).toFinset)).card := by congr 1; ext y; simp [iF]
          exact ((card_le_card hsub).trans_eq hcongr2).trans (hdeg iF)
        have hlt : (R.filter (G.Adj w)).card < R.card := by omega
        obtain ⟨u, hu⟩ := Finset.sdiff_nonempty.mpr (show ¬ R ⊆ R.filter (G.Adj w) from
          fun h => by have := card_le_card h; omega)
        exact ⟨u, (mem_sdiff.mp hu).1, fun hadj => (mem_sdiff.mp hu).2 (mem_filter.mpr ⟨(mem_sdiff.mp hu).1, hadj.symm⟩)⟩
      let Lens := (Finset.Icc 1 S.card).filter fun m =>
        ∃ L : List V, IsSimplePath G L ∧ (∀ x ∈ L, x ∈ S) ∧ L.length = m ∧
          ∃ h : L ≠ [], L.head h ∈ R ∧ L.getLast h ∈ R' \ R ∧ ¬ G.Adj (L.head h) (L.getLast h)
      obtain ⟨w0, hw0⟩ := hex
      obtain ⟨u0, hu0, hnadj0⟩ := hmiss w0 hw0
      have huv0 : u0 ≠ w0 := fun h => (mem_sdiff.mp hw0).2 (h ▸ hu0)
      have hLne : Lens.Nonempty := by
        obtain ⟨len, hlen11, hp⟩ := hsat u0 (hdel.1 hu0) w0 (hdel'.1 (mem_sdiff.mp hw0).1) huv0 hnadj0
        obtain ⟨L, hsp, hmem, hlen, hne, hhd, hlast⟩ := hp.to_isSimplePath
        have hLcard : L.length ≤ S.card := by
          rw [← List.toFinset_card_of_nodup hsp.1]
          exact card_le_card fun x hx => hmem x (List.mem_toFinset.mp hx)
        exact ⟨L.length, mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, hLcard⟩, L, hsp, hmem, rfl, hne,
          hhd ▸ hu0, hlast ▸ hw0, hhd ▸ hlast ▸ hnadj0⟩⟩
      let m := Lens.max' hLne
      obtain ⟨L, hsp, hmem, hlen, hne, hhdR, hlastR', hnadj⟩ := (mem_filter.mp (max'_mem Lens hLne)).2
      have hm12 : 12 ≤ m := by
        obtain ⟨len, hlen11, hp⟩ := hsat u0 (hdel.1 hu0) w0 (hdel'.1 (mem_sdiff.mp hw0).1) huv0 hnadj0
        obtain ⟨L0, hsp0, hmem0, hlen0, hne0, hhd0, hlast0⟩ := hp.to_isSimplePath
        have hL0card : L0.length ≤ S.card := by
          rw [← List.toFinset_card_of_nodup hsp0.1]
          exact card_le_card fun x hx => hmem0 x (List.mem_toFinset.mp hx)
        have := le_max' Lens L0.length (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, hL0card⟩,
          L0, hsp0, hmem0, rfl, hne0, hhd0 ▸ hu0, hlast0 ▸ hw0, hhd0 ▸ hlast0 ▸ hnadj0⟩)
        omega
      have hR_in_L : R ⊆ L.toFinset := by
        intro x hxR
        rw [List.mem_toFinset]
        by_cases hx_hd : x = L.head hne
        · exact hx_hd ▸ List.head_mem hne
        · by_contra hxL
          have hadj : G.Adj x (L.head hne) := hclique x hxR _ hhdR hx_hd
          let L' := x :: L
          have hsp' : IsSimplePath G L' :=
            ⟨List.nodup_cons.mpr ⟨hxL, hsp.1⟩, by
              cases L with
              | nil => exact (hne rfl).elim
              | cons c t => exact List.isChain_cons_cons.mpr ⟨hadj, hsp.2⟩⟩
          have hmem' : ∀ y ∈ L', y ∈ S := fun y hy => by
            rcases List.mem_cons.mp hy with rfl | hyL; exact hdel.1 hxR; exact hmem y hyL
          by_cases hclose : G.Adj x (L.getLast hne)
          · have hp' := hsp'.to_hasPathIn hmem' (List.cons_ne_nil x L)
            have hlast' : L'.getLast (List.cons_ne_nil x L) = L.getLast hne := List.getLast_cons hne
            rw [show L'.head (List.cons_ne_nil x L) = x from rfl, hlast'] at hp'
            exact hshort L'.length (by simp [L']; omega) (hp'.to_cycleIn (L := L'.length) (by simp [L']; omega) hclose.symm)
          · have hL'card : L'.length ≤ S.card := by
              rw [← List.toFinset_card_of_nodup hsp'.1]
              exact card_le_card fun y hy => hmem' y (List.mem_toFinset.mp hy)
            have := le_max' Lens L'.length (mem_filter.mpr ⟨mem_Icc.mpr ⟨by simp [L'], hL'card⟩,
              L', hsp', hmem', rfl, List.cons_ne_nil x L, hxR,
              by simpa [L', List.getLast_cons hne] using hlastR',
              by simpa [L', List.getLast_cons hne] using hclose⟩)
            simp [L'] at this; omega
      have hlast_sub : R'.filter (G.Adj (L.getLast hne)) ⊆ L.toFinset.filter (G.Adj (L.getLast hne)) := by
        intro y hy
        obtain ⟨hyR', hadj⟩ := mem_filter.mp hy
        refine mem_filter.mpr ⟨List.mem_toFinset.mpr ?_, hadj⟩
        by_contra hyL
        have hyNR : y ∉ R := fun h => hyL (List.mem_toFinset.mp (hR_in_L h))
        let L' := L ++ [y]
        have hsp' : IsSimplePath G L' := by
          refine ⟨by rw [List.nodup_append]; exact ⟨hsp.1, List.nodup_singleton y, fun a ha b hb heq => by rw [List.mem_singleton.mp hb] at heq; exact hyL (heq ▸ ha)⟩, ?_⟩
          rw [List.isChain_append]
          refine ⟨hsp.2, List.isChain_singleton y, fun a ha b hb => ?_⟩
          rw [List.getLast?_eq_some_getLast hne, Option.mem_def, Option.some.injEq] at ha
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb
          rw [← ha, ← hb]; exact hadj
        have hmem' : ∀ z ∈ L', z ∈ S := fun z hz => by
          rcases List.mem_append.mp hz with hzL | hzy
          · exact hmem z hzL
          · rw [List.mem_singleton.mp hzy]; exact hdel'.1 hyR'
        have hne' : L' ≠ [] := by simp [L']
        have hhd' : L'.head hne' = L.head hne := List.head_append_of_ne_nil hne
        have hlast' : L'.getLast hne' = y := by simp [L']
        by_cases hclose : G.Adj (L.head hne) y
        · have hp' := hsp'.to_hasPathIn hmem' hne'
          rw [hhd', hlast'] at hp'
          exact hshort L'.length (by simp [L']; omega) (hp'.to_cycleIn (L := L'.length) (by simp [L']; omega) hclose.symm)
        · have hL'card : L'.length ≤ S.card := by
            rw [← List.toFinset_card_of_nodup hsp'.1]
            exact card_le_card fun z hz => hmem' z (List.mem_toFinset.mp hz)
          have := le_max' Lens L'.length (mem_filter.mpr ⟨mem_Icc.mpr ⟨by simp [L'], hL'card⟩,
            L', hsp', hmem', rfl, hne', hhd' ▸ hhdR, hlast' ▸ mem_sdiff.mpr ⟨hyR', hyNR⟩, hhd' ▸ hlast' ▸ hclose⟩)
          simp [L'] at this; omega
      let f : Fin m → V := fun i => L[i.val]'(by omega)
      have hfinj : Function.Injective f := fun i j heq => by
        have := (List.nodup_iff_injective_getElem.mp hsp.1)
          (a₁ := ⟨i.val, by omega⟩) (a₂ := ⟨j.val, by omega⟩) heq
        exact Fin.ext (congrArg (Fin.val : Fin L.length → ℕ) this)
      have hf_img : univ.image f = L.toFinset := by
        ext x; simp only [mem_image, mem_univ, true_and, List.mem_toFinset]
        constructor
        · rintro ⟨i, rfl⟩; exact List.getElem_mem _
        · intro hx; obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx; exact ⟨⟨k, by omega⟩, rfl⟩
      have hf0 : f ⟨0, by omega⟩ = L.head hne := (List.head_eq_getElem hne).symm
      have hflast : f ⟨m - 1, by omega⟩ = L.getLast hne := by
        rw [List.getLast_eq_getElem]; dsimp only [f]; congr 1; omega
      obtain ⟨Lc, hLc_ge, hcyc⟩ := path_cycle_bound h2c (by omega) hfinj
        (fun i => hmem _ (List.getElem_mem _))
        (fun i => List.isChain_iff_getElem.mp hsp.2 i.val (by omega))
      rw [hf_img, hf0, hflast] at hLc_ge
      have hdeg1 : R.card - 1 ≤ degIn G L.toFinset (L.head hne) := by
        have hsub : R.erase (L.head hne) ⊆ L.toFinset.filter (G.Adj (L.head hne)) := fun x hx =>
          mem_filter.mpr ⟨hR_in_L (mem_of_mem_erase hx), hclique _ hhdR _ (mem_of_mem_erase hx) (mem_erase.mp hx).1.symm⟩
        have := card_le_card hsub; rw [card_erase_of_mem hhdR] at this; exact this
      have hdeg2 : a + 1 ≤ degIn G L.toFinset (L.getLast hne) :=
        (hR'min _ (mem_sdiff.mp hlastR').1).trans_le (card_le_card hlast_sub)
      dsimp only [a] at hdeg2
      exact hshort Lc (by omega) hcyc
    dsimp only [a] at hdel'
    rw [hR'eqR] at hdel'
    exact hdel'
  refine ⟨?_, hdel_tight, ?_, ?_, ?_, ?_, ?_⟩
  · rcases hRsize with rfl | h78910
    · exact Or.inl rfl
    · exact Or.inr ⟨hclique, h78910⟩
  · intro hR0
    have := hdel.edgeCountIn_le_of_card_le_five (by rw [hR0]; simp) (by omega)
    omega
  · intro h7
    have hle := hdel.edgeCountIn_le
    have hch := edgeCountIn_le_choose_two G R
    rw [h7] at hle hch; omega
  · intro h8
    have hdt := hdel_tight (card_pos.mp (by omega))
    have hle := hdt.edgeCountIn_le
    have hch := edgeCountIn_le_choose_two G R
    rw [h8] at hle hch; omega
  · intro h9
    have hdt := hdel_tight (card_pos.mp (by omega))
    have hle := hdt.edgeCountIn_le
    have hch := edgeCountIn_le_choose_two G R
    rw [h9] at hle hch; omega
  · intro h10
    have hdt := hdel_tight (card_pos.mp (by omega))
    have hle := hdt.edgeCountIn_le
    have hch := edgeCountIn_le_choose_two G R
    rw [h10] at hle hch; omega

/-- **Short-Block Edge Cap (`C_{12}`):** Every 2-connected graph `G` on `12 ≤ |S| ≤ 24` vertices
    with circumference at most 11 has at most `shortCap12 S.card = max (2 * s + 25) (5 * s - 14)` edges. -/
theorem short_block_edge_cap_12 {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} (hSlo : 12 ≤ S.card) (_hShi : S.card ≤ 24)
    (h2c : IsTwoConnectedOn G S) (hshort : ∀ L, 12 ≤ L → ¬ HasCycleIn G S L) :
    edgeCountIn G S ≤ shortCap12 S.card := by
  obtain ⟨G', hGG', h2c', hshort', hsat⟩ := short_saturate h2c hshort
  have hle_G : edgeCountIn G S ≤ edgeCountIn G' S := edgeCountIn_mono_graph hGG' S
  obtain ⟨R, hdel, hRmin⟩ := exists_deg_deletion G' S 5
  obtain ⟨hRcases, _, h0, h7, h8, h9, h10⟩ :=
    deg5_deletion_remainder hSlo h2c' hshort' hsat hdel hRmin
  unfold shortCap12
  rcases hRcases with rfl | ⟨_, h7' | h8' | h9' | h10'⟩
  · have := h0 rfl; omega
  · have := h7 h7'; omega
  · have := h8 h8'; omega
  · have := h9 h9'; omega
  · have := h10 h10'; omega

/-! ### Linear-Forest Clique Insertion & `K_8`-Twin Lemma (Section 1.5.2) -/

/-- A partition of clique `Q` into `≥ 2` pairwise vertex-disjoint simple paths in `S` whose
    endpoints lie in `Q`. -/
def IsCliqueChainPartition (G : SimpleGraph V) (S Q : Finset V) (chains : List (List V)) : Prop :=
  2 ≤ chains.length ∧
  (∀ c ∈ chains, IsSimplePath G c ∧ (∀ x ∈ c, x ∈ S) ∧
    ∃ h : c ≠ [], c.head h ∈ Q ∧ c.getLast h ∈ Q) ∧
  (∀ i j : Fin chains.length, i ≠ j → ∀ x ∈ chains[i], x ∉ chains[j]) ∧
  (∀ q ∈ Q, ∃ c ∈ chains, q ∈ c)

/-- The endpoint set `{head, getLast}` of a chain (empty if the list is empty). -/
def chainEnds [DecidableEq V] (c : List V) : Finset V :=
  if h : c ≠ [] then {c.head h, c.getLast h} else ∅

/-- Vertices of `Q` lying strictly inside some chain (neither head nor getLast of their chain). -/
def chainInternals [DecidableEq V] (Q : Finset V) (chains : List (List V)) : Finset V :=
  Q.filter fun q => ∀ c ∈ chains, q ∉ chainEnds c

/-- Initialize a `IsCliqueChainPartition` on clique `Q` (`2 ≤ Q.card`) as singleton chains. -/
lemma cliqueChainPartition_init [DecidableEq V] {G : SimpleGraph V} {S Q : Finset V}
    (hQS : Q ⊆ S) (hQ2 : 2 ≤ Q.card) :
    let chains := Q.toList.map (fun q => [q])
    IsCliqueChainPartition G S Q chains ∧
    chains.length = Q.card ∧
    chains.flatten.length = Q.card ∧
    chains.flatten.toFinset = Q := by
  intro chains
  have hlen : chains.length = Q.card := by simp [chains, Finset.length_toList]
  have hfl_eq : (Q.toList.map (fun q => [q])).flatten = Q.toList := by
    induction Q.toList with
    | nil => simp
    | cons a t ih => simp [ih]
  have hfl_len : chains.flatten.length = Q.card := by
    dsimp only [chains]; rw [hfl_eq, Finset.length_toList]
  have hfl_set : chains.flatten.toFinset = Q := by
    dsimp only [chains]; rw [hfl_eq]; ext x; simp
  refine ⟨⟨by omega, ?_, ?_, ?_⟩, hlen, hfl_len, hfl_set⟩
  · intro c hc
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hc
    have hqQ : q ∈ Q := Finset.mem_toList.mp hq
    exact ⟨⟨List.nodup_singleton q, List.isChain_singleton q⟩,
      fun x hx => by rw [List.mem_singleton.mp hx]; exact hQS hqQ,
      List.cons_ne_nil _ _, hqQ, hqQ⟩
  · intro i j hij x hxi hxj
    have hi : i.val < Q.toList.length := by simpa [chains] using i.isLt
    have hj : j.val < Q.toList.length := by simpa [chains] using j.isLt
    have hgi : chains[i] = [Q.toList[i.val]'hi] := by simp [chains]
    have hgj : chains[j] = [Q.toList[j.val]'hj] := by simp [chains]
    rw [hgi, List.mem_singleton] at hxi
    rw [hgj, List.mem_singleton] at hxj
    have hinj := (List.nodup_iff_injective_getElem.mp (Finset.nodup_toList Q))
      (a₁ := ⟨i.val, hi⟩) (a₂ := ⟨j.val, hj⟩) (hxi.symm.trans hxj)
    exact hij (Fin.ext (congrArg (Fin.val : Fin Q.toList.length → ℕ) hinj))
  · intro q hq
    exact ⟨[q], List.mem_map.mpr ⟨q, Finset.mem_toList.mpr hq, rfl⟩, List.mem_singleton_self q⟩

/-- Concatenate all chains of a `IsCliqueChainPartition` around the clique `Q` into a simple cycle
    of length `chains.flatten.length` whose vertex set equals `chains.flatten.toFinset`. -/
lemma cliqueChainPartition_to_cycle [DecidableEq V] {G : SimpleGraph V} {S Q : Finset V}
    (hclique : ∀ u ∈ Q, ∀ v ∈ Q, u ≠ v → G.Adj u v)
    {chains : List (List V)} (hcp : IsCliqueChainPartition G S Q chains)
    (h3 : 3 ≤ chains.flatten.length) :
    ∃ C : Fin chains.flatten.length → V,
      Function.Injective C ∧ (∀ i, C i ∈ S) ∧
      (∀ i : Fin chains.flatten.length,
        G.Adj (C i) (C ⟨(i.val + 1) % chains.flatten.length, Nat.mod_lt _ (by omega)⟩)) ∧
      Finset.univ.image C = chains.flatten.toFinset := by
  have hflat_props : ∀ cs : List (List V),
      ∀ hall : (∀ c ∈ cs, IsSimplePath G c ∧ (∀ x ∈ c, x ∈ S) ∧
        ∃ h : c ≠ [], c.head h ∈ Q ∧ c.getLast h ∈ Q),
      (∀ i j : Fin cs.length, i ≠ j → ∀ x ∈ cs[i], x ∉ cs[j]) →
      IsSimplePath G cs.flatten ∧
      (∀ x ∈ cs.flatten, x ∈ S) ∧
      ∀ hcs : cs ≠ [], ∃ hfl : cs.flatten ≠ [],
        cs.flatten.head hfl = (cs.head hcs).head (by
          obtain ⟨_, _, h, _, _⟩ := hall (cs.head hcs) (List.head_mem hcs); exact h) ∧
        cs.flatten.getLast hfl = (cs.getLast hcs).getLast (by
          obtain ⟨_, _, h, _, _⟩ := hall (cs.getLast hcs) (List.getLast_mem hcs); exact h) := by
    intro cs
    induction cs with
    | nil =>
      intro _ _
      exact ⟨⟨List.nodup_nil, List.isChain_nil⟩, by simp, fun h => (h rfl).elim⟩
    | cons a t ih =>
      intro hall hdisj
      obtain ⟨hasp, hamem, hane, _, halast⟩ := hall a List.mem_cons_self
      have ht_all : ∀ c ∈ t, IsSimplePath G c ∧ (∀ x ∈ c, x ∈ S) ∧
          ∃ h : c ≠ [], c.head h ∈ Q ∧ c.getLast h ∈ Q := fun c hc => hall c (List.mem_cons_of_mem a hc)
      have ht_disj : ∀ i j : Fin t.length, i ≠ j → ∀ x ∈ t[i], x ∉ t[j] := by
        intro i j hij x hxi hxj
        exact hdisj ⟨i.val + 1, by simp⟩ ⟨j.val + 1, by simp⟩
          (fun h => hij (Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega))) x hxi hxj
      obtain ⟨htsp, htmem, htends⟩ := ih ht_all ht_disj
      have ha_disj_t : ∀ x ∈ a, x ∉ t.flatten := by
        intro x hxa hxt
        obtain ⟨c, hct, hxc⟩ := List.mem_flatten.mp hxt
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hct
        exact hdisj ⟨0, by simp⟩ ⟨k + 1, by simp; omega⟩
          (fun h => by have := congrArg Fin.val h; dsimp only at this; omega) x hxa hxc
      have hsp_app : IsSimplePath G (a ++ t.flatten) := by
        refine ⟨by rw [List.nodup_append]; exact ⟨hasp.1, htsp.1, fun x hx y hy hxy => ha_disj_t x hx (hxy ▸ hy)⟩, ?_⟩
        rw [List.isChain_append]
        refine ⟨hasp.2, htsp.2, fun x hx y hy => ?_⟩
        cases ht_eq : t with
        | nil => simp [ht_eq] at hy
        | cons b t' =>
          have htne : t ≠ [] := by simp [ht_eq]
          obtain ⟨hfl_t, hhd_t, _⟩ := htends htne
          rw [List.getLast?_eq_some_getLast hane, Option.mem_def, Option.some.injEq] at hx
          rw [List.head?_eq_some_head hfl_t, Option.mem_def, Option.some.injEq] at hy
          rw [← hx, ← hy, hhd_t]
          obtain ⟨_, _, hbne, hbhd, _⟩ := ht_all (t.head htne) (List.head_mem htne)
          have hne_xy : a.getLast hane ≠ (t.head htne).head hbne := fun heq =>
            ha_disj_t (a.getLast hane) (List.getLast_mem hane)
              (heq ▸ List.mem_flatten.mpr ⟨t.head htne, List.head_mem htne, List.head_mem hbne⟩)
          exact hclique _ halast _ hbhd hne_xy
      refine ⟨by simpa using hsp_app, fun x hx => ?_, fun _ => ?_⟩
      · simp only [List.flatten_cons, List.mem_append] at hx
        rcases hx with h | h; exact hamem x h; exact htmem x h
      · have hfl_ne : (a :: t).flatten ≠ [] := by simp [hane]
        refine ⟨hfl_ne, ?_, ?_⟩
        · simp only [List.flatten_cons, List.head_cons]
          exact List.head_append_of_ne_nil hane
        · by_cases ht_nil : t = []
          · subst ht_nil; simp
          · obtain ⟨hfl_t, _, hlast_t⟩ := htends ht_nil
            simp only [List.flatten_cons]
            rw [List.getLast_append_of_ne_nil _ hfl_t, hlast_t]
            simp only [List.getLast_cons ht_nil]
  obtain ⟨h2len, hall, hdisj, _⟩ := hcp
  obtain ⟨hLsp, hLmem, hLends⟩ := hflat_props chains hall hdisj
  have hcs_ne : chains ≠ [] := by intro h; rw [h] at h2len; simp at h2len
  obtain ⟨hfl_ne, hfl_hd, hfl_last⟩ := hLends hcs_ne
  have h0_lt : 0 < chains.length := by omega
  have hlast_lt : chains.length - 1 < chains.length := by omega
  have h0_eq : chains.head hcs_ne = chains[0]'h0_lt := List.head_eq_getElem hcs_ne
  have hlast_eq : chains.getLast hcs_ne = chains[chains.length - 1]'hlast_lt := List.getLast_eq_getElem hcs_ne
  obtain ⟨_, _, h0ne, h0hdQ, _⟩ := hall (chains.head hcs_ne) (List.head_mem hcs_ne)
  obtain ⟨_, _, hlne, _, hllastQ⟩ := hall (chains.getLast hcs_ne) (List.getLast_mem hcs_ne)
  have hclose_ne : chains.flatten.getLast hfl_ne ≠ chains.flatten.head hfl_ne := by
    rw [hfl_last, hfl_hd]
    intro heq
    have hmem0 : (chains.head hcs_ne).head h0ne ∈ chains[0]'h0_lt := h0_eq ▸ List.head_mem h0ne
    have hmeml : (chains.getLast hcs_ne).getLast hlne ∈ chains[chains.length - 1]'hlast_lt :=
      hlast_eq ▸ List.getLast_mem hlne
    exact hdisj ⟨0, h0_lt⟩ ⟨chains.length - 1, hlast_lt⟩
      (fun h => by have := congrArg Fin.val h; dsimp only at this; omega) _ hmem0 (heq ▸ hmeml)
  have hclose_adj : G.Adj (chains.flatten.getLast hfl_ne) (chains.flatten.head hfl_ne) := by
    rw [hfl_last, hfl_hd]
    exact hclique _ hllastQ _ h0hdQ (by rw [← hfl_last, ← hfl_hd]; exact hclose_ne)
  let L := chains.flatten
  let C : Fin L.length → V := fun i => L[i.val]'i.isLt
  refine ⟨C, ?_, fun i => hLmem _ (List.getElem_mem i.isLt), ?_, ?_⟩
  · intro i j heq
    exact (List.nodup_iff_injective_getElem.mp hLsp.1) heq
  · intro i
    dsimp only [C]
    have hi := i.isLt
    have hLlen : L.length = chains.flatten.length := rfl
    by_cases hlt : i.val + 1 < L.length
    · have hmod : (i.val + 1) % L.length = i.val + 1 := Nat.mod_eq_of_lt hlt
      have hst := List.isChain_iff_getElem.mp hLsp.2 i.val hlt
      convert hst using 2
    · have hmod : (i.val + 1) % L.length = 0 := by rw [show i.val + 1 = L.length by omega, Nat.mod_self]
      have h1 : L[i.val]'hi = L.getLast hfl_ne := by rw [List.getLast_eq_getElem]; congr 1; omega
      have h2 : L[(i.val + 1) % L.length]'(Nat.mod_lt _ (by omega)) = L.head hfl_ne := by
        rw [List.head_eq_getElem]; congr 1
      rw [h1, h2]
      exact hclose_adj
  · ext x; simp only [mem_image, mem_univ, true_and, List.mem_toFinset, C, L]
    constructor
    · rintro ⟨i, rfl⟩; exact List.getElem_mem i.isLt
    · intro hx; obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx; exact ⟨⟨k, hk⟩, rfl⟩

/-- Merge two distinct chains `chains[i]` and `chains[j]` through a disjoint simple path `P`
    in `S` whose ends attach to endpoints `a` of `chains[i]` and `b` of `chains[j]`. -/
lemma cliqueChainPartition_merge [DecidableEq V] {G : SimpleGraph V} {S Q : Finset V}
    {chains : List (List V)} (hcp : IsCliqueChainPartition G S Q chains)
    (h3 : 3 ≤ chains.length)
    {i j : Fin chains.length} (hij : i ≠ j)
    {P : List V} (hPsp : IsSimplePath G P) (hPmem : ∀ x ∈ P, x ∈ S)
    (hPne : P ≠ []) (hPdisj : ∀ x ∈ P, x ∉ chains.flatten)
    {a b : V} (ha : a ∈ chainEnds chains[i]) (hb : b ∈ chainEnds chains[j])
    (haP : G.Adj a (P.head hPne)) (hbP : G.Adj (P.getLast hPne) b) :
    ∃ chains' : List (List V),
      IsCliqueChainPartition G S Q chains' ∧
      chains'.length = chains.length - 1 ∧
      chains'.flatten.length = chains.flatten.length + P.length ∧
      (∀ x, x ∈ chains'.flatten ↔ x ∈ chains.flatten ∨ x ∈ P) ∧
      (∀ q, (∃ c ∈ chains, q ∈ c ∧ 2 ≤ c.length) → ∃ c ∈ chains', q ∈ c ∧ 2 ≤ c.length) ∧
      (∃ c ∈ chains', a ∈ c ∧ b ∈ c ∧ 2 ≤ c.length) := by
  obtain ⟨_, hall, hdisj, hcov⟩ := hcp
  obtain ⟨hisp, himem, hine, hihdQ, hilastQ⟩ := hall chains[i] (List.getElem_mem i.isLt)
  obtain ⟨hjsp, hjmem, hjne, hjhdQ, hjlastQ⟩ := hall chains[j] (List.getElem_mem j.isLt)
  have ha_or : a = chains[i].head hine ∨ a = chains[i].getLast hine := by
    simp only [chainEnds, dite_eq_left hine, mem_insert, mem_singleton] at ha; exact ha
  have hb_or : b = chains[j].head hjne ∨ b = chains[j].getLast hjne := by
    simp only [chainEnds, dite_eq_left hjne, mem_insert, mem_singleton] at hb; exact hb
  let ci' : List V := if a = chains[i].getLast hine then chains[i] else chains[i].reverse
  let cj' : List V := if b = chains[j].head hjne then chains[j] else chains[j].reverse
  have hci'_sp : IsSimplePath G ci' := by
    dsimp only [ci']; split_ifs; exact hisp; exact hisp.reverse
  have hcj'_sp : IsSimplePath G cj' := by
    dsimp only [cj']; split_ifs; exact hjsp; exact hjsp.reverse
  have hci'_mem_iff : ∀ x, x ∈ ci' ↔ x ∈ chains[i] := fun x => by
    dsimp only [ci']; split_ifs; rfl; exact List.mem_reverse
  have hcj'_mem_iff : ∀ x, x ∈ cj' ↔ x ∈ chains[j] := fun x => by
    dsimp only [cj']; split_ifs; rfl; exact List.mem_reverse
  have hci'_len : ci'.length = chains[i].length := by
    dsimp only [ci']; split_ifs; rfl; exact List.length_reverse
  have hcj'_len : cj'.length = chains[j].length := by
    dsimp only [cj']; split_ifs; rfl; exact List.length_reverse
  have hci'_ne : ci' ≠ [] := by
    dsimp only [ci']; split_ifs; exact hine; exact List.reverse_ne_nil_iff.mpr hine
  have hcj'_ne : cj' ≠ [] := by
    dsimp only [cj']; split_ifs; exact hjne; exact List.reverse_ne_nil_iff.mpr hjne
  have hci'_last : ci'.getLast hci'_ne = a := by
    dsimp only [ci']; split_ifs with h
    · exact h.symm
    · rw [List.getLast_reverse]; exact (ha_or.resolve_right h).symm
  have hci'_hdQ : ci'.head hci'_ne ∈ Q := by
    dsimp only [ci']; split_ifs
    · exact hihdQ
    · rw [List.head_reverse]; exact hilastQ
  have hcj'_hd : cj'.head hcj'_ne = b := by
    dsimp only [cj']; split_ifs with h
    · exact h.symm
    · rw [List.head_reverse]; exact (hb_or.resolve_left h).symm
  have hcj'_lastQ : cj'.getLast hcj'_ne ∈ Q := by
    dsimp only [cj']; split_ifs
    · exact hjlastQ
    · rw [List.getLast_reverse]; exact hjhdQ
  let merged : List V := ci' ++ (P ++ cj')
  have hP_not_i : ∀ x ∈ P, x ∉ ci' := fun x hx hxi =>
    hPdisj x hx (List.mem_flatten.mpr ⟨chains[i], List.getElem_mem i.isLt, (hci'_mem_iff x).mp hxi⟩)
  have hP_not_j : ∀ x ∈ P, x ∉ cj' := fun x hx hxj =>
    hPdisj x hx (List.mem_flatten.mpr ⟨chains[j], List.getElem_mem j.isLt, (hcj'_mem_iff x).mp hxj⟩)
  have hi_not_j : ∀ x ∈ ci', x ∉ cj' := fun x hxi hxj =>
    hdisj i j hij x ((hci'_mem_iff x).mp hxi) ((hcj'_mem_iff x).mp hxj)
  have hPcj_sp : IsSimplePath G (P ++ cj') := by
    refine ⟨by rw [List.nodup_append]; exact ⟨hPsp.1, hcj'_sp.1, fun x hx y hy hxy => hP_not_j x hx (hxy ▸ hy)⟩, ?_⟩
    rw [List.isChain_append]
    refine ⟨hPsp.2, hcj'_sp.2, fun x hx y hy => ?_⟩
    rw [List.getLast?_eq_some_getLast hPne, Option.mem_def, Option.some.injEq] at hx
    rw [List.head?_eq_some_head hcj'_ne, Option.mem_def, Option.some.injEq] at hy
    rw [← hx, ← hy, hcj'_hd]; exact hbP
  have hm_sp : IsSimplePath G merged := by
    refine ⟨by rw [List.nodup_append]; refine ⟨hci'_sp.1, hPcj_sp.1, fun x hx y hy hxy => ?_⟩
               rw [← hxy, List.mem_append] at hy
               rcases hy with h | h; exact hP_not_i x h hx; exact hi_not_j x hx h, ?_⟩
    rw [List.isChain_append]
    refine ⟨hci'_sp.2, hPcj_sp.2, fun x hx y hy => ?_⟩
    have hPcj_ne : P ++ cj' ≠ [] := by simp [hPne]
    rw [List.getLast?_eq_some_getLast hci'_ne, Option.mem_def, Option.some.injEq] at hx
    rw [List.head?_eq_some_head hPcj_ne, Option.mem_def, Option.some.injEq] at hy
    rw [← hx, ← hy, hci'_last, List.head_append_of_ne_nil hPne]; exact haP
  have hm_ne : merged ≠ [] := by simp [merged, hci'_ne]
  have hm_hdQ : merged.head hm_ne ∈ Q := by
    dsimp only [merged]; rw [List.head_append_of_ne_nil hci'_ne]; exact hci'_hdQ
  have hm_lastQ : merged.getLast hm_ne ∈ Q := by
    dsimp only [merged]
    rw [List.getLast_append_of_ne_nil _ (by simp [hPne]), List.getLast_append_of_ne_nil _ hcj'_ne]
    exact hcj'_lastQ
  have hm_mem_iff : ∀ x, x ∈ merged ↔ x ∈ chains[i] ∨ x ∈ P ∨ x ∈ chains[j] := fun x => by
    simp only [merged, List.mem_append, hci'_mem_iff, hcj'_mem_iff]
  have hm_len : merged.length = chains[i].length + P.length + chains[j].length := by
    simp only [merged, List.length_append, hci'_len, hcj'_len]; omega
  have hm_len3 : 3 ≤ merged.length := by
    have := List.length_pos_iff_ne_nil.mpr hine
    have := List.length_pos_iff_ne_nil.mpr hPne
    have := List.length_pos_iff_ne_nil.mpr hjne
    omega
  let restIdx : List (Fin chains.length) :=
    (List.finRange chains.length).filter (fun k => decide (k ≠ i ∧ k ≠ j))
  have hrest_nd : restIdx.Nodup := (List.nodup_finRange chains.length).filter _
  have hrest_toFinset : restIdx.toFinset = (univ.erase i).erase j := by
    ext k; simp only [restIdx, List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
      decide_eq_true_eq, mem_erase, mem_univ, and_true]; tauto
  have hrest_len : restIdx.length = chains.length - 2 := by
    rw [← List.toFinset_card_of_nodup hrest_nd, hrest_toFinset,
      card_erase_of_mem (mem_erase.mpr ⟨hij.symm, mem_univ j⟩),
      card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]; omega
  let chains' : List (List V) := merged :: restIdx.map (fun k => chains[k])
  have hchains'_len : chains'.length = chains.length - 1 := by
    simp only [chains', List.length_cons, List.length_map, hrest_len]; omega
  have hflat_len : chains'.flatten.length = chains.flatten.length + P.length := by
    have hsum_map : ∀ (L : List (Fin chains.length)),
        L.Nodup → (L.map (fun k => chains[k])).flatten.length = ∑ k ∈ L.toFinset, chains[k].length := by
      intro L hnd
      induction L with
      | nil => simp
      | cons k ks ih =>
        rw [List.nodup_cons] at hnd
        rw [List.map_cons, List.flatten_cons, List.length_append, ih hnd.2, List.toFinset_cons,
          sum_insert (by simp [hnd.1])]
    have hsum_all : chains.flatten.length = ∑ k : Fin chains.length, chains[k].length := by
      have h1 : (List.finRange chains.length).map (fun k => chains[k]) = chains := by
        apply List.ext_getElem (by simp)
        intro r hr1 hr2; simp
      conv_lhs => rw [← h1]
      rw [hsum_map _ (List.nodup_finRange _)]
      congr 1; ext k; simp
    have hsum_rest : (restIdx.map (fun k => chains[k])).flatten.length =
        ∑ k ∈ (univ.erase i).erase j, chains[k].length := by
      rw [hsum_map restIdx hrest_nd, hrest_toFinset]
    have hsplit : ∑ k : Fin chains.length, chains[k].length =
        chains[i].length + chains[j].length + ∑ k ∈ (univ.erase i).erase j, chains[k].length := by
      have h1 := add_sum_erase (univ : Finset (Fin chains.length)) (fun k => chains[k].length) (mem_univ i)
      have h2 := add_sum_erase ((univ : Finset (Fin chains.length)).erase i) (fun k => chains[k].length)
        (mem_erase.mpr ⟨hij.symm, mem_univ j⟩)
      omega
    simp only [chains', List.flatten_cons, List.length_append, hm_len, hsum_rest]
    omega
  have hflat_mem : ∀ x, x ∈ chains'.flatten ↔ x ∈ chains.flatten ∨ x ∈ P := by
    intro x
    simp only [chains', List.flatten_cons, List.mem_append, List.mem_flatten, List.mem_map,
      hm_mem_iff]
    constructor
    · rintro ((hi' | hP' | hj') | ⟨c, ⟨k, _, rfl⟩, hxc⟩)
      · exact Or.inl ⟨chains[i], List.getElem_mem i.isLt, hi'⟩
      · exact Or.inr hP'
      · exact Or.inl ⟨chains[j], List.getElem_mem j.isLt, hj'⟩
      · exact Or.inl ⟨chains[k], List.getElem_mem k.isLt, hxc⟩
    · rintro (⟨c, hc, hxc⟩ | hP')
      · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hc
        by_cases hki : (⟨k, hk⟩ : Fin chains.length) = i
        · left; left; exact hki ▸ hxc
        · by_cases hkj : (⟨k, hk⟩ : Fin chains.length) = j
          · left; right; right; exact hkj ▸ hxc
          · right
            refine ⟨chains[k]'hk, ⟨⟨k, hk⟩, ?_, rfl⟩, hxc⟩
            simp [restIdx, hki, hkj]
      · left; right; left; exact hP'
  refine ⟨chains', ⟨by omega, ?_, ?_, ?_⟩, hchains'_len, hflat_len, hflat_mem, ?_, ?_⟩
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc'
    · refine ⟨hm_sp, fun x hx => ?_, hm_ne, hm_hdQ, hm_lastQ⟩
      rw [hm_mem_iff] at hx
      rcases hx with h | h | h; exact himem x h; exact hPmem x h; exact hjmem x h
    · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hc'
      exact hall chains[k] (List.getElem_mem k.isLt)
  · intro r1 r2 hr12 x hx1 hx2
    have hlen_c' : chains'.length = restIdx.length + 1 := by
      simp only [chains', List.length_cons, List.length_map]
    have hget0 : ∀ h : 0 < chains'.length, chains'[0]'h = merged := fun _ => rfl
    have hgetS : ∀ (m : ℕ) (hm : m < restIdx.length) (h : m + 1 < chains'.length),
        chains'[m + 1]'h = chains[restIdx[m]'hm] := fun m hm h => by
      dsimp only [chains']; rw [List.getElem_cons_succ, List.getElem_map]
    rcases r1 with ⟨v1, hv1⟩; rcases r2 with ⟨v2, hv2⟩
    have hvne : v1 ≠ v2 := fun h => hr12 (Fin.ext h)
    cases v1 with
    | zero =>
      cases v2 with
      | zero => exact hvne rfl
      | succ m2 =>
        have hm2 : m2 < restIdx.length := by omega
        change x ∈ chains'[0]'hv1 at hx1
        change x ∈ chains'[m2 + 1]'hv2 at hx2
        rw [hget0 hv1, hm_mem_iff] at hx1
        rw [hgetS m2 hm2 hv2] at hx2
        have hk_spec := (List.mem_filter.mp (List.getElem_mem hm2)).2
        simp only [decide_eq_true_eq] at hk_spec
        rcases hx1 with h | h | h
        · exact hdisj i (restIdx[m2]'hm2) hk_spec.1.symm x h hx2
        · exact hPdisj x h (List.mem_flatten.mpr ⟨chains[restIdx[m2]'hm2], List.getElem_mem _, hx2⟩)
        · exact hdisj j (restIdx[m2]'hm2) hk_spec.2.symm x h hx2
    | succ m1 =>
      cases v2 with
      | zero =>
        have hm1 : m1 < restIdx.length := by omega
        change x ∈ chains'[m1 + 1]'hv1 at hx1
        change x ∈ chains'[0]'hv2 at hx2
        rw [hgetS m1 hm1 hv1] at hx1
        rw [hget0 hv2, hm_mem_iff] at hx2
        have hk_spec := (List.mem_filter.mp (List.getElem_mem hm1)).2
        simp only [decide_eq_true_eq] at hk_spec
        rcases hx2 with h | h | h
        · exact hdisj (restIdx[m1]'hm1) i hk_spec.1 x hx1 h
        · exact hPdisj x h (List.mem_flatten.mpr ⟨chains[restIdx[m1]'hm1], List.getElem_mem _, hx1⟩)
        · exact hdisj (restIdx[m1]'hm1) j hk_spec.2 x hx1 h
      | succ m2 =>
        have hm1 : m1 < restIdx.length := by omega
        have hm2 : m2 < restIdx.length := by omega
        change x ∈ chains'[m1 + 1]'hv1 at hx1
        change x ∈ chains'[m2 + 1]'hv2 at hx2
        rw [hgetS m1 hm1 hv1] at hx1
        rw [hgetS m2 hm2 hv2] at hx2
        have hkne : restIdx[m1]'hm1 ≠ restIdx[m2]'hm2 := fun heq => by
          have hinj := (List.nodup_iff_injective_getElem.mp hrest_nd) (a₁ := ⟨m1, hm1⟩) (a₂ := ⟨m2, hm2⟩) heq
          have := congrArg (Fin.val : Fin restIdx.length → ℕ) hinj; dsimp only at this; omega
        exact hdisj _ _ hkne x hx1 hx2
  · intro q hq
    obtain ⟨c, hc, hqc⟩ := hcov q hq
    have hq_fl : q ∈ chains'.flatten := (hflat_mem q).mpr (Or.inl (List.mem_flatten.mpr ⟨c, hc, hqc⟩))
    exact List.mem_flatten.mp hq_fl
  · intro q ⟨c, hc, hqc, hc2⟩
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hc
    by_cases hki : (⟨k, hk⟩ : Fin chains.length) = i
    · exact ⟨merged, List.mem_cons_self, (hm_mem_iff q).mpr (Or.inl (hki ▸ hqc)), by omega⟩
    · by_cases hkj : (⟨k, hk⟩ : Fin chains.length) = j
      · exact ⟨merged, List.mem_cons_self, (hm_mem_iff q).mpr (Or.inr (Or.inr (hkj ▸ hqc))), by omega⟩
      · refine ⟨chains[k]'hk, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨⟨k, hk⟩, ?_, rfl⟩), hqc, hc2⟩
        simp [restIdx, hki, hkj]
  · refine ⟨merged, List.mem_cons_self, (hm_mem_iff a).mpr (Or.inl ?_),
      (hm_mem_iff b).mpr (Or.inr (Or.inr ?_)), by omega⟩
    · rcases ha_or with rfl | rfl; exact List.head_mem hine; exact List.getLast_mem hine
    · rcases hb_or with rfl | rfl; exact List.head_mem hjne; exact List.getLast_mem hjne

/-- Exact identity relating internal `Q`-vertices, chain count, and non-singleton chain count:
    `(chainInternals Q chains).card + chains.length + nonSing.card = Q.card`. -/
lemma cliqueChainPartition_internal_identity [DecidableEq V] {G : SimpleGraph V} {S Q : Finset V}
    {chains : List (List V)} (hcp : IsCliqueChainPartition G S Q chains) :
    let nonSing := (univ : Finset (Fin chains.length)).filter fun i => 2 ≤ chains[i].length
    (chainInternals Q chains).card + chains.length + nonSing.card = Q.card := by
  intro nonSing
  obtain ⟨_, hall, hdisj, hcov⟩ := hcp
  let Qi : Fin chains.length → Finset V := fun i => Q.filter (· ∈ chains[i])
  have hQi_disj : ((univ : Finset (Fin chains.length)) : Set (Fin chains.length)).PairwiseDisjoint Qi := by
    intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro q hqi hqj
    exact hdisj i j hij q (mem_filter.mp hqi).2 (mem_filter.mp hqj).2
  have hQi_biUnion : univ.biUnion Qi = Q := by
    ext q; simp only [mem_biUnion, mem_univ, true_and, Qi, mem_filter]
    constructor
    · rintro ⟨_, hq, _⟩; exact hq
    · intro hq
      obtain ⟨c, hc, hqc⟩ := hcov q hq
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hc
      exact ⟨⟨k, hk⟩, hq, hqc⟩
  have hsum_Qi : ∑ i : Fin chains.length, (Qi i).card = Q.card := by
    rw [← card_biUnion hQi_disj, hQi_biUnion]
  let Ii : Fin chains.length → Finset V := fun i => Qi i \ chainEnds chains[i]
  have hIi_disj : ((univ : Finset (Fin chains.length)) : Set (Fin chains.length)).PairwiseDisjoint Ii := by
    intro i _ j _ hij
    exact (hQi_disj (mem_univ i) (mem_univ j) hij).mono sdiff_subset sdiff_subset
  have hIi_biUnion : univ.biUnion Ii = chainInternals Q chains := by
    ext q; simp only [mem_biUnion, mem_univ, true_and, Ii, Qi, mem_sdiff, mem_filter, chainInternals]
    constructor
    · rintro ⟨i, ⟨hq, hqi⟩, hne⟩
      refine ⟨hq, fun c hc hqe => ?_⟩
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hc
      have hqk : q ∈ chains[k]'hk := by
        obtain ⟨_, _, hne_k, _, _⟩ := hall (chains[k]'hk) (List.getElem_mem hk)
        simp only [chainEnds, dite_eq_left hne_k, mem_insert, mem_singleton] at hqe
        rcases hqe with rfl | rfl; exact List.head_mem hne_k; exact List.getLast_mem hne_k
      have hki : (⟨k, hk⟩ : Fin chains.length) = i := by
        by_contra hne'
        exact hdisj ⟨k, hk⟩ i hne' q hqk hqi
      exact hne (hki ▸ hqe)
    · rintro ⟨hq, hno⟩
      obtain ⟨c, hc, hqc⟩ := hcov q hq
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hc
      exact ⟨⟨k, hk⟩, ⟨hq, hqc⟩, hno _ (List.getElem_mem hk)⟩
  have hsum_Ii : ∑ i : Fin chains.length, (Ii i).card = (chainInternals Q chains).card := by
    rw [← card_biUnion hIi_disj, hIi_biUnion]
  have hper_i : ∀ i : Fin chains.length,
      (Qi i).card = (Ii i).card + (if 2 ≤ chains[i].length then 2 else 1) := by
    intro i
    obtain ⟨hisp, _, hine, hihdQ, hilastQ⟩ := hall chains[i] (List.getElem_mem i.isLt)
    have hends_sub : chainEnds chains[i] ⊆ Qi i := by
      intro q hq
      simp only [chainEnds, dite_eq_left hine, mem_insert, mem_singleton] at hq
      rcases hq with rfl | rfl
      · exact mem_filter.mpr ⟨hihdQ, List.head_mem hine⟩
      · exact mem_filter.mpr ⟨hilastQ, List.getLast_mem hine⟩
    have hadd := card_sdiff_add_card_eq_card hends_sub
    have hends_card : (chainEnds chains[i]).card = if 2 ≤ chains[i].length then 2 else 1 := by
      simp only [chainEnds, dite_eq_left hine]
      by_cases h2 : 2 ≤ chains[i].length
      · rw [ite_eq_left h2]
        have hne : chains[i].head hine ≠ chains[i].getLast hine := by
          intro heq
          rw [List.head_eq_getElem, List.getLast_eq_getElem] at heq
          have hinj := (List.nodup_iff_injective_getElem.mp hisp.1)
            (a₁ := ⟨0, by omega⟩) (a₂ := ⟨chains[i].length - 1, by omega⟩) heq
          have := congrArg (Fin.val : Fin chains[i].length → ℕ) hinj; dsimp only at this; omega
        exact card_pair hne
      · rw [ite_eq_right h2]
        have hpos := List.length_pos_iff_ne_nil.mpr hine
        have heq : chains[i].head hine = chains[i].getLast hine := by
          rw [List.head_eq_getElem, List.getLast_eq_getElem]; congr 1; omega
        rw [heq, pair_eq_singleton, card_singleton]
    dsimp only [Ii]; omega
  have hsum_all : Q.card = (chainInternals Q chains).card +
      ∑ i : Fin chains.length, (if 2 ≤ chains[i].length then 2 else 1) := by
    rw [← hsum_Qi, ← hsum_Ii, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => hper_i i
  have hsum_split : ∑ i : Fin chains.length, (if 2 ≤ chains[i].length then 2 else 1) =
      chains.length + nonSing.card := by
    have h1 : ∀ i : Fin chains.length,
        (if 2 ≤ chains[i].length then (2 : ℕ) else 1) = 1 + (if 2 ≤ chains[i].length then 1 else 0) :=
      fun i => by split_ifs <;> rfl
    simp_rw [h1, sum_add_distrib]
    rw [sum_const, smul_eq_mul, mul_one, card_univ, Fintype.card_fin, ← sum_filter,
      sum_const, smul_eq_mul, mul_one]
  omega

/-- Pigeonhole picker: if `A ⊆ Q` has at least `3` vertices outside `chainInternals Q chains`,
    then `A` contains endpoints `a, b` of TWO DISTINCT chains! -/
lemma cliqueChainPartition_pick_two [DecidableEq V] {G : SimpleGraph V} {S Q : Finset V}
    {chains : List (List V)} (_hcp : IsCliqueChainPartition G S Q chains)
    {A : Finset V} (hAQ : A ⊆ Q) (h3 : 3 ≤ (A \ chainInternals Q chains).card) :
    ∃ (i j : Fin chains.length) (a b : V),
      i ≠ j ∧ a ∈ A ∧ b ∈ A ∧ a ∈ chainEnds chains[i] ∧ b ∈ chainEnds chains[j] := by
  have hex_end : ∀ a ∈ A \ chainInternals Q chains, ∃ i : Fin chains.length, a ∈ chainEnds chains[i] := by
    intro a ha
    have haA := (mem_sdiff.mp ha).1
    have haNI := (mem_sdiff.mp ha).2
    simp only [chainInternals, mem_filter, hAQ haA, true_and, not_forall, not_not] at haNI
    obtain ⟨c, hc, hac⟩ := haNI
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hc
    exact ⟨⟨k, hk⟩, hac⟩
  obtain ⟨a0, ha0⟩ := card_pos.mp (by omega : 0 < (A \ chainInternals Q chains).card)
  obtain ⟨i0, hi0⟩ := hex_end a0 ha0
  have hnot_sub : ¬ (A \ chainInternals Q chains) ⊆ chainEnds chains[i0] := by
    intro hsub
    have hle : (chainEnds chains[i0]).card ≤ 2 := by
      unfold chainEnds; split_ifs; exact card_le_two; simp
    have := card_le_card hsub; omega
  obtain ⟨b0, hb0⟩ := Finset.sdiff_nonempty.mpr hnot_sub
  have hb0_s := (mem_sdiff.mp hb0).1
  have hb0_ne_i0 := (mem_sdiff.mp hb0).2
  obtain ⟨j0, hj0⟩ := hex_end b0 hb0_s
  have hij : i0 ≠ j0 := fun h => hb0_ne_i0 (h ▸ hj0)
  exact ⟨i0, j0, a0, b0, hij, (mem_sdiff.mp ha0).1, (mem_sdiff.mp hb0_s).1, hi0, hj0⟩

/-- Special 4th-step picker (Section 1.5.2): when `Q.card - chains.length = 3`, `A ⊆ Q`,
    `4 ≤ A.card`, and some `q0 ∈ Q \ A` already lies in a non-singleton chain (`2 ≤ c.length`),
    `A` still contains endpoints of TWO DISTINCT chains! -/
lemma cliqueChainPartition_pick_two_avoiding [DecidableEq V] {G : SimpleGraph V} {S Q : Finset V}
    {chains : List (List V)} (hcp : IsCliqueChainPartition G S Q chains)
    (hm3 : Q.card - chains.length = 3)
    {A : Finset V} (hAQ : A ⊆ Q) (hA4 : 4 ≤ A.card)
    {q0 : V} (hq0Q : q0 ∈ Q) (hq0NA : q0 ∉ A)
    (hq0_ns : ∃ c ∈ chains, q0 ∈ c ∧ 2 ≤ c.length) :
    ∃ (i j : Fin chains.length) (a b : V),
      i ≠ j ∧ a ∈ A ∧ b ∈ A ∧ a ∈ chainEnds chains[i] ∧ b ∈ chainEnds chains[j] := by
  have hid := cliqueChainPartition_internal_identity hcp
  let nonSing := (univ : Finset (Fin chains.length)).filter fun i => 2 ≤ chains[i].length
  have hid' : (chainInternals Q chains).card + chains.length + nonSing.card = Q.card := hid
  have hI_le2 : (chainInternals Q chains).card ≤ 2 := by
    obtain ⟨c0, hc0, _, hc02⟩ := hq0_ns
    obtain ⟨k0, hk0, rfl⟩ := List.getElem_of_mem hc0
    have hns_pos : 1 ≤ nonSing.card := card_pos.mpr ⟨⟨k0, hk0⟩, mem_filter.mpr ⟨mem_univ _, hc02⟩⟩
    omega
  by_cases hI1 : (chainInternals Q chains).card ≤ 1
  · have h3 : 3 ≤ (A \ chainInternals Q chains).card := by
      have h1 := card_sdiff_add_card_inter A (chainInternals Q chains)
      have h2 := card_le_card (inter_subset_right (s₁ := A) (s₂ := chainInternals Q chains))
      omega
    exact cliqueChainPartition_pick_two hcp hAQ h3
  · have hI2 : (chainInternals Q chains).card = 2 := by omega
    have hns1 : nonSing.card = 1 := by omega
    obtain ⟨c0, hc0, hq0c0, hc02⟩ := hq0_ns
    obtain ⟨k0, hk0, rfl⟩ := List.getElem_of_mem hc0
    let i0 : Fin chains.length := ⟨k0, hk0⟩
    have hi0_ns : i0 ∈ nonSing := mem_filter.mpr ⟨mem_univ _, hc02⟩
    have hns_eq : nonSing = {i0} := by
      obtain ⟨x, hx⟩ := card_eq_one.mp hns1
      have : i0 = x := mem_singleton.mp (hx ▸ hi0_ns)
      rw [hx, this]
    obtain ⟨_, hall, hdisj, hcov⟩ := hcp
    let Qi0 := Q.filter (· ∈ chains[i0])
    have hQi0_card : Qi0.card = 4 := by
      let Qi : Fin chains.length → Finset V := fun i => Q.filter (· ∈ chains[i])
      have hQi_disj : ((univ : Finset (Fin chains.length)) : Set (Fin chains.length)).PairwiseDisjoint Qi := by
        intro i _ j _ hij; rw [Function.onFun, Finset.disjoint_left]
        intro q hqi hqj; exact hdisj i j hij q (mem_filter.mp hqi).2 (mem_filter.mp hqj).2
      have hQi_biUnion : univ.biUnion Qi = Q := by
        ext q; simp only [mem_biUnion, mem_univ, true_and, Qi, mem_filter]
        constructor
        · rintro ⟨_, hq, _⟩; exact hq
        · intro hq; obtain ⟨c, hc, hqc⟩ := hcov q hq; obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hc; exact ⟨⟨k, hk⟩, hq, hqc⟩
      have hsum : ∑ i : Fin chains.length, (Qi i).card = Q.card := by
        rw [← card_biUnion hQi_disj, hQi_biUnion]
      have hother1 : ∀ j ∈ (univ : Finset (Fin chains.length)).erase i0, (Qi j).card = 1 := by
        intro j hj
        have hji0 := (mem_erase.mp hj).1
        have hj_len1 : chains[j].length = 1 := by
          obtain ⟨_, _, hjne, _, _⟩ := hall chains[j] (List.getElem_mem j.isLt)
          have hpos := List.length_pos_iff_ne_nil.mpr hjne
          by_contra hne1
          have hj_in : j ∈ nonSing := mem_filter.mpr ⟨mem_univ _, by omega⟩
          exact hji0 (mem_singleton.mp (hns_eq ▸ hj_in))
        obtain ⟨_, _, hjne, hjhdQ, _⟩ := hall chains[j] (List.getElem_mem j.isLt)
        have hEq : Qi j = {chains[j].head hjne} := by
          ext q; simp only [Qi, mem_filter, mem_singleton]
          constructor
          · rintro ⟨_, hq⟩
            obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hq
            rw [List.head_eq_getElem]; congr 1; omega
          · rintro rfl; exact ⟨hjhdQ, List.head_mem hjne⟩
        rw [hEq, card_singleton]
      rw [← add_sum_erase univ (fun i => (Qi i).card) (mem_univ i0),
        sum_congr rfl hother1, sum_const, smul_eq_mul, mul_one,
        card_erase_of_mem (mem_univ i0), card_univ, Fintype.card_fin] at hsum
      dsimp only [Qi0, Qi] at hsum ⊢; omega
    have hnot_sub : ¬ A ⊆ Qi0 := by
      intro hsub
      have hssub : A ⊂ Qi0 := Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun hEq =>
        hq0NA (hEq ▸ mem_filter.mpr ⟨hq0Q, hq0c0⟩)⟩
      have := card_lt_card hssub; omega
    obtain ⟨a, ha⟩ := Finset.sdiff_nonempty.mpr hnot_sub
    have haA := (mem_sdiff.mp ha).1
    have haNQi0 := (mem_sdiff.mp ha).2
    have ha_not_i0 : a ∉ chains[i0] := fun h => haNQi0 (mem_filter.mpr ⟨hAQ haA, h⟩)
    obtain ⟨ca, hca, haca⟩ := hcov a (hAQ haA)
    obtain ⟨ja_v, hja_lt, hget_ja⟩ := List.getElem_of_mem hca
    let ja : Fin chains.length := ⟨ja_v, hja_lt⟩
    have haja : a ∈ chains[ja] := hget_ja ▸ haca
    have hja_ne : ja ≠ i0 := fun h => by
      have hval : ja_v = k0 := congrArg Fin.val h
      have hEq : chains[ja] = chains[i0] := by
        change chains[ja_v]'hja_lt = chains[k0]'hk0
        congr 1
      exact ha_not_i0 (hEq ▸ haja)
    have hja_len1 : chains[ja].length = 1 := by
      obtain ⟨_, _, hjne, _, _⟩ := hall chains[ja] (List.getElem_mem ja.isLt)
      have hpos := List.length_pos_iff_ne_nil.mpr hjne
      by_contra hne1
      exact hja_ne (mem_singleton.mp (hns_eq ▸ mem_filter.mpr ⟨mem_univ ja, by omega⟩))
    have ha_end : a ∈ chainEnds chains[ja] := by
      obtain ⟨_, _, hjne, _, _⟩ := hall chains[ja] (List.getElem_mem ja.isLt)
      simp only [chainEnds, dite_eq_left hjne, Finset.mem_insert, Finset.mem_singleton]
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem haja
      left; rw [List.head_eq_getElem]; congr 1; omega
    have hja_ends_eq : chainEnds chains[ja] = {a} := by
      obtain ⟨_, _, hjne, _, _⟩ := hall chains[ja] (List.getElem_mem ja.isLt)
      have heq_hl : chains[ja].head hjne = chains[ja].getLast hjne := by
        rw [List.head_eq_getElem, List.getLast_eq_getElem]; congr 1; omega
      have ha_hd : a = chains[ja].head hjne := by
        obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem haja
        rw [List.head_eq_getElem]; congr 1; omega
      rw [chainEnds, dite_eq_left hjne, ← heq_hl, pair_eq_singleton, ← ha_hd]
    have h2_rem : 2 ≤ (A \ chainInternals Q chains).card := by
      have h1 := card_sdiff_add_card_inter A (chainInternals Q chains)
      have h2 := card_le_card (inter_subset_right (s₁ := A) (s₂ := chainInternals Q chains))
      omega
    have ha_in_rem : a ∈ A \ chainInternals Q chains := mem_sdiff.mpr ⟨haA, fun hI =>
      (mem_filter.mp hI).2 chains[ja] (List.getElem_mem ja.isLt) ha_end⟩
    obtain ⟨b, hb⟩ := card_pos.mp (by rw [card_erase_of_mem ha_in_rem]; omega : 0 < ((A \ chainInternals Q chains).erase a).card)
    have hba : b ≠ a := (mem_erase.mp hb).1
    have hb_rem := mem_of_mem_erase hb
    have hbA := (mem_sdiff.mp hb_rem).1
    have hbNI := (mem_sdiff.mp hb_rem).2
    simp only [chainInternals, mem_filter, hAQ hbA, true_and, not_forall, not_not] at hbNI
    obtain ⟨cb, hcb, hb_end⟩ := hbNI
    obtain ⟨jb_v, hjb_lt, hget_jb⟩ := List.getElem_of_mem hcb
    let jb : Fin chains.length := ⟨jb_v, hjb_lt⟩
    have hb_end' : b ∈ chainEnds chains[jb] := hget_jb ▸ hb_end
    have hja_jb : ja ≠ jb := fun h => by
      have hval : ja_v = jb_v := congrArg Fin.val h
      have hEq : chains[jb] = chains[ja] := by
        change chains[jb_v]'hjb_lt = chains[ja_v]'hja_lt
        congr 1; exact hval.symm
      have h1 : b ∈ chainEnds chains[ja] := hEq ▸ hb_end'
      rw [hja_ends_eq, mem_singleton] at h1
      exact hba h1
    exact ⟨ja, jb, a, b, hja_jb, haA, hbA, ha_end, hb_end'⟩

/-- Shared helper for initial singleton chains: every `q ∈ Q` is the unique endpoint of some initial chain. -/
lemma cliqueChainPartition_init_ends [DecidableEq V] {Q : Finset V} {q : V} (hq : q ∈ Q) :
    let chains0 := Q.toList.map (fun w => [w])
    ∃ i : Fin chains0.length, chainEnds chains0[i] = {q} := by
  intro chains0
  obtain ⟨k, hk, hget⟩ := List.getElem_of_mem (Finset.mem_toList.mpr hq)
  have hk' : k < chains0.length := by rw [List.length_map]; exact hk
  refine ⟨⟨k, hk'⟩, ?_⟩
  have hc : chains0[k]'hk' = [q] := by simp [chains0, hget]
  change chainEnds (chains0[k]'hk') = {q}
  rw [hc, chainEnds, dite_eq_left (List.cons_ne_nil q [])]
  simp

/-- Helper: inserting 1 path of 4 vertices in `S \ Q` into `Q` (`K_8`) with distinct clique
    attachments gives a 12-cycle. -/
lemma k8_insert_one_path4 [DecidableEq V] {G : SimpleGraph V} {S Q : Finset V}
    (hQS : Q ⊆ S) (hQ8 : Q.card = 8) (hclique : ∀ u ∈ Q, ∀ v ∈ Q, u ≠ v → G.Adj u v)
    (hno12 : ¬ HasCycleIn G S 12)
    {P : List V} (hPsp : IsSimplePath G P) (hPmem : ∀ x ∈ P, x ∈ S \ Q) (hPlen : P.length = 4)
    {a b : V} (haQ : a ∈ Q) (hbQ : b ∈ Q) (hab : a ≠ b)
    (hPne : P ≠ []) (haP : G.Adj a (P.head hPne)) (hbP : G.Adj (P.getLast hPne) b) : False := by
  let chains0 := Q.toList.map (fun q => [q])
  obtain ⟨hcp0, hlen0, hfl0, hset0⟩ := cliqueChainPartition_init (G := G) hQS (by omega : 2 ≤ Q.card)
  obtain ⟨ia, hia⟩ := cliqueChainPartition_init_ends haQ
  obtain ⟨ib, hib⟩ := cliqueChainPartition_init_ends hbQ
  have hiab : ia ≠ ib := fun h => hab (by
    have h1 : a ∈ chainEnds chains0[ib] := h ▸ (hia ▸ mem_singleton_self a)
    rw [hib, mem_singleton] at h1; exact h1)
  have hPdisj : ∀ x ∈ P, x ∉ chains0.flatten := fun x hx hfl =>
    (mem_sdiff.mp (hPmem x hx)).2 (hset0 ▸ List.mem_toFinset.mpr hfl)
  obtain ⟨chains1, hcp1, _, hfl1, _, _, _⟩ :=
    cliqueChainPartition_merge hcp0 (by omega) hiab hPsp
      (fun x hx => (mem_sdiff.mp (hPmem x hx)).1) hPne hPdisj
      (hia ▸ mem_singleton_self a) (hib ▸ mem_singleton_self b) haP hbP
  obtain ⟨C, hinj, hmem, hadj, _⟩ := cliqueChainPartition_to_cycle hclique hcp1 (by omega)
  have hL12 : chains1.flatten.length = 12 := by omega
  exact hno12 (hL12 ▸ ⟨C, hinj, hmem, hadj⟩)

/-- Helper: inserting 2 disjoint paths in `S \ Q` (total length 4) into `Q` (`K_8`) with
    `a2 ∉ {a1, b1}` gives a 12-cycle. -/
lemma k8_insert_two_paths [DecidableEq V] {G : SimpleGraph V} {S Q : Finset V}
    (hQS : Q ⊆ S) (hQ8 : Q.card = 8) (hclique : ∀ u ∈ Q, ∀ v ∈ Q, u ≠ v → G.Adj u v)
    (hno12 : ¬ HasCycleIn G S 12)
    {P1 P2 : List V} (hP1sp : IsSimplePath G P1) (hP2sp : IsSimplePath G P2)
    (hP1mem : ∀ x ∈ P1, x ∈ S \ Q) (hP2mem : ∀ x ∈ P2, x ∈ S \ Q)
    (hP1ne : P1 ≠ []) (hP2ne : P2 ≠ []) (hP12disj : ∀ x ∈ P1, x ∉ P2)
    (hsum4 : P1.length + P2.length = 4)
    {a1 b1 a2 b2 : V} (ha1 : a1 ∈ Q) (hb1 : b1 ∈ Q) (hab1 : a1 ≠ b1)
    (ha2 : a2 ∈ Q) (hb2 : b2 ∈ Q) (hab2 : a2 ≠ b2)
    (hdiff : a2 ≠ a1 ∧ a2 ≠ b1)
    (h1a : G.Adj a1 (P1.head hP1ne)) (h1b : G.Adj (P1.getLast hP1ne) b1)
    (h2a : G.Adj a2 (P2.head hP2ne)) (h2b : G.Adj (P2.getLast hP2ne) b2) : False := by
  let chains0 := Q.toList.map (fun q => [q])
  obtain ⟨hcp0, hlen0, hfl0, hset0⟩ := cliqueChainPartition_init (G := G) hQS (by omega : 2 ≤ Q.card)
  obtain ⟨i1, hi1⟩ := cliqueChainPartition_init_ends ha1
  obtain ⟨j1, hj1⟩ := cliqueChainPartition_init_ends hb1
  have hij1 : i1 ≠ j1 := fun h => hab1 (by
    have h1 : a1 ∈ chainEnds chains0[j1] := h ▸ (hi1 ▸ mem_singleton_self a1)
    rw [hj1, mem_singleton] at h1; exact h1)
  have hP1disj : ∀ x ∈ P1, x ∉ chains0.flatten := fun x hx hfl =>
    (mem_sdiff.mp (hP1mem x hx)).2 (hset0 ▸ List.mem_toFinset.mpr hfl)
  obtain ⟨chains1, hcp1, hlen1, hfl1, hmem1, _, ⟨c1, hc1, ha1_c1, hb1_c1, hc1_2⟩⟩ :=
    cliqueChainPartition_merge hcp0 (by omega) hij1 hP1sp
      (fun x hx => (mem_sdiff.mp (hP1mem x hx)).1) hP1ne hP1disj
      (hi1 ▸ mem_singleton_self a1) (hj1 ▸ mem_singleton_self b1) h1a h1b
  have hid1 := cliqueChainPartition_internal_identity hcp1
  obtain ⟨k1, hk1, rfl⟩ := List.getElem_of_mem hc1
  let nonSing1 := (univ : Finset (Fin chains1.length)).filter fun i => 2 ≤ chains1[i].length
  have hid1' : (chainInternals Q chains1).card + chains1.length + nonSing1.card = Q.card := hid1
  have hk1_ns : (⟨k1, hk1⟩ : Fin chains1.length) ∈ nonSing1 := mem_filter.mpr ⟨mem_univ _, hc1_2⟩
  have hns1_pos : 1 ≤ nonSing1.card := card_pos.mpr ⟨_, hk1_ns⟩
  have hI1_0 : (chainInternals Q chains1).card = 0 := by omega
  have hns1_eq : nonSing1 = {⟨k1, hk1⟩} := by
    have h1 : nonSing1.card = 1 := by omega
    obtain ⟨x, hx⟩ := card_eq_one.mp h1
    have : (⟨k1, hk1⟩ : Fin chains1.length) = x := mem_singleton.mp (hx ▸ hk1_ns)
    rw [hx, this]
  have hall_end1 : ∀ q ∈ Q, ∃ i : Fin chains1.length, q ∈ chainEnds chains1[i] := by
    intro q hq
    have hqNI : q ∉ chainInternals Q chains1 := fun h => notMem_empty q (card_eq_zero.mp hI1_0 ▸ h)
    simp only [chainInternals, mem_filter, hq, true_and, not_forall, not_not] at hqNI
    obtain ⟨c, hc, hqe⟩ := hqNI
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hc
    exact ⟨⟨k, hk⟩, hqe⟩
  obtain ⟨i2, hi2⟩ := hall_end1 a2 ha2
  obtain ⟨j2, hj2⟩ := hall_end1 b2 hb2
  have hi2_ne_k1 : i2 ≠ ⟨k1, hk1⟩ := by
    intro hEq
    have hsub : Q.filter (· ∈ chains1[k1]'hk1) ⊆ chainEnds (chains1[k1]'hk1) := by
      intro q hq
      obtain ⟨hqQ, hqc⟩ := mem_filter.mp hq
      obtain ⟨r, hr⟩ := hall_end1 q hqQ
      have hqr : q ∈ chains1[r] := by
        obtain ⟨_, _, hrne, _, _⟩ := hcp1.2.1 _ (List.getElem_mem r.isLt)
        change chains1[r] ≠ [] at hrne
        rw [chainEnds, dite_eq_left hrne, Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl; exact List.head_mem hrne; exact List.getLast_mem hrne
      have hrk : r = ⟨k1, hk1⟩ := by
        by_contra hne; exact hcp1.2.2.1 r ⟨k1, hk1⟩ hne q hqr hqc
      rw [hrk] at hr; exact hr
    have hle2 : (Q.filter (· ∈ chains1[k1]'hk1)).card ≤ 2 := by
      have hce : (chainEnds (chains1[k1]'hk1)).card ≤ 2 := by
        unfold chainEnds; split_ifs; exact card_le_two; simp
      exact (card_le_card hsub).trans hce
    have ha2_in : a2 ∈ chains1[k1]'hk1 := by
      have hi2' : a2 ∈ chainEnds (chains1[k1]'hk1) := by rw [hEq] at hi2; exact hi2
      obtain ⟨_, _, hne, _, _⟩ := hcp1.2.1 _ (List.getElem_mem hk1)
      rw [chainEnds, dite_eq_left hne, Finset.mem_insert, Finset.mem_singleton] at hi2'
      rcases hi2' with rfl | rfl; exact List.head_mem hne; exact List.getLast_mem hne
    have h3sub : ({a1, b1, a2} : Finset V) ⊆ Q.filter (· ∈ chains1[k1]'hk1) := by
      intro q hq; simp only [mem_insert, mem_singleton] at hq
      rcases hq with rfl | rfl | rfl
      · exact mem_filter.mpr ⟨ha1, ha1_c1⟩
      · exact mem_filter.mpr ⟨hb1, hb1_c1⟩
      · exact mem_filter.mpr ⟨ha2, ha2_in⟩
    have h3card : ({a1, b1, a2} : Finset V).card = 3 := by
      rw [card_insert_of_notMem (by simp [hab1, hdiff.1.symm]), card_pair hdiff.2.symm]
    have := card_le_card h3sub; omega
  have hi2_len1 : chains1[i2].length = 1 := by
    obtain ⟨_, _, hine, _, _⟩ := hcp1.2.1 _ (List.getElem_mem i2.isLt)
    have hpos : 0 < chains1[i2].length := List.length_pos_iff_ne_nil.mpr hine
    by_contra hne1
    have h2 : 2 ≤ chains1[i2].length := by omega
    exact hi2_ne_k1 (mem_singleton.mp (hns1_eq ▸ mem_filter.mpr ⟨mem_univ i2, h2⟩))
  have hij2 : i2 ≠ j2 := by
    intro hEq
    obtain ⟨_, _, hine, _, _⟩ := hcp1.2.1 _ (List.getElem_mem i2.isLt)
    change chains1[i2] ≠ [] at hine
    have heq_hl : chains1[i2].head hine = chains1[i2].getLast hine := by
      rw [List.head_eq_getElem, List.getLast_eq_getElem]; congr 1; omega
    have hj2' : b2 ∈ chainEnds chains1[i2] := by rw [← hEq] at hj2; exact hj2
    rw [chainEnds, dite_eq_left hine, ← heq_hl, pair_eq_singleton, Finset.mem_singleton] at hi2 hj2'
    exact hab2 (hi2.trans hj2'.symm)
  have hP2disj : ∀ x ∈ P2, x ∉ chains1.flatten := fun x hx hfl => by
    rw [hmem1] at hfl
    rcases hfl with h0 | h1
    · exact (mem_sdiff.mp (hP2mem x hx)).2 (hset0 ▸ List.mem_toFinset.mpr h0)
    · exact hP12disj x h1 hx
  obtain ⟨chains2, hcp2, _, hfl2, _, _, _⟩ :=
    cliqueChainPartition_merge hcp1 (by omega) hij2 hP2sp
      (fun x hx => (mem_sdiff.mp (hP2mem x hx)).1) hP2ne hP2disj hi2 hj2 h2a h2b
  obtain ⟨C, hinj, hmem, hadj, _⟩ := cliqueChainPartition_to_cycle hclique hcp2 (by omega)
  have hL12 : chains2.flatten.length = 12 := by omega
  exact hno12 (hL12 ▸ ⟨C, hinj, hmem, hadj⟩)

/-- Helper: inserting 1 edge `[y0, y1]` and 2 isolates `[y2], [y3]` in `S \ Q` into `Q` (`K_8`)
    gives a 12-cycle when `3 ≤ deg_Q(y0), deg_Q(y1)` and `4 ≤ deg_Q(y2), deg_Q(y3)`. -/
lemma k8_insert_edge_two_isolates [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S Q : Finset V} (hQS : Q ⊆ S) (hQ8 : Q.card = 8)
    (hclique : ∀ u ∈ Q, ∀ v ∈ Q, u ≠ v → G.Adj u v) (hno12 : ¬ HasCycleIn G S 12)
    {y0 y1 y2 y3 : V} (hnd : [y0, y1, y2, y3].Nodup)
    (hm0 : y0 ∈ S \ Q) (hm1 : y1 ∈ S \ Q) (hm2 : y2 ∈ S \ Q) (hm3 : y3 ∈ S \ Q)
    (h01 : G.Adj y0 y1)
    (hd0 : 3 ≤ degIn G Q y0) (hd1 : 3 ≤ degIn G Q y1)
    (hd2 : 4 ≤ degIn G Q y2) (hd3 : 4 ≤ degIn G Q y3) : False := by
  let chains0 := Q.toList.map (fun q => [q])
  obtain ⟨hcp0, hlen0, hfl0, hset0⟩ := cliqueChainPartition_init (G := G) hQS (by omega : 2 ≤ Q.card)
  obtain ⟨a1, ha1⟩ := card_pos.mp (by unfold degIn at hd0; omega : 0 < (Q.filter (G.Adj y0)).card)
  have hrem1 : 0 < ((Q.filter (G.Adj y1)).erase a1).card := by
    by_cases h : a1 ∈ Q.filter (G.Adj y1)
    · rw [card_erase_of_mem h]; unfold degIn at hd1; omega
    · rw [erase_eq_of_notMem h]; unfold degIn at hd1; omega
  obtain ⟨b1, hb1⟩ := card_pos.mp hrem1
  have hab1 : a1 ≠ b1 := (mem_erase.mp hb1).1.symm
  have hb1f := mem_of_mem_erase hb1
  obtain ⟨i1, hi1⟩ := cliqueChainPartition_init_ends (mem_filter.mp ha1).1
  obtain ⟨j1, hj1⟩ := cliqueChainPartition_init_ends (mem_filter.mp hb1f).1
  have hij1 : i1 ≠ j1 := fun h => hab1 (by
    have h1 : a1 ∈ chainEnds chains0[j1] := h ▸ (hi1 ▸ mem_singleton_self a1)
    rw [hj1, mem_singleton] at h1; exact h1)
  have hP1sp : IsSimplePath G [y0, y1] :=
    ⟨by simp [h01.ne], List.isChain_cons_cons.mpr ⟨h01, List.isChain_singleton y1⟩⟩
  have hP1mem : ∀ x ∈ [y0, y1], x ∈ S := fun x hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl; exact (mem_sdiff.mp hm0).1; exact (mem_sdiff.mp hm1).1
  have hP1disj : ∀ x ∈ [y0, y1], x ∉ chains0.flatten := fun x hx hfl => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact (mem_sdiff.mp hm0).2 (hset0 ▸ List.mem_toFinset.mpr hfl)
    · exact (mem_sdiff.mp hm1).2 (hset0 ▸ List.mem_toFinset.mpr hfl)
  obtain ⟨chains1, hcp1, hlen1, hfl1, hmem1, _, ⟨c1, hc1, _, _, hc1_2⟩⟩ :=
    cliqueChainPartition_merge hcp0 (by omega) hij1 hP1sp hP1mem (List.cons_ne_nil _ _) hP1disj
      (hi1 ▸ mem_singleton_self a1) (hj1 ▸ mem_singleton_self b1)
      (mem_filter.mp ha1).2.symm (mem_filter.mp hb1f).2
  have hid1 := cliqueChainPartition_internal_identity hcp1
  obtain ⟨k1, hk1, rfl⟩ := List.getElem_of_mem hc1
  have hI1_0 : (chainInternals Q chains1).card = 0 := by
    have hns1 : 1 ≤ ((univ : Finset (Fin chains1.length)).filter fun i => 2 ≤ chains1[i].length).card :=
      card_pos.mpr ⟨⟨k1, hk1⟩, mem_filter.mpr ⟨mem_univ _, hc1_2⟩⟩
    omega
  have h3_2 : 3 ≤ ((Q.filter (G.Adj y2)) \ chainInternals Q chains1).card := by
    have h1 := card_sdiff_add_card_inter (Q.filter (G.Adj y2)) (chainInternals Q chains1)
    have h2 := card_le_card (inter_subset_right (s₁ := Q.filter (G.Adj y2)) (s₂ := chainInternals Q chains1))
    unfold degIn at hd2; omega
  obtain ⟨i2, j2, a2, b2, hij2, ha2, hb2, hi2, hj2⟩ :=
    cliqueChainPartition_pick_two hcp1 (filter_subset _ _) h3_2
  have hne_02 : y0 ≠ y2 := by simp only [List.nodup_cons, List.mem_cons, not_or] at hnd; exact hnd.1.2.1
  have hne_12 : y1 ≠ y2 := by simp only [List.nodup_cons, List.mem_cons, not_or] at hnd; exact hnd.2.1.1
  have hne_03 : y0 ≠ y3 := by simp only [List.nodup_cons, List.mem_cons, not_or] at hnd; exact hnd.1.2.2.1
  have hne_13 : y1 ≠ y3 := by simp only [List.nodup_cons, List.mem_cons, not_or] at hnd; exact hnd.2.1.2.1
  have hne_23 : y2 ≠ y3 := by simp only [List.nodup_cons, List.mem_cons, not_or] at hnd; exact hnd.2.2.1.1
  have hP2disj : ∀ x ∈ [y2], x ∉ chains1.flatten := fun x hx hfl => by
    rw [List.mem_singleton.mp hx, hmem1] at hfl
    rcases hfl with h0 | h1
    · exact (mem_sdiff.mp hm2).2 (hset0 ▸ List.mem_toFinset.mpr h0)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
      rcases h1 with h | h; exact hne_02 h.symm; exact hne_12 h.symm
  obtain ⟨chains2, hcp2, hlen2, hfl2, hmem2, _, ⟨c2, hc2, _, _, hc2_2⟩⟩ :=
    cliqueChainPartition_merge hcp1 (by omega) hij2
      ⟨List.nodup_singleton y2, List.isChain_singleton y2⟩
      (fun x hx => by rw [List.mem_singleton.mp hx]; exact (mem_sdiff.mp hm2).1)
      (List.cons_ne_nil _ _) hP2disj hi2 hj2 (mem_filter.mp ha2).2.symm (mem_filter.mp hb2).2
  have hid2 := cliqueChainPartition_internal_identity hcp2
  obtain ⟨k2, hk2, rfl⟩ := List.getElem_of_mem hc2
  have hI2_le1 : (chainInternals Q chains2).card ≤ 1 := by
    have hns2 : 1 ≤ ((univ : Finset (Fin chains2.length)).filter fun i => 2 ≤ chains2[i].length).card :=
      card_pos.mpr ⟨⟨k2, hk2⟩, mem_filter.mpr ⟨mem_univ _, hc2_2⟩⟩
    omega
  have h3_3 : 3 ≤ ((Q.filter (G.Adj y3)) \ chainInternals Q chains2).card := by
    have h1 := card_sdiff_add_card_inter (Q.filter (G.Adj y3)) (chainInternals Q chains2)
    have h2 := card_le_card (inter_subset_right (s₁ := Q.filter (G.Adj y3)) (s₂ := chainInternals Q chains2))
    unfold degIn at hd3; omega
  obtain ⟨i3, j3, a3, b3, hij3, ha3, hb3, hi3, hj3⟩ :=
    cliqueChainPartition_pick_two hcp2 (filter_subset _ _) h3_3
  have hP3disj : ∀ x ∈ [y3], x ∉ chains2.flatten := fun x hx hfl => by
    rw [List.mem_singleton.mp hx, hmem2] at hfl
    rcases hfl with h1 | h2
    · rw [hmem1] at h1
      rcases h1 with h0 | h1'
      · exact (mem_sdiff.mp hm3).2 (hset0 ▸ List.mem_toFinset.mpr h0)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1'
        rcases h1' with h | h; exact hne_03 h.symm; exact hne_13 h.symm
    · exact hne_23 (List.mem_singleton.mp h2).symm
  obtain ⟨chains3, hcp3, _, hfl3, _, _, _⟩ :=
    cliqueChainPartition_merge hcp2 (by omega) hij3
      ⟨List.nodup_singleton y3, List.isChain_singleton y3⟩
      (fun x hx => by rw [List.mem_singleton.mp hx]; exact (mem_sdiff.mp hm3).1)
      (List.cons_ne_nil _ _) hP3disj hi3 hj3 (mem_filter.mp ha3).2.symm (mem_filter.mp hb3).2
  have hL12 : chains3.flatten.length = 12 := by
    simp only [List.length_cons, List.length_nil] at hfl3 hfl2 hfl1; omega
  obtain ⟨C, hinj, hmem, hadj, _⟩ := cliqueChainPartition_to_cycle hclique hcp3 (by omega)
  exact hno12 (hL12 ▸ ⟨C, hinj, hmem, hadj⟩)

/-- Helper: 4 distinct vertices in `S \ Q` each seeing `≥ 4` vertices of `Q` (`K_8`) give a
    12-cycle whenever either `5 ≤ deg_Q(a3)` or `∃ q0 ∈ N_Q(a0) \ N_Q(a3)`. -/
lemma k8_insert_four_indep_non_twins [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S Q : Finset V} (hQS : Q ⊆ S) (hQ8 : Q.card = 8)
    (hclique : ∀ u ∈ Q, ∀ v ∈ Q, u ≠ v → G.Adj u v) (hno12 : ¬ HasCycleIn G S 12)
    {a0 a1 a2 a3 : V} (hnd : [a0, a1, a2, a3].Nodup)
    (hm0 : a0 ∈ S \ Q) (hm1 : a1 ∈ S \ Q) (hm2 : a2 ∈ S \ Q) (hm3 : a3 ∈ S \ Q)
    (hd0 : 4 ≤ degIn G Q a0) (hd1 : 4 ≤ degIn G Q a1)
    (hd2 : 4 ≤ degIn G Q a2) (hd3 : 4 ≤ degIn G Q a3)
    (hsep : 5 ≤ degIn G Q a3 ∨ ∃ q0 ∈ Q, G.Adj a0 q0 ∧ ¬ G.Adj a3 q0) : False := by
  let chains0 := Q.toList.map (fun q => [q])
  obtain ⟨hcp0, hlen0, hfl0, hset0⟩ := cliqueChainPartition_init (G := G) hQS (by omega : 2 ≤ Q.card)
  obtain ⟨q0, hq0Q, hq0a0, hq0_spec⟩ :
      ∃ q0 ∈ Q, G.Adj a0 q0 ∧ (5 ≤ degIn G Q a3 ∨ ¬ G.Adj a3 q0) := by
    rcases hsep with h5 | ⟨q0, hq0Q, h0, hn3⟩
    · obtain ⟨q0, hq0⟩ := card_pos.mp (by unfold degIn at hd0; omega : 0 < (Q.filter (G.Adj a0)).card)
      exact ⟨q0, (mem_filter.mp hq0).1, (mem_filter.mp hq0).2, Or.inl h5⟩
    · exact ⟨q0, hq0Q, h0, Or.inr hn3⟩
  have hrem0 : 0 < ((Q.filter (G.Adj a0)).erase q0).card := by
    rw [card_erase_of_mem (mem_filter.mpr ⟨hq0Q, hq0a0⟩)]; unfold degIn at hd0; omega
  obtain ⟨q1, hq1⟩ := card_pos.mp hrem0
  have hq01 : q0 ≠ q1 := (mem_erase.mp hq1).1.symm
  have hq1f := mem_of_mem_erase hq1
  obtain ⟨i0, hi0⟩ := cliqueChainPartition_init_ends hq0Q
  obtain ⟨j0, hj0⟩ := cliqueChainPartition_init_ends (mem_filter.mp hq1f).1
  have hij0 : i0 ≠ j0 := fun h => hq01 (by
    have h1 : q0 ∈ chainEnds chains0[j0] := h ▸ (hi0 ▸ mem_singleton_self q0)
    rw [hj0, mem_singleton] at h1; exact h1)
  have hP0disj : ∀ x ∈ [a0], x ∉ chains0.flatten := fun x hx hfl => by
    rw [List.mem_singleton.mp hx] at hfl; exact (mem_sdiff.mp hm0).2 (hset0 ▸ List.mem_toFinset.mpr hfl)
  obtain ⟨chains1, hcp1, hlen1, hfl1, hmem1, _, ⟨c1, hc1, hq0_c1, _, hc1_2⟩⟩ :=
    cliqueChainPartition_merge hcp0 (by omega) hij0
      ⟨List.nodup_singleton a0, List.isChain_singleton a0⟩
      (fun x hx => by rw [List.mem_singleton.mp hx]; exact (mem_sdiff.mp hm0).1)
      (List.cons_ne_nil _ _) hP0disj
      (hi0 ▸ mem_singleton_self q0) (hj0 ▸ mem_singleton_self q1)
      hq0a0.symm (mem_filter.mp hq1f).2
  have hq0_ns1 : ∃ c ∈ chains1, q0 ∈ c ∧ 2 ≤ c.length := ⟨c1, hc1, hq0_c1, hc1_2⟩
  have hI1_0 : (chainInternals Q chains1).card = 0 := by
    have hid1 := cliqueChainPartition_internal_identity hcp1
    obtain ⟨k1, hk1, rfl⟩ := List.getElem_of_mem hc1
    have hns1 : 1 ≤ ((univ : Finset (Fin chains1.length)).filter fun i => 2 ≤ chains1[i].length).card :=
      card_pos.mpr ⟨⟨k1, hk1⟩, mem_filter.mpr ⟨mem_univ _, hc1_2⟩⟩
    omega
  have h3_1 : 3 ≤ ((Q.filter (G.Adj a1)) \ chainInternals Q chains1).card := by
    have h1 := card_sdiff_add_card_inter (Q.filter (G.Adj a1)) (chainInternals Q chains1)
    have h2 := card_le_card (inter_subset_right (s₁ := Q.filter (G.Adj a1)) (s₂ := chainInternals Q chains1))
    unfold degIn at hd1; omega
  obtain ⟨i1, j1, u1, v1, hij1, hu1, hv1, hi1, hj1⟩ :=
    cliqueChainPartition_pick_two hcp1 (filter_subset _ _) h3_1
  have hne01 : a0 ≠ a1 := by simp only [List.nodup_cons, List.mem_cons, not_or] at hnd; exact hnd.1.1
  have hne02 : a0 ≠ a2 := by simp only [List.nodup_cons, List.mem_cons, not_or] at hnd; exact hnd.1.2.1
  have hne03 : a0 ≠ a3 := by simp only [List.nodup_cons, List.mem_cons, not_or] at hnd; exact hnd.1.2.2.1
  have hne12 : a1 ≠ a2 := by simp only [List.nodup_cons, List.mem_cons, not_or] at hnd; exact hnd.2.1.1
  have hne13 : a1 ≠ a3 := by simp only [List.nodup_cons, List.mem_cons, not_or] at hnd; exact hnd.2.1.2.1
  have hne23 : a2 ≠ a3 := by simp only [List.nodup_cons, List.mem_cons, not_or] at hnd; exact hnd.2.2.1.1
  have hP1disj : ∀ x ∈ [a1], x ∉ chains1.flatten := fun x hx hfl => by
    rw [List.mem_singleton.mp hx, hmem1] at hfl
    rcases hfl with h0 | h1
    · exact (mem_sdiff.mp hm1).2 (hset0 ▸ List.mem_toFinset.mpr h0)
    · exact hne01 (List.mem_singleton.mp h1).symm
  obtain ⟨chains2, hcp2, hlen2, hfl2, hmem2, hpres2, _⟩ :=
    cliqueChainPartition_merge hcp1 (by omega) hij1
      ⟨List.nodup_singleton a1, List.isChain_singleton a1⟩
      (fun x hx => by rw [List.mem_singleton.mp hx]; exact (mem_sdiff.mp hm1).1)
      (List.cons_ne_nil _ _) hP1disj hi1 hj1 (mem_filter.mp hu1).2.symm (mem_filter.mp hv1).2
  have hq0_ns2 : ∃ c ∈ chains2, q0 ∈ c ∧ 2 ≤ c.length := hpres2 q0 hq0_ns1
  have hI2_le1 : (chainInternals Q chains2).card ≤ 1 := by
    have hid2 := cliqueChainPartition_internal_identity hcp2
    obtain ⟨c2, hc2, _, hc2_2⟩ := hq0_ns2
    obtain ⟨k2, hk2, rfl⟩ := List.getElem_of_mem hc2
    have hns2 : 1 ≤ ((univ : Finset (Fin chains2.length)).filter fun i => 2 ≤ chains2[i].length).card :=
      card_pos.mpr ⟨⟨k2, hk2⟩, mem_filter.mpr ⟨mem_univ _, hc2_2⟩⟩
    omega
  have h3_2 : 3 ≤ ((Q.filter (G.Adj a2)) \ chainInternals Q chains2).card := by
    have h1 := card_sdiff_add_card_inter (Q.filter (G.Adj a2)) (chainInternals Q chains2)
    have h2 := card_le_card (inter_subset_right (s₁ := Q.filter (G.Adj a2)) (s₂ := chainInternals Q chains2))
    unfold degIn at hd2; omega
  obtain ⟨i2, j2, u2, v2, hij2, hu2, hv2, hi2, hj2⟩ :=
    cliqueChainPartition_pick_two hcp2 (filter_subset _ _) h3_2
  have hP2disj : ∀ x ∈ [a2], x ∉ chains2.flatten := fun x hx hfl => by
    rw [List.mem_singleton.mp hx, hmem2] at hfl
    rcases hfl with h1 | h2
    · rw [hmem1] at h1
      rcases h1 with h0 | h0'
      · exact (mem_sdiff.mp hm2).2 (hset0 ▸ List.mem_toFinset.mpr h0)
      · exact hne02 (List.mem_singleton.mp h0').symm
    · exact hne12 (List.mem_singleton.mp h2).symm
  obtain ⟨chains3, hcp3, hlen3, hfl3, hmem3, hpres3, _⟩ :=
    cliqueChainPartition_merge hcp2 (by omega) hij2
      ⟨List.nodup_singleton a2, List.isChain_singleton a2⟩
      (fun x hx => by rw [List.mem_singleton.mp hx]; exact (mem_sdiff.mp hm2).1)
      (List.cons_ne_nil _ _) hP2disj hi2 hj2 (mem_filter.mp hu2).2.symm (mem_filter.mp hv2).2
  have hq0_ns3 : ∃ c ∈ chains3, q0 ∈ c ∧ 2 ≤ c.length := hpres3 q0 hq0_ns2
  obtain ⟨i3, j3, u3, v3, hij3, hu3, hv3, hi3, hj3⟩ :
      ∃ (i3 j3 : Fin chains3.length) (u3 v3 : V),
        i3 ≠ j3 ∧ u3 ∈ Q.filter (G.Adj a3) ∧ v3 ∈ Q.filter (G.Adj a3) ∧
        u3 ∈ chainEnds chains3[i3] ∧ v3 ∈ chainEnds chains3[j3] := by
    rcases hq0_spec with h5 | hn3
    · have hI3_le2 : (chainInternals Q chains3).card ≤ 2 := by
        have hid3 := cliqueChainPartition_internal_identity hcp3
        obtain ⟨c3, hc3, _, hc3_2⟩ := hq0_ns3
        obtain ⟨k3, hk3, rfl⟩ := List.getElem_of_mem hc3
        have hns3 : 1 ≤ ((univ : Finset (Fin chains3.length)).filter fun i => 2 ≤ chains3[i].length).card :=
          card_pos.mpr ⟨⟨k3, hk3⟩, mem_filter.mpr ⟨mem_univ _, hc3_2⟩⟩
        omega
      have h3_3 : 3 ≤ ((Q.filter (G.Adj a3)) \ chainInternals Q chains3).card := by
        have h1 := card_sdiff_add_card_inter (Q.filter (G.Adj a3)) (chainInternals Q chains3)
        have h2 := card_le_card (inter_subset_right (s₁ := Q.filter (G.Adj a3)) (s₂ := chainInternals Q chains3))
        unfold degIn at h5; omega
      exact cliqueChainPartition_pick_two hcp3 (filter_subset _ _) h3_3
    · exact cliqueChainPartition_pick_two_avoiding hcp3 (by omega) (filter_subset _ _) hd3
        hq0Q (fun h => hn3 (mem_filter.mp h).2) hq0_ns3
  have hP3disj : ∀ x ∈ [a3], x ∉ chains3.flatten := fun x hx hfl => by
    rw [List.mem_singleton.mp hx, hmem3] at hfl
    rcases hfl with h2 | h3
    · rw [hmem2] at h2
      rcases h2 with h1 | h1'
      · rw [hmem1] at h1
        rcases h1 with h0 | h0'
        · exact (mem_sdiff.mp hm3).2 (hset0 ▸ List.mem_toFinset.mpr h0)
        · exact hne03 (List.mem_singleton.mp h0').symm
      · exact hne13 (List.mem_singleton.mp h1').symm
    · exact hne23 (List.mem_singleton.mp h3).symm
  obtain ⟨chains4, hcp4, _, hfl4, _, _, _⟩ :=
    cliqueChainPartition_merge hcp3 (by omega) hij3
      ⟨List.nodup_singleton a3, List.isChain_singleton a3⟩
      (fun x hx => by rw [List.mem_singleton.mp hx]; exact (mem_sdiff.mp hm3).1)
      (List.cons_ne_nil _ _) hP3disj hi3 hj3 (mem_filter.mp hu3).2.symm (mem_filter.mp hv3).2
  have hL12 : chains4.flatten.length = 12 := by
    simp only [List.length_cons, List.length_nil] at hfl4 hfl3 hfl2 hfl1; omega
  obtain ⟨C, hinj, hmem, hadj, _⟩ := cliqueChainPartition_to_cycle hclique hcp4 (by omega)
  exact hno12 (hL12 ▸ ⟨C, hinj, hmem, hadj⟩)

/-- **Four-Vertex Twin Lemma (Section 1.5.2):** Inside a `C_{12}`-free graph on `S` containing a
    clique `Q` of order `8`, any 4-vertex subset `X ⊆ S \ Q` where every vertex has degree `≥ 4`
    in `Q ∪ X` and at least one vertex has `≥ 4` neighbors in `Q` must be independent and share a
    common 4-element neighborhood `U4 ⊆ Q`. -/
lemma k8_four_vertex_twins [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S Q X : Finset V} (hQS : Q ⊆ S) (hQ8 : Q.card = 8)
    (hclique : ∀ u ∈ Q, ∀ v ∈ Q, u ≠ v → G.Adj u v) (hno12 : ¬ HasCycleIn G S 12)
    (hXsub : X ⊆ S \ Q) (hX4 : X.card = 4)
    (hXdeg : ∀ v ∈ X, 4 ≤ degIn G (Q ∪ X) v)
    (hv0 : ∃ v0 ∈ X, 4 ≤ degIn G Q v0) :
    (∀ u ∈ X, ∀ v ∈ X, ¬ G.Adj u v) ∧
    ∃ U4 : Finset V, U4 ⊆ Q ∧ U4.card = 4 ∧ ∀ v ∈ X, Q.filter (G.Adj v) = U4 := by
  have hQX_disj : Disjoint Q X := Disjoint.mono_right hXsub disjoint_sdiff_self_right
  have hdeg_split : ∀ v ∈ X, 4 ≤ degIn G Q v + degIn G X v := fun v hv => by
    have h1 := hXdeg v hv
    have h2 : degIn G (Q ∪ X) v = degIn G Q v + degIn G X v := by
      unfold degIn
      rw [filter_union, card_union_of_disjoint (hQX_disj.mono (filter_subset _ _) (filter_subset _ _))]
    omega
  -- Helper: extract the remaining 2 elements of a 2-element Finset.
  have hcard4_enum : ∀ a b : V, a ∈ X → b ∈ X → a ≠ b →
      ∃ c d : V, X = {a, b, c, d} ∧ [a, b, c, d].Nodup := by
    intro a b ha hb hab
    have hrem : ((X.erase a).erase b).card = 2 := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hab.symm, hb⟩), card_erase_of_mem ha, hX4]
    obtain ⟨c, d, hcd, hEq⟩ := card_eq_two.mp hrem
    have hc_in : c ∈ (X.erase a).erase b := hEq ▸ mem_insert_self _ _
    have hd_in : d ∈ (X.erase a).erase b := hEq ▸ mem_insert_of_mem (mem_singleton_self _)
    have hcb := (mem_erase.mp hc_in).1; have hca := (mem_erase.mp (mem_of_mem_erase hc_in)).1
    have hdb := (mem_erase.mp hd_in).1; have hda := (mem_erase.mp (mem_of_mem_erase hd_in)).1
    refine ⟨c, d, ?_, by simp [hab, hca.symm, hda.symm, hcb.symm, hdb.symm, hcd]⟩
    ext x; simp only [mem_insert, mem_singleton]
    constructor
    · intro hx
      by_cases hxa : x = a
      · exact Or.inl hxa
      · by_cases hxb : x = b
        · exact Or.inr (Or.inl hxb)
        · have hxrem : x ∈ ({c, d} : Finset V) := hEq ▸ mem_erase.mpr ⟨hxb, mem_erase.mpr ⟨hxa, hx⟩⟩
          rcases mem_insert.mp hxrem with rfl | hxd
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr (mem_singleton.mp hxd)))
    · rintro (rfl | rfl | rfl | rfl)
      · exact ha
      · exact hb
      · exact mem_of_mem_erase (mem_of_mem_erase hc_in)
      · exact mem_of_mem_erase (mem_of_mem_erase hd_in)
  by_cases hindep : ∀ u ∈ X, ∀ v ∈ X, ¬ G.Adj u v
  · refine ⟨hindep, ?_⟩
    have hdegQ4 : ∀ v ∈ X, 4 ≤ degIn G Q v := fun v hv => by
      have h0 : degIn G X v = 0 := by
        unfold degIn; rw [card_eq_zero, filter_eq_empty_iff]
        intro u hu; exact hindep v hv u hu
      have := hdeg_split v hv; omega
    -- First show no vertex in `X` has `5 ≤ degIn G Q v`.
    have hdegQ_le4 : ∀ v ∈ X, degIn G Q v ≤ 4 := by
      intro v hv
      by_contra h5; push Not at h5
      obtain ⟨a0, ha0⟩ := card_pos.mp (by rw [card_erase_of_mem hv, hX4]; omega : 0 < (X.erase v).card)
      obtain ⟨a1, a2, hXeq, hnd⟩ := hcard4_enum a0 v (mem_of_mem_erase ha0) hv (mem_erase.mp ha0).1
      have hnd' : [a0, a1, a2, v].Nodup := by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true] at hnd ⊢
        tauto
      have hm : ∀ x ∈ ({a0, a1, a2, v} : Finset V), x ∈ X := fun x hx => by
        rw [hXeq]; simp only [mem_insert, mem_singleton] at hx ⊢; tauto
      exact k8_insert_four_indep_non_twins hQS hQ8 hclique hno12 hnd'
        (hXsub (hm a0 (by simp))) (hXsub (hm a1 (by simp)))
        (hXsub (hm a2 (by simp))) (hXsub (hm v (by simp)))
        (hdegQ4 a0 (hm a0 (by simp))) (hdegQ4 a1 (hm a1 (by simp)))
        (hdegQ4 a2 (hm a2 (by simp))) (hdegQ4 v (hm v (by simp))) (Or.inl h5)
    obtain ⟨x0, hx0⟩ := card_pos.mp (by omega : 0 < X.card)
    let U4 := Q.filter (G.Adj x0)
    have hU4_card : U4.card = 4 := by
      have h1 := hdegQ4 x0 hx0; have h2 := hdegQ_le4 x0 hx0; unfold degIn at h1 h2; dsimp only [U4]; omega
    refine ⟨U4, filter_subset _ _, hU4_card, fun v hv => ?_⟩
    by_contra hne
    have hvx0 : v ≠ x0 := fun h => hne (h ▸ rfl)
    have hv_card : (Q.filter (G.Adj v)).card = 4 := by
      have h1 := hdegQ4 v hv; have h2 := hdegQ_le4 v hv; unfold degIn at h1 h2; omega
    have hnot_sub : ¬ U4 ⊆ Q.filter (G.Adj v) := fun hsub =>
      hne (eq_of_subset_of_card_le hsub (by omega)).symm
    obtain ⟨q0, hq0⟩ := Finset.sdiff_nonempty.mpr hnot_sub
    have hq0Q : q0 ∈ Q := (mem_filter.mp (mem_sdiff.mp hq0).1).1
    have hq0x0 : G.Adj x0 q0 := (mem_filter.mp (mem_sdiff.mp hq0).1).2
    have hq0nv : ¬ G.Adj v q0 := fun h => (mem_sdiff.mp hq0).2 (mem_filter.mpr ⟨hq0Q, h⟩)
    obtain ⟨a1, a2, hXeq, hnd⟩ := hcard4_enum x0 v hx0 hv hvx0.symm
    have hnd' : [x0, a1, a2, v].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true] at hnd ⊢
      tauto
    have hm : ∀ x ∈ ({x0, a1, a2, v} : Finset V), x ∈ X := fun x hx => by
      rw [hXeq]; simp only [mem_insert, mem_singleton] at hx ⊢; tauto
    exact (k8_insert_four_indep_non_twins hQS hQ8 hclique hno12 hnd'
      (hXsub (hm x0 (by simp))) (hXsub (hm a1 (by simp)))
      (hXsub (hm a2 (by simp))) (hXsub (hm v (by simp)))
      (hdegQ4 x0 (hm x0 (by simp))) (hdegQ4 a1 (hm a1 (by simp)))
      (hdegQ4 a2 (hm a2 (by simp))) (hdegQ4 v (hm v (by simp)))
      (Or.inr ⟨q0, hq0Q, hq0x0, hq0nv⟩)).elim
  · exfalso
    -- `X` has at least one edge! Split on 4-path / 3-path / matching-or-single-edge!
    by_cases hP4 : ∃ y0 y1 y2 y3 : V, X = {y0, y1, y2, y3} ∧ [y0, y1, y2, y3].Nodup ∧
        G.Adj y0 y1 ∧ G.Adj y1 y2 ∧ G.Adj y2 y3
    · obtain ⟨y0, y1, y2, y3, hXeq, hnd, h01, h12, h23⟩ := hP4
      have hm : ∀ x ∈ [y0, y1, y2, y3], x ∈ X := fun x hx => by
        rw [hXeq]; simp only [List.mem_cons, List.not_mem_nil, or_false, mem_insert, mem_singleton] at hx ⊢; exact hx
      have hdegQ1 : ∀ x ∈ X, 1 ≤ degIn G Q x := fun x hx => by
        have h1 := hdeg_split x hx
        have h2 := degIn_le_card_sub_one G X hx
        omega
      by_cases hdist_ends : ∃ a ∈ Q, ∃ b ∈ Q, a ≠ b ∧ G.Adj a y0 ∧ G.Adj y3 b
      · obtain ⟨a, haQ, b, hbQ, hab, hay0, hy3b⟩ := hdist_ends
        exact k8_insert_one_path4 hQS hQ8 hclique hno12 (P := [y0, y1, y2, y3])
          ⟨hnd, List.isChain_cons_cons.mpr ⟨h01, List.isChain_cons_cons.mpr ⟨h12,
            List.isChain_cons_cons.mpr ⟨h23, List.isChain_singleton y3⟩⟩⟩⟩
          (fun x hx => hXsub (hm x hx)) rfl haQ hbQ hab (List.cons_ne_nil _ _) hay0 hy3b
      · -- Both `N_Q(y0)` and `N_Q(y3)` have card `1` (the same singleton), so `deg_X(y0) = deg_X(y3) = 3`!
        have hy0_degQ1 : degIn G Q y0 = 1 := by
          have h1 := hdegQ1 y0 (hm y0 (by simp))
          have h3 := hdegQ1 y3 (hm y3 (by simp))
          by_contra hne1
          obtain ⟨b, hb⟩ := card_pos.mp (by unfold degIn at h3; omega : 0 < (Q.filter (G.Adj y3)).card)
          have hrem : 0 < ((Q.filter (G.Adj y0)).erase b).card := by
            by_cases h : b ∈ Q.filter (G.Adj y0)
            · rw [card_erase_of_mem h]; unfold degIn at h1 hne1; omega
            · rw [erase_eq_of_notMem h]; unfold degIn at h1 hne1; omega
          obtain ⟨a, ha⟩ := card_pos.mp hrem
          exact hdist_ends ⟨a, (mem_filter.mp (mem_of_mem_erase ha)).1, b, (mem_filter.mp hb).1,
            (mem_erase.mp ha).1, (mem_filter.mp (mem_of_mem_erase ha)).2.symm, (mem_filter.mp hb).2⟩
        have hy3_degQ1 : degIn G Q y3 = 1 := by
          have h1 := hdegQ1 y0 (hm y0 (by simp))
          have h3 := hdegQ1 y3 (hm y3 (by simp))
          by_contra hne1
          obtain ⟨a, ha⟩ := card_pos.mp (by unfold degIn at h1; omega : 0 < (Q.filter (G.Adj y0)).card)
          have hrem : 0 < ((Q.filter (G.Adj y3)).erase a).card := by
            by_cases h : a ∈ Q.filter (G.Adj y3)
            · rw [card_erase_of_mem h]; unfold degIn at h3 hne1; omega
            · rw [erase_eq_of_notMem h]; unfold degIn at h3 hne1; omega
          obtain ⟨b, hb⟩ := card_pos.mp hrem
          exact hdist_ends ⟨a, (mem_filter.mp ha).1, b, (mem_filter.mp (mem_of_mem_erase hb)).1,
            (mem_erase.mp hb).1.symm, (mem_filter.mp ha).2.symm, (mem_filter.mp (mem_of_mem_erase hb)).2⟩
        have hy0_univ : ∀ z ∈ X.erase y0, G.Adj y0 z := by
          have h3 : 3 ≤ (X.filter (G.Adj y0)).card := by have := hdeg_split y0 (hm y0 (by simp)); unfold degIn at *; omega
          have hsub : X.filter (G.Adj y0) ⊆ X.erase y0 := fun z hz =>
            mem_erase.mpr ⟨(mem_filter.mp hz).2.ne.symm, (mem_filter.mp hz).1⟩
          have hEq : X.filter (G.Adj y0) = X.erase y0 :=
            eq_of_subset_of_card_le hsub (by rw [card_erase_of_mem (hm y0 (by simp)), hX4]; omega)
          intro z hz; exact (mem_filter.mp (hEq ▸ hz)).2
        have hy3_univ : ∀ z ∈ X.erase y3, G.Adj y3 z := by
          have h3 : 3 ≤ (X.filter (G.Adj y3)).card := by have := hdeg_split y3 (hm y3 (by simp)); unfold degIn at *; omega
          have hsub : X.filter (G.Adj y3) ⊆ X.erase y3 := fun z hz =>
            mem_erase.mpr ⟨(mem_filter.mp hz).2.ne.symm, (mem_filter.mp hz).1⟩
          have hEq : X.filter (G.Adj y3) = X.erase y3 :=
            eq_of_subset_of_card_le hsub (by rw [card_erase_of_mem (hm y3 (by simp)), hX4]; omega)
          intro z hz; exact (mem_filter.mp (hEq ▸ hz)).2
        obtain ⟨v, hvX, hv4⟩ := hv0
        have hv_ne0 : v ≠ y0 := fun h => by rw [h] at hv4; omega
        have hv_ne3 : v ≠ y3 := fun h => by rw [h] at hv4; omega
        have hv12 : v = y1 ∨ v = y2 := by
          rw [hXeq] at hvX; simp only [mem_insert, mem_singleton] at hvX
          rcases hvX with h | h | h | h
          · exact (hv_ne0 h).elim
          · exact Or.inl h
          · exact Or.inr h
          · exact (hv_ne3 h).elim
        have hnd_u : y0 ≠ y1 ∧ y0 ≠ y2 ∧ y0 ≠ y3 ∧ y1 ≠ y2 ∧ y1 ≠ y3 ∧ y2 ≠ y3 := by
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true] at hnd
          exact ⟨hnd.1.1, hnd.1.2.1, hnd.1.2.2, hnd.2.1.1, hnd.2.1.2, hnd.2.2⟩
        rcases hv12 with hvy1 | hvy2
        · rw [hvy1] at hv4
          have h02 : G.Adj y0 y2 := hy0_univ y2 (mem_erase.mpr ⟨hnd_u.2.1.symm, hm y2 (by simp)⟩)
          obtain ⟨b, hb⟩ := card_pos.mp (by unfold degIn at hy3_degQ1; omega : 0 < (Q.filter (G.Adj y3)).card)
          have hrem : 0 < ((Q.filter (G.Adj y1)).erase b).card := by
            by_cases h : b ∈ Q.filter (G.Adj y1)
            · rw [card_erase_of_mem h]; unfold degIn at hv4; omega
            · rw [erase_eq_of_notMem h]; unfold degIn at hv4; omega
          obtain ⟨a, ha⟩ := card_pos.mp hrem
          have hnd' : [y1, y0, y2, y3].Nodup := by
            simp [hnd_u.1.symm, hnd_u.2.1, hnd_u.2.2.1, hnd_u.2.2.2.1, hnd_u.2.2.2.2.1, hnd_u.2.2.2.2.2]
          exact k8_insert_one_path4 hQS hQ8 hclique hno12 (P := [y1, y0, y2, y3])
            ⟨hnd', List.isChain_cons_cons.mpr ⟨h01.symm, List.isChain_cons_cons.mpr ⟨h02,
              List.isChain_cons_cons.mpr ⟨h23, List.isChain_singleton y3⟩⟩⟩⟩
            (fun x hx => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                            rcases hx with rfl | rfl | rfl | rfl <;> exact hXsub (hm _ (by simp)))
            rfl (mem_filter.mp (mem_of_mem_erase ha)).1 (mem_filter.mp hb).1 (mem_erase.mp ha).1
            (List.cons_ne_nil _ _) (mem_filter.mp (mem_of_mem_erase ha)).2.symm (mem_filter.mp hb).2
        · rw [hvy2] at hv4
          have h31 : G.Adj y3 y1 := hy3_univ y1 (mem_erase.mpr ⟨hnd_u.2.2.2.2.1, hm y1 (by simp)⟩)
          obtain ⟨b, hb⟩ := card_pos.mp (by unfold degIn at hy0_degQ1; omega : 0 < (Q.filter (G.Adj y0)).card)
          have hrem : 0 < ((Q.filter (G.Adj y2)).erase b).card := by
            by_cases h : b ∈ Q.filter (G.Adj y2)
            · rw [card_erase_of_mem h]; unfold degIn at hv4; omega
            · rw [erase_eq_of_notMem h]; unfold degIn at hv4; omega
          obtain ⟨a, ha⟩ := card_pos.mp hrem
          have hnd' : [y2, y3, y1, y0].Nodup := by
            simp [hnd_u.1.symm, hnd_u.2.1.symm, hnd_u.2.2.1.symm, hnd_u.2.2.2.1.symm, hnd_u.2.2.2.2.1.symm, hnd_u.2.2.2.2.2]
          exact k8_insert_one_path4 hQS hQ8 hclique hno12 (P := [y2, y3, y1, y0])
            ⟨hnd', List.isChain_cons_cons.mpr ⟨h23, List.isChain_cons_cons.mpr ⟨h31,
              List.isChain_cons_cons.mpr ⟨h01.symm, List.isChain_singleton y0⟩⟩⟩⟩
            (fun x hx => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                            rcases hx with rfl | rfl | rfl | rfl <;> exact hXsub (hm _ (by simp)))
            rfl (mem_filter.mp (mem_of_mem_erase ha)).1 (mem_filter.mp hb).1 (mem_erase.mp ha).1
            (List.cons_ne_nil _ _) (mem_filter.mp (mem_of_mem_erase ha)).2.symm (mem_filter.mp hb).2
    · by_cases hP3 : ∃ y0 y1 y2 y3 : V, X = {y0, y1, y2, y3} ∧ [y0, y1, y2, y3].Nodup ∧
          G.Adj y0 y1 ∧ G.Adj y1 y2
      · obtain ⟨y0, y1, y2, y3, hXeq, hnd, h01, h12⟩ := hP3
        have hm : ∀ x ∈ [y0, y1, y2, y3], x ∈ X := fun x hx => by
          rw [hXeq]; simp only [List.mem_cons, List.not_mem_nil, or_false, mem_insert, mem_singleton] at hx ⊢; exact hx
        have hnd_u : y0 ≠ y1 ∧ y0 ≠ y2 ∧ y0 ≠ y3 ∧ y1 ≠ y2 ∧ y1 ≠ y3 ∧ y2 ≠ y3 := by
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true] at hnd
          exact ⟨hnd.1.1, hnd.1.2.1, hnd.1.2.2, hnd.2.1.1, hnd.2.1.2, hnd.2.2⟩
        have hn30 : ¬ G.Adj y3 y0 := fun h30 => hP4 ⟨y3, y0, y1, y2, by
          rw [hXeq]; ext x; simp only [mem_insert, mem_singleton]; tauto,
          by simp [hnd_u.1, hnd_u.2.1, hnd_u.2.2.1.symm, hnd_u.2.2.2.1, hnd_u.2.2.2.2.1.symm, hnd_u.2.2.2.2.2.symm],
          h30, h01, h12⟩
        have hn23 : ¬ G.Adj y2 y3 := fun h23 => hP4 ⟨y0, y1, y2, y3, hXeq, hnd, h01, h12, h23⟩
        have hd0 : 2 ≤ degIn G Q y0 := by
          have hsub : X.filter (G.Adj y0) ⊆ ({y1, y2} : Finset V) := fun z hz => by
            have hzX := (mem_filter.mp hz).1; have hadj := (mem_filter.mp hz).2
            rw [hXeq] at hzX; simp only [mem_insert, mem_singleton] at hzX ⊢
            rcases hzX with rfl | rfl | rfl | rfl
            · exact (hadj.ne rfl).elim
            · exact Or.inl rfl
            · exact Or.inr rfl
            · exact (hn30 hadj.symm).elim
          have hle : degIn G X y0 ≤ 2 := (card_le_card hsub).trans card_le_two
          have := hdeg_split y0 (hm y0 (by simp)); omega
        have hd2 : 2 ≤ degIn G Q y2 := by
          have hsub : X.filter (G.Adj y2) ⊆ ({y0, y1} : Finset V) := fun z hz => by
            have hzX := (mem_filter.mp hz).1; have hadj := (mem_filter.mp hz).2
            rw [hXeq] at hzX; simp only [mem_insert, mem_singleton] at hzX ⊢
            rcases hzX with rfl | rfl | rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr rfl
            · exact (hadj.ne rfl).elim
            · exact (hn23 hadj).elim
          have hle : degIn G X y2 ≤ 2 := (card_le_card hsub).trans card_le_two
          have := hdeg_split y2 (hm y2 (by simp)); omega
        have hd3 : 3 ≤ degIn G Q y3 := by
          have hsub : X.filter (G.Adj y3) ⊆ ({y1} : Finset V) := fun z hz => by
            have hzX := (mem_filter.mp hz).1; have hadj := (mem_filter.mp hz).2
            rw [hXeq] at hzX; simp only [mem_insert, mem_singleton] at hzX ⊢
            rcases hzX with rfl | rfl | rfl | rfl
            · exact (hn30 hadj).elim
            · rfl
            · exact (hn23 hadj.symm).elim
            · exact (hadj.ne rfl).elim
          have hle : degIn G X y3 ≤ 1 := (card_le_card hsub).trans (by simp)
          have := hdeg_split y3 (hm y3 (by simp)); omega
        obtain ⟨a1, ha1⟩ := card_pos.mp (by unfold degIn at hd0; omega : 0 < (Q.filter (G.Adj y0)).card)
        have hrem1 : 0 < ((Q.filter (G.Adj y2)).erase a1).card := by
          by_cases h : a1 ∈ Q.filter (G.Adj y2)
          · rw [card_erase_of_mem h]; unfold degIn at hd2; omega
          · rw [erase_eq_of_notMem h]; unfold degIn at hd2; omega
        obtain ⟨b1, hb1⟩ := card_pos.mp hrem1
        have hab1 : a1 ≠ b1 := (mem_erase.mp hb1).1.symm
        have hb1f := mem_of_mem_erase hb1
        have hrem2 : 0 < ((Q.filter (G.Adj y3) \ {a1, b1})).card := by
          have h1 := card_sdiff_add_card_inter (Q.filter (G.Adj y3)) ({a1, b1} : Finset V)
          have h2 : (Q.filter (G.Adj y3) ∩ ({a1, b1} : Finset V)).card ≤ 2 :=
            (card_le_card inter_subset_right).trans card_le_two
          unfold degIn at hd3; omega
        obtain ⟨a2, ha2⟩ := card_pos.mp hrem2
        have ha2f := (mem_sdiff.mp ha2).1
        have ha2_ne : a2 ≠ a1 ∧ a2 ≠ b1 := by
          have h := (mem_sdiff.mp ha2).2; simp only [mem_insert, mem_singleton, not_or] at h; exact h
        have hrem3 : 0 < ((Q.filter (G.Adj y3)).erase a2).card := by
          rw [card_erase_of_mem ha2f]; unfold degIn at hd3; omega
        obtain ⟨b2, hb2⟩ := card_pos.mp hrem3
        have hab2 : a2 ≠ b2 := (mem_erase.mp hb2).1.symm
        have hb2f := mem_of_mem_erase hb2
        have hnd3 : [y0, y1, y2].Nodup := by
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true] at hnd ⊢; tauto
        have hdisj12 : ∀ x ∈ [y0, y1, y2], x ∉ [y3] := fun x hx h3 => by
          rw [List.mem_singleton.mp h3] at hx
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true] at hnd hx
          rcases hx with h | h | h
          · exact hnd.1.2.2 h.symm
          · exact hnd.2.1.2 h.symm
          · exact hnd.2.2 h.symm
        exact k8_insert_two_paths hQS hQ8 hclique hno12 (P1 := [y0, y1, y2]) (P2 := [y3])
          ⟨hnd3, List.isChain_cons_cons.mpr ⟨h01, List.isChain_cons_cons.mpr ⟨h12, List.isChain_singleton y2⟩⟩⟩
          ⟨List.nodup_singleton y3, List.isChain_singleton y3⟩
          (fun x hx => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                          rcases hx with rfl | rfl | rfl <;> exact hXsub (hm _ (by simp)))
          (fun x hx => by rw [List.mem_singleton.mp hx]; exact hXsub (hm y3 (by simp)))
          (List.cons_ne_nil _ _) (List.cons_ne_nil _ _) hdisj12 rfl
          (mem_filter.mp ha1).1 (mem_filter.mp hb1f).1 hab1
          (mem_filter.mp ha2f).1 (mem_filter.mp hb2f).1 hab2 ha2_ne
          (mem_filter.mp ha1).2.symm (mem_filter.mp hb1f).2
          (mem_filter.mp ha2f).2.symm (mem_filter.mp hb2f).2
      · -- No 3-path in `X`, and at least one edge `y0 - y1`!
        push Not at hindep
        obtain ⟨y0, hy0, y1, hy1, h01⟩ := hindep
        obtain ⟨y2, y3, hXeq, hnd⟩ := hcard4_enum y0 y1 hy0 hy1 h01.ne
        have hm : ∀ x ∈ [y0, y1, y2, y3], x ∈ X := fun x hx => by
          rw [hXeq]; simp only [List.mem_cons, List.not_mem_nil, or_false, mem_insert, mem_singleton] at hx ⊢; exact hx
        -- No edges between `{y0, y1}` and `{y2, y3}` (else a 3-path exists)!
        have hn_cross : ∀ a ∈ ({y0, y1} : Finset V), ∀ b ∈ ({y2, y3} : Finset V), ¬ G.Adj a b := by
          intro a ha b hb hab
          have hnd_unp : y0 ≠ y1 ∧ y0 ≠ y2 ∧ y0 ≠ y3 ∧ y1 ≠ y2 ∧ y1 ≠ y3 ∧ y2 ≠ y3 := by
            simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true] at hnd; tauto
          rcases mem_insert.mp ha with ha0 | ha1 <;> rcases mem_insert.mp hb with hb0 | hb1
          · rw [ha0, hb0] at hab
            exact hP3 ⟨y1, y0, y2, y3, by rw [hXeq]; ext z; simp only [mem_insert, mem_singleton]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp),
              by simp [hnd_unp.1.symm, hnd_unp.2.2.2.1, hnd_unp.2.2.2.2.1, hnd_unp.2.1, hnd_unp.2.2.1, hnd_unp.2.2.2.2.2],
              h01.symm, hab⟩
          · rw [ha0, mem_singleton.mp hb1] at hab
            exact hP3 ⟨y1, y0, y3, y2, by rw [hXeq]; ext z; simp only [mem_insert, mem_singleton]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp),
              by simp [hnd_unp.1.symm, hnd_unp.2.2.2.2.1, hnd_unp.2.2.2.1, hnd_unp.2.2.1, hnd_unp.2.1, hnd_unp.2.2.2.2.2.symm],
              h01.symm, hab⟩
          · rw [mem_singleton.mp ha1, hb0] at hab
            exact hP3 ⟨y0, y1, y2, y3, hXeq, hnd, h01, hab⟩
          · rw [mem_singleton.mp ha1, mem_singleton.mp hb1] at hab
            exact hP3 ⟨y0, y1, y3, y2, by rw [hXeq]; ext z; simp only [mem_insert, mem_singleton]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp),
              by simp [hnd_unp.1, hnd_unp.2.2.1, hnd_unp.2.1, hnd_unp.2.2.2.2.1, hnd_unp.2.2.2.1, hnd_unp.2.2.2.2.2.symm],
              h01, hab⟩
        have hd0 : 3 ≤ degIn G Q y0 := by
          have hsub : X.filter (G.Adj y0) ⊆ ({y1} : Finset V) := fun z hz => by
            have hzX := (mem_filter.mp hz).1; have hadj := (mem_filter.mp hz).2
            rw [hXeq] at hzX; simp only [mem_insert, mem_singleton] at hzX ⊢
            rcases hzX with h | h | h | h
            · exact (hadj.ne h.symm).elim
            · exact h
            · rw [h] at hadj; exact (hn_cross y0 (mem_insert_self _ _) y2 (mem_insert_self _ _) hadj).elim
            · rw [h] at hadj; exact (hn_cross y0 (mem_insert_self _ _) y3 (mem_insert_of_mem (mem_singleton_self _)) hadj).elim
          have hle : degIn G X y0 ≤ 1 := (card_le_card hsub).trans (by simp)
          have := hdeg_split y0 (hm y0 (by simp)); omega
        have hd1 : 3 ≤ degIn G Q y1 := by
          have hsub : X.filter (G.Adj y1) ⊆ ({y0} : Finset V) := fun z hz => by
            have hzX := (mem_filter.mp hz).1; have hadj := (mem_filter.mp hz).2
            rw [hXeq] at hzX; simp only [mem_insert, mem_singleton] at hzX ⊢
            rcases hzX with h | h | h | h
            · exact h
            · exact (hadj.ne h.symm).elim
            · rw [h] at hadj; exact (hn_cross y1 (mem_insert_of_mem (mem_singleton_self _)) y2 (mem_insert_self _ _) hadj).elim
            · rw [h] at hadj; exact (hn_cross y1 (mem_insert_of_mem (mem_singleton_self _)) y3 (mem_insert_of_mem (mem_singleton_self _)) hadj).elim
          have hle : degIn G X y1 ≤ 1 := (card_le_card hsub).trans (by simp)
          have := hdeg_split y1 (hm y1 (by simp)); omega
        by_cases h23 : G.Adj y2 y3
        · have hd2 : 3 ≤ degIn G Q y2 := by
            have hsub : X.filter (G.Adj y2) ⊆ ({y3} : Finset V) := fun z hz => by
              have hzX := (mem_filter.mp hz).1; have hadj := (mem_filter.mp hz).2
              rw [hXeq] at hzX; simp only [mem_insert, mem_singleton] at hzX ⊢
              rcases hzX with h | h | h | h
              · rw [h] at hadj; exact (hn_cross y0 (mem_insert_self _ _) y2 (mem_insert_self _ _) hadj.symm).elim
              · rw [h] at hadj; exact (hn_cross y1 (mem_insert_of_mem (mem_singleton_self _)) y2 (mem_insert_self _ _) hadj.symm).elim
              · exact (hadj.ne h.symm).elim
              · exact h
            have hle : degIn G X y2 ≤ 1 := (card_le_card hsub).trans (by simp)
            have := hdeg_split y2 (hm y2 (by simp)); omega
          have hd3 : 3 ≤ degIn G Q y3 := by
            have hsub : X.filter (G.Adj y3) ⊆ ({y2} : Finset V) := fun z hz => by
              have hzX := (mem_filter.mp hz).1; have hadj := (mem_filter.mp hz).2
              rw [hXeq] at hzX; simp only [mem_insert, mem_singleton] at hzX ⊢
              rcases hzX with h | h | h | h
              · rw [h] at hadj; exact (hn_cross y0 (mem_insert_self _ _) y3 (mem_insert_of_mem (mem_singleton_self _)) hadj.symm).elim
              · rw [h] at hadj; exact (hn_cross y1 (mem_insert_of_mem (mem_singleton_self _)) y3 (mem_insert_of_mem (mem_singleton_self _)) hadj.symm).elim
              · exact h
              · exact (hadj.ne h.symm).elim
            have hle : degIn G X y3 ≤ 1 := (card_le_card hsub).trans (by simp)
            have := hdeg_split y3 (hm y3 (by simp)); omega
          obtain ⟨a1, ha1⟩ := card_pos.mp (by unfold degIn at hd0; omega : 0 < (Q.filter (G.Adj y0)).card)
          have hrem1 : 0 < ((Q.filter (G.Adj y1)).erase a1).card := by
            by_cases h : a1 ∈ Q.filter (G.Adj y1)
            · rw [card_erase_of_mem h]; unfold degIn at hd1; omega
            · rw [erase_eq_of_notMem h]; unfold degIn at hd1; omega
          obtain ⟨b1, hb1⟩ := card_pos.mp hrem1
          have hab1 : a1 ≠ b1 := (mem_erase.mp hb1).1.symm
          have hb1f := mem_of_mem_erase hb1
          have hrem2 : 0 < ((Q.filter (G.Adj y2) \ {a1, b1})).card := by
            have h1 := card_sdiff_add_card_inter (Q.filter (G.Adj y2)) ({a1, b1} : Finset V)
            have h2 : (Q.filter (G.Adj y2) ∩ ({a1, b1} : Finset V)).card ≤ 2 :=
              (card_le_card inter_subset_right).trans card_le_two
            unfold degIn at hd2; omega
          obtain ⟨a2, ha2⟩ := card_pos.mp hrem2
          have ha2f := (mem_sdiff.mp ha2).1
          have ha2_ne : a2 ≠ a1 ∧ a2 ≠ b1 := by
            have h := (mem_sdiff.mp ha2).2; simp only [mem_insert, mem_singleton, not_or] at h; exact h
          have hrem3 : 0 < ((Q.filter (G.Adj y3)).erase a2).card := by
            by_cases h : a2 ∈ Q.filter (G.Adj y3)
            · rw [card_erase_of_mem h]; unfold degIn at hd3; omega
            · rw [erase_eq_of_notMem h]; unfold degIn at hd3; omega
          obtain ⟨b2, hb2⟩ := card_pos.mp hrem3
          have hab2 : a2 ≠ b2 := (mem_erase.mp hb2).1.symm
          have hb2f := mem_of_mem_erase hb2
          have hdisj12 : ∀ x ∈ [y0, y1], x ∉ [y2, y3] := fun x hx1 hx2 => by
            simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true] at hnd hx1 hx2
            rcases hx1 with rfl | rfl <;> rcases hx2 with h | h <;> tauto
          exact k8_insert_two_paths hQS hQ8 hclique hno12 (P1 := [y0, y1]) (P2 := [y2, y3])
            ⟨by simp [h01.ne], List.isChain_cons_cons.mpr ⟨h01, List.isChain_singleton y1⟩⟩
            ⟨by simp [h23.ne], List.isChain_cons_cons.mpr ⟨h23, List.isChain_singleton y3⟩⟩
            (fun x hx => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                            rcases hx with rfl | rfl <;> exact hXsub (hm _ (by simp)))
            (fun x hx => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                            rcases hx with rfl | rfl <;> exact hXsub (hm _ (by simp)))
            (List.cons_ne_nil _ _) (List.cons_ne_nil _ _) hdisj12 rfl
            (mem_filter.mp ha1).1 (mem_filter.mp hb1f).1 hab1
            (mem_filter.mp ha2f).1 (mem_filter.mp hb2f).1 hab2 ha2_ne
            (mem_filter.mp ha1).2.symm (mem_filter.mp hb1f).2
            (mem_filter.mp ha2f).2.symm (mem_filter.mp hb2f).2
        · -- `¬ G.Adj y2 y3`: `y2, y3` are isolated in `X`!
          have hd2 : 4 ≤ degIn G Q y2 := by
            have h0 : degIn G X y2 = 0 := by
              unfold degIn; rw [card_eq_zero, filter_eq_empty_iff]
              intro z hz hadj; rw [hXeq] at hz; simp only [mem_insert, mem_singleton] at hz
              rcases hz with h | h | h | h
              · rw [h] at hadj; exact hn_cross y0 (mem_insert_self _ _) y2 (mem_insert_self _ _) hadj.symm
              · rw [h] at hadj; exact hn_cross y1 (mem_insert_of_mem (mem_singleton_self _)) y2 (mem_insert_self _ _) hadj.symm
              · exact hadj.ne h.symm
              · rw [h] at hadj; exact h23 hadj
            have := hdeg_split y2 (hm y2 (by simp)); omega
          have hd3 : 4 ≤ degIn G Q y3 := by
            have h0 : degIn G X y3 = 0 := by
              unfold degIn; rw [card_eq_zero, filter_eq_empty_iff]
              intro z hz hadj; rw [hXeq] at hz; simp only [mem_insert, mem_singleton] at hz
              rcases hz with h | h | h | h
              · rw [h] at hadj; exact hn_cross y0 (mem_insert_self _ _) y3 (mem_insert_of_mem (mem_singleton_self _)) hadj.symm
              · rw [h] at hadj; exact hn_cross y1 (mem_insert_of_mem (mem_singleton_self _)) y3 (mem_insert_of_mem (mem_singleton_self _)) hadj.symm
              · rw [h] at hadj; exact h23 hadj.symm
              · exact hadj.ne h.symm
            have := hdeg_split y3 (hm y3 (by simp)); omega
          exact k8_insert_edge_two_isolates hQS hQ8 hclique hno12 hnd
            (hXsub (hm y0 (by simp))) (hXsub (hm y1 (by simp)))
            (hXsub (hm y2 (by simp))) (hXsub (hm y3 (by simp))) h01 hd0 hd1 hd2 hd3

/-- **Section 1.5.2 `K_8`-Twin Lemma:** If `Q ⊆ S` is an 8-clique in a `C_{12}`-free graph `G`
    on `S` (`12 ≤ S.card`) with `IsDegDeletion G S Q 4` and `edgeCountIn G S = 4 * S.card - 4`,
    then there exists a 4-subset `U4 ⊆ Q` such that `S \ Q` is independent and sends no edges to
    `Q \ U4`. -/
theorem k8_twin_of_deg4_equality [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S Q : Finset V} (hS12 : 12 ≤ S.card) (hQ8 : Q.card = 8)
    (hclique : ∀ u ∈ Q, ∀ v ∈ Q, u ≠ v → G.Adj u v)
    (hdel : IsDegDeletion G S Q 4) (hE : edgeCountIn G S = 4 * S.card - 4)
    (hno12 : ¬ HasCycleIn G S 12) :
    ∃ U4 : Finset V, U4 ⊆ Q ∧ U4.card = 4 ∧
      (∀ x ∈ S \ Q, ∀ y ∈ S \ Q, ¬ G.Adj x y) ∧
      (∀ x ∈ S \ Q, ∀ y ∈ Q \ U4, ¬ G.Adj x y) := by
  obtain ⟨hQS, ord, hnd, hmem, hdeg⟩ := hdel
  have hord_len : ord.length = S.card - 8 := by
    have hto : ord.toFinset = S \ Q := by ext x; simp [hmem]
    have hadd := card_sdiff_add_card_eq_card hQS
    rw [← List.toFinset_card_of_nodup hnd, hto, hQ8] at *; omega
  have hEQ : edgeCountIn G Q = 28 := by
    have h2 := two_mul_edgeCountIn_eq_sum_degIn G Q
    have hdeg7 : ∀ u ∈ Q, degIn G Q u = 7 := fun u hu => by
      have hEq : Q.filter (G.Adj u) = Q.erase u := by
        ext v; simp only [mem_filter, mem_erase]
        exact ⟨fun ⟨hv, hadj⟩ => ⟨hadj.ne.symm, hv⟩, fun ⟨hne, hv⟩ => ⟨hv, hclique u hu v hv hne.symm⟩⟩
      unfold degIn; rw [hEq, card_erase_of_mem hu, hQ8]
    rw [sum_congr rfl hdeg7, sum_const, smul_eq_mul, hQ8] at h2; omega
  -- Exact equality at EVERY step of `ord`: `degIn G (Q ∪ (ord.take k).toFinset) ord[k] = 4`!
  let stepDeg : ℕ → ℕ := fun i =>
    if hi : i < ord.length then degIn G (Q ∪ (ord.take i).toFinset) (ord[i]'hi) else 0
  have hstep_sum : ∀ k : ℕ, k ≤ ord.length →
      edgeCountIn G (Q ∪ (ord.take k).toFinset) = 28 + ∑ i ∈ Finset.range k, stepDeg i := by
    intro k
    induction k with
    | zero => intro _; simp [hEQ]
    | succ k' ih =>
      intro hk
      have htake_eq : (ord.take (k' + 1)).toFinset = insert (ord[k']'(by omega)) (ord.take k').toFinset := by
        rw [List.take_succ_eq_append_getElem (by omega), List.toFinset_append, List.toFinset_cons,
          List.toFinset_nil, union_comm, insert_empty_eq, singleton_union]
      have hnotmem : ord[k']'(by omega) ∉ Q ∪ (ord.take k').toFinset := by
        rw [mem_union, List.mem_toFinset]; push Not
        refine ⟨(mem_sdiff.mp ((hmem _).mp (List.getElem_mem _))).2, fun h => ?_⟩
        obtain ⟨j, hj, heq⟩ := List.getElem_of_mem h
        have hjlt : j < k' := by simp at hj; omega
        rw [List.getElem_take] at heq
        have hinj := (List.nodup_iff_injective_getElem.mp hnd)
          (a₁ := ⟨j, by omega⟩) (a₂ := ⟨k', by omega⟩) heq
        have hv := congrArg (Fin.val : Fin ord.length → ℕ) hinj; dsimp only at hv; omega
      rw [htake_eq, union_insert, edgeCountIn_insert G hnotmem, ih (by omega), Finset.sum_range_succ]
      have hsk : stepDeg k' = degIn G (Q ∪ (ord.take k').toFinset) (ord[k']'(by omega)) :=
        dite_eq_left (by omega)
      omega
  have hfull : Q ∪ (ord.take ord.length).toFinset = S := by
    rw [List.take_length]; ext x; simp only [mem_union, List.mem_toFinset, hmem, mem_sdiff]
    constructor
    · rintro (h | ⟨h, _⟩); exact hQS h; exact h
    · intro hx; by_cases h : x ∈ Q; exact Or.inl h; exact Or.inr ⟨hx, h⟩
  have hdeg_le4 : ∀ i : ℕ, (hi : i < ord.length) → stepDeg i ≤ 4 := fun i hi => by
    dsimp only [stepDeg]; rw [dite_eq_left hi, degIn_congr_dec G _ (Classical.decRel G.Adj)]; exact hdeg ⟨i, hi⟩
  have hdeg_eq4 : ∀ i : ℕ, (hi : i < ord.length) → degIn G (Q ∪ (ord.take i).toFinset) (ord[i]'hi) = 4 := by
    have htot := hstep_sum ord.length (le_refl _)
    rw [hfull] at htot
    intro i hi
    have hsi : stepDeg i = degIn G (Q ∪ (ord.take i).toFinset) (ord[i]'hi) := dite_eq_left hi
    by_contra hne
    have hlt : stepDeg i < 4 := by have := hdeg_le4 i hi; omega
    have hsum_lt : ∑ j ∈ Finset.range ord.length, stepDeg j < 4 * ord.length := by
      have hsplit := (add_sum_erase (Finset.range ord.length) stepDeg (Finset.mem_range.mpr hi)).symm
      have hrest : ∑ j ∈ (Finset.range ord.length).erase i, stepDeg j ≤ 4 * (ord.length - 1) := by
        calc ∑ j ∈ (Finset.range ord.length).erase i, stepDeg j
            ≤ ∑ _j ∈ (Finset.range ord.length).erase i, 4 :=
              sum_le_sum fun j hj => hdeg_le4 j (Finset.mem_range.mp (mem_of_mem_erase hj))
          _ = ((Finset.range ord.length).erase i).card * 4 := by rw [sum_const, smul_eq_mul]
          _ = 4 * (ord.length - 1) := by
              rw [card_erase_of_mem (Finset.mem_range.mpr hi), card_range, mul_comm]
      have : 1 ≤ ord.length := by omega
      omega
    omega
  -- Base: first 4 vertices `ord[0..3]` are independent twins with common 4-set `U4 ⊆ Q`!
  have hord4 : 4 ≤ ord.length := by omega
  let X0 := (ord.take 4).toFinset
  have hX0_card : X0.card = 4 := by
    rw [List.toFinset_card_of_nodup (hnd.sublist (List.take_sublist 4 ord)), List.length_take]; omega
  have hX0_sub : X0 ⊆ S \ Q := fun x hx => (hmem x).mp (List.mem_of_mem_take (List.mem_toFinset.mp hx))
  have hX0_deg : ∀ v ∈ X0, 4 ≤ degIn G (Q ∪ X0) v := by
    intro v hv
    obtain ⟨k, hk, hget⟩ := List.getElem_of_mem (List.mem_toFinset.mp hv)
    have hk4 : k < 4 := by rw [List.length_take] at hk; omega
    rw [List.getElem_take] at hget
    have hsub : Q ∪ (ord.take k).toFinset ⊆ Q ∪ X0 := by
      intro z hz
      rcases mem_union.mp hz with h | h
      · exact mem_union_left _ h
      · apply mem_union_right
        rw [List.mem_toFinset] at h ⊢
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem h
        have hjk : j < k := by rw [List.length_take] at hj; omega
        rw [List.getElem_take]
        have : ord[j]'(by omega) = (ord.take 4)[j]'(by rw [List.length_take]; omega) := by rw [List.getElem_take]
        rw [this]; exact List.getElem_mem _
    have h4 := hdeg_eq4 k (by omega)
    rw [hget] at h4
    exact h4.symm.le.trans (degIn_mono_set G hsub v)
  have hv0_ex : ∃ v0 ∈ X0, 4 ≤ degIn G Q v0 := by
    refine ⟨ord[0]'(by omega), List.mem_toFinset.mpr ?_, ?_⟩
    · have : ord[0]'(by omega) = (ord.take 4)[0]'(by rw [List.length_take]; omega) := by rw [List.getElem_take]
      rw [this]; exact List.getElem_mem _
    · have h4 := hdeg_eq4 0 (by omega)
      simp only [List.take_zero, List.toFinset_nil, union_empty] at h4; omega
  obtain ⟨hX0_indep, U4, hU4Q, hU4card, hX0_twins⟩ :=
    k8_four_vertex_twins hQS hQ8 hclique hno12 hX0_sub hX0_card hX0_deg hv0_ex
  -- Inductively prove EVERY prefix `ord.take k` (`4 ≤ k ≤ ord.length`) consists of independent `U4`-twins!
  have hpref_twins : ∀ k : ℕ, 4 ≤ k → k ≤ ord.length →
      (∀ x ∈ (ord.take k).toFinset, ∀ y ∈ (ord.take k).toFinset, ¬ G.Adj x y) ∧
      (∀ x ∈ (ord.take k).toFinset, Q.filter (G.Adj x) = U4) := by
    intro k hk4
    induction k with
    | zero => omega
    | succ k' ih =>
      intro hk_le
      by_cases hk4' : k' < 4
      · have hk_eq : k' + 1 = 4 := by omega
        rw [hk_eq]; exact ⟨hX0_indep, hX0_twins⟩
      · obtain ⟨hind_prev, htw_prev⟩ := ih (by omega) (by omega)
        let Prev := (ord.take k').toFinset
        have hPrev_card : Prev.card = k' := by
          rw [List.toFinset_card_of_nodup (hnd.sublist (List.take_sublist k' ord)), List.length_take]; omega
        let w := ord[k']'(by omega)
        have hw_sd : w ∈ S \ Q := (hmem w).mp (List.getElem_mem _)
        have hw_not_Prev : w ∉ Prev := by
          intro h; obtain ⟨j, hj, heq⟩ := List.getElem_of_mem (List.mem_toFinset.mp h)
          have hjk : j < k' := by rw [List.length_take] at hj; omega
          rw [List.getElem_take] at heq
          have hinj := (List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨j, by omega⟩) (a₂ := ⟨k', by omega⟩) heq
          have := congrArg (Fin.val : Fin ord.length → ℕ) hinj; dsimp only at this; omega
        let B := Prev.filter (G.Adj w)
        have hw_deg4 : degIn G (Q ∪ Prev) w = 4 := hdeg_eq4 k' (by omega)
        have hB_le4 : B.card ≤ 4 := (degIn_mono_set G subset_union_right w).trans hw_deg4.le
        -- Rule out `B.card = 4` by the star argument (`[t1, w, t2]` + `[t3]`)!
        have hB_le3 : B.card ≤ 3 := by
          by_contra hgt
          have hB4 : B.card = 4 := by omega
          obtain ⟨t1, ht1, t2, ht2, h12⟩ := one_lt_card.mp (by omega : 1 < B.card)
          have hrem : 0 < ((B.erase t1).erase t2).card := by
            rw [card_erase_of_mem (mem_erase.mpr ⟨h12.symm, ht2⟩), card_erase_of_mem ht1, hB4]; omega
          obtain ⟨t3, ht3⟩ := card_pos.mp hrem
          have h32 := (mem_erase.mp ht3).1; have h31 := (mem_erase.mp (mem_of_mem_erase ht3)).1
          have ht3B := mem_of_mem_erase (mem_of_mem_erase ht3)
          have ht1P := (mem_filter.mp ht1).1; have hwt1 := (mem_filter.mp ht1).2
          have ht2P := (mem_filter.mp ht2).1; have hwt2 := (mem_filter.mp ht2).2
          have ht3P := (mem_filter.mp ht3B).1
          have hw_ne_t1 : w ≠ t1 := fun h => hw_not_Prev (h ▸ ht1P)
          have hw_ne_t2 : w ≠ t2 := fun h => hw_not_Prev (h ▸ ht2P)
          have hw_ne_t3 : w ≠ t3 := fun h => hw_not_Prev (h ▸ ht3P)
          -- Pick distinct `a1, b1 ∈ U4` and distinct `a2, b2 ∈ U4 \ {a1, b1}`!
          obtain ⟨a1, ha1, b1, hb1, hab1⟩ := one_lt_card.mp (by omega : 1 < U4.card)
          have hUrem : (U4 \ {a1, b1}).card = 2 := by
            have hsub : ({a1, b1} : Finset V) ⊆ U4 := fun q hq => by
              rcases mem_insert.mp hq with rfl | h; exact ha1; rw [mem_singleton.mp h]; exact hb1
            have hadd := card_sdiff_add_card_eq_card hsub
            rw [card_pair hab1, hU4card] at hadd; omega
          obtain ⟨a2, ha2, b2, hb2, hab2⟩ := one_lt_card.mp (by omega : 1 < (U4 \ {a1, b1}).card)
          have ha2U := (mem_sdiff.mp ha2).1; have hb2U := (mem_sdiff.mp hb2).1
          have ha2_ne : a2 ≠ a1 ∧ a2 ≠ b1 := by
            have h := (mem_sdiff.mp ha2).2; simp only [mem_insert, mem_singleton, not_or] at h; exact h
          have ht_adj : ∀ t ∈ Prev, ∀ q ∈ U4, G.Adj t q := fun t ht q hq =>
            (mem_filter.mp (htw_prev t ht ▸ hq)).2
          have hPrev_sd : ∀ t ∈ Prev, t ∈ S \ Q := fun t ht =>
            (hmem t).mp (List.mem_of_mem_take (List.mem_toFinset.mp ht))
          exact k8_insert_two_paths hQS hQ8 hclique hno12 (P1 := [t1, w, t2]) (P2 := [t3])
            ⟨by simp [hw_ne_t1.symm, h12, hw_ne_t2], List.isChain_cons_cons.mpr ⟨hwt1.symm,
              List.isChain_cons_cons.mpr ⟨hwt2, List.isChain_singleton t2⟩⟩⟩
            ⟨List.nodup_singleton t3, List.isChain_singleton t3⟩
            (fun x hx => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                            rcases hx with rfl | rfl | rfl; exact hPrev_sd _ ht1P; exact hw_sd; exact hPrev_sd _ ht2P)
            (fun x hx => by rw [List.mem_singleton.mp hx]; exact hPrev_sd t3 ht3P)
            (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)
            (fun x hx h3 => by rw [List.mem_singleton.mp h3] at hx
                               simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                               rcases hx with h | h | h; exact h31 h; exact hw_ne_t3 h.symm; exact h32 h)
            rfl (hU4Q ha1) (hU4Q hb1) hab1 (hU4Q ha2U) (hU4Q hb2U) hab2 ha2_ne
            (ht_adj t1 ht1P a1 ha1).symm (ht_adj t2 ht2P b1 hb1)
            (ht_adj t3 ht3P a2 ha2U).symm (ht_adj t3 ht3P b2 hb2U)
        -- Pick a 3-subset `T ⊆ Prev` containing `B` (`B ⊆ T`, `T.card = 3`), set `X := insert w T`!
        have hrem_need : 3 - B.card ≤ (Prev \ B).card := by
          have hadd := card_sdiff_add_card_eq_card (filter_subset (G.Adj w) Prev)
          dsimp only [B] at hadd ⊢; omega
        obtain ⟨E, hEsub, hEcard⟩ := exists_subset_card_eq hrem_need
        let T := B ∪ E
        have hBE_disj : Disjoint B E := Disjoint.mono_right hEsub disjoint_sdiff_self_right
        have hTcard : T.card = 3 := by rw [card_union_of_disjoint hBE_disj, hEcard]; omega
        have hTsub : T ⊆ Prev := union_subset (filter_subset _ _) (hEsub.trans sdiff_subset)
        let X := insert w T
        have hwNT : w ∉ T := fun h => hw_not_Prev (hTsub h)
        have hXcard : X.card = 4 := by rw [card_insert_of_notMem hwNT, hTcard]
        have hXsub : X ⊆ S \ Q := fun x hx => by
          rcases mem_insert.mp hx with rfl | hxT; exact hw_sd
          exact (hmem x).mp (List.mem_of_mem_take (List.mem_toFinset.mp (hTsub hxT)))
        have hXdeg : ∀ v ∈ X, 4 ≤ degIn G (Q ∪ X) v := by
          intro v hv
          rcases mem_insert.mp hv with rfl | hvT
          · have hsub_nbr : (Q ∪ Prev).filter (G.Adj w) ⊆ (Q ∪ X).filter (G.Adj w) := by
              intro z hz
              obtain ⟨hzQP, hwz⟩ := mem_filter.mp hz
              refine mem_filter.mpr ⟨?_, hwz⟩
              rcases mem_union.mp hzQP with hzQ | hzP
              · exact mem_union_left _ hzQ
              · exact mem_union_right _ (mem_insert_of_mem (mem_union_left _ (mem_filter.mpr ⟨hzP, hwz⟩)))
            have := card_le_card hsub_nbr
            unfold degIn at hw_deg4 ⊢; omega
          · have h4 : degIn G Q v = 4 := by unfold degIn; rw [htw_prev v (hTsub hvT), hU4card]
            exact h4.symm.le.trans (degIn_mono_set G subset_union_left v)
        obtain ⟨t0, ht0⟩ := card_pos.mp (by omega : 0 < T.card)
        have hv0_ex' : ∃ v0 ∈ X, 4 ≤ degIn G Q v0 :=
          ⟨t0, mem_insert_of_mem ht0, by unfold degIn; rw [htw_prev t0 (hTsub ht0), hU4card]⟩
        obtain ⟨hX_indep, U4', _, _, hX_twins⟩ :=
          k8_four_vertex_twins hQS hQ8 hclique hno12 hXsub hXcard hXdeg hv0_ex'
        have hU4'_eq : U4' = U4 := (hX_twins t0 (mem_insert_of_mem ht0)).symm.trans (htw_prev t0 (hTsub ht0))
        have hw_tw : Q.filter (G.Adj w) = U4 := (hX_twins w (mem_insert_self _ _)).trans hU4'_eq
        have hw_no_Prev : ∀ y ∈ Prev, ¬ G.Adj w y := fun y hy hwy =>
          hX_indep w (mem_insert_self _ _) y (mem_insert_of_mem (mem_union_left _ (mem_filter.mpr ⟨hy, hwy⟩))) hwy
        have htake_eq : (ord.take (k' + 1)).toFinset = insert w Prev := by
          rw [List.take_succ_eq_append_getElem (by omega), List.toFinset_append, List.toFinset_cons,
            List.toFinset_nil, union_comm, insert_empty_eq, singleton_union]
        rw [htake_eq]
        refine ⟨fun x hx y hy => ?_, fun x hx => ?_⟩
        · rcases mem_insert.mp hx with rfl | hxP <;> rcases mem_insert.mp hy with rfl | hyP
          · exact fun h => h.ne rfl
          · exact hw_no_Prev y hyP
          · exact fun h => hw_no_Prev x hxP h.symm
          · exact hind_prev x hxP y hyP
        · rcases mem_insert.mp hx with rfl | hxP
          · exact hw_tw
          · exact htw_prev x hxP
  obtain ⟨hind_all, htw_all⟩ := hpref_twins ord.length hord4 (le_refl _)
  have hord_toFinset : (ord.take ord.length).toFinset = S \ Q := by
    rw [List.take_length]; ext x; simp [hmem]
  rw [hord_toFinset] at hind_all htw_all
  refine ⟨U4, hU4Q, hU4card, hind_all, fun x hx y hy hadj => ?_⟩
  have hyU4 : y ∈ U4 := by
    rw [← htw_all x hx]; exact mem_filter.mpr ⟨(mem_sdiff.mp hy).1, hadj⟩
  exact (mem_sdiff.mp hy).2 hyU4

end Section15S1

end
end C1
