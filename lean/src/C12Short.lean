import C12Common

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
    convert hlast using 2; exact Fin.ext (by simp)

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
      convert hst using 2; omega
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
      convert hst using 2; omega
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
    exact (by convert hst using 2; omega : G.Adj _ _).symm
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
  · dsimp only [f]; rw [dif_pos (by omega)]
    rw [← List.head_eq_getElem hP1ne, hP1hd]
  · dsimp only [f]; rw [dif_neg (by omega)]
    congr 1; apply Fin.ext; dsimp only [a, m1]; omega
  · dsimp only [g]; rw [dif_pos (by omega)]
    congr 1; apply Fin.ext; dsimp only
    rw [Nat.sub_zero, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  · dsimp only [g]; rw [dif_neg (by omega)]
    have : P2[P2.length - 1 - (b - m2)]'(by omega) = P2.head hP2ne := by
      rw [List.head_eq_getElem]; congr 1; dsimp only [b, b2]; omega
    rw [this, hP2hd]
  · -- `f` adjacent
    intro r
    dsimp only [f]
    by_cases h1 : r.val + 1 ≤ a1
    · rw [dif_pos (by omega), dif_pos h1]
      exact List.isChain_iff_getElem.mp hP1sp.2 r.val (by omega)
    · by_cases h2 : r.val = a1
      · rw [dif_pos (by omega), dif_neg h1]
        have hPa : P1[r.val]'(by omega) = C ⟨i2, by omega⟩ := by
          have : P1[r.val]'(by omega) = P1.getLast hP1ne := by rw [List.getLast_eq_getElem]; congr 1
          rw [this, hP1last]
        rw [hPa]
        have hst := (hadj ⟨i2 - 1, by omega⟩).symm
        convert hst using 2
        · apply Fin.ext; dsimp only; rw [show i2 - 1 + 1 = i2 by omega, Nat.mod_eq_of_lt (by omega)]
        · apply Fin.ext; dsimp only; omega
      · rw [dif_neg (by omega), dif_neg h1]
        have hst := (hadj ⟨i2 - (r.val + 1 - a1), by omega⟩).symm
        convert hst using 2
        apply Fin.ext; dsimp only
        rw [show i2 - (r.val + 1 - a1) + 1 = i2 - (r.val - a1) by omega, Nat.mod_eq_of_lt (by omega)]
  · -- `g` adjacent
    intro r
    dsimp only [g]
    by_cases h1 : r.val + 1 ≤ m2
    · rw [dif_pos (by omega), dif_pos h1]
      have hst := (hadj ⟨(c + i1 - (r.val + 1)) % c, Nat.mod_lt _ (by omega)⟩).symm
      convert hst using 2
      apply Fin.ext; dsimp only
      rw [Nat.mod_add_mod]
      congr 1; omega
    · by_cases h2 : r.val = m2
      · rw [dif_pos (by omega), dif_neg h1]
        have hm2_mod : (c + i1 - r.val) % c = j2 := by
          rw [h2]; dsimp only [m2]; rw [show c + i1 - (c - j2 + i1) = j2 by omega, Nat.mod_eq_of_lt hj2]
        have hC : C ⟨(c + i1 - r.val) % c, Nat.mod_lt _ (by omega)⟩ = P2[P2.length - 1]'(by omega) := by
          rw [← List.getLast_eq_getElem hP2ne, hP2last]
          congr 1; exact Fin.ext hm2_mod
        rw [hC]
        have hst := (List.isChain_iff_getElem.mp hP2sp.2 (P2.length - 2) (by omega)).symm
        convert hst using 2 <;> omega
      · rw [dif_neg (by omega), dif_neg h1]
        have hst := (List.isChain_iff_getElem.mp hP2sp.2 (P2.length - 1 - (r.val + 1 - m2)) (by omega)).symm
        convert hst using 2; omega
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
private lemma path_of_addEdge_cycle {G : SimpleGraph V} {S : Finset V} {L : ℕ} (hL : 3 ≤ L)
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
private lemma path_cycle_bound_crossing [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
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
    · dsimp only [p1]; rw [dif_pos (by omega)]
    · dsimp only [p1]; rw [dif_neg (by dsimp only [a]; omega)]
    · dsimp only [p2]; rw [dif_pos rfl]
    · dsimp only [p2]; rw [dif_neg (by dsimp only [b]; omega)]
      congr 1; apply Fin.ext; dsimp only [b]; omega
    · intro r; dsimp only [p1]
      by_cases hr : r.val + 1 ≤ j0.val
      · rw [dif_pos (by omega), dif_pos hr]
        exact hfadj ⟨r.val, by omega⟩
      · rw [dif_pos (by dsimp only [a] at *; omega), dif_neg hr]
        have hr_eq : (⟨r.val, by omega⟩ : Fin m) = j0 := Fin.ext (by dsimp only [a] at *; have := r.isLt; omega)
        rw [hr_eq]; exact hj0_adj.symm
    · intro r; dsimp only [p2]
      by_cases hr : r.val = 0
      · rw [dif_pos hr, dif_neg (by omega)]
        have : (⟨i0.val + (r.val + 1) - 1, by omega⟩ : Fin m) = i0 := Fin.ext (by dsimp only; omega)
        rw [this]; exact hi0_adj
      · rw [dif_neg hr, dif_neg (by omega)]
        have hst := hfadj ⟨i0.val + r.val - 1, by dsimp only [b] at *; have := r.isLt; omega⟩
        convert hst using 2; apply Fin.ext; dsimp only; omega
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
private structure Detour {G : SimpleGraph V} (S : Finset V) {m : ℕ} (f : Fin m → V) where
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
private lemma exists_detour_crossing [DecidableEq V] {G : SimpleGraph V} {S : Finset V}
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
private def pathSeg {m : ℕ} (f : Fin m → V) (s t : ℕ) (hst : s ≤ t) (ht : t < m) : List V :=
  List.ofFn fun (i : Fin (t - s + 1)) => f ⟨s + i.val, by omega⟩

private lemma pathSeg_isSimplePath {G : SimpleGraph V} {m : ℕ} {f : Fin m → V}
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
    convert hst' using 2; apply Fin.ext; dsimp only; omega

private lemma mem_pathSeg_iff {m : ℕ} {f : Fin m → V}
    {s t : ℕ} (hst : s ≤ t) (ht : t < m) (x : V) :
    x ∈ pathSeg f s t hst ht ↔ ∃ r : Fin m, s ≤ r.val ∧ r.val ≤ t ∧ f r = x := by
  simp only [pathSeg, List.mem_ofFn]
  constructor
  · rintro ⟨i, rfl⟩; exact ⟨⟨s + i.val, by omega⟩, by dsimp only; omega, by dsimp only; omega, rfl⟩
  · rintro ⟨r, hlo, hhi, rfl⟩
    refine ⟨⟨r.val - s, by omega⟩, congrArg f (Fin.ext (by dsimp only; omega))⟩

private lemma mem_tail_ne_head {L : List V} (hnd : L.Nodup) (hne : L ≠ []) {x : V}
    (hx : x ∈ L.tail) : x ≠ L.head hne := by
  cases L with
  | nil => exact (hne rfl).elim
  | cons a t =>
    simp only [List.tail_cons, List.head_cons] at hx ⊢
    intro heq; exact (List.nodup_cons.mp hnd).1 (heq ▸ hx)

/-- Concatenate two simple paths `A` and `B` meeting ONLY at `A.getLast = B.head`. -/
private lemma concat_simplePath {G : SimpleGraph V} {A B : List V}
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
private lemma detour_chain_cycle [DecidableEq V] {G : SimpleGraph V} {S : Finset V}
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
          rw [dif_pos rfl]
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
          · right; dsimp only [prevEnd]; rw [dif_neg h1]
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
          concat_simplePath hWsp hseg_sp hWne hseg_ne (hWlast_eq.trans hseg_hd.symm) hW_disj_seg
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
          concat_simplePath hW1sp dr.hsp hW1ne dr.hne (hW1last.trans (hseg_last.trans dr.hhd.symm)) hW1_disj_dr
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
        · rw [dif_neg (by omega)]; exact hUlast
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
          rw [dif_neg (by omega)]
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
    concat_simplePath hWsp hsegF_sp hWne hsegF_ne (hWlast_eq.trans hsegF_hd.symm) hW_disj_segF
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
private lemma path_cycle_bound_noncrossing [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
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
    convert hst using 2; apply Fin.ext; dsimp only; omega⟩, rfl⟩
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
      dsimp only; rw [dif_pos hkm, mem_coe, mem_union, List.mem_toFinset, List.mem_toFinset]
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
      dsimp only at heq; rw [dif_pos hkm1, dif_pos hkm2] at heq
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
private lemma clique_ham_path [DecidableEq V] {G : SimpleGraph V} {R : Finset V}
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
      rw [if_pos hRne]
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
    simp only [chainEnds, dif_pos hine, mem_insert, mem_singleton] at ha; exact ha
  have hb_or : b = chains[j].head hjne ∨ b = chains[j].getLast hjne := by
    simp only [chainEnds, dif_pos hjne, mem_insert, mem_singleton] at hb; exact hb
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
        simp only [chainEnds, dif_pos hne_k, mem_insert, mem_singleton] at hqe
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
      simp only [chainEnds, dif_pos hine, mem_insert, mem_singleton] at hq
      rcases hq with rfl | rfl
      · exact mem_filter.mpr ⟨hihdQ, List.head_mem hine⟩
      · exact mem_filter.mpr ⟨hilastQ, List.getLast_mem hine⟩
    have hadd := card_sdiff_add_card_eq_card hends_sub
    have hends_card : (chainEnds chains[i]).card = if 2 ≤ chains[i].length then 2 else 1 := by
      simp only [chainEnds, dif_pos hine]
      by_cases h2 : 2 ≤ chains[i].length
      · rw [if_pos h2]
        have hne : chains[i].head hine ≠ chains[i].getLast hine := by
          intro heq
          rw [List.head_eq_getElem, List.getLast_eq_getElem] at heq
          have hinj := (List.nodup_iff_injective_getElem.mp hisp.1)
            (a₁ := ⟨0, by omega⟩) (a₂ := ⟨chains[i].length - 1, by omega⟩) heq
          have := congrArg (Fin.val : Fin chains[i].length → ℕ) hinj; dsimp only at this; omega
        exact card_pair hne
      · rw [if_neg h2]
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
      simp only [chainEnds, dif_pos hjne, Finset.mem_insert, Finset.mem_singleton]
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem haja
      left; rw [List.head_eq_getElem]; congr 1; omega
    have hja_ends_eq : chainEnds chains[ja] = {a} := by
      obtain ⟨_, _, hjne, _, _⟩ := hall chains[ja] (List.getElem_mem ja.isLt)
      have heq_hl : chains[ja].head hjne = chains[ja].getLast hjne := by
        rw [List.head_eq_getElem, List.getLast_eq_getElem]; congr 1; omega
      have ha_hd : a = chains[ja].head hjne := by
        obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem haja
        rw [List.head_eq_getElem]; congr 1; omega
      rw [chainEnds, dif_pos hjne, ← heq_hl, pair_eq_singleton, ← ha_hd]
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
private lemma cliqueChainPartition_init_ends [DecidableEq V] {Q : Finset V} {q : V} (hq : q ∈ Q) :
    let chains0 := Q.toList.map (fun w => [w])
    ∃ i : Fin chains0.length, chainEnds chains0[i] = {q} := by
  intro chains0
  obtain ⟨k, hk, hget⟩ := List.getElem_of_mem (Finset.mem_toList.mpr hq)
  have hk' : k < chains0.length := by rw [List.length_map]; exact hk
  refine ⟨⟨k, hk'⟩, ?_⟩
  have hc : chains0[k]'hk' = [q] := by simp [chains0, hget]
  change chainEnds (chains0[k]'hk') = {q}
  rw [hc, chainEnds, dif_pos (List.cons_ne_nil q [])]
  simp

/-- Helper: inserting 1 path of 4 vertices in `S \ Q` into `Q` (`K_8`) with distinct clique
    attachments gives a 12-cycle. -/
private lemma k8_insert_one_path4 [DecidableEq V] {G : SimpleGraph V} {S Q : Finset V}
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
private lemma k8_insert_two_paths [DecidableEq V] {G : SimpleGraph V} {S Q : Finset V}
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
        rw [chainEnds, dif_pos hrne, Finset.mem_insert, Finset.mem_singleton] at hr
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
      rw [chainEnds, dif_pos hne, Finset.mem_insert, Finset.mem_singleton] at hi2'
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
    rw [chainEnds, dif_pos hine, ← heq_hl, pair_eq_singleton, Finset.mem_singleton] at hi2 hj2'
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
private lemma k8_insert_edge_two_isolates [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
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
private lemma k8_insert_four_indep_non_twins [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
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
private lemma k8_four_vertex_twins [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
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
        dif_pos (by omega)
      omega
  have hfull : Q ∪ (ord.take ord.length).toFinset = S := by
    rw [List.take_length]; ext x; simp only [mem_union, List.mem_toFinset, hmem, mem_sdiff]
    constructor
    · rintro (h | ⟨h, _⟩); exact hQS h; exact h
    · intro hx; by_cases h : x ∈ Q; exact Or.inl h; exact Or.inr ⟨hx, h⟩
  have hdeg_le4 : ∀ i : ℕ, (hi : i < ord.length) → stepDeg i ≤ 4 := fun i hi => by
    dsimp only [stepDeg]; rw [dif_pos hi, degIn_congr_dec G _ (Classical.decRel G.Adj)]; exact hdeg ⟨i, hi⟩
  have hdeg_eq4 : ∀ i : ℕ, (hi : i < ord.length) → degIn G (Q ∪ (ord.take i).toFinset) (ord[i]'hi) = 4 := by
    have htot := hstep_sum ord.length (le_refl _)
    rw [hfull] at htot
    intro i hi
    have hsi : stepDeg i = degIn G (Q ∪ (ord.take i).toFinset) (ord[i]'hi) := dif_pos hi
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


/-! ## Section 2: Menger 2-Paths, Port Components, and Degree-4 Exterior (`Section 1.5.2`) -/

section Section15S2

variable {V : Type*}

/-- Shortcut any nonempty directed walk (for an arbitrary directed relation `R`) into a
    duplicate-free directed path with the same start and end. -/
private lemma dirWalk_to_simple {α : Type*} [DecidableEq α] {R : α → α → Prop} (L : List α)
    (hch : L.IsChain R) (hne : L ≠ []) :
    ∃ P : List α, P.Nodup ∧ P.IsChain R ∧ (∀ x ∈ P, x ∈ L) ∧
      ∃ hP : P ≠ [], P.head hP = L.head hne ∧ P.getLast hP = L.getLast hne := by
  induction hn : L.length using Nat.strong_induction_on generalizing L with
  | _ n ih =>
    subst hn
    by_cases hnd : L.Nodup
    · exact ⟨L, hnd, hch, fun _ hx => hx, hne, rfl, rfl⟩
    · have hdup : ∃ L1 L2 L3 : List α, ∃ x : α, L = L1 ++ x :: L2 ++ x :: L3 := by
        clear ih hch hne
        induction L with
        | nil => exact (hnd List.nodup_nil).elim
        | cons a t iht =>
          rw [List.nodup_cons] at hnd
          by_cases ha : a ∈ t
          · obtain ⟨L2, L3, rfl⟩ := List.append_of_mem ha
            exact ⟨[], L2, L3, a, by simp⟩
          · obtain ⟨L1, L2, L3, x, rfl⟩ := iht (fun ht => hnd ⟨ha, ht⟩)
            exact ⟨a :: L1, L2, L3, x, by simp⟩
      obtain ⟨L1, L2, L3, x, rfl⟩ := hdup
      let L' := L1 ++ x :: L3
      have hlen : L'.length < (L1 ++ x :: L2 ++ x :: L3).length := by simp [L']
      have hch' : L'.IsChain R := by
        have h1 : (L1 ++ x :: (L2 ++ x :: L3)).IsChain R := by simpa [List.append_assoc] using hch
        rw [List.isChain_append] at h1
        have h2 : (x :: L3).IsChain R := h1.2.1.suffix ⟨x :: L2, by simp⟩
        rw [List.isChain_append]
        refine ⟨h1.1, h2, fun a ha b hb => h1.2.2 a ha b (by simp only [List.head?_cons] at hb ⊢; exact hb)⟩
      have hne' : L' ≠ [] := by simp [L']
      obtain ⟨P, hnd', hchP, hsub, hPne, hhd, hlast⟩ := ih L'.length hlen L' hch' hne' rfl
      refine ⟨P, hnd', hchP, fun z hz => ?_, hPne, ?_, ?_⟩
      · have hz' := hsub z hz
        simp only [L', List.mem_append, List.mem_cons] at hz' ⊢
        rcases hz' with h | rfl | h
        · exact Or.inl (Or.inl h)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr h)
      · rw [hhd]; cases L1 <;> simp [L']
      · rw [hlast]
        have heq1 : (L1 ++ x :: L3).getLast hne' = (x :: L3).getLast (List.cons_ne_nil _ _) :=
          List.getLast_append_of_ne_nil _ (List.cons_ne_nil x L3)
        have heq2 : ((L1 ++ x :: L2) ++ x :: L3).getLast hne =
            (x :: L3).getLast (List.cons_ne_nil _ _) :=
          List.getLast_append_of_ne_nil _ (List.cons_ne_nil x L3)
        simp only [L']; exact heq1.trans heq2.symm

/-- Trace a directed functional graph (`outDeg ≤ 1`, `inDeg ≤ 1`) inside `S` from a source
    `s` (`inDeg s = 0`) to a terminal set `T` (`outDeg = 0`). -/
private lemma trace_functional_path [DecidableEq V] {G : SimpleGraph V} {S T : Finset V}
    {D : V → V → Prop}
    (hD_adj : ∀ u v, D u v → u ∈ S ∧ v ∈ S ∧ G.Adj u v)
    (hD_in : ∀ u1 u2 v, D u1 v → D u2 v → u1 = u2)
    (hD_step : ∀ u ∈ S, (∃ w, D w u) → u ∉ T → ∃ v, D u v)
    {s : V} (hsS : s ∈ S) (hs_in : ∀ w, ¬ D w s) (hs_out : ∃ v, D s v) :
    ∃ L : List V, IsSimplePath G L ∧ (∀ x ∈ L, x ∈ S) ∧ 2 ≤ L.length ∧
      (∀ i : ℕ, ∀ hi : i + 1 < L.length, D (L[i]'(by omega)) (L[i + 1]'hi)) ∧
      ∃ h : L ≠ [], L.head h = s ∧ L.getLast h ∈ T := by
  -- Build by strong induction on `S.card - pref.length`!
  have hgrow : ∀ k : ℕ, ∀ pref : List V, (hne : pref ≠ []) →
      pref.Nodup → (∀ x ∈ pref, x ∈ S) → pref.head hne = s →
      (∀ i : ℕ, ∀ hi : i + 1 < pref.length, D (pref[i]'(by omega)) (pref[i + 1]'hi)) →
      2 ≤ pref.length →
      S.card - pref.length ≤ k →
      ∃ L : List V, IsSimplePath G L ∧ (∀ x ∈ L, x ∈ S) ∧ 2 ≤ L.length ∧
        (∀ i : ℕ, ∀ hi : i + 1 < L.length, D (L[i]'(by omega)) (L[i + 1]'hi)) ∧
        ∃ h : L ≠ [], L.head h = s ∧ L.getLast h ∈ T := by
    intro k
    induction k with
    | zero =>
      intro pref hne hnd hmem hhd hD hlen hk
      have hcard_eq : pref.length = S.card := by
        have hle : pref.length ≤ S.card := by
          rw [← List.toFinset_card_of_nodup hnd]
          exact card_le_card fun x hx => hmem x (List.mem_toFinset.mp hx)
        omega
      have hlast_T : pref.getLast hne ∈ T := by
        by_contra hnotT
        have hprev : D (pref[pref.length - 2]'(by omega)) (pref.getLast hne) := by
          rw [List.getLast_eq_getElem]
          have := hD (pref.length - 2) (by omega)
          convert this using 2; omega
        obtain ⟨v, hv⟩ := hD_step (pref.getLast hne) (hmem _ (List.getLast_mem hne)) ⟨_, hprev⟩ hnotT
        have hvS : v ∈ S := (hD_adj _ _ hv).2.1
        have hfull : pref.toFinset = S := eq_of_subset_of_card_le
          (fun x hx => hmem x (List.mem_toFinset.mp hx)) (by rw [List.toFinset_card_of_nodup hnd, hcard_eq])
        have hvpref : v ∈ pref := List.mem_toFinset.mp (hfull ▸ hvS)
        obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hvpref
        cases j with
        | zero =>
          have : v = s := by rw [← hget, ← List.head_eq_getElem hne, hhd]
          exact hs_in _ (this ▸ hv)
        | succ j' =>
          have hDj := hD j' hj
          rw [hget] at hDj
          have heq_prev : pref[j']'(by omega) = pref.getLast hne := hD_in _ _ _ hDj hv
          rw [List.getLast_eq_getElem] at heq_prev
          have hinj := (List.nodup_iff_injective_getElem.mp hnd)
            (a₁ := ⟨j', by omega⟩) (a₂ := ⟨pref.length - 1, by omega⟩) heq_prev
          have hv' := congrArg (Fin.val : Fin pref.length → ℕ) hinj; dsimp only at hv'; omega
      exact ⟨pref, ⟨hnd, List.isChain_iff_getElem.mpr fun i hi => (hD_adj _ _ (hD i hi)).2.2⟩,
        hmem, hlen, hD, hne, hhd, hlast_T⟩
    | succ k' ih =>
      intro pref hne hnd hmem hhd hD hlen hk
      by_cases hlast_T : pref.getLast hne ∈ T
      · exact ⟨pref, ⟨hnd, List.isChain_iff_getElem.mpr fun i hi => (hD_adj _ _ (hD i hi)).2.2⟩,
          hmem, hlen, hD, hne, hhd, hlast_T⟩
      · have hprev : D (pref[pref.length - 2]'(by omega)) (pref.getLast hne) := by
          rw [List.getLast_eq_getElem]
          have := hD (pref.length - 2) (by omega)
          convert this using 2; omega
        obtain ⟨v, hv⟩ := hD_step (pref.getLast hne) (hmem _ (List.getLast_mem hne)) ⟨_, hprev⟩ hlast_T
        have hv_not_pref : v ∉ pref := by
          intro hvpref
          obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hvpref
          cases j with
          | zero =>
            have : v = s := by rw [← hget, ← List.head_eq_getElem hne, hhd]
            exact hs_in _ (this ▸ hv)
          | succ j' =>
            have hDj := hD j' hj; rw [hget] at hDj
            have heq_prev : pref[j']'(by omega) = pref.getLast hne := hD_in _ _ _ hDj hv
            rw [List.getLast_eq_getElem] at heq_prev
            have hinj := (List.nodup_iff_injective_getElem.mp hnd)
              (a₁ := ⟨j', by omega⟩) (a₂ := ⟨pref.length - 1, by omega⟩) heq_prev
            have hv' := congrArg (Fin.val : Fin pref.length → ℕ) hinj; dsimp only at hv'; omega
        let pref' := pref ++ [v]
        have hne' : pref' ≠ [] := by simp [pref']
        have hnd' : pref'.Nodup := by
          rw [List.nodup_append]
          exact ⟨hnd, List.nodup_singleton v, fun x hx y hy heq => by
            rw [List.mem_singleton.mp hy] at heq; exact hv_not_pref (heq ▸ hx)⟩
        have hmem' : ∀ x ∈ pref', x ∈ S := fun x hx => by
          rcases List.mem_append.mp hx with h | h
          · exact hmem x h
          · rw [List.mem_singleton.mp h]; exact (hD_adj _ _ hv).2.1
        have hhd' : pref'.head hne' = s := by rw [List.head_append_of_ne_nil hne]; exact hhd
        have hD' : ∀ i : ℕ, ∀ hi : i + 1 < pref'.length, D (pref'[i]'(by omega)) (pref'[i + 1]'hi) := by
          intro i hi
          have hlen' : pref'.length = pref.length + 1 := by simp [pref']
          by_cases hlt : i + 1 < pref.length
          · dsimp only [pref']
            rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]
            exact hD i hlt
          · have hi_eq : i = pref.length - 1 := by omega
            dsimp only [pref']
            rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
            have hget1 : pref[i]'(by omega) = pref.getLast hne := by rw [List.getLast_eq_getElem]; congr 1
            have hget2 : [v][i + 1 - pref.length]'(by simp; omega) = v := by simp [hi_eq]
            rw [hget1, hget2]; exact hv
        exact ih pref' hne' hnd' hmem' hhd' hD' (by simp [pref']; omega) (by simp [pref']; omega)
  obtain ⟨v0, hv0⟩ := hs_out
  have hsv_ne : s ≠ v0 := (hD_adj _ _ hv0).2.2.ne
  refine hgrow (S.card - 2) [s, v0] (List.cons_ne_nil _ _) (by simp [hsv_ne])
    (fun x hx => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl; exact hsS; exact (hD_adj _ _ hv0).2.1)
    rfl (fun i hi => by cases i with | zero => exact hv0 | succ k => simp at hi) (by simp) (by simp)

/-- **§6.S2 Menger 2-Paths:** In a 2-connected graph `G` on `S`, any two disjoint subsets
    `A, B ⊆ S` of size at least 2 are joined by two vertex-disjoint simple paths inside `S`
    whose strict interiors avoid `A ∪ B`. -/
theorem menger_two_paths [DecidableEq V] {G : SimpleGraph V} {S A B : Finset V}
    (h2c : IsTwoConnectedOn G S) (hAsub : A ⊆ S) (hBsub : B ⊆ S)
    (hAB : Disjoint A B) (hA2 : 2 ≤ A.card) (hB2 : 2 ≤ B.card) :
    ∃ (P1 P2 : List V) (h1 : P1 ≠ []) (h2 : P2 ≠ []),
      IsSimplePath G P1 ∧ IsSimplePath G P2 ∧
      (∀ x ∈ P1, x ∈ S) ∧ (∀ x ∈ P2, x ∈ S) ∧
      2 ≤ P1.length ∧ 2 ≤ P2.length ∧
      P1.head h1 ∈ A ∧ P1.getLast h1 ∈ B ∧
      P2.head h2 ∈ A ∧ P2.getLast h2 ∈ B ∧
      (∀ x ∈ P1, x ∉ P2) ∧
      (∀ k : Fin P1.length, 0 < k.val → k.val + 1 < P1.length → P1[k] ∉ A ∧ P1[k] ∉ B) ∧
      (∀ k : Fin P2.length, 0 < k.val → k.val + 1 < P2.length → P2[k] ∉ A ∧ P2[k] ∉ B) := by
  -- Step 1: Take one simple path `P` from `A` to `B` internally avoiding `A ∪ B`.
  obtain ⟨a0, ha0⟩ := card_pos.mp (by omega : 0 < A.card)
  obtain ⟨b0, hb0⟩ := card_pos.mp (by omega : 0 < B.card)
  obtain ⟨L0, hL0sp, hL0mem, hL0ne, hL0hd, hL0last⟩ := h2c.connected a0 (hAsub ha0) b0 (hBsub hb0)
  obtain ⟨P, hPsp, hPsub, hPlen, hPne, hPhdA, hPlastB, hPint⟩ :=
    trim_path_between_disjoint hAB hL0sp hL0ne (hL0hd ▸ ha0) (hL0last ▸ hb0)
  have hPmem : ∀ x ∈ P, x ∈ S := fun x hx => hL0mem x (hPsub x hx)
  -- Define directed edges along `P` and the split-vertex residual relation `ResAdj`.
  let isPEdge : V → V → Prop := fun u v =>
    ∃ i : ℕ, ∃ hi : i + 1 < P.length, P[i]'(by omega) = u ∧ P[i + 1]'hi = v
  let ResAdj : (V × Bool) → (V × Bool) → Prop := fun x y =>
    x.1 ∈ S ∧ y.1 ∈ S ∧
    ((x.2 = false ∧ y.2 = true ∧ x.1 = y.1 ∧ x.1 ∉ P) ∨
     (x.2 = true ∧ y.2 = false ∧ x.1 = y.1 ∧ x.1 ∈ P) ∨
     (x.2 = true ∧ y.2 = false ∧ G.Adj x.1 y.1) ∨
     (x.2 = false ∧ y.2 = true ∧ isPEdge y.1 x.1))
  let ResReach : (V × Bool) → Prop := fun z =>
    ∃ Q : List (V × Bool), Q.Nodup ∧ Q.IsChain ResAdj ∧
      ∃ h : Q ≠ [], (Q.head h).1 ∈ A ∧ (Q.head h).2 = false ∧ Q.getLast h = z
  have hRes_step : ∀ x y, ResReach x → ResAdj x y → ResReach y := by
    intro x y ⟨Q, _, hch, hQne, hQhdA, hQhdF, hQlast⟩ hxy
    let W := Q ++ [y]
    have hWch : W.IsChain ResAdj := by
      rw [List.isChain_append]
      refine ⟨hch, List.isChain_singleton y, fun a ha b hb => ?_⟩
      rw [List.getLast?_eq_some_getLast hQne, Option.mem_def, Option.some.injEq] at ha
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb
      rw [← ha, hQlast, ← hb]; exact hxy
    obtain ⟨Q', hQ'nd, hQ'ch, _, hQ'ne, hQ'hd, hQ'last⟩ := dirWalk_to_simple W hWch (by simp [W])
    refine ⟨Q', hQ'nd, hQ'ch, hQ'ne, ?_, ?_, ?_⟩
    · rw [hQ'hd, List.head_append_of_ne_nil hQne]; exact hQhdA
    · rw [hQ'hd, List.head_append_of_ne_nil hQne]; exact hQhdF
    · rw [hQ'last, List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)]; rfl
  have hRes_src : ∀ a ∈ A, ResReach (a, false) := fun a ha =>
    ⟨[(a, false)], List.nodup_singleton _, List.isChain_singleton _, List.cons_ne_nil _ _, ha, rfl, rfl⟩
  -- Helper: uniqueness of predecessor/successor along `P`.
  have hPEdge_out_uniq : ∀ u v1 v2, isPEdge u v1 → isPEdge u v2 → v1 = v2 := by
    rintro u v1 v2 ⟨i1, hi1, rfl, rfl⟩ ⟨i2, hi2, heq, rfl⟩
    have hinj := (List.nodup_iff_injective_getElem.mp hPsp.1)
      (a₁ := ⟨i1, by omega⟩) (a₂ := ⟨i2, by omega⟩) heq.symm
    have hv := congrArg (Fin.val : Fin P.length → ℕ) hinj; dsimp only at hv
    congr 1; omega
  have hPEdge_in_uniq : ∀ u1 u2 v, isPEdge u1 v → isPEdge u2 v → u1 = u2 := by
    rintro u1 u2 v ⟨i1, hi1, rfl, rfl⟩ ⟨i2, hi2, rfl, heq⟩
    have hinj := (List.nodup_iff_injective_getElem.mp hPsp.1)
      (a₁ := ⟨i1 + 1, hi1⟩) (a₂ := ⟨i2 + 1, hi2⟩) heq.symm
    have hv := congrArg (Fin.val : Fin P.length → ℕ) hinj; dsimp only at hv
    congr 1; omega
  have hPEdge_adj : ∀ u v, isPEdge u v → u ∈ S ∧ v ∈ S ∧ G.Adj u v := by
    rintro u v ⟨i, hi, rfl, rfl⟩
    exact ⟨hPmem _ (List.getElem_mem _), hPmem _ (List.getElem_mem _), List.isChain_iff_getElem.mp hPsp.2 i hi⟩
  -- Case split on whether an augmenting path reaches some `(b', true)` (`b' ∈ B`)!
  by_cases haug : ∃ b' ∈ B, ResReach (b', true)
  · -- Case 2: Augment `P` by `Q` and extract two vertex-disjoint paths!
    obtain ⟨b', hb'B, Q, hQnd, hQch, hQne, hQhdA, hQhdF, hQlast⟩ := haug
    let a' := (Q.head hQne).1
    have hQhd : Q.head hQne = (a', false) := Prod.ext rfl hQhdF
    have hQlen2 : 2 ≤ Q.length := by
      by_contra hlt
      have hpos := List.length_pos_iff_ne_nil.mpr hQne
      have h1 : Q.length = 1 := by omega
      have hEq : Q.head hQne = Q.getLast hQne := by
        rw [List.head_eq_getElem, List.getLast_eq_getElem]; congr 1; omega
      rw [hQhd, hQlast] at hEq
      exact Bool.false_ne_true (congrArg Prod.snd hEq)
    let isQEdge : (V × Bool) → (V × Bool) → Prop := fun x y =>
      ∃ j : ℕ, ∃ hj : j + 1 < Q.length, Q[j]'(by omega) = x ∧ Q[j + 1]'hj = y
    have hQEdge_adj : ∀ x y, isQEdge x y → ResAdj x y := by
      rintro x y ⟨j, hj, rfl, rfl⟩; exact List.isChain_iff_getElem.mp hQch j hj
    have hQEdge_out_uniq : ∀ x y1 y2, isQEdge x y1 → isQEdge x y2 → y1 = y2 := by
      rintro x y1 y2 ⟨j1, hj1, rfl, rfl⟩ ⟨j2, hj2, heq, rfl⟩
      have hinj := (List.nodup_iff_injective_getElem.mp hQnd)
        (a₁ := ⟨j1, by omega⟩) (a₂ := ⟨j2, by omega⟩) heq.symm
      have hv := congrArg (Fin.val : Fin Q.length → ℕ) hinj; dsimp only at hv; congr 1; omega
    have hQEdge_in_uniq : ∀ x1 x2 y, isQEdge x1 y → isQEdge x2 y → x1 = x2 := by
      rintro x1 x2 y ⟨j1, hj1, rfl, rfl⟩ ⟨j2, hj2, rfl, heq⟩
      have hinj := (List.nodup_iff_injective_getElem.mp hQnd)
        (a₁ := ⟨j1 + 1, hj1⟩) (a₂ := ⟨j2 + 1, hj2⟩) heq.symm
      have hv := congrArg (Fin.val : Fin Q.length → ℕ) hinj; dsimp only at hv; congr 1; omega
    -- Helper: any node `z ∈ Q` with `z ≠ Q.head` has a `Q`-predecessor; with `z ≠ Q.getLast` has a `Q`-successor.
    have hQ_has_pred : ∀ z ∈ Q, z ≠ (a', false) → ∃ w, isQEdge w z := by
      intro z hz hne_hd
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hz
      cases j with
      | zero => exact (hne_hd (by rw [← List.head_eq_getElem hQne, hQhd])).elim
      | succ j' => exact ⟨Q[j']'(by omega), j', hj, rfl, rfl⟩
    have hQ_has_succ : ∀ z ∈ Q, z ≠ (b', true) → ∃ w, isQEdge z w := by
      intro z hz hne_last
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hz
      by_cases hlast' : j + 1 = Q.length
      · exact (hne_last (by rw [← hQlast, List.getLast_eq_getElem]; congr 1; omega)).elim
      · exact ⟨Q[j + 1]'(by omega), j, by omega, rfl, rfl⟩
    -- Structural facts about `P.head`, `P.getLast`, `a'`, `b'`.
    have hno_pred_Phd : ∀ w, ¬ isPEdge w (P.head hPne) := by
      rintro w ⟨i, hi, _, heq⟩
      rw [List.head_eq_getElem] at heq
      have hinj := (List.nodup_iff_injective_getElem.mp hPsp.1)
        (a₁ := ⟨i + 1, hi⟩) (a₂ := ⟨0, by omega⟩) heq
      have hv := congrArg (Fin.val : Fin P.length → ℕ) hinj; dsimp only at hv; omega
    have hno_succ_Plast : ∀ w, ¬ isPEdge (P.getLast hPne) w := by
      rintro w ⟨i, hi, heq, _⟩
      rw [List.getLast_eq_getElem] at heq
      have hinj := (List.nodup_iff_injective_getElem.mp hPsp.1)
        (a₁ := ⟨i, by omega⟩) (a₂ := ⟨P.length - 1, by omega⟩) heq
      have hv := congrArg (Fin.val : Fin P.length → ℕ) hinj; dsimp only at hv; omega
    have hPhd_not_Q : (P.head hPne, false) ∉ Q := by
      intro hmem
      have hne_last : (P.head hPne, false) ≠ (b', true) := fun h => Bool.false_ne_true (congrArg Prod.snd h)
      obtain ⟨w, hw⟩ := hQ_has_succ _ hmem hne_last
      rcases (hQEdge_adj _ _ hw).2.2 with ⟨_, _, _, hnotP⟩ | ⟨hT, _⟩ | ⟨hT, _⟩ | ⟨_, _, hpe⟩
      · exact hnotP (List.head_mem hPne)
      · exact Bool.false_ne_true hT
      · exact Bool.false_ne_true hT
      · exact hno_pred_Phd w.1 hpe
    have hPlast_not_Q : (P.getLast hPne, true) ∉ Q := by
      intro hmem
      have hne_hd : (P.getLast hPne, true) ≠ (a', false) := fun h => Bool.noConfusion (congrArg Prod.snd h)
      obtain ⟨w, hw⟩ := hQ_has_pred _ hmem hne_hd
      rcases (hQEdge_adj _ _ hw).2.2 with ⟨_, _, hEq, hnotP⟩ | ⟨_, hF, _⟩ | ⟨_, hF, _⟩ | ⟨_, _, hpe⟩
      · exact hnotP (hEq ▸ List.getLast_mem hPne)
      · exact Bool.noConfusion hF
      · exact Bool.noConfusion hF
      · exact hno_succ_Plast w.1 hpe
    have ha'_not_P : a' ∉ P := by
      intro haP
      obtain ⟨i, hi, hget⟩ := List.getElem_of_mem haP
      have hi0 : i = 0 := by
        by_contra h0
        by_cases hlast' : i + 1 = P.length
        · have : a' ∈ B := by rw [← hget, show P[i]'hi = P.getLast hPne by rw [List.getLast_eq_getElem]; congr 1; omega]; exact hPlastB
          exact Finset.disjoint_left.mp hAB hQhdA this
        · exact (hPint ⟨i, hi⟩ (by dsimp only; omega) (by dsimp only; omega)).1 (hget ▸ hQhdA)
      have ha_eq : a' = P.head hPne := by rw [← hget, List.head_eq_getElem]; congr 1
      exact hPhd_not_Q (ha_eq ▸ hQhd ▸ List.head_mem hQne)
    have hb'_not_P : b' ∉ P := by
      intro hbP
      obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hbP
      have hilast : i + 1 = P.length := by
        by_contra h1
        by_cases h0 : i = 0
        · have : b' ∈ A := by rw [← hget, show P[i]'hi = P.head hPne by rw [List.head_eq_getElem]; congr 1]; exact hPhdA
          exact Finset.disjoint_left.mp hAB this hb'B
        · exact (hPint ⟨i, hi⟩ (by dsimp only; omega) (by dsimp only; omega)).2 (hget ▸ hb'B)
      have hb_eq : b' = P.getLast hPne := by rw [← hget, List.getLast_eq_getElem]; congr 1; omega
      exact hPlast_not_Q (hb_eq ▸ hQlast ▸ List.getLast_mem hQne)
    -- Define the net augmented directed edges `DEdge`!
    let DEdge : V → V → Prop := fun u v =>
      (isPEdge u v ∧ ¬ isQEdge (v, false) (u, true)) ∨ (isQEdge (u, true) (v, false) ∧ G.Adj u v)
    have hD_adj : ∀ u v, DEdge u v → u ∈ S ∧ v ∈ S ∧ G.Adj u v := by
      rintro u v (⟨hpe, _⟩ | ⟨hqe, hadj⟩)
      · exact hPEdge_adj u v hpe
      · have hr := hQEdge_adj _ _ hqe; exact ⟨hr.1, hr.2.1, hadj⟩
    have hD_out_uniq : ∀ u v1 v2, DEdge u v1 → DEdge u v2 → v1 = v2 := by
      intro u v1 v2 h1 h2
      rcases h1 with ⟨hp1, hnq1⟩ | ⟨hq1, _⟩ <;> rcases h2 with ⟨hp2, hnq2⟩ | ⟨hq2, _⟩
      · exact hPEdge_out_uniq u v1 v2 hp1 hp2
      · exfalso
        -- `(u, true) ∈ Q` and `u ∈ P`: its unique `ResAdj`-predecessor is `(v1, false)`!
        obtain ⟨j, hj, hqj, _⟩ := hq2
        have hmem_ut : (u, true) ∈ Q := hqj ▸ List.getElem_mem _
        obtain ⟨w, hw⟩ := hQ_has_pred (u, true) hmem_ut (fun h => Bool.noConfusion (congrArg Prod.snd h))
        have huP : u ∈ P := by obtain ⟨i, hi, rfl, _⟩ := hp1; exact List.getElem_mem _
        rcases (hQEdge_adj _ _ hw).2.2 with ⟨_, _, hEq, hnotP⟩ | ⟨_, hF, _⟩ | ⟨_, hF, _⟩ | ⟨hF, _, hpe⟩
        · exact hnotP (hEq ▸ huP)
        · exact Bool.noConfusion hF
        · exact Bool.noConfusion hF
        · have hv_eq : w.1 = v1 := hPEdge_out_uniq u w.1 v1 hpe hp1
          have hw_eq : w = (v1, false) := Prod.ext hv_eq hF
          exact hnq1 (hw_eq ▸ hw)
      · exfalso
        obtain ⟨j, hj, hqj, _⟩ := hq1
        have hmem_ut : (u, true) ∈ Q := hqj ▸ List.getElem_mem _
        obtain ⟨w, hw⟩ := hQ_has_pred (u, true) hmem_ut (fun h => Bool.noConfusion (congrArg Prod.snd h))
        have huP : u ∈ P := by obtain ⟨i, hi, rfl, _⟩ := hp2; exact List.getElem_mem _
        rcases (hQEdge_adj _ _ hw).2.2 with ⟨_, _, hEq, hnotP⟩ | ⟨_, hF, _⟩ | ⟨_, hF, _⟩ | ⟨hF, _, hpe⟩
        · exact hnotP (hEq ▸ huP)
        · exact Bool.noConfusion hF
        · exact Bool.noConfusion hF
        · have hv_eq : w.1 = v2 := hPEdge_out_uniq u w.1 v2 hpe hp2
          have hw_eq : w = (v2, false) := Prod.ext hv_eq hF
          exact hnq2 (hw_eq ▸ hw)
      · exact congrArg Prod.fst (hQEdge_out_uniq _ _ _ hq1 hq2)
    have hD_in_uniq : ∀ u1 u2 v, DEdge u1 v → DEdge u2 v → u1 = u2 := by
      intro u1 u2 v h1 h2
      rcases h1 with ⟨hp1, hnq1⟩ | ⟨hq1, _⟩ <;> rcases h2 with ⟨hp2, hnq2⟩ | ⟨hq2, _⟩
      · exact hPEdge_in_uniq u1 u2 v hp1 hp2
      · exfalso
        obtain ⟨j, hj, _, hqj1⟩ := hq2
        have hmem_vf : (v, false) ∈ Q := hqj1 ▸ List.getElem_mem _
        obtain ⟨w, hw⟩ := hQ_has_succ (v, false) hmem_vf (fun h => Bool.false_ne_true (congrArg Prod.snd h))
        have hvP : v ∈ P := by obtain ⟨i, hi, _, rfl⟩ := hp1; exact List.getElem_mem _
        rcases (hQEdge_adj _ _ hw).2.2 with ⟨_, _, _, hnotP⟩ | ⟨hT, _⟩ | ⟨hT, _⟩ | ⟨_, hT, hpe⟩
        · exact hnotP hvP
        · exact Bool.false_ne_true hT
        · exact Bool.false_ne_true hT
        · have hu_eq : w.1 = u1 := hPEdge_in_uniq w.1 u1 v hpe hp1
          have hw_eq : w = (u1, true) := Prod.ext hu_eq hT
          exact hnq1 (hw_eq ▸ hw)
      · exfalso
        obtain ⟨j, hj, _, hqj1⟩ := hq1
        have hmem_vf : (v, false) ∈ Q := hqj1 ▸ List.getElem_mem _
        obtain ⟨w, hw⟩ := hQ_has_succ (v, false) hmem_vf (fun h => Bool.false_ne_true (congrArg Prod.snd h))
        have hvP : v ∈ P := by obtain ⟨i, hi, _, rfl⟩ := hp2; exact List.getElem_mem _
        rcases (hQEdge_adj _ _ hw).2.2 with ⟨_, _, _, hnotP⟩ | ⟨hT, _⟩ | ⟨hT, _⟩ | ⟨_, hT, hpe⟩
        · exact hnotP hvP
        · exact Bool.false_ne_true hT
        · exact Bool.false_ne_true hT
        · have hu_eq : w.1 = u2 := hPEdge_in_uniq w.1 u2 v hpe hp2
          have hw_eq : w = (u2, true) := Prod.ext hu_eq hT
          exact hnq2 (hw_eq ▸ hw)
      · exact congrArg Prod.fst (hQEdge_in_uniq _ _ _ hq1 hq2)
    have hD_in_Phd : ∀ w, ¬ DEdge w (P.head hPne) := by
      rintro w (⟨hpe, _⟩ | ⟨⟨j, hj, _, hqj1⟩, _⟩)
      · exact hno_pred_Phd w hpe
      · exact hPhd_not_Q (hqj1 ▸ List.getElem_mem _)
    have hD_in_a' : ∀ w, ¬ DEdge w a' := by
      rintro w (⟨⟨i, hi, _, hget⟩, _⟩ | ⟨⟨j, hj, _, hqj1⟩, _⟩)
      · exact ha'_not_P (hget ▸ List.getElem_mem _)
      · have h0 : Q[0]'(by omega) = (a', false) := by rw [← List.head_eq_getElem hQne, hQhd]
        have hinj := (List.nodup_iff_injective_getElem.mp hQnd)
          (a₁ := ⟨j + 1, hj⟩) (a₂ := ⟨0, by omega⟩) (hqj1.trans h0.symm)
        have hv := congrArg (Fin.val : Fin Q.length → ℕ) hinj; dsimp only at hv; omega
    have hD_out_Phd : ∃ v, DEdge (P.head hPne) v := by
      have hpe : isPEdge (P.head hPne) (P[1]'(by omega)) :=
        ⟨0, by omega, (List.head_eq_getElem hPne).symm, rfl⟩
      by_cases hq : isQEdge (P[1]'(by omega), false) (P.head hPne, true)
      · obtain ⟨j, hj, _, hqj1⟩ := hq
        have hmem_ut : (P.head hPne, true) ∈ Q := hqj1 ▸ List.getElem_mem _
        have hne_last : (P.head hPne, true) ≠ (b', true) := fun h => by
          have h1 : P.head hPne = b' := congrArg Prod.fst h
          exact hb'_not_P (h1 ▸ List.head_mem hPne)
        obtain ⟨w, hw⟩ := hQ_has_succ _ hmem_ut hne_last
        rcases (hQEdge_adj _ _ hw).2.2 with ⟨hF, _⟩ | ⟨_, hF, hEq, _⟩ | ⟨_, hF, hadj⟩ | ⟨hF, _⟩
        · exact Bool.noConfusion hF
        · exfalso
          obtain ⟨j', hj', _, hqj'⟩ := hw
          have hw_eq : w = (P.head hPne, false) := Prod.ext hEq.symm hF
          exact hPhd_not_Q (hw_eq ▸ hqj' ▸ List.getElem_mem _)
        · have hw_eq : w = (w.1, false) := Prod.ext rfl hF
          exact ⟨w.1, Or.inr ⟨hw_eq ▸ hw, hadj⟩⟩
        · exact Bool.noConfusion hF
      · exact ⟨P[1]'(by omega), Or.inl ⟨hpe, hq⟩⟩
    have hD_out_a' : ∃ v, DEdge a' v := by
      have hne_last1 : (a', false) ≠ (b', true) := fun h => Bool.false_ne_true (congrArg Prod.snd h)
      obtain ⟨w1, hw1⟩ := hQ_has_succ (a', false) (hQhd ▸ List.head_mem hQne) hne_last1
      have hw1_eq : w1 = (a', true) := by
        rcases (hQEdge_adj _ _ hw1).2.2 with ⟨_, hT, hEq, _⟩ | ⟨hT, _⟩ | ⟨hT, _⟩ | ⟨_, _, ⟨i, hi, _, hget⟩⟩
        · exact Prod.ext hEq.symm hT
        · exact (Bool.false_ne_true hT).elim
        · exact (Bool.false_ne_true hT).elim
        · dsimp only at hget; exact (ha'_not_P (hget ▸ List.getElem_mem _)).elim
      have hmem_at : (a', true) ∈ Q := by obtain ⟨j, hj, _, hqj1⟩ := hw1; exact hw1_eq ▸ hqj1 ▸ List.getElem_mem _
      have hne_last2 : (a', true) ≠ (b', true) := fun h =>
        Finset.disjoint_left.mp hAB hQhdA (congrArg Prod.fst h ▸ hb'B)
      obtain ⟨w2, hw2⟩ := hQ_has_succ (a', true) hmem_at hne_last2
      rcases (hQEdge_adj _ _ hw2).2.2 with ⟨hF, _⟩ | ⟨_, _, _, haP⟩ | ⟨_, hF, hadj⟩ | ⟨hF, _⟩
      · exact Bool.noConfusion hF
      · exact (ha'_not_P haP).elim
      · have hw2_eq : w2 = (w2.1, false) := Prod.ext rfl hF
        exact ⟨w2.1, Or.inr ⟨hw2_eq ▸ hw2, hadj⟩⟩
      · exact Bool.noConfusion hF
    let Tgt : Finset V := {P.getLast hPne, b'}
    have hD_step : ∀ u ∈ S, (∃ w, DEdge w u) → u ∉ Tgt → ∃ v, DEdge u v := by
      intro u _ ⟨w, hwu⟩ huNT
      have hu_ne_Plast : u ≠ P.getLast hPne := fun h => huNT (mem_insert.mpr (Or.inl h))
      have hu_ne_b' : u ≠ b' := fun h => huNT (mem_insert.mpr (Or.inr (mem_singleton.mpr h)))
      by_cases huP : u ∈ P
      · obtain ⟨i, hi, hget⟩ := List.getElem_of_mem huP
        have hi_lt : i + 1 < P.length := by
          by_contra hge
          apply hu_ne_Plast
          rw [← hget, List.getLast_eq_getElem]; congr 1; omega
        let v1 := P[i + 1]'hi_lt
        have hpe_out : isPEdge u v1 := ⟨i, hi_lt, hget, rfl⟩
        by_cases hq : isQEdge (v1, false) (u, true)
        · obtain ⟨j, hj, _, hqj1⟩ := hq
          have hmem_ut : (u, true) ∈ Q := hqj1 ▸ List.getElem_mem _
          have hne_last : (u, true) ≠ (b', true) := fun h => hu_ne_b' (congrArg Prod.fst h)
          obtain ⟨z, hz⟩ := hQ_has_succ (u, true) hmem_ut hne_last
          rcases (hQEdge_adj _ _ hz).2.2 with ⟨hF, _⟩ | ⟨_, hF, hEq, _⟩ | ⟨_, hF, hadj⟩ | ⟨hF, _⟩
          · exact Bool.noConfusion hF
          · -- `(u, true) → (u, false)` in `Q`! Then `u` has no incoming `DEdge`, contradicting `hwu`!
            exfalso
            have hz_eq : z = (u, false) := Prod.ext hEq.symm hF
            have hz' : isQEdge (u, true) (u, false) := hz_eq ▸ hz
            rcases hwu with ⟨hpe_in, hnq_in⟩ | ⟨hq_in, hadj_in⟩
            · obtain ⟨j2, hj2, _, hqj2⟩ := hz'
              have hmem_uf : (u, false) ∈ Q := hqj2 ▸ List.getElem_mem _
              obtain ⟨z2, hz2⟩ := hQ_has_succ (u, false) hmem_uf (fun h => Bool.false_ne_true (congrArg Prod.snd h))
              rcases (hQEdge_adj _ _ hz2).2.2 with ⟨_, _, _, hnotP⟩ | ⟨hT, _⟩ | ⟨hT, _⟩ | ⟨_, hT, hpe2⟩
              · exact hnotP huP
              · exact Bool.false_ne_true hT
              · exact Bool.false_ne_true hT
              · have hw_eq : z2.1 = w := hPEdge_in_uniq z2.1 w u hpe2 hpe_in
                have hz2_eq : z2 = (w, true) := Prod.ext hw_eq hT
                exact hnq_in (hz2_eq ▸ hz2)
            · have hwu_eq : w = u := congrArg Prod.fst (hQEdge_in_uniq (w, true) (u, true) (u, false) hq_in hz')
              exact hadj_in.ne hwu_eq
          · have hz_eq : z = (z.1, false) := Prod.ext rfl hF
            exact ⟨z.1, Or.inr ⟨hz_eq ▸ hz, hadj⟩⟩
          · exact Bool.noConfusion hF
        · exact ⟨v1, Or.inl ⟨hpe_out, hq⟩⟩
      · -- `u ∉ P`: `hwu` MUST be `isQEdge (w, true) (u, false)`!
        have hqin : isQEdge (w, true) (u, false) := by
          rcases hwu with ⟨⟨i, hi, _, hget⟩, _⟩ | ⟨hq, _⟩
          · exact (huP (hget ▸ List.getElem_mem _)).elim
          · exact hq
        obtain ⟨j, hj, _, hqj1⟩ := hqin
        have hmem_uf : (u, false) ∈ Q := hqj1 ▸ List.getElem_mem _
        obtain ⟨z1, hz1⟩ := hQ_has_succ (u, false) hmem_uf (fun h => Bool.false_ne_true (congrArg Prod.snd h))
        have hz1_eq : z1 = (u, true) := by
          rcases (hQEdge_adj _ _ hz1).2.2 with ⟨_, hT, hEq, _⟩ | ⟨hT, _⟩ | ⟨hT, _⟩ | ⟨_, _, ⟨i, hi, _, hget⟩⟩
          · exact Prod.ext hEq.symm hT
          · exact (Bool.false_ne_true hT).elim
          · exact (Bool.false_ne_true hT).elim
          · dsimp only at hget; exact (huP (hget ▸ List.getElem_mem _)).elim
        have hmem_ut : (u, true) ∈ Q := by obtain ⟨j', hj', _, hqj'⟩ := hz1; exact hz1_eq ▸ hqj' ▸ List.getElem_mem _
        obtain ⟨z2, hz2⟩ := hQ_has_succ (u, true) hmem_ut (fun h => hu_ne_b' (congrArg Prod.fst h))
        rcases (hQEdge_adj _ _ hz2).2.2 with ⟨hF, _⟩ | ⟨_, _, _, huP'⟩ | ⟨_, hF, hadj⟩ | ⟨hF, _⟩
        · exact Bool.noConfusion hF
        · exact (huP huP').elim
        · have hz2_eq : z2 = (z2.1, false) := Prod.ext rfl hF
          exact ⟨z2.1, Or.inr ⟨hz2_eq ▸ hz2, hadj⟩⟩
        · exact Bool.noConfusion hF
    -- Trace the two functional paths `L1` from `P.head` and `L2` from `a'`!
    obtain ⟨L1, hL1sp, hL1mem, hL1len, hL1D, hL1ne, hL1hd, hL1last⟩ :=
      trace_functional_path hD_adj hD_in_uniq hD_step (hPmem _ (List.head_mem hPne)) hD_in_Phd hD_out_Phd
    obtain ⟨L2, hL2sp, hL2mem, hL2len, hL2D, hL2ne, hL2hd, hL2last⟩ :=
      trace_functional_path hD_adj hD_in_uniq hD_step (hAsub hQhdA) hD_in_a' hD_out_a'
    -- `L1` and `L2` are vertex-disjoint!
    have hL12_disj : ∀ x ∈ L1, x ∉ L2 := by
      have haux : ∀ s : ℕ, ∀ (i j : ℕ) (hi : i < L1.length) (hj : j < L2.length),
          i + j = s → L1[i]'hi ≠ L2[j]'hj := by
        intro s
        induction s using Nat.strong_induction_on with
        | _ s ih =>
          intro i j hi hj hsum heq
          cases i with
          | zero =>
            have hi0 : L1[0]'hi = P.head hPne := by rw [← List.head_eq_getElem hL1ne, hL1hd]
            cases j with
            | zero =>
              have hj0 : L2[0]'hj = a' := by rw [← List.head_eq_getElem hL2ne, hL2hd]
              rw [hi0, hj0] at heq; exact ha'_not_P (heq ▸ List.head_mem hPne)
            | succ j' =>
              have hDj := hL2D j' hj; rw [← heq, hi0] at hDj; exact hD_in_Phd _ hDj
          | succ i' =>
            cases j with
            | zero =>
              have hj0 : L2[0]'hj = a' := by rw [← List.head_eq_getElem hL2ne, hL2hd]
              have hDi := hL1D i' hi; rw [heq, hj0] at hDi; exact hD_in_a' _ hDi
            | succ j' =>
              have hDi := hL1D i' hi
              have hDj := hL2D j' hj
              rw [heq] at hDi
              exact ih (i' + j') (by omega) i' j' (by omega) (by omega) rfl (hD_in_uniq _ _ _ hDi hDj)
      intro x hx1 hx2
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx1
      obtain ⟨j, hj, heq⟩ := List.getElem_of_mem hx2
      exact haux (i + j) i j hi hj rfl heq.symm
    have hL1lastB : L1.getLast hL1ne ∈ B := by
      rcases mem_insert.mp hL1last with h | h
      · exact h ▸ hPlastB
      · rw [mem_singleton.mp h]; exact hb'B
    have hL2lastB : L2.getLast hL2ne ∈ B := by
      rcases mem_insert.mp hL2last with h | h
      · exact h ▸ hPlastB
      · rw [mem_singleton.mp h]; exact hb'B
    obtain ⟨P1, hP1sp, hP1sub, hP1len, hP1ne, hP1hd, hP1last, hP1int⟩ :=
      trim_path_between_disjoint hAB hL1sp hL1ne (hL1hd ▸ hPhdA) hL1lastB
    obtain ⟨P2, hP2sp, hP2sub, hP2len, hP2ne, hP2hd, hP2last, hP2int⟩ :=
      trim_path_between_disjoint hAB hL2sp hL2ne (hL2hd ▸ hQhdA) hL2lastB
    exact ⟨P1, P2, hP1ne, hP2ne, hP1sp, hP2sp,
      fun x hx => hL1mem x (hP1sub x hx), fun x hx => hL2mem x (hP2sub x hx),
      hP1len, hP2len, hP1hd, hP1last, hP2hd, hP2last,
      fun x hx1 hx2 => hL12_disj x (hP1sub x hx1) (hP2sub x hx2), hP1int, hP2int⟩
  · -- Case 1: No augmenting path! Find the unique cut vertex `P[k]` contradicting 2-connectivity!
    push Not at haug
    have hP0_reach : ResReach (P[0]'(by omega), false) := by
      have : P[0]'(by omega) = P.head hPne := (List.head_eq_getElem hPne).symm
      exact hRes_src _ (this ▸ hPhdA)
    have hPlast_not : ¬ ResReach (P[P.length - 1]'(by omega), true) := by
      have : P[P.length - 1]'(by omega) = P.getLast hPne := (List.getLast_eq_getElem hPne).symm
      exact haug _ (this ▸ hPlastB)
    have hP_step_iff : ∀ i : ℕ, ∀ hi : i + 1 < P.length,
        ResReach (P[i]'(by omega), true) ↔ ResReach (P[i + 1]'hi, false) := by
      intro i hi
      constructor
      · intro hr
        exact hRes_step _ _ hr ⟨hPmem _ (List.getElem_mem _), hPmem _ (List.getElem_mem _),
          Or.inr (Or.inr (Or.inl ⟨rfl, rfl, List.isChain_iff_getElem.mp hPsp.2 i hi⟩))⟩
      · intro hr
        exact hRes_step _ _ hr ⟨hPmem _ (List.getElem_mem _), hPmem _ (List.getElem_mem _),
          Or.inr (Or.inr (Or.inr ⟨rfl, rfl, i, hi, rfl, rfl⟩))⟩
    have hP_back_v : ∀ i : ℕ, ∀ hi : i < P.length,
        ResReach (P[i]'hi, true) → ResReach (P[i]'hi, false) := fun i hi hr =>
      hRes_step _ _ hr ⟨hPmem _ (List.getElem_mem _), hPmem _ (List.getElem_mem _),
        Or.inr (Or.inl ⟨rfl, rfl, rfl, List.getElem_mem hi⟩)⟩
    let Bad := (Finset.range P.length).filter fun i =>
      ∃ hi : i < P.length, ¬ ResReach (P[i]'hi, true)
    have hBne : Bad.Nonempty :=
      ⟨P.length - 1, mem_filter.mpr ⟨mem_range.mpr (by omega), by omega, hPlast_not⟩⟩
    let k := Bad.min' hBne
    have hk_mem := min'_mem Bad hBne
    have hk_lt : k < P.length := mem_range.mp (mem_filter.mp hk_mem).1
    have hk_not_true : ¬ ResReach (P[k]'hk_lt, true) := (mem_filter.mp hk_mem).2.2
    have hlt_k_true : ∀ i : ℕ, (hi : i < k) → ResReach (P[i]'(by omega), true) := by
      intro i hi; by_contra hnot
      have := min'_le Bad i (mem_filter.mpr ⟨mem_range.mpr (by omega), by omega, hnot⟩)
      omega
    have hgt_k_not : ∀ i : ℕ, (hi : i < P.length) → k < i → ¬ ResReach (P[i]'hi, false) := by
      intro i
      induction i with
      | zero => intro _ hlt; omega
      | succ i' ih =>
        intro hi hlt hr
        have hr_prev := (hP_step_iff i' hi).mpr hr
        by_cases heq : i' = k
        · subst heq; exact hk_not_true hr_prev
        · exact ih (by omega) (by omega) (hP_back_v i' (by omega) hr_prev)
    let pk := P[k]'hk_lt
    have hpkS : pk ∈ S := hPmem _ (List.getElem_mem hk_lt)
    -- Pick `a ∈ A \ {pk}` and `b ∈ B \ {pk}`!
    obtain ⟨a1, ha1⟩ := card_pos.mp (by have := card_erase_le (s := A) (a := pk); by_cases h : pk ∈ A; rw [card_erase_of_mem h]; omega; rw [erase_eq_of_notMem h]; omega : 0 < (A.erase pk).card)
    obtain ⟨b1, hb1⟩ := card_pos.mp (by by_cases h : pk ∈ B; rw [card_erase_of_mem h]; omega; rw [erase_eq_of_notMem h]; omega : 0 < (B.erase pk).card)
    have ha1A : a1 ∈ A := mem_of_mem_erase ha1
    have ha1_ne : a1 ≠ pk := (mem_erase.mp ha1).1
    have hb1B : b1 ∈ B := mem_of_mem_erase hb1
    have hb1_ne : b1 ≠ pk := (mem_erase.mp hb1).1
    -- `a1` has `(a1, true)` reachable, while `b1` does NOT!
    have ha1_true : ResReach (a1, true) := by
      by_cases haP : a1 ∈ P
      · obtain ⟨i, hi, hget⟩ := List.getElem_of_mem haP
        have hi0 : i = 0 := by
          by_contra h0
          by_cases hlast' : i + 1 = P.length
          · exact Finset.disjoint_left.mp hAB ha1A (by rw [← hget, show P[i]'hi = P.getLast hPne by rw [List.getLast_eq_getElem]; congr 1; omega]; exact hPlastB)
          · exact (hPint ⟨i, hi⟩ (by dsimp only; omega) (by dsimp only; omega)).1 (hget ▸ ha1A)
        have hik : i < k := by
          have : i ≠ k := fun h => ha1_ne (hget ▸ by dsimp only [pk]; congr 1)
          omega
        exact hget ▸ hlt_k_true i hik
      · exact hRes_step (a1, false) (a1, true) (hRes_src a1 ha1A)
          ⟨hAsub ha1A, hAsub ha1A, Or.inl ⟨rfl, rfl, rfl, haP⟩⟩
    -- Take a path in `S.erase pk` from `a1` to `b1` (by 2-connectivity!) and propagate `ResReach (·, true)`!
    obtain ⟨L, hLsp, hLmem, hLne, hLhd, hLlast⟩ :=
      h2c.2 pk hpkS a1 (mem_erase.mpr ⟨ha1_ne, hAsub ha1A⟩) b1 (mem_erase.mpr ⟨hb1_ne, hBsub hb1B⟩)
    have hL_reach : ∀ i : ℕ, (hi : i < L.length) → ResReach (L[i]'hi, true) := by
      intro i
      induction i with
      | zero =>
        intro hi
        have : L[0]'hi = a1 := by rw [← List.head_eq_getElem hLne, hLhd]
        rw [this]; exact ha1_true
      | succ i' ih =>
        intro hi
        have hr_prev := ih (by omega)
        have hadj := List.isChain_iff_getElem.mp hLsp.2 i' hi
        have hcur_e := hLmem _ (List.getElem_mem hi)
        have hcur_S : L[i' + 1]'hi ∈ S := mem_of_mem_erase hcur_e
        have hcur_ne : L[i' + 1]'hi ≠ pk := (mem_erase.mp hcur_e).1
        have hr_false : ResReach (L[i' + 1]'hi, false) :=
          hRes_step _ _ hr_prev ⟨mem_of_mem_erase (hLmem _ (List.getElem_mem _)), hcur_S,
            Or.inr (Or.inr (Or.inl ⟨rfl, rfl, hadj⟩))⟩
        by_cases hcurP : L[i' + 1]'hi ∈ P
        · obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hcurP
          have hjk : j ≠ k := fun h => hcur_ne (hget ▸ by dsimp only [pk]; congr 1)
          have hjlt : j < k := by
            by_contra hge
            exact hgt_k_not j hj (by omega) (hget ▸ hr_false)
          exact hget ▸ hlt_k_true j hjlt
        · exact hRes_step _ _ hr_false ⟨hcur_S, hcur_S, Or.inl ⟨rfl, rfl, rfl, hcurP⟩⟩
    have hb1_true : ResReach (b1, true) := by
      have := hL_reach (L.length - 1) (by have := List.length_pos_iff_ne_nil.mpr hLne; omega)
      have hlast_eq : L[L.length - 1]'(by have := List.length_pos_iff_ne_nil.mpr hLne; omega) = b1 := by
        rw [← List.getLast_eq_getElem hLne, hLlast]
      rw [hlast_eq] at this; exact this
    exact ((haug b1 hb1B) hb1_true).elim

/-- **§6.S2 Menger 2-Fan:** In a 2-connected graph `G` on `S`, from any vertex `x ∈ S` to any
    subset `T ⊆ S.erase x` of size at least 2, there exist two simple paths starting at `x`,
    ending at distinct vertices of `T`, internally avoiding `T`, and sharing only `x`. -/
theorem menger_fan_two [DecidableEq V] {G : SimpleGraph V} {S T : Finset V} {x : V}
    (h2c : IsTwoConnectedOn G S) (hx : x ∈ S) (hTsub : T ⊆ S.erase x) (hT2 : 2 ≤ T.card) :
    ∃ (P1 P2 : List V) (h1 : P1 ≠ []) (h2 : P2 ≠ []),
      IsSimplePath G P1 ∧ IsSimplePath G P2 ∧
      (∀ v ∈ P1, v ∈ S) ∧ (∀ v ∈ P2, v ∈ S) ∧
      2 ≤ P1.length ∧ 2 ≤ P2.length ∧
      P1.head h1 = x ∧ P2.head h2 = x ∧
      P1.getLast h1 ∈ T ∧ P2.getLast h2 ∈ T ∧
      P1.getLast h1 ≠ P2.getLast h2 ∧
      (∀ v ∈ P1, v ∈ P2 → v = x) ∧
      (∀ k : Fin P1.length, 0 < k.val → k.val + 1 < P1.length → P1[k] ∉ T) ∧
      (∀ k : Fin P2.length, 0 < k.val → k.val + 1 < P2.length → P2[k] ∉ T) := by
  -- Duplicate `x` into `none : Option V` with the exact same neighbors in `S`!
  let Gdup : SimpleGraph (Option V) :=
    { Adj := fun a b => match a, b with
        | some u, some v => G.Adj u v
        | none, some v => G.Adj x v
        | some u, none => G.Adj u x
        | none, none => False
      symm := ⟨by rintro (_ | u) (_ | v) h; exact h; exact h.symm; exact h.symm; exact h.symm⟩
      loopless := ⟨by rintro (_ | u) h; exact h; exact h.ne rfl⟩ }
  let S' : Finset (Option V) := insert none (S.image some)
  have hS'_card : 3 ≤ S'.card := by
    have hnot : (none : Option V) ∉ S.image some := by simp
    rw [card_insert_of_notMem hnot, card_image_of_injective _ (Option.some_injective V)]
    have := h2c.1; omega
  have h2c_dup : IsTwoConnectedOn Gdup S' := by
    refine ⟨hS'_card, ?_⟩
    -- Helper: lift a `G`-path in `U ⊆ S` to a `Gdup`-path in `U.image some`.
    have hlift : ∀ {U : Finset V} {u v : V}, reachableIn G U u v →
        reachableIn Gdup (U.image some) (some u) (some v) := by
      rintro U u v ⟨L, hsp, hmem, hne, hhd, hlast⟩
      refine ⟨L.map some, ⟨hsp.1.map (Option.some_injective V), ?_⟩, ?_, by simp [hne], ?_, ?_⟩
      · rw [List.isChain_iff_getElem]
        intro i hi
        have hi' : i + 1 < L.length := by simpa using hi
        simp only [List.getElem_map]
        exact List.isChain_iff_getElem.mp hsp.2 i hi'
      · intro a ha; obtain ⟨w, hw, rfl⟩ := List.mem_map.mp ha; exact mem_image_of_mem some (hmem w hw)
      · rw [List.head_map, hhd]
      · rw [List.getLast_map, hlast]
    intro z hz
    cases z with
    | none =>
      have heq : S'.erase none = S.image some := by
        ext a; simp only [S', mem_erase, mem_insert, mem_image]
        constructor
        · rintro ⟨hne, rfl | h⟩; exact (hne rfl).elim; exact h
        · rintro ⟨w, hw, rfl⟩; exact ⟨Option.some_ne_none w, Or.inr ⟨w, hw, rfl⟩⟩
      rw [heq]
      intro a ha b hb
      obtain ⟨u, hu, rfl⟩ := mem_image.mp ha
      obtain ⟨v, hv, rfl⟩ := mem_image.mp hb
      exact hlift (h2c.connected u hu v hv)
    | some w =>
      have hwS : w ∈ S := by
        rcases mem_insert.mp hz with h | h
        · cases h
        · obtain ⟨u, hu, heq⟩ := mem_image.mp h; exact Option.some.inj heq ▸ hu
      -- `none` has a neighbor `y ∈ S.erase w` (since `deg_S(x) ≥ 2`)!
      have hdeg := twoConnected_deg_ge_two h2c hx
      have hex_y : ∃ y ∈ S.erase w, G.Adj x y := by
        have hsub : (S.filter (G.Adj x)).erase w ⊆ (S.erase w).filter (G.Adj x) := by
          intro y hy; exact mem_filter.mpr ⟨mem_erase.mpr ⟨(mem_erase.mp hy).1, (mem_filter.mp (mem_of_mem_erase hy)).1⟩,
            (mem_filter.mp (mem_of_mem_erase hy)).2⟩
        have hpos : 0 < ((S.filter (G.Adj x)).erase w).card := by
          unfold degIn at hdeg
          by_cases hw_in : w ∈ S.filter (G.Adj x)
          · rw [card_erase_of_mem hw_in]; omega
          · rw [erase_eq_of_notMem hw_in]; omega
        obtain ⟨y, hy⟩ := card_pos.mp (hpos.trans_le (card_le_card hsub))
        exact ⟨y, (mem_filter.mp hy).1, (mem_filter.mp hy).2⟩
      obtain ⟨y, hy_ew, hxy⟩ := hex_y
      have heq_sub : (S.erase w).image some ⊆ S'.erase (some w) := by
        intro a ha; obtain ⟨u, hu, rfl⟩ := mem_image.mp ha
        exact mem_erase.mpr ⟨(Option.some_injective V).ne (mem_erase.mp hu).1,
          mem_insert_of_mem (mem_image_of_mem some (mem_of_mem_erase hu))⟩
      have hnone_mem : (none : Option V) ∈ S'.erase (some w) :=
        mem_erase.mpr ⟨(Option.some_ne_none w).symm, mem_insert_self _ _⟩
      have hreach_y : ∀ a ∈ S'.erase (some w), reachableIn Gdup (S'.erase (some w)) a (some y) := by
        intro a ha
        cases a with
        | none => exact reachableIn_of_adj hnone_mem (heq_sub (mem_image_of_mem some hy_ew)) hxy
        | some u =>
          have hu_ew : u ∈ S.erase w := by
            obtain ⟨hne, hmem⟩ := mem_erase.mp ha
            rcases mem_insert.mp hmem with h | h
            · cases h
            · obtain ⟨u', hu', heq⟩ := mem_image.mp h
              exact mem_erase.mpr ⟨fun h => hne (congrArg some h), Option.some.inj heq ▸ hu'⟩
          obtain ⟨L, hsp, hmem, hne, hhd, hlast⟩ := hlift (h2c.2 w hwS u hu_ew y hy_ew)
          exact ⟨L, hsp, fun z hz => heq_sub (hmem z hz), hne, hhd, hlast⟩
      intro a ha b hb
      exact reachableIn_trans (hreach_y a ha) (reachableIn_symm (hreach_y b hb))
  -- Apply `menger_two_paths` to `A = {some x, none}` and `B = T.image some`!
  let A : Finset (Option V) := {some x, none}
  let B : Finset (Option V) := T.image some
  have hAsub : A ⊆ S' := by
    intro a ha; rcases mem_insert.mp ha with rfl | h
    · exact mem_insert_of_mem (mem_image_of_mem some hx)
    · rw [mem_singleton.mp h]; exact mem_insert_self _ _
  have hBsub : B ⊆ S' := fun a ha => by
    obtain ⟨t, ht, rfl⟩ := mem_image.mp ha
    exact mem_insert_of_mem (mem_image_of_mem some (mem_of_mem_erase (hTsub ht)))
  have hAB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro a ha hb
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hb
    rcases mem_insert.mp ha with h | h
    · exact (mem_erase.mp (hTsub ht)).1 (Option.some.inj h)
    · cases mem_singleton.mp h
  have hA2 : 2 ≤ A.card := by rw [card_pair (Option.some_ne_none x)]
  have hB2 : 2 ≤ B.card := by rw [card_image_of_injective _ (Option.some_injective V)]; exact hT2
  obtain ⟨Q1, Q2, hQ1ne, hQ2ne, hQ1sp, hQ2sp, hQ1mem, hQ2mem, hQ1len, hQ2len,
    hQ1hd, hQ1last, hQ2hd, hQ2last, hQ12disj, hQ1int, hQ2int⟩ :=
    menger_two_paths h2c_dup hAsub hBsub hAB hA2 hB2
  -- Project `Q1, Q2` via `proj : Option V → V := fun o => o.getD x`!
  let proj : Option V → V := fun o => o.getD x
  have hproj_path : ∀ (Q : List (Option V)) (hQne : Q ≠ []),
      IsSimplePath Gdup Q → (∀ a ∈ Q, a ∈ S') → 2 ≤ Q.length →
      Q.head hQne ∈ A → Q.getLast hQne ∈ B →
      (∀ k : Fin Q.length, 0 < k.val → k.val + 1 < Q.length → Q[k] ∉ A ∧ Q[k] ∉ B) →
      let P := Q.map proj
      IsSimplePath G P ∧ (∀ v ∈ P, v ∈ S) ∧ 2 ≤ P.length ∧
        ∃ hP : P ≠ [], P.head hP = x ∧ P.getLast hP ∈ T ∧
          (∀ k : Fin P.length, 0 < k.val → k.val + 1 < P.length → P[k] ∉ T) ∧
          (∀ k : Fin Q.length, 0 < k.val → Q[k] = some (P[k.val]'(by simp [P]))) := by
    intro Q hQne hQsp hQmem hQlen hQhd hQlast hQint
    let P := Q.map proj
    have hpos_some : ∀ (k : ℕ) (hk : k < Q.length), 0 < k → ∃ v ∈ S.erase x, Q[k]'hk = some v := by
      intro k hk hk0
      have hnotA : Q[k]'hk ∉ A := by
        by_cases hlast' : k + 1 = Q.length
        · intro hA
          have hk_eq : Q[k]'hk = Q.getLast hQne := by rw [List.getLast_eq_getElem]; congr 1; omega
          exact Finset.disjoint_left.mp hAB hA (hk_eq ▸ hQlast)
        · exact (hQint ⟨k, hk⟩ (by dsimp only; omega) (by dsimp only; omega)).1
      cases hq : Q[k]'hk with
      | none => exact (hnotA (hq ▸ mem_insert_of_mem (mem_singleton_self none))).elim
      | some v =>
        have hvS : v ∈ S := by
          have := hQmem (some v) (hq ▸ List.getElem_mem hk)
          rcases mem_insert.mp this with h | h
          · cases h
          · obtain ⟨u, hu, heq⟩ := mem_image.mp h; exact Option.some.inj heq ▸ hu
        have hvx : v ≠ x := fun h => hnotA (hq ▸ h ▸ mem_insert_self _ _)
        exact ⟨v, mem_erase.mpr ⟨hvx, hvS⟩, rfl⟩
    have hP0 : proj (Q.head hQne) = x := by
      rcases mem_insert.mp hQhd with h | h
      · rw [h]; rfl
      · rw [mem_singleton.mp h]; rfl
    have hPlast_T : proj (Q.getLast hQne) ∈ T := by
      obtain ⟨t, ht, heq⟩ := mem_image.mp hQlast; rw [← heq]; exact ht
    have hPnd : P.Nodup := by
      rw [List.nodup_iff_injective_getElem]
      intro i j heq
      have hi : i.val < Q.length := by simpa [P] using i.isLt
      have hj : j.val < Q.length := by simpa [P] using j.isLt
      simp only [P, List.getElem_map] at heq
      by_cases hi0 : i.val = 0 <;> by_cases hj0 : j.val = 0
      · exact Fin.ext (by omega)
      · obtain ⟨v, hv, hqv⟩ := hpos_some j.val hj (by omega)
        have hqi : proj Q[i.val] = x := by
          rw [show Q[i.val]'hi = Q.head hQne by rw [List.head_eq_getElem]; congr 1]; exact hP0
        rw [hqi, hqv] at heq; exact ((mem_erase.mp hv).1 heq.symm).elim
      · obtain ⟨v, hv, hqv⟩ := hpos_some i.val hi (by omega)
        have hqj : proj Q[j.val] = x := by
          rw [show Q[j.val]'hj = Q.head hQne by rw [List.head_eq_getElem]; congr 1]; exact hP0
        rw [hqj, hqv] at heq; exact ((mem_erase.mp hv).1 heq).elim
      · obtain ⟨v1, _, hq1⟩ := hpos_some i.val hi (by omega)
        obtain ⟨v2, _, hq2⟩ := hpos_some j.val hj (by omega)
        rw [hq1, hq2] at heq
        have hqeq : Q[i.val]'hi = Q[j.val]'hj := hq1.trans ((congrArg some heq).trans hq2.symm)
        have hinj := (List.nodup_iff_injective_getElem.mp hQsp.1) (a₁ := ⟨i.val, hi⟩) (a₂ := ⟨j.val, hj⟩) hqeq
        exact Fin.ext (congrArg (Fin.val : Fin Q.length → ℕ) hinj)
    have hPch : P.IsChain G.Adj := by
      rw [List.isChain_iff_getElem]
      intro i hi
      have hi' : i + 1 < Q.length := by simpa [P] using hi
      simp only [P, List.getElem_map]
      have hadj := List.isChain_iff_getElem.mp hQsp.2 i hi'
      obtain ⟨v2, _, hq2⟩ := hpos_some (i + 1) hi' (by omega)
      by_cases hi0 : i = 0
      · have hq0_A : Q[i]'(by omega) ∈ A := by
          rw [show Q[i]'(by omega) = Q.head hQne by rw [List.head_eq_getElem]; congr 1]; exact hQhd
        rcases mem_insert.mp hq0_A with h1 | h1
        · rw [h1, hq2] at hadj ⊢; exact hadj
        · rw [mem_singleton.mp h1, hq2] at hadj ⊢; exact hadj
      · obtain ⟨v1, _, hq1⟩ := hpos_some i (by omega) (by omega)
        rw [hq1, hq2] at hadj ⊢; exact hadj
    refine ⟨⟨hPnd, hPch⟩, ?_, by simp; omega, by simp [hQne], by rw [List.head_map]; exact hP0,
      by rw [List.getLast_map]; exact hPlast_T, ?_, ?_⟩
    · intro v hv; obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hv
      rcases mem_insert.mp (hQmem a ha) with rfl | h
      · exact hx
      · obtain ⟨u, hu, rfl⟩ := mem_image.mp h; exact hu
    · intro k hk0 hkl hvT
      have hk' : k.val < Q.length := by simpa [P] using k.isLt
      obtain ⟨v, _, hqv⟩ := hpos_some k.val hk' hk0
      have hv_eq : (Q.map proj)[k.val]'k.isLt = v := by simp only [List.getElem_map, hqv]; rfl
      exact (hQint ⟨k.val, hk'⟩ hk0 (by simp at hkl; omega)).2
        (hqv ▸ mem_image_of_mem some (hv_eq ▸ hvT))
    · intro k hk0
      obtain ⟨v, _, hqv⟩ := hpos_some k.val k.isLt hk0
      change Q[k.val]'k.isLt = some (P[k.val]'(by simp [P]))
      simp only [P, List.getElem_map, hqv]; rfl
  obtain ⟨hP1sp, hP1mem, hP1len, hP1ne, hP1hd, hP1last, hP1int, hP1pos⟩ :=
    hproj_path Q1 hQ1ne hQ1sp hQ1mem hQ1len hQ1hd hQ1last hQ1int
  obtain ⟨hP2sp, hP2mem, hP2len, hP2ne, hP2hd, hP2last, hP2int, hP2pos⟩ :=
    hproj_path Q2 hQ2ne hQ2sp hQ2mem hQ2len hQ2hd hQ2last hQ2int
  let P1 := Q1.map proj
  let P2 := Q2.map proj
  have hP12_only_x : ∀ v ∈ P1, v ∈ P2 → v = x := by
    intro v hv1 hv2
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv1
    obtain ⟨j, hj, heq⟩ := List.getElem_of_mem hv2
    by_cases hi0 : i = 0
    · rw [show P1[i]'hi = P1.head hP1ne by rw [List.head_eq_getElem]; congr 1]; exact hP1hd
    · by_cases hj0 : j = 0
      · rw [← heq, show P2[j]'hj = P2.head hP2ne by rw [List.head_eq_getElem]; congr 1]; exact hP2hd
      · exfalso
        have hi' : i < Q1.length := by simpa [P1] using hi
        have hj' : j < Q2.length := by simpa [P2] using hj
        have hq1 := hP1pos ⟨i, hi'⟩ (by dsimp only; omega)
        have hq2 := hP2pos ⟨j, hj'⟩ (by dsimp only; omega)
        have hmem1 : some (P1[i]'hi) ∈ Q1 := hq1 ▸ List.getElem_mem hi'
        have hmem2 : some (P1[i]'hi) ∈ Q2 := (heq ▸ hq2) ▸ List.getElem_mem hj'
        exact hQ12disj _ hmem1 hmem2
  have hlast_ne : P1.getLast hP1ne ≠ P2.getLast hP2ne := by
    intro heq
    have hxT := hP12_only_x _ (List.getLast_mem hP1ne) (heq ▸ List.getLast_mem hP2ne)
    exact (mem_erase.mp (hTsub (hxT ▸ hP1last))).1 rfl
  exact ⟨P1, P2, hP1ne, hP2ne, hP1sp, hP2sp, hP1mem, hP2mem, hP1len, hP2len,
    hP1hd, hP2hd, hP1last, hP2last, hlast_ne, hP12_only_x, hP1int, hP2int⟩

/-! ### Port Component Classification (`§6.S2`) -/

/-- **§6.S2 Port Component Classification:** If `J` is a connected component of `S \ W`
    (with `W ⊆ S`, `2 ≤ W.card`, `IsTwoConnectedOn G S`) such that every simple path inside `J`
    of at least 3 vertices has endpoints seeing at most one common port in `W`, then `J` is either:
    a singleton (`J.card = 1`), an edge (`J.card = 2`), or a star (`3 ≤ J.card`) with center
    `c ∈ J` and sole leaf-port `w0 ∈ W`. -/
theorem port_component_classification [DecidableEq V] {G : SimpleGraph V}
    {S W J : Finset V} (h2c : IsTwoConnectedOn G S)
    (hWsub : W ⊆ S) (hW2 : 2 ≤ W.card) (hJ : J ∈ componentsIn G (S \ W))
    (hshort_port : ∀ L : List V, IsSimplePath G L → (∀ x ∈ L, x ∈ J) → 3 ≤ L.length →
      ∀ h : L ≠ [], ∀ w1 ∈ W, ∀ w2 ∈ W,
        G.Adj w1 (L.head h) → G.Adj w2 (L.getLast h) → w1 = w2) :
    J.card = 1 ∨ J.card = 2 ∨
    (3 ≤ J.card ∧ ∃ c ∈ J, ∃ w0 ∈ W,
      (∀ u ∈ J.erase c, G.Adj c u) ∧
      (∀ u ∈ J.erase c, ∀ v ∈ J.erase c, ¬ G.Adj u v) ∧
      (∀ u ∈ J.erase c, ∀ w ∈ W, G.Adj u w ↔ w = w0)) := by
  by_cases hJ1 : J.card = 1
  · exact Or.inl hJ1
  by_cases hJ2 : J.card = 2
  · exact Or.inr (Or.inl hJ2)
  have hJ3 : 3 ≤ J.card := by have := card_pos.mpr (componentsIn_nonempty hJ); omega
  right; right
  -- Step 1: Every vertex `x ∈ J` has a neighbor in `W` (by `menger_fan_two` to `W`)!
  have hhas_port : ∀ x ∈ J, ∃ w ∈ W, G.Adj w x := by
    intro x hxJ
    have hxS : x ∈ S := (mem_sdiff.mp (componentsIn_subset hJ hxJ)).1
    have hxNW : x ∉ W := (mem_sdiff.mp (componentsIn_subset hJ hxJ)).2
    have hW_e : W ⊆ S.erase x := fun w hw => mem_erase.mpr ⟨fun h => hxNW (h ▸ hw), hWsub hw⟩
    obtain ⟨P1, P2, hP1ne, hP2ne, hP1sp, hP2sp, hP1mem, hP2mem, hP1len, hP2len,
      hP1hd, hP2hd, hP1last, hP2last, hlast_ne, hP12_only, hP1int, hP2int⟩ :=
      menger_fan_two h2c hxS hW_e hW2
    -- Every vertex of `P1.dropLast` and `P2.dropLast` lies in `J`!
    have hdrop_J : ∀ (P : List V) (hPne : P ≠ []), IsSimplePath G P → (∀ v ∈ P, v ∈ S) →
        P.head hPne = x → (∀ k : Fin P.length, 0 < k.val → k.val + 1 < P.length → P[k] ∉ W) →
        ∀ i : ℕ, (hi : i < P.dropLast.length) → P.dropLast[i]'hi ∈ J := by
      intro P hPne hPsp hPmem hPhd hPint i
      induction i with
      | zero =>
        intro hi
        rw [List.getElem_dropLast, ← List.head_eq_getElem hPne, hPhd]; exact hxJ
      | succ k ih =>
        intro hi
        have hprev := ih (by omega)
        have hlt : k + 1 < P.length := by rw [List.length_dropLast] at hi; omega
        have hlt1 : k + 1 + 1 < P.length := by rw [List.length_dropLast] at hi; omega
        have hcur_NW : P.dropLast[k + 1]'hi ∉ W := by
          rw [List.getElem_dropLast]; exact hPint ⟨k + 1, hlt⟩ (by dsimp only; omega) (by dsimp only; omega)
        have hcur_S : P.dropLast[k + 1]'hi ∈ S := hPmem _ (List.mem_of_mem_dropLast (List.getElem_mem hi))
        have hadj : G.Adj (P.dropLast[k]'(by omega)) (P.dropLast[k + 1]'hi) := by
          rw [List.getElem_dropLast, List.getElem_dropLast]
          exact List.isChain_iff_getElem.mp hPsp.2 k (by omega)
        exact componentsIn_no_edge_out hJ hprev (mem_sdiff.mpr ⟨hcur_S, hcur_NW⟩) hadj
    by_cases h1 : P1.length = 2
    · refine ⟨P1.getLast hP1ne, hP1last, ?_⟩
      have hadj := List.isChain_iff_getElem.mp hP1sp.2 0 (by omega)
      have h0 : P1[0]'(by omega) = x := by rw [← List.head_eq_getElem hP1ne, hP1hd]
      have h1' : P1[1]'(by omega) = P1.getLast hP1ne := by rw [List.getLast_eq_getElem]; congr 1; omega
      rw [h0, h1'] at hadj; exact hadj.symm
    · by_cases h2 : P2.length = 2
      · refine ⟨P2.getLast hP2ne, hP2last, ?_⟩
        have hadj := List.isChain_iff_getElem.mp hP2sp.2 0 (by omega)
        have h0 : P2[0]'(by omega) = x := by rw [← List.head_eq_getElem hP2ne, hP2hd]
        have h1' : P2[1]'(by omega) = P2.getLast hP2ne := by rw [List.getLast_eq_getElem]; congr 1; omega
        rw [h0, h1'] at hadj; exact hadj.symm
      · -- Both `P1.dropLast` and `P2.dropLast` have `≥ 2` vertices in `J`, so `P1.dropLast.reverse ++ P2.dropLast.tail` has `≥ 3` vertices in `J` joining neighbors of `P1.getLast ≠ P2.getLast`!
        exfalso
        let A1 := P1.dropLast.reverse
        let A2 := P2.dropLast
        have hA1sp : IsSimplePath G A1 := ⟨List.nodup_reverse.mpr (hP1sp.1.sublist (List.dropLast_sublist P1)),
          isChain_reverse_of_symm (hP1sp.2.prefix (List.dropLast_prefix P1))⟩
        have hA2sp : IsSimplePath G A2 := ⟨hP2sp.1.sublist (List.dropLast_sublist P2),
          hP2sp.2.prefix (List.dropLast_prefix P2)⟩
        have hA1ne : A1 ≠ [] := by intro h; have := congrArg List.length h; simp [A1] at this; omega
        have hA2ne : A2 ≠ [] := by intro h; have := congrArg List.length h; simp [A2] at this; omega
        have hA1last : A1.getLast hA1ne = x := by
          dsimp only [A1]; rw [List.getLast_reverse, List.head_eq_getElem, List.getElem_dropLast,
            ← List.head_eq_getElem hP1ne, hP1hd]
        have hA2hd : A2.head hA2ne = x := by
          dsimp only [A2]; rw [List.head_eq_getElem, List.getElem_dropLast, ← List.head_eq_getElem hP2ne, hP2hd]
        have hA12_disj : ∀ a ∈ A1, ∀ b ∈ A2.tail, a ≠ b := by
          intro a ha b hb heq; subst heq
          have ha1 : a ∈ P1 := List.mem_of_mem_dropLast (List.mem_reverse.mp ha)
          have hb2 : a ∈ P2 := List.mem_of_mem_dropLast (List.mem_of_mem_tail hb)
          have hax : a = x := hP12_only a ha1 hb2
          exact mem_tail_ne_head hA2sp.1 hA2ne hb (hax.trans hA2hd.symm)
        obtain ⟨hLsp, hLne, hLhd, hLlast, hLmem_iff⟩ :=
          concat_simplePath hA1sp hA2sp hA1ne hA2ne (hA1last.trans hA2hd.symm) hA12_disj
        let L := A1 ++ A2.tail
        have hLmemJ : ∀ v ∈ L, v ∈ J := by
          intro v hv; rw [hLmem_iff] at hv
          rcases hv with h | h
          · obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem (List.mem_reverse.mp h)
            exact hdrop_J P1 hP1ne hP1sp hP1mem hP1hd hP1int idx hidx
          · obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem h
            exact hdrop_J P2 hP2ne hP2sp hP2mem hP2hd hP2int idx hidx
        have hLlen3 : 3 ≤ L.length := by
          simp only [L, A1, A2, List.length_append, List.length_reverse, List.length_tail, List.length_dropLast]
          omega
        have hadj_hd : G.Adj (P1.getLast hP1ne) (L.head hLne) := by
          rw [hLhd]; dsimp only [A1]; rw [List.head_reverse, List.getLast_eq_getElem, List.getLast_eq_getElem,
            List.getElem_dropLast]
          have hst := (List.isChain_iff_getElem.mp hP1sp.2 (P1.length - 2) (by omega)).symm
          convert hst using 2
          · omega
          · simp; omega
        have hadj_last : G.Adj (P2.getLast hP2ne) (L.getLast hLne) := by
          rw [hLlast]; dsimp only [A2]; rw [List.getLast_eq_getElem, List.getLast_eq_getElem,
            List.getElem_dropLast]
          have hst := (List.isChain_iff_getElem.mp hP2sp.2 (P2.length - 2) (by omega)).symm
          convert hst using 2
          · omega
          · simp; omega
        exact hlast_ne (hshort_port L hLsp hLmemJ hLlen3 hLne _ hP1last _ hP2last hadj_hd hadj_last)
  -- Helper: any subset `K ⊆ J` whose every vertex has a neighbor in `K` (no isolates in `K`)
  -- and all of whose vertices share the same sole port `w0` forces ALL of `J` to have sole port `w0`, impossible!
  have hno_all_sole : ∀ (K : Finset V) (w0 : V), K ⊆ J → K.Nonempty → w0 ∈ W →
      (∀ u ∈ K, ∃ v ∈ K, G.Adj u v) →
      (∀ u ∈ K, ∀ w ∈ W, G.Adj w u → w = w0) → False := by
    intro K w0 hKJ hKne hw0W hKdeg hKsole
    -- Every `z ∈ J` has only `w0` as a port!
    have hall_sole : ∀ z ∈ J, ∀ w ∈ W, G.Adj w z → w = w0 := by
      intro z hzJ w hwW hwz
      by_cases hzK : z ∈ K
      · exact hKsole z hzK w hwW hwz
      · obtain ⟨k0, hk0K⟩ := hKne
        obtain ⟨L, hLsp, hLmem, hLne, hLhd, hLlast⟩ := componentsIn_connected hJ z hzJ k0 (hKJ hk0K)
        obtain ⟨P, hPsp, hPsub, _, hPne, hPhd, hPlast, hPdrop⟩ :=
          trim_path_first_hit hLsp hLne (hLlast ▸ hk0K)
        have hPlen2 : 2 ≤ P.length := by
          by_contra hlt
          have hpos := List.length_pos_iff_ne_nil.mpr hPne
          have hEq : P.head hPne = P.getLast hPne := by
            rw [List.head_eq_getElem, List.getLast_eq_getElem]; congr 1; omega
          exact hzK (hLhd ▸ hPhd ▸ hEq ▸ hPlast)
        obtain ⟨k1, hk1K, hk1_adj⟩ := hKdeg (P.getLast hPne) hPlast
        have hk1_not_P : k1 ∉ P := by
          intro hk1P
          have hne_last : k1 ≠ P.getLast hPne := hk1_adj.ne.symm
          have hdecomp := List.dropLast_append_getLast hPne
          rw [← hdecomp, List.mem_append, List.mem_singleton] at hk1P
          exact hPdrop k1 (hk1P.resolve_right hne_last) hk1K
        let P' := P ++ [k1]
        have hP'sp : IsSimplePath G P' := by
          refine ⟨by rw [List.nodup_append]; exact ⟨hPsp.1, List.nodup_singleton k1, fun a ha b hb heq => by rw [List.mem_singleton.mp hb] at heq; exact hk1_not_P (heq ▸ ha)⟩, ?_⟩
          rw [List.isChain_append]
          refine ⟨hPsp.2, List.isChain_singleton k1, fun a ha b hb => ?_⟩
          rw [List.getLast?_eq_some_getLast hPne, Option.mem_def, Option.some.injEq] at ha
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb
          rw [← ha, ← hb]; exact hk1_adj
        have hP'mem : ∀ v ∈ P', v ∈ J := fun v hv => by
          rcases List.mem_append.mp hv with h | h
          · exact hLmem v (hPsub v h)
          · rw [List.mem_singleton.mp h]; exact hKJ hk1K
        have hP'ne : P' ≠ [] := by simp [P']
        obtain ⟨wk1, hwk1W, hwk1_adj⟩ := hhas_port k1 (hKJ hk1K)
        have hwk1_eq : wk1 = w0 := hKsole k1 hk1K wk1 hwk1W hwk1_adj
        have hres := hshort_port P' hP'sp hP'mem (by simp [P']; omega) hP'ne w hwW wk1 hwk1W
          (by rw [List.head_append_of_ne_nil hPne, hPhd, hLhd]; exact hwz)
          (by rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)]; exact hwk1_adj)
        exact hres.trans hwk1_eq
    obtain ⟨w1, hw1W, w2, hw2W, hne, ⟨x1, hx1J, h1⟩, ⟨x2, hx2J, h2⟩⟩ :=
      comp_has_two_ports h2c hWsub hW2 hJ
    exact hne ((hall_sole x1 hx1J w1 hw1W h1).trans (hall_sole x2 hx2J w2 hw2W h2).symm)
  -- Step 2: `J` has no triangle and no 4-vertex simple path!
  have hno_tri : ∀ a ∈ J, ∀ b ∈ J, ∀ c ∈ J, G.Adj a b → G.Adj b c → ¬ G.Adj a c := by
    intro a ha b hb c hc hab hbc hac
    obtain ⟨w0, hw0W, hw0a⟩ := hhas_port a ha
    have hKsub : ({a, b, c} : Finset V) ⊆ J := by
      intro u hu; simp only [mem_insert, mem_singleton] at hu
      rcases hu with rfl | rfl | rfl <;> assumption
    refine hno_all_sole {a, b, c} w0 hKsub ⟨a, mem_insert_self _ _⟩ hw0W ?_ ?_
    · intro u hu; simp only [mem_insert, mem_singleton] at hu
      rcases hu with rfl | rfl | rfl
      · exact ⟨b, mem_insert_of_mem (mem_insert_self _ _), hab⟩
      · exact ⟨a, mem_insert_self _ _, hab.symm⟩
      · exact ⟨a, mem_insert_self _ _, hac.symm⟩
    · intro u hu w hwW hwu
      have h3 : ∀ x y z : V, x ∈ J → y ∈ J → z ∈ J → G.Adj x y → G.Adj y z → x ≠ z →
          ∀ w1 ∈ W, ∀ w2 ∈ W, G.Adj w1 x → G.Adj w2 z → w1 = w2 := by
        intro x y z hx hy hz hxy hyz hxz w1 hw1 w2 hw2 h1 h2
        refine hshort_port [x, y, z] ⟨by simp [hxy.ne, hxz, hyz.ne],
          List.isChain_cons_cons.mpr ⟨hxy, List.isChain_cons_cons.mpr ⟨hyz, List.isChain_singleton z⟩⟩⟩
          (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
          (by simp) (List.cons_ne_nil _ _) w1 hw1 w2 hw2 h1 h2
      obtain ⟨wb, hwbW, hwbb⟩ := hhas_port b hb
      have hba : wb = w0 := h3 b c a hb hc ha hbc hac.symm hab.ne.symm wb hwbW w0 hw0W hwbb hw0a
      simp only [mem_insert, mem_singleton] at hu
      rcases hu with hu | hu | hu
      · rw [hu] at hwu; exact (h3 a c b ha hc hb hac hbc.symm hab.ne w hwW wb hwbW hwu hwbb).trans hba
      · rw [hu] at hwu; exact h3 b c a hb hc ha hbc hac.symm hab.ne.symm w hwW w0 hw0W hwu hw0a
      · rw [hu] at hwu; exact h3 c b a hc hb ha hbc.symm hab.symm hac.ne.symm w hwW w0 hw0W hwu hw0a
  have hno_P4 : ∀ a b c d : V, a ∈ J → b ∈ J → c ∈ J → d ∈ J →
      [a, b, c, d].Nodup → G.Adj a b → G.Adj b c → ¬ G.Adj c d := by
    intro a b c d ha hb hc hd hnd hab hbc hcd
    obtain ⟨w0, hw0W, hw0a⟩ := hhas_port a ha
    have hKsub : ({a, b, c, d} : Finset V) ⊆ J := by
      intro u hu; simp only [mem_insert, mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl <;> assumption
    have hne_ac : a ≠ c := by simp only [List.nodup_cons, List.mem_cons, not_or] at hnd; exact hnd.1.2.1
    have hne_ad : a ≠ d := by simp only [List.nodup_cons, List.mem_cons, not_or] at hnd; exact hnd.1.2.2.1
    have hne_bd : b ≠ d := by simp only [List.nodup_cons, List.mem_cons, not_or] at hnd; exact hnd.2.1.2.1
    have h3 : ∀ x y z : V, x ∈ J → y ∈ J → z ∈ J → G.Adj x y → G.Adj y z → x ≠ z →
        ∀ w1 ∈ W, ∀ w2 ∈ W, G.Adj w1 x → G.Adj w2 z → w1 = w2 := by
      intro x y z hx hy hz hxy hyz hxz w1 hw1 w2 hw2 h1 h2
      refine hshort_port [x, y, z] ⟨by simp [hxy.ne, hxz, hyz.ne],
        List.isChain_cons_cons.mpr ⟨hxy, List.isChain_cons_cons.mpr ⟨hyz, List.isChain_singleton z⟩⟩⟩
        (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
        (by simp) (List.cons_ne_nil _ _) w1 hw1 w2 hw2 h1 h2
    have h4 : ∀ w1 ∈ W, ∀ w2 ∈ W, G.Adj w1 a → G.Adj w2 d → w1 = w2 := fun w1 hw1 w2 hw2 h1 h2 =>
      hshort_port [a, b, c, d] ⟨hnd, List.isChain_cons_cons.mpr ⟨hab, List.isChain_cons_cons.mpr ⟨hbc,
        List.isChain_cons_cons.mpr ⟨hcd, List.isChain_singleton d⟩⟩⟩⟩
        (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
        (by simp) (List.cons_ne_nil _ _) w1 hw1 w2 hw2 h1 h2
    obtain ⟨wd, hwdW, hwdd⟩ := hhas_port d hd
    have hda : wd = w0 := (h4 w0 hw0W wd hwdW hw0a hwdd).symm
    refine hno_all_sole {a, b, c, d} w0 hKsub ⟨a, mem_insert_self _ _⟩ hw0W ?_ ?_
    · intro u hu; simp only [mem_insert, mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl
      · exact ⟨b, mem_insert_of_mem (mem_insert_self _ _), hab⟩
      · exact ⟨a, mem_insert_self _ _, hab.symm⟩
      · exact ⟨b, mem_insert_of_mem (mem_insert_self _ _), hbc.symm⟩
      · exact ⟨c, mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)), hcd.symm⟩
    · intro u hu w hwW hwu
      simp only [mem_insert, mem_singleton] at hu
      rcases hu with hu | hu | hu | hu
      · rw [hu] at hwu; exact (h4 w hwW wd hwdW hwu hwdd).trans hda
      · rw [hu] at hwu; exact (h3 b c d hb hc hd hbc hcd hne_bd w hwW wd hwdW hwu hwdd).trans hda
      · rw [hu] at hwu; exact (h3 a b c ha hb hc hab hbc hne_ac w0 hw0W w hwW hw0a hwu).symm
      · rw [hu] at hwu; exact (h4 w0 hw0W w hwW hw0a hwu).symm
  -- Step 3: Since `J` is connected of size `≥ 3` with no `P_4`, find a 3-vertex path `[a, c, b]` in `J`;
  -- then `c` is adjacent to EVERY vertex of `J.erase c`!
  have hex_P3 : ∃ a c b : V, a ∈ J ∧ c ∈ J ∧ b ∈ J ∧ a ≠ b ∧ G.Adj a c ∧ G.Adj c b := by
    -- Pick two vertices `u ≠ v` in `J`, take a simple path between them: if length `≥ 3`, done;
    -- if length 2 (edge `u v`), take a third vertex `z ∈ J \ {u, v}` and connect it to `{u, v}`!
    obtain ⟨u, huJ, v, hvJ, huv⟩ := one_lt_card.mp (by omega : 1 < J.card)
    obtain ⟨L, hLsp, hLmem, hLne, hLhd, hLlast⟩ := componentsIn_connected hJ u huJ v hvJ
    have hL2 : 2 ≤ L.length := by
      by_contra hlt
      have hpos := List.length_pos_iff_ne_nil.mpr hLne
      have hEq : L.head hLne = L.getLast hLne := by rw [List.head_eq_getElem, List.getLast_eq_getElem]; congr 1; omega
      exact huv (hLhd.symm.trans (hEq.trans hLlast))
    by_cases hL3 : 3 ≤ L.length
    · refine ⟨L[0]'(by omega), L[1]'(by omega), L[2]'(by omega),
        hLmem _ (List.getElem_mem _), hLmem _ (List.getElem_mem _), hLmem _ (List.getElem_mem _),
        fun h => by have hinj := (List.nodup_iff_injective_getElem.mp hLsp.1) (a₁ := ⟨0, by omega⟩) (a₂ := ⟨2, by omega⟩) h; have := congrArg (Fin.val : Fin L.length → ℕ) hinj; dsimp only at this; omega,
        List.isChain_iff_getElem.mp hLsp.2 0 (by omega), List.isChain_iff_getElem.mp hLsp.2 1 (by omega)⟩
    · have huv_adj : G.Adj u v := by
        have hadj := List.isChain_iff_getElem.mp hLsp.2 0 (by omega)
        rw [show L[0]'(by omega) = u by rw [← List.head_eq_getElem hLne, hLhd],
            show L[1]'(by omega) = v by rw [← hLlast, List.getLast_eq_getElem]; congr 1; omega] at hadj
        exact hadj
      obtain ⟨z, hz⟩ := card_pos.mp (by
        have h1 := card_erase_of_mem huJ
        have h2 := card_erase_of_mem (mem_erase.mpr ⟨huv.symm, hvJ⟩); omega : 0 < ((J.erase u).erase v).card)
      have hzJ := mem_of_mem_erase (mem_of_mem_erase hz)
      have hzu := (mem_erase.mp (mem_of_mem_erase hz)).1
      have hzv := (mem_erase.mp hz).1
      obtain ⟨Lz, hLzsp, hLzmem, hLzne, hLzhd, hLzlast⟩ := componentsIn_connected hJ z hzJ u huJ
      obtain ⟨Pz, hPzsp, hPzsub, _, hPzne, hPzhd, hPzlast, hPzdrop⟩ :=
        trim_path_first_hit hLzsp hLzne (T := {u, v}) (hLzlast ▸ mem_insert_self _ _)
      have hPz2 : 2 ≤ Pz.length := by
        by_contra hlt
        have hpos := List.length_pos_iff_ne_nil.mpr hPzne
        have hEq : Pz.head hPzne = Pz.getLast hPzne := by rw [List.head_eq_getElem, List.getLast_eq_getElem]; congr 1; omega
        rw [hPzhd, hLzhd] at hEq
        rcases mem_insert.mp (hEq ▸ hPzlast) with h | h
        · exact hzu h
        · exact hzv (mem_singleton.mp h)
      let pen := Pz[Pz.length - 2]'(by omega)
      have hpenJ : pen ∈ J := hLzmem _ (hPzsub _ (List.getElem_mem _))
      have hpen_not_uv : pen ∉ ({u, v} : Finset V) := by
        have hmem_drop : pen ∈ Pz.dropLast := by
          have : pen = Pz.dropLast[Pz.length - 2]'(by rw [List.length_dropLast]; omega) := by
            rw [List.getElem_dropLast]
          rw [this]; exact List.getElem_mem _
        exact hPzdrop pen hmem_drop
      have hpen_adj : G.Adj pen (Pz.getLast hPzne) := by
        rw [List.getLast_eq_getElem]
        have hst := List.isChain_iff_getElem.mp hPzsp.2 (Pz.length - 2) (by omega)
        convert hst using 2; omega
      rcases mem_insert.mp hPzlast with hlast_u | hlast_v
      · rw [hlast_u] at hpen_adj
        exact ⟨pen, u, v, hpenJ, huJ, hvJ, fun h => hpen_not_uv (by rw [h]; exact mem_insert_of_mem (mem_singleton_self v)),
          hpen_adj, huv_adj⟩
      · rw [mem_singleton.mp hlast_v] at hpen_adj
        exact ⟨pen, v, u, hpenJ, hvJ, huJ, fun h => hpen_not_uv (by rw [h]; exact mem_insert_self _ _),
          hpen_adj, huv_adj.symm⟩
  obtain ⟨a, c, b, haJ, hcJ, hbJ, hab, hac, hcb⟩ := hex_P3
  -- Every `u ∈ J.erase c` is adjacent to `c`!
  have hstar_adj : ∀ u ∈ J.erase c, G.Adj c u := by
    intro u hu
    have huc : u ≠ c := (mem_erase.mp hu).1
    have huJ : u ∈ J := mem_of_mem_erase hu
    by_cases hua : u = a
    · exact hua ▸ hac.symm
    by_cases hub : u = b
    · exact hub ▸ hcb
    obtain ⟨L, hLsp, hLmem, hLne, hLhd, hLlast⟩ := componentsIn_connected hJ u huJ c hcJ
    obtain ⟨P, hPsp, hPsub, _, hPne, hPhd, hPlast, hPdrop⟩ :=
      trim_path_first_hit hLsp hLne (T := {a, c, b}) (hLlast ▸ mem_insert_of_mem (mem_insert_self _ _))
    have hP2 : 2 ≤ P.length := by
      by_contra hlt
      have hpos := List.length_pos_iff_ne_nil.mpr hPne
      have hEq : P.head hPne = P.getLast hPne := by rw [List.head_eq_getElem, List.getLast_eq_getElem]; congr 1; omega
      rw [hPhd, hLhd] at hEq
      have huT : u ∈ ({a, c, b} : Finset V) := hEq ▸ hPlast
      simp only [mem_insert, mem_singleton] at huT
      rcases huT with h | h | h <;> contradiction
    let pen := P[P.length - 2]'(by omega)
    have hpenJ : pen ∈ J := hLmem _ (hPsub _ (List.getElem_mem _))
    have hpen_NT : pen ∉ ({a, c, b} : Finset V) := by
      have : pen = P.dropLast[P.length - 2]'(by rw [List.length_dropLast]; omega) := by rw [List.getElem_dropLast]
      exact hPdrop pen (this ▸ List.getElem_mem _)
    have hpen_ne_a : pen ≠ a := fun h => hpen_NT (h ▸ mem_insert_self _ _)
    have hpen_ne_c : pen ≠ c := fun h => hpen_NT (h ▸ mem_insert_of_mem (mem_insert_self _ _))
    have hpen_ne_b : pen ≠ b := fun h => hpen_NT (h ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
    have hpen_adj : G.Adj pen (P.getLast hPne) := by
      rw [List.getLast_eq_getElem]
      have hst := List.isChain_iff_getElem.mp hPsp.2 (P.length - 2) (by omega)
      convert hst using 2; omega
    simp only [mem_insert, mem_singleton] at hPlast
    rcases hPlast with h1 | h1 | h1
    · rw [h1] at hpen_adj
      exact (hno_P4 pen a c b hpenJ haJ hcJ hbJ
        (by simp [hpen_ne_a, hpen_ne_c, hpen_ne_b, hac.ne, hab, hcb.ne]) hpen_adj hac hcb).elim
    · rw [h1] at hpen_adj
      by_cases hP3 : 3 ≤ P.length
      · let pen2 := P[P.length - 3]'(by omega)
        have hpen2J : pen2 ∈ J := hLmem _ (hPsub _ (List.getElem_mem _))
        have hpen2_NT : pen2 ∉ ({a, c, b} : Finset V) := by
          have : pen2 = P.dropLast[P.length - 3]'(by rw [List.length_dropLast]; omega) := by rw [List.getElem_dropLast]
          exact hPdrop pen2 (this ▸ List.getElem_mem _)
        have hpen2_ne_a : pen2 ≠ a := fun h => hpen2_NT (h ▸ mem_insert_self _ _)
        have hpen2_ne_c : pen2 ≠ c := fun h => hpen2_NT (h ▸ mem_insert_of_mem (mem_insert_self _ _))
        have hpen2_ne_pen : pen2 ≠ pen := fun h => by
          have hinj := (List.nodup_iff_injective_getElem.mp hPsp.1)
            (a₁ := ⟨P.length - 3, by omega⟩) (a₂ := ⟨P.length - 2, by omega⟩) h
          have hv := congrArg (Fin.val : Fin P.length → ℕ) hinj; dsimp only at hv; omega
        have hpen2_adj : G.Adj pen2 pen := by
          have hst := List.isChain_iff_getElem.mp hPsp.2 (P.length - 3) (by omega)
          convert hst using 2; omega
        exact (hno_P4 pen2 pen c a hpen2J hpenJ hcJ haJ
          (by simp [hpen2_ne_pen, hpen2_ne_c, hpen2_ne_a, hpen_ne_c, hpen_ne_a, hac.ne.symm])
          hpen2_adj hpen_adj hac.symm).elim
      · have hpen_eq_u : pen = u := by
          dsimp only [pen]; rw [← hLhd, ← hPhd, List.head_eq_getElem]; congr 1; omega
        exact (hpen_eq_u ▸ hpen_adj).symm
    · rw [h1] at hpen_adj
      exact (hno_P4 pen b c a hpenJ hbJ hcJ haJ
        (by simp [hpen_ne_b, hpen_ne_c, hpen_ne_a, hcb.ne.symm, hab.symm, hac.ne.symm])
        hpen_adj hcb.symm hac.symm).elim
  -- Step 4: Leaves are independent (no triangles) and all share the SAME sole port `w0 ∈ W`!
  obtain ⟨w0, hw0W, hw0a⟩ := hhas_port a haJ
  have hleaf_sole : ∀ u ∈ J.erase c, ∀ w ∈ W, G.Adj u w ↔ w = w0 := by
    have hpair_eq : ∀ u v : V, u ∈ J.erase c → v ∈ J.erase c → u ≠ v →
        ∀ w1 ∈ W, ∀ w2 ∈ W, G.Adj w1 u → G.Adj w2 v → w1 = w2 := by
      intro u v hu hv huv w1 hw1 w2 hw2 h1 h2
      have huc := hstar_adj u hu
      have hvc := hstar_adj v hv
      refine hshort_port [u, c, v] ⟨by simp [huc.ne.symm, huv, hvc.ne],
        List.isChain_cons_cons.mpr ⟨huc.symm, List.isChain_cons_cons.mpr ⟨hvc, List.isChain_singleton v⟩⟩⟩
        (fun z hz => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hz; rcases hz with rfl | rfl | rfl; exact mem_of_mem_erase hu; exact hcJ; exact mem_of_mem_erase hv)
        (by simp) (List.cons_ne_nil _ _) w1 hw1 w2 hw2 h1 h2
    have ha_ec : a ∈ J.erase c := mem_erase.mpr ⟨hac.ne, haJ⟩
    have hb_ec : b ∈ J.erase c := mem_erase.mpr ⟨hcb.ne.symm, hbJ⟩
    obtain ⟨wb, hwbW, hwbb⟩ := hhas_port b hbJ
    have hwb_eq : wb = w0 := (hpair_eq a b ha_ec hb_ec hab w0 hw0W wb hwbW hw0a hwbb).symm
    intro u hu w hwW
    constructor
    · intro huw
      by_cases hua : u = a
      · exact (hpair_eq a b ha_ec hb_ec hab w hwW wb hwbW (hua ▸ huw.symm) hwbb).trans hwb_eq
      · exact (hpair_eq a u ha_ec hu (Ne.symm hua) w0 hw0W w hwW hw0a huw.symm).symm
    · intro hw; rw [hw]
      obtain ⟨wu, hwuW, hwuu⟩ := hhas_port u (mem_of_mem_erase hu)
      have hwu_eq : wu = w0 := by
        by_cases hua : u = a
        · exact (hpair_eq a b ha_ec hb_ec hab wu hwuW wb hwbW (hua ▸ hwuu) hwbb).trans hwb_eq
        · exact (hpair_eq a u ha_ec hu (Ne.symm hua) w0 hw0W wu hwuW hw0a hwuu).symm
      exact (hwu_eq ▸ hwuu).symm
  exact ⟨hJ3, c, hcJ, w0, hw0W, hstar_adj,
    fun u hu v hv huv => hno_tri c hcJ u (mem_of_mem_erase hu) v (mem_of_mem_erase hv)
      (hstar_adj u hu) huv (hstar_adj v hv),
    hleaf_sole⟩

/-! ### Cyclic Distance, Ears, and Degree-3 Deletion Exterior Classification (`§6.S2`) -/

/-- Forward cyclic distance from `i` to `j` on a `c`-cycle. -/
def cycFwd (c : ℕ) (i j : Fin c) : ℕ := (j.val + c - i.val) % c

/-- Shortest cyclic distance between `i` and `j` on a `c`-cycle. -/
def cycDist (c : ℕ) (i j : Fin c) : ℕ := min (cycFwd c i j) (cycFwd c j i)

lemma cycFwd_self {c : ℕ} (i : Fin c) : cycFwd c i i = 0 := by
  unfold cycFwd
  have hi := i.isLt
  rw [show i.val + c - i.val = c by omega, Nat.mod_self]

lemma cycFwd_eq_sub_of_le {c : ℕ} {i j : Fin c} (h : i.val ≤ j.val) :
    cycFwd c i j = j.val - i.val := by
  unfold cycFwd
  have hi := i.isLt; have hj := j.isLt
  rw [show j.val + c - i.val = (j.val - i.val) + c by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt (by omega)]

lemma cycFwd_eq_of_gt {c : ℕ} {i j : Fin c} (h : j.val < i.val) :
    cycFwd c i j = j.val + c - i.val := by
  unfold cycFwd
  have hi := i.isLt; have hj := j.isLt
  exact Nat.mod_eq_of_lt (by omega)

lemma cycFwd_pos_and_lt {c : ℕ} {i j : Fin c} (hne : i ≠ j) :
    1 ≤ cycFwd c i j ∧ cycFwd c i j < c := by
  have hi := i.isLt; have hj := j.isLt
  have hval : i.val ≠ j.val := fun h => hne (Fin.ext h)
  by_cases h : i.val ≤ j.val
  · rw [cycFwd_eq_sub_of_le h]; omega
  · rw [cycFwd_eq_of_gt (by omega)]; omega

lemma cycFwd_add_rev {c : ℕ} {i j : Fin c} (hne : i ≠ j) :
    cycFwd c i j + cycFwd c j i = c := by
  have hi := i.isLt; have hj := j.isLt
  have hval : i.val ≠ j.val := fun h => hne (Fin.ext h)
  by_cases h : i.val ≤ j.val
  · rw [cycFwd_eq_sub_of_le h, cycFwd_eq_of_gt (by omega)]; omega
  · rw [cycFwd_eq_of_gt (by omega), cycFwd_eq_sub_of_le (by omega)]; omega

lemma cycFwd_step {c : ℕ} (i j : Fin c) :
    (i.val + cycFwd c i j) % c = j.val := by
  have hi := i.isLt; have hj := j.isLt
  by_cases h : i.val ≤ j.val
  · rw [cycFwd_eq_sub_of_le h, show i.val + (j.val - i.val) = j.val by omega, Nat.mod_eq_of_lt hj]
  · rw [cycFwd_eq_of_gt (by omega), show i.val + (j.val + c - i.val) = j.val + c by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hj]

lemma cycFwd_inj {c : ℕ} (b : Fin c) : Function.Injective (cycFwd c b) := by
  intro i j heq
  apply Fin.ext
  rw [← cycFwd_step b i, ← cycFwd_step b j, heq]

lemma cycDist_symm {c : ℕ} (i j : Fin c) : cycDist c i j = cycDist c j i :=
  min_comm _ _

lemma cycDist_self {c : ℕ} (i : Fin c) : cycDist c i i = 0 := by
  simp [cycDist, cycFwd_self]

lemma cycDist_le_cycFwd {c : ℕ} (i j : Fin c) : cycDist c i j ≤ cycFwd c i j :=
  min_le_left _ _

lemma two_mul_cycDist_le {c : ℕ} (i j : Fin c) : 2 * cycDist c i j ≤ c := by
  by_cases h : i = j
  · subst h; simp [cycDist_self]
  · have hsum := cycFwd_add_rev h
    have h1 := min_le_left (cycFwd c i j) (cycFwd c j i)
    have h2 := min_le_right (cycFwd c i j) (cycFwd c j i)
    unfold cycDist; omega

lemma cycDist_pos_of_ne {c : ℕ} {i j : Fin c} (hne : i ≠ j) : 1 ≤ cycDist c i j := by
  have h1 := (cycFwd_pos_and_lt hne).1
  have h2 := (cycFwd_pos_and_lt hne.symm).1
  unfold cycDist; omega

lemma cycFwd_sub_eq_cycFwd {c : ℕ} (b u v : Fin c) (h : cycFwd c b u ≤ cycFwd c b v) :
    cycFwd c u v = cycFwd c b v - cycFwd c b u := by
  have hc : 0 < c := Nat.lt_of_le_of_lt (Nat.zero_le _) b.isLt
  have hbu : cycFwd c b u < c := by
    by_cases h1 : b = u
    · subst h1; rw [cycFwd_self]; exact hc
    · exact (cycFwd_pos_and_lt h1).2
  have hbv : cycFwd c b v < c := by
    by_cases h1 : b = v
    · subst h1; rw [cycFwd_self]; exact hc
    · exact (cycFwd_pos_and_lt h1).2
  let d := cycFwd c b v - cycFwd c b u
  have hd_lt : d < c := by omega
  have hstep : (u.val + d) % c = v.val := by
    rw [← cycFwd_step b u, Nat.mod_add_mod, Nat.add_assoc,
      show cycFwd c b u + d = cycFwd c b v by dsimp only [d]; omega]
    exact cycFwd_step b v
  have hv_lt := v.isLt; have hu_lt := u.isLt
  by_cases huv : u.val + d < c
  · have hv_eq : u.val + d = v.val := by rw [Nat.mod_eq_of_lt huv] at hstep; exact hstep
    rw [cycFwd_eq_sub_of_le (by omega)]; omega
  · have hv_eq : u.val + d - c = v.val := by
      have : (u.val + d) % c = u.val + d - c := by
        conv_lhs => rw [show u.val + d = (u.val + d - c) + c by omega]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [this] at hstep; exact hstep
    rw [cycFwd_eq_of_gt (by omega)]; omega

/-- **§6.S2 Ear Length Bound:** Any ear `P` joining distinct vertices `C i` and `C j` of a
    longest cycle `C` (`3 ≤ c`) with strict interior avoiding `C` has edge-length
    `P.length - 1 ≤ cycDist c i j`. -/
lemma ear_length_le_cycDist {G : SimpleGraph V} {S : Finset V} {c : ℕ}
    {C : Fin c → V} (hc3 : 3 ≤ c) (hinj : Function.Injective C)
    (hCmem : ∀ i, C i ∈ S)
    (hCadj : ∀ i : Fin c, G.Adj (C i) (C ⟨(i.val + 1) % c, Nat.mod_lt _ (by omega)⟩))
    (hmax : ∀ L, c < L → ¬ HasCycleIn G S L)
    {i j : Fin c} (hij : i ≠ j) {P : List V}
    (hPsp : IsSimplePath G P) (hPmem : ∀ x ∈ P, x ∈ S)
    (hPlen : 2 ≤ P.length) (hPne : P ≠ [])
    (hPhd : P.head hPne = C i) (hPlast : P.getLast hPne = C j)
    (hPint : ∀ k : Fin P.length, 0 < k.val → k.val + 1 < P.length → ∀ r : Fin c, P[k] ≠ C r) :
    P.length - 1 ≤ cycDist c i j := by
  have h1 : P.length - 1 ≤ cycFwd c i j := by
    have ⟨hd1, hdc⟩ := cycFwd_pos_and_lt hij
    have hPlast' : P.getLast hPne = C ⟨(i.val + cycFwd c i j) % c, Nat.mod_lt _ (by omega)⟩ := by
      rw [hPlast]; congr 1; exact Fin.ext (cycFwd_step i j).symm
    have hcyc := cycle_replace_arc hc3 hinj hCmem hCadj i (cycFwd c i j) hd1 hdc
      hPsp hPmem hPlen hPne hPhd hPlast' hPint
    by_contra hgt; exact hmax _ (by omega) hcyc
  have h2 : P.length - 1 ≤ cycFwd c j i := by
    have ⟨hd1, hdc⟩ := cycFwd_pos_and_lt hij.symm
    have hRne : P.reverse ≠ [] := List.reverse_ne_nil_iff.mpr hPne
    have hRhd : P.reverse.head hRne = C j := by rw [List.head_reverse, hPlast]
    have hRlast : P.reverse.getLast hRne = C ⟨(j.val + cycFwd c j i) % c, Nat.mod_lt _ (by omega)⟩ := by
      rw [List.getLast_reverse, hPhd]; congr 1; exact Fin.ext (cycFwd_step j i).symm
    have hRint : ∀ k : Fin P.reverse.length, 0 < k.val → k.val + 1 < P.reverse.length →
        ∀ r : Fin c, P.reverse[k] ≠ C r := by
      intro k hk0 hkl r
      have hk_lt : k.val < P.length := by simpa using k.isLt
      have hkl' : k.val + 1 < P.length := by simpa using hkl
      change P.reverse[k.val]'k.isLt ≠ C r
      rw [List.getElem_reverse]
      exact hPint ⟨P.length - 1 - k.val, by omega⟩ (by dsimp only; omega) (by dsimp only; omega) r
    have hcyc := cycle_replace_arc hc3 hinj hCmem hCadj j (cycFwd c j i) hd1 hdc
      hPsp.reverse (fun x hx => hPmem x (List.mem_reverse.mp hx)) (by simp; omega) hRne hRhd hRlast hRint
    by_contra hgt; rw [List.length_reverse] at hcyc; exact hmax _ (by omega) hcyc
  exact le_min h1 h2

/-- Any pairwise nonconsecutive subset `M ⊆ Fin c` (`3 ≤ c`) has `2 * M.card ≤ c`. -/
lemma cyclic_nonconsec_bound {c : ℕ} (hc : 3 ≤ c) {M : Finset (Fin c)}
    (hnc : ∀ u ∈ M, ∀ v ∈ M, u ≠ v → 2 ≤ cycDist c u v) :
    2 * M.card ≤ c := by
  let f : Fin c → Fin c := fun i => ⟨(i.val + 1) % c, Nat.mod_lt _ (by omega)⟩
  have hf_inj : Function.Injective f := by
    intro i j heq
    have hv := congrArg Fin.val heq; dsimp only [f] at hv
    have hi := i.isLt; have hj := j.isLt
    by_cases h1 : i.val + 1 < c <;> by_cases h2 : j.val + 1 < c
    · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hv; exact Fin.ext (by omega)
    · rw [Nat.mod_eq_of_lt h1, show j.val + 1 = c by omega, Nat.mod_self] at hv; omega
    · rw [show i.val + 1 = c by omega, Nat.mod_self, Nat.mod_eq_of_lt h2] at hv; omega
    · exact Fin.ext (by omega)
  have hdisj : Disjoint M (M.image f) := by
    rw [Finset.disjoint_left]
    intro a haM haImg
    obtain ⟨b, hbM, rfl⟩ := mem_image.mp haImg
    have hne : b ≠ f b := by
      intro h; have hv := congrArg Fin.val h; dsimp only [f] at hv
      have hb := b.isLt
      by_cases h1 : b.val + 1 < c
      · rw [Nat.mod_eq_of_lt h1] at hv; omega
      · rw [show b.val + 1 = c by omega, Nat.mod_self] at hv; omega
    have hfwd : cycFwd c b (f b) = 1 := by
      have hb := b.isLt; dsimp only [f]
      by_cases h1 : b.val + 1 < c
      · rw [cycFwd_eq_sub_of_le (by dsimp only; rw [Nat.mod_eq_of_lt h1]; omega)]
        dsimp only; rw [Nat.mod_eq_of_lt h1]; omega
      · rw [cycFwd_eq_of_gt (by dsimp only; rw [show b.val + 1 = c by omega, Nat.mod_self]; omega)]
        dsimp only; rw [show b.val + 1 = c by omega, Nat.mod_self]; omega
    have hdist := hnc b hbM (f b) haM hne
    have hle := cycDist_le_cycFwd b (f b)
    omega
  have hcard_u : (M ∪ M.image f).card ≤ c := by
    have := card_le_univ (M ∪ M.image f)
    simpa [Fintype.card_fin] using this
  rw [card_union_of_disjoint hdisj, card_image_of_injective _ hf_inj] at hcard_u
  omega

/-- **§6.S2 Cyclic Gap Bound:** If `M ⊆ Fin c` (`3 ≤ c`) is pairwise nonconsecutive,
    `(M.erase b).Nonempty`, and every `u ∈ M.erase b` has `p + 2 ≤ cycDist c b u`,
    then `2 * p + 2 * (M.erase b).card + 2 ≤ c`. In particular `2 * p + 2 * M.card ≤ c`
    when `b ∈ M`, and `2 * p + 2 * M.card + 2 ≤ c` when `b ∉ M`. -/
lemma cyclic_gap_bound {c p : ℕ} (_hc : 3 ≤ c) {M : Finset (Fin c)} {b : Fin c}
    (hnc : ∀ u ∈ M, ∀ v ∈ M, u ≠ v → 2 ≤ cycDist c u v)
    (hne : (M.erase b).Nonempty)
    (hfar : ∀ u ∈ M, u ≠ b → p + 2 ≤ cycDist c b u) :
    2 * p + 2 * (M.erase b).card + 2 ≤ c := by
  let M' := M.erase b
  let S : Finset ℕ := M'.image (cycFwd c b)
  have hScard : S.card = M'.card := card_image_of_injective _ (cycFwd_inj b)
  have hSbounds : ∀ t ∈ S, p + 2 ≤ t ∧ t + (p + 2) ≤ c := by
    intro t ht
    obtain ⟨u, huM', rfl⟩ := mem_image.mp ht
    have hub : u ≠ b := (mem_erase.mp huM').1
    have huM : u ∈ M := mem_of_mem_erase huM'
    have hdist := hfar u huM hub
    have h1 := cycDist_le_cycFwd b u
    have h2 : cycDist c b u ≤ cycFwd c u b := min_le_right _ _
    have hsum := cycFwd_add_rev hub.symm
    omega
  -- In particular `2 * (p + 2) ≤ c`.
  obtain ⟨u0, hu0⟩ := hne
  have ⟨h0a, h0b⟩ := hSbounds (cycFwd c b u0) (mem_image_of_mem _ hu0)
  have h2p4 : 2 * p + 4 ≤ c := by omega
  -- `S` and `S.image (· + 1)` are disjoint subsets of `Icc (p + 2) (c - p - 1)`.
  have hdisj : Disjoint S (S.image (· + 1)) := by
    rw [Finset.disjoint_left]
    intro t ht1 ht2
    obtain ⟨u2, hu2M', rfl⟩ := mem_image.mp ht1
    obtain ⟨t1, ht1', ht1_eq⟩ := mem_image.mp ht2
    obtain ⟨u1, hu1M', rfl⟩ := mem_image.mp ht1'
    have hle : cycFwd c b u1 ≤ cycFwd c b u2 := by omega
    have hfwd1 : cycFwd c u1 u2 = 1 := by rw [cycFwd_sub_eq_cycFwd b u1 u2 hle]; omega
    have hne12 : u1 ≠ u2 := fun h => by rw [h] at ht1_eq; omega
    have hdist := hnc u1 (mem_of_mem_erase hu1M') u2 (mem_of_mem_erase hu2M') hne12
    have hle' := cycDist_le_cycFwd u1 u2
    omega
  have hsub : S ∪ S.image (· + 1) ⊆ Icc (p + 2) (c - p - 1) := by
    intro t ht
    rw [mem_Icc]
    rcases mem_union.mp ht with h | h
    · have ⟨ha, hb⟩ := hSbounds t h; omega
    · obtain ⟨t0, ht0, rfl⟩ := mem_image.mp h
      have ⟨ha, hb⟩ := hSbounds t0 ht0; omega
  have hcard_le := card_le_card hsub
  rw [card_union_of_disjoint hdisj, card_image_of_injective S (fun _ _ h => by omega),
    Nat.card_Icc, hScard] at hcard_le
  dsimp only [M'] at hcard_le; omega

/-- If `D` is 2-connected and every simple `u, v`-path in `D` has at most 3 vertices (2 edges),
    then every `w ∈ D \ {u, v}` has neighborhood in `D` equal to `{u, v}`. -/
private lemma twoConnected_max_path_le3_off_pair [DecidableEq V] {G : SimpleGraph V}
    {D : Finset V} {u v : V} (h2c : IsTwoConnectedOn G D)
    (hu : u ∈ D) (hv : v ∈ D) (huv : u ≠ v)
    (hshort : ∀ L : List V, IsSimplePath G L → (∀ a ∈ L, a ∈ D) →
      ∀ hne : L ≠ [], L.head hne = u → L.getLast hne = v → L.length ≤ 3) :
    ∀ w ∈ D, w ≠ u → w ≠ v →
      G.Adj w u ∧ G.Adj w v ∧ ∀ z ∈ D, G.Adj w z → z = u ∨ z = v := by
  intro w hwD hwu hwv
  let W : Finset V := {u, v}
  have hWsub : W ⊆ D := by
    intro a ha; rcases mem_insert.mp ha with rfl | h; exact hu; rw [mem_singleton.mp h]; exact hv
  have hW2 : 2 ≤ W.card := by rw [card_pair huv]
  have hw_sd : w ∈ D \ W := mem_sdiff.mpr ⟨hwD, fun h => by
    rcases mem_insert.mp h with h1 | h1; exact hwu h1; exact hwv (mem_singleton.mp h1)⟩
  let K := compIn G (D \ W) w
  have hKmem : K ∈ componentsIn G (D \ W) := mem_image_of_mem _ hw_sd
  have hwK : w ∈ K := mem_filter.mpr ⟨hw_sd, reachableIn_refl hw_sd⟩
  -- `K` MUST be a singleton `{w}`!
  have hK1 : K.card = 1 := by
    by_contra hne1
    have hK2 : 2 ≤ K.card := by have := card_pos.mpr (componentsIn_nonempty hKmem); omega
    obtain ⟨pa, hpaW, _, _, _, ⟨xa, hxaK, hpa_adj⟩, _⟩ := comp_has_two_ports h2c hWsub hW2 hKmem
    obtain ⟨x1, hx1K, x2, hx2K, pb, hpbW, hx12, hpab, hpa1, hpb2⟩ :=
      comp_nonsingleton_two_attachments_from h2c hWsub hW2 hKmem hK2 hpaW hxaK hpa_adj
    -- Order `(x1, x2)` so `u` attaches to `yu` and `v` attaches to `yv` (`yu ≠ yv`).
    obtain ⟨yu, hyuK, yv, hyvK, hyuv, huyu, hvyv⟩ :
        ∃ yu ∈ K, ∃ yv ∈ K, yu ≠ yv ∧ G.Adj u yu ∧ G.Adj v yv := by
      rcases mem_insert.mp hpaW with rfl | hpa_v
      · have hpb_v : pb = v := by
          rcases mem_insert.mp hpbW with h | h
          · exact (hpab h.symm).elim
          · exact mem_singleton.mp h
        exact ⟨x1, hx1K, x2, hx2K, hx12, hpa1, hpb_v ▸ hpb2⟩
      · have hpa_eq : pa = v := mem_singleton.mp hpa_v
        have hpb_u : pb = u := by
          rcases mem_insert.mp hpbW with h | h
          · exact h
          · exact (hpab (hpa_eq.trans (mem_singleton.mp h).symm)).elim
        exact ⟨x2, hx2K, x1, hx1K, hx12.symm, hpb_u ▸ hpb2, hpa_eq ▸ hpa1⟩
    obtain ⟨Q, hQsp, hQmem, hQne, hQhd, hQlast⟩ := componentsIn_connected hKmem yu hyuK yv hyvK
    have hQ2 : 2 ≤ Q.length := by
      by_contra hlt
      have hpos := List.length_pos_iff_ne_nil.mpr hQne
      have hEq : Q.head hQne = Q.getLast hQne := by
        rw [List.head_eq_getElem, List.getLast_eq_getElem]; congr 1; omega
      exact hyuv (hQhd.symm.trans (hEq.trans hQlast))
    have huNQ : u ∉ Q := fun h => (mem_sdiff.mp (componentsIn_subset hKmem (hQmem u h))).2 (mem_insert_self _ _)
    have hvNQ : v ∉ Q := fun h => (mem_sdiff.mp (componentsIn_subset hKmem (hQmem v h))).2 (mem_insert_of_mem (mem_singleton_self _))
    let L := u :: (Q ++ [v])
    have hLsp : IsSimplePath G L := by
      have hQv_nd : (Q ++ [v]).Nodup := by
        rw [List.nodup_append]
        exact ⟨hQsp.1, List.nodup_singleton v, fun a ha b hb heq => by
          rw [List.mem_singleton.mp hb] at heq; exact hvNQ (heq ▸ ha)⟩
      have hQv_ch : (Q ++ [v]).IsChain G.Adj := by
        rw [List.isChain_append]
        refine ⟨hQsp.2, List.isChain_singleton v, fun a ha b hb => ?_⟩
        rw [List.getLast?_eq_some_getLast hQne, Option.mem_def, Option.some.injEq] at ha
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb
        rw [← ha, hQlast, ← hb]; exact hvyv.symm
      refine ⟨List.nodup_cons.mpr ⟨fun h => by
        rcases List.mem_append.mp h with h1 | h1
        · exact huNQ h1
        · exact huv (List.mem_singleton.mp h1), hQv_nd⟩, ?_⟩
      cases hQ : Q with
      | nil => exact (hQne hQ).elim
      | cons q0 qt =>
        have hq0 : q0 = yu := by rw [← hQhd]; simp [hQ]
        dsimp only [L]; rw [hQ]; rw [hQ] at hQv_ch
        exact List.isChain_cons_cons.mpr ⟨hq0 ▸ huyu, hQv_ch⟩
    have hLmem : ∀ a ∈ L, a ∈ D := fun a ha => by
      rcases List.mem_cons.mp ha with rfl | ha'
      · exact hu
      · rcases List.mem_append.mp ha' with h1 | h1
        · exact (mem_sdiff.mp (componentsIn_subset hKmem (hQmem a h1))).1
        · rw [List.mem_singleton.mp h1]; exact hv
    have hLlast : L.getLast (List.cons_ne_nil _ _) = v := by
      dsimp only [L]
      rw [List.getLast_cons (by simp), List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)]
      rfl
    have hle := hshort L hLsp hLmem (List.cons_ne_nil _ _) rfl hLlast
    simp [L] at hle; omega
  have hKeq : K = {w} := by
    obtain ⟨a, ha⟩ := card_eq_one.mp hK1
    have hwa : w = a := mem_singleton.mp (ha ▸ hwK)
    rw [ha, hwa]
  -- By `comp_has_two_ports`, `w` sees BOTH `u` and `v`.
  obtain ⟨w1, hw1W, w2, hw2W, hw12, ⟨x1, hx1K, h1⟩, ⟨x2, hx2K, h2⟩⟩ :=
    comp_has_two_ports h2c hWsub hW2 hKmem
  have hx1w : x1 = w := mem_singleton.mp (hKeq ▸ hx1K)
  have hx2w : x2 = w := mem_singleton.mp (hKeq ▸ hx2K)
  rw [hx1w] at h1; rw [hx2w] at h2
  have hwu_adj : G.Adj w u := by
    rcases mem_insert.mp hw1W with rfl | h1'
    · exact h1.symm
    · have h1v : w1 = v := mem_singleton.mp h1'
      rcases mem_insert.mp hw2W with rfl | h2'
      · exact h2.symm
      · exact (hw12 (h1v.trans (mem_singleton.mp h2').symm)).elim
  have hwv_adj : G.Adj w v := by
    rcases mem_insert.mp hw1W with rfl | h1'
    · rcases mem_insert.mp hw2W with h2' | h2'
      · exact (hw12 h2'.symm).elim
      · exact (mem_singleton.mp h2' ▸ h2).symm
    · exact (mem_singleton.mp h1' ▸ h1).symm
  refine ⟨hwu_adj, hwv_adj, ?_⟩
  intro z hzD hwz
  by_contra hnot
  push Not at hnot
  have hz_sd : z ∈ D \ W := mem_sdiff.mpr ⟨hzD, fun h => by
    rcases mem_insert.mp h with h1 | h1; exact hnot.1 h1; exact hnot.2 (mem_singleton.mp h1)⟩
  have hzK : z ∈ K := componentsIn_no_edge_out hKmem hwK hz_sd hwz
  exact hwz.ne (mem_singleton.mp (hKeq ▸ hzK)).symm


/-- Minimal cut-side lemma (replaces block-cut trees for §6.S2): given a connected `H` (`3 ≤ H.card`)
    and a cut-side `(z0, U0)` (`z0 ∈ H`, `U0 ⊆ H.erase z0`, both `U0` and `H.erase z0 \ U0` nonempty,
    no edges between `U0` and `H.erase z0 \ U0`), there exists a minimal cut-side `(z, A)` with
    `A ⊆ U0` whose closure `insert z A` is either an edge (`A.card = 1`) or 2-connected,
    `z` has a neighbor in `A`, and `A` has no edges to `H.erase z \ A`. -/
private lemma exists_minimal_cut_side_in [DecidableEq V] {G : SimpleGraph V} {H : Finset V}
    (hconn : IsConnectedOn G H) {z0 : V} {U0 : Finset V}
    (hz0 : z0 ∈ H) (hU0sub : U0 ⊆ H.erase z0) (hU0ne : U0.Nonempty)
    (hU0out : (H.erase z0 \ U0).Nonempty)
    (hU0cut : ∀ u ∈ U0, ∀ v ∈ H.erase z0 \ U0, ¬ G.Adj u v) :
    ∃ (z : V) (A : Finset V), z ∈ H ∧ A ⊆ U0 ∧ A ⊆ H.erase z ∧ A.Nonempty ∧
      (H.erase z \ A).Nonempty ∧
      (∀ u ∈ A, ∀ v ∈ H.erase z \ A, ¬ G.Adj u v) ∧
      (∃ a ∈ A, G.Adj z a) ∧
      (A.card = 1 ∨ IsTwoConnectedOn G (insert z A)) := by
  let IsCS : V → Finset V → Prop := fun z A =>
    z ∈ H ∧ A ⊆ U0 ∧ A ⊆ H.erase z ∧ A.Nonempty ∧ (H.erase z \ A).Nonempty ∧
    ∀ u ∈ A, ∀ v ∈ H.erase z \ A, ¬ G.Adj u v
  let Sizes := (Icc 1 U0.card).filter (fun k => ∃ z A, IsCS z A ∧ A.card = k)
  have hSizes_ne : Sizes.Nonempty :=
    ⟨U0.card, mem_filter.mpr ⟨mem_Icc.mpr ⟨card_pos.mpr hU0ne, le_rfl⟩,
      z0, U0, ⟨hz0, Subset.rfl, hU0sub, hU0ne, hU0out, hU0cut⟩, rfl⟩⟩
  let kmin := Sizes.min' hSizes_ne
  obtain ⟨z, A, ⟨hzH, hAU0, hAez, hAne, hAout, hAcut⟩, hAcard⟩ :=
    (mem_filter.mp (min'_mem Sizes hSizes_ne)).2
  have hmin : ∀ z' A', IsCS z' A' → A.card ≤ A'.card := fun z' A' hcs => by
    rw [hAcard]
    exact min'_le Sizes A'.card (mem_filter.mpr ⟨mem_Icc.mpr ⟨card_pos.mpr hcs.2.2.2.1, card_le_card hcs.2.1⟩,
      z', A', hcs, rfl⟩)
  -- Fact A: `A` is connected!
  have hAconn : IsConnectedOn G A := by
    obtain ⟨a0, ha0⟩ := hAne
    let A1 := compIn G A a0
    have hA1mem : A1 ∈ componentsIn G A := mem_image_of_mem _ ha0
    have hA1sub : A1 ⊆ A := componentsIn_subset hA1mem
    have hA1eq : A1 = A := by
      by_contra hne
      have hlt : A1.card < A.card := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hA1sub, hne⟩)
      have hcs1 : IsCS z A1 := by
        refine ⟨hzH, hA1sub.trans hAU0, hA1sub.trans hAez, componentsIn_nonempty hA1mem, ?_, ?_⟩
        · obtain ⟨b, hb⟩ := hAout
          exact ⟨b, mem_sdiff.mpr ⟨(mem_sdiff.mp hb).1, fun h => (mem_sdiff.mp hb).2 (hA1sub h)⟩⟩
        · intro u hu1 v hv huv
          by_cases hvA : v ∈ A
          · exact (mem_sdiff.mp hv).2 (componentsIn_no_edge_out hA1mem hu1 hvA huv)
          · exact hAcut u (hA1sub hu1) v (mem_sdiff.mpr ⟨(mem_sdiff.mp hv).1, hvA⟩) huv
      have := hmin z A1 hcs1; omega
    intro u hu v hv
    obtain ⟨L, hsp, hm, hne, hhd, hlast⟩ := componentsIn_connected hA1mem u (hA1eq.symm ▸ hu) v (hA1eq.symm ▸ hv)
    exact ⟨L, hsp, fun a ha => hA1eq ▸ hm a ha, hne, hhd, hlast⟩
  -- Fact B: `z` has a neighbor in `A`!
  have hz_adj_A : ∃ a ∈ A, G.Adj z a := by
    obtain ⟨a0, ha0⟩ := hAne
    obtain ⟨b0, hb0⟩ := hAout
    obtain ⟨L, hLsp, hLmem, hLne, hLhd, hLlast⟩ := hconn a0 (mem_of_mem_erase (hAez ha0))
      b0 (mem_of_mem_erase (mem_sdiff.mp hb0).1)
    obtain ⟨P, hPsp, hPsub, _, hPne, hPhd, hPlast, hPdrop⟩ :=
      trim_path_first_hit hLsp hLne (T := H \ A) (hLlast ▸ mem_sdiff.mpr ⟨mem_of_mem_erase (mem_sdiff.mp hb0).1, (mem_sdiff.mp hb0).2⟩)
    have hP2 : 2 ≤ P.length := by
      by_contra hlt
      have hpos := List.length_pos_iff_ne_nil.mpr hPne
      have hEq : P.head hPne = P.getLast hPne := by
        rw [List.head_eq_getElem, List.getLast_eq_getElem]; congr 1; omega
      have hPa0 : P.getLast hPne = a0 := hEq.symm.trans (hPhd.trans hLhd)
      exact (mem_sdiff.mp hPlast).2 (hPa0 ▸ ha0)
    let pen := P[P.length - 2]'(by omega)
    have hpen_drop : pen ∈ P.dropLast := by
      have : pen = P.dropLast[P.length - 2]'(by rw [List.length_dropLast]; omega) := by rw [List.getElem_dropLast]
      rw [this]; exact List.getElem_mem _
    have hpenH : pen ∈ H := hLmem pen (hPsub pen (List.getElem_mem _))
    have hpenA : pen ∈ A := by
      by_contra hNA; exact hPdrop pen hpen_drop (mem_sdiff.mpr ⟨hpenH, hNA⟩)
    have hpen_adj : G.Adj pen (P.getLast hPne) := by
      rw [List.getLast_eq_getElem]
      have hst := List.isChain_iff_getElem.mp hPsp.2 (P.length - 2) (by omega)
      convert hst using 2; omega
    have hlast_eq_z : P.getLast hPne = z := by
      by_contra hnez
      exact hAcut pen hpenA (P.getLast hPne)
        (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hnez, (mem_sdiff.mp hPlast).1⟩, (mem_sdiff.mp hPlast).2⟩) hpen_adj
    exact ⟨pen, hpenA, (hlast_eq_z ▸ hpen_adj).symm⟩
  -- Fact C: Either `A.card = 1` or `IsTwoConnectedOn G (insert z A)`!
  refine ⟨z, A, hzH, hAU0, hAez, hAne, hAout, hAcut, hz_adj_A, ?_⟩
  by_cases hA1 : A.card = 1
  · exact Or.inl hA1
  right
  have hzNA : z ∉ A := fun h => (mem_erase.mp (hAez h)).1 rfl
  let D := insert z A
  have hDcard : 3 ≤ D.card := by
    rw [card_insert_of_notMem hzNA]; have := card_pos.mpr hAne; omega
  refine ⟨hDcard, ?_⟩
  intro w hwD
  by_cases hwz : w = z
  · rw [hwz, show D.erase z = A by exact erase_insert hzNA]
    exact hAconn
  · have hwA : w ∈ A := (mem_insert.mp hwD).resolve_left hwz
    have hwH : w ∈ H := mem_of_mem_erase (hAez hwA)
    by_contra hnot_conn
    have hz_in : z ∈ D.erase w := mem_erase.mpr ⟨Ne.symm hwz, mem_insert_self _ _⟩
    let K := compIn G (D.erase w) z
    have hKmem : K ∈ componentsIn G (D.erase w) := mem_image_of_mem _ hz_in
    have hzK : z ∈ K := mem_filter.mpr ⟨hz_in, reachableIn_refl hz_in⟩
    let A' := (D.erase w) \ K
    have hA'ne : A'.Nonempty := by
      by_contra hempty
      rw [not_nonempty_iff_eq_empty, sdiff_eq_empty_iff_subset] at hempty
      have hKeq : K = D.erase w := Subset.antisymm (componentsIn_subset hKmem) hempty
      exact hnot_conn fun u hu v hv => by
        obtain ⟨L, hsp, hm, hne, hhd, hlast⟩ := componentsIn_connected hKmem u (hKeq.symm ▸ hu) v (hKeq.symm ▸ hv)
        exact ⟨L, hsp, fun a ha => hKeq ▸ hm a ha, hne, hhd, hlast⟩
    have hA'subA : A' ⊆ A.erase w := by
      intro u hu
      have huDw := (mem_sdiff.mp hu).1
      have huNK := (mem_sdiff.mp hu).2
      have huw := (mem_erase.mp huDw).1
      have huD := mem_of_mem_erase huDw
      have huz : u ≠ z := fun h => huNK (h ▸ hzK)
      exact mem_erase.mpr ⟨huw, (mem_insert.mp huD).resolve_left huz⟩
    have hA'lt : A'.card < A.card := by
      have h1 := card_le_card hA'subA
      rw [card_erase_of_mem hwA] at h1
      have := card_pos.mpr hAne; omega
    have hcs' : IsCS w A' := by
      refine ⟨hwH, fun u hu => hAU0 (mem_of_mem_erase (hA'subA hu)),
        fun u hu => mem_erase.mpr ⟨(mem_erase.mp (hA'subA hu)).1, mem_of_mem_erase (hAez (mem_of_mem_erase (hA'subA hu)))⟩,
        hA'ne, ⟨z, mem_sdiff.mpr ⟨mem_erase.mpr ⟨Ne.symm hwz, hzH⟩, fun h => (mem_sdiff.mp h).2 hzK⟩⟩, ?_⟩
      intro u huA' v hv huv
      have huA : u ∈ A := mem_of_mem_erase (hA'subA huA')
      have hv_ew := (mem_sdiff.mp hv).1
      have hvNA' := (mem_sdiff.mp hv).2
      by_cases hvD : v ∈ D
      · have hv_Dw : v ∈ D.erase w := mem_erase.mpr ⟨(mem_erase.mp hv_ew).1, hvD⟩
        have hvK : v ∈ K := by
          by_contra hNK; exact hvNA' (mem_sdiff.mpr ⟨hv_Dw, hNK⟩)
        have huK : u ∈ K := componentsIn_no_edge_out hKmem hvK (mem_sdiff.mp huA').1 huv.symm
        exact (mem_sdiff.mp huA').2 huK
      · have hvz : v ≠ z := fun h => hvD (h ▸ mem_insert_self _ _)
        have hvNA : v ∉ A := fun h => hvD (mem_insert_of_mem h)
        exact hAcut u huA v (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hvz, mem_of_mem_erase hv_ew⟩, hvNA⟩) huv
    have := hmin w A' hcs'; omega

/-- Helper: in any 2-connected `D` with `z ≠ y` in `D`, there is a simple `z, y`-path in `D`
    of length `≥ 3` (passing through a third vertex `w ∈ D \ {z, y}`). -/
private lemma twoConnected_path_len3 [DecidableEq V] {G : SimpleGraph V}
    {D : Finset V} {z y : V} (h2c : IsTwoConnectedOn G D)
    (hz : z ∈ D) (hy : y ∈ D) (hzy : z ≠ y) :
    ∃ L : List V, IsSimplePath G L ∧ (∀ a ∈ L, a ∈ D) ∧ 3 ≤ L.length ∧
      ∃ hne : L ≠ [], L.head hne = z ∧ L.getLast hne = y := by
  have hrem : 0 < ((D.erase z).erase y).card := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hzy.symm, hy⟩), card_erase_of_mem hz]
    have := h2c.1; omega
  obtain ⟨w, hw⟩ := card_pos.mp hrem
  have hwy := (mem_erase.mp hw).1
  have hwz := (mem_erase.mp (mem_of_mem_erase hw)).1
  have hwD := mem_of_mem_erase (mem_of_mem_erase hw)
  let T : Finset V := {z, y}
  have hTsub : T ⊆ D.erase w := fun a ha => by
    rcases mem_insert.mp ha with rfl | h
    · exact mem_erase.mpr ⟨Ne.symm hwz, hz⟩
    · rw [mem_singleton.mp h]; exact mem_erase.mpr ⟨Ne.symm hwy, hy⟩
  have hT2 : 2 ≤ T.card := by rw [card_pair hzy]
  obtain ⟨P1, P2, hP1ne, hP2ne, hP1sp, hP2sp, hP1mem, hP2mem, hP1len, hP2len,
    hP1hd, hP2hd, hP1last, hP2last, hlast_ne, hP12_only, _, _⟩ :=
    menger_fan_two h2c hwD hTsub hT2
  -- Orient `(Q1, Q2)` so `Q1` ends at `z` and `Q2` ends at `y`.
  obtain ⟨Q1, Q2, hQ1ne, hQ2ne, hQ1sp, hQ2sp, hQ1mem, hQ2mem, hQ1len, hQ2len,
    hQ1hd, hQ2hd, hQ1last, hQ2last, hQ12_only⟩ :
      ∃ (Q1 Q2 : List V) (h1 : Q1 ≠ []) (h2 : Q2 ≠ []),
        IsSimplePath G Q1 ∧ IsSimplePath G Q2 ∧ (∀ a ∈ Q1, a ∈ D) ∧ (∀ a ∈ Q2, a ∈ D) ∧
        2 ≤ Q1.length ∧ 2 ≤ Q2.length ∧ Q1.head h1 = w ∧ Q2.head h2 = w ∧
        Q1.getLast h1 = z ∧ Q2.getLast h2 = y ∧ (∀ a ∈ Q1, a ∈ Q2 → a = w) := by
    rcases mem_insert.mp hP1last with h1z | h1y
    · have h2y : P2.getLast hP2ne = y := by
        rcases mem_insert.mp hP2last with h | h
        · exact (hlast_ne (h1z.trans h.symm)).elim
        · exact mem_singleton.mp h
      exact ⟨P1, P2, hP1ne, hP2ne, hP1sp, hP2sp, hP1mem, hP2mem, hP1len, hP2len,
        hP1hd, hP2hd, h1z, h2y, hP12_only⟩
    · have h1y' : P1.getLast hP1ne = y := mem_singleton.mp h1y
      have h2z : P2.getLast hP2ne = z := by
        rcases mem_insert.mp hP2last with h | h
        · exact h
        · exact (hlast_ne (h1y'.trans (mem_singleton.mp h).symm)).elim
      exact ⟨P2, P1, hP2ne, hP1ne, hP2sp, hP1sp, hP2mem, hP1mem, hP2len, hP1len,
        hP2hd, hP1hd, h2z, h1y', fun a ha2 ha1 => hP12_only a ha1 ha2⟩
  have hR1ne : Q1.reverse ≠ [] := List.reverse_ne_nil_iff.mpr hQ1ne
  have hR1last : Q1.reverse.getLast hR1ne = w := by rw [List.getLast_reverse, hQ1hd]
  have hdisj : ∀ a ∈ Q1.reverse, ∀ b ∈ Q2.tail, a ≠ b := by
    intro a ha b hb heq; subst heq
    have haw := hQ12_only a (List.mem_reverse.mp ha) (List.mem_of_mem_tail hb)
    exact mem_tail_ne_head hQ2sp.1 hQ2ne hb (haw.trans hQ2hd.symm)
  obtain ⟨hLsp, hLne, hLhd, hLlast, hLmem_iff⟩ :=
    concat_simplePath hQ1sp.reverse hQ2sp hR1ne hQ2ne (hR1last.trans hQ2hd.symm) hdisj
  refine ⟨Q1.reverse ++ Q2.tail, hLsp, fun a ha => ?_, ?_, hLne, ?_, ?_⟩
  · rw [hLmem_iff] at ha; rcases ha with h | h
    · exact hQ1mem a (List.mem_reverse.mp h)
    · exact hQ2mem a h
  · simp only [List.length_append, List.length_reverse, List.length_tail]; omega
  · rw [hLhd, List.head_reverse, hQ1last]
  · rw [hLlast, hQ2last]

/-- General cyclic distance packing bound: if `M ⊆ Fin c` (`3 ≤ c`, `2 ≤ M.card`) has pairwise
    cyclic distance `≥ k`, then `k * M.card ≤ c`. -/
lemma cyclic_dist_bound {c k : ℕ} (hc3 : 3 ≤ c) {M : Finset (Fin c)}
    (hM2 : 2 ≤ M.card)
    (hdist : ∀ u ∈ M, ∀ v ∈ M, u ≠ v → k ≤ cycDist c u v) :
    k * M.card ≤ c := by
  by_cases hk0 : k = 0
  · subst hk0; simp
  obtain ⟨u0, hu0, v0, hv0, huv0⟩ := one_lt_card.mp (by omega : 1 < M.card)
  have h2k : 2 * k ≤ c := by
    have h1 := hdist u0 hu0 v0 hv0 huv0
    have h2 := two_mul_cycDist_le u0 v0
    omega
  have hkc : k ≤ c := by omega
  have hmod_inj : ∀ (base a b : ℕ), base < c → a < c → b < c →
      (base + a) % c = (base + b) % c → a = b := by
    intro base a b hbase ha hb heq
    by_cases h1 : base + a < c <;> by_cases h2 : base + b < c
    · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at heq; omega
    · have hmb : (base + b) % c = base + b - c := by
        conv_lhs => rw [show base + b = (base + b - c) + c by omega]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [Nat.mod_eq_of_lt h1, hmb] at heq; omega
    · have hma : (base + a) % c = base + a - c := by
        conv_lhs => rw [show base + a = (base + a - c) + c by omega]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hma, Nat.mod_eq_of_lt h2] at heq; omega
    · have hma : (base + a) % c = base + a - c := by
        conv_lhs => rw [show base + a = (base + a - c) + c by omega]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have hmb : (base + b) % c = base + b - c := by
        conv_lhs => rw [show base + b = (base + b - c) + c by omega]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hma, hmb] at heq; omega
  let step : Fin c → ℕ → Fin c := fun i r => ⟨(i.val + r) % c, Nat.mod_lt _ (by omega)⟩
  let B : Fin c → Finset (Fin c) := fun i => (Finset.range k).image (step i)
  have hBcard : ∀ i : Fin c, (B i).card = k := fun i => by
    rw [card_image_of_injOn]
    · exact card_range k
    · intro r1 hr1 r2 hr2 heq
      rw [mem_coe, mem_range] at hr1 hr2
      exact hmod_inj i.val r1 r2 i.isLt (by omega) (by omega) (congrArg Fin.val heq)
  have hBdisj : (M : Set (Fin c)).PairwiseDisjoint B := by
    intro i hi j hj hij
    rw [Function.onFun, Finset.disjoint_left]
    intro x hxi hxj
    obtain ⟨r1, hr1, hr1eq⟩ := mem_image.mp hxi
    obtain ⟨r2, hr2, hr2eq⟩ := mem_image.mp hxj
    rw [mem_range] at hr1 hr2
    have hval : (i.val + r1) % c = (j.val + r2) % c := congrArg Fin.val (hr1eq.trans hr2eq.symm)
    have hfwd_of_mod : ∀ (a b : Fin c) (d : ℕ), d < c → (a.val + d) % c = b.val → cycFwd c a b = d := by
      intro a b d hd hstep
      have ha := a.isLt; have hb := b.isLt
      by_cases hlt : a.val + d < c
      · rw [Nat.mod_eq_of_lt hlt] at hstep
        rw [cycFwd_eq_sub_of_le (by omega)]; omega
      · have hm : (a.val + d) % c = a.val + d - c := by
          conv_lhs => rw [show a.val + d = (a.val + d - c) + c by omega]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hm] at hstep
        rw [cycFwd_eq_of_gt (by omega)]; omega
    by_cases hle : r1 ≤ r2
    · have hmod_ji : (j.val + (r2 - r1)) % c = i.val := by
        have hstep : (r1 + i.val) % c = (r1 + ((j.val + (r2 - r1)) % c)) % c := by
          rw [Nat.add_mod_mod, show r1 + i.val = i.val + r1 by omega,
            show r1 + (j.val + (r2 - r1)) = j.val + r2 by omega, hval]
        exact (hmod_inj r1 i.val ((j.val + (r2 - r1)) % c) (by omega) i.isLt
          (Nat.mod_lt _ (by omega)) hstep).symm
      have hfwd := hfwd_of_mod j i (r2 - r1) (by omega) hmod_ji
      have hd := hdist i hi j hj hij
      have hmin : cycDist c i j ≤ cycFwd c j i := min_le_right _ _
      omega
    · have hmod_ij : (i.val + (r1 - r2)) % c = j.val := by
        have hstep : (r2 + j.val) % c = (r2 + ((i.val + (r1 - r2)) % c)) % c := by
          rw [Nat.add_mod_mod, show r2 + j.val = j.val + r2 by omega,
            show r2 + (i.val + (r1 - r2)) = i.val + r1 by omega, hval]
        exact (hmod_inj r2 j.val ((i.val + (r1 - r2)) % c) (by omega) j.isLt
          (Nat.mod_lt _ (by omega)) hstep).symm
      have hfwd := hfwd_of_mod i j (r1 - r2) (by omega) hmod_ij
      have hd := hdist i hi j hj hij
      have hmin := cycDist_le_cycFwd i j
      omega
  have hcard_u : (M.biUnion B).card ≤ c := by
    have := card_le_univ (M.biUnion B)
    simpa [Fintype.card_fin] using this
  rw [card_biUnion hBdisj] at hcard_u
  have hsum : ∑ i ∈ M, (B i).card = M.card * k := by
    rw [sum_congr rfl (fun i _ => hBcard i), sum_const, smul_eq_mul]
  rw [hsum] at hcard_u
  rw [Nat.mul_comm]; exact hcard_u

/-- **Section 1.5.2 Off-Cycle Block Degree Lemma (`t = 5`):** Any subgraph `D ⊆ S \ C` (`2 ≤ D.card`,
    `3 ≤ c ≤ 11`) that is either an edge (`D.card = 2`) or 2-connected contains at least two
    distinct vertices of degree `≤ 3` inside `D`. -/
private lemma off_cycle_block_two_deg_le_three [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {S D : Finset V} {c : ℕ} {C : Fin c → V}
    (h2c : IsTwoConnectedOn G S) (hc3 : 3 ≤ c) (hc11 : c ≤ 11) (hinj : Function.Injective C)
    (hCmem : ∀ i, C i ∈ S)
    (hCadj : ∀ i : Fin c, G.Adj (C i) (C ⟨(i.val + 1) % c, Nat.mod_lt _ (by omega)⟩))
    (hmax : ∀ L, c < L → ¬ HasCycleIn G S L)
    (hDsub : D ⊆ S \ Finset.univ.image C) (hD2 : 2 ≤ D.card)
    (hDblock : D.card = 2 ∨ IsTwoConnectedOn G D) :
    ∃ x1 ∈ D, ∃ x2 ∈ D, x1 ≠ x2 ∧
      (D.filter (G.Adj x1)).card ≤ 3 ∧ (D.filter (G.Adj x2)).card ≤ 3 := by
  by_cases hDle4 : D.card ≤ 4
  · obtain ⟨x1, hx1, x2, hx2, hne⟩ := one_lt_card.mp (by omega : 1 < D.card)
    have hdeg_le : ∀ x ∈ D, (D.filter (G.Adj x)).card ≤ 3 := fun x hx => by
      have hsub : D.filter (G.Adj x) ⊆ D.erase x := fun y hy =>
        mem_erase.mpr ⟨(mem_filter.mp hy).2.ne.symm, (mem_filter.mp hy).1⟩
      have := card_le_card hsub
      rw [card_erase_of_mem hx] at this; omega
    exact ⟨x1, hx1, x2, hx2, hne, hdeg_le x1 hx1, hdeg_le x2 hx2⟩
  · have hD2c : IsTwoConnectedOn G D := hDblock.resolve_left (by omega)
    let Cset := Finset.univ.image C
    have hCsub : Cset ⊆ S := fun x hx => by obtain ⟨i, _, rfl⟩ := mem_image.mp hx; exact hCmem i
    have hC2 : 2 ≤ Cset.card := by
      rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin]; omega
    have hDC : Disjoint D Cset := Finset.disjoint_left.mpr fun x hxD hxC =>
      (mem_sdiff.mp (hDsub hxD)).2 hxC
    obtain ⟨P1, P2, hP1ne, hP2ne, hP1sp, hP2sp, hP1mem, hP2mem, hP1len, hP2len,
      hP1hd, hP1last, hP2hd, hP2last, hP12disj, hP1int, hP2int⟩ :=
      menger_two_paths h2c (fun x hx => (mem_sdiff.mp (hDsub hx)).1) hCsub hDC hD2 hC2
    let u := P1.head hP1ne
    let v := P2.head hP2ne
    have huv : u ≠ v := fun h => hP12disj u (List.head_mem hP1ne) (h ▸ List.head_mem hP2ne)
    obtain ⟨i1, _, hi1⟩ := mem_image.mp hP1last
    obtain ⟨i2, _, hi2⟩ := mem_image.mp hP2last
    have hi12 : i1 ≠ i2 := fun h =>
      hP12disj (C i1) (hi1 ▸ List.getLast_mem hP1ne) ((h ▸ hi2) ▸ List.getLast_mem hP2ne)
    -- Every simple `u, v`-path `L` in `D` has length `≤ 4` (at most 3 edges)!
    have hshort_uv : ∀ L : List V, IsSimplePath G L → (∀ a ∈ L, a ∈ D) →
        ∀ hne : L ≠ [], L.head hne = u → L.getLast hne = v → L.length ≤ 4 := by
      intro L hLsp hLmem hLne hLhd hLlast
      have hP1rev_ne : P1.reverse ≠ [] := List.reverse_ne_nil_iff.mpr hP1ne
      have hP1rev_last : P1.reverse.getLast hP1rev_ne = u := by rw [List.getLast_reverse]
      have hP1L_disj : ∀ a ∈ P1.reverse, ∀ b ∈ L.tail, a ≠ b := by
        intro a ha b hb heq; subst heq
        have ha1 : a ∈ P1 := List.mem_reverse.mp ha
        have hbD : a ∈ D := hLmem a (List.mem_of_mem_tail hb)
        obtain ⟨k, hk, hget⟩ := List.getElem_of_mem ha1
        by_cases hk0 : k = 0
        · have hau : a = u := by rw [← hget, show P1[k]'hk = P1.head hP1ne by rw [List.head_eq_getElem]; congr 1]
          exact mem_tail_ne_head hLsp.1 hLne hb (hau.trans hLhd.symm)
        · by_cases hkl : k + 1 = P1.length
          · have haC : a ∈ Cset := by
              rw [← hget, show P1[k]'hk = P1.getLast hP1ne by rw [List.getLast_eq_getElem]; congr 1; omega]
              exact hP1last
            exact Finset.disjoint_left.mp hDC hbD haC
          · exact (hP1int ⟨k, hk⟩ (by dsimp only; omega) (by dsimp only; omega)).1 (hget ▸ hbD)
      obtain ⟨hA1sp, hA1ne, hA1hd, hA1last, hA1mem_iff⟩ :=
        concat_simplePath hP1sp.reverse hLsp hP1rev_ne hLne (hP1rev_last.trans hLhd.symm) hP1L_disj
      let A1 := P1.reverse ++ L.tail
      have hA1P2_disj : ∀ a ∈ A1, ∀ b ∈ P2.tail, a ≠ b := by
        intro a ha b hb heq; subst heq
        have ha2 : a ∈ P2 := List.mem_of_mem_tail hb
        rw [hA1mem_iff] at ha
        rcases ha with ha1 | haL
        · exact hP12disj a (List.mem_reverse.mp ha1) ha2
        · have haD : a ∈ D := hLmem a haL
          obtain ⟨k, hk, hget⟩ := List.getElem_of_mem ha2
          by_cases hk0 : k = 0
          · have hav : a = v := by rw [← hget, show P2[k]'hk = P2.head hP2ne by rw [List.head_eq_getElem]; congr 1]
            exact mem_tail_ne_head hP2sp.1 hP2ne hb hav
          · by_cases hkl : k + 1 = P2.length
            · have haC : a ∈ Cset := by
                rw [← hget, show P2[k]'hk = P2.getLast hP2ne by rw [List.getLast_eq_getElem]; congr 1; omega]
                exact hP2last
              exact Finset.disjoint_left.mp hDC haD haC
            · exact (hP2int ⟨k, hk⟩ (by dsimp only; omega) (by dsimp only; omega)).1 (hget ▸ haD)
      obtain ⟨hEsp, hEne, hEhd, hElast, hEmem_iff⟩ :=
        concat_simplePath hA1sp hP2sp hA1ne hP2ne (hA1last.trans hLlast) hA1P2_disj
      let E := A1 ++ P2.tail
      have hEmemS : ∀ x ∈ E, x ∈ S := fun x hx => by
        rw [hEmem_iff] at hx
        rcases hx with hA | h2
        · rw [hA1mem_iff] at hA
          rcases hA with h1 | hL
          · exact hP1mem x (List.mem_reverse.mp h1)
          · exact (mem_sdiff.mp (hDsub (hLmem x hL))).1
        · exact hP2mem x h2
      have hLpos := List.length_pos_iff_ne_nil.mpr hLne
      have hElen : (P1.reverse ++ L.tail ++ P2.tail).length = P1.length + L.length + P2.length - 2 := by
        simp only [List.length_append, List.length_reverse, List.length_tail]; omega
      have hEhd' : E.head hEne = C i1 := by
        rw [hEhd, hA1hd, List.head_reverse, hi1]
      have hElast' : E.getLast hEne = C i2 := by rw [hElast, hi2]
      have hEint : ∀ k : Fin E.length, 0 < k.val → k.val + 1 < E.length → ∀ r : Fin c, E[k] ≠ C r := by
        intro k hk0 hkl r hEq
        have hCr_C : C r ∈ Cset := mem_image_of_mem C (mem_univ r)
        have hmemE : C r ∈ E := hEq ▸ List.getElem_mem k.isLt
        rw [hEmem_iff] at hmemE
        have hCr_end : C r = C i1 ∨ C r = C i2 := by
          rcases hmemE with hA | h2
          · rw [hA1mem_iff] at hA
            rcases hA with h1 | hL
            · obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem (List.mem_reverse.mp h1)
              by_cases h0 : idx = 0
              · exfalso
                have : C r ∈ D := by
                  rw [← hget, show P1[idx]'hidx = P1.head hP1ne by rw [List.head_eq_getElem]; congr 1]
                  exact hP1hd
                exact Finset.disjoint_left.mp hDC this hCr_C
              · by_cases hl : idx + 1 = P1.length
                · left; rw [← hget, show P1[idx]'hidx = P1.getLast hP1ne by rw [List.getLast_eq_getElem]; congr 1; omega, hi1]
                · exact ((hP1int ⟨idx, hidx⟩ (by dsimp only; omega) (by dsimp only; omega)).2 (hget ▸ hCr_C)).elim
            · exact (Finset.disjoint_left.mp hDC (hLmem _ hL) hCr_C).elim
          · obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem h2
            by_cases h0 : idx = 0
            · exfalso
              have : C r ∈ D := by
                rw [← hget, show P2[idx]'hidx = P2.head hP2ne by rw [List.head_eq_getElem]; congr 1]
                exact hP2hd
              exact Finset.disjoint_left.mp hDC this hCr_C
            · by_cases hl : idx + 1 = P2.length
              · right; rw [← hget, show P2[idx]'hidx = P2.getLast hP2ne by rw [List.getLast_eq_getElem]; congr 1; omega, hi2]
              · exact ((hP2int ⟨idx, hidx⟩ (by dsimp only; omega) (by dsimp only; omega)).2 (hget ▸ hCr_C)).elim
        have hEpos : 0 < E.length := by change 0 < (P1.reverse ++ L.tail ++ P2.tail).length; omega
        rcases hCr_end with h1 | h2
        · have h0 : E[0]'hEpos = C i1 := by rw [← List.head_eq_getElem hEne, hEhd']
          have hinjE := (List.nodup_iff_injective_getElem.mp hEsp.1)
            (a₁ := k) (a₂ := ⟨0, hEpos⟩) (hEq.trans (h1.trans h0.symm))
          have := congrArg Fin.val hinjE; dsimp only at this; omega
        · have hl : E[E.length - 1]'(by omega) = C i2 := by rw [← List.getLast_eq_getElem hEne, hElast']
          have hinjE := (List.nodup_iff_injective_getElem.mp hEsp.1)
            (a₁ := k) (a₂ := ⟨E.length - 1, Nat.sub_lt hEpos Nat.zero_lt_one⟩) (hEq.trans (h2.trans hl.symm))
          have := congrArg Fin.val hinjE; dsimp only at this; omega
      have hear := ear_length_le_cycDist hc3 hinj hCmem hCadj hmax hi12 hEsp hEmemS
        (by omega) hEne hEhd' hElast' hEint
      change (P1.reverse ++ L.tail ++ P2.tail).length - 1 ≤ cycDist c i1 i2 at hear
      have hdist := two_mul_cycDist_le i1 i2
      omega
    -- Apply `port_component_classification` to `D` with `W = {u, v}`!
    let W : Finset V := {u, v}
    have hWsub : W ⊆ D := fun a ha => by
      rcases mem_insert.mp ha with rfl | h; exact hP1hd; rw [mem_singleton.mp h]; exact hP2hd
    have hW2 : 2 ≤ W.card := by rw [card_pair huv]
    have hJ_class : ∀ J ∈ componentsIn G (D \ W),
        J.card = 1 ∨ J.card = 2 ∨ (3 ≤ J.card ∧ ∃ ctr ∈ J, ∃ w0 ∈ W,
          (∀ a ∈ J.erase ctr, G.Adj ctr a) ∧
          (∀ a ∈ J.erase ctr, ∀ b ∈ J.erase ctr, ¬ G.Adj a b) ∧
          (∀ a ∈ J.erase ctr, ∀ w ∈ W, G.Adj a w ↔ w = w0)) := by
      intro J hJ
      refine port_component_classification hD2c hWsub hW2 hJ ?_
      intro L hLsp hLmem hL3 hLne w1 hw1 w2 hw2 h1 h2
      by_contra hw12
      have hLNW : ∀ a ∈ L, a ∉ W := fun a ha => (mem_sdiff.mp (componentsIn_subset hJ (hLmem a ha))).2
      let E := w1 :: (L ++ [w2])
      have hEsp : IsSimplePath G E := by
        have hL2_nd : (L ++ [w2]).Nodup := by
          rw [List.nodup_append]
          exact ⟨hLsp.1, List.nodup_singleton _, fun a ha b hb heq => by
            rw [List.mem_singleton.mp hb] at heq; exact hLNW a ha (heq ▸ hw2)⟩
        have hL2_ch : (L ++ [w2]).IsChain G.Adj := by
          rw [List.isChain_append]
          refine ⟨hLsp.2, List.isChain_singleton _, fun a ha b hb => ?_⟩
          rw [List.getLast?_eq_some_getLast hLne, Option.mem_def, Option.some.injEq] at ha
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb
          rw [← ha, ← hb]; exact h2.symm
        refine ⟨List.nodup_cons.mpr ⟨fun h => by
          rcases List.mem_append.mp h with h' | h'
          · exact hLNW w1 h' hw1
          · exact hw12 (List.mem_singleton.mp h'), hL2_nd⟩, ?_⟩
        cases hLc : L with
        | nil => exact (hLne hLc).elim
        | cons l0 lt =>
          have hl0 : l0 = L.head hLne := by simp [hLc]
          dsimp only [E]; rw [hLc]; rw [hLc] at hL2_ch
          exact List.isChain_cons_cons.mpr ⟨hl0 ▸ h1, hL2_ch⟩
      have hEmem : ∀ a ∈ E, a ∈ D := fun a ha => by
        rcases List.mem_cons.mp ha with rfl | ha'
        · exact hWsub hw1
        · rcases List.mem_append.mp ha' with h' | h'
          · exact (mem_sdiff.mp (componentsIn_subset hJ (hLmem a h'))).1
          · rw [List.mem_singleton.mp h']; exact hWsub hw2
      have hElast : E.getLast (List.cons_ne_nil _ _) = w2 := by
        dsimp only [E]; rw [List.getLast_cons (by simp), List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)]; rfl
      have hElen5 : 5 ≤ E.length := by simp [E]; omega
      rcases mem_insert.mp hw1 with rfl | hw1'
      · have hw2v : w2 = v := (mem_insert.mp hw2).resolve_left (Ne.symm hw12) |> mem_singleton.mp
        have := hshort_uv E hEsp hEmem (List.cons_ne_nil _ _) rfl (hElast.trans hw2v)
        omega
      · have hw1v : w1 = v := mem_singleton.mp hw1'
        have hw2u : w2 = u := by
          rcases mem_insert.mp hw2 with h | h
          · exact h
          · exact (hw12 (hw1v.trans (mem_singleton.mp h).symm)).elim
        have hRne : E.reverse ≠ [] := List.reverse_ne_nil_iff.mpr (List.cons_ne_nil _ _)
        have := hshort_uv E.reverse hEsp.reverse (fun a ha => hEmem a (List.mem_reverse.mp ha))
          hRne (by rw [List.head_reverse, hElast, hw2u]) (by rw [List.getLast_reverse]; exact hw1v)
        rw [List.length_reverse] at this; omega
    -- If any component `J` of `D \ W` has `2 ≤ J.card`, it gives 2 vertices of `deg_D ≤ 3`.
    -- Otherwise every component is a singleton, and `(D \ W).card ≥ 3 ≥ 2` gives 2 vertices of `deg_D ≤ 2`!
    by_cases hex2 : ∃ J ∈ componentsIn G (D \ W), 2 ≤ J.card
    · obtain ⟨J, hJ, hJ2⟩ := hex2
      have hJsubD : J ⊆ D := fun a ha => (mem_sdiff.mp (componentsIn_subset hJ ha)).1
      rcases hJ_class J hJ with h1 | h2 | ⟨h3, ctr, hctr, w0, hw0, _, hindep, hsole⟩
      · omega
      · obtain ⟨x1, hx1, x2, hx2, hx12⟩ := one_lt_card.mp (by omega : 1 < J.card)
        have hdeg3 : ∀ a ∈ J, (D.filter (G.Adj a)).card ≤ 3 := fun a ha => by
          have hsub : D.filter (G.Adj a) ⊆ J.erase a ∪ W := fun z hz => by
            have hzD := (mem_filter.mp hz).1; have haz := (mem_filter.mp hz).2
            by_cases hzW : z ∈ W
            · exact mem_union_right _ hzW
            · exact mem_union_left _ (mem_erase.mpr ⟨haz.ne.symm,
                componentsIn_no_edge_out hJ ha (mem_sdiff.mpr ⟨hzD, hzW⟩) haz⟩)
          have h1 := (card_le_card hsub).trans (card_union_le (J.erase a) W)
          rw [card_erase_of_mem ha, h2, card_pair huv] at h1; exact h1
        exact ⟨x1, hJsubD hx1, x2, hJsubD hx2, hx12, hdeg3 x1 hx1, hdeg3 x2 hx2⟩
      · have hleaves2 : 2 ≤ (J.erase ctr).card := by rw [card_erase_of_mem hctr]; omega
        obtain ⟨x1, hx1, x2, hx2, hx12⟩ := one_lt_card.mp (by omega : 1 < (J.erase ctr).card)
        have hdeg2 : ∀ a ∈ J.erase ctr, (D.filter (G.Adj a)).card ≤ 3 := fun a ha => by
          have haJ := mem_of_mem_erase ha
          have hsub : D.filter (G.Adj a) ⊆ ({ctr, w0} : Finset V) := fun z hz => by
            have hzD := (mem_filter.mp hz).1; have haz := (mem_filter.mp hz).2
            by_cases hzW : z ∈ W
            · rw [(hsole a ha z hzW).mp haz]; exact mem_insert_of_mem (mem_singleton_self _)
            · have hzJ : z ∈ J := componentsIn_no_edge_out hJ haJ (mem_sdiff.mpr ⟨hzD, hzW⟩) haz
              by_cases hzc : z = ctr
              · exact hzc ▸ mem_insert_self _ _
              · exact (hindep a ha z (mem_erase.mpr ⟨hzc, hzJ⟩) haz).elim
          exact (card_le_card hsub).trans (card_le_two.trans (by omega))
        exact ⟨x1, hJsubD (mem_of_mem_erase hx1), x2, hJsubD (mem_of_mem_erase hx2),
          hx12, hdeg2 x1 hx1, hdeg2 x2 hx2⟩
    · push Not at hex2
      have hsd_card : 2 ≤ (D \ W).card := by
        have h1 := card_sdiff_add_card_eq_card hWsub
        rw [card_pair huv] at h1; omega
      obtain ⟨x1, hx1, x2, hx2, hx12⟩ := one_lt_card.mp (by omega : 1 < (D \ W).card)
      have hdeg2 : ∀ a ∈ D \ W, (D.filter (G.Adj a)).card ≤ 3 := fun a ha => by
        let K := compIn G (D \ W) a
        have hKmem : K ∈ componentsIn G (D \ W) := mem_image_of_mem _ ha
        have haK : a ∈ K := mem_filter.mpr ⟨ha, reachableIn_refl ha⟩
        have hK1 : K.card = 1 := by
          have hlt := hex2 K hKmem; have hpos := card_pos.mpr (componentsIn_nonempty hKmem); omega
        have hKeq : K = {a} := by
          obtain ⟨b, hb⟩ := card_eq_one.mp hK1
          have : a = b := mem_singleton.mp (hb ▸ haK)
          rw [hb, this]
        have hsub : D.filter (G.Adj a) ⊆ W := fun z hz => by
          have hzD := (mem_filter.mp hz).1; have haz := (mem_filter.mp hz).2
          by_contra hzNW
          have hzK : z ∈ K := componentsIn_no_edge_out hKmem haK (mem_sdiff.mpr ⟨hzD, hzNW⟩) haz
          exact haz.ne (mem_singleton.mp (hKeq ▸ hzK)).symm
        exact (card_le_card hsub).trans (by rw [card_pair huv]; omega)
      exact ⟨x1, (mem_sdiff.mp hx1).1, x2, (mem_sdiff.mp hx2).1, hx12, hdeg2 x1 hx1, hdeg2 x2 hx2⟩

/-- **Section 1.5.2 Exterior Component Classification (`t = 5`):** Let `G` be 2-connected on `S`,
    `F ⊆ S` have minimum degree `≥ 5`, and `C : Fin c → V` (`3 ≤ c ≤ 11`) be a longest cycle of
    `G` in `S`. Every component `H` of `F \ C` is either:
    1. A **singleton** `{x}` on `C_{10}` or `C_{11}` with 5 cycle neighbors (all in `F`), or
    2. A **`K_4`** (`H.card = 4`) on `C_{10}` or `C_{11}` with 2 common cycle neighbors at cyclic
       distance 5 (both in `F`). -/
theorem deg4_deletion_exterior_classification [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {S F : Finset V} {c : ℕ} {C : Fin c → V}
    (h2c : IsTwoConnectedOn G S) (hFsub : F ⊆ S)
    (hFdeg : ∀ v ∈ F, 5 ≤ degIn G F v)
    (hc3 : 3 ≤ c) (hc11 : c ≤ 11) (hinj : Function.Injective C)
    (hCmem : ∀ i, C i ∈ S)
    (hCadj : ∀ i : Fin c, G.Adj (C i) (C ⟨(i.val + 1) % c, Nat.mod_lt _ (by omega)⟩))
    (hmax : ∀ L, c < L → ¬ HasCycleIn G S L)
    {H : Finset V} (hH : H ∈ componentsIn G (F \ Finset.univ.image C)) :
    (H.card = 1 ∧ (c = 10 ∨ c = 11) ∧ ∃ x, H = {x} ∧
      ∃ U : Finset (Fin c), U.card = 5 ∧ (∀ i : Fin c, G.Adj x (C i) ↔ i ∈ U) ∧
        (∀ i ∈ U, C i ∈ F)) ∨
    (H.card = 4 ∧ (c = 10 ∨ c = 11) ∧
      (∀ u ∈ H, ∀ v ∈ H, u ≠ v → G.Adj u v) ∧
      ∃ i1 i2 : Fin c, cycDist c i1 i2 = 5 ∧ C i1 ∈ F ∧ C i2 ∈ F ∧
        ∀ v ∈ H, ∀ i : Fin c, G.Adj v (C i) ↔ i = i1 ∨ i = i2) := by
  let Cset := Finset.univ.image C
  have hHsub_sd : H ⊆ F \ Cset := componentsIn_subset hH
  have hHsubF : H ⊆ F := fun v hv => (mem_sdiff.mp (hHsub_sd hv)).1
  have hHsubS : H ⊆ S \ Cset := fun v hv =>
    mem_sdiff.mpr ⟨hFsub (hHsubF hv), (mem_sdiff.mp (hHsub_sd hv)).2⟩
  let MF : V → Finset (Fin c) := fun v => univ.filter (fun i : Fin c => C i ∈ F ∧ G.Adj v (C i))
  let MG : V → Finset (Fin c) := fun v => univ.filter (fun i : Fin c => G.Adj v (C i))
  have hMF_sub_MG : ∀ v, MF v ⊆ MG v := fun v i hi =>
    mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2.2⟩
  have hMG_nc : ∀ v ∈ H, ∀ i ∈ MG v, ∀ j ∈ MG v, i ≠ j → 2 ≤ cycDist c i j := by
    intro v hvH i hi j hj hij
    have hvi : G.Adj v (C i) := (mem_filter.mp hi).2
    have hvj : G.Adj v (C j) := (mem_filter.mp hj).2
    have hvNC : ∀ r : Fin c, v ≠ C r := fun r h =>
      (mem_sdiff.mp (hHsubS hvH)).2 (h ▸ mem_image_of_mem C (mem_univ r))
    have hCne : C i ≠ C j := fun h => hij (hinj h)
    have hPsp : IsSimplePath G [C i, v, C j] :=
      ⟨by simp [hvNC j, hCne, (hvNC i).symm],
        List.isChain_cons_cons.mpr ⟨hvi.symm, List.isChain_cons_cons.mpr ⟨hvj, List.isChain_singleton _⟩⟩⟩
    have hPmem : ∀ a ∈ [C i, v, C j], a ∈ S := fun a ha => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl; exact hCmem i; exact hFsub (hHsubF hvH); exact hCmem j
    have hPint : ∀ k : Fin [C i, v, C j].length, 0 < k.val → k.val + 1 < [C i, v, C j].length →
        ∀ r : Fin c, [C i, v, C j][k] ≠ C r := by
      rintro ⟨kv, hkv⟩ hk0 hkl r
      dsimp only at hk0 hkl
      cases kv with
      | zero => omega
      | succ n =>
        cases n with
        | zero => exact hvNC r
        | succ _ => simp at hkl; omega
    have hear := ear_length_le_cycDist hc3 hinj hCmem hCadj hmax hij hPsp hPmem (by simp)
      (List.cons_ne_nil _ _) rfl rfl hPint
    simpa using hear
  have hMF_nc : ∀ v ∈ H, ∀ i ∈ MF v, ∀ j ∈ MF v, i ≠ j → 2 ≤ cycDist c i j :=
    fun v hv i hi j hj hij => hMG_nc v hv i (hMF_sub_MG v hi) j (hMF_sub_MG v hj) hij
  have hMG_card_le : ∀ v ∈ H, 2 * (MG v).card ≤ c := fun v hv => cyclic_nonconsec_bound hc3 (hMG_nc v hv)
  have hMF_card_le : ∀ v ∈ H, (MF v).card ≤ 5 := fun v hv => by
    have h1 := card_le_card (hMF_sub_MG v); have h2 := hMG_card_le v hv; omega
  have hdeg_split : ∀ v ∈ H, 5 ≤ (H.filter (G.Adj v)).card + (MF v).card := by
    intro v hvH
    have h5 := hFdeg v (hHsubF hvH)
    unfold degIn at h5
    have hEq_F : (F.filter (G.Adj v)).card = (H.filter (G.Adj v)).card + (MF v).card := by
      have hdisj : Disjoint (H.filter (G.Adj v)) ((MF v).image C) := by
        rw [Finset.disjoint_left]
        intro u hu1 hu2
        obtain ⟨i, _, rfl⟩ := mem_image.mp hu2
        exact (mem_sdiff.mp (hHsubS (mem_filter.mp hu1).1)).2 (mem_image_of_mem C (mem_univ i))
      have hbridge : (F.filter (G.Adj v)).card =
          ((H.filter (G.Adj v)) ∪ ((MF v).image C)).card := by
        congr 1; ext u; simp only [mem_filter, mem_union, mem_image, mem_univ, true_and, MF]
        constructor
        · rintro ⟨huF, hvu⟩
          by_cases huC : u ∈ Cset
          · right; obtain ⟨i, _, rfl⟩ := mem_image.mp huC; exact ⟨i, ⟨huF, hvu⟩, rfl⟩
          · left; exact ⟨componentsIn_no_edge_out hH hvH (mem_sdiff.mpr ⟨huF, huC⟩) hvu, hvu⟩
        · rintro (⟨huH, hvu⟩ | ⟨i, ⟨hiF, hvi⟩, rfl⟩)
          · exact ⟨hHsubF huH, hvu⟩
          · exact ⟨hiF, hvi⟩
      rw [hbridge, card_union_of_disjoint hdisj, card_image_of_injective _ hinj]
    omega
  -- Case 0: Singleton `H.card = 1`.
  by_cases hH1 : H.card = 1
  · left
    obtain ⟨x, hxeq⟩ := card_eq_one.mp hH1
    have hxH : x ∈ H := hxeq ▸ mem_singleton_self x
    have hHdeg0 : (H.filter (G.Adj x)).card = 0 := by
      rw [card_eq_zero, filter_eq_empty_iff]
      intro y hy hxy; exact hxy.ne (mem_singleton.mp (hxeq ▸ hy)).symm
    have hMF5 : (MF x).card = 5 := by have := hdeg_split x hxH; have := hMF_card_le x hxH; omega
    have hMG5 : (MG x).card = 5 := by
      have h1 := card_le_card (hMF_sub_MG x); have h2 := hMG_card_le x hxH; omega
    have hc1011 : c = 10 ∨ c = 11 := by have := hMG_card_le x hxH; omega
    have hEqM : MF x = MG x := eq_of_subset_of_card_le (hMF_sub_MG x) (by omega)
    refine ⟨hH1, hc1011, x, hxeq, MG x, hMG5, fun i => by simp [MG], fun i hi => ?_⟩
    rw [← hEqM] at hi; exact (mem_filter.mp hi).2.1
  -- Now `2 ≤ H.card`.
  right
  have hH2 : 2 ≤ H.card := by have := card_pos.mpr (componentsIn_nonempty hH); omega
  have hHne : H.Nonempty := componentsIn_nonempty hH
  obtain ⟨x, hxH, hxmax⟩ := exists_max_image H (fun v => (MF v).card) hHne
  -- Show `2 ≤ (MF x).card`.
  have hrx2 : 2 ≤ (MF x).card := by
    by_cases hHblock : H.card = 2 ∨ IsTwoConnectedOn G H
    · obtain ⟨u1, hu1, _, _, _, hdeg1, _⟩ :=
        off_cycle_block_two_deg_le_three h2c hc3 hc11 hinj hCmem hCadj hmax hHsubS hH2 hHblock
      have h1 := hdeg_split u1 hu1; have h2 := hxmax u1 hu1; omega
    · have hH3 : 3 ≤ H.card := by omega
      have hnot2c : ¬ IsTwoConnectedOn G H := fun h => hHblock (Or.inr h)
      obtain ⟨z0, hz0H, hdisc⟩ : ∃ z0 ∈ H, ¬ IsConnectedOn G (H.erase z0) := by
        by_contra hall; push Not at hall; exact hnot2c ⟨hH3, hall⟩
      have hex_ab : ∃ a ∈ H.erase z0, ∃ b ∈ H.erase z0, ¬ reachableIn G (H.erase z0) a b := by
        by_contra hall; push Not at hall; exact hdisc hall
      obtain ⟨a0, ha0, b0, hb0, hnab⟩ := hex_ab
      let U0 := compIn G (H.erase z0) a0
      have hU0mem : U0 ∈ componentsIn G (H.erase z0) := mem_image_of_mem _ ha0
      obtain ⟨z, A, hzH, _, hAez, hAne, _, hAcut, _, hAblock⟩ :=
        exists_minimal_cut_side_in (componentsIn_connected hH) hz0H (componentsIn_subset hU0mem)
          (componentsIn_nonempty hU0mem)
          ⟨b0, mem_sdiff.mpr ⟨hb0, fun h => hnab (mem_filter.mp h).2⟩⟩
          (fun u hu v hv huv => (mem_sdiff.mp hv).2 (componentsIn_no_edge_out hU0mem hu (mem_sdiff.mp hv).1 huv))
      let D := insert z A
      have hzNA : z ∉ A := fun h => (mem_erase.mp (hAez h)).1 rfl
      have hDsub : D ⊆ S \ Cset := fun v hv => by
        rcases mem_insert.mp hv with rfl | h
        · exact hHsubS hzH
        · exact hHsubS (mem_of_mem_erase (hAez h))
      have hD2 : 2 ≤ D.card := by rw [card_insert_of_notMem hzNA]; have := card_pos.mpr hAne; omega
      have hDblock' : D.card = 2 ∨ IsTwoConnectedOn G D := by
        rcases hAblock with h1 | h2
        · left; rw [card_insert_of_notMem hzNA, h1]
        · exact Or.inr h2
      obtain ⟨u1, hu1D, u2, hu2D, hu12, hdeg1, hdeg2⟩ :=
        off_cycle_block_two_deg_le_three h2c hc3 hc11 hinj hCmem hCadj hmax hDsub hD2 hDblock'
      obtain ⟨y, hyA, hdegD_y⟩ : ∃ y ∈ A, (D.filter (G.Adj y)).card ≤ 3 := by
        by_cases h1z : u1 = z
        · exact ⟨u2, (mem_insert.mp hu2D).resolve_left (fun h => hu12 (h1z.trans h.symm)), hdeg2⟩
        · exact ⟨u1, (mem_insert.mp hu1D).resolve_left h1z, hdeg1⟩
      have hyH : y ∈ H := mem_of_mem_erase (hAez hyA)
      have hdeg_eq : (H.filter (G.Adj y)).card = (D.filter (G.Adj y)).card := by
        congr 1; ext w; simp only [mem_filter]
        constructor
        · rintro ⟨hwH, hyw⟩
          refine ⟨?_, hyw⟩
          by_cases hwz : w = z
          · exact hwz ▸ mem_insert_self _ _
          · by_cases hwA : w ∈ A
            · exact mem_insert_of_mem hwA
            · exact (hAcut y hyA w (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hwz, hwH⟩, hwA⟩) hyw).elim
        · rintro ⟨hwD, hyw⟩
          rcases mem_insert.mp hwD with rfl | hwA
          · exact ⟨hzH, hyw⟩
          · exact ⟨mem_of_mem_erase (hAez hwA), hyw⟩
      have h1 := hdeg_split y hyH; have h2 := hxmax y hyH; omega
  let d := 5 - (MF x).card
  have hd_le3 : d ≤ 3 := by dsimp only [d]; omega
  have hMFx_eq : (MF x).card = 5 - d := by have := hMF_card_le x hxH; dsimp only [d]; omega
  have hH_mindeg : ∀ v ∈ H, d ≤ (H.filter (G.Adj v)).card := fun v hv => by
    have h1 := hdeg_split v hv; have h2 := hxmax v hv; dsimp only [d]; omega
  -- Key Path-Gap Lemma (`hpath_gap`): any simple path `P` in `H` (`2 ≤ P.length`) from a maximizer
  -- `u` to `v` with `b ∈ MG v` satisfies `P.length - 1 ≤ d`, and at equality `b ∈ MF u`.
  have hpath_gap : ∀ {u v : V} {P : List V} {b : Fin c},
      u ∈ H → (MF u).card = (MF x).card → v ∈ H → b ∈ MG v →
      IsSimplePath G P → (∀ a ∈ P, a ∈ H) → 2 ≤ P.length →
      ∀ hne : P ≠ [], P.head hne = u → P.getLast hne = v →
      P.length - 1 ≤ d ∧ (P.length - 1 = d → b ∈ MF u) := by
    intro u v P b huH hru hvH hbMG hPsp hPmem hPlen hPne hPhd hPlast
    have hvb : G.Adj v (C b) := (mem_filter.mp hbMG).2
    have hfar : ∀ a ∈ MF u, a ≠ b → (P.length - 1) + 2 ≤ cycDist c b a := by
      intro a haMF hab
      have hua : G.Adj u (C a) := (mem_filter.mp haMF).2.2
      have hPNC : ∀ w ∈ P, ∀ r : Fin c, w ≠ C r := fun w hw r h =>
        (mem_sdiff.mp (hHsubS (hPmem w hw))).2 (h ▸ mem_image_of_mem C (mem_univ r))
      let E := C a :: (P ++ [C b])
      have hEsp : IsSimplePath G E := by
        have hPb_nd : (P ++ [C b]).Nodup := by
          rw [List.nodup_append]
          exact ⟨hPsp.1, List.nodup_singleton _, fun w hw z hz heq => by
            rw [List.mem_singleton.mp hz] at heq; exact hPNC w hw b heq⟩
        have hPb_ch : (P ++ [C b]).IsChain G.Adj := by
          rw [List.isChain_append]
          refine ⟨hPsp.2, List.isChain_singleton _, fun w hw z hz => ?_⟩
          rw [List.getLast?_eq_some_getLast hPne, Option.mem_def, Option.some.injEq] at hw
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hz
          rw [← hw, hPlast, ← hz]; exact hvb
        refine ⟨List.nodup_cons.mpr ⟨fun h => by
          rcases List.mem_append.mp h with h1 | h1
          · exact hPNC (C a) h1 a rfl
          · exact hab (hinj (List.mem_singleton.mp h1)), hPb_nd⟩, ?_⟩
        cases hPc : P with
        | nil => exact (hPne hPc).elim
        | cons p0 pt =>
          have hp0 : p0 = u := by rw [← hPhd]; simp [hPc]
          dsimp only [E]; rw [hPc]; rw [hPc] at hPb_ch
          exact List.isChain_cons_cons.mpr ⟨hp0 ▸ hua.symm, hPb_ch⟩
      have hEmem : ∀ w ∈ E, w ∈ S := fun w hw => by
        rcases List.mem_cons.mp hw with rfl | hw'
        · exact hCmem a
        · rcases List.mem_append.mp hw' with h1 | h1
          · exact hFsub (hHsubF (hPmem w h1))
          · rw [List.mem_singleton.mp h1]; exact hCmem b
      have hElast : E.getLast (List.cons_ne_nil _ _) = C b := by
        dsimp only [E]
        rw [List.getLast_cons (by simp), List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)]
        rfl
      have hEint : ∀ k : Fin E.length, 0 < k.val → k.val + 1 < E.length → ∀ r : Fin c, E[k] ≠ C r := by
        rintro ⟨kv, hkv⟩ hk0 hkl r
        dsimp only at hk0 hkl
        cases kv with
        | zero => omega
        | succ m =>
          have hmP : m < P.length := by simp [E] at hkl; omega
          change (C a :: (P ++ [C b]))[m + 1]'hkv ≠ C r
          rw [List.getElem_cons_succ, List.getElem_append_left hmP]
          exact hPNC _ (List.getElem_mem hmP) r
      have hear := ear_length_le_cycDist hc3 hinj hCmem hCadj hmax hab hEsp hEmem
        (by simp [E]) (List.cons_ne_nil _ _) rfl hElast hEint
      rw [cycDist_symm]; simp [E] at hear; omega
    have hMne : ((MF u).erase b).Nonempty := by
      rw [← card_pos]
      by_cases hb : b ∈ MF u
      · rw [card_erase_of_mem hb]; omega
      · rw [erase_eq_of_notMem hb]; omega
    have hgap := cyclic_gap_bound hc3 (hMF_nc u huH) hMne hfar
    constructor
    · by_cases hb : b ∈ MF u
      · rw [card_erase_of_mem hb] at hgap; omega
      · rw [erase_eq_of_notMem hb] at hgap; omega
    · intro heq
      by_contra hnb
      rw [erase_eq_of_notMem hnb] at hgap; omega
  -- Terminal block lemma: for any maximizer `u ∈ H` and any minimal cut-side `(z, A)` with `u ∉ A`,
  -- we get `u = z` and some `y ∈ A` is also a maximizer!
  have hterm_forces : ∀ (u z : V) (A : Finset V),
      u ∈ H → (MF u).card = (MF x).card → u ∉ A →
      z ∈ H → A ⊆ H.erase z → A.Nonempty →
      (∀ a ∈ A, ∀ w ∈ H.erase z \ A, ¬ G.Adj a w) →
      (A.card = 1 ∨ IsTwoConnectedOn G (insert z A)) →
      u = z ∧ ∃ y ∈ A, (MF y).card = (MF x).card := by
    intro u z A huH hru huNA hzH hAez hAne hAcut hAblock
    let D := insert z A
    have hzNA : z ∉ A := fun h => (mem_erase.mp (hAez h)).1 rfl
    have hDsub : D ⊆ S \ Cset := fun w hw => by
      rcases mem_insert.mp hw with rfl | h
      · exact hHsubS hzH
      · exact hHsubS (mem_of_mem_erase (hAez h))
    have hD2 : 2 ≤ D.card := by rw [card_insert_of_notMem hzNA]; have := card_pos.mpr hAne; omega
    have hDblock : D.card = 2 ∨ IsTwoConnectedOn G D := by
      rcases hAblock with h1 | h2
      · left; rw [card_insert_of_notMem hzNA, h1]
      · exact Or.inr h2
    have hdeg_A : ∀ w ∈ A, (H.filter (G.Adj w)).card = (D.filter (G.Adj w)).card := fun w hwA => by
      congr 1; ext t; simp only [mem_filter]
      constructor
      · rintro ⟨htH, hwt⟩
        refine ⟨?_, hwt⟩
        by_cases htz : t = z
        · exact htz ▸ mem_insert_self _ _
        · by_cases htA : t ∈ A
          · exact mem_insert_of_mem htA
          · exact (hAcut w hwA t (mem_sdiff.mpr ⟨mem_erase.mpr ⟨htz, htH⟩, htA⟩) hwt).elim
      · rintro ⟨htD, hwt⟩
        rcases mem_insert.mp htD with rfl | htA
        · exact ⟨hzH, hwt⟩
        · exact ⟨mem_of_mem_erase (hAez htA), hwt⟩
    obtain ⟨u1, hu1D, u2, hu2D, hu12, hdeg1, hdeg2⟩ :=
      off_cycle_block_two_deg_le_three h2c hc3 hc11 hinj hCmem hCadj hmax hDsub hD2 hDblock
    obtain ⟨y, hyA, hdegD_y⟩ : ∃ y ∈ A, (D.filter (G.Adj y)).card ≤ 3 := by
      by_cases h1z : u1 = z
      · exact ⟨u2, (mem_insert.mp hu2D).resolve_left (fun h => hu12 (h1z.trans h.symm)), hdeg2⟩
      · exact ⟨u1, (mem_insert.mp hu1D).resolve_left h1z, hdeg1⟩
    have hyH : y ∈ H := mem_of_mem_erase (hAez hyA)
    have hMFy2 : 2 ≤ (MF y).card := by have := hdeg_split y hyH; rw [hdeg_A y hyA] at this; omega
    obtain ⟨by0, hby0⟩ := card_pos.mp (by omega : 0 < (MF y).card)
    obtain ⟨L0, hL0sp, hL0mem, hL0ne, hL0hd, hL0last⟩ := componentsIn_connected hH u huH z hzH
    obtain ⟨P1, hP1sp, hP1sub, _, hP1ne, hP1hd, hP1last, hP1drop⟩ :=
      trim_path_first_hit hL0sp hL0ne (T := D) (hL0last ▸ mem_insert_self _ _)
    have hP1last_z : P1.getLast hP1ne = z := by
      by_contra hnez
      have hlastA : P1.getLast hP1ne ∈ A := (mem_insert.mp hP1last).resolve_left hnez
      have hP1_2 : 2 ≤ P1.length := by
        by_contra hlt
        have hpos := List.length_pos_iff_ne_nil.mpr hP1ne
        have hEq : P1.head hP1ne = P1.getLast hP1ne := by
          rw [List.head_eq_getElem, List.getLast_eq_getElem]; congr 1; omega
        exact huNA (hL0hd ▸ hP1hd ▸ hEq ▸ hlastA)
      let pen := P1[P1.length - 2]'(by omega)
      have hpen_drop : pen ∈ P1.dropLast := by
        have : pen = P1.dropLast[P1.length - 2]'(by rw [List.length_dropLast]; omega) := by rw [List.getElem_dropLast]
        rw [this]; exact List.getElem_mem _
      have hpenND : pen ∉ D := hP1drop pen hpen_drop
      have hpenH : pen ∈ H := hL0mem pen (hP1sub pen (List.getElem_mem _))
      have hpen_adj : G.Adj pen (P1.getLast hP1ne) := by
        rw [List.getLast_eq_getElem]
        have hst := List.isChain_iff_getElem.mp hP1sp.2 (P1.length - 2) (by omega)
        convert hst using 2; omega
      exact hAcut (P1.getLast hP1ne) hlastA pen
        (mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun h => hpenND (h ▸ mem_insert_self _ _), hpenH⟩,
          fun h => hpenND (mem_insert_of_mem h)⟩) hpen_adj.symm
    have hcomb : ∀ P2 : List V, IsSimplePath G P2 → (∀ w ∈ P2, w ∈ D) →
        ∀ hP2ne : P2 ≠ [], P2.head hP2ne = z → P2.getLast hP2ne = y →
        (P1.length - 1) + (P2.length - 1) ≤ d := by
      intro P2 hP2sp hP2mem hP2ne hP2hd hP2last
      have hdisj : ∀ a ∈ P1, ∀ b ∈ P2.tail, a ≠ b := by
        intro a ha b hb heq; subst heq
        have hbD : a ∈ D := hP2mem a (List.mem_of_mem_tail hb)
        have hdecomp := List.dropLast_append_getLast hP1ne
        rw [← hdecomp, List.mem_append, List.mem_singleton] at ha
        rcases ha with hdrop | hlast
        · exact hP1drop a hdrop hbD
        · exact mem_tail_ne_head hP2sp.1 hP2ne hb (hlast.trans (hP1last_z.trans hP2hd.symm))
      obtain ⟨hPsp, hPne, hPhd, hPlast, hPmem_iff⟩ :=
        concat_simplePath hP1sp hP2sp hP1ne hP2ne (hP1last_z.trans hP2hd.symm) hdisj
      have hP2_2 : 2 ≤ P2.length := by
        by_contra hlt
        have hpos := List.length_pos_iff_ne_nil.mpr hP2ne
        have hEq : P2.head hP2ne = P2.getLast hP2ne := by
          rw [List.head_eq_getElem, List.getLast_eq_getElem]; congr 1; omega
        exact hzNA (hP2hd ▸ hEq ▸ hP2last ▸ hyA)
      have hP1pos := List.length_pos_iff_ne_nil.mpr hP1ne
      have hPlen : (P1 ++ P2.tail).length = P1.length + P2.length - 1 := by
        simp only [List.length_append, List.length_tail]; omega
      have hPmem : ∀ w ∈ P1 ++ P2.tail, w ∈ H := fun w hw => by
        rw [hPmem_iff] at hw
        rcases hw with h1 | h2
        · exact hL0mem w (hP1sub w h1)
        · rcases mem_insert.mp (hP2mem w h2) with rfl | hwA
          · exact hzH
          · exact mem_of_mem_erase (hAez hwA)
      have hgap := (hpath_gap huH hru hyH (hMF_sub_MG y hby0) hPsp hPmem (by omega) hPne
        (hPhd.trans (hP1hd.trans hL0hd)) (hPlast.trans hP2last)).1
      omega
    -- Get a `z, y`-path inside `D`!
    obtain ⟨Lzy, hLzysp, hLzymem, hLzyne, hLzyhd, hLzylast⟩ :
        ∃ Lzy : List V, IsSimplePath G Lzy ∧ (∀ w ∈ Lzy, w ∈ D) ∧
          ∃ hne : Lzy ≠ [], Lzy.head hne = z ∧ Lzy.getLast hne = y := by
      rcases hAblock with hA1 | hD2c
      · obtain ⟨a0, ha0eq⟩ := card_eq_one.mp hA1
        have hya0 : y = a0 := mem_singleton.mp (ha0eq ▸ hyA)
        have hzy_adj : G.Adj z y := by
          obtain ⟨Lz, hLzsp, hLzmem, hLzne, hLzhd, hLzlast⟩ := componentsIn_connected hH y hyH z hzH
          obtain ⟨Pz, hPzsp, hPzsub, _, hPzne, hPzhd, hPzlast, hPzdrop⟩ :=
            trim_path_first_hit hLzsp hLzne (T := H \ A) (hLzlast ▸ mem_sdiff.mpr ⟨hzH, hzNA⟩)
          have hPz2 : 2 ≤ Pz.length := by
            by_contra hlt
            have hpos := List.length_pos_iff_ne_nil.mpr hPzne
            have hEq : Pz.head hPzne = Pz.getLast hPzne := by
              rw [List.head_eq_getElem, List.getLast_eq_getElem]; congr 1; omega
            have hlast_y : Pz.getLast hPzne = y := hEq.symm.trans (hPzhd.trans hLzhd)
            exact (mem_sdiff.mp hPzlast).2 (hlast_y ▸ hyA)
          let pen := Pz[Pz.length - 2]'(by omega)
          have hpen_drop : pen ∈ Pz.dropLast := by
            have : pen = Pz.dropLast[Pz.length - 2]'(by rw [List.length_dropLast]; omega) := by rw [List.getElem_dropLast]
            rw [this]; exact List.getElem_mem _
          have hpenH : pen ∈ H := hLzmem pen (hPzsub pen (List.getElem_mem _))
          have hpenA : pen ∈ A := by
            by_contra hNA; exact hPzdrop pen hpen_drop (mem_sdiff.mpr ⟨hpenH, hNA⟩)
          have hpen_eq_y : pen = y := by
            rw [ha0eq, mem_singleton] at hpenA; exact hpenA.trans hya0.symm
          have hpen_adj : G.Adj pen (Pz.getLast hPzne) := by
            rw [List.getLast_eq_getElem]
            have hst := List.isChain_iff_getElem.mp hPzsp.2 (Pz.length - 2) (by omega)
            convert hst using 2; omega
          have hlast_z : Pz.getLast hPzne = z := by
            by_contra hnez
            exact hAcut pen hpenA (Pz.getLast hPzne)
              (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hnez, (mem_sdiff.mp hPzlast).1⟩, (mem_sdiff.mp hPzlast).2⟩) hpen_adj
          rw [hpen_eq_y, hlast_z] at hpen_adj; exact hpen_adj.symm
        exact ⟨[z, y], ⟨by simp [hzy_adj.ne], List.isChain_cons_cons.mpr ⟨hzy_adj, List.isChain_singleton _⟩⟩,
          fun w hw => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
                         rcases hw with rfl | rfl; exact mem_insert_self _ _; exact mem_insert_of_mem hyA,
          List.cons_ne_nil _ _, rfl, rfl⟩
      · obtain ⟨Lzy, hsp, hm, _, hne, hhd, hlast⟩ :=
          twoConnected_path_len3 hD2c (mem_insert_self _ _) (mem_insert_of_mem hyA) (fun h => hzNA (h ▸ hyA))
        exact ⟨Lzy, hsp, hm, hne, hhd, hlast⟩
    have hLzy2 : 2 ≤ Lzy.length := by
      by_contra hlt
      have hpos := List.length_pos_iff_ne_nil.mpr hLzyne
      have hEq : Lzy.head hLzyne = Lzy.getLast hLzyne := by
        rw [List.head_eq_getElem, List.getLast_eq_getElem]; congr 1; omega
      exact hzNA (hLzyhd ▸ hEq ▸ hLzylast ▸ hyA)
    have h1d : 1 ≤ d := by have := hcomb Lzy hLzysp hLzymem hLzyne hLzyhd hLzylast; omega
    -- Split on `d = 1`, `d = 2`, `d = 3`!
    by_cases hd1 : d = 1
    · have hP1_1 : P1.length = 1 := by
        have := hcomb Lzy hLzysp hLzymem hLzyne hLzyhd hLzylast
        have := List.length_pos_iff_ne_nil.mpr hP1ne; omega
      have huz : u = z := by
        have hEq : P1.head hP1ne = P1.getLast hP1ne := by
          rw [List.head_eq_getElem, List.getLast_eq_getElem]; congr 1; omega
        rw [hP1hd, hL0hd, hP1last_z] at hEq; exact hEq
      have hA1 : A.card = 1 := by
        rcases hAblock with h1 | hD2c
        · exact h1
        · exfalso
          obtain ⟨L, hLsp, hLmem, hLlen, hLne, hLhd, hLlast⟩ :=
            twoConnected_path_len3 hD2c (mem_insert_self _ _) (mem_insert_of_mem hyA) (fun h => hzNA (h ▸ hyA))
          have := hcomb L hLsp hLmem hLne hLhd hLlast; omega
      have hdeg1_y : (D.filter (G.Adj y)).card ≤ 1 := by
        have hsub : D.filter (G.Adj y) ⊆ D.erase y := fun w hw =>
          mem_erase.mpr ⟨(mem_filter.mp hw).2.ne.symm, (mem_filter.mp hw).1⟩
        have := card_le_card hsub
        rw [card_erase_of_mem (mem_insert_of_mem hyA), card_insert_of_notMem hzNA, hA1] at this; omega
      have hMFy_eq : (MF y).card = (MF x).card := by
        have h1 := hdeg_split y hyH; rw [hdeg_A y hyA] at h1
        have h2 := hxmax y hyH; omega
      exact ⟨huz, y, hyA, hMFy_eq⟩
    · by_cases hd2 : d = 2
      · have hD2c : IsTwoConnectedOn G D := by
          rcases hAblock with hA1 | h2cD
          · exfalso
            have h1 := hH_mindeg y hyH; rw [hdeg_A y hyA] at h1
            have hsub : D.filter (G.Adj y) ⊆ D.erase y := fun w hw =>
              mem_erase.mpr ⟨(mem_filter.mp hw).2.ne.symm, (mem_filter.mp hw).1⟩
            have h2 := card_le_card hsub
            rw [card_erase_of_mem (mem_insert_of_mem hyA), card_insert_of_notMem hzNA, hA1] at h2; omega
          · exact h2cD
        obtain ⟨L3, hL3sp, hL3mem, hL3len, hL3ne, hL3hd, hL3last⟩ :=
          twoConnected_path_len3 hD2c (mem_insert_self _ _) (mem_insert_of_mem hyA) (fun h => hzNA (h ▸ hyA))
        have hP1_1 : P1.length = 1 := by
          have := hcomb L3 hL3sp hL3mem hL3ne hL3hd hL3last
          have := List.length_pos_iff_ne_nil.mpr hP1ne; omega
        have huz : u = z := by
          have hEq : P1.head hP1ne = P1.getLast hP1ne := by
            rw [List.head_eq_getElem, List.getLast_eq_getElem]; congr 1; omega
          rw [hP1hd, hL0hd, hP1last_z] at hEq; exact hEq
        have hshort_zy : ∀ L : List V, IsSimplePath G L → (∀ w ∈ L, w ∈ D) →
            ∀ hne : L ≠ [], L.head hne = z → L.getLast hne = y → L.length ≤ 3 := fun L hsp hm hne hh hl => by
          have := hcomb L hsp hm hne hh hl; omega
        have hremA : 0 < (A.erase y).card := by
          rw [card_erase_of_mem hyA]
          have := hD2c.1; rw [card_insert_of_notMem hzNA] at this; omega
        obtain ⟨w, hw⟩ := card_pos.mp hremA
        have hwy := (mem_erase.mp hw).1; have hwA := mem_of_mem_erase hw
        have hwz : w ≠ z := fun h => hzNA (h ▸ hwA)
        have ⟨_, _, hwnbrs⟩ := twoConnected_max_path_le3_off_pair hD2c (mem_insert_self _ _)
          (mem_insert_of_mem hyA) (fun h => hzNA (h ▸ hyA)) hshort_zy w (mem_insert_of_mem hwA) hwz hwy
        have hdegD_w : (D.filter (G.Adj w)).card ≤ 2 := by
          have hsub : D.filter (G.Adj w) ⊆ ({z, y} : Finset V) := fun t ht => by
            rcases hwnbrs t (mem_filter.mp ht).1 (mem_filter.mp ht).2 with rfl | rfl
            · exact mem_insert_self _ _
            · exact mem_insert_of_mem (mem_singleton_self _)
          exact (card_le_card hsub).trans (by rw [card_pair (fun h : z = y => hzNA (h ▸ hyA))])
        have hMFw_eq : (MF w).card = (MF x).card := by
          have hwH := mem_of_mem_erase (hAez hwA)
          have h1 := hdeg_split w hwH; rw [hdeg_A w hwA] at h1
          have h2 := hxmax w hwH; omega
        exact ⟨huz, w, hwA, hMFw_eq⟩
      · -- `d = 3`: `y` itself already has `(MF y).card = 2 = (MF x).card`, and `2 ≤ P1.length`
        -- forces every `z, y`-path in `D` to have length `≤ 3`, violating `deg_D(w) ≥ 3`!
        have hd3 : d = 3 := by omega
        have hD2c : IsTwoConnectedOn G D := by
          rcases hAblock with hA1 | h2cD
          · exfalso
            have h1 := hH_mindeg y hyH; rw [hdeg_A y hyA] at h1
            have hsub : D.filter (G.Adj y) ⊆ D.erase y := fun w hw =>
              mem_erase.mpr ⟨(mem_filter.mp hw).2.ne.symm, (mem_filter.mp hw).1⟩
            have h2 := card_le_card hsub
            rw [card_erase_of_mem (mem_insert_of_mem hyA), card_insert_of_notMem hzNA, hA1] at h2; omega
          · exact h2cD
        have hP1_1 : P1.length = 1 := by
          have hpos := List.length_pos_iff_ne_nil.mpr hP1ne
          by_contra hne1
          have hP1_2 : 2 ≤ P1.length := by omega
          have hshort_zy : ∀ L : List V, IsSimplePath G L → (∀ w ∈ L, w ∈ D) →
              ∀ hne : L ≠ [], L.head hne = z → L.getLast hne = y → L.length ≤ 3 := fun L hsp hm hne hh hl => by
            have := hcomb L hsp hm hne hh hl; omega
          have hremA : 0 < (A.erase y).card := by
            rw [card_erase_of_mem hyA]
            have := hD2c.1; rw [card_insert_of_notMem hzNA] at this; omega
          obtain ⟨w, hw⟩ := card_pos.mp hremA
          have hwy := (mem_erase.mp hw).1; have hwA := mem_of_mem_erase hw
          have hwz : w ≠ z := fun h => hzNA (h ▸ hwA)
          have ⟨_, _, hwnbrs⟩ := twoConnected_max_path_le3_off_pair hD2c (mem_insert_self _ _)
            (mem_insert_of_mem hyA) (fun h => hzNA (h ▸ hyA)) hshort_zy w (mem_insert_of_mem hwA) hwz hwy
          have hdegD_w : (D.filter (G.Adj w)).card ≤ 2 := by
            have hsub : D.filter (G.Adj w) ⊆ ({z, y} : Finset V) := fun t ht => by
              rcases hwnbrs t (mem_filter.mp ht).1 (mem_filter.mp ht).2 with rfl | rfl
              · exact mem_insert_self _ _
              · exact mem_insert_of_mem (mem_singleton_self _)
            exact (card_le_card hsub).trans (by rw [card_pair (fun h : z = y => hzNA (h ▸ hyA))])
          have hwH := mem_of_mem_erase (hAez hwA)
          have h3 := hH_mindeg w hwH; rw [hdeg_A w hwA] at h3; omega
        have huz : u = z := by
          have hEq : P1.head hP1ne = P1.getLast hP1ne := by
            rw [List.head_eq_getElem, List.getLast_eq_getElem]; congr 1; omega
          rw [hP1hd, hL0hd, hP1last_z] at hEq; exact hEq
        have hMFy_eq : (MF y).card = (MF x).card := by
          have h1 := hdeg_split y hyH; rw [hdeg_A y hyA] at h1
          have h2 := hxmax y hyH; omega
        exact ⟨huz, y, hyA, hMFy_eq⟩
  -- Prove `H` itself is an edge or 2-connected!
  have hHblock : H.card = 2 ∨ IsTwoConnectedOn G H := by
    by_contra hnot
    push Not at hnot
    have hH3 : 3 ≤ H.card := by omega
    obtain ⟨z0, hz0H, hdisc⟩ : ∃ z0 ∈ H, ¬ IsConnectedOn G (H.erase z0) := by
      by_contra hall; push Not at hall; exact hnot.2 ⟨hH3, hall⟩
    have hex_ab : ∃ a ∈ H.erase z0, ∃ b ∈ H.erase z0, ¬ reachableIn G (H.erase z0) a b := by
      by_contra hall; push Not at hall; exact hdisc hall
    obtain ⟨a0, ha0, b0, hb0, hnab⟩ := hex_ab
    let Ua := compIn G (H.erase z0) a0
    have hUamem : Ua ∈ componentsIn G (H.erase z0) := mem_image_of_mem _ ha0
    obtain ⟨U0, hU0sub, hU0ne, hU0out, hU0cut, hxNU0⟩ :
        ∃ U0 : Finset V, U0 ⊆ H.erase z0 ∧ U0.Nonempty ∧ (H.erase z0 \ U0).Nonempty ∧
          (∀ u ∈ U0, ∀ v ∈ H.erase z0 \ U0, ¬ G.Adj u v) ∧ x ∉ U0 := by
      by_cases hxUa : x ∈ Ua
      · refine ⟨H.erase z0 \ Ua, sdiff_subset, ⟨b0, mem_sdiff.mpr ⟨hb0, fun h => hnab (mem_filter.mp h).2⟩⟩,
          ⟨a0, mem_sdiff.mpr ⟨ha0, fun h => (mem_sdiff.mp h).2 (mem_filter.mpr ⟨ha0, reachableIn_refl ha0⟩)⟩⟩,
          ?_, fun h => (mem_sdiff.mp h).2 hxUa⟩
        intro u hu v hv huv
        have hvUa : v ∈ Ua := by
          by_contra hN; exact (mem_sdiff.mp hv).2 (mem_sdiff.mpr ⟨(mem_sdiff.mp hv).1, hN⟩)
        exact (mem_sdiff.mp hu).2 (componentsIn_no_edge_out hUamem hvUa (mem_sdiff.mp hu).1 huv.symm)
      · exact ⟨Ua, componentsIn_subset hUamem, componentsIn_nonempty hUamem,
          ⟨b0, mem_sdiff.mpr ⟨hb0, fun h => hnab (mem_filter.mp h).2⟩⟩,
          fun u hu v hv huv => (mem_sdiff.mp hv).2 (componentsIn_no_edge_out hUamem hu (mem_sdiff.mp hv).1 huv),
          hxUa⟩
    obtain ⟨z, A, hzH, hAU0, hAez, hAne, hAout, hAcut, _, hAblock⟩ :=
      exists_minimal_cut_side_in (componentsIn_connected hH) hz0H hU0sub hU0ne hU0out hU0cut
    obtain ⟨hxz, y, hyA, hry⟩ :=
      hterm_forces x z A hxH rfl (fun h => hxNU0 (hAU0 h)) hzH hAez hAne hAcut hAblock
    let U1 := H.erase z \ A
    have hU1cut : ∀ u ∈ U1, ∀ v ∈ H.erase z \ U1, ¬ G.Adj u v := fun u hu v hv huv => by
      have hvA : v ∈ A := by
        by_contra hNA; exact (mem_sdiff.mp hv).2 (mem_sdiff.mpr ⟨(mem_sdiff.mp hv).1, hNA⟩)
      exact hAcut v hvA u hu huv.symm
    have hU1out : (H.erase z \ U1).Nonempty := by
      obtain ⟨a, ha⟩ := hAne
      exact ⟨a, mem_sdiff.mpr ⟨hAez ha, fun h => (mem_sdiff.mp h).2 ha⟩⟩
    obtain ⟨z', A', hz'H, hA'U1, hA'ez', hA'ne, _, hA'cut, ⟨a', ha'A', hz'a'⟩, hA'block⟩ :=
      exists_minimal_cut_side_in (componentsIn_connected hH) hzH sdiff_subset hAout hU1out hU1cut
    have hyNA' : y ∉ A' := fun h => (mem_sdiff.mp (hA'U1 h)).2 hyA
    have ⟨hyz', _, _, _⟩ := hterm_forces y z' A' (mem_of_mem_erase (hAez hyA)) hry hyNA'
      hz'H hA'ez' hA'ne hA'cut hA'block
    exact hAcut y hyA a' (hA'U1 ha'A') (hyz' ▸ hz'a')
  -- Now `H` itself is an edge or 2-connected! Pick `y ∈ H.erase x` with `2 ≤ (MF y).card`.
  obtain ⟨u1, hu1, u2, hu2, hu12, hdeg1, hdeg2⟩ :=
    off_cycle_block_two_deg_le_three h2c hc3 hc11 hinj hCmem hCadj hmax hHsubS hH2 hHblock
  obtain ⟨y, hyH, hyx, hMFy2⟩ : ∃ y ∈ H, y ≠ x ∧ 2 ≤ (MF y).card := by
    by_cases h1 : u1 = x
    · exact ⟨u2, hu2, fun h => hu12 (h1.trans h.symm), by have := hdeg_split u2 hu2; omega⟩
    · exact ⟨u1, hu1, h1, by have := hdeg_split u1 hu1; omega⟩
  obtain ⟨by0, hby0⟩ := card_pos.mp (by omega : 0 < (MF y).card)
  obtain ⟨Pxy, hPxysp, hPxymem, hPxyne, hPxyhd, hPxylast⟩ := componentsIn_connected hH x hxH y hyH
  have hPxy2 : 2 ≤ Pxy.length := by
    by_contra hlt
    have hpos := List.length_pos_iff_ne_nil.mpr hPxyne
    have hEq : Pxy.head hPxyne = Pxy.getLast hPxyne := by rw [List.head_eq_getElem, List.getLast_eq_getElem]; congr 1; omega
    exact hyx (hPxylast.symm.trans (hEq.symm.trans hPxyhd))
  have h1d : 1 ≤ d := by
    have := (hpath_gap hxH rfl hyH (hMF_sub_MG y hby0) hPxysp hPxymem hPxy2 hPxyne hPxyhd hPxylast).1
    omega
  -- Split on `d = 1` (impossible), `d = 2` (impossible), `d = 3` (`K_4` with `cycDist = 5`)!
  by_cases hd1 : d = 1
  · exfalso
    have hHcard2 : H.card = 2 := by
      rcases hHblock with h2 | h2cH
      · exact h2
      · exfalso
        obtain ⟨L3, hL3sp, hL3mem, hL3len, hL3ne, hL3hd, hL3last⟩ :=
          twoConnected_path_len3 h2cH hxH hyH hyx.symm
        have := (hpath_gap hxH rfl hyH (hMF_sub_MG y hby0) hL3sp hL3mem (by omega) hL3ne hL3hd hL3last).1
        omega
    have hxy_adj : G.Adj x y := by
      have hP2 : Pxy.length = 2 := by
        have := (hpath_gap hxH rfl hyH (hMF_sub_MG y hby0) hPxysp hPxymem hPxy2 hPxyne hPxyhd hPxylast).1
        omega
      have hst := List.isChain_iff_getElem.mp hPxysp.2 0 (by omega)
      have h0 : Pxy[0]'(by omega) = x := by rw [← List.head_eq_getElem hPxyne, hPxyhd]
      have h1 : Pxy[1]'(by omega) = y := by rw [← hPxylast, List.getLast_eq_getElem]; congr 1; omega
      rw [h0, h1] at hst; exact hst
    have hMFx4 : (MF x).card = 4 := by omega
    have hMGy_sub_MFx : MG y ⊆ MF x := fun b hb =>
      (hpath_gap hxH rfl hyH hb
        ⟨by simp [hyx.symm], List.isChain_cons_cons.mpr ⟨hxy_adj, List.isChain_singleton y⟩⟩
        (fun a ha => by simp only [List.mem_cons, List.not_mem_nil, or_false] at ha; rcases ha with rfl | rfl; exact hxH; exact hyH)
        (by simp) (List.cons_ne_nil _ _) rfl rfl).2 (by simp [hd1])
    have hMFy4 : (MF y).card = 4 := by
      have h1 := hdeg_split y hyH
      have hdy : (H.filter (G.Adj y)).card ≤ 1 := by
        have hsub : H.filter (G.Adj y) ⊆ H.erase y := fun w hw =>
          mem_erase.mpr ⟨(mem_filter.mp hw).2.ne.symm, (mem_filter.mp hw).1⟩
        have := card_le_card hsub; rw [card_erase_of_mem hyH, hHcard2] at this; omega
      have h2 := hxmax y hyH; omega
    have hMFy_eq_MFx : MF y = MF x := eq_of_subset_of_card_le ((hMF_sub_MG y).trans hMGy_sub_MFx) (by omega)
    have hdist3 : ∀ a ∈ MF x, ∀ b ∈ MF x, a ≠ b → 3 ≤ cycDist c a b := by
      intro a ha b hb hab
      have hax : G.Adj x (C a) := (mem_filter.mp ha).2.2
      have hby : G.Adj y (C b) := (mem_filter.mp (hMFy_eq_MFx.symm ▸ hb)).2.2
      have hxNC : ∀ r : Fin c, x ≠ C r := fun r h => (mem_sdiff.mp (hHsubS hxH)).2 (h ▸ mem_image_of_mem C (mem_univ r))
      have hyNC : ∀ r : Fin c, y ≠ C r := fun r h => (mem_sdiff.mp (hHsubS hyH)).2 (h ▸ mem_image_of_mem C (mem_univ r))
      have hCab : C a ≠ C b := fun h => hab (hinj h)
      have hEsp : IsSimplePath G [C a, x, y, C b] :=
        ⟨by simp [hxNC b, hyNC b, hyx.symm, hCab, (hxNC a).symm, (hyNC a).symm],
          List.isChain_cons_cons.mpr ⟨hax.symm, List.isChain_cons_cons.mpr ⟨hxy_adj,
            List.isChain_cons_cons.mpr ⟨hby, List.isChain_singleton _⟩⟩⟩⟩
      have hEmem : ∀ w ∈ [C a, x, y, C b], w ∈ S := fun w hw => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl | rfl; exact hCmem a; exact hFsub (hHsubF hxH); exact hFsub (hHsubF hyH); exact hCmem b
      have hEint : ∀ k : Fin [C a, x, y, C b].length, 0 < k.val → k.val + 1 < [C a, x, y, C b].length →
          ∀ r : Fin c, [C a, x, y, C b][k] ≠ C r := by
        rintro ⟨kv, hkv⟩ hk0 hkl r; dsimp only at hk0 hkl
        cases kv with
        | zero => omega
        | succ m =>
          cases m with
          | zero => exact hxNC r
          | succ n =>
            cases n with
            | zero => exact hyNC r
            | succ _ => simp at hkl; omega
      have hear := ear_length_le_cycDist hc3 hinj hCmem hCadj hmax hab hEsp hEmem
        (by simp) (List.cons_ne_nil _ _) rfl rfl hEint
      simpa using hear
    have hpack := cyclic_dist_bound hc3 (by omega : 2 ≤ (MF x).card) hdist3
    omega
  · by_cases hd2 : d = 2
    · exfalso
      have hMFx3 : (MF x).card = 3 := by omega
      have hH2c : IsTwoConnectedOn G H := by
        rcases hHblock with h2 | h2cH
        · exfalso
          have h1 := hH_mindeg x hxH
          have hsub : H.filter (G.Adj x) ⊆ H.erase x := fun w hw =>
            mem_erase.mpr ⟨(mem_filter.mp hw).2.ne.symm, (mem_filter.mp hw).1⟩
          have h3 := card_le_card hsub; rw [card_erase_of_mem hxH, h2] at h3; omega
        · exact h2cH
      have hshort_xy : ∀ L : List V, IsSimplePath G L → (∀ w ∈ L, w ∈ H) →
          ∀ hne : L ≠ [], L.head hne = x → L.getLast hne = y → L.length ≤ 3 := by
        intro L hsp hm hne hh hl
        by_cases hL2 : 2 ≤ L.length
        · have := (hpath_gap hxH rfl hyH (hMF_sub_MG y hby0) hsp hm hL2 hne hh hl).1; omega
        · omega
      have hoff := twoConnected_max_path_le3_off_pair hH2c hxH hyH hyx.symm hshort_xy
      have hHcard3 : H.card = 3 := by
        have h3 : 3 ≤ H.card := hH2c.1
        by_contra hne3
        have hrem2 : 2 ≤ ((H.erase x).erase y).card := by
          rw [card_erase_of_mem (mem_erase.mpr ⟨hyx, hyH⟩), card_erase_of_mem hxH]; omega
        obtain ⟨w1, hw1, w2, hw2, hw12⟩ := one_lt_card.mp (by omega : 1 < ((H.erase x).erase y).card)
        have hw1y := (mem_erase.mp hw1).1; have hw1x := (mem_erase.mp (mem_of_mem_erase hw1)).1
        have hw1H := mem_of_mem_erase (mem_of_mem_erase hw1)
        have hw2y := (mem_erase.mp hw2).1; have hw2x := (mem_erase.mp (mem_of_mem_erase hw2)).1
        have hw2H := mem_of_mem_erase (mem_of_mem_erase hw2)
        have ⟨hw1_x, hw1_y, _⟩ := hoff w1 hw1H hw1x hw1y
        have ⟨_, hw2_y, hw2_nbrs⟩ := hoff w2 hw2H hw2x hw2y
        have hdeg2_w2 : (H.filter (G.Adj w2)).card ≤ 2 := by
          have hsub : H.filter (G.Adj w2) ⊆ ({x, y} : Finset V) := fun t ht => by
            rcases hw2_nbrs t (mem_filter.mp ht).1 (mem_filter.mp ht).2 with rfl | rfl
            · exact mem_insert_self _ _
            · exact mem_insert_of_mem (mem_singleton_self _)
          exact (card_le_card hsub).trans (by rw [card_pair hyx.symm])
        have hMFw2 : 3 ≤ (MF w2).card := by have := hdeg_split w2 hw2H; omega
        obtain ⟨bw2, hbw2⟩ := card_pos.mp (by omega : 0 < (MF w2).card)
        have hP4sp : IsSimplePath G [x, w1, y, w2] :=
          ⟨by simp [hw1x.symm, hyx.symm, hw2x.symm, hw1y, hw12, hw2y.symm],
            List.isChain_cons_cons.mpr ⟨hw1_x.symm, List.isChain_cons_cons.mpr ⟨hw1_y,
              List.isChain_cons_cons.mpr ⟨hw2_y.symm, List.isChain_singleton w2⟩⟩⟩⟩
        have hP4mem : ∀ a ∈ [x, w1, y, w2], a ∈ H := fun a ha => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl | rfl | rfl; exact hxH; exact hw1H; exact hyH; exact hw2H
        have := (hpath_gap hxH rfl hw2H (hMF_sub_MG w2 hbw2) hP4sp hP4mem (by simp)
          (List.cons_ne_nil _ _) rfl rfl).1
        simp at this; omega
      obtain ⟨w, hw⟩ := card_pos.mp (by
        rw [card_erase_of_mem (mem_erase.mpr ⟨hyx, hyH⟩), card_erase_of_mem hxH, hHcard3]; omega : 0 < ((H.erase x).erase y).card)
      have hwy := (mem_erase.mp hw).1; have hwx := (mem_erase.mp (mem_of_mem_erase hw)).1
      have hwH := mem_of_mem_erase (mem_of_mem_erase hw)
      have ⟨hw_x, hw_y, _⟩ := hoff w hwH hwx hwy
      have hMFy3 : (MF y).card = 3 := by
        have h1 := hdeg_split y hyH
        have hdy : (H.filter (G.Adj y)).card ≤ 2 := by
          have hsub : H.filter (G.Adj y) ⊆ H.erase y := fun t ht =>
            mem_erase.mpr ⟨(mem_filter.mp ht).2.ne.symm, (mem_filter.mp ht).1⟩
          have := card_le_card hsub; rw [card_erase_of_mem hyH, hHcard3] at this; omega
        have h2 := hxmax y hyH; omega
      have hMGy_sub_MFx : MG y ⊆ MF x := fun b hb =>
        (hpath_gap hxH rfl hyH hb
          ⟨by simp [hwx.symm, hyx.symm, hwy], List.isChain_cons_cons.mpr ⟨hw_x.symm,
            List.isChain_cons_cons.mpr ⟨hw_y, List.isChain_singleton y⟩⟩⟩
          (fun a ha => by simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
                          rcases ha with rfl | rfl | rfl; exact hxH; exact hwH; exact hyH)
          (by simp) (List.cons_ne_nil _ _) rfl rfl).2 (by simp [hd2])
      have hMFy_eq_MFx : MF y = MF x := eq_of_subset_of_card_le ((hMF_sub_MG y).trans hMGy_sub_MFx) (by omega)
      have hdist4 : ∀ a ∈ MF x, ∀ b ∈ MF x, a ≠ b → 4 ≤ cycDist c a b := by
        intro a ha b hb hab
        have hax : G.Adj x (C a) := (mem_filter.mp ha).2.2
        have hby : G.Adj y (C b) := (mem_filter.mp (hMFy_eq_MFx.symm ▸ hb)).2.2
        have hNC : ∀ z ∈ H, ∀ r : Fin c, z ≠ C r := fun z hz r h =>
          (mem_sdiff.mp (hHsubS hz)).2 (h ▸ mem_image_of_mem C (mem_univ r))
        have hCab : C a ≠ C b := fun h => hab (hinj h)
        have hEsp : IsSimplePath G [C a, x, w, y, C b] :=
          ⟨by simp [hNC x hxH, hNC w hwH, hNC y hyH, hwx.symm, hyx.symm, hwy, hCab,
              (hNC x hxH a).symm, (hNC w hwH a).symm, (hNC y hyH a).symm],
            List.isChain_cons_cons.mpr ⟨hax.symm, List.isChain_cons_cons.mpr ⟨hw_x.symm,
              List.isChain_cons_cons.mpr ⟨hw_y, List.isChain_cons_cons.mpr ⟨hby, List.isChain_singleton _⟩⟩⟩⟩⟩
        have hEmem : ∀ z ∈ [C a, x, w, y, C b], z ∈ S := fun z hz => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl | rfl | rfl | rfl
          · exact hCmem a
          · exact hFsub (hHsubF hxH)
          · exact hFsub (hHsubF hwH)
          · exact hFsub (hHsubF hyH)
          · exact hCmem b
        have hEint : ∀ k : Fin [C a, x, w, y, C b].length, 0 < k.val → k.val + 1 < [C a, x, w, y, C b].length →
            ∀ r : Fin c, [C a, x, w, y, C b][k] ≠ C r := by
          rintro ⟨kv, hkv⟩ hk0 hkl r; dsimp only at hk0 hkl
          cases kv with
          | zero => omega
          | succ m =>
            cases m with
            | zero => exact hNC x hxH r
            | succ n =>
              cases n with
              | zero => exact hNC w hwH r
              | succ p =>
                cases p with
                | zero => exact hNC y hyH r
                | succ _ => simp at hkl; omega
        have hear := ear_length_le_cycDist hc3 hinj hCmem hCadj hmax hab hEsp hEmem
          (by simp) (List.cons_ne_nil _ _) rfl rfl hEint
        simpa using hear
      have hpack := cyclic_dist_bound hc3 (by omega : 2 ≤ (MF x).card) hdist4
      omega
    · -- Case `d = 3`: `H` is a `K_4` on `C_{10}` or `C_{11}` with 2 common ports at `cycDist = 5`!
      have hd3 : d = 3 := by omega
      have hMFx2 : (MF x).card = 2 := by omega
      have hH4_le : 4 ≤ H.card := by
        have h1 := hH_mindeg x hxH
        have hsub : H.filter (G.Adj x) ⊆ H.erase x := fun w hw =>
          mem_erase.mpr ⟨(mem_filter.mp hw).2.ne.symm, (mem_filter.mp hw).1⟩
        have h2 := card_le_card hsub; rw [card_erase_of_mem hxH] at h2; omega
      have hH2c : IsTwoConnectedOn G H := hHblock.resolve_left (by omega)
      have hshort_xy : ∀ L : List V, IsSimplePath G L → (∀ w ∈ L, w ∈ H) →
          ∀ hne : L ≠ [], L.head hne = x → L.getLast hne = y → L.length ≤ 4 := by
        intro L hsp hm hne hh hl
        by_cases hL2 : 2 ≤ L.length
        · have := (hpath_gap hxH rfl hyH (hMF_sub_MG y hby0) hsp hm hL2 hne hh hl).1; omega
        · omega
      -- Apply `port_component_classification` to `H` with `W = {x, y}`!
      let W : Finset V := {x, y}
      have hWsub : W ⊆ H := fun a ha => by
        rcases mem_insert.mp ha with rfl | h; exact hxH; rw [mem_singleton.mp h]; exact hyH
      have hW2 : 2 ≤ W.card := by rw [card_pair hyx.symm]
      have hcomp_edge : ∀ J ∈ componentsIn G (H \ W),
          J.card = 2 ∧ ∀ u ∈ J, ∀ v ∈ J, (u ≠ v → G.Adj u v) ∧ G.Adj u x ∧ G.Adj u y ∧ (H.filter (G.Adj u)).card = 3 := by
        intro J hJ
        have hclass : J.card = 1 ∨ J.card = 2 ∨ (3 ≤ J.card ∧ ∃ ctr ∈ J, ∃ w0 ∈ W,
            (∀ a ∈ J.erase ctr, G.Adj ctr a) ∧
            (∀ a ∈ J.erase ctr, ∀ b ∈ J.erase ctr, ¬ G.Adj a b) ∧
            (∀ a ∈ J.erase ctr, ∀ w ∈ W, G.Adj a w ↔ w = w0)) := by
          refine port_component_classification hH2c hWsub hW2 hJ ?_
          intro L hLsp hLmem hL3 hLne w1 hw1 w2 hw2 h1 h2
          by_contra hw12
          have hLNW : ∀ a ∈ L, a ∉ W := fun a ha => (mem_sdiff.mp (componentsIn_subset hJ (hLmem a ha))).2
          let E := w1 :: (L ++ [w2])
          have hEsp : IsSimplePath G E := by
            have hL2_nd : (L ++ [w2]).Nodup := by
              rw [List.nodup_append]
              exact ⟨hLsp.1, List.nodup_singleton _, fun a ha b hb heq => by
                rw [List.mem_singleton.mp hb] at heq; exact hLNW a ha (heq ▸ hw2)⟩
            have hL2_ch : (L ++ [w2]).IsChain G.Adj := by
              rw [List.isChain_append]
              refine ⟨hLsp.2, List.isChain_singleton _, fun a ha b hb => ?_⟩
              rw [List.getLast?_eq_some_getLast hLne, Option.mem_def, Option.some.injEq] at ha
              simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb
              rw [← ha, ← hb]; exact h2.symm
            refine ⟨List.nodup_cons.mpr ⟨fun h => by
              rcases List.mem_append.mp h with h' | h'
              · exact hLNW w1 h' hw1
              · exact hw12 (List.mem_singleton.mp h'), hL2_nd⟩, ?_⟩
            cases hLc : L with
            | nil => exact (hLne hLc).elim
            | cons l0 lt =>
              have hl0 : l0 = L.head hLne := by simp [hLc]
              dsimp only [E]; rw [hLc]; rw [hLc] at hL2_ch
              exact List.isChain_cons_cons.mpr ⟨hl0 ▸ h1, hL2_ch⟩
          have hEmem : ∀ a ∈ E, a ∈ H := fun a ha => by
            rcases List.mem_cons.mp ha with rfl | ha'
            · exact hWsub hw1
            · rcases List.mem_append.mp ha' with h' | h'
              · exact (mem_sdiff.mp (componentsIn_subset hJ (hLmem a h'))).1
              · rw [List.mem_singleton.mp h']; exact hWsub hw2
          have hElast : E.getLast (List.cons_ne_nil _ _) = w2 := by
            dsimp only [E]; rw [List.getLast_cons (by simp), List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)]; rfl
          have hElen5 : 5 ≤ E.length := by simp [E]; omega
          rcases mem_insert.mp hw1 with rfl | hw1'
          · have hw2y : w2 = y := (mem_insert.mp hw2).resolve_left (Ne.symm hw12) |> mem_singleton.mp
            have := hshort_xy E hEsp hEmem (List.cons_ne_nil _ _) rfl (hElast.trans hw2y)
            omega
          · have hw1y : w1 = y := mem_singleton.mp hw1'
            have hw2x : w2 = x := by
              rcases mem_insert.mp hw2 with h | h
              · exact h
              · exact (hw12 (hw1y.trans (mem_singleton.mp h).symm)).elim
            have hRne : E.reverse ≠ [] := List.reverse_ne_nil_iff.mpr (List.cons_ne_nil _ _)
            have := hshort_xy E.reverse hEsp.reverse (fun a ha => hEmem a (List.mem_reverse.mp ha))
              hRne (by rw [List.head_reverse, hElast, hw2x]) (by rw [List.getLast_reverse]; exact hw1y)
            rw [List.length_reverse] at this; omega
        rcases hclass with h1 | h2 | ⟨h3, ctr, hctr, w0, hw0, _, hindep, hsole⟩
        · exfalso
          obtain ⟨u, hueq⟩ := card_eq_one.mp h1
          have huJ : u ∈ J := hueq ▸ mem_singleton_self u
          have huH : u ∈ H := (mem_sdiff.mp (componentsIn_subset hJ huJ)).1
          have hsub : H.filter (G.Adj u) ⊆ W := fun z hz => by
            have hzH := (mem_filter.mp hz).1; have huz := (mem_filter.mp hz).2
            by_contra hzNW
            have hzJ : z ∈ J := componentsIn_no_edge_out hJ huJ (mem_sdiff.mpr ⟨hzH, hzNW⟩) huz
            exact huz.ne (mem_singleton.mp (hueq ▸ hzJ)).symm
          have hle2 : (H.filter (G.Adj u)).card ≤ 2 := (card_le_card hsub).trans (by rw [card_pair hyx.symm])
          have := hH_mindeg u huH; omega
        · refine ⟨h2, fun u hu v hv => ?_⟩
          have huH : u ∈ H := (mem_sdiff.mp (componentsIn_subset hJ hu)).1
          have hsub : H.filter (G.Adj u) ⊆ J.erase u ∪ W := fun z hz => by
            have hzH := (mem_filter.mp hz).1; have huz := (mem_filter.mp hz).2
            by_cases hzW : z ∈ W
            · exact mem_union_right _ hzW
            · exact mem_union_left _ (mem_erase.mpr ⟨huz.ne.symm,
                componentsIn_no_edge_out hJ hu (mem_sdiff.mpr ⟨hzH, hzW⟩) huz⟩)
          have hdisj_u : Disjoint (J.erase u) W := Finset.disjoint_left.mpr fun z hz1 hz2 =>
            (mem_sdiff.mp (componentsIn_subset hJ (mem_of_mem_erase hz1))).2 hz2
          have hcard3 : (J.erase u ∪ W).card = 3 := by
            rw [card_union_of_disjoint hdisj_u, card_erase_of_mem hu, h2, card_pair hyx.symm]
          have hmin3 := hH_mindeg u huH
          have hEq : H.filter (G.Adj u) = J.erase u ∪ W := eq_of_subset_of_card_le hsub (by omega)
          refine ⟨fun huv => ?_, ?_, ?_, by rw [hEq, hcard3]⟩
          · exact (mem_filter.mp (hEq ▸ mem_union_left W (mem_erase.mpr ⟨huv.symm, hv⟩))).2
          · exact (mem_filter.mp (hEq ▸ mem_union_right (J.erase u) (mem_insert_self x {y}))).2
          · exact (mem_filter.mp (hEq ▸ mem_union_right (J.erase u) (mem_insert_of_mem (mem_singleton_self y)))).2
        · exfalso
          obtain ⟨u, hu⟩ := card_pos.mp (by rw [card_erase_of_mem hctr]; omega : 0 < (J.erase ctr).card)
          have huJ := mem_of_mem_erase hu
          have huH : u ∈ H := (mem_sdiff.mp (componentsIn_subset hJ huJ)).1
          have hsub : H.filter (G.Adj u) ⊆ ({ctr, w0} : Finset V) := fun z hz => by
            have hzH := (mem_filter.mp hz).1; have huz := (mem_filter.mp hz).2
            by_cases hzW : z ∈ W
            · rw [(hsole u hu z hzW).mp huz]; exact mem_insert_of_mem (mem_singleton_self _)
            · have hzJ : z ∈ J := componentsIn_no_edge_out hJ huJ (mem_sdiff.mpr ⟨hzH, hzW⟩) huz
              by_cases hzc : z = ctr
              · exact hzc ▸ mem_insert_self _ _
              · exact (hindep u hu z (mem_erase.mpr ⟨hzc, hzJ⟩) huz).elim
          have hle2 : (H.filter (G.Adj u)).card ≤ 2 := (card_le_card hsub).trans card_le_two
          have := hH_mindeg u huH; omega
      -- Pick a component `J1` of `H \ W` and show `H \ W = J1` (so `H.card = 4`)!
      have hHW_pos : 0 < (H \ W).card := by
        have h1 := card_sdiff_add_card_eq_card hWsub; rw [card_pair hyx.symm] at h1; omega
      obtain ⟨v0, hv0⟩ := card_pos.mp hHW_pos
      let J1 := compIn G (H \ W) v0
      have hJ1mem : J1 ∈ componentsIn G (H \ W) := mem_image_of_mem _ hv0
      obtain ⟨hJ1card, hJ1props⟩ := hcomp_edge J1 hJ1mem
      obtain ⟨a, haJ1, b, hbJ1, hab⟩ := one_lt_card.mp (by omega : 1 < J1.card)
      have hJ1eq : J1 = {a, b} := (eq_of_subset_of_card_le
        (fun z hz => by rcases mem_insert.mp hz with rfl | h; exact haJ1; rw [mem_singleton.mp h]; exact hbJ1)
        (by rw [card_pair hab, hJ1card])).symm
      have hab_adj : G.Adj a b := (hJ1props a haJ1 b hbJ1).1 hab
      have ha_x : G.Adj a x := (hJ1props a haJ1 a haJ1).2.1
      have ha_y : G.Adj a y := (hJ1props a haJ1 a haJ1).2.2.1
      have hb_x : G.Adj b x := (hJ1props b hbJ1 b hbJ1).2.1
      have hb_y : G.Adj b y := (hJ1props b hbJ1 b hbJ1).2.2.1
      have hJ1_all : H \ W = J1 := by
        by_contra hne
        have hss : J1 ⊂ H \ W := Finset.ssubset_iff_subset_ne.mpr ⟨componentsIn_subset hJ1mem, Ne.symm hne⟩
        obtain ⟨v2, hv2HW, hv2NJ1⟩ := Finset.exists_of_ssubset hss
        let J2 := compIn G (H \ W) v2
        have hJ2mem : J2 ∈ componentsIn G (H \ W) := mem_image_of_mem _ hv2HW
        have hv2J2 : v2 ∈ J2 := mem_filter.mpr ⟨hv2HW, reachableIn_refl hv2HW⟩
        have hJ12 : J1 ≠ J2 := fun h => hv2NJ1 (h ▸ hv2J2)
        have hdisj12 : Disjoint J1 J2 := componentsIn_pairwiseDisjoint G (H \ W) hJ1mem hJ2mem hJ12
        obtain ⟨_, hJ2props⟩ := hcomp_edge J2 hJ2mem
        have hv2_y : G.Adj v2 y := (hJ2props v2 hv2J2 v2 hv2J2).2.2.1
        have hv2_deg3 : (H.filter (G.Adj v2)).card = 3 := (hJ2props v2 hv2J2 v2 hv2J2).2.2.2
        have hv2H : v2 ∈ H := (mem_sdiff.mp hv2HW).1
        have hMFv2 : 2 ≤ (MF v2).card := by have := hdeg_split v2 hv2H; omega
        obtain ⟨bv2, hbv2⟩ := card_pos.mp (by omega : 0 < (MF v2).card)
        have haNW : a ∉ W := (mem_sdiff.mp (componentsIn_subset hJ1mem haJ1)).2
        have hbNW : b ∉ W := (mem_sdiff.mp (componentsIn_subset hJ1mem hbJ1)).2
        have hv2NW : v2 ∉ W := (mem_sdiff.mp hv2HW).2
        have hax_ne : x ≠ a := fun h => haNW (h ▸ mem_insert_self _ _)
        have hbx_ne : x ≠ b := fun h => hbNW (h ▸ mem_insert_self _ _)
        have hv2x_ne : x ≠ v2 := fun h => hv2NW (h ▸ mem_insert_self _ _)
        have hay_ne : a ≠ y := fun h => haNW (h ▸ mem_insert_of_mem (mem_singleton_self _))
        have hby_ne : b ≠ y := fun h => hbNW (h ▸ mem_insert_of_mem (mem_singleton_self _))
        have hv2y_ne : y ≠ v2 := fun h => hv2NW (h ▸ mem_insert_of_mem (mem_singleton_self _))
        have hav2 : a ≠ v2 := fun h => Finset.disjoint_left.mp hdisj12 haJ1 (h ▸ hv2J2)
        have hbv2_ne : b ≠ v2 := fun h => Finset.disjoint_left.mp hdisj12 hbJ1 (h ▸ hv2J2)
        have hP5sp : IsSimplePath G [x, a, b, y, v2] :=
          ⟨by simp [hax_ne, hbx_ne, hyx.symm, hv2x_ne, hab, hay_ne, hav2, hby_ne, hbv2_ne, hv2y_ne],
            List.isChain_cons_cons.mpr ⟨ha_x.symm, List.isChain_cons_cons.mpr ⟨hab_adj,
              List.isChain_cons_cons.mpr ⟨hb_y, List.isChain_cons_cons.mpr ⟨hv2_y.symm, List.isChain_singleton v2⟩⟩⟩⟩⟩
        have hP5mem : ∀ z ∈ [x, a, b, y, v2], z ∈ H := fun z hz => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl | rfl | rfl | rfl
          · exact hxH
          · exact (mem_sdiff.mp (componentsIn_subset hJ1mem haJ1)).1
          · exact (mem_sdiff.mp (componentsIn_subset hJ1mem hbJ1)).1
          · exact hyH
          · exact hv2H
        have := (hpath_gap hxH rfl hv2H (hMF_sub_MG v2 hbv2) hP5sp hP5mem (by simp)
          (List.cons_ne_nil _ _) rfl rfl).1
        simp at this; omega
      have hHcard4 : H.card = 4 := by
        have h1 := card_sdiff_add_card_eq_card hWsub
        rw [hJ1_all, hJ1card, card_pair hyx.symm] at h1; omega
      have haH : a ∈ H := (mem_sdiff.mp (componentsIn_subset hJ1mem haJ1)).1
      have hbH : b ∈ H := (mem_sdiff.mp (componentsIn_subset hJ1mem hbJ1)).1
      have haNW : a ∉ W := (mem_sdiff.mp (componentsIn_subset hJ1mem haJ1)).2
      have hbNW : b ∉ W := (mem_sdiff.mp (componentsIn_subset hJ1mem hbJ1)).2
      have hHeq : H = {x, y, a, b} := by
        have hsub : ({x, y, a, b} : Finset V) ⊆ H := fun z hz => by
          simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl | rfl | rfl; exact hxH; exact hyH; exact haH; exact hbH
        have hax_ne : x ≠ a := fun h => haNW (h ▸ mem_insert_self _ _)
        have hbx_ne : x ≠ b := fun h => hbNW (h ▸ mem_insert_self _ _)
        have hay_ne : y ≠ a := fun h => haNW (h ▸ mem_insert_of_mem (mem_singleton_self _))
        have hby_ne : y ≠ b := fun h => hbNW (h ▸ mem_insert_of_mem (mem_singleton_self _))
        have hcard4 : ({x, y, a, b} : Finset V).card = 4 := by
          rw [card_insert_of_notMem (by simp [hyx.symm, hax_ne, hbx_ne]),
            card_insert_of_notMem (by simp [hay_ne, hby_ne]), card_pair hab]
        exact (eq_of_subset_of_card_le hsub (by omega)).symm
      -- `x` has `deg_H(x) ≥ 3` inside `H.erase x = {y, a, b}`, so `G.Adj x y`!
      have hxy_adj : G.Adj x y := by
        have h3 := hH_mindeg x hxH
        have hsub : H.filter (G.Adj x) ⊆ H.erase x := fun z hz =>
          mem_erase.mpr ⟨(mem_filter.mp hz).2.ne.symm, (mem_filter.mp hz).1⟩
        have hEq : H.filter (G.Adj x) = H.erase x :=
          eq_of_subset_of_card_le hsub (by rw [card_erase_of_mem hxH, hHcard4]; omega)
        exact (mem_filter.mp (hEq ▸ mem_erase.mpr ⟨hyx, hyH⟩)).2
      have hHcliq : ∀ u ∈ H, ∀ v ∈ H, u ≠ v → G.Adj u v := by
        intro u hu v hv huv
        rw [hHeq] at hu hv; simp only [mem_insert, mem_singleton] at hu hv
        rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl
        · exact (huv rfl).elim
        · exact hxy_adj
        · exact ha_x.symm
        · exact hb_x.symm
        · exact hxy_adj.symm
        · exact (huv rfl).elim
        · exact ha_y.symm
        · exact hb_y.symm
        · exact ha_x
        · exact ha_y
        · exact (huv rfl).elim
        · exact hab_adj
        · exact hb_x
        · exact hb_y
        · exact hab_adj.symm
        · exact (huv rfl).elim
      -- Every `v ∈ H` has `(MF v).card = 2` and `MG v = MF x = {i1, i2}`!
      have hMF_all2 : ∀ v ∈ H, (MF v).card = 2 := fun v hv => by
        have h1 := hdeg_split v hv
        have hdv : (H.filter (G.Adj v)).card ≤ 3 := by
          have hsub : H.filter (G.Adj v) ⊆ H.erase v := fun t ht =>
            mem_erase.mpr ⟨(mem_filter.mp ht).2.ne.symm, (mem_filter.mp ht).1⟩
          have := card_le_card hsub; rw [card_erase_of_mem hv, hHcard4] at this; omega
        have h2 := hxmax v hv; omega
      have hMG_eq_MFx : ∀ v ∈ H, MG v = MF x := by
        have hsub_of_ne : ∀ u ∈ H, ∀ v ∈ H, u ≠ v → MG v ⊆ MF u := by
          intro u hu v hv huv c0 hc0
          have hrem2 : ((H.erase u).erase v).card = 2 := by
            rw [card_erase_of_mem (mem_erase.mpr ⟨huv.symm, hv⟩), card_erase_of_mem hu, hHcard4]
          obtain ⟨t1, ht1, t2, ht2, ht12⟩ := one_lt_card.mp (by omega : 1 < ((H.erase u).erase v).card)
          have ht1v := (mem_erase.mp ht1).1; have ht1u := (mem_erase.mp (mem_of_mem_erase ht1)).1
          have ht1H := mem_of_mem_erase (mem_of_mem_erase ht1)
          have ht2v := (mem_erase.mp ht2).1; have ht2u := (mem_erase.mp (mem_of_mem_erase ht2)).1
          have ht2H := mem_of_mem_erase (mem_of_mem_erase ht2)
          exact (hpath_gap hu (by rw [hMF_all2 u hu, hMFx2]) hv hc0
            ⟨by simp [ht1u.symm, ht2u.symm, huv, ht12, ht1v, ht2v],
              List.isChain_cons_cons.mpr ⟨hHcliq u hu t1 ht1H ht1u.symm,
                List.isChain_cons_cons.mpr ⟨hHcliq t1 ht1H t2 ht2H ht12,
                  List.isChain_cons_cons.mpr ⟨hHcliq t2 ht2H v hv ht2v, List.isChain_singleton v⟩⟩⟩⟩
            (fun z hz => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
                            rcases hz with rfl | rfl | rfl | rfl; exact hu; exact ht1H; exact ht2H; exact hv)
            (by simp) (List.cons_ne_nil _ _) rfl rfl).2 (by simp [hd3])
        have hMFy_eq : MF y = MF x :=
          eq_of_subset_of_card_le ((hMF_sub_MG y).trans (hsub_of_ne x hxH y hyH hyx.symm))
            (by rw [hMF_all2 y hyH, hMFx2])
        intro v hv
        by_cases hvx : v = x
        · rw [hvx]
          exact eq_of_subset_of_card_le ((hsub_of_ne y hyH x hxH hyx).trans (hMFy_eq ▸ Subset.rfl))
            (by have := card_le_card (hMF_sub_MG x); omega)
        · exact eq_of_subset_of_card_le (hsub_of_ne x hxH v hv (Ne.symm hvx))
            (by have := card_le_card (hMF_sub_MG v); rw [hMF_all2 v hv] at this; omega)
      obtain ⟨i1, hi1, i2, hi2, hi12⟩ := one_lt_card.mp (by omega : 1 < (MF x).card)
      have hMFx_eq_pair : MF x = {i1, i2} :=
        (eq_of_subset_of_card_le
          (fun z hz => by rcases mem_insert.mp hz with rfl | h; exact hi1; rw [mem_singleton.mp h]; exact hi2)
          (by rw [card_pair hi12, hMFx2])).symm
      -- 5-edge ear `[C i1, x, a, b, y, C i2]` gives `5 ≤ cycDist c i1 i2`, forcing `c ∈ {10, 11}` and `cycDist = 5`!
      have hdist5 : 5 ≤ cycDist c i1 i2 := by
        have hx_i1 : G.Adj x (C i1) := (mem_filter.mp hi1).2.2
        have hy_i2 : G.Adj y (C i2) := (mem_filter.mp (show i2 ∈ MG y by rw [hMG_eq_MFx y hyH]; exact hi2)).2
        have hNC : ∀ z ∈ H, ∀ r : Fin c, z ≠ C r := fun z hz r h =>
          (mem_sdiff.mp (hHsubS hz)).2 (h ▸ mem_image_of_mem C (mem_univ r))
        have hCi12 : C i1 ≠ C i2 := fun h => hi12 (hinj h)
        have hax_ne : x ≠ a := fun h => haNW (h ▸ mem_insert_self _ _)
        have hbx_ne : x ≠ b := fun h => hbNW (h ▸ mem_insert_self _ _)
        have hay_ne : a ≠ y := fun h => haNW (h ▸ mem_insert_of_mem (mem_singleton_self _))
        have hby_ne : b ≠ y := fun h => hbNW (h ▸ mem_insert_of_mem (mem_singleton_self _))
        have hEsp : IsSimplePath G [C i1, x, a, b, y, C i2] :=
          ⟨by simp [hNC x hxH, hNC a haH, hNC b hbH, hNC y hyH, hax_ne, hbx_ne, hyx.symm, hab, hay_ne, hby_ne, hCi12,
              (hNC x hxH i1).symm, (hNC a haH i1).symm, (hNC b hbH i1).symm, (hNC y hyH i1).symm],
            List.isChain_cons_cons.mpr ⟨hx_i1.symm, List.isChain_cons_cons.mpr ⟨ha_x.symm,
              List.isChain_cons_cons.mpr ⟨hab_adj, List.isChain_cons_cons.mpr ⟨hb_y,
                List.isChain_cons_cons.mpr ⟨hy_i2, List.isChain_singleton _⟩⟩⟩⟩⟩⟩
        have hEmem : ∀ z ∈ [C i1, x, a, b, y, C i2], z ∈ S := fun z hz => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
          · exact hCmem i1
          · exact hFsub (hHsubF hxH)
          · exact hFsub (hHsubF haH)
          · exact hFsub (hHsubF hbH)
          · exact hFsub (hHsubF hyH)
          · exact hCmem i2
        have hEint : ∀ k : Fin [C i1, x, a, b, y, C i2].length, 0 < k.val → k.val + 1 < [C i1, x, a, b, y, C i2].length →
            ∀ r : Fin c, [C i1, x, a, b, y, C i2][k] ≠ C r := by
          rintro ⟨kv, hkv⟩ hk0 hkl r; dsimp only at hk0 hkl
          cases kv with
          | zero => omega
          | succ m =>
            cases m with
            | zero => exact hNC x hxH r
            | succ n =>
              cases n with
              | zero => exact hNC a haH r
              | succ p =>
                cases p with
                | zero => exact hNC b hbH r
                | succ q =>
                  cases q with
                  | zero => exact hNC y hyH r
                  | succ _ => simp at hkl; omega
        have hear := ear_length_le_cycDist hc3 hinj hCmem hCadj hmax hi12 hEsp hEmem
          (by simp) (List.cons_ne_nil _ _) rfl rfl hEint
        simpa using hear
      have h2d := two_mul_cycDist_le i1 i2
      refine ⟨hHcard4, by omega, hHcliq, i1, i2, by omega,
        (mem_filter.mp hi1).2.1, (mem_filter.mp hi2).2.1, ?_⟩
      intro v hv i
      have : G.Adj v (C i) ↔ i ∈ MG v := by simp [MG]
      rw [this, hMG_eq_MFx v hv, hMFx_eq_pair, mem_insert, mem_singleton]

end Section15S2


/-! ## Section 3 (`Section 1.5.4`): Five Ports from an Exterior Singleton -/

section Section15S3

open scoped Classical
open Finset

/-- Generic `(1, 2)` cycle reconnection helper for Section 1.5.4: deleting the 1-edge arc `[r, r+1]` and
    the disjoint 2-edge arc `[j, j+2]` and reconnecting `r..j` by `P` (`≥ 2` edges off `C`,
    avoiding `x`) and `(r+1)..(j+2)` via `x` extends `C`, contradicting `hmax`. -/
private lemma s3_reconnect_1_2 {G : SimpleGraph V} {S : Finset V} {c : ℕ}
    {C : Fin c → V} (hc3 : 3 ≤ c) (hinj : Function.Injective C) (hCmem : ∀ i, C i ∈ S)
    (hCadj : ∀ i : Fin c, G.Adj (C i) (C ⟨(i.val + 1) % c, Nat.mod_lt _ (by omega)⟩))
    (hmax : ∀ L, c < L → ¬ HasCycleIn G S L)
    {x : V} (hxS : x ∈ S) (hxNC : ∀ i : Fin c, x ≠ C i)
    (r j : Fin c)
    (hxr : G.Adj x (C ⟨(r.val + 1) % c, Nat.mod_lt _ (by omega)⟩))
    (hxj2 : G.Adj x (C ⟨(j.val + 2) % c, Nat.mod_lt _ (by omega)⟩))
    (hdisj1 : 2 ≤ cycFwd c r j) (hdisj2 : cycFwd c r j + 2 < c)
    {P : List V} (hPsp : IsSimplePath G P) (hPmem : ∀ a ∈ P, a ∈ S) (hPlen : 3 ≤ P.length)
    (hPne : P ≠ []) (hPhd : P.head hPne = C r) (hPlast : P.getLast hPne = C j)
    (hPint : ∀ k : Fin P.length, 0 < k.val → k.val + 1 < P.length → ∀ t : Fin c, P[k] ≠ C t)
    (hxNP : x ∉ P) : False := by
  obtain ⟨hinj', hmem', hadj'⟩ := HasCycleIn.rotate (by omega) hinj hCmem hCadj r.val
  let C' : Fin c → V := fun i => C ⟨(i.val + r.val) % c, Nat.mod_lt _ (by omega)⟩
  let d := cycFwd c r j
  have hC'0 : C' ⟨0, by omega⟩ = C r := by
    dsimp only [C']; congr 1; exact Fin.ext (by dsimp only; rw [Nat.zero_add, Nat.mod_eq_of_lt r.isLt])
  have hC'1 : C' ⟨1, by omega⟩ = C ⟨(r.val + 1) % c, Nat.mod_lt _ (by omega)⟩ := by
    dsimp only [C']; congr 1; exact Fin.ext (by dsimp only; rw [Nat.add_comm])
  have hC'd : C' ⟨d, by omega⟩ = C j := by
    dsimp only [C', d]; congr 1; exact Fin.ext (by dsimp only; rw [Nat.add_comm]; exact cycFwd_step r j)
  have hC'd2 : C' ⟨d + 2, by omega⟩ = C ⟨(j.val + 2) % c, Nat.mod_lt _ (by omega)⟩ := by
    dsimp only [C', d]; congr 1; exact Fin.ext (by
      dsimp only
      rw [show cycFwd c r j + 2 + r.val = (r.val + cycFwd c r j) + 2 by omega,
        Nat.add_mod, cycFwd_step r j, Nat.add_mod_mod])
  have hne1d2 : C' ⟨1, by omega⟩ ≠ C' ⟨d + 2, by omega⟩ := fun h => by
    have hv := congrArg Fin.val (hinj' h); dsimp only at hv; omega
  have hxNC' : ∀ t : Fin c, x ≠ C' t := fun t => hxNC _
  let Q : List V := [C' ⟨1, by omega⟩, x, C' ⟨d + 2, by omega⟩]
  have hQsp : IsSimplePath G Q :=
    ⟨by simp only [Q, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
        exact ⟨⟨(hxNC' _).symm, hne1d2⟩, hxNC' _⟩,
      List.isChain_cons_cons.mpr ⟨(hC'1 ▸ hxr).symm,
        List.isChain_cons_cons.mpr ⟨hC'd2 ▸ hxj2, List.isChain_singleton _⟩⟩⟩
  have hQmem : ∀ a ∈ Q, a ∈ S := fun a ha => by
    simp only [Q, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl; exact hmem' _; exact hxS; exact hmem' _
  have hQint : ∀ k : Fin Q.length, 0 < k.val → k.val + 1 < Q.length → ∀ t : Fin c, Q[k] ≠ C' t := by
    rintro ⟨kv, hkv⟩ hk0 hkl t; dsimp only at hk0 hkl
    cases kv with
    | zero => omega
    | succ m =>
      cases m with
      | zero => exact hxNC' t
      | succ _ => simp [Q] at hkl; omega
  have hPQint : ∀ (k1 : Fin P.length) (k2 : Fin Q.length),
      0 < k1.val → k1.val + 1 < P.length → 0 < k2.val → k2.val + 1 < Q.length → P[k1] ≠ Q[k2] := by
    rintro k1 ⟨k2v, hk2v⟩ _ _ hk20 hk2l heq
    dsimp only at hk20 hk2l
    cases k2v with
    | zero => omega
    | succ m =>
      cases m with
      | zero =>
        change P[k1] = x at heq
        exact hxNP (heq ▸ List.getElem_mem k1.isLt)
      | succ _ => simp [Q] at hk2l; omega
  have hcyc := cycle_reconnect hinj' hmem' hadj' (i1 := 0) (j1 := 1) (i2 := d) (j2 := d + 2)
    (by omega) (by omega) (by omega) (by omega) hPsp hQsp hPmem hQmem (by omega) (by simp [Q])
    hPne (List.cons_ne_nil _ _) (hPhd.trans hC'0.symm) (hPlast.trans hC'd.symm) rfl rfl
    (fun k hk0 hkl t => hPint k hk0 hkl _) hQint hPQint
  have hQlen3 : Q.length = 3 := rfl
  rw [hQlen3] at hcyc
  exact hmax _ (by omega) hcyc

/-- Generic `(2, 2)` cycle reconnection helper for Section 1.5.4: deleting two disjoint 2-edge arcs
    `[p1, p1+2]` and `[p2, p2+2]` and reconnecting `p1..p2` by `P` (`≥ 3` edges off `C`,
    avoiding `x`) and `(p1+2)..(p2+2)` via `x` extends `C`, contradicting `hmax`. -/
private lemma s3_reconnect_2_2 {G : SimpleGraph V} {S : Finset V} {c : ℕ}
    {C : Fin c → V} (hc3 : 3 ≤ c) (hinj : Function.Injective C) (hCmem : ∀ i, C i ∈ S)
    (hCadj : ∀ i : Fin c, G.Adj (C i) (C ⟨(i.val + 1) % c, Nat.mod_lt _ (by omega)⟩))
    (hmax : ∀ L, c < L → ¬ HasCycleIn G S L)
    {x : V} (hxS : x ∈ S) (hxNC : ∀ i : Fin c, x ≠ C i)
    (p1 p2 : Fin c)
    (hxp1 : G.Adj x (C ⟨(p1.val + 2) % c, Nat.mod_lt _ (by omega)⟩))
    (hxp2 : G.Adj x (C ⟨(p2.val + 2) % c, Nat.mod_lt _ (by omega)⟩))
    (hdisj1 : 2 < cycFwd c p1 p2) (hdisj2 : cycFwd c p1 p2 + 2 < c)
    {P : List V} (hPsp : IsSimplePath G P) (hPmem : ∀ a ∈ P, a ∈ S) (hPlen : 4 ≤ P.length)
    (hPne : P ≠ []) (hPhd : P.head hPne = C p1) (hPlast : P.getLast hPne = C p2)
    (hPint : ∀ k : Fin P.length, 0 < k.val → k.val + 1 < P.length → ∀ t : Fin c, P[k] ≠ C t)
    (hxNP : x ∉ P) : False := by
  obtain ⟨hinj', hmem', hadj'⟩ := HasCycleIn.rotate (by omega) hinj hCmem hCadj p1.val
  let C' : Fin c → V := fun i => C ⟨(i.val + p1.val) % c, Nat.mod_lt _ (by omega)⟩
  let d := cycFwd c p1 p2
  have hC'0 : C' ⟨0, by omega⟩ = C p1 := by
    dsimp only [C']; congr 1; exact Fin.ext (by dsimp only; rw [Nat.zero_add, Nat.mod_eq_of_lt p1.isLt])
  have hC'2 : C' ⟨2, by omega⟩ = C ⟨(p1.val + 2) % c, Nat.mod_lt _ (by omega)⟩ := by
    dsimp only [C']; congr 1; exact Fin.ext (by dsimp only; rw [Nat.add_comm])
  have hC'd : C' ⟨d, by omega⟩ = C p2 := by
    dsimp only [C', d]; congr 1; exact Fin.ext (by dsimp only; rw [Nat.add_comm]; exact cycFwd_step p1 p2)
  have hC'd2 : C' ⟨d + 2, by omega⟩ = C ⟨(p2.val + 2) % c, Nat.mod_lt _ (by omega)⟩ := by
    dsimp only [C', d]; congr 1; exact Fin.ext (by
      dsimp only
      rw [show cycFwd c p1 p2 + 2 + p1.val = (p1.val + cycFwd c p1 p2) + 2 by omega,
        Nat.add_mod, cycFwd_step p1 p2, Nat.add_mod_mod])
  have hne2d2 : C' ⟨2, by omega⟩ ≠ C' ⟨d + 2, by omega⟩ := fun h => by
    have hv := congrArg Fin.val (hinj' h); dsimp only at hv; omega
  have hxNC' : ∀ t : Fin c, x ≠ C' t := fun t => hxNC _
  let Q : List V := [C' ⟨2, by omega⟩, x, C' ⟨d + 2, by omega⟩]
  have hQsp : IsSimplePath G Q :=
    ⟨by simp only [Q, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
        exact ⟨⟨(hxNC' _).symm, hne2d2⟩, hxNC' _⟩,
      List.isChain_cons_cons.mpr ⟨(hC'2 ▸ hxp1).symm,
        List.isChain_cons_cons.mpr ⟨hC'd2 ▸ hxp2, List.isChain_singleton _⟩⟩⟩
  have hQmem : ∀ a ∈ Q, a ∈ S := fun a ha => by
    simp only [Q, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl; exact hmem' _; exact hxS; exact hmem' _
  have hQint : ∀ k : Fin Q.length, 0 < k.val → k.val + 1 < Q.length → ∀ t : Fin c, Q[k] ≠ C' t := by
    rintro ⟨kv, hkv⟩ hk0 hkl t; dsimp only at hk0 hkl
    cases kv with
    | zero => omega
    | succ m =>
      cases m with
      | zero => exact hxNC' t
      | succ _ => simp [Q] at hkl; omega
  have hPQint : ∀ (k1 : Fin P.length) (k2 : Fin Q.length),
      0 < k1.val → k1.val + 1 < P.length → 0 < k2.val → k2.val + 1 < Q.length → P[k1] ≠ Q[k2] := by
    rintro k1 ⟨k2v, hk2v⟩ _ _ hk20 hk2l heq
    dsimp only at hk20 hk2l
    cases k2v with
    | zero => omega
    | succ m =>
      cases m with
      | zero =>
        change P[k1] = x at heq
        exact hxNP (heq ▸ List.getElem_mem k1.isLt)
      | succ _ => simp [Q] at hk2l; omega
  have hcyc := cycle_reconnect hinj' hmem' hadj' (i1 := 0) (j1 := 2) (i2 := d) (j2 := d + 2)
    (by omega) (by omega) (by omega) (by omega) hPsp hQsp hPmem hQmem (by omega) (by simp [Q])
    hPne (List.cons_ne_nil _ _) (hPhd.trans hC'0.symm) (hPlast.trans hC'd.symm) rfl rfl
    (fun k hk0 hkl t => hPint k hk0 hkl _) hQint hPQint
  have hQlen3 : Q.length = 3 := rfl
  rw [hQlen3] at hcyc
  exact hmax _ (by omega) hcyc


/-- Helper: edge + cross-edge count for a single component `J` of `S \ W` (`W` disjoint from `J`),
    when `J` is a singleton, edge, or star with sole leaf-port `w0 ∈ W`. -/
private lemma comp_edge_cross_bounds [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {W J : Finset V} (hdisj : Disjoint W J) :
    (J.card = 1 → edgeCountIn G J = 0 ∧ crossEdges G W J ≤ W.card) ∧
    (J.card = 2 → edgeCountIn G J ≤ 1 ∧ crossEdges G W J ≤ 2 * W.card) ∧
    (∀ ctr ∈ J, ∀ w0 ∈ W,
      (∀ u ∈ J.erase ctr, G.Adj ctr u) →
      (∀ u ∈ J.erase ctr, ∀ v ∈ J.erase ctr, ¬ G.Adj u v) →
      (∀ u ∈ J.erase ctr, ∀ w ∈ W, G.Adj u w ↔ w = w0) →
      edgeCountIn G J ≤ J.card - 1 ∧ crossEdges G W J ≤ W.card + (J.card - 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hJ1
    have he0 : edgeCountIn G J = 0 := by
      have := edgeCountIn_le_choose_two G J; rw [hJ1] at this; simp at this; omega
    have hc := crossEdges_le_mul G W J; rw [hJ1, mul_one] at hc
    exact ⟨he0, hc⟩
  · intro hJ2
    have he1 : edgeCountIn G J ≤ 1 := by
      have := edgeCountIn_le_choose_two G J; rw [hJ2] at this; simpa using this
    have hc := crossEdges_le_mul G W J; rw [hJ2] at hc
    exact ⟨he1, by omega⟩
  · intro ctr hctr w0 hw0 _ hleaf_indep hleaf_sole
    -- Every ordered edge `(u, v)` inside `J` has `u = ctr` or `v = ctr`!
    have he_star : edgeCountIn G J ≤ J.card - 1 := by
      have h2e := two_mul_edgeCountIn G J
      unfold orderedEdgesIn at h2e
      let E1 := (J.erase ctr).image (fun u => (ctr, u))
      let E2 := (J.erase ctr).image (fun u => (u, ctr))
      have hsub : (J ×ˢ J).filter (fun p => G.Adj p.1 p.2) ⊆ E1 ∪ E2 := by
        intro p hp
        obtain ⟨hp_prod, hadj⟩ := mem_filter.mp hp
        obtain ⟨huJ, hvJ⟩ := mem_product.mp hp_prod
        by_cases hu : p.1 = ctr
        · exact mem_union_left _ (mem_image.mpr ⟨p.2, mem_erase.mpr ⟨(hu ▸ hadj).ne.symm, hvJ⟩, Prod.ext hu.symm rfl⟩)
        · by_cases hv : p.2 = ctr
          · exact mem_union_right _ (mem_image.mpr ⟨p.1, mem_erase.mpr ⟨hu, huJ⟩, Prod.ext rfl hv.symm⟩)
          · exact (hleaf_indep p.1 (mem_erase.mpr ⟨hu, huJ⟩) p.2 (mem_erase.mpr ⟨hv, hvJ⟩) hadj).elim
      have hcard := (card_le_card hsub).trans (card_union_le E1 E2)
      have h1 : E1.card ≤ (J.erase ctr).card := card_image_le
      have h2 : E2.card ≤ (J.erase ctr).card := card_image_le
      rw [card_erase_of_mem hctr] at h1 h2
      omega
    -- Cross edges between `W` and `J`: at most `W.card` to `ctr`, and at most `1` (`w0`) to each `u ∈ J.erase ctr`!
    have hc_star : crossEdges G W J ≤ W.card + (J.card - 1) := by
      unfold crossEdges
      let C1 := W.image (fun w => (w, ctr))
      let C2 := (J.erase ctr).image (fun u => (w0, u))
      have hsub : (W ×ˢ J).filter (fun p => G.Adj p.1 p.2) ⊆ C1 ∪ C2 := by
        intro p hp
        obtain ⟨hp_prod, hadj⟩ := mem_filter.mp hp
        obtain ⟨hwW, huJ⟩ := mem_product.mp hp_prod
        by_cases hu : p.2 = ctr
        · exact mem_union_left _ (mem_image.mpr ⟨p.1, hwW, Prod.ext rfl hu.symm⟩)
        · have hw0_eq : p.1 = w0 := (hleaf_sole p.2 (mem_erase.mpr ⟨hu, huJ⟩) p.1 hwW).mp hadj.symm
          exact mem_union_right _ (mem_image.mpr ⟨p.2, mem_erase.mpr ⟨hu, huJ⟩, Prod.ext hw0_eq.symm rfl⟩)
      have hcard := (card_le_card hsub).trans (card_union_le C1 C2)
      have h1 : C1.card ≤ W.card := card_image_le
      have h2 : C2.card ≤ (J.erase ctr).card := card_image_le
      rw [card_erase_of_mem hctr] at h2
      have _ := hdisj
      omega
    exact ⟨he_star, hc_star⟩

/-- Helper: when every vertex of `J` only attaches to a subset `W2 ⊆ W` of ports, `crossEdges G W J = crossEdges G W2 J`. -/
private lemma crossEdges_eq_of_ports_subset [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {W W2 J : Finset V} (hsub : W2 ⊆ W)
    (honly : ∀ v ∈ J, ∀ w ∈ W, G.Adj v w → w ∈ W2) :
    crossEdges G W J = crossEdges G W2 J := by
  unfold crossEdges
  congr 1; ext p; simp only [mem_filter, mem_product]
  constructor
  · rintro ⟨⟨hwW, hvJ⟩, hadj⟩; exact ⟨⟨honly p.2 hvJ p.1 hwW hadj.symm, hvJ⟩, hadj⟩
  · rintro ⟨⟨hw2, hvJ⟩, hadj⟩; exact ⟨⟨hsub hw2, hvJ⟩, hadj⟩

/-- Normalize a pairwise nonconsecutive 5-set `Uidx ⊆ Fin c` (`c = 10 ∨ c = 11`) by cyclic rotation
    so that the 5 ports sit at indices `{0, 2, 4, 6, 8}` (with the unique possible 3-gap at
    `8 - 9 - 10 - 0` when `c = 11`). -/
private lemma five_ports_normalize {c : ℕ} (hc : c = 10 ∨ c = 11) {Uidx : Finset (Fin c)}
    (hcard : Uidx.card = 5) (hnc : ∀ i ∈ Uidx, ∀ j ∈ Uidx, i ≠ j → 2 ≤ cycDist c i j) :
    ∃ k : ℕ, ∀ i : Fin c,
      (⟨(i.val + k) % c, Nat.mod_lt _ (by omega)⟩ : Fin c) ∈ Uidx ↔
        i.val = 0 ∨ i.val = 2 ∨ i.val = 4 ∨ i.val = 6 ∨ i.val = 8 := by
  have hforced : ∀ V : Finset (Fin c), V.card = 5 →
      (∀ i ∈ V, ∀ j ∈ V, i ≠ j → 2 ≤ cycDist c i j) →
      (∀ i ∈ V, i.val ≤ 8) →
      ∀ i : Fin c, i ∈ V ↔ i.val = 0 ∨ i.val = 2 ∨ i.val = 4 ∨ i.val = 6 ∨ i.val = 8 := by
    intro V hVcard hVnc hVle
    have hconsec : ∀ a : ℕ, (ha : a + 1 < c) →
        ¬ (⟨a, by omega⟩ ∈ V ∧ ⟨a + 1, ha⟩ ∈ V) := by
      intro a ha ⟨h1, h2⟩
      have hne : (⟨a, by omega⟩ : Fin c) ≠ ⟨a + 1, ha⟩ := fun h => by
        have := congrArg Fin.val h; dsimp only at this; omega
      have hdist := hVnc _ h1 _ h2 hne
      have hfwd : cycFwd c ⟨a, by omega⟩ ⟨a + 1, ha⟩ = 1 := by
        rw [cycFwd_eq_sub_of_le (by dsimp only; omega)]; dsimp only; omega
      have hle := cycDist_le_cycFwd ⟨a, by omega⟩ ⟨a + 1, ha⟩
      omega
    let B0 : Finset (Fin c) := {⟨0, by omega⟩}
    let B1 : Finset (Fin c) := {⟨1, by omega⟩, ⟨2, by omega⟩}
    let B2 : Finset (Fin c) := {⟨3, by omega⟩, ⟨4, by omega⟩}
    let B3 : Finset (Fin c) := {⟨5, by omega⟩, ⟨6, by omega⟩}
    let B4 : Finset (Fin c) := {⟨7, by omega⟩, ⟨8, by omega⟩}
    have hle1_pair : ∀ a : ℕ, (ha : a + 1 < c) →
        (V ∩ ({⟨a, by omega⟩, ⟨a + 1, ha⟩} : Finset (Fin c))).card ≤ 1 := by
      intro a ha
      by_contra hgt
      obtain ⟨u, hu, v, hv, huv⟩ := one_lt_card.mp (by omega : 1 < (V ∩ ({⟨a, Nat.lt_of_succ_lt ha⟩, ⟨a + 1, ha⟩} : Finset (Fin c))).card)
      have huV := (mem_inter.mp hu).1; have huB := (mem_inter.mp hu).2
      have hvV := (mem_inter.mp hv).1; have hvB := (mem_inter.mp hv).2
      rcases mem_insert.mp huB with rfl | hu2 <;> rcases mem_insert.mp hvB with hv1 | hv2
      · exact huv hv1.symm
      · rw [mem_singleton.mp hv2] at hvV; exact hconsec a ha ⟨huV, hvV⟩
      · rw [mem_singleton.mp hu2] at huV; rw [hv1] at hvV; exact hconsec a ha ⟨hvV, huV⟩
      · exact huv ((mem_singleton.mp hu2).trans (mem_singleton.mp hv2).symm)
    have hc0 : (V ∩ B0).card ≤ 1 := (card_le_card inter_subset_right).trans (by simp [B0])
    have hc1 : (V ∩ B1).card ≤ 1 := hle1_pair 1 (by omega)
    have hc2 : (V ∩ B2).card ≤ 1 := hle1_pair 3 (by omega)
    have hc3 : (V ∩ B3).card ≤ 1 := hle1_pair 5 (by omega)
    have hc4 : (V ∩ B4).card ≤ 1 := hle1_pair 7 (by omega)
    have hcov : V ⊆ (V ∩ B0) ∪ ((V ∩ B1) ∪ ((V ∩ B2) ∪ ((V ∩ B3) ∪ (V ∩ B4)))) := by
      intro i hi
      have hle8 := hVle i hi
      have hi_cases : i = ⟨0, by omega⟩ ∨ i = ⟨1, by omega⟩ ∨ i = ⟨2, by omega⟩ ∨
          i = ⟨3, by omega⟩ ∨ i = ⟨4, by omega⟩ ∨ i = ⟨5, by omega⟩ ∨ i = ⟨6, by omega⟩ ∨
          i = ⟨7, by omega⟩ ∨ i = ⟨8, by omega⟩ := by
        rcases i with ⟨iv, hiv⟩; dsimp only at hle8
        interval_cases iv <;> simp
      rcases hi_cases with h | h | h | h | h | h | h | h | h
      · exact mem_union_left _ (mem_inter.mpr ⟨hi, h ▸ mem_singleton_self _⟩)
      · exact mem_union_right _ (mem_union_left _ (mem_inter.mpr ⟨hi, h ▸ mem_insert_self _ _⟩))
      · exact mem_union_right _ (mem_union_left _ (mem_inter.mpr ⟨hi, h ▸ mem_insert_of_mem (mem_singleton_self _)⟩))
      · exact mem_union_right _ (mem_union_right _ (mem_union_left _ (mem_inter.mpr ⟨hi, h ▸ mem_insert_self _ _⟩)))
      · exact mem_union_right _ (mem_union_right _ (mem_union_left _ (mem_inter.mpr ⟨hi, h ▸ mem_insert_of_mem (mem_singleton_self _)⟩)))
      · exact mem_union_right _ (mem_union_right _ (mem_union_right _ (mem_union_left _ (mem_inter.mpr ⟨hi, h ▸ mem_insert_self _ _⟩))))
      · exact mem_union_right _ (mem_union_right _ (mem_union_right _ (mem_union_left _ (mem_inter.mpr ⟨hi, h ▸ mem_insert_of_mem (mem_singleton_self _)⟩))))
      · exact mem_union_right _ (mem_union_right _ (mem_union_right _ (mem_union_right _ (mem_inter.mpr ⟨hi, h ▸ mem_insert_self _ _⟩))))
      · exact mem_union_right _ (mem_union_right _ (mem_union_right _ (mem_union_right _ (mem_inter.mpr ⟨hi, h ▸ mem_insert_of_mem (mem_singleton_self _)⟩))))
    have hsum : 5 ≤ (V ∩ B0).card + (V ∩ B1).card + (V ∩ B2).card + (V ∩ B3).card + (V ∩ B4).card := by
      have h1 := card_le_card hcov
      have h2 := card_union_le (V ∩ B0) ((V ∩ B1) ∪ ((V ∩ B2) ∪ ((V ∩ B3) ∪ (V ∩ B4))))
      have h3 := card_union_le (V ∩ B1) ((V ∩ B2) ∪ ((V ∩ B3) ∪ (V ∩ B4)))
      have h4 := card_union_le (V ∩ B2) ((V ∩ B3) ∪ (V ∩ B4))
      have h5 := card_union_le (V ∩ B3) (V ∩ B4)
      omega
    have h0_mem : (⟨0, by omega⟩ : Fin c) ∈ V := by
      obtain ⟨a, ha⟩ := card_pos.mp (by omega : 0 < (V ∩ B0).card)
      exact (mem_singleton.mp (mem_inter.mp ha).2) ▸ (mem_inter.mp ha).1
    have h2_mem : (⟨2, by omega⟩ : Fin c) ∈ V := by
      obtain ⟨a, ha⟩ := card_pos.mp (by omega : 0 < (V ∩ B1).card)
      rcases mem_insert.mp (mem_inter.mp ha).2 with h1 | h2
      · exact (hconsec 0 (by omega) ⟨h0_mem, h1 ▸ (mem_inter.mp ha).1⟩).elim
      · exact (mem_singleton.mp h2) ▸ (mem_inter.mp ha).1
    have h4_mem : (⟨4, by omega⟩ : Fin c) ∈ V := by
      obtain ⟨a, ha⟩ := card_pos.mp (by omega : 0 < (V ∩ B2).card)
      rcases mem_insert.mp (mem_inter.mp ha).2 with h1 | h2
      · exact (hconsec 2 (by omega) ⟨h2_mem, h1 ▸ (mem_inter.mp ha).1⟩).elim
      · exact (mem_singleton.mp h2) ▸ (mem_inter.mp ha).1
    have h6_mem : (⟨6, by omega⟩ : Fin c) ∈ V := by
      obtain ⟨a, ha⟩ := card_pos.mp (by omega : 0 < (V ∩ B3).card)
      rcases mem_insert.mp (mem_inter.mp ha).2 with h1 | h2
      · exact (hconsec 4 (by omega) ⟨h4_mem, h1 ▸ (mem_inter.mp ha).1⟩).elim
      · exact (mem_singleton.mp h2) ▸ (mem_inter.mp ha).1
    have h8_mem : (⟨8, by omega⟩ : Fin c) ∈ V := by
      obtain ⟨a, ha⟩ := card_pos.mp (by omega : 0 < (V ∩ B4).card)
      rcases mem_insert.mp (mem_inter.mp ha).2 with h1 | h2
      · exact (hconsec 6 (by omega) ⟨h6_mem, h1 ▸ (mem_inter.mp ha).1⟩).elim
      · exact (mem_singleton.mp h2) ▸ (mem_inter.mp ha).1
    let Target : Finset (Fin c) := {⟨0, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩}
    have hTsub : Target ⊆ V := fun i hi => by
      simp only [Target, mem_insert, mem_singleton] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl <;> assumption
    have hTcard : Target.card = 5 := by
      simp only [Target]
      rw [card_insert_of_notMem (by simp [Fin.ext_iff]),
        card_insert_of_notMem (by simp [Fin.ext_iff]),
        card_insert_of_notMem (by simp [Fin.ext_iff]),
        card_pair (by simp [Fin.ext_iff])]
    have hEqV : V = Target := (eq_of_subset_of_card_le hTsub (by omega)).symm
    intro i; rw [hEqV]; simp [Target, Fin.ext_iff]
  have hrot_props : ∀ k : ℕ,
      let V : Finset (Fin c) := univ.filter fun i => (⟨(i.val + k) % c, Nat.mod_lt _ (by omega)⟩ : Fin c) ∈ Uidx
      V.card = 5 ∧ ∀ i ∈ V, ∀ j ∈ V, i ≠ j → 2 ≤ cycDist c i j := by
    intro k V
    let rot : Fin c → Fin c := fun i => ⟨(i.val + k) % c, Nat.mod_lt _ (by omega)⟩
    have hrot_inj : Function.Injective rot := by
      intro i j heq
      have hval := congrArg Fin.val heq; dsimp only [rot] at hval
      have h1 : (i.val + k + (c - k % c)) % c = (j.val + k + (c - k % c)) % c := by
        rw [Nat.add_mod, hval, ← Nat.add_mod]
      have hk_lt : k % c < c := Nat.mod_lt k (by omega)
      have h2 : ∀ a : ℕ, (a + k + (c - k % c)) % c = a % c := fun a => by
        have hq : k = c * (k / c) + k % c := (Nat.div_add_mod k c).symm
        have heq' : a + k + (c - k % c) = a + c * (k / c + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
        rw [heq', Nat.add_mul_mod_self_left]
      rw [h2, h2, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] at h1
      exact Fin.ext h1
    have hVimg : V.image rot = Uidx := by
      ext y
      simp only [mem_image, mem_filter, mem_univ, true_and, V, rot]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact hi
      · intro hy
        refine ⟨⟨(y.val + (c - k % c)) % c, Nat.mod_lt _ (by omega)⟩, ?_, ?_⟩
        · have hk_lt : k % c < c := Nat.mod_lt k (by omega)
          have hq : k = c * (k / c) + k % c := (Nat.div_add_mod k c).symm
          have hval : ((y.val + (c - k % c)) % c + k) % c = y.val := by
            rw [Nat.mod_add_mod, show y.val + (c - k % c) + k = y.val + c * (k / c + 1) by rw [Nat.mul_add, Nat.mul_one]; omega,
              Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt y.isLt]
          convert hy using 1; exact Fin.ext hval
        · apply Fin.ext; dsimp only
          have hk_lt : k % c < c := Nat.mod_lt k (by omega)
          have hq : k = c * (k / c) + k % c := (Nat.div_add_mod k c).symm
          rw [Nat.mod_add_mod, show y.val + (c - k % c) + k = y.val + c * (k / c + 1) by rw [Nat.mul_add, Nat.mul_one]; omega,
            Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt y.isLt]
    have hVcard : V.card = 5 := by rw [← card_image_of_injective V hrot_inj, hVimg, hcard]
    refine ⟨hVcard, ?_⟩
    intro i hi j hj hij
    have hfwd_rot : ∀ a b : Fin c, cycFwd c (rot a) (rot b) = cycFwd c a b := by
      intro a b
      have hstep : ((rot a).val + cycFwd c a b) % c = (rot b).val := by
        dsimp only [rot]
        rw [Nat.mod_add_mod, show a.val + k + cycFwd c a b = (a.val + cycFwd c a b) + k by omega,
          Nat.add_mod, cycFwd_step a b, Nat.add_mod_mod]
      have hlt : cycFwd c a b < c := by
        by_cases hab : a = b
        · subst hab; rw [cycFwd_self]; omega
        · exact (cycFwd_pos_and_lt hab).2
      have ha_lt := (rot a).isLt; have hb_lt := (rot b).isLt
      by_cases h1 : (rot a).val + cycFwd c a b < c
      · rw [Nat.mod_eq_of_lt h1] at hstep
        rw [cycFwd_eq_sub_of_le (by omega)]; omega
      · have hmod : ((rot a).val + cycFwd c a b) % c = (rot a).val + cycFwd c a b - c := by
          conv_lhs => rw [show (rot a).val + cycFwd c a b = ((rot a).val + cycFwd c a b - c) + c by omega]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hmod] at hstep
        rw [cycFwd_eq_of_gt (by omega)]; omega
    have hdist_eq : cycDist c (rot i) (rot j) = cycDist c i j := by
      unfold cycDist; rw [hfwd_rot, hfwd_rot]
    rw [← hdist_eq]
    exact hnc (rot i) (mem_filter.mp hi).2 (rot j) (mem_filter.mp hj).2 (fun h => hij (hrot_inj h))
  rcases hc with rfl | rfl
  · have hpos : 0 < (univ \ Uidx).card := by
      have h1 := card_sdiff_add_card_eq_card (subset_univ Uidx)
      rw [card_univ, Fintype.card_fin] at h1; omega
    obtain ⟨s, hs⟩ := card_pos.mp hpos
    have hsN : s ∉ Uidx := (mem_sdiff.mp hs).2
    refine ⟨s.val + 1, ?_⟩
    let V : Finset (Fin 10) := univ.filter fun i => (⟨(i.val + (s.val + 1)) % 10, Nat.mod_lt _ (by omega)⟩ : Fin 10) ∈ Uidx
    obtain ⟨hVc, hVnc⟩ := hrot_props (s.val + 1)
    have hVle : ∀ i ∈ V, i.val ≤ 8 := by
      intro i hi
      by_contra hgt
      have hi9 : i.val = 9 := by have := i.isLt; omega
      have hmem := (mem_filter.mp hi).2
      have heq : (⟨(i.val + (s.val + 1)) % 10, Nat.mod_lt _ (by omega)⟩ : Fin 10) = s := by
        apply Fin.ext; dsimp only; rw [hi9, show 9 + (s.val + 1) = s.val + 10 by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt s.isLt]
      exact hsN (heq ▸ hmem)
    intro i; simpa [V] using hforced V hVc hVnc hVle i
  · let succ11 : Fin 11 → Fin 11 := fun i => ⟨(i.val + 1) % 11, Nat.mod_lt _ (by omega)⟩
    have hsucc_inj : Function.Injective succ11 := by
      intro i j heq; have hv := congrArg Fin.val heq; dsimp only [succ11] at hv
      have hi := i.isLt; have hj := j.isLt
      by_cases h1 : i.val + 1 < 11 <;> by_cases h2 : j.val + 1 < 11
      · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hv; exact Fin.ext (by omega)
      · rw [Nat.mod_eq_of_lt h1, show j.val + 1 = 11 by omega, Nat.mod_self] at hv; omega
      · rw [show i.val + 1 = 11 by omega, Nat.mod_self, Nat.mod_eq_of_lt h2] at hv; omega
      · exact Fin.ext (by omega)
    have hdisj : Disjoint Uidx (Uidx.image succ11) := by
      rw [Finset.disjoint_left]; intro a ha1 ha2
      obtain ⟨b, hb, rfl⟩ := mem_image.mp ha2
      have hne : b ≠ succ11 b := fun h => by
        have hv := congrArg Fin.val h; dsimp only [succ11] at hv; have := b.isLt
        by_cases h1 : b.val + 1 < 11
        · rw [Nat.mod_eq_of_lt h1] at hv; omega
        · rw [show b.val + 1 = 11 by omega, Nat.mod_self] at hv; omega
      have hfwd : cycFwd 11 b (succ11 b) = 1 := by
        have hb' := b.isLt; dsimp only [succ11]
        by_cases h1 : b.val + 1 < 11
        · rw [cycFwd_eq_sub_of_le (by dsimp only; rw [Nat.mod_eq_of_lt h1]; omega)]
          dsimp only; rw [Nat.mod_eq_of_lt h1]; omega
        · rw [cycFwd_eq_of_gt (by dsimp only; rw [show b.val + 1 = 11 by omega, Nat.mod_self]; omega)]
          dsimp only; rw [show b.val + 1 = 11 by omega, Nat.mod_self]; omega
      have := hnc b hb (succ11 b) ha1 hne; have := cycDist_le_cycFwd b (succ11 b); omega
    have hpos : 0 < (univ \ (Uidx ∪ Uidx.image succ11)).card := by
      have h1 := card_sdiff_add_card_eq_card (subset_univ (Uidx ∪ Uidx.image succ11))
      rw [card_univ, Fintype.card_fin, card_union_of_disjoint hdisj, card_image_of_injective _ hsucc_inj] at h1
      omega
    obtain ⟨s, hs⟩ := card_pos.mp hpos
    have hsN1 : s ∉ Uidx := fun h => (mem_sdiff.mp hs).2 (mem_union_left _ h)
    have hsN2 : s ∉ Uidx.image succ11 := fun h => (mem_sdiff.mp hs).2 (mem_union_right _ h)
    refine ⟨s.val + 1, ?_⟩
    let V : Finset (Fin 11) := univ.filter fun i => (⟨(i.val + (s.val + 1)) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) ∈ Uidx
    obtain ⟨hVc, hVnc⟩ := hrot_props (s.val + 1)
    have hVle : ∀ i ∈ V, i.val ≤ 8 := by
      intro i hi
      by_contra hgt
      have hi910 : i.val = 9 ∨ i.val = 10 := by have := i.isLt; omega
      have hmem := (mem_filter.mp hi).2
      rcases hi910 with hi9 | hi10
      · have hs_img : succ11 ⟨(i.val + (s.val + 1)) % 11, Nat.mod_lt _ (by omega)⟩ = s := by
          apply Fin.ext; dsimp only [succ11]
          rw [Nat.mod_add_mod, hi9, show 9 + (s.val + 1) + 1 = s.val + 11 by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt s.isLt]
        exact hsN2 (hs_img ▸ mem_image_of_mem succ11 hmem)
      · have heq : (⟨(i.val + (s.val + 1)) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) = s := by
          apply Fin.ext; dsimp only
          rw [hi10, show 10 + (s.val + 1) = s.val + 11 by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt s.isLt]
        exact hsN1 (heq ▸ hmem)
    intro i; simpa [V] using hforced V hVc hVnc hVle i

/-- Standalone Part (4) of normalized Section 1.5.4 prohibitions: any off-`C` path (`4 ≤ len`)
    between distinct ports `C p1, C p2` avoiding `x` forces `c = 11`, `len = 4`, and
    `{p1, p2} = {8, 0}`. -/
private lemma s3_normalized_h4 {G : SimpleGraph V} {S : Finset V}
    {c : ℕ} {C : Fin c → V} (hc : c = 10 ∨ c = 11)
    (hinj : Function.Injective C) (hCmem : ∀ i, C i ∈ S)
    (hCadj : ∀ i : Fin c, G.Adj (C i) (C ⟨(i.val + 1) % c, Nat.mod_lt _ (by omega)⟩))
    (hmax : ∀ L, c < L → ¬ HasCycleIn G S L)
    {x : V} (hxS : x ∈ S) (hxNC : ∀ i : Fin c, x ≠ C i)
    (hx_ports : ∀ i : Fin c, G.Adj x (C i) ↔ i.val = 0 ∨ i.val = 2 ∨ i.val = 4 ∨ i.val = 6 ∨ i.val = 8)
    (p1 p2 : Fin c)
    (hp1 : p1.val = 0 ∨ p1.val = 2 ∨ p1.val = 4 ∨ p1.val = 6 ∨ p1.val = 8)
    (hp2 : p2.val = 0 ∨ p2.val = 2 ∨ p2.val = 4 ∨ p2.val = 6 ∨ p2.val = 8)
    (hp12 : p1 ≠ p2)
    (P : List V) (hPsp : IsSimplePath G P) (hPmem : ∀ a ∈ P, a ∈ S) (hPlen : 4 ≤ P.length)
    (hPne : P ≠ []) (hPhd : P.head hPne = C p1) (hPlast : P.getLast hPne = C p2)
    (hPint : ∀ k : Fin P.length, 0 < k.val → k.val + 1 < P.length → ∀ q : Fin c, P[k] ≠ C q)
    (hPx : ∀ k : Fin P.length, 0 < k.val → k.val + 1 < P.length → P[k] ≠ x) :
    c = 11 ∧ P.length = 4 ∧ ((p1.val = 8 ∧ p2.val = 0) ∨ (p1.val = 0 ∧ p2.val = 8)) := by
  have hc3 : 3 ≤ c := by omega
  have hxNP : x ∉ P := by
    intro hxP
    obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hxP
    by_cases hk0 : k = 0
    · exact hxNC p1 (hget.symm.trans ((show P[k]'hk = P.head hPne by rw [List.head_eq_getElem]; congr 1).trans hPhd))
    · by_cases hkl : k + 1 = P.length
      · exact hxNC p2 (hget.symm.trans ((show P[k]'hk = P.getLast hPne by rw [List.getLast_eq_getElem]; congr 1; omega).trans hPlast))
      · exact hPx ⟨k, hk⟩ (by dsimp only; omega) (by dsimp only; omega) hget
  have hear := ear_length_le_cycDist hc3 hinj hCmem hCadj hmax hp12 hPsp hPmem (by omega) hPne hPhd hPlast hPint
  by_cases h80 : c = 11 ∧ ((p1.val = 8 ∧ p2.val = 0) ∨ (p1.val = 0 ∧ p2.val = 8))
  · refine ⟨h80.1, ?_, h80.2⟩
    have hd3 : cycDist c p1 p2 ≤ 3 := by
      rcases h80.2 with ⟨h8, h0⟩ | ⟨h0, h8⟩
      · have hf : cycFwd c p1 p2 = 3 := by rw [cycFwd_eq_of_gt (by omega)]; omega
        exact (cycDist_le_cycFwd p1 p2).trans (le_of_eq hf)
      · have hf : cycFwd c p2 p1 = 3 := by rw [cycFwd_eq_of_gt (by omega)]; omega
        exact (min_le_right _ _).trans (le_of_eq hf)
    omega
  · exfalso
    have hdist3 : 3 ≤ cycDist c p1 p2 := by omega
    have hcheck_dist2 : ∀ a b : Fin c, (a.val + 2) % c = b.val → cycDist c a b ≤ 2 := by
      intro a b hab
      have ha := a.isLt
      have hf : cycFwd c a b = 2 := by
        by_cases h1 : a.val + 2 < c
        · rw [Nat.mod_eq_of_lt h1] at hab; rw [cycFwd_eq_sub_of_le (by omega)]; omega
        · have : (a.val + 2) % c = a.val + 2 - c := by
            conv_lhs => rw [show a.val + 2 = (a.val + 2 - c) + c by omega]
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [this] at hab; rw [cycFwd_eq_of_gt (by omega)]; omega
      exact (cycDist_le_cycFwd a b).trans (le_of_eq hf)
    have hne_val : p1.val ≠ p2.val := fun h => hp12 (Fin.ext h)
    have h12_ne2 : (p1.val + 2) % c ≠ p2.val := fun h => by have := hcheck_dist2 p1 p2 h; omega
    have h21_ne2 : (p2.val + 2) % c ≠ p1.val := fun h => by
      have := hcheck_dist2 p2 p1 h; rw [cycDist_symm] at this; omega
    have hnonconsec :
        ((p1.val = 0 ∧ p2.val = 4) ∨ (p1.val = 4 ∧ p2.val = 0)) ∨
        ((p1.val = 0 ∧ p2.val = 6) ∨ (p1.val = 6 ∧ p2.val = 0)) ∨
        ((p1.val = 2 ∧ p2.val = 6) ∨ (p1.val = 6 ∧ p2.val = 2)) ∨
        ((p1.val = 2 ∧ p2.val = 8) ∨ (p1.val = 8 ∧ p2.val = 2)) ∨
        ((p1.val = 4 ∧ p2.val = 8) ∨ (p1.val = 8 ∧ p2.val = 4)) := by
      have haux : ∀ a b : ℕ, (a = 0 ∨ a = 2 ∨ a = 4 ∨ a = 6 ∨ a = 8) →
          (b = 0 ∨ b = 2 ∨ b = 4 ∨ b = 6 ∨ b = 8) → a ≠ b →
          (a + 2) % c ≠ b → (b + 2) % c ≠ a →
          ¬ (c = 11 ∧ ((a = 8 ∧ b = 0) ∨ (a = 0 ∧ b = 8))) →
          ((a = 0 ∧ b = 4) ∨ (a = 4 ∧ b = 0)) ∨
          ((a = 0 ∧ b = 6) ∨ (a = 6 ∧ b = 0)) ∨
          ((a = 2 ∧ b = 6) ∨ (a = 6 ∧ b = 2)) ∨
          ((a = 2 ∧ b = 8) ∨ (a = 8 ∧ b = 2)) ∨
          ((a = 4 ∧ b = 8) ∨ (a = 8 ∧ b = 4)) := by
        intro a b ha hb hne h12 h21 hnot80
        rcases hc with rfl | rfl <;>
          (rcases ha with rfl | rfl | rfl | rfl | rfl <;>
           rcases hb with rfl | rfl | rfl | rfl | rfl <;>
           (revert hne h12 h21 hnot80; decide))
      exact haux p1.val p2.val hp1 hp2 hne_val h12_ne2 h21_ne2 h80
    have hreconn_pair : ∀ (a b : Fin c) (C' : Fin c → V), Function.Injective C' → (∀ i, C' i ∈ S) →
        (∀ i : Fin c, G.Adj (C' i) (C' ⟨(i.val + 1) % c, Nat.mod_lt _ (by omega)⟩)) →
        (∀ i : Fin c, x ≠ C' i) →
        G.Adj x (C' ⟨(a.val + 2) % c, Nat.mod_lt _ (by omega)⟩) →
        G.Adj x (C' ⟨(b.val + 2) % c, Nat.mod_lt _ (by omega)⟩) →
        2 < cycFwd c a b → cycFwd c a b + 2 < c →
        ((P.head hPne = C' a ∧ P.getLast hPne = C' b) ∨ (P.head hPne = C' b ∧ P.getLast hPne = C' a)) →
        (∀ k : Fin P.length, 0 < k.val → k.val + 1 < P.length → ∀ q : Fin c, P[k] ≠ C' q) → False := by
      intro a b C' hinj' hmem' hadj' hxNC' hxa hxb h1 h2 hends hPint'
      rcases hends with ⟨hh, hl⟩ | ⟨hh, hl⟩
      · exact s3_reconnect_2_2 hc3 hinj' hmem' hadj' hmax hxS hxNC' a b hxa hxb h1 h2
          hPsp hPmem hPlen hPne hh hl hPint' hxNP
      · have hRne : P.reverse ≠ [] := List.reverse_ne_nil_iff.mpr hPne
        have hRint : ∀ k : Fin P.reverse.length, 0 < k.val → k.val + 1 < P.reverse.length →
            ∀ q : Fin c, P.reverse[k] ≠ C' q := by
          intro k hk0 hkl q
          have hk_lt : k.val < P.length := by simpa using k.isLt
          have hkl' : k.val + 1 < P.length := by simpa using hkl
          change P.reverse[k.val]'k.isLt ≠ C' q; rw [List.getElem_reverse]
          exact hPint' ⟨P.length - 1 - k.val, by omega⟩ (by dsimp only; omega) (by dsimp only; omega) q
        exact s3_reconnect_2_2 hc3 hinj' hmem' hadj' hmax hxS hxNC' a b hxa hxb h1 h2
          hPsp.reverse (fun z hz => hPmem z (List.mem_reverse.mp hz)) (by simp; omega)
          hRne (by rw [List.head_reverse, hl]) (by rw [List.getLast_reverse, hh]) hRint
          (fun h => hxNP (List.mem_reverse.mp h))
    have hpair_ends : ∀ (a b : Fin c), ((p1.val = a.val ∧ p2.val = b.val) ∨ (p1.val = b.val ∧ p2.val = a.val)) →
        (P.head hPne = C a ∧ P.getLast hPne = C b) ∨ (P.head hPne = C b ∧ P.getLast hPne = C a) := by
      intro a b hor
      rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨(Fin.ext h1 : p1 = a) ▸ hPhd, (Fin.ext h2 : p2 = b) ▸ hPlast⟩
      · exact Or.inr ⟨(Fin.ext h1 : p1 = b) ▸ hPhd, (Fin.ext h2 : p2 = a) ▸ hPlast⟩
    rcases hnonconsec with h04 | h06 | h26 | h28 | h48
    · have hf : cycFwd c ⟨0, by omega⟩ ⟨4, by omega⟩ = 4 := by rw [cycFwd_eq_sub_of_le (by dsimp only; omega)]; dsimp only
      exact hreconn_pair ⟨0, by omega⟩ ⟨4, by omega⟩ C hinj hCmem hCadj hxNC
        ((hx_ports _).mpr (by dsimp only; rw [Nat.mod_eq_of_lt (by omega)]; exact Or.inr (Or.inl rfl)))
        ((hx_ports _).mpr (by dsimp only; rw [Nat.mod_eq_of_lt (by omega)]; exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
        (by omega) (by omega) (hpair_ends ⟨0, by omega⟩ ⟨4, by omega⟩ h04) hPint
    · have hf : cycFwd c ⟨0, by omega⟩ ⟨6, by omega⟩ = 6 := by rw [cycFwd_eq_sub_of_le (by dsimp only; omega)]; dsimp only
      exact hreconn_pair ⟨0, by omega⟩ ⟨6, by omega⟩ C hinj hCmem hCadj hxNC
        ((hx_ports _).mpr (by dsimp only; rw [Nat.mod_eq_of_lt (by omega)]; exact Or.inr (Or.inl rfl)))
        ((hx_ports _).mpr (by dsimp only; rw [Nat.mod_eq_of_lt (by omega)]; exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
        (by omega) (by omega) (hpair_ends ⟨0, by omega⟩ ⟨6, by omega⟩ h06) hPint
    · have hf : cycFwd c ⟨2, by omega⟩ ⟨6, by omega⟩ = 4 := by rw [cycFwd_eq_sub_of_le (by dsimp only; omega)]; dsimp only
      exact hreconn_pair ⟨2, by omega⟩ ⟨6, by omega⟩ C hinj hCmem hCadj hxNC
        ((hx_ports _).mpr (by dsimp only; rw [Nat.mod_eq_of_lt (by omega)]; exact Or.inr (Or.inr (Or.inl rfl))))
        ((hx_ports _).mpr (by dsimp only; rw [Nat.mod_eq_of_lt (by omega)]; exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
        (by omega) (by omega) (hpair_ends ⟨2, by omega⟩ ⟨6, by omega⟩ h26) hPint
    · rcases hc with rfl | rfl
      · have hf : cycFwd 10 ⟨2, by omega⟩ ⟨8, by omega⟩ = 6 := by rw [cycFwd_eq_sub_of_le (by dsimp only; omega)]; dsimp only
        exact hreconn_pair ⟨2, by omega⟩ ⟨8, by omega⟩ C hinj hCmem hCadj hxNC
          ((hx_ports _).mpr (by dsimp only; right; right; left; rfl))
          ((hx_ports _).mpr (by dsimp only; left; rfl))
          (by omega) (by omega) (hpair_ends ⟨2, by omega⟩ ⟨8, by omega⟩ h28) hPint
      · obtain ⟨hinj', hmem', hadj'⟩ := HasCycleIn.reverse (by omega) hinj hCmem hCadj
        let C' : Fin 11 → V := fun i => C ⟨(11 - i.val) % 11, Nat.mod_lt _ (by omega)⟩
        have hf : cycFwd 11 ⟨3, by omega⟩ ⟨9, by omega⟩ = 6 := by rw [cycFwd_eq_sub_of_le (by dsimp only; omega)]; dsimp only
        have hends' : (P.head hPne = C' ⟨3, by omega⟩ ∧ P.getLast hPne = C' ⟨9, by omega⟩) ∨
            (P.head hPne = C' ⟨9, by omega⟩ ∧ P.getLast hPne = C' ⟨3, by omega⟩) := by
          rcases h28 with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inr ⟨hPhd.trans (by dsimp only [C']; congr 1; exact Fin.ext h1),
              hPlast.trans (by dsimp only [C']; congr 1; exact Fin.ext h2)⟩
          · exact Or.inl ⟨hPhd.trans (by dsimp only [C']; congr 1; exact Fin.ext h1),
              hPlast.trans (by dsimp only [C']; congr 1; exact Fin.ext h2)⟩
        exact hreconn_pair ⟨3, by omega⟩ ⟨9, by omega⟩ C' hinj' hmem' hadj' (fun i => hxNC _)
          ((hx_ports _).mpr (by dsimp only; right; right; right; left; rfl))
          ((hx_ports _).mpr (by dsimp only; left; rfl))
          (by omega) (by omega) hends' (fun k hk0 hkl q => hPint k hk0 hkl _)
    · rcases hc with rfl | rfl
      · have hf : cycFwd 10 ⟨4, by omega⟩ ⟨8, by omega⟩ = 4 := by rw [cycFwd_eq_sub_of_le (by dsimp only; omega)]; dsimp only
        exact hreconn_pair ⟨4, by omega⟩ ⟨8, by omega⟩ C hinj hCmem hCadj hxNC
          ((hx_ports _).mpr (by dsimp only; right; right; right; left; rfl))
          ((hx_ports _).mpr (by dsimp only; left; rfl))
          (by omega) (by omega) (hpair_ends ⟨4, by omega⟩ ⟨8, by omega⟩ h48) hPint
      · obtain ⟨hinj', hmem', hadj'⟩ := HasCycleIn.reverse (by omega) hinj hCmem hCadj
        let C' : Fin 11 → V := fun i => C ⟨(11 - i.val) % 11, Nat.mod_lt _ (by omega)⟩
        have hf : cycFwd 11 ⟨3, by omega⟩ ⟨7, by omega⟩ = 4 := by rw [cycFwd_eq_sub_of_le (by dsimp only; omega)]; dsimp only
        have hends' : (P.head hPne = C' ⟨3, by omega⟩ ∧ P.getLast hPne = C' ⟨7, by omega⟩) ∨
            (P.head hPne = C' ⟨7, by omega⟩ ∧ P.getLast hPne = C' ⟨3, by omega⟩) := by
          rcases h48 with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inr ⟨hPhd.trans (by dsimp only [C']; congr 1; exact Fin.ext h1),
              hPlast.trans (by dsimp only [C']; congr 1; exact Fin.ext h2)⟩
          · exact Or.inl ⟨hPhd.trans (by dsimp only [C']; congr 1; exact Fin.ext h1),
              hPlast.trans (by dsimp only [C']; congr 1; exact Fin.ext h2)⟩
        exact hreconn_pair ⟨3, by omega⟩ ⟨7, by omega⟩ C' hinj' hmem' hadj' (fun i => hxNC _)
          ((hx_ports _).mpr (by dsimp only; right; right; right; left; rfl))
          ((hx_ports _).mpr (by dsimp only; right; left; rfl))
          (by omega) (by omega) hends' (fun k hk0 hkl q => hPint k hk0 hkl _)

/-- Core normalized Section 1.5.4 geometric prohibitions on a longest cycle `C` (`c = 10 ∨ c = 11`)
    whose exterior vertex `x` sees `{C 0, C 2, C 4, C 6, C 8}`:
    (1) `x` is isolated in `S \ U`,
    (2) no off-`C` path links distinct gap interiors (or `{C 9, C 10}` with nonempty interior),
    (3) any off-`C` path (`3 ≤ len`) from a gap interior `C r` to a port `C j` forces
        `c = 11 ∧ len = 3 ∧ ((r = 9 ∧ j = 0) ∨ (r = 10 ∧ j = 8))`,
    (4) any off-`C` path (`4 ≤ len`) between distinct ports `C p1, C p2` avoiding `x` forces
        `c = 11 ∧ len = 4 ∧ ((p1 = 8 ∧ p2 = 0) ∨ (p1 = 0 ∧ p2 = 8))`. -/
private lemma s3_normalized_prohibitions [DecidableEq V] {G : SimpleGraph V} {S : Finset V}
    {c : ℕ} {C : Fin c → V} (h2c : IsTwoConnectedOn G S) (hc : c = 10 ∨ c = 11)
    (hinj : Function.Injective C) (hCmem : ∀ i, C i ∈ S)
    (hCadj : ∀ i : Fin c, G.Adj (C i) (C ⟨(i.val + 1) % c, Nat.mod_lt _ (by omega)⟩))
    (hmax : ∀ L, c < L → ¬ HasCycleIn G S L)
    {x : V} (hxS : x ∈ S) (hxNC : ∀ i : Fin c, x ≠ C i)
    (hx_ports : ∀ i : Fin c, G.Adj x (C i) ↔ i.val = 0 ∨ i.val = 2 ∨ i.val = 4 ∨ i.val = 6 ∨ i.val = 8) :
    let U : Finset V := {C ⟨0, by omega⟩, C ⟨2, by omega⟩, C ⟨4, by omega⟩, C ⟨6, by omega⟩, C ⟨8, by omega⟩}
    let isP : Fin c → Prop := fun i => i.val = 0 ∨ i.val = 2 ∨ i.val = 4 ∨ i.val = 6 ∨ i.val = 8
    (∀ y ∈ S \ U, ¬ G.Adj x y) ∧
    (∀ r t : Fin c, ¬ isP r → ¬ isP t → r ≠ t →
      ∀ P : List V, IsSimplePath G P → (∀ a ∈ P, a ∈ S) → 2 ≤ P.length →
      ∀ hPne : P ≠ [], P.head hPne = C r → P.getLast hPne = C t →
      (∀ k : Fin P.length, 0 < k.val → k.val + 1 < P.length → ∀ q : Fin c, P[k] ≠ C q) →
      P.length = 2 ∧ ((r.val = 9 ∧ t.val = 10) ∨ (r.val = 10 ∧ t.val = 9))) ∧
    (∀ r j : Fin c, ¬ isP r → isP j →
      ∀ P : List V, IsSimplePath G P → (∀ a ∈ P, a ∈ S) → 3 ≤ P.length →
      ∀ hPne : P ≠ [], P.head hPne = C r → P.getLast hPne = C j →
      (∀ k : Fin P.length, 0 < k.val → k.val + 1 < P.length → ∀ q : Fin c, P[k] ≠ C q) →
      c = 11 ∧ P.length = 3 ∧ ((r.val = 9 ∧ j.val = 0) ∨ (r.val = 10 ∧ j.val = 8))) ∧
    (∀ p1 p2 : Fin c, isP p1 → isP p2 → p1 ≠ p2 →
      ∀ P : List V, IsSimplePath G P → (∀ a ∈ P, a ∈ S) → 4 ≤ P.length →
      ∀ hPne : P ≠ [], P.head hPne = C p1 → P.getLast hPne = C p2 →
      (∀ k : Fin P.length, 0 < k.val → k.val + 1 < P.length → ∀ q : Fin c, P[k] ≠ C q) →
      (∀ k : Fin P.length, 0 < k.val → k.val + 1 < P.length → P[k] ≠ x) →
      c = 11 ∧ P.length = 4 ∧ ((p1.val = 8 ∧ p2.val = 0) ∨ (p1.val = 0 ∧ p2.val = 8))) := by
  intro U isP
  have hc3 : 3 ≤ c := by omega
  let Cset := Finset.univ.image C
  have hnotP_ne : ∀ r : Fin c, ¬ isP r → r.val ≠ 0 ∧ r.val ≠ 2 ∧ r.val ≠ 4 ∧ r.val ≠ 6 ∧ r.val ≠ 8 :=
    fun r hnr => ⟨fun h => hnr (Or.inl h), fun h => hnr (Or.inr (Or.inl h)),
      fun h => hnr (Or.inr (Or.inr (Or.inl h))), fun h => hnr (Or.inr (Or.inr (Or.inr (Or.inl h)))),
      fun h => hnr (Or.inr (Or.inr (Or.inr (Or.inr h))))⟩
  have hP_memU : ∀ q : Fin c, isP q → C q ∈ U := fun q hq => by
    rcases hq with h | h | h | h | h
    · exact (show q = ⟨0, by omega⟩ from Fin.ext h) ▸ mem_insert_self _ _
    · exact (show q = ⟨2, by omega⟩ from Fin.ext h) ▸ mem_insert_of_mem (mem_insert_self _ _)
    · exact (show q = ⟨4, by omega⟩ from Fin.ext h) ▸ mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))
    · exact (show q = ⟨6, by omega⟩ from Fin.ext h) ▸ mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))
    · exact (show q = ⟨8, by omega⟩ from Fin.ext h) ▸ mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))))
  have hnonport_NU : ∀ r : Fin c, ¬ isP r → C r ∉ U := fun r hnr hU => by
    simp only [U, mem_insert, mem_singleton] at hU
    rcases hU with h | h | h | h | h
    · exact hnr (Or.inl (congrArg Fin.val (hinj h)))
    · exact hnr (Or.inr (Or.inl (congrArg Fin.val (hinj h))))
    · exact hnr (Or.inr (Or.inr (Or.inl (congrArg Fin.val (hinj h)))))
    · exact hnr (Or.inr (Or.inr (Or.inr (Or.inl (congrArg Fin.val (hinj h))))))
    · exact hnr (Or.inr (Or.inr (Or.inr (Or.inr (congrArg Fin.val (hinj h))))))
  -- Helper (a): No simple path `P` (`2 ≤ len`) from `x` to any gap interior `C r` with `P.dropLast` off `C`.
  have hx_no_gap : ∀ (r : Fin c) (P : List V), ¬ isP r → IsSimplePath G P →
      (∀ a ∈ P, a ∈ S) → 2 ≤ P.length → ∀ hPne : P ≠ [], P.head hPne = x → P.getLast hPne = C r →
      (∀ a ∈ P.dropLast, ∀ q : Fin c, a ≠ C q) → False := by
    intro r P hnr hPsp hPmem hPlen hPne hPhd hPlast hPdrop
    obtain ⟨p, hpP, hdist1⟩ : ∃ p : Fin c, isP p ∧ cycDist c p r = 1 := by
      have hr := r.isLt
      have hne := hnotP_ne r hnr
      have hr_cases : r.val = 1 ∨ r.val = 3 ∨ r.val = 5 ∨ r.val = 7 ∨ r.val = 9 ∨ (c = 11 ∧ r.val = 10) := by omega
      rcases hr_cases with h | h | h | h | h | ⟨hc11, h⟩
      · refine ⟨⟨0, by omega⟩, Or.inl rfl, ?_⟩
        have h1' : cycFwd c ⟨0, by omega⟩ r = 1 := by rw [cycFwd_eq_sub_of_le (by dsimp only; omega)]; dsimp only; omega
        have hne' : (⟨0, by omega⟩ : Fin c) ≠ r := fun e => by have := congrArg Fin.val e; dsimp only at this; omega
        have := cycDist_pos_of_ne hne'; have := cycDist_le_cycFwd ⟨0, by omega⟩ r; omega
      · refine ⟨⟨2, by omega⟩, Or.inr (Or.inl rfl), ?_⟩
        have h1' : cycFwd c ⟨2, by omega⟩ r = 1 := by rw [cycFwd_eq_sub_of_le (by dsimp only; omega)]; dsimp only; omega
        have hne' : (⟨2, by omega⟩ : Fin c) ≠ r := fun e => by have := congrArg Fin.val e; dsimp only at this; omega
        have := cycDist_pos_of_ne hne'; have := cycDist_le_cycFwd ⟨2, by omega⟩ r; omega
      · refine ⟨⟨4, by omega⟩, Or.inr (Or.inr (Or.inl rfl)), ?_⟩
        have h1' : cycFwd c ⟨4, by omega⟩ r = 1 := by rw [cycFwd_eq_sub_of_le (by dsimp only; omega)]; dsimp only; omega
        have hne' : (⟨4, by omega⟩ : Fin c) ≠ r := fun e => by have := congrArg Fin.val e; dsimp only at this; omega
        have := cycDist_pos_of_ne hne'; have := cycDist_le_cycFwd ⟨4, by omega⟩ r; omega
      · refine ⟨⟨6, by omega⟩, Or.inr (Or.inr (Or.inr (Or.inl rfl))), ?_⟩
        have h1' : cycFwd c ⟨6, by omega⟩ r = 1 := by rw [cycFwd_eq_sub_of_le (by dsimp only; omega)]; dsimp only; omega
        have hne' : (⟨6, by omega⟩ : Fin c) ≠ r := fun e => by have := congrArg Fin.val e; dsimp only at this; omega
        have := cycDist_pos_of_ne hne'; have := cycDist_le_cycFwd ⟨6, by omega⟩ r; omega
      · refine ⟨⟨8, by omega⟩, Or.inr (Or.inr (Or.inr (Or.inr rfl))), ?_⟩
        have h1' : cycFwd c ⟨8, by omega⟩ r = 1 := by rw [cycFwd_eq_sub_of_le (by dsimp only; omega)]; dsimp only; omega
        have hne' : (⟨8, by omega⟩ : Fin c) ≠ r := fun e => by have := congrArg Fin.val e; dsimp only at this; omega
        have := cycDist_pos_of_ne hne'; have := cycDist_le_cycFwd ⟨8, by omega⟩ r; omega
      · refine ⟨⟨0, by omega⟩, Or.inl rfl, ?_⟩
        have h1' : cycFwd c r ⟨0, by omega⟩ = 1 := by rw [cycFwd_eq_of_gt (by dsimp only; omega)]; dsimp only; omega
        have hne' : (⟨0, by omega⟩ : Fin c) ≠ r := fun e => by have := congrArg Fin.val e; dsimp only at this; omega
        have := cycDist_pos_of_ne hne'; have : cycDist c ⟨0, by omega⟩ r ≤ cycFwd c r ⟨0, by omega⟩ := min_le_right _ _; omega
    have hpr : p ≠ r := fun h => hnr (h ▸ hpP)
    have hCpNP : C p ∉ P := by
      intro hmem
      have hdec := List.dropLast_append_getLast hPne
      rw [← hdec, List.mem_append, List.mem_singleton] at hmem
      rcases hmem with hd | hl
      · exact hPdrop (C p) hd p rfl
      · exact hpr (hinj (hl.trans hPlast))
    let E := C p :: P
    have hEsp : IsSimplePath G E := by
      refine ⟨List.nodup_cons.mpr ⟨hCpNP, hPsp.1⟩, ?_⟩
      cases hPc : P with
      | nil => exact (hPne hPc).elim
      | cons p0 pt =>
        have hp0 : p0 = x := by rw [← hPhd]; simp [hPc]
        dsimp only [E]; rw [hPc]
        exact List.isChain_cons_cons.mpr ⟨hp0 ▸ ((hx_ports p).mpr hpP).symm, hPc ▸ hPsp.2⟩
    have hEint : ∀ k : Fin E.length, 0 < k.val → k.val + 1 < E.length → ∀ q : Fin c, E[k] ≠ C q := by
      rintro ⟨kv, hkv⟩ hk0 hkl q; dsimp only at hk0 hkl
      cases kv with
      | zero => omega
      | succ m =>
        have hm : m < P.dropLast.length := by simp [E] at hkl; rw [List.length_dropLast]; omega
        change (C p :: P)[m + 1]'hkv ≠ C q
        rw [List.getElem_cons_succ]
        have hmem_drop : P[m]'(by rw [List.length_dropLast] at hm; omega) ∈ P.dropLast := by
          have : P[m]'(by rw [List.length_dropLast] at hm; omega) = P.dropLast[m]'hm := by rw [List.getElem_dropLast]
          rw [this]; exact List.getElem_mem hm
        exact hPdrop _ hmem_drop q
    have hear := ear_length_le_cycDist hc3 hinj hCmem hCadj hmax hpr hEsp
      (fun a ha => by rcases List.mem_cons.mp ha with rfl | ha'; exact hCmem p; exact hPmem a ha')
      (by simp [E]; omega) (List.cons_ne_nil _ _) rfl (by simp [E, List.getLast_cons hPne, hPlast]) hEint
    simp [E] at hear; omega
  -- Part (1): `x` is isolated in `S \ U`.
  have h1_iso : ∀ y ∈ S \ U, ¬ G.Adj x y := by
    intro y hy hxy
    have hyS := (mem_sdiff.mp hy).1
    have hyNU := (mem_sdiff.mp hy).2
    have hyNC : ∀ q : Fin c, y ≠ C q := fun q hq =>
      hyNU (hq ▸ hP_memU q ((hx_ports q).mp (hq ▸ hxy)))
    have hy_ex : y ∈ S.erase x := mem_erase.mpr ⟨hxy.ne.symm, hyS⟩
    have hC0_ex : C ⟨0, by omega⟩ ∈ S.erase x := mem_erase.mpr ⟨(hxNC _).symm, hCmem _⟩
    obtain ⟨L, hLsp, hLmem, hLne, hLhd, hLlast⟩ := h2c.2 x hxS y hy_ex (C ⟨0, by omega⟩) hC0_ex
    obtain ⟨Q, hQsp, hQsub, _, hQne, hQhd, hQlast, hQdrop⟩ :=
      trim_path_first_hit hLsp hLne (T := Cset) (hLlast ▸ mem_image_of_mem C (mem_univ _))
    have hQ2 : 2 ≤ Q.length := by
      by_contra hlt
      have hpos := List.length_pos_iff_ne_nil.mpr hQne
      have hEq : Q.head hQne = Q.getLast hQne := by rw [List.head_eq_getElem, List.getLast_eq_getElem]; congr 1; omega
      obtain ⟨q, _, hq⟩ := mem_image.mp hQlast
      exact hyNC q ((hLhd.symm.trans (hQhd.symm.trans hEq)).trans hq.symm)
    obtain ⟨j, _, hj⟩ := mem_image.mp hQlast
    have hxNQ : x ∉ Q := fun h => (mem_erase.mp (hLmem x (hQsub x h))).1 rfl
    let P := x :: Q
    have hPsp : IsSimplePath G P := by
      refine ⟨List.nodup_cons.mpr ⟨hxNQ, hQsp.1⟩, ?_⟩
      cases hQc : Q with
      | nil => exact (hQne hQc).elim
      | cons q0 qt =>
        have hq0 : q0 = y := by rw [← hLhd, ← hQhd]; simp [hQc]
        dsimp only [P]; rw [hQc]
        exact List.isChain_cons_cons.mpr ⟨hq0 ▸ hxy, hQc ▸ hQsp.2⟩
    have hPmem : ∀ a ∈ P, a ∈ S := fun a ha => by
      rcases List.mem_cons.mp ha with rfl | ha'; exact hxS; exact mem_of_mem_erase (hLmem a (hQsub a ha'))
    have hPdrop : ∀ a ∈ P.dropLast, ∀ q : Fin c, a ≠ C q := by
      intro a ha q hq
      have ha' : a = x ∨ a ∈ Q.dropLast := by
        have hdl : P.dropLast = x :: Q.dropLast := by dsimp only [P]; rw [List.dropLast_cons_of_ne_nil hQne]
        rw [hdl, List.mem_cons] at ha; exact ha
      rcases ha' with rfl | had
      · exact hxNC q hq
      · exact hQdrop a had (hq ▸ mem_image_of_mem C (mem_univ q))
    have hjP : isP j := by
      by_contra hnj
      exact hx_no_gap j P hnj hPsp hPmem (by simp [P]; omega) (List.cons_ne_nil _ _) rfl
        (by rw [List.getLast_cons hQne]; exact hj.symm) hPdrop
    obtain ⟨j', hj'P, hdist2, hjj'⟩ : ∃ j' : Fin c, isP j' ∧ cycDist c j' j = 2 ∧ j' ≠ j := by
      rcases hjP with h0 | h2 | h4 | h6 | h8
      · refine ⟨⟨2, by omega⟩, Or.inr (Or.inl rfl), ?_, fun h => by have := congrArg Fin.val h; dsimp only at this; omega⟩
        have h1 : cycFwd c j ⟨2, by omega⟩ = 2 := by rw [cycFwd_eq_sub_of_le (by dsimp only; omega)]; dsimp only; omega
        have h2' : cycFwd c ⟨2, by omega⟩ j = c - 2 := by rw [cycFwd_eq_of_gt (by dsimp only; omega)]; dsimp only; omega
        unfold cycDist; omega
      · refine ⟨⟨0, by omega⟩, Or.inl rfl, ?_, fun h => by have := congrArg Fin.val h; dsimp only at this; omega⟩
        have h1 : cycFwd c ⟨0, by omega⟩ j = 2 := by rw [cycFwd_eq_sub_of_le (by dsimp only; omega)]; dsimp only; omega
        have h2' : cycFwd c j ⟨0, by omega⟩ = c - 2 := by rw [cycFwd_eq_of_gt (by dsimp only; omega)]; dsimp only; omega
        unfold cycDist; omega
      · refine ⟨⟨2, by omega⟩, Or.inr (Or.inl rfl), ?_, fun h => by have := congrArg Fin.val h; dsimp only at this; omega⟩
        have h1 : cycFwd c ⟨2, by omega⟩ j = 2 := by rw [cycFwd_eq_sub_of_le (by dsimp only; omega)]; dsimp only; omega
        have h2' : cycFwd c j ⟨2, by omega⟩ = c - 2 := by rw [cycFwd_eq_of_gt (by dsimp only; omega)]; dsimp only; omega
        unfold cycDist; omega
      · refine ⟨⟨4, by omega⟩, Or.inr (Or.inr (Or.inl rfl)), ?_, fun h => by have := congrArg Fin.val h; dsimp only at this; omega⟩
        have h1 : cycFwd c ⟨4, by omega⟩ j = 2 := by rw [cycFwd_eq_sub_of_le (by dsimp only; omega)]; dsimp only; omega
        have h2' : cycFwd c j ⟨4, by omega⟩ = c - 2 := by rw [cycFwd_eq_of_gt (by dsimp only; omega)]; dsimp only; omega
        unfold cycDist; omega
      · refine ⟨⟨6, by omega⟩, Or.inr (Or.inr (Or.inr (Or.inl rfl))), ?_, fun h => by have := congrArg Fin.val h; dsimp only at this; omega⟩
        have h1 : cycFwd c ⟨6, by omega⟩ j = 2 := by rw [cycFwd_eq_sub_of_le (by dsimp only; omega)]; dsimp only; omega
        have h2' : cycFwd c j ⟨6, by omega⟩ = c - 2 := by rw [cycFwd_eq_of_gt (by dsimp only; omega)]; dsimp only; omega
        unfold cycDist; omega
    have hCj'NP : C j' ∉ P := by
      intro hmem
      have hdec := List.dropLast_append_getLast (List.cons_ne_nil x Q)
      dsimp only [P] at hmem; rw [← hdec, List.mem_append, List.mem_singleton] at hmem
      rcases hmem with hd | hl
      · exact hPdrop (C j') hd j' rfl
      · exact hjj' (hinj (hl.trans ((List.getLast_cons hQne).trans hj.symm)))
    let E := C j' :: P
    have hEsp : IsSimplePath G E :=
      ⟨List.nodup_cons.mpr ⟨hCj'NP, hPsp.1⟩,
        List.isChain_cons_cons.mpr ⟨((hx_ports j').mpr hj'P).symm, hPsp.2⟩⟩
    have hEint : ∀ k : Fin E.length, 0 < k.val → k.val + 1 < E.length → ∀ q : Fin c, E[k] ≠ C q := by
      rintro ⟨kv, hkv⟩ hk0 hkl q; dsimp only at hk0 hkl
      cases kv with
      | zero => omega
      | succ m =>
        have hm : m < P.dropLast.length := by simp [E] at hkl; rw [List.length_dropLast]; omega
        change (C j' :: P)[m + 1]'hkv ≠ C q
        rw [List.getElem_cons_succ]
        have hmem_drop : P[m]'(by rw [List.length_dropLast] at hm; omega) ∈ P.dropLast := by
          have : P[m]'(by rw [List.length_dropLast] at hm; omega) = P.dropLast[m]'hm := by rw [List.getElem_dropLast]
          rw [this]; exact List.getElem_mem hm
        exact hPdrop _ hmem_drop q
    have hear := ear_length_le_cycDist hc3 hinj hCmem hCadj hmax hjj' hEsp
      (fun a ha => by rcases List.mem_cons.mp ha with rfl | ha'; exact hCmem j'; exact hPmem a ha')
      (by simp [E, P]) (List.cons_ne_nil _ _) rfl
      (by simp [E, P, List.getLast_cons hQne, hj]) hEint
    simp [E, P] at hear; omega
  have hx_not_in_path_of_ends : ∀ {P : List V} (hPsp : IsSimplePath G P) (hPmem : ∀ a ∈ P, a ∈ S)
      (hPlen : 2 ≤ P.length) (hPne : P ≠ [])
      (hPint : ∀ k : Fin P.length, 0 < k.val → k.val + 1 < P.length → ∀ q : Fin c, P[k] ≠ C q)
      (hhead_NU : P.head hPne ∉ U) (hhead_x : P.head hPne ≠ x) (hlast_x : P.getLast hPne ≠ x),
      x ∉ P := by
    intro P hPsp hPmem hPlen hPne hPint hhdNU hhd_x hlast_x hxP
    obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hxP
    have hk0 : 0 < k := by
      by_contra h0
      have : P[k]'hk = P.head hPne := by rw [List.head_eq_getElem]; congr 1; omega
      exact hhd_x (this.symm.trans hget)
    have hkl : k + 1 < P.length := by
      by_contra hl
      have : P[k]'hk = P.getLast hPne := by rw [List.getLast_eq_getElem]; congr 1; omega
      exact hlast_x (this.symm.trans hget)
    have hadj : G.Adj x (P[k - 1]'(by omega)) := by
      have hst := List.isChain_iff_getElem.mp hPsp.2 (k - 1) (by omega)
      have hEq : P[k - 1 + 1]'(by omega) = x := by convert hget using 2; omega
      rw [hEq] at hst; exact hst.symm
    have hprev_NU : P[k - 1]'(by omega) ∉ U := by
      by_cases hk1 : k = 1
      · have : P[k - 1]'(by omega) = P.head hPne := by rw [List.head_eq_getElem]; congr 1; omega
        rw [this]; exact hhdNU
      · intro hU
        simp only [U, mem_insert, mem_singleton] at hU
        rcases hU with h | h | h | h | h <;>
          exact hPint ⟨k - 1, by omega⟩ (by dsimp only; omega) (by dsimp only; omega) _ h
    exact h1_iso _ (mem_sdiff.mpr ⟨hPmem _ (List.getElem_mem _), hprev_NU⟩) hadj
  -- Part (2): No path between distinct gap interiors (or length `≥ 3` between `C 9, C 10`).
  have h2_cross : ∀ r t : Fin c, ¬ isP r → ¬ isP t → r ≠ t →
      ∀ P : List V, IsSimplePath G P → (∀ a ∈ P, a ∈ S) → 2 ≤ P.length →
      ∀ hPne : P ≠ [], P.head hPne = C r → P.getLast hPne = C t →
      (∀ k : Fin P.length, 0 < k.val → k.val + 1 < P.length → ∀ q : Fin c, P[k] ≠ C q) →
      P.length = 2 ∧ ((r.val = 9 ∧ t.val = 10) ∨ (r.val = 10 ∧ t.val = 9)) := by
    intro r t hnr hnt hrt P hPsp hPmem hPlen hPne hPhd hPlast hPint
    have hxNP : x ∉ P := hx_not_in_path_of_ends hPsp hPmem hPlen hPne hPint
      (hPhd ▸ hnonport_NU r hnr) (hPhd ▸ (hxNC r).symm) (hPlast ▸ (hxNC t).symm)
    by_cases h910 : (r.val = 9 ∧ t.val = 10) ∨ (r.val = 10 ∧ t.val = 9)
    · refine ⟨?_, h910⟩
      have hdist1 : cycDist c r t = 1 := by
        have hpos := cycDist_pos_of_ne hrt
        rcases h910 with ⟨h9, h10⟩ | ⟨h10, h9⟩
        · have hf : cycFwd c r t = 1 := by rw [cycFwd_eq_sub_of_le (by omega)]; omega
          have := cycDist_le_cycFwd r t; omega
        · have hf : cycFwd c t r = 1 := by rw [cycFwd_eq_sub_of_le (by omega)]; omega
          have : cycDist c r t ≤ cycFwd c t r := min_le_right _ _; omega
      have hear := ear_length_le_cycDist hc3 hinj hCmem hCadj hmax hrt hPsp hPmem hPlen hPne hPhd hPlast hPint
      omega
    · exfalso
      have hreconn_succ : ∀ (C' : Fin c → V), Function.Injective C' → (∀ i, C' i ∈ S) →
          (∀ i : Fin c, G.Adj (C' i) (C' ⟨(i.val + 1) % c, Nat.mod_lt _ (by omega)⟩)) →
          (∀ i : Fin c, x ≠ C' i) →
          ∀ (a b : Fin c), 1 ≤ a.val → a.val + 1 < b.val →
            G.Adj x (C' ⟨a.val - 1, by omega⟩) → G.Adj x (C' ⟨b.val - 1, by omega⟩) →
            ∀ Q : List V, IsSimplePath G Q → (∀ z ∈ Q, z ∈ S) → 2 ≤ Q.length →
            ∀ hQne : Q ≠ [], Q.head hQne = C' a → Q.getLast hQne = C' b →
            (∀ k : Fin Q.length, 0 < k.val → k.val + 1 < Q.length → ∀ q : Fin c, Q[k] ≠ C' q) →
            x ∉ Q → False := by
        intro C' hinj' hmem' hadj' hxNC' a b ha1 hab hx_a hx_b Q hQsp hQmem hQlen hQne hQhd hQlast hQint hxNQ
        have hne_ab : C' ⟨a.val - 1, by omega⟩ ≠ C' ⟨b.val - 1, by omega⟩ := fun h => by
          have hv := congrArg Fin.val (hinj' h); dsimp only at hv; omega
        let X : List V := [C' ⟨a.val - 1, by omega⟩, x, C' ⟨b.val - 1, by omega⟩]
        have hXsp : IsSimplePath G X :=
          ⟨by simp only [X, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
              exact ⟨⟨(hxNC' _).symm, hne_ab⟩, hxNC' _⟩,
            List.isChain_cons_cons.mpr ⟨hx_a.symm, List.isChain_cons_cons.mpr ⟨hx_b, List.isChain_singleton _⟩⟩⟩
        have hXmem : ∀ z ∈ X, z ∈ S := fun z hz => by
          simp only [X, List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl | rfl; exact hmem' _; exact hxS; exact hmem' _
        have hXint : ∀ k : Fin X.length, 0 < k.val → k.val + 1 < X.length → ∀ q : Fin c, X[k] ≠ C' q := by
          rintro ⟨kv, hkv⟩ hk0 hkl q; dsimp only at hk0 hkl
          cases kv with
          | zero => omega
          | succ m =>
            cases m with
            | zero => exact hxNC' q
            | succ _ => simp [X] at hkl; omega
        have hXQint : ∀ (k1 : Fin X.length) (k2 : Fin Q.length),
            0 < k1.val → k1.val + 1 < X.length → 0 < k2.val → k2.val + 1 < Q.length → X[k1] ≠ Q[k2] := by
          rintro ⟨k1v, hk1v⟩ k2 hk10 hk1l _ _ heq; dsimp only at hk10 hk1l
          cases k1v with
          | zero => omega
          | succ m =>
            cases m with
            | zero =>
              change x = Q[k2] at heq
              exact hxNQ (heq ▸ List.getElem_mem k2.isLt)
            | succ _ => simp [X] at hk1l; omega
        have hcyc := cycle_reconnect hinj' hmem' hadj' (i1 := a.val - 1) (j1 := a.val)
          (i2 := b.val - 1) (j2 := b.val) (by omega) (by omega) (by omega) b.isLt
          hXsp hQsp hXmem hQmem (by simp [X]) hQlen (List.cons_ne_nil _ _) hQne
          rfl rfl hQhd hQlast hXint hQint hXQint
        have hXlen3 : X.length = 3 := rfl
        rw [hXlen3] at hcyc
        exact hmax _ (by omega) hcyc
      have hr_vals : r.val = 1 ∨ r.val = 3 ∨ r.val = 5 ∨ r.val = 7 ∨ r.val = 9 ∨ (c = 11 ∧ r.val = 10) := by
        have := r.isLt; have := hnotP_ne r hnr; omega
      have ht_vals : t.val = 1 ∨ t.val = 3 ∨ t.val = 5 ∨ t.val = 7 ∨ t.val = 9 ∨ (c = 11 ∧ t.val = 10) := by
        have := t.isLt; have := hnotP_ne t hnt; omega
      by_cases hno10 : r.val ≠ 10 ∧ t.val ≠ 10
      · have hxp : ∀ a : Fin c, (a.val = 1 ∨ a.val = 3 ∨ a.val = 5 ∨ a.val = 7 ∨ a.val = 9) →
            G.Adj x (C ⟨a.val - 1, by omega⟩) := fun a ha => (hx_ports _).mpr (by dsimp only; omega)
        have hrv : r.val = 1 ∨ r.val = 3 ∨ r.val = 5 ∨ r.val = 7 ∨ r.val = 9 := by omega
        have htv : t.val = 1 ∨ t.val = 3 ∨ t.val = 5 ∨ t.val = 7 ∨ t.val = 9 := by omega
        by_cases hlt : r.val < t.val
        · exact hreconn_succ C hinj hCmem hCadj hxNC r t (by omega) (by omega) (hxp r hrv) (hxp t htv)
            P hPsp hPmem hPlen hPne hPhd hPlast hPint hxNP
        · have hRne : P.reverse ≠ [] := List.reverse_ne_nil_iff.mpr hPne
          have hRint : ∀ k : Fin P.reverse.length, 0 < k.val → k.val + 1 < P.reverse.length →
              ∀ q : Fin c, P.reverse[k] ≠ C q := by
            intro k hk0 hkl q
            have hk_lt : k.val < P.length := by simpa using k.isLt
            have hkl' : k.val + 1 < P.length := by simpa using hkl
            change P.reverse[k.val]'k.isLt ≠ C q; rw [List.getElem_reverse]
            exact hPint ⟨P.length - 1 - k.val, by omega⟩ (by dsimp only; omega) (by dsimp only; omega) q
          have hrt_val : t.val < r.val := by have : r.val ≠ t.val := fun h => hrt (Fin.ext h); omega
          exact hreconn_succ C hinj hCmem hCadj hxNC t r (by omega) (by omega) (hxp t htv) (hxp r hrv)
            P.reverse hPsp.reverse (fun a ha => hPmem a (List.mem_reverse.mp ha)) (by simp; omega)
            hRne (by rw [List.head_reverse, hPlast]) (by rw [List.getLast_reverse, hPhd]) hRint
            (fun h => hxNP (List.mem_reverse.mp h))
      · have hc11 : c = 11 := by omega
        obtain ⟨hinj', hmem', hadj'⟩ := HasCycleIn.reverse (by omega) hinj hCmem hCadj
        let C' : Fin c → V := fun i => C ⟨(c - i.val) % c, Nat.mod_lt _ (by omega)⟩
        let rev : Fin c → Fin c := fun i => ⟨(c - i.val) % c, Nat.mod_lt _ (by omega)⟩
        have hC'_rev : ∀ i : Fin c, C' (rev i) = C i := fun i => by
          dsimp only [C', rev]; congr 1; apply Fin.ext; dsimp only
          have hi := i.isLt
          by_cases h0 : i.val = 0
          · rw [h0, Nat.sub_zero, Nat.mod_self, Nat.sub_zero, Nat.mod_self]
          · have h1 : (c - i.val) % c = c - i.val := Nat.mod_eq_of_lt (by omega)
            rw [h1, show c - (c - i.val) = i.val by omega, Nat.mod_eq_of_lt hi]
        have hrev_val : ∀ a : Fin c, (a.val = 1 ∨ a.val = 3 ∨ a.val = 5 ∨ a.val = 7 ∨ a.val = 10) →
            (rev a).val = 1 ∨ (rev a).val = 4 ∨ (rev a).val = 6 ∨ (rev a).val = 8 ∨ (rev a).val = 10 := by
          intro a ha; dsimp only [rev]; rw [Nat.mod_eq_of_lt (by omega)]; omega
        have hxp_rev : ∀ a : Fin c, (a.val = 1 ∨ a.val = 3 ∨ a.val = 5 ∨ a.val = 7 ∨ a.val = 10) →
            G.Adj x (C' ⟨(rev a).val - 1, by omega⟩) := by
          intro a ha
          have hrv : (rev a).val = c - a.val := by dsimp only [rev]; exact Nat.mod_eq_of_lt (by omega)
          dsimp only [C']; rw [hx_ports]; dsimp only
          rw [hrv, show c - (c - a.val - 1) = a.val + 1 by omega]
          rcases ha with h | h | h | h | h
          · rw [h, Nat.mod_eq_of_lt (by omega)]; exact Or.inr (Or.inl rfl)
          · rw [h, Nat.mod_eq_of_lt (by omega)]; exact Or.inr (Or.inr (Or.inl rfl))
          · rw [h, Nat.mod_eq_of_lt (by omega)]; exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
          · rw [h, Nat.mod_eq_of_lt (by omega)]; exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
          · rw [h, show 10 + 1 = c by omega, Nat.mod_self]; exact Or.inl rfl
        have hrv : r.val = 1 ∨ r.val = 3 ∨ r.val = 5 ∨ r.val = 7 ∨ r.val = 10 := by omega
        have htv : t.val = 1 ∨ t.val = 3 ∨ t.val = 5 ∨ t.val = 7 ∨ t.val = 10 := by omega
        have hrr := hrev_val r hrv; have htt := hrev_val t htv
        have hne_rev : (rev r).val ≠ (rev t).val := fun h => by
          have := hC'_rev r ▸ hC'_rev t ▸ congrArg C' (Fin.ext h); exact hrt (hinj this)
        by_cases hlt : (rev r).val < (rev t).val
        · exact hreconn_succ C' hinj' hmem' hadj' (fun i => hxNC _) (rev r) (rev t)
            (by omega) (by omega) (hxp_rev r hrv) (hxp_rev t htv)
            P hPsp hPmem hPlen hPne (hPhd.trans (hC'_rev r).symm) (hPlast.trans (hC'_rev t).symm)
            (fun k hk0 hkl q => hPint k hk0 hkl _) hxNP
        · have hRne : P.reverse ≠ [] := List.reverse_ne_nil_iff.mpr hPne
          have hRint : ∀ k : Fin P.reverse.length, 0 < k.val → k.val + 1 < P.reverse.length →
              ∀ q : Fin c, P.reverse[k] ≠ C' q := by
            intro k hk0 hkl q
            have hk_lt : k.val < P.length := by simpa using k.isLt
            have hkl' : k.val + 1 < P.length := by simpa using hkl
            change P.reverse[k.val]'k.isLt ≠ C' q; rw [List.getElem_reverse]
            exact hPint ⟨P.length - 1 - k.val, by omega⟩ (by dsimp only; omega) (by dsimp only; omega) _
          exact hreconn_succ C' hinj' hmem' hadj' (fun i => hxNC _) (rev t) (rev r)
            (by omega) (by omega) (hxp_rev t htv) (hxp_rev r hrv)
            P.reverse hPsp.reverse (fun a ha => hPmem a (List.mem_reverse.mp ha)) (by simp; omega)
            hRne (by rw [List.head_reverse, hPlast, ← hC'_rev t])
            (by rw [List.getLast_reverse, hPhd, ← hC'_rev r]) hRint
            (fun h => hxNP (List.mem_reverse.mp h))
  -- Part (3): Off-`C` path (`3 ≤ len`) from gap interior `C r` to port `C j`.
  have h3_gap_port : ∀ r j : Fin c, ¬ isP r → isP j →
      ∀ P : List V, IsSimplePath G P → (∀ a ∈ P, a ∈ S) → 3 ≤ P.length →
      ∀ hPne : P ≠ [], P.head hPne = C r → P.getLast hPne = C j →
      (∀ k : Fin P.length, 0 < k.val → k.val + 1 < P.length → ∀ q : Fin c, P[k] ≠ C q) →
      c = 11 ∧ P.length = 3 ∧ ((r.val = 9 ∧ j.val = 0) ∨ (r.val = 10 ∧ j.val = 8)) := by
    intro r j hnr hjP P hPsp hPmem hPlen hPne hPhd hPlast hPint
    have hxNP : x ∉ P := hx_not_in_path_of_ends hPsp hPmem (by omega) hPne hPint
      (hPhd ▸ hnonport_NU r hnr) (hPhd ▸ (hxNC r).symm) (hPlast ▸ (hxNC j).symm)
    have hrj : r ≠ j := fun h => hnr (h ▸ hjP)
    have hear := ear_length_le_cycDist hc3 hinj hCmem hCadj hmax hrj hPsp hPmem (by omega) hPne hPhd hPlast hPint
    by_cases hok : c = 11 ∧ ((r.val = 9 ∧ j.val = 0) ∨ (r.val = 10 ∧ j.val = 8))
    · refine ⟨hok.1, ?_, hok.2⟩
      have hd2 : cycDist c r j ≤ 2 := by
        rcases hok.2 with ⟨h9, h0⟩ | ⟨h10, h8⟩
        · have hf : cycFwd c r j = 2 := by rw [cycFwd_eq_of_gt (by omega)]; omega
          exact (cycDist_le_cycFwd r j).trans (le_of_eq hf)
        · have hf : cycFwd c j r = 2 := by rw [cycFwd_eq_sub_of_le (by omega)]; omega
          exact (min_le_right _ _).trans (le_of_eq hf)
      omega
    · exfalso
      have hdist2 : 2 ≤ cycDist c r j := by omega
      have hfwd2 : 2 ≤ cycFwd c r j := hdist2.trans (cycDist_le_cycFwd r j)
      have hrev2 : 2 ≤ cycFwd c j r := hdist2.trans (min_le_right _ _)
      have hsum := cycFwd_add_rev hrj
      by_cases hfwd_ok : (c = 10 ∨ r.val ≠ 9) ∧ (c = 10 ∨ j.val ≠ 8)
      · have hxr : G.Adj x (C ⟨(r.val + 1) % c, Nat.mod_lt _ (by omega)⟩) := by
          rw [hx_ports]; dsimp only
          have := r.isLt; have := hnotP_ne r hnr
          rcases hc with rfl | rfl
          · have : r.val = 1 ∨ r.val = 3 ∨ r.val = 5 ∨ r.val = 7 ∨ r.val = 9 := by omega
            rcases this with h | h | h | h | h <;> rw [h] <;> decide
          · have : r.val = 1 ∨ r.val = 3 ∨ r.val = 5 ∨ r.val = 7 ∨ r.val = 10 := by omega
            rcases this with h | h | h | h | h <;> rw [h] <;> decide
        have hxj2 : G.Adj x (C ⟨(j.val + 2) % c, Nat.mod_lt _ (by omega)⟩) := by
          rw [hx_ports]; dsimp only
          rcases hc with rfl | rfl
          · rcases hjP with h | h | h | h | h <;> rw [h] <;> decide
          · have : j.val = 0 ∨ j.val = 2 ∨ j.val = 4 ∨ j.val = 6 := by rcases hjP with h | h | h | h | h <;> omega
            rcases this with h | h | h | h <;> rw [h] <;> decide
        have hrev_ne2 : cycFwd c j r ≠ 2 := by
          intro h2
          have hr_eq : r = ⟨(j.val + 2) % c, Nat.mod_lt _ (by omega)⟩ :=
            Fin.ext (by rw [← cycFwd_step j r, h2])
          exact hnr ((hx_ports r).mp (hr_eq ▸ hxj2))
        exact s3_reconnect_1_2 hc3 hinj hCmem hCadj hmax hxS hxNC r j hxr hxj2 hfwd2 (by omega)
          hPsp hPmem hPlen hPne hPhd hPlast hPint hxNP
      · have hc11 : c = 11 := by omega
        obtain ⟨hinj', hmem', hadj'⟩ := HasCycleIn.reverse (by omega) hinj hCmem hCadj
        let C' : Fin c → V := fun i => C ⟨(c - i.val) % c, Nat.mod_lt _ (by omega)⟩
        let rev : Fin c → Fin c := fun i => ⟨(c - i.val) % c, Nat.mod_lt _ (by omega)⟩
        have hC'_rev : ∀ i : Fin c, C' (rev i) = C i := fun i => by
          dsimp only [C', rev]; congr 1; apply Fin.ext; dsimp only
          have hi := i.isLt
          by_cases h0 : i.val = 0
          · rw [h0, Nat.sub_zero, Nat.mod_self, Nat.sub_zero, Nat.mod_self]
          · have h1 : (c - i.val) % c = c - i.val := Nat.mod_eq_of_lt (by omega)
            rw [h1, show c - (c - i.val) = i.val by omega, Nat.mod_eq_of_lt hi]
        have hr_ne10 : r.val ≠ 10 := by
          intro h10
          have hj8 : j.val = 8 := by omega
          exact hok ⟨hc11, Or.inr ⟨h10, hj8⟩⟩
        have hj_ne0 : j.val ≠ 0 := by
          intro h0
          by_cases hr9 : r.val = 9
          · exact hok ⟨hc11, Or.inl ⟨hr9, h0⟩⟩
          · omega
        have hxr' : G.Adj x (C' ⟨((rev r).val + 1) % c, Nat.mod_lt _ (by omega)⟩) := by
          dsimp only [C', rev]; rw [hx_ports]; dsimp only
          have := r.isLt; have := hnotP_ne r hnr
          have : r.val = 1 ∨ r.val = 3 ∨ r.val = 5 ∨ r.val = 7 ∨ r.val = 9 := by omega
          subst hc11
          rcases this with h | h | h | h | h <;> rw [h] <;> decide
        have hxj2' : G.Adj x (C' ⟨((rev j).val + 2) % c, Nat.mod_lt _ (by omega)⟩) := by
          dsimp only [C', rev]; rw [hx_ports]; dsimp only
          have : j.val = 2 ∨ j.val = 4 ∨ j.val = 6 ∨ j.val = 8 := by rcases hjP with h | h | h | h | h <;> omega
          subst hc11
          rcases this with h | h | h | h <;> rw [h] <;> decide
        have hfwd_rev : cycFwd c (rev r) (rev j) = cycFwd c j r := by
          have hstep : ((rev r).val + cycFwd c j r) % c = (rev j).val := by
            dsimp only [rev]
            have hr0 : 0 < r.val := by by_contra h; exact hnr (Or.inl (by omega))
            have hj0 : 0 < j.val := by omega
            have hrlt := r.isLt; have hjlt := j.isLt
            have hmr : (c - r.val) % c = c - r.val := Nat.mod_eq_of_lt (by omega)
            have hmj : (c - j.val) % c = c - j.val := Nat.mod_eq_of_lt (by omega)
            rw [hmr, hmj]
            by_cases hle : j.val ≤ r.val
            · rw [cycFwd_eq_sub_of_le hle, show c - r.val + (r.val - j.val) = c - j.val by omega,
                Nat.mod_eq_of_lt (by omega)]
            · rw [cycFwd_eq_of_gt (by omega)]
              conv_lhs => rw [show c - r.val + (r.val + c - j.val) = (c - j.val) + c by omega]
              rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          have hlt := (cycFwd_pos_and_lt hrj.symm).2
          have hra := (rev r).isLt; have hja := (rev j).isLt
          by_cases h1 : (rev r).val + cycFwd c j r < c
          · rw [Nat.mod_eq_of_lt h1] at hstep; rw [cycFwd_eq_sub_of_le (by omega)]; omega
          · have hmod : ((rev r).val + cycFwd c j r) % c = (rev r).val + cycFwd c j r - c := by
              conv_lhs => rw [show (rev r).val + cycFwd c j r = ((rev r).val + cycFwd c j r - c) + c by omega]
              rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [hmod] at hstep; rw [cycFwd_eq_of_gt (by omega)]; omega
        have hfwd_ne2 : cycFwd c r j ≠ 2 := by
          intro h2
          have hj_eq : (r.val + 2) % c = j.val := by rw [← cycFwd_step r j, h2]
          have := r.isLt; have := hnotP_ne r hnr
          have hr13579 : r.val = 1 ∨ r.val = 3 ∨ r.val = 5 ∨ r.val = 7 ∨ r.val = 9 := by omega
          have hj2468 : j.val = 2 ∨ j.val = 4 ∨ j.val = 6 ∨ j.val = 8 := by rcases hjP with h | h | h | h | h <;> omega
          subst hc11
          rcases hr13579 with hr' | hr' | hr' | hr' | hr' <;> rw [hr'] at hj_eq <;> omega
        exact s3_reconnect_1_2 hc3 hinj' hmem' hadj' hmax hxS (fun i => hxNC _) (rev r) (rev j)
          hxr' hxj2' (by omega) (by omega) hPsp hPmem hPlen hPne
          (hPhd.trans (hC'_rev r).symm) (hPlast.trans (hC'_rev j).symm)
          (fun k hk0 hkl q => hPint k hk0 hkl _) hxNP
  exact ⟨h1_iso, h2_cross, h3_gap_port,
    fun p1 p2 hp1 hp2 hp12 P hPsp hPmem hPlen hPne hPhd hPlast hPint hPx =>
      s3_normalized_h4 hc hinj hCmem hCadj hmax hxS hxNC hx_ports p1 p2 hp1 hp2 hp12 P hPsp hPmem hPlen hPne hPhd hPlast hPint hPx⟩

/-- Off-`C` nonsingleton component classification for Section 1.5.4: any nonsingleton component `J`
    of `S \ U` disjoint from `C` forces `c = 11`, attaches only to `{C 8, C 0}`, is an edge or star
    with sole leaf-port in `U`, and contains an edge `[u, v]` joining neighbors of `C 8` and `C 0`. -/
private lemma s3_off_C_nontriv [DecidableEq V] {G : SimpleGraph V} {S : Finset V}
    {c : ℕ} {C : Fin c → V} (h2c : IsTwoConnectedOn G S) (hc : c = 10 ∨ c = 11)
    (hinj : Function.Injective C) (hCmem : ∀ i, C i ∈ S)
    (hCadj : ∀ i : Fin c, G.Adj (C i) (C ⟨(i.val + 1) % c, Nat.mod_lt _ (by omega)⟩))
    (hmax : ∀ L, c < L → ¬ HasCycleIn G S L)
    {x : V} (hxS : x ∈ S) (hxNC : ∀ i : Fin c, x ≠ C i)
    (hx_ports : ∀ i : Fin c, G.Adj x (C i) ↔ i.val = 0 ∨ i.val = 2 ∨ i.val = 4 ∨ i.val = 6 ∨ i.val = 8)
    {J : Finset V}
    (hJ : J ∈ componentsIn G (S \ ({C ⟨0, by omega⟩, C ⟨2, by omega⟩, C ⟨4, by omega⟩, C ⟨6, by omega⟩, C ⟨8, by omega⟩} : Finset V)))
    (hJ2 : 2 ≤ J.card) (hJ_disjC : Disjoint J (Finset.univ.image C)) :
    let U : Finset V := {C ⟨0, by omega⟩, C ⟨2, by omega⟩, C ⟨4, by omega⟩, C ⟨6, by omega⟩, C ⟨8, by omega⟩}
    c = 11 ∧
    (∀ v ∈ J, ∀ w ∈ U, G.Adj v w → w = C ⟨8, by omega⟩ ∨ w = C ⟨0, by omega⟩) ∧
    (J.card = 2 ∨ (3 ≤ J.card ∧ ∃ ctr ∈ J, ∃ w0 ∈ U,
      (∀ u ∈ J.erase ctr, G.Adj ctr u) ∧
      (∀ u ∈ J.erase ctr, ∀ v ∈ J.erase ctr, ¬ G.Adj u v) ∧
      (∀ u ∈ J.erase ctr, ∀ w ∈ U, G.Adj u w ↔ w = w0))) ∧
    (∃ u ∈ J, ∃ v ∈ J, u ≠ v ∧ G.Adj u v ∧ G.Adj (C ⟨8, by omega⟩) u ∧ G.Adj v (C ⟨0, by omega⟩)) := by
  intro U
  let isP : Fin c → Prop := fun i => i.val = 0 ∨ i.val = 2 ∨ i.val = 4 ∨ i.val = 6 ∨ i.val = 8
  obtain ⟨h1_iso, _, _, h4_pp⟩ := s3_normalized_prohibitions h2c hc hinj hCmem hCadj hmax hxS hxNC hx_ports
  have hUsub : U ⊆ S := fun w hw => by
    simp only [U, mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl <;> exact hCmem _
  have hUcard : U.card = 5 := by
    have hne : ∀ a b : Fin c, a.val ≠ b.val → C a ≠ C b := fun a b hab h => hab (congrArg Fin.val (hinj h))
    simp only [U]
    rw [card_insert_of_notMem (by simp [hne]), card_insert_of_notMem (by simp [hne]),
      card_insert_of_notMem (by simp [hne]), card_pair (hne _ _ (by dsimp only; omega))]
  have hxNJ : x ∉ J := by
    intro hxJ
    obtain ⟨v, hv⟩ := card_pos.mp (by rw [card_erase_of_mem hxJ]; omega : 0 < (J.erase x).card)
    obtain ⟨L, hLsp, hLmem, hLne, hLhd, hLlast⟩ := componentsIn_connected hJ x hxJ v (mem_of_mem_erase hv)
    cases L with
    | nil => exact hLne rfl
    | cons a t =>
      cases t with
      | nil => exact (mem_erase.mp hv).1 (hLlast.symm.trans hLhd)
      | cons b t' =>
        have hadj : G.Adj x b := (hLhd : a = x) ▸ (List.isChain_cons_cons.mp hLsp.2).1
        exact h1_iso b (componentsIn_subset hJ (hLmem b (List.mem_cons_of_mem _ List.mem_cons_self))) hadj
  have hU_idx : ∀ w ∈ U, ∃ p : Fin c, isP p ∧ C p = w := fun w hw => by
    simp only [U, mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨0, by omega⟩, Or.inl rfl, rfl⟩
    · exact ⟨⟨2, by omega⟩, Or.inr (Or.inl rfl), rfl⟩
    · exact ⟨⟨4, by omega⟩, Or.inr (Or.inr (Or.inl rfl)), rfl⟩
    · exact ⟨⟨6, by omega⟩, Or.inr (Or.inr (Or.inr (Or.inl rfl))), rfl⟩
    · exact ⟨⟨8, by omega⟩, Or.inr (Or.inr (Or.inr (Or.inr rfl))), rfl⟩
  have hL_char : ∀ L : List V, IsSimplePath G L → (∀ a ∈ L, a ∈ J) → 2 ≤ L.length →
      ∀ hLne : L ≠ [], ∀ w1 ∈ U, ∀ w2 ∈ U, w1 ≠ w2 →
        G.Adj w1 (L.head hLne) → G.Adj w2 (L.getLast hLne) →
        c = 11 ∧ L.length = 2 ∧
          ((w1 = C ⟨8, by omega⟩ ∧ w2 = C ⟨0, by omega⟩) ∨
           (w1 = C ⟨0, by omega⟩ ∧ w2 = C ⟨8, by omega⟩)) := by
    intro L hLsp hLmem hL2 hLne w1 hw1 w2 hw2 hw12 h1 h2
    obtain ⟨p1, hp1P, rfl⟩ := hU_idx w1 hw1
    obtain ⟨p2, hp2P, rfl⟩ := hU_idx w2 hw2
    have hp12 : p1 ≠ p2 := fun h => hw12 (congrArg C h)
    have hLNC : ∀ a ∈ L, ∀ q : Fin c, a ≠ C q := fun a ha q h =>
      Finset.disjoint_left.mp hJ_disjC (hLmem a ha) (h ▸ mem_image_of_mem C (mem_univ q))
    let P := C p1 :: (L ++ [C p2])
    have hPsp : IsSimplePath G P := by
      have hLp2_nd : (L ++ [C p2]).Nodup := by
        rw [List.nodup_append]
        exact ⟨hLsp.1, List.nodup_singleton _, fun a ha b hb heq => by
          rw [List.mem_singleton.mp hb] at heq; exact hLNC a ha p2 heq⟩
      have hLp2_ch : (L ++ [C p2]).IsChain G.Adj := by
        rw [List.isChain_append]
        refine ⟨hLsp.2, List.isChain_singleton _, fun a ha b hb => ?_⟩
        rw [List.getLast?_eq_some_getLast hLne, Option.mem_def, Option.some.injEq] at ha
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb
        rw [← ha, ← hb]; exact h2.symm
      refine ⟨List.nodup_cons.mpr ⟨fun h => by
        rcases List.mem_append.mp h with h' | h'
        · exact hLNC (C p1) h' p1 rfl
        · exact hw12 (List.mem_singleton.mp h'), hLp2_nd⟩, ?_⟩
      cases hLc : L with
      | nil => exact (hLne hLc).elim
      | cons l0 lt =>
        have hl0 : l0 = L.head hLne := by simp [hLc]
        dsimp only [P]; rw [hLc]; rw [hLc] at hLp2_ch
        exact List.isChain_cons_cons.mpr ⟨hl0 ▸ h1, hLp2_ch⟩
    have hPmem : ∀ a ∈ P, a ∈ S := fun a ha => by
      rcases List.mem_cons.mp ha with rfl | ha'
      · exact hCmem p1
      · rcases List.mem_append.mp ha' with h' | h'
        · exact (mem_sdiff.mp (componentsIn_subset hJ (hLmem a h'))).1
        · rw [List.mem_singleton.mp h']; exact hCmem p2
    have hPlast : P.getLast (List.cons_ne_nil _ _) = C p2 := by
      dsimp only [P]; rw [List.getLast_cons (by simp), List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)]; rfl
    have hPint : ∀ k : Fin P.length, 0 < k.val → k.val + 1 < P.length → ∀ q : Fin c, P[k] ≠ C q := by
      rintro ⟨kv, hkv⟩ hk0 hkl q; dsimp only at hk0 hkl
      cases kv with
      | zero => omega
      | succ m =>
        have hm : m < L.length := by simp [P] at hkl; omega
        change (C p1 :: (L ++ [C p2]))[m + 1]'hkv ≠ C q
        rw [List.getElem_cons_succ, List.getElem_append_left hm]
        exact hLNC _ (List.getElem_mem hm) q
    have hPx : ∀ k : Fin P.length, 0 < k.val → k.val + 1 < P.length → P[k] ≠ x := by
      rintro ⟨kv, hkv⟩ hk0 hkl heq; dsimp only at hk0 hkl
      cases kv with
      | zero => omega
      | succ m =>
        have hm : m < L.length := by simp [P] at hkl; omega
        change (C p1 :: (L ++ [C p2]))[m + 1]'hkv = x at heq
        rw [List.getElem_cons_succ, List.getElem_append_left hm] at heq
        exact hxNJ (heq ▸ hLmem _ (List.getElem_mem hm))
    obtain ⟨hc11, hPlen4, h80⟩ := h4_pp p1 p2 hp1P hp2P hp12 P hPsp hPmem (by simp [P]; omega)
      (List.cons_ne_nil _ _) rfl hPlast hPint hPx
    refine ⟨hc11, by simp [P] at hPlen4; omega, ?_⟩
    rcases h80 with ⟨h8, h0⟩ | ⟨h0, h8⟩
    · exact Or.inl ⟨congrArg C (Fin.ext h8), congrArg C (Fin.ext h0)⟩
    · exact Or.inr ⟨congrArg C (Fin.ext h0), congrArg C (Fin.ext h8)⟩
  obtain ⟨wa, hwa, _, _, _, ⟨xa, hxaJ, hwa_adj⟩, _⟩ := comp_has_two_ports h2c hUsub (by omega) hJ
  obtain ⟨x1, hx1J, x2, hx2J, wb, hwb, hx12, hwab, hwa1, hwb2⟩ :=
    comp_nonsingleton_two_attachments_from h2c hUsub (by omega) hJ hJ2 hwa hxaJ hwa_adj
  obtain ⟨L0, hL0sp, hL0mem, hL0ne, hL0hd, hL0last⟩ := componentsIn_connected hJ x1 hx1J x2 hx2J
  have hL0_2 : 2 ≤ L0.length := by
    by_contra hlt
    have hpos := List.length_pos_iff_ne_nil.mpr hL0ne
    have hEq : L0.head hL0ne = L0.getLast hL0ne := by rw [List.head_eq_getElem, List.getLast_eq_getElem]; congr 1; omega
    exact hx12 (hL0hd.symm.trans (hEq.trans hL0last))
  obtain ⟨hc11, hL0eq2, h80⟩ := hL_char L0 hL0sp hL0mem hL0_2 hL0ne wa hwa wb hwb hwab (hL0hd.symm ▸ hwa1) (hL0last.symm ▸ hwb2)
  have hx12_adj : G.Adj x1 x2 := by
    have hst := List.isChain_iff_getElem.mp hL0sp.2 0 (by omega)
    have h0 : L0[0]'(by omega) = x1 := by rw [← List.head_eq_getElem hL0ne, hL0hd]
    have h1 : L0[1]'(by omega) = x2 := by rw [← hL0last, List.getLast_eq_getElem]; congr 1; omega
    rw [h0, h1] at hst; exact hst
  have hex_edge : ∃ u ∈ J, ∃ v ∈ J, u ≠ v ∧ G.Adj u v ∧ G.Adj (C ⟨8, by omega⟩) u ∧ G.Adj v (C ⟨0, by omega⟩) := by
    rcases h80 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨x1, hx1J, x2, hx2J, hx12, hx12_adj, h1 ▸ hwa1, (h2 ▸ hwb2).symm⟩
    · exact ⟨x2, hx2J, x1, hx1J, hx12.symm, hx12_adj.symm, h2 ▸ hwb2, (h1 ▸ hwa1).symm⟩
  have honly80 : ∀ v ∈ J, ∀ w ∈ U, G.Adj v w → w = C ⟨8, by omega⟩ ∨ w = C ⟨0, by omega⟩ := by
    intro v hvJ w hwU hvw
    obtain ⟨y1, hy1J, y2, hy2J, w2, hw2U, hy12, hww2, hw1, hw2⟩ :=
      comp_nonsingleton_two_attachments_from h2c hUsub (by omega) hJ hJ2 hwU hvJ hvw.symm
    obtain ⟨L, hLsp, hLmem, hLne, hLhd, hLlast⟩ := componentsIn_connected hJ y1 hy1J y2 hy2J
    have hL2 : 2 ≤ L.length := by
      by_contra hlt
      have hpos := List.length_pos_iff_ne_nil.mpr hLne
      have hEq : L.head hLne = L.getLast hLne := by rw [List.head_eq_getElem, List.getLast_eq_getElem]; congr 1; omega
      exact hy12 (hLhd.symm.trans (hEq.trans hLlast))
    obtain ⟨_, _, hres⟩ := hL_char L hLsp hLmem hL2 hLne w hwU w2 hw2U hww2 (hLhd.symm ▸ hw1) (hLlast.symm ▸ hw2)
    rcases hres with ⟨h8, _⟩ | ⟨h0, _⟩
    · exact Or.inl h8
    · exact Or.inr h0
  have hshort_port : ∀ L : List V, IsSimplePath G L → (∀ a ∈ L, a ∈ J) → 3 ≤ L.length →
      ∀ h : L ≠ [], ∀ w1 ∈ U, ∀ w2 ∈ U, G.Adj w1 (L.head h) → G.Adj w2 (L.getLast h) → w1 = w2 := by
    intro L hLsp hLmem hL3 hLne w1 hw1 w2 hw2 h1 h2
    by_contra hne
    have ⟨_, hlen2, _⟩ := hL_char L hLsp hLmem (by omega) hLne w1 hw1 w2 hw2 hne h1 h2
    omega
  have hclass := (port_component_classification h2c hUsub (by omega) hJ hshort_port).resolve_left (by omega)
  exact ⟨hc11, honly80, hclass, hex_edge⟩

/-- Long-gap component classification for Section 1.5.4 (when `c = 11`): the component of `S \ U`
    containing `{C 9, C 10}` is either an edge (`card = 2`) or a star (`3 ≤ card`) whose leaves
    all share the sole port `C 0` or `C 8` in `U`. -/
private lemma s3_long_gap_component [DecidableEq V] {G : SimpleGraph V} {S : Finset V}
    {C : Fin 11 → V} (h2c : IsTwoConnectedOn G S)
    (hinj : Function.Injective C) (hCmem : ∀ i, C i ∈ S)
    (hCadj : ∀ i : Fin 11, G.Adj (C i) (C ⟨(i.val + 1) % 11, Nat.mod_lt _ (by omega)⟩))
    (hmax : ∀ L, 11 < L → ¬ HasCycleIn G S L)
    {x : V} (hxS : x ∈ S) (hxNC : ∀ i : Fin 11, x ≠ C i)
    (hx_ports : ∀ i : Fin 11, G.Adj x (C i) ↔ i.val = 0 ∨ i.val = 2 ∨ i.val = 4 ∨ i.val = 6 ∨ i.val = 8) :
    let U : Finset V := {C ⟨0, by omega⟩, C ⟨2, by omega⟩, C ⟨4, by omega⟩, C ⟨6, by omega⟩, C ⟨8, by omega⟩}
    let J := compIn G (S \ U) (C ⟨9, by omega⟩)
    J.card = 2 ∨ (3 ≤ J.card ∧ ∃ ctr ∈ J, ∃ w0 ∈ U,
      (∀ u ∈ J.erase ctr, G.Adj ctr u) ∧
      (∀ u ∈ J.erase ctr, ∀ v ∈ J.erase ctr, ¬ G.Adj u v) ∧
      (∀ u ∈ J.erase ctr, ∀ w ∈ U, G.Adj u w ↔ w = w0)) := by
  intro U J
  let Cset := Finset.univ.image C
  let isP : Fin 11 → Prop := fun i => i.val = 0 ∨ i.val = 2 ∨ i.val = 4 ∨ i.val = 6 ∨ i.val = 8
  obtain ⟨h1_iso, h2_cross, h3_gp, _⟩ :=
    s3_normalized_prohibitions h2c (Or.inr rfl) hinj hCmem hCadj hmax hxS hxNC hx_ports
  have hP_memU : ∀ q : Fin 11, isP q → C q ∈ U := fun q hq => by
    rcases hq with h | h | h | h | h
    · exact (show q = ⟨0, by omega⟩ from Fin.ext h) ▸ mem_insert_self _ _
    · exact (show q = ⟨2, by omega⟩ from Fin.ext h) ▸ mem_insert_of_mem (mem_insert_self _ _)
    · exact (show q = ⟨4, by omega⟩ from Fin.ext h) ▸ mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))
    · exact (show q = ⟨6, by omega⟩ from Fin.ext h) ▸ mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))
    · exact (show q = ⟨8, by omega⟩ from Fin.ext h) ▸ mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))))
  have hCsub : Cset ⊆ S := fun v hv => by obtain ⟨i, _, rfl⟩ := mem_image.mp hv; exact hCmem i
  have hC2 : 2 ≤ Cset.card := by rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin]; omega
  have h910_adj : G.Adj (C ⟨9, by omega⟩) (C ⟨10, by omega⟩) := hCadj ⟨9, by omega⟩
  have h9_sd : C ⟨9, by omega⟩ ∈ S \ U := mem_sdiff.mpr ⟨hCmem _, fun h => by
    simp only [U, mem_insert, mem_singleton] at h
    rcases h with h | h | h | h | h <;> (have := congrArg Fin.val (hinj h); dsimp only at this; omega)⟩
  have h10_sd : C ⟨10, by omega⟩ ∈ S \ U := mem_sdiff.mpr ⟨hCmem _, fun h => by
    simp only [U, mem_insert, mem_singleton] at h
    rcases h with h | h | h | h | h <;> (have := congrArg Fin.val (hinj h); dsimp only at this; omega)⟩
  have hJmem : J ∈ componentsIn G (S \ U) := mem_image_of_mem _ h9_sd
  have h9J : C ⟨9, by omega⟩ ∈ J := mem_filter.mpr ⟨h9_sd, reachableIn_refl h9_sd⟩
  have h10J : C ⟨10, by omega⟩ ∈ J := componentsIn_no_edge_out hJmem h9J h10_sd h910_adj
  have hbranch_char : ∀ (r j0 : Fin 11),
      ((r.val = 9 ∧ j0.val = 0) ∨ (r.val = 10 ∧ j0.val = 8)) →
      ∀ K ∈ componentsIn G (S \ Cset), (∃ z ∈ K, G.Adj (C r) z) →
        K.card = 1 ∧ ∀ z ∈ K, G.Adj z (C r) ∧ G.Adj z (C j0) ∧
          ∀ q : Fin 11, G.Adj z (C q) → q = r ∨ q = j0 := by
    intro r j0 hrj K hK ⟨z0, hz0K, hrz0⟩
    have hnr : ¬ isP r := by
      rcases hrj with ⟨h9, _⟩ | ⟨h10, _⟩ <;> (dsimp only [isP]; omega)
    have hK_path : ∀ z1 ∈ K, ∀ z2 ∈ K, ∀ q : Fin 11, q ≠ r → G.Adj (C r) z1 → G.Adj z2 (C q) →
        z1 = z2 ∧ q = j0 := by
      intro z1 hz1 z2 hz2 q hqr h1 h2
      obtain ⟨L, hLsp, hLmem, hLne, hLhd, hLlast⟩ := componentsIn_connected hK z1 hz1 z2 hz2
      have hLNC : ∀ a ∈ L, ∀ t : Fin 11, a ≠ C t := fun a ha t h =>
        (mem_sdiff.mp (componentsIn_subset hK (hLmem a ha))).2 (h ▸ mem_image_of_mem C (mem_univ t))
      let P := C r :: (L ++ [C q])
      have hPsp : IsSimplePath G P := by
        have hLq_nd : (L ++ [C q]).Nodup := by
          rw [List.nodup_append]
          exact ⟨hLsp.1, List.nodup_singleton _, fun a ha b hb heq => by
            rw [List.mem_singleton.mp hb] at heq; exact hLNC a ha q heq⟩
        have hLq_ch : (L ++ [C q]).IsChain G.Adj := by
          rw [List.isChain_append]
          refine ⟨hLsp.2, List.isChain_singleton _, fun a ha b hb => ?_⟩
          rw [List.getLast?_eq_some_getLast hLne, Option.mem_def, Option.some.injEq] at ha
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb
          rw [← ha, hLlast, ← hb]; exact h2
        refine ⟨List.nodup_cons.mpr ⟨fun h => by
          rcases List.mem_append.mp h with h' | h'
          · exact hLNC (C r) h' r rfl
          · exact hqr (hinj (List.mem_singleton.mp h')).symm, hLq_nd⟩, ?_⟩
        cases hLc : L with
        | nil => exact (hLne hLc).elim
        | cons l0 lt =>
          have hl0 : l0 = z1 := by rw [← hLhd]; simp [hLc]
          dsimp only [P]; rw [hLc]; rw [hLc] at hLq_ch
          exact List.isChain_cons_cons.mpr ⟨hl0 ▸ h1, hLq_ch⟩
      have hPmem : ∀ a ∈ P, a ∈ S := fun a ha => by
        rcases List.mem_cons.mp ha with rfl | ha'
        · exact hCmem r
        · rcases List.mem_append.mp ha' with h' | h'
          · exact (mem_sdiff.mp (componentsIn_subset hK (hLmem a h'))).1
          · rw [List.mem_singleton.mp h']; exact hCmem q
      have hPlast : P.getLast (List.cons_ne_nil _ _) = C q := by
        dsimp only [P]; rw [List.getLast_cons (by simp), List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)]; rfl
      have hPint : ∀ k : Fin P.length, 0 < k.val → k.val + 1 < P.length → ∀ t : Fin 11, P[k] ≠ C t := by
        rintro ⟨kv, hkv⟩ hk0 hkl t; dsimp only at hk0 hkl
        cases kv with
        | zero => omega
        | succ m =>
          have hm : m < L.length := by simp [P] at hkl; omega
          change (C r :: (L ++ [C q]))[m + 1]'hkv ≠ C t
          rw [List.getElem_cons_succ, List.getElem_append_left hm]
          exact hLNC _ (List.getElem_mem hm) t
      have hLpos := List.length_pos_iff_ne_nil.mpr hLne
      by_cases hqP : isP q
      · obtain ⟨_, hPlen3, hres⟩ := h3_gp r q hnr hqP P hPsp hPmem (by simp [P]; omega)
          (List.cons_ne_nil _ _) rfl hPlast hPint
        have hL1 : L.length = 1 := by simp [P] at hPlen3; omega
        have hz12 : z1 = z2 := by
          rw [← hLhd, ← hLlast, List.head_eq_getElem, List.getLast_eq_getElem]; congr 1; omega
        have hqj : q = j0 := by
          apply Fin.ext
          rcases hrj with ⟨h9, h0⟩ | ⟨h10, h8⟩ <;> rcases hres with ⟨h9', h0'⟩ | ⟨h10', h8'⟩ <;> omega
        exact ⟨hz12, hqj⟩
      · have ⟨hPlen2, _⟩ := h2_cross r q hnr hqP hqr.symm P hPsp hPmem (by simp [P])
          (List.cons_ne_nil _ _) rfl hPlast hPint
        simp [P] at hPlen2; exact (hLne hPlen2).elim
    have hK1 : K.card = 1 := by
      by_contra hne1
      have hK2 : 2 ≤ K.card := by have := card_pos.mpr (componentsIn_nonempty hK); omega
      obtain ⟨x1, hx1, x2, hx2, w2, hw2C, hx12, hne_w, h1, h2⟩ :=
        comp_nonsingleton_two_attachments_from h2c hCsub hC2 hK hK2 (mem_image_of_mem C (mem_univ r)) hz0K hrz0
      obtain ⟨q, _, rfl⟩ := mem_image.mp hw2C
      have hqr : q ≠ r := fun h => hne_w (congrArg C h.symm)
      exact hx12 (hK_path x1 hx1 x2 hx2 q hqr h1 h2.symm).1
    have hKeq : K = {z0} := by
      obtain ⟨a, ha⟩ := card_eq_one.mp hK1
      have : z0 = a := mem_singleton.mp (ha ▸ hz0K)
      rw [ha, this]
    obtain ⟨w1, hw1C, w2, hw2C, hw12, ⟨a1, ha1, h1⟩, ⟨a2, ha2, h2⟩⟩ := comp_has_two_ports h2c hCsub hC2 hK
    have ha1z : a1 = z0 := mem_singleton.mp (hKeq ▸ ha1)
    have ha2z : a2 = z0 := mem_singleton.mp (hKeq ▸ ha2)
    rw [ha1z] at h1; rw [ha2z] at h2
    obtain ⟨q, hqr, hqz⟩ : ∃ q : Fin 11, q ≠ r ∧ G.Adj z0 (C q) := by
      by_cases h1r : w1 = C r
      · obtain ⟨q, _, rfl⟩ := mem_image.mp hw2C
        exact ⟨q, fun h => hw12 (h1r.trans (congrArg C h.symm)), h2.symm⟩
      · obtain ⟨q, _, rfl⟩ := mem_image.mp hw1C
        exact ⟨q, fun h => h1r (congrArg C h), h1.symm⟩
    have hqj0 : q = j0 := (hK_path z0 hz0K z0 hz0K q hqr hrz0 hqz).2
    refine ⟨hK1, fun z hz => ?_⟩
    have hzz0 : z = z0 := mem_singleton.mp (hKeq ▸ hz)
    rw [hzz0]
    refine ⟨hrz0.symm, hqj0 ▸ hqz, fun t ht => ?_⟩
    by_cases htr : t = r
    · exact Or.inl htr
    · exact Or.inr (hK_path z0 hz0K z0 hz0K t htr hrz0 ht).2
  have hJ_desc : ∀ z ∈ J, z = C ⟨9, by omega⟩ ∨ z = C ⟨10, by omega⟩ ∨
      (z ∉ Cset ∧ ((G.Adj z (C ⟨9, by omega⟩) ∧ ∀ t : Fin 11, G.Adj z (C t) → t.val = 9 ∨ t.val = 0) ∨
        (G.Adj z (C ⟨10, by omega⟩) ∧ ∀ t : Fin 11, G.Adj z (C t) → t.val = 10 ∨ t.val = 8)) ∧
        ∀ w ∈ S \ Cset, ¬ G.Adj z w) := by
    intro z hzJ
    by_cases hzC : z ∈ Cset
    · obtain ⟨q, _, rfl⟩ := mem_image.mp hzC
      have hnq : ¬ isP q := fun hqP => (mem_sdiff.mp (componentsIn_subset hJmem hzJ)).2 (hP_memU q hqP)
      by_cases hq9 : q.val = 9
      · exact Or.inl (congrArg C (Fin.ext hq9))
      · by_cases hq10 : q.val = 10
        · exact Or.inr (Or.inl (congrArg C (Fin.ext hq10)))
        · exfalso
          obtain ⟨L, hLsp, hLmem, hLne, hLhd, hLlast⟩ := componentsIn_connected hJmem (C q) hzJ (C ⟨9, by omega⟩) h9J
          obtain ⟨P, hPsp, hPsub, hPlen, hPne, hPhdA, hPlastB, hPint⟩ :=
            trim_path_between_disjoint (A := {C q}) (B := Cset.erase (C q))
              (Finset.disjoint_singleton_left.mpr (notMem_erase _ _)) hLsp hLne
              (hLhd ▸ mem_singleton_self _)
              (hLlast ▸ mem_erase.mpr ⟨fun h => hq9 (congrArg Fin.val (hinj h)).symm, mem_image_of_mem C (mem_univ _)⟩)
          have hPhd' : P.head hPne = C q := mem_singleton.mp hPhdA
          obtain ⟨t, _, ht⟩ := mem_image.mp (mem_of_mem_erase hPlastB)
          have hqt : q ≠ t := fun h => (mem_erase.mp hPlastB).1 (ht.symm.trans (congrArg C h.symm))
          have hnt : ¬ isP t := fun htP =>
            (mem_sdiff.mp (componentsIn_subset hJmem (hLmem _ (hPsub _ (List.getLast_mem hPne))))).2 (ht ▸ hP_memU t htP)
          have hPint' : ∀ k : Fin P.length, 0 < k.val → k.val + 1 < P.length → ∀ s : Fin 11, P[k] ≠ C s := by
            intro k hk0 hkl s heq
            have ⟨hNA, hNB⟩ := hPint k hk0 hkl
            by_cases hsq : C s = C q
            · exact hNA (mem_singleton.mpr (heq.trans hsq))
            · exact hNB (heq ▸ mem_erase.mpr ⟨hsq, mem_image_of_mem C (mem_univ s)⟩)
          have ⟨_, h910⟩ := h2_cross q t hnq hnt hqt P hPsp
            (fun a ha => (mem_sdiff.mp (componentsIn_subset hJmem (hLmem a (hPsub a ha)))).1)
            hPlen hPne hPhd' ht.symm hPint'
          omega
    · right; right
      obtain ⟨L, hLsp, hLmem, hLne, hLhd, hLlast⟩ := componentsIn_connected hJmem z hzJ (C ⟨9, by omega⟩) h9J
      obtain ⟨P, hPsp, hPsub, _, hPne, hPhd, hPlast, hPdrop⟩ :=
        trim_path_first_hit hLsp hLne (T := Cset) (hLlast ▸ mem_image_of_mem C (mem_univ _))
      have hP2 : 2 ≤ P.length := by
        by_contra hlt
        have hpos := List.length_pos_iff_ne_nil.mpr hPne
        have hEq : P.head hPne = P.getLast hPne := by rw [List.head_eq_getElem, List.getLast_eq_getElem]; congr 1; omega
        exact hzC (hLhd ▸ hPhd ▸ hEq ▸ hPlast)
      obtain ⟨r, _, hr⟩ := mem_image.mp hPlast
      have hnr : ¬ isP r := fun hrP =>
        (mem_sdiff.mp (componentsIn_subset hJmem (hLmem _ (hPsub _ (List.getLast_mem hPne))))).2 (hr ▸ hP_memU r hrP)
      have hrJ : C r ∈ J := hr ▸ hLmem _ (hPsub _ (List.getLast_mem hPne))
      have hz_sdC : z ∈ S \ Cset := mem_sdiff.mpr ⟨(mem_sdiff.mp (componentsIn_subset hJmem hzJ)).1, hzC⟩
      let K := compIn G (S \ Cset) z
      have hKmem : K ∈ componentsIn G (S \ Cset) := mem_image_of_mem _ hz_sdC
      have hzK : z ∈ K := mem_filter.mpr ⟨hz_sdC, reachableIn_refl hz_sdC⟩
      have hdrop_K : ∀ i (hi : i < P.dropLast.length), P.dropLast[i]'hi ∈ K := by
        intro i
        induction i with
        | zero => intro hi; rw [List.getElem_dropLast, ← List.head_eq_getElem hPne, hPhd, hLhd]; exact hzK
        | succ m ih =>
          intro hi
          have hprev := ih (by omega)
          have hcur_S : P.dropLast[m + 1]'hi ∈ S :=
            (mem_sdiff.mp (componentsIn_subset hJmem (hLmem _ (hPsub _ (List.mem_of_mem_dropLast (List.getElem_mem hi)))))).1
          have hcur_NC : P.dropLast[m + 1]'hi ∉ Cset := hPdrop _ (List.getElem_mem hi)
          have hadj : G.Adj (P.dropLast[m]'(by omega)) (P.dropLast[m + 1]'hi) := by
            rw [List.getElem_dropLast, List.getElem_dropLast]
            exact List.isChain_iff_getElem.mp hPsp.2 m (by rw [List.length_dropLast] at hi; omega)
          exact componentsIn_no_edge_out hKmem hprev (mem_sdiff.mpr ⟨hcur_S, hcur_NC⟩) hadj
      have hpen_lt : P.length - 2 < P.dropLast.length := by rw [List.length_dropLast]; omega
      let pen := P.dropLast[P.length - 2]'hpen_lt
      have hpenK : pen ∈ K := hdrop_K (P.length - 2) hpen_lt
      have hpen_adj : G.Adj (C r) pen := by
        have hst := List.isChain_iff_getElem.mp hPsp.2 (P.length - 2) (by omega)
        have h1 : P[P.length - 2]'(by omega) = pen := by dsimp only [pen]; rw [List.getElem_dropLast]
        have h2 : P[P.length - 2 + 1]'(by omega) = C r := by rw [hr, List.getLast_eq_getElem]; congr 1; omega
        rw [h1, h2] at hst; exact hst.symm
      have hr910 : r.val = 9 ∨ r.val = 10 := by
        by_contra hnot
        obtain ⟨L2, hL2sp, hL2mem, hL2ne, hL2hd, hL2last⟩ := componentsIn_connected hJmem (C r) hrJ (C ⟨9, by omega⟩) h9J
        obtain ⟨P2, hP2sp, hP2sub, hP2len, hP2ne, hP2hdA, hP2lastB, hP2int⟩ :=
          trim_path_between_disjoint (A := {C r}) (B := Cset.erase (C r))
            (Finset.disjoint_singleton_left.mpr (notMem_erase _ _)) hL2sp hL2ne
            (hL2hd ▸ mem_singleton_self _)
            (hL2last ▸ mem_erase.mpr ⟨fun h => hnot (Or.inl (congrArg Fin.val (hinj h)).symm), mem_image_of_mem C (mem_univ _)⟩)
        obtain ⟨t, _, ht⟩ := mem_image.mp (mem_of_mem_erase hP2lastB)
        have hrt : r ≠ t := fun h => (mem_erase.mp hP2lastB).1 (ht.symm.trans (congrArg C h.symm))
        have hnt : ¬ isP t := fun htP =>
          (mem_sdiff.mp (componentsIn_subset hJmem (hL2mem _ (hP2sub _ (List.getLast_mem hP2ne))))).2 (ht ▸ hP_memU t htP)
        have hP2int' : ∀ k : Fin P2.length, 0 < k.val → k.val + 1 < P2.length → ∀ s : Fin 11, P2[k] ≠ C s := by
          intro k hk0 hkl s heq
          have ⟨hNA, hNB⟩ := hP2int k hk0 hkl
          by_cases hsr : C s = C r
          · exact hNA (mem_singleton.mpr (heq.trans hsr))
          · exact hNB (heq ▸ mem_erase.mpr ⟨hsr, mem_image_of_mem C (mem_univ s)⟩)
        have ⟨_, h910⟩ := h2_cross r t hnr hnt hrt P2 hP2sp
          (fun a ha => (mem_sdiff.mp (componentsIn_subset hJmem (hL2mem a (hP2sub a ha)))).1)
          hP2len hP2ne (mem_singleton.mp hP2hdA) ht.symm hP2int'
        omega
      rcases hr910 with hr9 | hr10
      · have hreq : r = ⟨9, by omega⟩ := Fin.ext hr9
        obtain ⟨hK1, hKall⟩ := hbranch_char r ⟨0, by omega⟩ (Or.inl ⟨hr9, rfl⟩) K hKmem ⟨pen, hpenK, hpen_adj⟩
        obtain ⟨h9a, _, hall⟩ := hKall z hzK
        have hKeq : K = {z} := by
          obtain ⟨a, ha⟩ := card_eq_one.mp hK1; have hza : z = a := mem_singleton.mp (ha ▸ hzK); rw [ha, hza]
        refine ⟨hzC, Or.inl ⟨hreq ▸ h9a, fun t ht => ?_⟩, fun w hw hzw => ?_⟩
        · rcases hall t ht with rfl | rfl; exact Or.inl hr9; exact Or.inr rfl
        · exact hzw.ne (mem_singleton.mp (hKeq ▸ componentsIn_no_edge_out hKmem hzK hw hzw)).symm
      · have hreq : r = ⟨10, by omega⟩ := Fin.ext hr10
        obtain ⟨hK1, hKall⟩ := hbranch_char r ⟨8, by omega⟩ (Or.inr ⟨hr10, rfl⟩) K hKmem ⟨pen, hpenK, hpen_adj⟩
        obtain ⟨h10a, _, hall⟩ := hKall z hzK
        have hKeq : K = {z} := by
          obtain ⟨a, ha⟩ := card_eq_one.mp hK1; have hza : z = a := mem_singleton.mp (ha ▸ hzK); rw [ha, hza]
        refine ⟨hzC, Or.inr ⟨hreq ▸ h10a, fun t ht => ?_⟩, fun w hw hzw => ?_⟩
        · rcases hall t ht with rfl | rfl; exact Or.inl hr10; exact Or.inr rfl
        · exact hzw.ne (mem_singleton.mp (hKeq ▸ componentsIn_no_edge_out hKmem hzK hw hzw)).symm
  -- Step 3: Cannot have BOTH a branch at `C 9` and a branch at `C 10` (gives a 13-cycle!).
  have hno_both_branches : ∀ z1 ∈ J, ∀ z2 ∈ J, z1 ∉ Cset → z2 ∉ Cset →
      G.Adj z1 (C ⟨9, by omega⟩) → G.Adj z2 (C ⟨10, by omega⟩) → False := by
    intro z1 hz1 z2 hz2 hz1NC hz2NC h1 h2
    have hz1_sd : z1 ∈ S \ Cset := mem_sdiff.mpr ⟨(mem_sdiff.mp (componentsIn_subset hJmem hz1)).1, hz1NC⟩
    have hz2_sd : z2 ∈ S \ Cset := mem_sdiff.mpr ⟨(mem_sdiff.mp (componentsIn_subset hJmem hz2)).1, hz2NC⟩
    have ⟨_, hz1_0, hz1_only⟩ := (hbranch_char ⟨9, by omega⟩ ⟨0, by omega⟩ (Or.inl ⟨rfl, rfl⟩)
      (compIn G (S \ Cset) z1) (mem_image_of_mem _ hz1_sd)
      ⟨z1, mem_filter.mpr ⟨hz1_sd, reachableIn_refl hz1_sd⟩, h1.symm⟩).2 z1 (mem_filter.mpr ⟨hz1_sd, reachableIn_refl hz1_sd⟩)
    have ⟨_, hz2_8, _⟩ := (hbranch_char ⟨10, by omega⟩ ⟨8, by omega⟩ (Or.inr ⟨rfl, rfl⟩)
      (compIn G (S \ Cset) z2) (mem_image_of_mem _ hz2_sd)
      ⟨z2, mem_filter.mpr ⟨hz2_sd, reachableIn_refl hz2_sd⟩, h2.symm⟩).2 z2 (mem_filter.mpr ⟨hz2_sd, reachableIn_refl hz2_sd⟩)
    have hz12 : z1 ≠ z2 := fun heq => by
      have h := hz1_only ⟨10, by omega⟩ (heq ▸ h2)
      rcases h with h | h <;> (have hv := congrArg Fin.val h; dsimp only at hv; omega)
    let P_top : List V := [C ⟨0, by omega⟩, C ⟨1, by omega⟩, C ⟨2, by omega⟩, C ⟨3, by omega⟩,
      C ⟨4, by omega⟩, C ⟨5, by omega⟩, C ⟨6, by omega⟩, C ⟨7, by omega⟩, C ⟨8, by omega⟩]
    let P_bot : List V := [C ⟨0, by omega⟩, z1, C ⟨9, by omega⟩, C ⟨10, by omega⟩, z2, C ⟨8, by omega⟩]
    have hCne : ∀ a b : Fin 11, a.val ≠ b.val → C a ≠ C b := fun a b hab h => hab (congrArg Fin.val (hinj h))
    have hNC : ∀ z, z ∉ Cset → ∀ q : Fin 11, z ≠ C q := fun z hz q h => hz (h ▸ mem_image_of_mem C (mem_univ q))
    have hPt_sp : IsSimplePath G P_top :=
      ⟨by simp [P_top, hCne],
        List.isChain_cons_cons.mpr ⟨hCadj ⟨0, by omega⟩, List.isChain_cons_cons.mpr ⟨hCadj ⟨1, by omega⟩,
        List.isChain_cons_cons.mpr ⟨hCadj ⟨2, by omega⟩, List.isChain_cons_cons.mpr ⟨hCadj ⟨3, by omega⟩,
        List.isChain_cons_cons.mpr ⟨hCadj ⟨4, by omega⟩, List.isChain_cons_cons.mpr ⟨hCadj ⟨5, by omega⟩,
        List.isChain_cons_cons.mpr ⟨hCadj ⟨6, by omega⟩, List.isChain_cons_cons.mpr ⟨hCadj ⟨7, by omega⟩,
        List.isChain_singleton _⟩⟩⟩⟩⟩⟩⟩⟩⟩
    have hPb_sp : IsSimplePath G P_bot :=
      ⟨by simp [P_bot, hCne, hNC z1 hz1NC, hNC z2 hz2NC, (hNC z1 hz1NC _).symm, (hNC z2 hz2NC _).symm, hz12],
        List.isChain_cons_cons.mpr ⟨hz1_0.symm, List.isChain_cons_cons.mpr ⟨h1,
        List.isChain_cons_cons.mpr ⟨h910_adj, List.isChain_cons_cons.mpr ⟨h2.symm,
        List.isChain_cons_cons.mpr ⟨hz2_8, List.isChain_singleton _⟩⟩⟩⟩⟩⟩
    have hPt_mem : ∀ a ∈ P_top, a ∈ S := fun a ha => by
      simp only [P_top, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact hCmem _
    have hPb_mem : ∀ a ∈ P_bot, a ∈ S := fun a ha => by
      simp only [P_bot, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hCmem _
      · exact (mem_sdiff.mp hz1_sd).1
      · exact hCmem _
      · exact hCmem _
      · exact (mem_sdiff.mp hz2_sd).1
      · exact hCmem _
    have hdisj : ∀ (i : Fin P_top.length) (j : Fin P_bot.length),
        0 < j.val → j.val + 1 < P_bot.length → P_top[i] ≠ P_bot[j] := by
      rintro ⟨iv, hiv⟩ ⟨jv, hjv⟩ hj0 hjl
      dsimp only at hj0 hjl
      have htop_mem : P_top[iv]'hiv ∈ ({C ⟨0, by omega⟩, C ⟨1, by omega⟩, C ⟨2, by omega⟩, C ⟨3, by omega⟩,
          C ⟨4, by omega⟩, C ⟨5, by omega⟩, C ⟨6, by omega⟩, C ⟨7, by omega⟩, C ⟨8, by omega⟩} : Finset V) := by
        have hm := List.getElem_mem hiv
        simp only [P_top, List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with h | h | h | h | h | h | h | h | h <;> (rw [h]; simp)
      cases jv with
      | zero => omega
      | succ m =>
        cases m with
        | zero =>
          change P_top[iv]'hiv ≠ z1; intro h; rw [h] at htop_mem
          simp only [mem_insert, mem_singleton] at htop_mem
          rcases htop_mem with h' | h' | h' | h' | h' | h' | h' | h' | h' <;> exact hNC z1 hz1NC _ h'
        | succ n =>
          cases n with
          | zero =>
            change P_top[iv]'hiv ≠ C ⟨9, by omega⟩; intro h; rw [h] at htop_mem
            simp only [mem_insert, mem_singleton] at htop_mem
            rcases htop_mem with h' | h' | h' | h' | h' | h' | h' | h' | h' <;> exact hCne _ _ (by dsimp only; omega) h'
          | succ p =>
            cases p with
            | zero =>
              change P_top[iv]'hiv ≠ C ⟨10, by omega⟩; intro h; rw [h] at htop_mem
              simp only [mem_insert, mem_singleton] at htop_mem
              rcases htop_mem with h' | h' | h' | h' | h' | h' | h' | h' | h' <;> exact hCne _ _ (by dsimp only; omega) h'
            | succ q =>
              cases q with
              | zero =>
                change P_top[iv]'hiv ≠ z2; intro h; rw [h] at htop_mem
                simp only [mem_insert, mem_singleton] at htop_mem
                rcases htop_mem with h' | h' | h' | h' | h' | h' | h' | h' | h' <;> exact hNC z2 hz2NC _ h'
              | succ _ => simp [P_bot] at hjl; omega
    have hcyc := HasCycleIn.of_two_simplePaths hPt_sp hPb_sp hPt_mem hPb_mem
      (by simp [P_top]) (by simp [P_bot]) (List.cons_ne_nil _ _) (List.cons_ne_nil _ _) rfl rfl hdisj
    exact hmax _ (by simp [P_top, P_bot]) hcyc
  -- Step 4: Finish! Either `J = {C 9, C 10}` (`card = 2`) or a star centered at `C 9` or `C 10`.
  by_cases hJ2 : J.card = 2
  · exact Or.inl hJ2
  right
  have hne910 : C ⟨9, by omega⟩ ≠ C ⟨10, by omega⟩ := fun h => by
    have := congrArg Fin.val (hinj h); dsimp only at this; omega
  have hJ3 : 3 ≤ J.card := by
    have hsub : ({C ⟨9, by omega⟩, C ⟨10, by omega⟩} : Finset V) ⊆ J := fun a ha => by
      rcases mem_insert.mp ha with rfl | h; exact h9J; rw [mem_singleton.mp h]; exact h10J
    have := card_le_card hsub; rw [card_pair hne910] at this; omega
  have hrem : 0 < ((J.erase (C ⟨9, by omega⟩)).erase (C ⟨10, by omega⟩)).card := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hne910.symm, h10J⟩), card_erase_of_mem h9J]; omega
  obtain ⟨z0, hz0⟩ := card_pos.mp hrem
  have hz0_10 := (mem_erase.mp hz0).1
  have hz0_9 := (mem_erase.mp (mem_of_mem_erase hz0)).1
  have hz0J := mem_of_mem_erase (mem_of_mem_erase hz0)
  have hz0_desc := ((hJ_desc z0 hz0J).resolve_left hz0_9).resolve_left hz0_10
  rcases hz0_desc.2.1 with ⟨hz0_adj9, _⟩ | ⟨hz0_adj10, _⟩
  · -- Branch at `C 9`: center is `C 9`, sole leaf-port is `C 0`.
    have hz0_sd : z0 ∈ S \ Cset := mem_sdiff.mpr ⟨(mem_sdiff.mp (componentsIn_subset hJmem hz0J)).1, hz0_desc.1⟩
    have hz0_0 : G.Adj z0 (C ⟨0, by omega⟩) :=
      ((hbranch_char ⟨9, by omega⟩ ⟨0, by omega⟩ (Or.inl ⟨rfl, rfl⟩)
        (compIn G (S \ Cset) z0) (mem_image_of_mem _ hz0_sd)
        ⟨z0, mem_filter.mpr ⟨hz0_sd, reachableIn_refl hz0_sd⟩, hz0_adj9.symm⟩).2 z0
        (mem_filter.mpr ⟨hz0_sd, reachableIn_refl hz0_sd⟩)).2.1
    let C' : Fin 11 → V := fun i => if i.val = 10 then z0 else C i
    have hC'inj : Function.Injective C' := by
      intro i j heq; dsimp only [C'] at heq
      split_ifs at heq with hi hj hj
      · exact Fin.ext (by omega)
      · exact (hz0_desc.1 (heq ▸ mem_image_of_mem C (mem_univ j))).elim
      · exact (hz0_desc.1 (heq.symm ▸ mem_image_of_mem C (mem_univ i))).elim
      · exact hinj heq
    have hC'mem : ∀ i, C' i ∈ S := fun i => by
      dsimp only [C']; split_ifs; exact (mem_sdiff.mp hz0_sd).1; exact hCmem i
    have hC'adj : ∀ i : Fin 11, G.Adj (C' i) (C' ⟨(i.val + 1) % 11, Nat.mod_lt _ (by omega)⟩) := by
      intro i; dsimp only [C']
      split_ifs with h1 h2 h2
      · exfalso; omega
      · have h0 : (⟨(i.val + 1) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) = ⟨0, by omega⟩ :=
          Fin.ext (by dsimp only; rw [h1])
        rw [h0]; exact hz0_0
      · have h9 : i = ⟨9, by omega⟩ := Fin.ext (by have := i.isLt; change (i.val + 1) % 11 = 10 at h2; dsimp only; omega)
        rw [h9]; exact hz0_adj9.symm
      · exact hCadj i
    have hxNC' : ∀ i : Fin 11, x ≠ C' i := fun i => by
      dsimp only [C']; split_ifs with hi
      · intro hxz; exact h1_iso (C ⟨9, by omega⟩) h9_sd (hxz ▸ hz0_adj9)
      · exact hxNC i
    have hx_ports' : ∀ i : Fin 11, G.Adj x (C' i) ↔ i.val = 0 ∨ i.val = 2 ∨ i.val = 4 ∨ i.val = 6 ∨ i.val = 8 := by
      intro i; dsimp only [C']; split_ifs with hi
      · constructor
        · intro hxz; exact (h1_iso z0 (componentsIn_subset hJmem hz0J) hxz).elim
        · omega
      · exact hx_ports i
    obtain ⟨_, _, h3_gp', _⟩ :=
      s3_normalized_prohibitions h2c (Or.inr rfl) hC'inj hC'mem hC'adj hmax hxS hxNC' hx_ports'
    have h10_sole0 : ∀ w ∈ U, G.Adj (C ⟨10, by omega⟩) w ↔ w = C ⟨0, by omega⟩ := by
      intro w hwU
      constructor
      · intro h10w
        by_contra hne0
        obtain ⟨j, hjP, hjw⟩ : ∃ j : Fin 11, (j.val = 2 ∨ j.val = 4 ∨ j.val = 6 ∨ j.val = 8) ∧ C' j = w := by
          simp only [U, mem_insert, mem_singleton] at hwU
          rcases hwU with rfl | rfl | rfl | rfl | rfl
          · exact (hne0 rfl).elim
          · exact ⟨⟨2, by omega⟩, Or.inl rfl, rfl⟩
          · exact ⟨⟨4, by omega⟩, Or.inr (Or.inl rfl), rfl⟩
          · exact ⟨⟨6, by omega⟩, Or.inr (Or.inr (Or.inl rfl)), rfl⟩
          · exact ⟨⟨8, by omega⟩, Or.inr (Or.inr (Or.inr rfl)), rfl⟩
        have h10NC' : ∀ q : Fin 11, C ⟨10, by omega⟩ ≠ C' q := fun q => by
          dsimp only [C']; split_ifs with hq
          · exact Ne.symm hz0_10
          · exact fun h => hq (congrArg Fin.val (hinj h)).symm
        have h9j : C' ⟨9, by omega⟩ ≠ C' j := fun h => by
          have := congrArg Fin.val (hC'inj h); dsimp only at this; omega
        have hPsp : IsSimplePath G [C' ⟨9, by omega⟩, C ⟨10, by omega⟩, C' j] :=
          ⟨by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
              exact ⟨⟨(h10NC' ⟨9, by omega⟩).symm, h9j⟩, h10NC' j⟩,
            List.isChain_cons_cons.mpr ⟨h910_adj, List.isChain_cons_cons.mpr ⟨hjw ▸ h10w, List.isChain_singleton _⟩⟩⟩
        have hPmem : ∀ a ∈ [C' ⟨9, by omega⟩, C ⟨10, by omega⟩, C' j], a ∈ S := fun a ha => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl | rfl; exact hC'mem _; exact hCmem _; exact hC'mem _
        have hPint : ∀ k : Fin [C' ⟨9, by omega⟩, C ⟨10, by omega⟩, C' j].length,
            0 < k.val → k.val + 1 < [C' ⟨9, by omega⟩, C ⟨10, by omega⟩, C' j].length →
            ∀ q : Fin 11, [C' ⟨9, by omega⟩, C ⟨10, by omega⟩, C' j][k] ≠ C' q := by
          rintro ⟨kv, hkv⟩ hk0 hkl q; dsimp only at hk0 hkl
          cases kv with | zero => omega | succ m => cases m with | zero => exact h10NC' q | succ _ => simp at hkl; omega
        have ⟨_, _, hres⟩ := h3_gp' ⟨9, by omega⟩ j (by simp) (by rcases hjP with h | h | h | h <;> simp [h])
          [C' ⟨9, by omega⟩, C ⟨10, by omega⟩, C' j] hPsp hPmem (by simp) (List.cons_ne_nil _ _) rfl rfl hPint
        rcases hres with ⟨_, h0⟩ | ⟨h10, _⟩ <;> dsimp only at * <;> omega
      · rintro rfl; convert hCadj ⟨10, by omega⟩ using 2; exact Fin.ext (by dsimp only)
    refine ⟨hJ3, C ⟨9, by omega⟩, h9J, C ⟨0, by omega⟩, mem_insert_self _ _, ?_, ?_, ?_⟩
    · intro u hu
      have hu9 := (mem_erase.mp hu).1; have huJ := mem_of_mem_erase hu
      rcases (hJ_desc u huJ).resolve_left hu9 with rfl | ⟨huNC, hbr, _⟩
      · exact h910_adj
      · rcases hbr with ⟨hu9_adj, _⟩ | ⟨hu10_adj, _⟩
        · exact hu9_adj.symm
        · exact (hno_both_branches z0 hz0J u huJ hz0_desc.1 huNC hz0_adj9 hu10_adj).elim
    · intro u hu v hv huv
      have hu9 := (mem_erase.mp hu).1; have huJ := mem_of_mem_erase hu
      have hv9 := (mem_erase.mp hv).1; have hvJ := mem_of_mem_erase hv
      rcases (hJ_desc u huJ).resolve_left hu9 with rfl | ⟨huNC, hbr_u, hu_noS⟩
      · rcases (hJ_desc v hvJ).resolve_left hv9 with hv10 | ⟨hvNC, hbr_v, _⟩
        · exact huv.ne hv10.symm
        · rcases hbr_v with ⟨_, hv_only⟩ | ⟨hv10_adj, _⟩
          · have h := hv_only ⟨10, by omega⟩ huv.symm; dsimp only at h; omega
          · exact hno_both_branches z0 hz0J v hvJ hz0_desc.1 hvNC hz0_adj9 hv10_adj
      · rcases (hJ_desc v hvJ).resolve_left hv9 with rfl | ⟨hvNC, _, _⟩
        · rcases hbr_u with ⟨_, hu_only⟩ | ⟨hu10_adj, _⟩
          · have h := hu_only ⟨10, by omega⟩ huv; dsimp only at h; omega
          · exact hno_both_branches z0 hz0J u huJ hz0_desc.1 huNC hz0_adj9 hu10_adj
        · exact hu_noS v (mem_sdiff.mpr ⟨(mem_sdiff.mp (componentsIn_subset hJmem hvJ)).1, hvNC⟩) huv
    · intro u hu w hwU
      have hu9 := (mem_erase.mp hu).1; have huJ := mem_of_mem_erase hu
      rcases (hJ_desc u huJ).resolve_left hu9 with rfl | ⟨huNC, hbr, _⟩
      · exact h10_sole0 w hwU
      · rcases hbr with ⟨hu9_adj, hu_only⟩ | ⟨hu10_adj, _⟩
        · have hu_sd : u ∈ S \ Cset := mem_sdiff.mpr ⟨(mem_sdiff.mp (componentsIn_subset hJmem huJ)).1, huNC⟩
          have hu_0 : G.Adj u (C ⟨0, by omega⟩) :=
            ((hbranch_char ⟨9, by omega⟩ ⟨0, by omega⟩ (Or.inl ⟨rfl, rfl⟩)
              (compIn G (S \ Cset) u) (mem_image_of_mem _ hu_sd)
              ⟨u, mem_filter.mpr ⟨hu_sd, reachableIn_refl hu_sd⟩, hu9_adj.symm⟩).2 u
              (mem_filter.mpr ⟨hu_sd, reachableIn_refl hu_sd⟩)).2.1
          constructor
          · intro huw
            simp only [U, mem_insert, mem_singleton] at hwU
            rcases hwU with rfl | rfl | rfl | rfl | rfl
            · rfl
            · have := hu_only ⟨2, by omega⟩ huw; dsimp only at this; omega
            · have := hu_only ⟨4, by omega⟩ huw; dsimp only at this; omega
            · have := hu_only ⟨6, by omega⟩ huw; dsimp only at this; omega
            · have := hu_only ⟨8, by omega⟩ huw; dsimp only at this; omega
          · intro hweq; rw [hweq]; exact hu_0
        · exact (hno_both_branches z0 hz0J u huJ hz0_desc.1 huNC hz0_adj9 hu10_adj).elim
  · -- Branch at `C 10`: center is `C 10`, sole leaf-port is `C 8`.
    have hz0_sd : z0 ∈ S \ Cset := mem_sdiff.mpr ⟨(mem_sdiff.mp (componentsIn_subset hJmem hz0J)).1, hz0_desc.1⟩
    have hz0_8 : G.Adj z0 (C ⟨8, by omega⟩) :=
      ((hbranch_char ⟨10, by omega⟩ ⟨8, by omega⟩ (Or.inr ⟨rfl, rfl⟩)
        (compIn G (S \ Cset) z0) (mem_image_of_mem _ hz0_sd)
        ⟨z0, mem_filter.mpr ⟨hz0_sd, reachableIn_refl hz0_sd⟩, hz0_adj10.symm⟩).2 z0
        (mem_filter.mpr ⟨hz0_sd, reachableIn_refl hz0_sd⟩)).2.1
    let C' : Fin 11 → V := fun i => if i.val = 9 then z0 else C i
    have hC'inj : Function.Injective C' := by
      intro i j heq; dsimp only [C'] at heq
      split_ifs at heq with hi hj hj
      · exact Fin.ext (by omega)
      · exact (hz0_desc.1 (heq ▸ mem_image_of_mem C (mem_univ j))).elim
      · exact (hz0_desc.1 (heq.symm ▸ mem_image_of_mem C (mem_univ i))).elim
      · exact hinj heq
    have hC'mem : ∀ i, C' i ∈ S := fun i => by
      dsimp only [C']; split_ifs; exact (mem_sdiff.mp hz0_sd).1; exact hCmem i
    have hC'adj : ∀ i : Fin 11, G.Adj (C' i) (C' ⟨(i.val + 1) % 11, Nat.mod_lt _ (by omega)⟩) := by
      intro i; dsimp only [C']
      split_ifs with h1 h2 h2
      · exfalso; omega
      · have h10 : (⟨(i.val + 1) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) = ⟨10, by omega⟩ :=
          Fin.ext (by dsimp only; rw [h1])
        rw [h10]; exact hz0_adj10
      · have h8 : i = ⟨8, by omega⟩ := Fin.ext (by have := i.isLt; change (i.val + 1) % 11 = 9 at h2; dsimp only; omega)
        rw [h8]; exact hz0_8.symm
      · exact hCadj i
    have hxNC' : ∀ i : Fin 11, x ≠ C' i := fun i => by
      dsimp only [C']; split_ifs with hi
      · intro hxz; exact h1_iso (C ⟨10, by omega⟩) h10_sd (hxz ▸ hz0_adj10)
      · exact hxNC i
    have hx_ports' : ∀ i : Fin 11, G.Adj x (C' i) ↔ i.val = 0 ∨ i.val = 2 ∨ i.val = 4 ∨ i.val = 6 ∨ i.val = 8 := by
      intro i; dsimp only [C']; split_ifs with hi
      · constructor
        · intro hxz; exact (h1_iso z0 (componentsIn_subset hJmem hz0J) hxz).elim
        · omega
      · exact hx_ports i
    obtain ⟨_, _, h3_gp', _⟩ :=
      s3_normalized_prohibitions h2c (Or.inr rfl) hC'inj hC'mem hC'adj hmax hxS hxNC' hx_ports'
    have h9_sole8 : ∀ w ∈ U, G.Adj (C ⟨9, by omega⟩) w ↔ w = C ⟨8, by omega⟩ := by
      intro w hwU
      constructor
      · intro h9w
        by_contra hne8
        obtain ⟨j, hjP, hjw⟩ : ∃ j : Fin 11, (j.val = 0 ∨ j.val = 2 ∨ j.val = 4 ∨ j.val = 6) ∧ C' j = w := by
          simp only [U, mem_insert, mem_singleton] at hwU
          rcases hwU with rfl | rfl | rfl | rfl | rfl
          · exact ⟨⟨0, by omega⟩, Or.inl rfl, rfl⟩
          · exact ⟨⟨2, by omega⟩, Or.inr (Or.inl rfl), rfl⟩
          · exact ⟨⟨4, by omega⟩, Or.inr (Or.inr (Or.inl rfl)), rfl⟩
          · exact ⟨⟨6, by omega⟩, Or.inr (Or.inr (Or.inr rfl)), rfl⟩
          · exact (hne8 rfl).elim
        have h9NC' : ∀ q : Fin 11, C ⟨9, by omega⟩ ≠ C' q := fun q => by
          dsimp only [C']; split_ifs with hq
          · exact Ne.symm hz0_9
          · exact fun h => hq (congrArg Fin.val (hinj h)).symm
        have h10j : C' ⟨10, by omega⟩ ≠ C' j := fun h => by
          have := congrArg Fin.val (hC'inj h); dsimp only at this; omega
        have hPsp : IsSimplePath G [C' ⟨10, by omega⟩, C ⟨9, by omega⟩, C' j] :=
          ⟨by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
              exact ⟨⟨(h9NC' ⟨10, by omega⟩).symm, h10j⟩, h9NC' j⟩,
            List.isChain_cons_cons.mpr ⟨h910_adj.symm, List.isChain_cons_cons.mpr ⟨hjw ▸ h9w, List.isChain_singleton _⟩⟩⟩
        have hPmem : ∀ a ∈ [C' ⟨10, by omega⟩, C ⟨9, by omega⟩, C' j], a ∈ S := fun a ha => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl | rfl; exact hC'mem _; exact hCmem _; exact hC'mem _
        have hPint : ∀ k : Fin [C' ⟨10, by omega⟩, C ⟨9, by omega⟩, C' j].length,
            0 < k.val → k.val + 1 < [C' ⟨10, by omega⟩, C ⟨9, by omega⟩, C' j].length →
            ∀ q : Fin 11, [C' ⟨10, by omega⟩, C ⟨9, by omega⟩, C' j][k] ≠ C' q := by
          rintro ⟨kv, hkv⟩ hk0 hkl q; dsimp only at hk0 hkl
          cases kv with | zero => omega | succ m => cases m with | zero => exact h9NC' q | succ _ => simp at hkl; omega
        have ⟨_, _, hres⟩ := h3_gp' ⟨10, by omega⟩ j (by simp) (by rcases hjP with h | h | h | h <;> simp [h])
          [C' ⟨10, by omega⟩, C ⟨9, by omega⟩, C' j] hPsp hPmem (by simp) (List.cons_ne_nil _ _) rfl rfl hPint
        rcases hres with ⟨h9, _⟩ | ⟨_, h8⟩ <;> dsimp only at * <;> omega
      · rintro rfl; exact (hCadj ⟨8, by omega⟩).symm
    refine ⟨hJ3, C ⟨10, by omega⟩, h10J, C ⟨8, by omega⟩,
      mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))), ?_, ?_, ?_⟩
    · intro u hu
      have hu10 := (mem_erase.mp hu).1; have huJ := mem_of_mem_erase hu
      rcases hJ_desc u huJ with rfl | h10 | ⟨huNC, hbr, _⟩
      · exact h910_adj.symm
      · exact (hu10 h10).elim
      · rcases hbr with ⟨hu9_adj, _⟩ | ⟨hu10_adj, _⟩
        · exact (hno_both_branches u huJ z0 hz0J huNC hz0_desc.1 hu9_adj hz0_adj10).elim
        · exact hu10_adj.symm
    · intro u hu v hv huv
      have hu10 := (mem_erase.mp hu).1; have huJ := mem_of_mem_erase hu
      have hv10 := (mem_erase.mp hv).1; have hvJ := mem_of_mem_erase hv
      rcases hJ_desc u huJ with rfl | h10u | ⟨huNC, hbr_u, hu_noS⟩
      · rcases hJ_desc v hvJ with hv9 | h10v | ⟨hvNC, hbr_v, _⟩
        · exact huv.ne hv9.symm
        · exact (hv10 h10v).elim
        · rcases hbr_v with ⟨hv9_adj, _⟩ | ⟨_, hv_only⟩
          · exact hno_both_branches v hvJ z0 hz0J hvNC hz0_desc.1 hv9_adj hz0_adj10
          · have h := hv_only ⟨9, by omega⟩ huv.symm; dsimp only at h; omega
      · exact (hu10 h10u).elim
      · rcases hJ_desc v hvJ with rfl | h10v | ⟨hvNC, _, _⟩
        · rcases hbr_u with ⟨hu9_adj, _⟩ | ⟨_, hu_only⟩
          · exact hno_both_branches u huJ z0 hz0J huNC hz0_desc.1 hu9_adj hz0_adj10
          · have h := hu_only ⟨9, by omega⟩ huv; dsimp only at h; omega
        · exact (hv10 h10v).elim
        · exact hu_noS v (mem_sdiff.mpr ⟨(mem_sdiff.mp (componentsIn_subset hJmem hvJ)).1, hvNC⟩) huv
    · intro u hu w hwU
      have hu10 := (mem_erase.mp hu).1; have huJ := mem_of_mem_erase hu
      rcases hJ_desc u huJ with rfl | h10u | ⟨huNC, hbr, _⟩
      · exact h9_sole8 w hwU
      · exact (hu10 h10u).elim
      · rcases hbr with ⟨hu9_adj, _⟩ | ⟨hu10_adj, hu_only⟩
        · exact (hno_both_branches u huJ z0 hz0J huNC hz0_desc.1 hu9_adj hz0_adj10).elim
        · have hu_sd : u ∈ S \ Cset := mem_sdiff.mpr ⟨(mem_sdiff.mp (componentsIn_subset hJmem huJ)).1, huNC⟩
          have hu_8 : G.Adj u (C ⟨8, by omega⟩) :=
            ((hbranch_char ⟨10, by omega⟩ ⟨8, by omega⟩ (Or.inr ⟨rfl, rfl⟩)
              (compIn G (S \ Cset) u) (mem_image_of_mem _ hu_sd)
              ⟨u, mem_filter.mpr ⟨hu_sd, reachableIn_refl hu_sd⟩, hu10_adj.symm⟩).2 u
              (mem_filter.mpr ⟨hu_sd, reachableIn_refl hu_sd⟩)).2.1
          constructor
          · intro huw
            simp only [U, mem_insert, mem_singleton] at hwU
            rcases hwU with rfl | rfl | rfl | rfl | rfl
            · have := hu_only ⟨0, by omega⟩ huw; dsimp only at this; omega
            · have := hu_only ⟨2, by omega⟩ huw; dsimp only at this; omega
            · have := hu_only ⟨4, by omega⟩ huw; dsimp only at this; omega
            · have := hu_only ⟨6, by omega⟩ huw; dsimp only at this; omega
            · rfl
          · intro hweq; rw [hweq]; exact hu_8

/-- **Section 1.5.4 Five-Port Singleton Structure:** Suppose `G` is 2-connected on `S`,
    `C : Fin c → V` (`c = 10 ∨ c = 11`) is a longest cycle of `G` in `S`, and `x ∈ S \ C` has
    exactly 5 cycle neighbors `Uidx` on `C`. Let `U = Uidx.image C` (`U.card = 5`). Then:
    1. Every component `J ∈ componentsIn G (S \ U)` is a singleton (`card = 1`), an edge
       (`card = 2`), or a star (`3 ≤ card`) with sole leaf-port in `U`.
    2. Letting `Nontriv := (componentsIn G (S \ U)).filter (fun J => 2 ≤ J.card)`:
       - If `Nontriv.card = 0`, then `edgeCountIn G S ≤ 5 * S.card - 15`.
       - If `Nontriv.card = 1` with unique `J ∈ Nontriv`, then `J.card = 2 → edgeCountIn G S ≤ 5 * S.card - 14`
         and `3 ≤ J.card → edgeCountIn G S + 3 * (J.card - 1) ≤ 5 * S.card - 15`.
       - If `2 ≤ Nontriv.card`, then there exist distinct `a, b ∈ U` such that every `J ∈ Nontriv`
         attaches only to `{a, b}` in `U`, and
         `edgeCountIn G S + ∑ J ∈ Nontriv, (if J.card = 2 then 5 else 3 * J.card) ≤ 5 * S.card - 15`. -/
theorem five_port_singleton_structure [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} {c : ℕ} {C : Fin c → V}
    (h2c : IsTwoConnectedOn G S) (hc : c = 10 ∨ c = 11)
    (hinj : Function.Injective C) (hCmem : ∀ i, C i ∈ S)
    (hCadj : ∀ i : Fin c, G.Adj (C i) (C ⟨(i.val + 1) % c, Nat.mod_lt _ (by omega)⟩))
    (hmax : ∀ L, c < L → ¬ HasCycleIn G S L)
    {x : V} (hxS : x ∈ S) (hxNC : ∀ i : Fin c, x ≠ C i)
    {Uidx : Finset (Fin c)} (hUcard : Uidx.card = 5)
    (hUadj : ∀ i : Fin c, G.Adj x (C i) ↔ i ∈ Uidx) :
    let U : Finset V := Uidx.image C
    let Comps := componentsIn G (S \ U)
    let Nontriv := Comps.filter (fun J => 2 ≤ J.card)
    U ⊆ S ∧ U.card = 5 ∧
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
      edgeCountIn G S + ∑ J ∈ Nontriv, (if J.card = 2 then 5 else 3 * J.card) ≤ 5 * S.card - 15) := by
  intro U Comps Nontriv
  have hc3 : 3 ≤ c := by omega
  have hUnc : ∀ i ∈ Uidx, ∀ j ∈ Uidx, i ≠ j → 2 ≤ cycDist c i j := by
    intro i hi j hj hij
    have hCiCj : C i ≠ C j := fun h => hij (hinj h)
    have hPsp : IsSimplePath G [C i, x, C j] :=
      ⟨by simp [hxNC j, hCiCj, (hxNC i).symm],
        List.isChain_cons_cons.mpr ⟨((hUadj i).mpr hi).symm,
          List.isChain_cons_cons.mpr ⟨(hUadj j).mpr hj, List.isChain_singleton _⟩⟩⟩
    have hPmem : ∀ a ∈ [C i, x, C j], a ∈ S := fun a ha => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl; exact hCmem i; exact hxS; exact hCmem j
    have hPint : ∀ k : Fin [C i, x, C j].length, 0 < k.val → k.val + 1 < [C i, x, C j].length →
        ∀ r : Fin c, [C i, x, C j][k] ≠ C r := by
      rintro ⟨kv, hkv⟩ hk0 hkl r; dsimp only at hk0 hkl
      cases kv with | zero => omega | succ m => cases m with | zero => exact hxNC r | succ _ => simp at hkl; omega
    have hear := ear_length_le_cycDist hc3 hinj hCmem hCadj hmax hij hPsp hPmem (by simp)
      (List.cons_ne_nil _ _) rfl rfl hPint
    simpa using hear
  obtain ⟨krot, hkrot⟩ := five_ports_normalize hc hUcard hUnc
  obtain ⟨hinj', hC'mem, hC'adj⟩ := HasCycleIn.rotate (by omega) hinj hCmem hCadj krot
  let C' : Fin c → V := fun i => C ⟨(i.val + krot) % c, Nat.mod_lt _ (by omega)⟩
  have hxNC' : ∀ i : Fin c, x ≠ C' i := fun i => hxNC _
  have hx_ports' : ∀ i : Fin c, G.Adj x (C' i) ↔ i.val = 0 ∨ i.val = 2 ∨ i.val = 4 ∨ i.val = 6 ∨ i.val = 8 := fun i =>
    (hUadj _).trans (hkrot i)
  let U' : Finset V := {C' ⟨0, by omega⟩, C' ⟨2, by omega⟩, C' ⟨4, by omega⟩, C' ⟨6, by omega⟩, C' ⟨8, by omega⟩}
  have hU_eq : U = U' := by
    ext v; simp only [U, U', mem_image, mem_insert, mem_singleton]
    constructor
    · rintro ⟨i, hi, rfl⟩
      have hv : G.Adj x (C i) := (hUadj i).mpr hi
      have hk_lt : krot % c < c := Nat.mod_lt krot (by omega)
      have hq : krot = c * (krot / c) + krot % c := (Nat.div_add_mod krot c).symm
      let j : Fin c := ⟨(i.val + (c - krot % c)) % c, Nat.mod_lt _ (by omega)⟩
      have hC'j : C' j = C i := by
        dsimp only [C', j]; congr 1; apply Fin.ext; dsimp only
        rw [Nat.mod_add_mod, show i.val + (c - krot % c) + krot = i.val + c * (krot / c + 1) by rw [Nat.mul_add, Nat.mul_one]; omega,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.isLt]
      have hjP := (hx_ports' j).mp (hC'j.symm ▸ hv)
      rcases hjP with h | h | h | h | h
      · exact Or.inl (hC'j.symm.trans (congrArg C' (Fin.ext h)))
      · exact Or.inr (Or.inl (hC'j.symm.trans (congrArg C' (Fin.ext h))))
      · exact Or.inr (Or.inr (Or.inl (hC'j.symm.trans (congrArg C' (Fin.ext h)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (hC'j.symm.trans (congrArg C' (Fin.ext h))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (hC'j.symm.trans (congrArg C' (Fin.ext h))))))
    · rintro (rfl | rfl | rfl | rfl | rfl) <;> exact ⟨_, (hkrot _).mpr (by simp), rfl⟩
  have hU_eq_raw : U = {C ⟨((⟨0, by omega⟩ : Fin c).val + krot) % c, Nat.mod_lt _ (by omega)⟩,
      C ⟨((⟨2, by omega⟩ : Fin c).val + krot) % c, Nat.mod_lt _ (by omega)⟩,
      C ⟨((⟨4, by omega⟩ : Fin c).val + krot) % c, Nat.mod_lt _ (by omega)⟩,
      C ⟨((⟨6, by omega⟩ : Fin c).val + krot) % c, Nat.mod_lt _ (by omega)⟩,
      C ⟨((⟨8, by omega⟩ : Fin c).val + krot) % c, Nat.mod_lt _ (by omega)⟩} := hU_eq
  have hUsub : U ⊆ S := fun v hv => by obtain ⟨i, _, rfl⟩ := mem_image.mp hv; exact hCmem i
  have hUcard' : U.card = 5 := by rw [card_image_of_injective _ hinj, hUcard]
  have hSge10 : 10 ≤ S.card := by
    have hsub : Finset.univ.image C ⊆ S := fun v hv => by obtain ⟨i, _, rfl⟩ := mem_image.mp hv; exact hCmem i
    have := card_le_card hsub; rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin] at this; omega
  let C'set := Finset.univ.image C'
  let isP : Fin c → Prop := fun i => i.val = 0 ∨ i.val = 2 ∨ i.val = 4 ∨ i.val = 6 ∨ i.val = 8
  have hP_memU' : ∀ q : Fin c, isP q → C' q ∈ U' := fun q hq => by
    rcases hq with h | h | h | h | h
    · exact (show q = ⟨0, by omega⟩ from Fin.ext h) ▸ mem_insert_self _ _
    · exact (show q = ⟨2, by omega⟩ from Fin.ext h) ▸ mem_insert_of_mem (mem_insert_self _ _)
    · exact (show q = ⟨4, by omega⟩ from Fin.ext h) ▸ mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))
    · exact (show q = ⟨6, by omega⟩ from Fin.ext h) ▸ mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))
    · exact (show q = ⟨8, by omega⟩ from Fin.ext h) ▸ mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))))
  have hnotP_ne : ∀ r : Fin c, ¬ isP r → r.val ≠ 0 ∧ r.val ≠ 2 ∧ r.val ≠ 4 ∧ r.val ≠ 6 ∧ r.val ≠ 8 :=
    fun r hnr => ⟨fun h => hnr (Or.inl h), fun h => hnr (Or.inr (Or.inl h)),
      fun h => hnr (Or.inr (Or.inr (Or.inl h))), fun h => hnr (Or.inr (Or.inr (Or.inr (Or.inl h)))),
      fun h => hnr (Or.inr (Or.inr (Or.inr (Or.inr h))))⟩
  obtain ⟨h1_iso, h2_cross, h3_gp, _⟩ :=
    s3_normalized_prohibitions h2c hc hinj' hC'mem hC'adj hmax hxS hxNC' hx_ports'
  have hshort_gap_iso : ∀ r : Fin c, (r.val = 1 ∨ r.val = 3 ∨ r.val = 5 ∨ r.val = 7 ∨ (c = 10 ∧ r.val = 9)) →
      ∀ w ∈ S \ U', ¬ G.Adj (C' r) w := by
    intro r hr w hw hadj
    have hnr : ¬ isP r := by simp [isP]; omega
    have hwS := (mem_sdiff.mp hw).1; have hwNU := (mem_sdiff.mp hw).2
    by_cases hwC : w ∈ C'set
    · obtain ⟨t, _, rfl⟩ := mem_image.mp hwC
      have hnt : ¬ isP t := fun htP => hwNU (hP_memU' t htP)
      have hrt : r ≠ t := fun h => hadj.ne (congrArg C' h)
      have ⟨_, h910⟩ := h2_cross r t hnr hnt hrt [C' r, C' t]
        ⟨by simp [hadj.ne], List.isChain_cons_cons.mpr ⟨hadj, List.isChain_singleton _⟩⟩
        (fun a ha => by simp only [List.mem_cons, List.not_mem_nil, or_false] at ha; rcases ha with rfl | rfl; exact hC'mem r; exact hC'mem t)
        (by simp) (List.cons_ne_nil _ _) rfl rfl (fun k hk0 hkl => by simp at hkl; omega)
      have := t.isLt; omega
    · have hw_e : w ∈ S.erase (C' r) := mem_erase.mpr ⟨hadj.ne.symm, hwS⟩
      have h0_e : C' ⟨0, by omega⟩ ∈ S.erase (C' r) := mem_erase.mpr ⟨fun h => hnr (Or.inl (congrArg Fin.val (hinj' h)).symm), hC'mem _⟩
      obtain ⟨L, hLsp, hLmem, hLne, hLhd, hLlast⟩ := h2c.2 (C' r) (hC'mem r) w hw_e (C' ⟨0, by omega⟩) h0_e
      obtain ⟨Q, hQsp, hQsub, _, hQne, hQhd, hQlast, hQdrop⟩ :=
        trim_path_first_hit hLsp hLne (T := C'set) (hLlast ▸ mem_image_of_mem C' (mem_univ _))
      have hQ2 : 2 ≤ Q.length := by
        by_contra hlt
        have hpos := List.length_pos_iff_ne_nil.mpr hQne
        have hEq : Q.head hQne = Q.getLast hQne := by rw [List.head_eq_getElem, List.getLast_eq_getElem]; congr 1; omega
        exact hwC (hLhd ▸ hQhd ▸ hEq ▸ hQlast)
      obtain ⟨t, _, ht⟩ := mem_image.mp hQlast
      have hCrNQ : C' r ∉ Q := fun h => (mem_erase.mp (hLmem _ (hQsub _ h))).1 rfl
      let P := C' r :: Q
      have hPsp : IsSimplePath G P := by
        refine ⟨List.nodup_cons.mpr ⟨hCrNQ, hQsp.1⟩, ?_⟩
        cases hQc : Q with
        | nil => exact (hQne hQc).elim
        | cons q0 qt =>
          have hq0 : q0 = w := by rw [← hLhd, ← hQhd]; simp [hQc]
          dsimp only [P]; rw [hQc]
          exact List.isChain_cons_cons.mpr ⟨hq0 ▸ hadj, hQc ▸ hQsp.2⟩
      have hPmem : ∀ a ∈ P, a ∈ S := fun a ha => by
        rcases List.mem_cons.mp ha with rfl | ha'; exact hC'mem r; exact mem_of_mem_erase (hLmem a (hQsub a ha'))
      have hPint : ∀ k : Fin P.length, 0 < k.val → k.val + 1 < P.length → ∀ q : Fin c, P[k] ≠ C' q := by
        rintro ⟨kv, hkv⟩ hk0 hkl q heq; dsimp only at hk0 hkl
        cases kv with
        | zero => omega
        | succ m =>
          have hm : m < Q.dropLast.length := by simp [P] at hkl; rw [List.length_dropLast]; omega
          change (C' r :: Q)[m + 1]'hkv = C' q at heq
          rw [List.getElem_cons_succ] at heq
          have hmem_drop : Q[m]'(by rw [List.length_dropLast] at hm; omega) ∈ Q.dropLast := by
            have : Q[m]'(by rw [List.length_dropLast] at hm; omega) = Q.dropLast[m]'hm := by rw [List.getElem_dropLast]
            rw [this]; exact List.getElem_mem hm
          exact hQdrop _ hmem_drop (heq ▸ mem_image_of_mem C' (mem_univ q))
      have hrt : r ≠ t := fun h => hCrNQ (h ▸ ht ▸ List.getLast_mem hQne)
      by_cases htP : isP t
      · have ⟨hc11, _, hres⟩ := h3_gp r t hnr htP P hPsp hPmem (by simp [P]; omega)
          (List.cons_ne_nil _ _) rfl (by rw [List.getLast_cons hQne]; exact ht.symm) hPint
        omega
      · have ⟨hPlen2, _⟩ := h2_cross r t hnr htP hrt P hPsp hPmem (by simp [P]; omega)
          (List.cons_ne_nil _ _) rfl (by rw [List.getLast_cons hQne]; exact ht.symm) hPint
        simp [P] at hPlen2; omega
  have hNontriv_dichot : ∀ J ∈ Nontriv,
      Disjoint J C'set ∨ (∃ hc11 : c = 11, J = compIn G (S \ U) (C' ⟨9, by omega⟩)) := by
    intro J hJnt
    have hJ : J ∈ Comps := (mem_filter.mp hJnt).1
    have hJ2 : 2 ≤ J.card := (mem_filter.mp hJnt).2
    by_cases hdisj : Disjoint J C'set
    · exact Or.inl hdisj
    · right
      rw [Finset.not_disjoint_iff] at hdisj
      obtain ⟨v, hvJ, hvC⟩ := hdisj
      obtain ⟨r, _, rfl⟩ := mem_image.mp hvC
      have hnr : ¬ isP r := fun hrP => (mem_sdiff.mp (componentsIn_subset hJ hvJ)).2 (hU_eq ▸ hP_memU' r hrP)
      have hhas_nbr : ∃ w ∈ S \ U', G.Adj (C' r) w := by
        obtain ⟨u, hu⟩ := card_pos.mp (by rw [card_erase_of_mem hvJ]; omega : 0 < (J.erase (C' r)).card)
        obtain ⟨L, hLsp, hLmem, hLne, hLhd, hLlast⟩ := componentsIn_connected hJ (C' r) hvJ u (mem_of_mem_erase hu)
        cases L with
        | nil => exact (hLne rfl).elim
        | cons a t =>
          cases t with
          | nil => exact ((mem_erase.mp hu).1 (hLlast.symm.trans hLhd)).elim
          | cons b t' =>
            exact ⟨b, hU_eq ▸ componentsIn_subset hJ (hLmem b (List.mem_cons_of_mem _ List.mem_cons_self)),
              (hLhd : a = C' r) ▸ (List.isChain_cons_cons.mp hLsp.2).1⟩
      obtain ⟨w, hw, hadj⟩ := hhas_nbr
      have hc11 : c = 11 := by
        rcases hc with rfl | rfl
        · exfalso
          have := r.isLt; have := hnotP_ne r hnr
          have : r.val = 1 ∨ r.val = 3 ∨ r.val = 5 ∨ r.val = 7 ∨ r.val = 9 := by omega
          exact hshort_gap_iso r (by rcases this with h | h | h | h | h <;> simp [h]) w hw hadj
        · rfl
      refine ⟨hc11, ?_⟩
      have hr910 : r.val = 9 ∨ r.val = 10 := by
        by_contra hnot
        have := r.isLt; have := hnotP_ne r hnr
        have : r.val = 1 ∨ r.val = 3 ∨ r.val = 5 ∨ r.val = 7 := by omega
        exact hshort_gap_iso r (by rcases this with h | h | h | h <;> simp [h]) w hw hadj
      have h9J : C' ⟨9, by omega⟩ ∈ J := by
        rcases hr910 with h9 | h10
        · exact (show r = ⟨9, by omega⟩ from Fin.ext h9) ▸ hvJ
        · have h9_sd : C' ⟨9, by omega⟩ ∈ S \ U := mem_sdiff.mpr ⟨hC'mem _, fun h => by
            rw [hU_eq] at h; simp only [U', mem_insert, mem_singleton] at h
            rcases h with h | h | h | h | h <;> (have := congrArg Fin.val (hinj' h); dsimp only at this; omega)⟩
          have h910 : G.Adj (C' ⟨9, by omega⟩) (C' r) := by
            have hst := hC'adj ⟨9, by omega⟩
            have hEq : (⟨(9 + 1) % c, Nat.mod_lt _ (by omega)⟩ : Fin c) = r := Fin.ext (by dsimp only; subst hc11; omega)
            exact hEq ▸ hst
          exact componentsIn_no_edge_out hJ hvJ h9_sd h910.symm
      have h9_sd : C' ⟨9, by omega⟩ ∈ S \ U := componentsIn_subset hJ h9J
      have hJ9_mem : compIn G (S \ U) (C' ⟨9, by omega⟩) ∈ Comps := mem_image_of_mem _ h9_sd
      have h9_in9 : C' ⟨9, by omega⟩ ∈ compIn G (S \ U) (C' ⟨9, by omega⟩) :=
        mem_filter.mpr ⟨h9_sd, reachableIn_refl h9_sd⟩
      by_contra hne
      exact Finset.disjoint_left.mp (componentsIn_pairwiseDisjoint G (S \ U) hJ hJ9_mem hne) h9J h9_in9
  have hcomp_class : ∀ J ∈ Comps, J.card = 1 ∨ J.card = 2 ∨
      (3 ≤ J.card ∧ ∃ ctr ∈ J, ∃ w0 ∈ U,
        (∀ u ∈ J.erase ctr, G.Adj ctr u) ∧
        (∀ u ∈ J.erase ctr, ∀ v ∈ J.erase ctr, ¬ G.Adj u v) ∧
        (∀ u ∈ J.erase ctr, ∀ w ∈ U, G.Adj u w ↔ w = w0)) := by
    intro J hJ
    by_cases hJ1 : J.card = 1
    · exact Or.inl hJ1
    right
    have hJ2 : 2 ≤ J.card := by have := card_pos.mpr (componentsIn_nonempty hJ); omega
    rcases hNontriv_dichot J (mem_filter.mpr ⟨hJ, hJ2⟩) with hdisj | ⟨hc11, hJeq⟩
    · obtain ⟨_, _, hres, _⟩ := s3_off_C_nontriv h2c hc hinj' hC'mem hC'adj hmax hxS hxNC' hx_ports'
        (by rw [← hU_eq_raw]; exact hJ) hJ2 hdisj
      rw [hU_eq]; exact hres
    · subst hc11
      have hres := s3_long_gap_component h2c hinj' hC'mem hC'adj hmax hxS hxNC' hx_ports'
      rw [hJeq, hU_eq]; exact hres
  have htwo_ports_80 : 2 ≤ Nontriv.card →
      ∃ a ∈ U, ∃ b ∈ U, a ≠ b ∧ ∀ J ∈ Nontriv, ∀ v ∈ J, ∀ w ∈ U, G.Adj v w → w = a ∨ w = b := by
    intro hN2
    have hex_off : ∃ J0 ∈ Nontriv, Disjoint J0 C'set := by
      obtain ⟨Ja, hJa, Jb, hJb, hJab⟩ := one_lt_card.mp (by omega : 1 < Nontriv.card)
      rcases hNontriv_dichot Ja hJa with hda | ⟨hc11, hJa_eq⟩
      · exact ⟨Ja, hJa, hda⟩
      · rcases hNontriv_dichot Jb hJb with hdb | ⟨_, hJb_eq⟩
        · exact ⟨Jb, hJb, hdb⟩
        · exact (hJab (hJa_eq.trans hJb_eq.symm)).elim
    obtain ⟨J0, hJ0nt, hJ0disj⟩ := hex_off
    have hJ0 : J0 ∈ Comps := (mem_filter.mp hJ0nt).1
    have hJ0_2 : 2 ≤ J0.card := (mem_filter.mp hJ0nt).2
    obtain ⟨hc11, _, _, ⟨u0, hu0, v0, hv0, huv0, huv0_adj, h8u0, hv00⟩⟩ :=
      s3_off_C_nontriv h2c hc hinj' hC'mem hC'adj hmax hxS hxNC' hx_ports' (by rw [← hU_eq_raw]; exact hJ0) hJ0_2 hJ0disj
    have haU : C' ⟨8, by omega⟩ ∈ U := by
      rw [hU_eq]; exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))))
    have hbU : C' ⟨0, by omega⟩ ∈ U := by rw [hU_eq]; exact mem_insert_self _ _
    have hab : C' ⟨8, by omega⟩ ≠ C' ⟨0, by omega⟩ := fun h => by
      have := congrArg Fin.val (hinj' h); dsimp only at this; omega
    refine ⟨C' ⟨8, by omega⟩, haU, C' ⟨0, by omega⟩, hbU, hab, ?_⟩
    intro J hJnt
    have hJ : J ∈ Comps := (mem_filter.mp hJnt).1
    have hJ2 : 2 ≤ J.card := (mem_filter.mp hJnt).2
    rcases hNontriv_dichot J hJnt with hdisj | ⟨_, hJeq⟩
    · obtain ⟨_, honly, _, _⟩ :=
        s3_off_C_nontriv h2c hc hinj' hC'mem hC'adj hmax hxS hxNC' hx_ports' (by rw [← hU_eq_raw]; exact hJ) hJ2 hdisj
      intro v hv w hw hvw; exact honly v hv w (by rw [← hU_eq_raw]; exact hw) hvw
    · subst hc11
      let C'' : Fin 11 → V := fun i => if i.val = 9 then u0 else if i.val = 10 then v0 else C' i
      have hu0NC : ∀ i : Fin 11, u0 ≠ C' i := fun i h =>
        Finset.disjoint_left.mp hJ0disj hu0 (h ▸ mem_image_of_mem C' (mem_univ i))
      have hv0NC : ∀ i : Fin 11, v0 ≠ C' i := fun i h =>
        Finset.disjoint_left.mp hJ0disj hv0 (h ▸ mem_image_of_mem C' (mem_univ i))
      have hC''inj : Function.Injective C'' := by
        intro i j heq; dsimp only [C''] at heq
        split_ifs at heq with hi9 hj9 hj10 hi10 hj9' hj10'
        · exact Fin.ext (by omega)
        · exact (huv0 heq).elim
        · exact (hu0NC j heq).elim
        · exact (huv0 heq.symm).elim
        · exact Fin.ext (by omega)
        · exact (hv0NC j heq).elim
        · exact (hu0NC i heq.symm).elim
        · exact (hv0NC i heq.symm).elim
        · exact hinj' heq
      have hC''mem : ∀ i, C'' i ∈ S := fun i => by
        dsimp only [C'']; split_ifs
        · exact (mem_sdiff.mp (componentsIn_subset hJ0 hu0)).1
        · exact (mem_sdiff.mp (componentsIn_subset hJ0 hv0)).1
        · exact hC'mem i
      have hC''adj : ∀ i : Fin 11, G.Adj (C'' i) (C'' ⟨(i.val + 1) % 11, Nat.mod_lt _ (by omega)⟩) := by
        intro i; dsimp only [C'']
        split_ifs with h1 h2 h3 h4 h5 h6 h7 h8
        · exfalso; omega
        · exact huv0_adj
        · exfalso; have := i.isLt; omega
        · exfalso; omega
        · exfalso; omega
        · have h0 : (⟨(i.val + 1) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) = ⟨0, by omega⟩ :=
            Fin.ext (by dsimp only; rw [h4])
          rw [h0]; exact hv00
        · have h8' : i = ⟨8, by omega⟩ := Fin.ext (by have := i.isLt; change (i.val + 1) % 11 = 9 at h7; dsimp only; omega)
          rw [h8']; exact h8u0
        · exfalso; have := i.isLt; omega
        · exact hC'adj i
      have hx_not_J0 : x ∉ J0 := by
        intro hxJ0
        obtain ⟨a, ha⟩ := card_pos.mp (by rw [card_erase_of_mem hxJ0]; omega : 0 < (J0.erase x).card)
        obtain ⟨L, hLsp, hLmem, hLne, hLhd, hLlast⟩ := componentsIn_connected hJ0 x hxJ0 a (mem_of_mem_erase ha)
        cases L with
        | nil => exact hLne rfl
        | cons a0 t =>
          cases t with
          | nil => exact (mem_erase.mp ha).1 (hLlast.symm.trans hLhd)
          | cons b t' =>
            exact h1_iso b (by rw [← hU_eq_raw]; exact componentsIn_subset hJ0 (hLmem b (List.mem_cons_of_mem _ List.mem_cons_self)))
              ((hLhd : a0 = x) ▸ (List.isChain_cons_cons.mp hLsp.2).1)
      have hxNC'' : ∀ i : Fin 11, x ≠ C'' i := fun i => by
        dsimp only [C'']; split_ifs
        · exact fun h => hx_not_J0 (h ▸ hu0)
        · exact fun h => hx_not_J0 (h ▸ hv0)
        · exact hxNC' i
      have hx_ports'' : ∀ i : Fin 11, G.Adj x (C'' i) ↔ i.val = 0 ∨ i.val = 2 ∨ i.val = 4 ∨ i.val = 6 ∨ i.val = 8 := by
        intro i; dsimp only [C'']; split_ifs with h9 h10
        · constructor
          · intro h; exact (h1_iso u0 (by rw [← hU_eq_raw]; exact componentsIn_subset hJ0 hu0) h).elim
          · omega
        · constructor
          · intro h; exact (h1_iso v0 (by rw [← hU_eq_raw]; exact componentsIn_subset hJ0 hv0) h).elim
          · omega
        · exact hx_ports' i
      have hU''eq : ({C'' ⟨0, by omega⟩, C'' ⟨2, by omega⟩, C'' ⟨4, by omega⟩, C'' ⟨6, by omega⟩, C'' ⟨8, by omega⟩} : Finset V) = U' := by
        simp [C'', U']
      have hJ_ne_J0 : J ≠ J0 := fun heq => by
        have h9_in : C' ⟨9, by omega⟩ ∈ J := by
          rw [hJeq]
          have h9_sd : C' ⟨9, by omega⟩ ∈ S \ U := mem_sdiff.mpr ⟨hC'mem _, fun h => by
            rw [hU_eq] at h; simp only [U', mem_insert, mem_singleton] at h
            rcases h with h | h | h | h | h <;> (have := congrArg Fin.val (hinj' h); dsimp only at this; omega)⟩
          exact mem_filter.mpr ⟨h9_sd, reachableIn_refl h9_sd⟩
        exact Finset.disjoint_left.mp hJ0disj (heq ▸ h9_in) (mem_image_of_mem C' (mem_univ _))
      have hJ_disjC'' : Disjoint J (Finset.univ.image C'') := by
        rw [Finset.disjoint_left]
        intro v hvJ hvC''
        obtain ⟨i, _, rfl⟩ := mem_image.mp hvC''
        dsimp only [C''] at hvJ
        split_ifs at hvJ with h9 h10
        · exact Finset.disjoint_left.mp (componentsIn_pairwiseDisjoint G (S \ U) hJ hJ0 hJ_ne_J0) hvJ hu0
        · exact Finset.disjoint_left.mp (componentsIn_pairwiseDisjoint G (S \ U) hJ hJ0 hJ_ne_J0) hvJ hv0
        · by_cases hiP : isP i
          · exact (mem_sdiff.mp (componentsIn_subset hJ hvJ)).2 (hU_eq ▸ hP_memU' i hiP)
          · have hi1357 : i.val = 1 ∨ i.val = 3 ∨ i.val = 5 ∨ i.val = 7 := by
              have := i.isLt; have := hnotP_ne i hiP; omega
            obtain ⟨w, hw⟩ := card_pos.mp (by rw [card_erase_of_mem hvJ]; omega : 0 < (J.erase (C' i)).card)
            obtain ⟨L, hLsp, hLmem, hLne, hLhd, hLlast⟩ := componentsIn_connected hJ (C' i) hvJ w (mem_of_mem_erase hw)
            cases L with
            | nil => exact hLne rfl
            | cons a t =>
              cases t with
              | nil => exact (mem_erase.mp hw).1 (hLlast.symm.trans hLhd)
              | cons b t' =>
                exact hshort_gap_iso i (by rcases hi1357 with h | h | h | h <;> simp [h]) b
                  (hU_eq ▸ componentsIn_subset hJ (hLmem b (List.mem_cons_of_mem _ List.mem_cons_self)))
                  ((hLhd : a = C' i) ▸ (List.isChain_cons_cons.mp hLsp.2).1)
      obtain ⟨_, honly, _, _⟩ :=
        s3_off_C_nontriv h2c (Or.inr rfl) hC''inj hC''mem hC''adj hmax hxS hxNC'' hx_ports''
          (by rw [hU''eq, ← hU_eq]; exact hJ) hJ2 hJ_disjC''
      intro v hv w hw hvw
      have hres := honly v hv w (by rw [hU''eq, ← hU_eq]; exact hw) hvw
      simpa [C''] using hres
  -- Assemble the exact edge-count inequalities relative to `5 * S.card - 15`!
  have hEdge_decomp : edgeCountIn G S = edgeCountIn G U +
      ∑ J ∈ Comps, (crossEdges G U J + edgeCountIn G J) := by
    have hsplit := edgeCountIn_union_disjoint G (A := U) (B := S \ U) disjoint_sdiff_self_right
    rw [union_sdiff_of_subset hUsub] at hsplit
    rw [hsplit, componentsIn_crossEdges_sum G U (S \ U), componentsIn_edgeCountIn_sum G (S \ U)]
    simp only [Comps, Finset.sum_add_distrib]
    omega
  have hEU : edgeCountIn G U ≤ 10 := by
    have := edgeCountIn_le_choose_two G U; rw [hUcard'] at this; omega
  have hsum_card : ∑ J ∈ Comps, J.card = S.card - 5 := by
    rw [componentsIn_card_sum G (S \ U)]
    have hadd := card_sdiff_add_card_eq_card hUsub
    rw [hUcard'] at hadd; omega
  have hsingle_le : ∀ J ∈ Comps, J.card = 1 → crossEdges G U J + edgeCountIn G J ≤ 5 * J.card := by
    intro J hJ hJ1
    have hdisj : Disjoint U J := Disjoint.mono_right (componentsIn_subset hJ) disjoint_sdiff_self_right
    have ⟨he, hc'⟩ := (comp_edge_cross_bounds (G := G) hdisj).1 hJ1
    rw [hUcard'] at hc'; omega
  have hstar_le : ∀ J ∈ Comps, 3 ≤ J.card →
      crossEdges G U J + edgeCountIn G J + 3 * (J.card - 1) ≤ 5 * J.card := by
    intro J hJ hJ3
    have hdisj : Disjoint U J := Disjoint.mono_right (componentsIn_subset hJ) disjoint_sdiff_self_right
    rcases hcomp_class J hJ with h1 | h2 | ⟨_, ctr, hctr, w0, hw0, hadj, hindep, hsole⟩
    · omega
    · omega
    · have ⟨he, hc'⟩ := (comp_edge_cross_bounds (G := G) hdisj).2.2 ctr hctr w0 hw0 hadj hindep hsole
      rw [hUcard'] at hc'; omega
  refine ⟨hUsub, hUcard', hcomp_class, ?_, ?_, ?_⟩
  · -- `Nontriv.card = 0`
    intro hN0
    have hsum : ∑ J ∈ Comps, (crossEdges G U J + edgeCountIn G J) ≤ ∑ J ∈ Comps, 5 * J.card :=
      sum_le_sum fun J hJ => by
        have hJ1 : J.card = 1 := by
          by_contra hne1
          have hJ2 : 2 ≤ J.card := by have := card_pos.mpr (componentsIn_nonempty hJ); omega
          have hmem : J ∈ Nontriv := mem_filter.mpr ⟨hJ, hJ2⟩
          exact (card_eq_zero.mp hN0 ▸ hmem |> notMem_empty J)
        exact hsingle_le J hJ hJ1
    rw [← Finset.mul_sum, hsum_card] at hsum
    omega
  · -- `Nontriv.card = 1`
    intro hN1 J0 hJ0nt
    have hJ0 : J0 ∈ Comps := (mem_filter.mp hJ0nt).1
    have hNeq : Nontriv = {J0} := by
      obtain ⟨A, hA⟩ := card_eq_one.mp hN1
      have hEq : J0 = A := mem_singleton.mp (hA ▸ hJ0nt)
      rw [hA, hEq]
    have hother1 : ∀ J ∈ Comps.erase J0, J.card = 1 := fun J hJ => by
      have hJne := (mem_erase.mp hJ).1; have hJC := mem_of_mem_erase hJ
      by_contra hne1
      have hJ2 : 2 ≤ J.card := by have := card_pos.mpr (componentsIn_nonempty hJC); omega
      exact hJne (mem_singleton.mp (hNeq ▸ mem_filter.mpr ⟨hJC, hJ2⟩))
    have hsplit_sum : ∑ J ∈ Comps, (crossEdges G U J + edgeCountIn G J) =
        (crossEdges G U J0 + edgeCountIn G J0) + ∑ J ∈ Comps.erase J0, (crossEdges G U J + edgeCountIn G J) :=
      (add_sum_erase Comps _ hJ0).symm
    have hsplit_card : ∑ J ∈ Comps, 5 * J.card = 5 * J0.card + ∑ J ∈ Comps.erase J0, 5 * J.card :=
      (add_sum_erase Comps _ hJ0).symm
    have hrest : ∑ J ∈ Comps.erase J0, (crossEdges G U J + edgeCountIn G J) ≤ ∑ J ∈ Comps.erase J0, 5 * J.card :=
      sum_le_sum fun J hJ => hsingle_le J (mem_of_mem_erase hJ) (hother1 J hJ)
    have htot5 : ∑ J ∈ Comps, 5 * J.card = 5 * (S.card - 5) := by rw [← Finset.mul_sum, hsum_card]
    constructor
    · intro hJ02
      have hdisj : Disjoint U J0 := Disjoint.mono_right (componentsIn_subset hJ0) disjoint_sdiff_self_right
      have ⟨he, hc'⟩ := (comp_edge_cross_bounds (G := G) hdisj).2.1 hJ02
      rw [hUcard'] at hc'; omega
    · intro hJ03
      have := hstar_le J0 hJ0 hJ03
      omega
  · -- `2 ≤ Nontriv.card`
    intro hN2
    obtain ⟨a, haU, b, hbU, hab, honly⟩ := htwo_ports_80 hN2
    refine ⟨a, haU, b, hbU, hab, honly, ?_⟩
    let W2 : Finset V := {a, b}
    have hW2sub : W2 ⊆ U := fun w hw => by rcases mem_insert.mp hw with rfl | h; exact haU; rw [mem_singleton.mp h]; exact hbU
    have hW2card : W2.card = 2 := card_pair hab
    have hnt_le : ∀ J ∈ Nontriv,
        crossEdges G U J + edgeCountIn G J + (if J.card = 2 then 5 else 3 * J.card) ≤ 5 * J.card := by
      intro J hJnt
      have hJ : J ∈ Comps := (mem_filter.mp hJnt).1
      have hJ2 : 2 ≤ J.card := (mem_filter.mp hJnt).2
      have hdisj : Disjoint W2 J := Disjoint.mono hW2sub (componentsIn_subset hJ) disjoint_sdiff_self_right
      have hceq : crossEdges G U J = crossEdges G W2 J :=
        crossEdges_eq_of_ports_subset hW2sub fun v hv w hw hvw => by
          rcases honly J hJnt v hv w hw hvw with rfl | rfl
          · exact mem_insert_self _ _
          · exact mem_insert_of_mem (mem_singleton_self _)
      rw [hceq]
      rcases hcomp_class J hJ with h1 | h2 | ⟨h3, ctr, hctr, w0, hw0U, hadj, hindep, hsole⟩
      · omega
      · rw [if_pos h2]
        have ⟨he, hc'⟩ := (comp_edge_cross_bounds (G := G) hdisj).2.1 h2
        rw [hW2card] at hc'; omega
      · rw [if_neg (by omega : J.card ≠ 2)]
        have hw0_W2 : w0 ∈ W2 := by
          obtain ⟨u, hu⟩ := card_pos.mp (by rw [card_erase_of_mem hctr]; omega : 0 < (J.erase ctr).card)
          have huw0 : G.Adj u w0 := (hsole u hu w0 hw0U).mpr rfl
          rcases honly J hJnt u (mem_of_mem_erase hu) w0 hw0U huw0 with rfl | rfl
          · exact mem_insert_self _ _
          · exact mem_insert_of_mem (mem_singleton_self _)
        have ⟨he, hc'⟩ := (comp_edge_cross_bounds (G := G) hdisj).2.2 ctr hctr w0 hw0_W2 hadj hindep
          (fun u hu w hw => hsole u hu w (hW2sub hw))
        rw [hW2card] at hc'; omega
    have hsum_all : ∑ J ∈ Comps, (crossEdges G U J + edgeCountIn G J) +
        ∑ J ∈ Nontriv, (if J.card = 2 then 5 else 3 * J.card) ≤ ∑ J ∈ Comps, 5 * J.card := by
      have hNsub : Nontriv ⊆ Comps := filter_subset _ _
      have h1 : ∑ J ∈ Comps, (crossEdges G U J + edgeCountIn G J) =
          ∑ J ∈ Nontriv, (crossEdges G U J + edgeCountIn G J) +
          ∑ J ∈ Comps \ Nontriv, (crossEdges G U J + edgeCountIn G J) := by
        rw [← sum_union disjoint_sdiff_self_right, union_sdiff_of_subset hNsub]
      have h2 : ∑ J ∈ Comps, 5 * J.card =
          ∑ J ∈ Nontriv, 5 * J.card + ∑ J ∈ Comps \ Nontriv, 5 * J.card := by
        rw [← sum_union disjoint_sdiff_self_right, union_sdiff_of_subset hNsub]
      have hpart1 : ∑ J ∈ Nontriv, (crossEdges G U J + edgeCountIn G J) +
          ∑ J ∈ Nontriv, (if J.card = 2 then 5 else 3 * J.card) ≤ ∑ J ∈ Nontriv, 5 * J.card := by
        rw [← sum_add_distrib]; exact sum_le_sum hnt_le
      have hpart2 : ∑ J ∈ Comps \ Nontriv, (crossEdges G U J + edgeCountIn G J) ≤
          ∑ J ∈ Comps \ Nontriv, 5 * J.card := by
        refine sum_le_sum fun J hJ => ?_
        have hJC := (mem_sdiff.mp hJ).1
        have hJ1 : J.card = 1 := by
          by_contra hne1
          have hJ2 : 2 ≤ J.card := by have := card_pos.mpr (componentsIn_nonempty hJC); omega
          exact (mem_sdiff.mp hJ).2 (mem_filter.mpr ⟨hJC, hJ2⟩)
        exact hsingle_le J hJC hJ1
      omega
    rw [← Finset.mul_sum, hsum_card] at hsum_all
    omega

end Section15S3

/-! ## Section 4 (`Section 1.5.3` + `Section 1.5.4`): Existence of Exterior Singleton & Short-Block Stability -/

section Section15S4

open scoped Classical
open Finset

/-- Bridge any `DecidablePred (G.Adj v)` instance in `Finset.filter` to `degIn G T v`. -/
private lemma card_filter_eq_degIn [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {T : Finset V} {v : V} {inst : DecidablePred (G.Adj v)} :
    (@Finset.filter V (G.Adj v) inst T).card = degIn G T v := by
  unfold degIn; congr 1; ext x; simp

/-- Any induced subgraph `K ⊆ S` of minimum degree `≥ d + 1` survives `IsDegDeletion G S R d`. -/
private lemma IsDegDeletion.subset_of_min_deg [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {S R K : Finset V} {d : ℕ}
    (hdel : IsDegDeletion G S R d) (hKS : K ⊆ S)
    (hKdeg : ∀ v ∈ K, d + 1 ≤ degIn G K v) : K ⊆ R := by
  obtain ⟨hRS, ord, hnd, hmem, hstep⟩ := hdel
  by_contra hnot
  obtain ⟨v0, hv0⟩ := Finset.sdiff_nonempty.mpr hnot
  have hv0K := (mem_sdiff.mp hv0).1
  have hv0NR := (mem_sdiff.mp hv0).2
  have hv0_ord : v0 ∈ ord := (hmem v0).mpr (mem_sdiff.mpr ⟨hKS hv0K, hv0NR⟩)
  obtain ⟨k0, hk0, hget0⟩ := List.getElem_of_mem hv0_ord
  let Idx := (Finset.range ord.length).filter (fun k => ∃ hk : k < ord.length, ord[k]'hk ∈ K)
  have hIdx_ne : Idx.Nonempty := ⟨k0, mem_filter.mpr ⟨mem_range.mpr hk0, hk0, hget0 ▸ hv0K⟩⟩
  let km := Idx.max' hIdx_ne
  obtain ⟨hkm_lt, hkmK⟩ := (mem_filter.mp (max'_mem Idx hIdx_ne)).2
  let v := ord[km]'hkm_lt
  have hKev_sub : K.erase v ⊆ R ∪ (ord.take km).toFinset := by
    intro u hu
    have huv := (mem_erase.mp hu).1
    have huK := mem_of_mem_erase hu
    by_cases huR : u ∈ R
    · exact mem_union_left _ huR
    · apply mem_union_right
      have hu_ord : u ∈ ord := (hmem u).mpr (mem_sdiff.mpr ⟨hKS huK, huR⟩)
      obtain ⟨j, hj, hgetj⟩ := List.getElem_of_mem hu_ord
      have hj_le : j ≤ km := le_max' Idx j (mem_filter.mpr ⟨mem_range.mpr hj, hj, hgetj ▸ huK⟩)
      have hj_ne : j ≠ km := fun h => huv (by rw [← hgetj]; dsimp only [v]; congr 1)
      have hj_lt : j < km := by omega
      rw [List.mem_toFinset]
      have : u = (ord.take km)[j]'(by rw [List.length_take]; omega) := by rw [List.getElem_take, hgetj]
      rw [this]; exact List.getElem_mem _
  have hdeg_eq : degIn G K v = degIn G (K.erase v) v := by
    unfold degIn; congr 1; ext u; simp only [mem_filter, mem_erase]
    exact ⟨fun ⟨huK, hvu⟩ => ⟨⟨hvu.ne.symm, huK⟩, hvu⟩, fun ⟨⟨_, huK⟩, hvu⟩ => ⟨huK, hvu⟩⟩
  have hle := degIn_mono_set G hKev_sub v
  have hmin := hKdeg v hkmK
  have hmax : degIn G (R ∪ (ord.take km).toFinset) v ≤ d :=
    card_filter_eq_degIn.symm.trans_le (hstep ⟨km, hkm_lt⟩)
  omega

/-- Improved linear-forest endpoint picker when at least one merge has occurred (`chains.length < Q.card`):
    since at least one chain is nonsingleton, at most `m - 1` vertices of `Q` are internal
    (`m = Q.card - chains.length`), so any `A ⊆ Q` with `m + 2 ≤ A.card` retains `≥ 3` chain
    endpoints, which cannot all lie in a single chain (each chain has `≤ 2` endpoints). -/
private lemma cliqueChainPartition_pick_two_of_lt [DecidableEq V] {G : SimpleGraph V}
    {S Q : Finset V} {chains : List (List V)}
    (hcp : IsCliqueChainPartition G S Q chains)
    (hlt : chains.length < Q.card)
    {A : Finset V} (hAQ : A ⊆ Q) (hA : (Q.card - chains.length) + 2 ≤ A.card) :
    ∃ (i j : Fin chains.length) (a b : V), i ≠ j ∧ a ∈ A ∧ b ∈ A ∧
      a ∈ chainEnds chains[i] ∧ b ∈ chainEnds chains[j] := by
  have hid := cliqueChainPartition_internal_identity hcp
  let nonSing := (univ : Finset (Fin chains.length)).filter fun i => 2 ≤ chains[i].length
  have hid' : (chainInternals Q chains).card + chains.length + nonSing.card = Q.card := hid
  have hns_pos : 1 ≤ nonSing.card := by
    by_contra h0
    have hns0 : nonSing.card = 0 := by omega
    have hI0 : (chainInternals Q chains).card = 0 := by
      rw [card_eq_zero]; unfold chainInternals; rw [filter_eq_empty_iff]
      intro q hq hall_ne
      obtain ⟨c, hc, hqc⟩ := hcp.2.2.2 q hq
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hc
      have hlen1 : chains[k].length = 1 := by
        obtain ⟨_, _, hne, _, _⟩ := hcp.2.1 _ hc
        have hpos := List.length_pos_iff_ne_nil.mpr hne
        by_contra hne1
        have hmem_ns : (⟨k, hk⟩ : Fin chains.length) ∈ nonSing := mem_filter.mpr ⟨mem_univ _, show 2 ≤ chains[k].length by omega⟩
        exact notMem_empty _ (card_eq_zero.mp hns0 ▸ hmem_ns)
      obtain ⟨_, _, hne, _, _⟩ := hcp.2.1 _ hc
      have hq_end : q ∈ chainEnds (chains[k]'hk) := by
        rw [chainEnds, dif_pos hne, Finset.mem_insert, Finset.mem_singleton]
        obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hqc
        left; rw [List.head_eq_getElem]; congr 1; omega
      exact hall_ne _ hc hq_end
    omega
  have hrem3 : 3 ≤ (A \ chainInternals Q chains).card := by
    have h1 := card_sdiff_add_card_inter A (chainInternals Q chains)
    have h2 := card_le_card (inter_subset_right (s₁ := A) (s₂ := chainInternals Q chains))
    omega
  obtain ⟨a, ha⟩ := card_pos.mp (by omega : 0 < (A \ chainInternals Q chains).card)
  have haA := (mem_sdiff.mp ha).1
  have haNI := (mem_sdiff.mp ha).2
  simp only [chainInternals, mem_filter, hAQ haA, true_and, not_forall, not_not] at haNI
  obtain ⟨ca, hca, ha_end⟩ := haNI
  obtain ⟨ka, hka, rfl⟩ := List.getElem_of_mem hca
  let ia : Fin chains.length := ⟨ka, hka⟩
  have hce_le2 : (chainEnds chains[ia]).card ≤ 2 := by
    unfold chainEnds; split_ifs; exact card_le_two; simp
  have hb_pos : 0 < ((A \ chainInternals Q chains) \ chainEnds chains[ia]).card := by
    have h1 := card_sdiff_add_card_inter (A \ chainInternals Q chains) (chainEnds chains[ia])
    have h2 := card_le_card (inter_subset_right (s₁ := A \ chainInternals Q chains) (s₂ := chainEnds chains[ia]))
    omega
  obtain ⟨b, hb⟩ := card_pos.mp hb_pos
  have hb_rem := (mem_sdiff.mp hb).1
  have hb_nea := (mem_sdiff.mp hb).2
  have hbA := (mem_sdiff.mp hb_rem).1
  have hbNI := (mem_sdiff.mp hb_rem).2
  simp only [chainInternals, mem_filter, hAQ hbA, true_and, not_forall, not_not] at hbNI
  obtain ⟨cb, hcb, hb_end⟩ := hbNI
  obtain ⟨kb, hkb, rfl⟩ := List.getElem_of_mem hcb
  let jb : Fin chains.length := ⟨kb, hkb⟩
  have hij : ia ≠ jb := fun h => by
    have hval : ka = kb := congrArg Fin.val h
    have hEq : chains[jb] = chains[ia] := by change chains[kb]'hkb = chains[ka]'hka; congr 1; exact hval.symm
    exact hb_nea (hEq ▸ hb_end)
  exact ⟨ia, jb, a, b, hij, haA, hbA, ha_end, hb_end⟩

/-- On a longest cycle `C` (`3 ≤ c`), successors of distinct cycle neighbors of an exterior vertex
    `w ∈ S \ C` are non-adjacent. -/
private lemma cycle_ext_indep_succ {G : SimpleGraph V} {S : Finset V} {c : ℕ}
    {C : Fin c → V} (hc3 : 3 ≤ c) (hinj : Function.Injective C) (hCmem : ∀ i, C i ∈ S)
    (hCadj : ∀ i : Fin c, G.Adj (C i) (C ⟨(i.val + 1) % c, Nat.mod_lt _ (by omega)⟩))
    (hmax : ∀ L, c < L → ¬ HasCycleIn G S L)
    {w : V} (hwS : w ∈ S) (hwNC : ∀ i : Fin c, w ≠ C i)
    {i j : Fin c} (hij : i ≠ j) (hwi : G.Adj w (C i)) (hwj : G.Adj w (C j)) :
    ¬ G.Adj (C ⟨(i.val + 1) % c, Nat.mod_lt _ (by omega)⟩)
            (C ⟨(j.val + 1) % c, Nat.mod_lt _ (by omega)⟩) := by
  intro hadj
  -- First `2 ≤ cycDist c i j` via the 2-edge ear `[C i, w, C j]`.
  have hdist2 : 2 ≤ cycDist c i j := by
    have hCiCj : C i ≠ C j := fun h => hij (hinj h)
    have hPsp : IsSimplePath G [C i, w, C j] :=
      ⟨by simp [hwNC j, hCiCj, (hwNC i).symm],
        List.isChain_cons_cons.mpr ⟨hwi.symm, List.isChain_cons_cons.mpr ⟨hwj, List.isChain_singleton _⟩⟩⟩
    have hPmem : ∀ a ∈ [C i, w, C j], a ∈ S := fun a ha => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl; exact hCmem i; exact hwS; exact hCmem j
    have hPint : ∀ k : Fin [C i, w, C j].length, 0 < k.val → k.val + 1 < [C i, w, C j].length →
        ∀ r : Fin c, [C i, w, C j][k] ≠ C r := by
      rintro ⟨kv, hkv⟩ hk0 hkl r; dsimp only at hk0 hkl
      cases kv with | zero => omega | succ m => cases m with | zero => exact hwNC r | succ _ => simp at hkl; omega
    have hear := ear_length_le_cycDist hc3 hinj hCmem hCadj hmax hij hPsp hPmem (by simp)
      (List.cons_ne_nil _ _) rfl rfl hPint
    simpa using hear
  let d := cycFwd c i j
  have hd2 : 2 ≤ d := hdist2.trans (cycDist_le_cycFwd i j)
  have hsum := cycFwd_add_rev hij
  have hrev2 : 2 ≤ cycFwd c j i := hdist2.trans (min_le_right _ _)
  obtain ⟨hinj', hmem', hadj'⟩ := HasCycleIn.rotate (by omega) hinj hCmem hCadj i.val
  let C' : Fin c → V := fun k => C ⟨(k.val + i.val) % c, Nat.mod_lt _ (by omega)⟩
  have hC'0 : C' ⟨0, by omega⟩ = C i := by
    dsimp only [C']; congr 1; exact Fin.ext (by dsimp only; rw [Nat.zero_add, Nat.mod_eq_of_lt i.isLt])
  have hC'1 : C' ⟨1, by omega⟩ = C ⟨(i.val + 1) % c, Nat.mod_lt _ (by omega)⟩ := by
    dsimp only [C']; congr 1; exact Fin.ext (by dsimp only; rw [Nat.add_comm])
  have hC'd : C' ⟨d, by omega⟩ = C j := by
    dsimp only [C', d]; congr 1; exact Fin.ext (by dsimp only; rw [Nat.add_comm]; exact cycFwd_step i j)
  have hC'd1 : C' ⟨d + 1, by omega⟩ = C ⟨(j.val + 1) % c, Nat.mod_lt _ (by omega)⟩ := by
    dsimp only [C', d]; congr 1; exact Fin.ext (by
      dsimp only
      rw [show cycFwd c i j + 1 + i.val = (i.val + cycFwd c i j) + 1 by omega,
        Nat.add_mod, cycFwd_step i j, Nat.add_mod_mod])
  have hwNC' : ∀ r : Fin c, w ≠ C' r := fun r => hwNC _
  have h0d : C' ⟨0, by omega⟩ ≠ C' ⟨d, by omega⟩ := fun h => by
    have := congrArg Fin.val (hinj' h); dsimp only at this; omega
  have h1d1 : C' ⟨1, by omega⟩ ≠ C' ⟨d + 1, by omega⟩ := fun h => by
    have := congrArg Fin.val (hinj' h); dsimp only at this; omega
  let P : List V := [C' ⟨0, by omega⟩, w, C' ⟨d, by omega⟩]
  let Q : List V := [C' ⟨1, by omega⟩, C' ⟨d + 1, by omega⟩]
  have hPsp : IsSimplePath G P :=
    ⟨by simp [P, hwNC', (hwNC' _).symm, h0d],
      List.isChain_cons_cons.mpr ⟨(hC'0 ▸ hwi).symm,
        List.isChain_cons_cons.mpr ⟨hC'd ▸ hwj, List.isChain_singleton _⟩⟩⟩
  have hQsp : IsSimplePath G Q :=
    ⟨by simp [Q, h1d1], List.isChain_cons_cons.mpr ⟨hC'1.symm ▸ hC'd1.symm ▸ hadj, List.isChain_singleton _⟩⟩
  have hPmem : ∀ a ∈ P, a ∈ S := fun a ha => by
    simp only [P, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl; exact hmem' _; exact hwS; exact hmem' _
  have hQmem : ∀ a ∈ Q, a ∈ S := fun a ha => by
    simp only [Q, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl; exact hmem' _; exact hmem' _
  have hPint : ∀ k : Fin P.length, 0 < k.val → k.val + 1 < P.length → ∀ r : Fin c, P[k] ≠ C' r := by
    rintro ⟨kv, hkv⟩ hk0 hkl r; dsimp only at hk0 hkl
    cases kv with | zero => omega | succ m => cases m with | zero => exact hwNC' r | succ _ => simp [P] at hkl; omega
  have hQint : ∀ k : Fin Q.length, 0 < k.val → k.val + 1 < Q.length → ∀ r : Fin c, Q[k] ≠ C' r := by
    rintro ⟨kv, hkv⟩ hk0 hkl r; dsimp only at hk0 hkl; simp [Q] at hkl; omega
  have hPQint : ∀ (k1 : Fin P.length) (k2 : Fin Q.length),
      0 < k1.val → k1.val + 1 < P.length → 0 < k2.val → k2.val + 1 < Q.length → P[k1] ≠ Q[k2] := by
    rintro _ ⟨k2v, _⟩ _ _ hk20 hk2l; dsimp only at hk20 hk2l; simp [Q] at hk2l; omega
  have hcyc := cycle_reconnect hinj' hmem' hadj' (i1 := 0) (j1 := 1) (i2 := d) (j2 := d + 1)
    (by omega) (by omega) (by omega) (by omega) hPsp hQsp hPmem hQmem (by simp [P]) (by simp [Q])
    (List.cons_ne_nil _ _) (List.cons_ne_nil _ _) rfl rfl rfl rfl hPint hQint hPQint
  have hPlen : P.length = 3 := rfl
  have hQlen : Q.length = 2 := rfl
  rw [hPlen, hQlen] at hcyc
  exact hmax _ (by omega) hcyc

/-- On a longest cycle `C` (`3 ≤ c`), predecessors of distinct cycle neighbors of an exterior
    vertex `w ∈ S \ C` are non-adjacent. -/
private lemma cycle_ext_indep_pred {G : SimpleGraph V} {S : Finset V} {c : ℕ}
    {C : Fin c → V} (hc3 : 3 ≤ c) (hinj : Function.Injective C) (hCmem : ∀ i, C i ∈ S)
    (hCadj : ∀ i : Fin c, G.Adj (C i) (C ⟨(i.val + 1) % c, Nat.mod_lt _ (by omega)⟩))
    (hmax : ∀ L, c < L → ¬ HasCycleIn G S L)
    {w : V} (hwS : w ∈ S) (hwNC : ∀ i : Fin c, w ≠ C i)
    {i j : Fin c} (hij : i ≠ j) (hwi : G.Adj w (C i)) (hwj : G.Adj w (C j)) :
    ¬ G.Adj (C ⟨(i.val + c - 1) % c, Nat.mod_lt _ (by omega)⟩)
            (C ⟨(j.val + c - 1) % c, Nat.mod_lt _ (by omega)⟩) := by
  obtain ⟨hinj', hmem', hadj'⟩ := HasCycleIn.reverse (by omega) hinj hCmem hCadj
  let C' : Fin c → V := fun k => C ⟨(c - k.val) % c, Nat.mod_lt _ (by omega)⟩
  let rev : Fin c → Fin c := fun k => ⟨(c - k.val) % c, Nat.mod_lt _ (by omega)⟩
  have hC'_rev : ∀ k : Fin c, C' (rev k) = C k := fun k => by
    dsimp only [C', rev]; congr 1; apply Fin.ext; dsimp only
    have hk := k.isLt
    by_cases h0 : k.val = 0
    · rw [h0, Nat.sub_zero, Nat.mod_self, Nat.sub_zero, Nat.mod_self]
    · have h1 : (c - k.val) % c = c - k.val := Nat.mod_eq_of_lt (by omega)
      rw [h1, show c - (c - k.val) = k.val by omega, Nat.mod_eq_of_lt hk]
  have hC'_succ_rev : ∀ k : Fin c, C' ⟨((rev k).val + 1) % c, Nat.mod_lt _ (by omega)⟩ =
      C ⟨(k.val + c - 1) % c, Nat.mod_lt _ (by omega)⟩ := fun k => by
    dsimp only [C', rev]; congr 1; apply Fin.ext; dsimp only
    have hk := k.isLt
    by_cases h0 : k.val = 0
    · have hm1 : 1 % c = 1 := Nat.mod_eq_of_lt (by omega)
      have hmc1 : (c - 1) % c = c - 1 := Nat.mod_eq_of_lt (by omega)
      rw [h0, Nat.sub_zero, Nat.mod_self, Nat.zero_add, hm1, Nat.zero_add, hmc1]
    · by_cases h1 : k.val = 1
      · have hm : (c - 1) % c = c - 1 := Nat.mod_eq_of_lt (by omega)
        rw [h1, hm, show c - 1 + 1 = c by omega, Nat.mod_self,
          Nat.sub_zero, Nat.mod_self, show 1 + c - 1 = c by omega, Nat.mod_self]
      · have hm1 : (c - k.val) % c = c - k.val := Nat.mod_eq_of_lt (by omega)
        have hm2 : (c - k.val + 1) % c = c - k.val + 1 := Nat.mod_eq_of_lt (by omega)
        rw [hm1, hm2, show c - (c - k.val + 1) = k.val - 1 by omega, Nat.mod_eq_of_lt (by omega),
          show k.val + c - 1 = (k.val - 1) + c by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hrev_ne : rev i ≠ rev j := fun h => hij (hinj ((hC'_rev i).symm.trans ((congrArg C' h).trans (hC'_rev j))))
  have hwi' : G.Adj w (C' (rev i)) := (hC'_rev i).symm ▸ hwi
  have hwj' : G.Adj w (C' (rev j)) := (hC'_rev j).symm ▸ hwj
  have hsucc := cycle_ext_indep_succ (C := C') hc3 hinj' hmem' hadj' hmax hwS (fun k => hwNC _) hrev_ne hwi' hwj'
  rw [hC'_succ_rev i, hC'_succ_rev j] at hsucc
  exact hsucc

/-- Helper: if `F ⊆ Cset` (`5 ≤ deg_F`), `w ∈ S \ Cset` sees `C i` and `C (i + 2)` with
    `C (i + 1) ∈ F`, swapping `C (i + 1)` with `w` creates a longest cycle with exterior singleton
    `C (i + 1)` having 5 cycle neighbors. -/
private lemma cycle_swap_singleton [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S F : Finset V} {c : ℕ} {C : Fin c → V}
    (h2c : IsTwoConnectedOn G S) (hFsub : F ⊆ S) (hFdeg : ∀ v ∈ F, 5 ≤ degIn G F v)
    (hc3 : 3 ≤ c) (hc11 : c ≤ 11) (hinj : Function.Injective C) (hCmem : ∀ i, C i ∈ S)
    (hCadj : ∀ i : Fin c, G.Adj (C i) (C ⟨(i.val + 1) % c, Nat.mod_lt _ (by omega)⟩))
    (hmax : ∀ L, c < L → ¬ HasCycleIn G S L)
    (hFC : F ⊆ Finset.univ.image C) {w : V} (hwS : w ∈ S) (hwNC : ∀ r : Fin c, w ≠ C r)
    (i : Fin c) (hwi : G.Adj w (C i))
    (hwi2 : G.Adj w (C ⟨(i.val + 2) % c, Nat.mod_lt _ (by omega)⟩))
    (hmF : C ⟨(i.val + 1) % c, Nat.mod_lt _ (by omega)⟩ ∈ F) :
    ∃ (c' : ℕ) (C' : Fin c' → V), (c' = 10 ∨ c' = 11) ∧ Function.Injective C' ∧
      (∀ r, C' r ∈ S) ∧
      (∀ r : Fin c', G.Adj (C' r) (C' ⟨(r.val + 1) % c', Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) r.isLt)⟩)) ∧
      (∀ L, c' < L → ¬ HasCycleIn G S L) ∧
      ∃ x ∈ S, (∀ r : Fin c', x ≠ C' r) ∧
        ∃ Uidx : Finset (Fin c'), Uidx.card = 5 ∧ ∀ r : Fin c', G.Adj x (C' r) ↔ r ∈ Uidx := by
  let m : Fin c := ⟨(i.val + 1) % c, Nat.mod_lt _ (by omega)⟩
  let i2 : Fin c := ⟨(i.val + 2) % c, Nat.mod_lt _ (by omega)⟩
  let C' : Fin c → V := fun r => if r = m then w else C r
  have hC'inj : Function.Injective C' := by
    intro a b heq; dsimp only [C'] at heq
    split_ifs at heq with ha hb hb
    · exact ha.trans hb.symm
    · exact (hwNC b heq).elim
    · exact (hwNC a heq.symm).elim
    · exact hinj heq
  have hC'mem : ∀ r, C' r ∈ S := fun r => by dsimp only [C']; split_ifs; exact hwS; exact hCmem r
  have hC'adj : ∀ r : Fin c, G.Adj (C' r) (C' ⟨(r.val + 1) % c, Nat.mod_lt _ (by omega)⟩) := by
    intro r
    let rn : Fin c := ⟨(r.val + 1) % c, Nat.mod_lt _ (by omega)⟩
    have hrn_ne : rn ≠ r := fun h => by
      have hv := congrArg Fin.val h; dsimp only [rn] at hv; have := r.isLt
      by_cases h1 : r.val + 1 < c
      · rw [Nat.mod_eq_of_lt h1] at hv; omega
      · rw [show r.val + 1 = c by omega, Nat.mod_self] at hv; omega
    change G.Adj (C' r) (C' rn)
    dsimp only [C']
    split_ifs with h1 h2 h2
    · exact (hrn_ne (h2.trans h1.symm)).elim
    · have hrn_i2 : rn = i2 := by
        apply Fin.ext; dsimp only [rn, i2]
        have hmval : r.val = (i.val + 1) % c := congrArg Fin.val h1
        rw [hmval, Nat.mod_add_mod, show i.val + 1 + 1 = i.val + 2 by omega]
      rw [hrn_i2]; exact hwi2
    · have hr_i : r = i := by
        have hstep : (r.val + 1) % c = (i.val + 1) % c := congrArg Fin.val h2
        have hr := r.isLt; have hi := i.isLt
        by_cases h1' : r.val + 1 < c <;> by_cases h2' : i.val + 1 < c
        · rw [Nat.mod_eq_of_lt h1', Nat.mod_eq_of_lt h2'] at hstep; exact Fin.ext (by omega)
        · rw [Nat.mod_eq_of_lt h1', show i.val + 1 = c by omega, Nat.mod_self] at hstep; omega
        · rw [show r.val + 1 = c by omega, Nat.mod_self, Nat.mod_eq_of_lt h2'] at hstep; omega
        · exact Fin.ext (by omega)
      rw [hr_i]; exact hwi.symm
    · exact hCadj r
  have hF_sdiff : F \ Finset.univ.image C' = {C m} := by
    ext v; simp only [mem_sdiff, mem_image, mem_univ, true_and, mem_singleton]
    constructor
    · rintro ⟨hvF, hvNC'⟩
      obtain ⟨r, _, rfl⟩ := mem_image.mp (hFC hvF)
      by_cases hrm : r = m
      · exact congrArg C hrm
      · exfalso; exact hvNC' ⟨r, by dsimp only [C']; rw [if_neg hrm]⟩
    · rintro rfl
      refine ⟨hmF, ?_⟩
      rintro ⟨r, hr⟩
      dsimp only [C'] at hr
      split_ifs at hr with hrm
      · exact hwNC m hr
      · exact hrm (hinj hr)
  have hCm_sd : C m ∈ F \ Finset.univ.image C' := hF_sdiff ▸ mem_singleton_self (C m)
  let H := compIn G (F \ Finset.univ.image C') (C m)
  have hHmem : H ∈ componentsIn G (F \ Finset.univ.image C') := mem_image_of_mem _ hCm_sd
  have hHeq : H = {C m} := by
    have hsub : H ⊆ {C m} := hF_sdiff ▸ componentsIn_subset hHmem
    have hmem' : C m ∈ H := mem_filter.mpr ⟨hCm_sd, reachableIn_refl hCm_sd⟩
    exact Subset.antisymm hsub (singleton_subset_iff.mpr hmem')
  have hH1 : H.card = 1 := by rw [hHeq, card_singleton]
  rcases deg4_deletion_exterior_classification h2c hFsub hFdeg hc3 hc11 hC'inj hC'mem hC'adj hmax hHmem with
    ⟨_, hc1011, x, hxeq, Uidx, hU5, hUadj, _⟩ | ⟨h4, _⟩
  · have hx_eq : x = C m := mem_singleton.mp (hHeq ▸ hxeq ▸ mem_singleton_self x)
    refine ⟨c, C', hc1011, hC'inj, hC'mem, hC'adj, hmax, x, hFsub (hx_eq ▸ hmF), ?_, Uidx, hU5, hUadj⟩
    intro r hr; rw [hx_eq] at hr
    exact (mem_sdiff.mp hCm_sd).2 (hr ▸ mem_image_of_mem C' (mem_univ r))
  · omega

/-- Every vertex in a 2-connected block `S` has degree `≥ 2` in `S`. -/
private lemma twoConnected_min_deg_two [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} (h2c : IsTwoConnectedOn G S) {u : V} (hu : u ∈ S) :
    2 ≤ (S.filter (G.Adj u)).card := by
  by_contra hlt
  have h3 := h2c.1
  -- Pick `w ∈ S.erase u` that covers the unique neighbor of `u` (if any).
  obtain ⟨w, hwS, hwu, hno_other⟩ : ∃ w ∈ S, w ≠ u ∧ ∀ v ∈ S.erase w, ¬ G.Adj u v := by
    by_cases h0 : (S.filter (G.Adj u)).card = 0
    · obtain ⟨w, hw⟩ := card_pos.mp (by rw [card_erase_of_mem hu]; omega : 0 < (S.erase u).card)
      refine ⟨w, mem_of_mem_erase hw, (mem_erase.mp hw).1, fun v hv huv => ?_⟩
      exact notMem_empty v (card_eq_zero.mp h0 ▸ mem_filter.mpr ⟨mem_of_mem_erase hv, huv⟩)
    · have h1 : (S.filter (G.Adj u)).card = 1 := by omega
      obtain ⟨w, hw_eq⟩ := card_eq_one.mp h1
      have hwf : w ∈ S.filter (G.Adj u) := hw_eq ▸ mem_singleton_self w
      refine ⟨w, (mem_filter.mp hwf).1, (mem_filter.mp hwf).2.ne.symm, fun v hv huv => ?_⟩
      exact (mem_erase.mp hv).1 (mem_singleton.mp (hw_eq ▸ mem_filter.mpr ⟨mem_of_mem_erase hv, huv⟩))
  have hrem : 0 < ((S.erase w).erase u).card := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hwu.symm, hu⟩), card_erase_of_mem hwS]; omega
  obtain ⟨v, hv⟩ := card_pos.mp hrem
  have hvu := (mem_erase.mp hv).1
  have hv_ew := mem_of_mem_erase hv
  obtain ⟨L, hLsp, hLmem, hLne, hLhd, hLlast⟩ := h2c.2 w hwS u (mem_erase.mpr ⟨hwu.symm, hu⟩) v hv_ew
  cases L with
  | nil => exact hLne rfl
  | cons a t =>
    cases t with
    | nil => exact hvu (hLlast.symm.trans hLhd)
    | cons b t' =>
      exact hno_other b (hLmem b (List.mem_cons_of_mem _ List.mem_cons_self))
        ((hLhd : a = u) ▸ (List.isChain_cons_cons.mp hLsp.2).1)

/-- Direct subgraph transfer of `five_port_singleton_structure` from a supergraph `G' ≥ G` to a
    2-connected subgraph `G` on the same 5-port set `U ⊆ S`: every star component of `G'` retains
    all its leaf edges in `G` (since each leaf has degree `≤ 2` in `G'` and `≥ 2` in `G`), every
    edge component either stays an edge or splits into two singletons, hence `Nontriv_G ⊆ Nontriv_G'`. -/
private lemma transfer_five_port_to_subgraph [DecidableEq V] {G G' : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel G'.Adj] {S U : Finset V}
    (hS10 : 10 ≤ S.card) (h2c : IsTwoConnectedOn G S) (hle : G ≤ G')
    (hUsub : U ⊆ S) (hUcard : U.card = 5)
    (hcomp' : ∀ J' ∈ componentsIn G' (S \ U), J'.card = 1 ∨ J'.card = 2 ∨
      (3 ≤ J'.card ∧ ∃ ctr ∈ J', ∃ w0 ∈ U,
        (∀ u ∈ J'.erase ctr, G'.Adj ctr u) ∧
        (∀ u ∈ J'.erase ctr, ∀ v ∈ J'.erase ctr, ¬ G'.Adj u v) ∧
        (∀ u ∈ J'.erase ctr, ∀ w ∈ U, G'.Adj u w ↔ w = w0)))
    (hN2' : 2 ≤ ((componentsIn G' (S \ U)).filter (fun J => 2 ≤ J.card)).card →
      ∃ a ∈ U, ∃ b ∈ U, a ≠ b ∧
        ∀ J' ∈ (componentsIn G' (S \ U)).filter (fun J => 2 ≤ J.card),
          ∀ v ∈ J', ∀ w ∈ U, G'.Adj v w → w = a ∨ w = b) :
    let Comps := componentsIn G (S \ U)
    let Nontriv := Comps.filter (fun J => 2 ≤ J.card)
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
      edgeCountIn G S + ∑ J ∈ Nontriv, (if J.card = 2 then 5 else 3 * J.card) ≤ 5 * S.card - 15) := by
  intro Comps Nontriv
  let Comps' := componentsIn G' (S \ U)
  let Nontriv' := Comps'.filter (fun J => 2 ≤ J.card)
  -- Helper: `reachableIn G (S \ U) x y → reachableIn G' (S \ U) x y`.
  have hreach_mono : ∀ {x y : V}, reachableIn G (S \ U) x y → reachableIn G' (S \ U) x y := by
    rintro x y ⟨L, ⟨hnd, hch⟩, hmem, hne, hhd, hlast⟩
    exact ⟨L, ⟨hnd, hch.imp (fun _ _ h => hle h)⟩, hmem, hne, hhd, hlast⟩
  -- For any `J ∈ Comps` and `x ∈ J`, `J ⊆ compIn G' (S \ U) x`.
  have hJ_sub_G' : ∀ J ∈ Comps, ∃ J' ∈ Comps', J ⊆ J' := by
    intro J hJ
    obtain ⟨x, hxJ⟩ := componentsIn_nonempty hJ
    have hx_sd : x ∈ S \ U := componentsIn_subset hJ hxJ
    let J' := compIn G' (S \ U) x
    have hJ'mem : J' ∈ Comps' := mem_image_of_mem _ hx_sd
    refine ⟨J', hJ'mem, fun y hyJ => ?_⟩
    obtain ⟨L, hsp, hmem, hne, hhd, hlast⟩ := componentsIn_connected hJ x hxJ y hyJ
    exact mem_filter.mpr ⟨componentsIn_subset hJ hyJ,
      hreach_mono ⟨L, hsp, fun a ha => componentsIn_subset hJ (hmem a ha), hne, hhd, hlast⟩⟩
  -- Key star rigidity: every star `J' ∈ Comps'` (`3 ≤ J'.card`) stays identical in `G`!
  have hstar_rigid : ∀ J' ∈ Comps', 3 ≤ J'.card →
      J' ∈ Comps ∧ ∃ ctr ∈ J', ∃ w0 ∈ U,
        (∀ u ∈ J'.erase ctr, G.Adj ctr u) ∧
        (∀ u ∈ J'.erase ctr, ∀ v ∈ J'.erase ctr, ¬ G.Adj u v) ∧
        (∀ u ∈ J'.erase ctr, ∀ w ∈ U, G.Adj u w ↔ w = w0) := by
    intro J' hJ' hJ'3
    rcases hcomp' J' hJ' with h1 | h2 | ⟨_, ctr, hctr, w0, hw0, hadj', hindep', hsole'⟩
    · omega
    · omega
    · have hleaf_G : ∀ u ∈ J'.erase ctr, G.Adj ctr u ∧ G.Adj u w0 := by
        intro u hu
        have huJ' := mem_of_mem_erase hu
        have huS : u ∈ S := (mem_sdiff.mp (componentsIn_subset hJ' huJ')).1
        have hsub : S.filter (G.Adj u) ⊆ ({ctr, w0} : Finset V) := fun z hz => by
          have hzS := (mem_filter.mp hz).1; have huz' : G'.Adj u z := hle (mem_filter.mp hz).2
          by_cases hzU : z ∈ U
          · rw [(hsole' u hu z hzU).mp huz']; exact mem_insert_of_mem (mem_singleton_self _)
          · have hzJ' : z ∈ J' := componentsIn_no_edge_out hJ' huJ' (mem_sdiff.mpr ⟨hzS, hzU⟩) huz'
            by_cases hzc : z = ctr
            · exact hzc ▸ mem_insert_self _ _
            · exact (hindep' u hu z (mem_erase.mpr ⟨hzc, hzJ'⟩) huz').elim
        have h2 := twoConnected_min_deg_two h2c huS
        have hcw_ne : ctr ≠ w0 := fun h => (mem_sdiff.mp (componentsIn_subset hJ' hctr)).2 (h ▸ hw0)
        have hEq : S.filter (G.Adj u) = {ctr, w0} :=
          eq_of_subset_of_card_le hsub (by rw [card_pair hcw_ne]; exact h2)
        exact ⟨(mem_filter.mp (hEq ▸ mem_insert_self ctr {w0})).2.symm,
          (mem_filter.mp (hEq ▸ mem_insert_of_mem (mem_singleton_self w0))).2⟩
      have hctr_sd : ctr ∈ S \ U := componentsIn_subset hJ' hctr
      have hJ'_eq : J' = compIn G (S \ U) ctr := by
        ext u; simp only [compIn, mem_filter]
        constructor
        · intro huJ'
          refine ⟨componentsIn_subset hJ' huJ', ?_⟩
          by_cases huc : u = ctr
          · subst huc; exact reachableIn_refl hctr_sd
          · have hadj_cu := (hleaf_G u (mem_erase.mpr ⟨huc, huJ'⟩)).1
            exact ⟨[ctr, u], ⟨by simp [Ne.symm huc], List.isChain_cons_cons.mpr ⟨hadj_cu, List.isChain_singleton _⟩⟩,
              fun a ha => by simp only [List.mem_cons, List.not_mem_nil, or_false] at ha; rcases ha with rfl | rfl; exact hctr_sd; exact componentsIn_subset hJ' huJ',
              List.cons_ne_nil _ _, rfl, rfl⟩
        · rintro ⟨hu_sd, hreach⟩
          have hreach' := hreach_mono hreach
          have hJ'eq_c : J' = compIn G' (S \ U) ctr := by
            have hmem_c : compIn G' (S \ U) ctr ∈ Comps' := mem_image_of_mem _ hctr_sd
            by_contra hne
            exact Finset.disjoint_left.mp (componentsIn_pairwiseDisjoint G' (S \ U) hJ' hmem_c hne) hctr
              (mem_filter.mpr ⟨hctr_sd, reachableIn_refl hctr_sd⟩)
          rw [hJ'eq_c]; exact mem_filter.mpr ⟨hu_sd, hreach'⟩
      refine ⟨hJ'_eq ▸ mem_image_of_mem _ hctr_sd, ctr, hctr, w0, hw0,
        fun u hu => (hleaf_G u hu).1,
        fun u hu v hv huv => hindep' u hu v hv (hle huv),
        fun u hu w hw => ⟨fun huw => (hsole' u hu w hw).mp (hle huw), fun hweq => hweq ▸ (hleaf_G u hu).2⟩⟩
  -- Every `J ∈ Comps` is classified on `G`, and `Nontriv ⊆ Nontriv'`!
  have hcomp_class : ∀ J ∈ Comps, J.card = 1 ∨ J.card = 2 ∨
      (3 ≤ J.card ∧ ∃ ctr ∈ J, ∃ w0 ∈ U,
        (∀ u ∈ J.erase ctr, G.Adj ctr u) ∧
        (∀ u ∈ J.erase ctr, ∀ v ∈ J.erase ctr, ¬ G.Adj u v) ∧
        (∀ u ∈ J.erase ctr, ∀ w ∈ U, G.Adj u w ↔ w = w0)) := by
    intro J hJ
    obtain ⟨J', hJ', hJJ'⟩ := hJ_sub_G' J hJ
    have hcard_le := card_le_card hJJ'
    have hpos := card_pos.mpr (componentsIn_nonempty hJ)
    rcases hcomp' J' hJ' with h1 | h2 | ⟨h3, _⟩
    · exact Or.inl (by omega)
    · by_cases hJ1 : J.card = 1; exact Or.inl hJ1; exact Or.inr (Or.inl (by omega))
    · obtain ⟨hJ'inG, hstarG⟩ := hstar_rigid J' hJ' h3
      have hEq : J = J' := by
        obtain ⟨x, hxJ⟩ := componentsIn_nonempty hJ
        by_contra hne
        exact Finset.disjoint_left.mp (componentsIn_pairwiseDisjoint G (S \ U) hJ hJ'inG hne) hxJ (hJJ' hxJ)
      exact Or.inr (Or.inr ⟨hEq ▸ h3, hEq ▸ hstarG⟩)
  have hNontriv_sub : Nontriv ⊆ Nontriv' := by
    intro J hJnt
    have hJ : J ∈ Comps := (mem_filter.mp hJnt).1
    have hJ2 : 2 ≤ J.card := (mem_filter.mp hJnt).2
    obtain ⟨J', hJ', hJJ'⟩ := hJ_sub_G' J hJ
    have hcard_le := card_le_card hJJ'
    rcases hcomp' J' hJ' with h1 | h2 | ⟨h3, _⟩
    · omega
    · have hEq : J = J' := eq_of_subset_of_card_le hJJ' (by omega)
      exact mem_filter.mpr ⟨hEq ▸ hJ', hJ2⟩
    · obtain ⟨hJ'inG, _⟩ := hstar_rigid J' hJ' h3
      have hEq : J = J' := by
        obtain ⟨x, hxJ⟩ := componentsIn_nonempty hJ
        by_contra hne
        exact Finset.disjoint_left.mp (componentsIn_pairwiseDisjoint G (S \ U) hJ hJ'inG hne) hxJ (hJJ' hxJ)
      exact mem_filter.mpr ⟨hEq ▸ hJ', hJ2⟩
  -- Edge-count bounds directly on `G`!
  have hEdge_decomp : edgeCountIn G S = edgeCountIn G U +
      ∑ J ∈ Comps, (crossEdges G U J + edgeCountIn G J) := by
    have hsplit := edgeCountIn_union_disjoint G (A := U) (B := S \ U) disjoint_sdiff_self_right
    rw [union_sdiff_of_subset hUsub] at hsplit
    rw [hsplit, componentsIn_crossEdges_sum G U (S \ U), componentsIn_edgeCountIn_sum G (S \ U)]
    simp only [Comps, Finset.sum_add_distrib]
    omega
  have hEU : edgeCountIn G U ≤ 10 := by
    have := edgeCountIn_le_choose_two G U; rw [hUcard] at this; omega
  have hsum_card : ∑ J ∈ Comps, J.card = S.card - 5 := by
    rw [componentsIn_card_sum G (S \ U)]
    have hadd := card_sdiff_add_card_eq_card hUsub
    rw [hUcard] at hadd; omega
  have hsingle_le : ∀ J ∈ Comps, J.card = 1 → crossEdges G U J + edgeCountIn G J ≤ 5 * J.card := by
    intro J hJ hJ1
    have hdisj : Disjoint U J := Disjoint.mono_right (componentsIn_subset hJ) disjoint_sdiff_self_right
    have ⟨he, hc'⟩ := (comp_edge_cross_bounds (G := G) hdisj).1 hJ1
    rw [hUcard] at hc'; omega
  have hstar_le : ∀ J ∈ Comps, 3 ≤ J.card →
      crossEdges G U J + edgeCountIn G J + 3 * (J.card - 1) ≤ 5 * J.card := by
    intro J hJ hJ3
    have hdisj : Disjoint U J := Disjoint.mono_right (componentsIn_subset hJ) disjoint_sdiff_self_right
    rcases hcomp_class J hJ with h1 | h2 | ⟨_, ctr, hctr, w0, hw0, hadj, hindep, hsole⟩
    · omega
    · omega
    · have ⟨he, hc'⟩ := (comp_edge_cross_bounds (G := G) hdisj).2.2 ctr hctr w0 hw0 hadj hindep hsole
      rw [hUcard] at hc'; omega
  refine ⟨hcomp_class, ?_, ?_, ?_⟩
  · intro hN0
    have hsum : ∑ J ∈ Comps, (crossEdges G U J + edgeCountIn G J) ≤ ∑ J ∈ Comps, 5 * J.card :=
      sum_le_sum fun J hJ => by
        have hJ1 : J.card = 1 := by
          by_contra hne1
          have hJ2 : 2 ≤ J.card := by have := card_pos.mpr (componentsIn_nonempty hJ); omega
          exact notMem_empty J (card_eq_zero.mp hN0 ▸ mem_filter.mpr ⟨hJ, hJ2⟩)
        exact hsingle_le J hJ hJ1
    rw [← Finset.mul_sum, hsum_card] at hsum
    omega
  · intro hN1 J0 hJ0nt
    have hJ0 : J0 ∈ Comps := (mem_filter.mp hJ0nt).1
    have hNeq : Nontriv = {J0} := by
      obtain ⟨A, hA⟩ := card_eq_one.mp hN1
      have hEq : J0 = A := mem_singleton.mp (hA ▸ hJ0nt)
      rw [hA, hEq]
    have hother1 : ∀ J ∈ Comps.erase J0, J.card = 1 := fun J hJ => by
      have hJne := (mem_erase.mp hJ).1; have hJC := mem_of_mem_erase hJ
      by_contra hne1
      have hJ2 : 2 ≤ J.card := by have := card_pos.mpr (componentsIn_nonempty hJC); omega
      exact hJne (mem_singleton.mp (hNeq ▸ mem_filter.mpr ⟨hJC, hJ2⟩))
    have hsplit_sum : ∑ J ∈ Comps, (crossEdges G U J + edgeCountIn G J) =
        (crossEdges G U J0 + edgeCountIn G J0) + ∑ J ∈ Comps.erase J0, (crossEdges G U J + edgeCountIn G J) :=
      (add_sum_erase Comps _ hJ0).symm
    have hsplit_card : ∑ J ∈ Comps, 5 * J.card = 5 * J0.card + ∑ J ∈ Comps.erase J0, 5 * J.card :=
      (add_sum_erase Comps _ hJ0).symm
    have hrest : ∑ J ∈ Comps.erase J0, (crossEdges G U J + edgeCountIn G J) ≤ ∑ J ∈ Comps.erase J0, 5 * J.card :=
      sum_le_sum fun J hJ => hsingle_le J (mem_of_mem_erase hJ) (hother1 J hJ)
    have htot5 : ∑ J ∈ Comps, 5 * J.card = 5 * (S.card - 5) := by rw [← Finset.mul_sum, hsum_card]
    constructor
    · intro hJ02
      have hdisj : Disjoint U J0 := Disjoint.mono_right (componentsIn_subset hJ0) disjoint_sdiff_self_right
      have ⟨he, hc'⟩ := (comp_edge_cross_bounds (G := G) hdisj).2.1 hJ02
      rw [hUcard] at hc'; omega
    · intro hJ03
      have := hstar_le J0 hJ0 hJ03
      omega
  · intro hN2
    have hN2'_ge : 2 ≤ Nontriv'.card := hN2.trans (card_le_card hNontriv_sub)
    obtain ⟨a, haU, b, hbU, hab, honly'⟩ := hN2' hN2'_ge
    have honly : ∀ J ∈ Nontriv, ∀ v ∈ J, ∀ w ∈ U, G.Adj v w → w = a ∨ w = b :=
      fun J hJnt v hv w hw hvw => honly' J (hNontriv_sub hJnt) v hv w hw (hle hvw)
    refine ⟨a, haU, b, hbU, hab, honly, ?_⟩
    let W2 : Finset V := {a, b}
    have hW2sub : W2 ⊆ U := fun w hw => by rcases mem_insert.mp hw with rfl | h; exact haU; rw [mem_singleton.mp h]; exact hbU
    have hW2card : W2.card = 2 := card_pair hab
    have hnt_le : ∀ J ∈ Nontriv,
        crossEdges G U J + edgeCountIn G J + (if J.card = 2 then 5 else 3 * J.card) ≤ 5 * J.card := by
      intro J hJnt
      have hJ : J ∈ Comps := (mem_filter.mp hJnt).1
      have hJ2 : 2 ≤ J.card := (mem_filter.mp hJnt).2
      have hdisj : Disjoint W2 J := Disjoint.mono hW2sub (componentsIn_subset hJ) disjoint_sdiff_self_right
      have hceq : crossEdges G U J = crossEdges G W2 J :=
        crossEdges_eq_of_ports_subset hW2sub fun v hv w hw hvw => by
          rcases honly J hJnt v hv w hw hvw with rfl | rfl
          · exact mem_insert_self _ _
          · exact mem_insert_of_mem (mem_singleton_self _)
      rw [hceq]
      rcases hcomp_class J hJ with h1 | h2 | ⟨h3, ctr, hctr, w0, hw0U, hadj, hindep, hsole⟩
      · omega
      · rw [if_pos h2]
        have ⟨he, hc'⟩ := (comp_edge_cross_bounds (G := G) hdisj).2.1 h2
        rw [hW2card] at hc'; omega
      · rw [if_neg (by omega : J.card ≠ 2)]
        have hw0_W2 : w0 ∈ W2 := by
          obtain ⟨u, hu⟩ := card_pos.mp (by rw [card_erase_of_mem hctr]; omega : 0 < (J.erase ctr).card)
          have huw0 : G.Adj u w0 := (hsole u hu w0 hw0U).mpr rfl
          rcases honly J hJnt u (mem_of_mem_erase hu) w0 hw0U huw0 with rfl | rfl
          · exact mem_insert_self _ _
          · exact mem_insert_of_mem (mem_singleton_self _)
        have ⟨he, hc'⟩ := (comp_edge_cross_bounds (G := G) hdisj).2.2 ctr hctr w0 hw0_W2 hadj hindep
          (fun u hu w hw => hsole u hu w (hW2sub hw))
        rw [hW2card] at hc'; omega
    have hsum_all : ∑ J ∈ Comps, (crossEdges G U J + edgeCountIn G J) +
        ∑ J ∈ Nontriv, (if J.card = 2 then 5 else 3 * J.card) ≤ ∑ J ∈ Comps, 5 * J.card := by
      have hNsub : Nontriv ⊆ Comps := filter_subset _ _
      have h1 : ∑ J ∈ Comps, (crossEdges G U J + edgeCountIn G J) =
          ∑ J ∈ Nontriv, (crossEdges G U J + edgeCountIn G J) +
          ∑ J ∈ Comps \ Nontriv, (crossEdges G U J + edgeCountIn G J) := by
        rw [← sum_union disjoint_sdiff_self_right, union_sdiff_of_subset hNsub]
      have h2 : ∑ J ∈ Comps, 5 * J.card =
          ∑ J ∈ Nontriv, 5 * J.card + ∑ J ∈ Comps \ Nontriv, 5 * J.card := by
        rw [← sum_union disjoint_sdiff_self_right, union_sdiff_of_subset hNsub]
      have hpart1 : ∑ J ∈ Nontriv, (crossEdges G U J + edgeCountIn G J) +
          ∑ J ∈ Nontriv, (if J.card = 2 then 5 else 3 * J.card) ≤ ∑ J ∈ Nontriv, 5 * J.card := by
        rw [← sum_add_distrib]; exact sum_le_sum hnt_le
      have hpart2 : ∑ J ∈ Comps \ Nontriv, (crossEdges G U J + edgeCountIn G J) ≤
          ∑ J ∈ Comps \ Nontriv, 5 * J.card := by
        refine sum_le_sum fun J hJ => ?_
        have hJC := (mem_sdiff.mp hJ).1
        have hJ1 : J.card = 1 := by
          by_contra hne1
          have hJ2 : 2 ≤ J.card := by have := card_pos.mpr (componentsIn_nonempty hJC); omega
          exact (mem_sdiff.mp hJ).2 (mem_filter.mpr ⟨hJC, hJ2⟩)
        exact hsingle_le J hJC hJ1
      omega
    rw [← Finset.mul_sum, hsum_card] at hsum_all
    omega

/-- Exact edge-count sum identity along a degree deletion `IsDegDeletion G S R d`. -/
private lemma IsDegDeletion.edgeCountIn_eq_sum [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {S R : Finset V} {ord : List V}
    (hRS : R ⊆ S) (hnd : ord.Nodup) (hmem : ∀ x, x ∈ ord ↔ x ∈ S \ R) :
    edgeCountIn G S = edgeCountIn G R +
      ∑ k ∈ Finset.range ord.length,
        (if hk : k < ord.length then degIn G (R ∪ (ord.take k).toFinset) (ord[k]'hk) else 0) := by
  have hpref : ∀ m ≤ ord.length,
      edgeCountIn G (R ∪ (ord.take m).toFinset) = edgeCountIn G R +
        ∑ k ∈ Finset.range m,
          (if hk : k < ord.length then degIn G (R ∪ (ord.take k).toFinset) (ord[k]'hk) else 0) := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ k ih =>
      intro hk_le
      have hk_lt : k < ord.length := by omega
      have htake : (ord.take (k + 1)).toFinset = insert (ord[k]'hk_lt) (ord.take k).toFinset := by
        rw [List.take_succ_eq_append_getElem hk_lt, List.toFinset_append, List.toFinset_cons,
          List.toFinset_nil, union_comm, insert_empty_eq, singleton_union]
      have hnot_in : ord[k]'hk_lt ∉ R ∪ (ord.take k).toFinset := by
        intro hmemU
        rcases mem_union.mp hmemU with hR | hT
        · exact (mem_sdiff.mp ((hmem _).mp (List.getElem_mem hk_lt))).2 hR
        · rw [List.mem_toFinset] at hT
          obtain ⟨j, hj, hgetj⟩ := List.getElem_of_mem hT
          have hjk : j < k := by rw [List.length_take] at hj; omega
          rw [List.getElem_take] at hgetj
          have := (List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨j, by omega⟩) (a₂ := ⟨k, hk_lt⟩) hgetj
          have := congrArg Fin.val this; dsimp only at this; omega
      rw [htake, union_insert, edgeCountIn_insert G hnot_in, ih (by omega),
        Finset.sum_range_succ, dif_pos hk_lt]
      omega
  have hfull := hpref ord.length (le_refl _)
  have hS_eq : R ∪ (ord.take ord.length).toFinset = S := by
    rw [List.take_length]; ext x; simp only [mem_union, List.mem_toFinset, hmem, mem_sdiff]
    exact ⟨fun h => h.elim (fun hr => hRS hr) (fun hs => hs.1),
      fun hx => if hr : x ∈ R then Or.inl hr else Or.inr ⟨hx, hr⟩⟩
  rw [hS_eq] at hfull
  exact hfull

/-- Helper for `s4_case_z10` when `c = 11` and `C (a0 + 1) ∉ F`: rotates `C` to `a0`, rules out
    every second 2-gap via `cycle_swap_singleton`, and reaches a contradiction against the 7-clique
    `R ⊆ F` via the independent triples `{C' 3, C' 6, C' 9}` and `{C' 4, C' 7, C' 10}`. -/
private lemma s4_case_z10_c11 [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S F R : Finset V} {C : Fin 11 → V}
    (h2c : IsTwoConnectedOn G S) (hFdel4 : IsDegDeletion G S F 4) (hFdeg : ∀ v ∈ F, 5 ≤ degIn G F v)
    (hinj : Function.Injective C) (hCmem : ∀ i, C i ∈ S)
    (hCadj : ∀ i : Fin 11, G.Adj (C i) (C ⟨(i.val + 1) % 11, Nat.mod_lt _ (by omega)⟩))
    (hmax : ∀ L, 11 < L → ¬ HasCycleIn G S L)
    (hFC : F ⊆ Finset.univ.image C) (hF10 : F.card = 10)
    (hRsub : R ⊆ S) (hR7 : R.card = 7) (hRcliq : ∀ u ∈ R, ∀ v ∈ R, u ≠ v → G.Adj u v)
    {w : V} (hwS : w ∈ S) (hwNC : ∀ i : Fin 11, w ≠ C i)
    (hwdeg4 : degIn G (Finset.univ.image C) w = 4)
    (a0 : Fin 11) (ha0 : G.Adj w (C a0))
    (ha02 : G.Adj w (C ⟨(a0.val + 2) % 11, Nat.mod_lt _ (by omega)⟩))
    (hmidF : C ⟨(a0.val + 1) % 11, Nat.mod_lt _ (by omega)⟩ ∉ F) :
    ∃ (c' : ℕ) (C' : Fin c' → V), (c' = 10 ∨ c' = 11) ∧ Function.Injective C' ∧
      (∀ r, C' r ∈ S) ∧
      (∀ r : Fin c', G.Adj (C' r) (C' ⟨(r.val + 1) % c', Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) r.isLt)⟩)) ∧
      (∀ L, c' < L → ¬ HasCycleIn G S L) ∧
      ∃ x ∈ S, (∀ r : Fin c', x ≠ C' r) ∧
        ∃ Uidx : Finset (Fin c'), Uidx.card = 5 ∧ ∀ r : Fin c', G.Adj x (C' r) ↔ r ∈ Uidx := by
  have hFsub : F ⊆ S := hFdel4.1
  let Cset := Finset.univ.image C
  have hCcard : Cset.card = 11 := by rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
  obtain ⟨hinj', hC'mem, hC'adj⟩ := HasCycleIn.rotate (by omega) hinj hCmem hCadj a0.val
  let C' : Fin 11 → V := fun r => C ⟨(r.val + a0.val) % 11, Nat.mod_lt _ (by omega)⟩
  have hC'set_eq : Finset.univ.image C' = Cset := by
    ext v; simp only [mem_image, mem_univ, true_and, C', Cset]
    constructor
    · rintro ⟨r, rfl⟩; exact ⟨_, rfl⟩
    · rintro ⟨r, rfl⟩
      refine ⟨⟨(r.val + (11 - a0.val)) % 11, Nat.mod_lt _ (by omega)⟩, ?_⟩
      apply congrArg C; apply Fin.ext; dsimp only
      have hr := r.isLt; have ha0lt := a0.isLt
      rw [Nat.mod_add_mod, show r.val + (11 - a0.val) + a0.val = r.val + 11 by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hr]
  have hwNC' : ∀ r : Fin 11, w ≠ C' r := fun r => hwNC _
  have hC'1_NF : C' ⟨1, by omega⟩ ∉ F := by
    have heq : C' ⟨1, by omega⟩ = C ⟨(a0.val + 1) % 11, Nat.mod_lt _ (by omega)⟩ :=
      congrArg C (Fin.ext (by dsimp only; rw [Nat.add_comm]))
    rw [heq]; exact hmidF
  have hother_F : ∀ r : Fin 11, r.val ≠ 1 → C' r ∈ F := by
    intro r hr1
    by_contra hrNF
    have h2sub : ({C' ⟨1, by omega⟩, C' r} : Finset V) ⊆ Cset \ F := fun v hv => by
      rcases mem_insert.mp hv with rfl | h
      · exact mem_sdiff.mpr ⟨hC'set_eq ▸ mem_image_of_mem C' (mem_univ _), hC'1_NF⟩
      · rw [mem_singleton.mp h]; exact mem_sdiff.mpr ⟨hC'set_eq ▸ mem_image_of_mem C' (mem_univ _), hrNF⟩
    have hne1r : C' ⟨1, by omega⟩ ≠ C' r := fun h => hr1 (congrArg Fin.val (hinj' h)).symm
    have hle := card_le_card h2sub
    rw [card_pair hne1r] at hle
    have h1 : (Cset \ F).card + F.card = Cset.card := card_sdiff_add_card_eq_card hFC
    omega
  let Nw' : Finset (Fin 11) := univ.filter (fun r : Fin 11 => G.Adj w (C' r))
  have hNw'4 : Nw'.card = 4 := by
    have himg : Nw'.image C' = Cset.filter (G.Adj w) := by
      ext v; simp only [mem_image, mem_filter, mem_univ, true_and, Nw', ← hC'set_eq]
      constructor
      · rintro ⟨r, hadj, rfl⟩; exact ⟨⟨r, rfl⟩, hadj⟩
      · rintro ⟨⟨r, rfl⟩, hadj⟩; exact ⟨r, hadj, rfl⟩
    rw [← card_image_of_injective Nw' hinj', himg]
    exact hwdeg4
  have h0_Nw' : (⟨0, by omega⟩ : Fin 11) ∈ Nw' := by
    simp only [Nw', mem_filter, mem_univ, true_and, C']
    have : (⟨(0 + a0.val) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) = a0 :=
      Fin.ext (by dsimp only; rw [Nat.zero_add, Nat.mod_eq_of_lt a0.isLt])
    rw [this]; exact ha0
  have h2_Nw' : (⟨2, by omega⟩ : Fin 11) ∈ Nw' := by
    simp only [Nw', mem_filter, mem_univ, true_and, C']
    have : (⟨(2 + a0.val) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) = ⟨(a0.val + 2) % 11, Nat.mod_lt _ (by omega)⟩ :=
      Fin.ext (by dsimp only; rw [Nat.add_comm])
    rw [this]; exact ha02
  -- If ANY other 2-gap exists in `Nw'`, its midpoint is in `F`, so `cycle_swap_singleton` wins!
  by_cases hex_other2 : ∃ i ∈ Nw', i.val ≠ 0 ∧ (⟨(i.val + 2) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) ∈ Nw'
  · obtain ⟨i, hi, hi0, hi2⟩ := hex_other2
    have hmid_ne1 : (⟨(i.val + 1) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11).val ≠ 1 := by
      dsimp only; have := i.isLt; omega
    exact cycle_swap_singleton h2c hFsub hFdeg (by omega) (by omega) hinj' hC'mem hC'adj hmax
      (hC'set_eq.symm ▸ hFC) hwS hwNC' i (mem_filter.mp hi).2 (mem_filter.mp hi2).2 (hother_F _ hmid_ne1)
  push Not at hex_other2
  -- Now `Nw' = {0, 2, 5, 8}`!
  have hNw'_nc : ∀ i ∈ Nw', ∀ j ∈ Nw', i ≠ j → 2 ≤ cycDist 11 i j := by
    intro i hi j hj hij
    have hCiCj : C' i ≠ C' j := fun h => hij (hinj' h)
    have hPsp : IsSimplePath G [C' i, w, C' j] :=
      ⟨by simp [hwNC' j, hCiCj, (hwNC' i).symm],
        List.isChain_cons_cons.mpr ⟨(mem_filter.mp hi).2.symm,
          List.isChain_cons_cons.mpr ⟨(mem_filter.mp hj).2, List.isChain_singleton _⟩⟩⟩
    have hPmem : ∀ a ∈ [C' i, w, C' j], a ∈ S := fun a ha => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl; exact hC'mem i; exact hwS; exact hC'mem j
    have hPint : ∀ k : Fin [C' i, w, C' j].length, 0 < k.val → k.val + 1 < [C' i, w, C' j].length →
        ∀ r : Fin 11, [C' i, w, C' j][k] ≠ C' r := by
      rintro ⟨kv, hkv⟩ hk0' hkl r; dsimp only at hk0' hkl
      cases kv with | zero => omega | succ m => cases m with | zero => exact hwNC' r | succ _ => simp at hkl; omega
    have hear := ear_length_le_cycDist (by omega) hinj' hC'mem hC'adj hmax hij hPsp hPmem (by simp)
      (List.cons_ne_nil _ _) rfl rfl hPint
    simpa using hear
  have hNw'_in58 : ∀ i ∈ (Nw'.erase ⟨0, by omega⟩).erase ⟨2, by omega⟩, 5 ≤ i.val ∧ i.val ≤ 8 := by
    intro i hi
    have hi2 := (mem_erase.mp hi).1
    have hi0 := (mem_erase.mp (mem_of_mem_erase hi)).1
    have hiN := mem_of_mem_erase (mem_of_mem_erase hi)
    have hne0 : i.val ≠ 0 := fun h => hi0 (Fin.ext h)
    have hne2 : i.val ≠ 2 := fun h => hi2 (Fin.ext h)
    have hne1 : i.val ≠ 1 := fun h1 => by
      have hd := hNw'_nc ⟨0, by omega⟩ h0_Nw' i hiN hi0.symm
      have hf : cycFwd 11 ⟨0, by omega⟩ i = 1 := by rw [cycFwd_eq_sub_of_le (by dsimp only; omega)]; dsimp only; omega
      have := cycDist_le_cycFwd ⟨0, by omega⟩ i; omega
    have hne3 : i.val ≠ 3 := fun h3 => by
      have hd := hNw'_nc ⟨2, by omega⟩ h2_Nw' i hiN hi2.symm
      have hf : cycFwd 11 ⟨2, by omega⟩ i = 1 := by rw [cycFwd_eq_sub_of_le (by dsimp only; omega)]; dsimp only; omega
      have := cycDist_le_cycFwd ⟨2, by omega⟩ i; omega
    have hne10 : i.val ≠ 10 := fun h10 => by
      have hd := hNw'_nc i hiN ⟨0, by omega⟩ h0_Nw' hi0
      have hf : cycFwd 11 i ⟨0, by omega⟩ = 1 := by rw [cycFwd_eq_of_gt (by dsimp only; omega)]; dsimp only; omega
      have := cycDist_le_cycFwd i ⟨0, by omega⟩; omega
    have hne4 : i.val ≠ 4 := fun h4 => by
      have h4mem : (⟨((⟨2, by omega⟩ : Fin 11).val + 2) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) ∈ Nw' := by
        convert hiN using 1; apply Fin.ext; dsimp only; omega
      exact hex_other2 ⟨2, by omega⟩ h2_Nw' (by dsimp only; omega) h4mem
    have hne9 : i.val ≠ 9 := fun h9 => by
      have h9mem : (⟨(i.val + 2) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) ∈ Nw' := by
        convert h0_Nw' using 1; apply Fin.ext; dsimp only; omega
      exact hex_other2 i hiN (by omega) h9mem
    have := i.isLt; omega
  have hrem2 : ((Nw'.erase ⟨0, by omega⟩).erase ⟨2, by omega⟩).card = 2 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨by simp [Fin.ext_iff], h2_Nw'⟩), card_erase_of_mem h0_Nw', hNw'4]
  obtain ⟨u1, hu1, u2, hu2, hu12⟩ := one_lt_card.mp (Nat.lt_of_lt_of_eq (by decide : 1 < 2) hrem2.symm)
  have hb1 := hNw'_in58 u1 hu1; have hb2 := hNw'_in58 u2 hu2
  have hu1N := mem_of_mem_erase (mem_of_mem_erase hu1)
  have hu2N := mem_of_mem_erase (mem_of_mem_erase hu2)
  have hdiff3 : ∀ a b : Fin 11, a ∈ Nw' → b ∈ Nw' → 5 ≤ a.val → b.val ≤ 8 → a.val < b.val → 3 ≤ b.val - a.val := by
    intro a b ha hb ha5 hb8 hlt
    have hab : a ≠ b := fun h => by rw [h] at hlt; omega
    have hd2 := hNw'_nc a ha b hb hab
    have hf : cycFwd 11 a b = b.val - a.val := cycFwd_eq_sub_of_le (le_of_lt hlt)
    have hle := cycDist_le_cycFwd a b
    have hne2 : b.val - a.val ≠ 2 := fun h2 =>
      hex_other2 a ha (by omega) ((show b = ⟨(a.val + 2) % 11, _⟩ from Fin.ext (by dsimp only; omega)) ▸ hb)
    omega
  have h5_Nw' : (⟨5, by omega⟩ : Fin 11) ∈ Nw' := by
    have hval_ne : u1.val ≠ u2.val := fun h => hu12 (Fin.ext h)
    by_cases hlt : u1.val < u2.val
    · have := hdiff3 u1 u2 hu1N hu2N hb1.1 hb2.2 hlt
      exact (show u1 = ⟨5, by omega⟩ from Fin.ext (by dsimp only; omega)) ▸ hu1N
    · have := hdiff3 u2 u1 hu2N hu1N hb2.1 hb1.2 (by omega)
      exact (show u2 = ⟨5, by omega⟩ from Fin.ext (by dsimp only; omega)) ▸ hu2N
  have h8_Nw' : (⟨8, by omega⟩ : Fin 11) ∈ Nw' := by
    have hval_ne : u1.val ≠ u2.val := fun h => hu12 (Fin.ext h)
    by_cases hlt : u1.val < u2.val
    · have := hdiff3 u1 u2 hu1N hu2N hb1.1 hb2.2 hlt
      exact (show u2 = ⟨8, by omega⟩ from Fin.ext (by dsimp only; omega)) ▸ hu2N
    · have := hdiff3 u2 u1 hu2N hu1N hb2.1 hb1.2 (by omega)
      exact (show u1 = ⟨8, by omega⟩ from Fin.ext (by dsimp only; omega)) ▸ hu1N
  -- Now `Succ = {C' 3, C' 6, C' 9}` and `Pred = {C' 4, C' 7, C' 10}` are independent triples in `F`,
  -- leaving room for at most `4 + 1 + 1 = 6 < 7` vertices of the 7-clique `R ⊆ F`, contradiction!
  exfalso
  have hRdeg : ∀ v ∈ R, 4 + 1 ≤ degIn G R v := fun v hv => by
    have hEq : R.filter (G.Adj v) = R.erase v := by
      ext u; simp only [mem_filter, mem_erase]
      exact ⟨fun ⟨huR, hvu⟩ => ⟨hvu.ne.symm, huR⟩, fun ⟨huv, huR⟩ => ⟨huR, hRcliq v hv u huR huv.symm⟩⟩
    unfold degIn; rw [hEq, card_erase_of_mem hv, hR7]; omega
  have hRF : R ⊆ F := IsDegDeletion.subset_of_min_deg hFdel4 hRsub hRdeg
  let Succ : Finset V := {C' ⟨3, by omega⟩, C' ⟨6, by omega⟩, C' ⟨9, by omega⟩}
  let Pred : Finset V := {C' ⟨4, by omega⟩, C' ⟨7, by omega⟩, C' ⟨10, by omega⟩}
  let Rest : Finset V := {C' ⟨0, by omega⟩, C' ⟨2, by omega⟩, C' ⟨5, by omega⟩, C' ⟨8, by omega⟩}
  have hfin : ∀ (a b : Fin 11), a.val = b.val → C' a = C' b := fun _ _ h => congrArg C' (Fin.ext h)
  have hSucc_ind : ∀ u ∈ Succ, ∀ v ∈ Succ, ¬ G.Adj u v := by
    have h25 : ¬ G.Adj (C' ⟨3, by omega⟩) (C' ⟨6, by omega⟩) := by
      have h := cycle_ext_indep_succ (C := C') (by omega) hinj' hC'mem hC'adj hmax hwS hwNC'
        (i := ⟨2, by omega⟩) (j := ⟨5, by omega⟩) (by simp [Fin.ext_iff]) (mem_filter.mp h2_Nw').2 (mem_filter.mp h5_Nw').2
      rw [hfin ⟨3, by omega⟩ ⟨((⟨2, by omega⟩ : Fin 11).val + 1) % 11, Nat.mod_lt _ (by omega)⟩ rfl,
          hfin ⟨6, by omega⟩ ⟨((⟨5, by omega⟩ : Fin 11).val + 1) % 11, Nat.mod_lt _ (by omega)⟩ rfl]
      exact h
    have h28 : ¬ G.Adj (C' ⟨3, by omega⟩) (C' ⟨9, by omega⟩) := by
      have h := cycle_ext_indep_succ (C := C') (by omega) hinj' hC'mem hC'adj hmax hwS hwNC'
        (i := ⟨2, by omega⟩) (j := ⟨8, by omega⟩) (by simp [Fin.ext_iff]) (mem_filter.mp h2_Nw').2 (mem_filter.mp h8_Nw').2
      rw [hfin ⟨3, by omega⟩ ⟨((⟨2, by omega⟩ : Fin 11).val + 1) % 11, Nat.mod_lt _ (by omega)⟩ rfl,
          hfin ⟨9, by omega⟩ ⟨((⟨8, by omega⟩ : Fin 11).val + 1) % 11, Nat.mod_lt _ (by omega)⟩ rfl]
      exact h
    have h58 : ¬ G.Adj (C' ⟨6, by omega⟩) (C' ⟨9, by omega⟩) := by
      have h := cycle_ext_indep_succ (C := C') (by omega) hinj' hC'mem hC'adj hmax hwS hwNC'
        (i := ⟨5, by omega⟩) (j := ⟨8, by omega⟩) (by simp [Fin.ext_iff]) (mem_filter.mp h5_Nw').2 (mem_filter.mp h8_Nw').2
      rw [hfin ⟨6, by omega⟩ ⟨((⟨5, by omega⟩ : Fin 11).val + 1) % 11, Nat.mod_lt _ (by omega)⟩ rfl,
          hfin ⟨9, by omega⟩ ⟨((⟨8, by omega⟩ : Fin 11).val + 1) % 11, Nat.mod_lt _ (by omega)⟩ rfl]
      exact h
    intro u hu v hv
    simp only [Succ, mem_insert, mem_singleton] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
    · exact fun h => h.ne rfl
    · exact h25
    · exact h28
    · exact fun h => h25 h.symm
    · exact fun h => h.ne rfl
    · exact h58
    · exact fun h => h28 h.symm
    · exact fun h => h58 h.symm
    · exact fun h => h.ne rfl
  have hPred_ind : ∀ u ∈ Pred, ∀ v ∈ Pred, ¬ G.Adj u v := by
    have h58 : ¬ G.Adj (C' ⟨4, by omega⟩) (C' ⟨7, by omega⟩) := by
      have h := cycle_ext_indep_pred (C := C') (by omega) hinj' hC'mem hC'adj hmax hwS hwNC'
        (i := ⟨5, by omega⟩) (j := ⟨8, by omega⟩) (by simp [Fin.ext_iff]) (mem_filter.mp h5_Nw').2 (mem_filter.mp h8_Nw').2
      rw [hfin ⟨4, by omega⟩ ⟨((⟨5, by omega⟩ : Fin 11).val + 11 - 1) % 11, Nat.mod_lt _ (by omega)⟩ (by dsimp only),
          hfin ⟨7, by omega⟩ ⟨((⟨8, by omega⟩ : Fin 11).val + 11 - 1) % 11, Nat.mod_lt _ (by omega)⟩ (by dsimp only)]
      exact h
    have h50 : ¬ G.Adj (C' ⟨4, by omega⟩) (C' ⟨10, by omega⟩) := by
      have h := cycle_ext_indep_pred (C := C') (by omega) hinj' hC'mem hC'adj hmax hwS hwNC'
        (i := ⟨5, by omega⟩) (j := ⟨0, by omega⟩) (by simp [Fin.ext_iff]) (mem_filter.mp h5_Nw').2 (mem_filter.mp h0_Nw').2
      rw [hfin ⟨4, by omega⟩ ⟨((⟨5, by omega⟩ : Fin 11).val + 11 - 1) % 11, Nat.mod_lt _ (by omega)⟩ (by dsimp only),
          hfin ⟨10, by omega⟩ ⟨((⟨0, by omega⟩ : Fin 11).val + 11 - 1) % 11, Nat.mod_lt _ (by omega)⟩ (by dsimp only)]
      exact h
    have h80 : ¬ G.Adj (C' ⟨7, by omega⟩) (C' ⟨10, by omega⟩) := by
      have h := cycle_ext_indep_pred (C := C') (by omega) hinj' hC'mem hC'adj hmax hwS hwNC'
        (i := ⟨8, by omega⟩) (j := ⟨0, by omega⟩) (by simp [Fin.ext_iff]) (mem_filter.mp h8_Nw').2 (mem_filter.mp h0_Nw').2
      rw [hfin ⟨7, by omega⟩ ⟨((⟨8, by omega⟩ : Fin 11).val + 11 - 1) % 11, Nat.mod_lt _ (by omega)⟩ (by dsimp only),
          hfin ⟨10, by omega⟩ ⟨((⟨0, by omega⟩ : Fin 11).val + 11 - 1) % 11, Nat.mod_lt _ (by omega)⟩ (by dsimp only)]
      exact h
    intro u hu v hv
    simp only [Pred, mem_insert, mem_singleton] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
    · exact fun h => h.ne rfl
    · exact h58
    · exact h50
    · exact fun h => h58 h.symm
    · exact fun h => h.ne rfl
    · exact h80
    · exact fun h => h50 h.symm
    · exact fun h => h80 h.symm
    · exact fun h => h.ne rfl
  have hRS_le1 : (R ∩ Succ).card ≤ 1 := by
    by_contra hgt
    obtain ⟨u, hu, v, hv, huv⟩ := one_lt_card.mp (by omega : 1 < (R ∩ Succ).card)
    exact hSucc_ind u (mem_inter.mp hu).2 v (mem_inter.mp hv).2 (hRcliq u (mem_inter.mp hu).1 v (mem_inter.mp hv).1 huv)
  have hRP_le1 : (R ∩ Pred).card ≤ 1 := by
    by_contra hgt
    obtain ⟨u, hu, v, hv, huv⟩ := one_lt_card.mp (by omega : 1 < (R ∩ Pred).card)
    exact hPred_ind u (mem_inter.mp hu).2 v (mem_inter.mp hv).2 (hRcliq u (mem_inter.mp hu).1 v (mem_inter.mp hv).1 huv)
  have hR_cov : R ⊆ (R ∩ Succ) ∪ ((R ∩ Pred) ∪ Rest) := by
    intro v hvR
    have hvF := hRF hvR
    have hvC' : v ∈ Finset.univ.image C' := by rw [hC'set_eq]; exact hFC hvF
    obtain ⟨r, _, rfl⟩ := mem_image.mp hvC'
    have hr1 : r.val ≠ 1 := fun h1 => hC'1_NF ((show r = ⟨1, by omega⟩ from Fin.ext h1) ▸ hvF)
    rcases r with ⟨rv, hrv⟩; dsimp only at hr1
    interval_cases rv
    · exact mem_union_right _ (mem_union_right _ (by simp only [Rest, mem_insert, mem_singleton, true_or]))
    · exact (hr1 rfl).elim
    · exact mem_union_right _ (mem_union_right _ (by simp only [Rest, mem_insert, mem_singleton, true_or, or_true]))
    · exact mem_union_left _ (mem_inter.mpr ⟨hvR, by simp only [Succ, mem_insert, mem_singleton, true_or]⟩)
    · exact mem_union_right _ (mem_union_left _ (mem_inter.mpr ⟨hvR, by simp only [Pred, mem_insert, mem_singleton, true_or]⟩))
    · exact mem_union_right _ (mem_union_right _ (by simp only [Rest, mem_insert, mem_singleton, true_or, or_true]))
    · exact mem_union_left _ (mem_inter.mpr ⟨hvR, by simp only [Succ, mem_insert, mem_singleton, true_or, or_true]⟩)
    · exact mem_union_right _ (mem_union_left _ (mem_inter.mpr ⟨hvR, by simp only [Pred, mem_insert, mem_singleton, true_or, or_true]⟩))
    · exact mem_union_right _ (mem_union_right _ (by simp only [Rest, mem_insert, mem_singleton, or_true]))
    · exact mem_union_left _ (mem_inter.mpr ⟨hvR, by simp only [Succ, mem_insert, mem_singleton, or_true]⟩)
    · exact mem_union_right _ (mem_union_left _ (mem_inter.mpr ⟨hvR, by simp only [Pred, mem_insert, mem_singleton, or_true]⟩))
  have hRest_le4 : Rest.card ≤ 4 := by
    dsimp only [Rest]
    exact (card_insert_le _ _).trans (by have := card_insert_le (C' ⟨2, by omega⟩) {C' ⟨5, by omega⟩, C' ⟨8, by omega⟩}; have := card_le_two (a := C' ⟨5, by omega⟩) (b := C' ⟨8, by omega⟩); omega)
  have h1 := card_le_card hR_cov
  have h2 := card_union_le (R ∩ Succ) ((R ∩ Pred) ∪ Rest)
  have h3 := card_union_le (R ∩ Pred) Rest
  omega

/-- Section 1.5.3 `z = 10` case: if `F ⊆ Cset` (`F.card = 10`, `5 ≤ deg_F`, `IsDegDeletion G S F 4`),
    `R` is a 7-clique in `S`, `edgeCountIn G F ≤ 36`, and `4 * S.card - 4 ≤ edgeCountIn G S`,
    then there exists a longest cycle (`c = 10 ∨ c = 11`) with an exterior vertex having 5 cycle
    neighbors. -/
private lemma s4_case_z10 [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S F R : Finset V} {c : ℕ} {C : Fin c → V}
    (hS12 : 12 ≤ S.card) (h2c : IsTwoConnectedOn G S)
    (hFdel4 : IsDegDeletion G S F 4) (hFdeg : ∀ v ∈ F, 5 ≤ degIn G F v)
    (hc : c = 10 ∨ c = 11) (hinj : Function.Injective C) (hCmem : ∀ i, C i ∈ S)
    (hCadj : ∀ i : Fin c, G.Adj (C i) (C ⟨(i.val + 1) % c, Nat.mod_lt _ (by omega)⟩))
    (hmax : ∀ L, c < L → ¬ HasCycleIn G S L)
    (hFC : F ⊆ Finset.univ.image C) (hF10 : F.card = 10)
    (hRsub : R ⊆ S) (hR7 : R.card = 7) (hRcliq : ∀ u ∈ R, ∀ v ∈ R, u ≠ v → G.Adj u v)
    (hEF36 : edgeCountIn G F ≤ 36) (hE : 4 * S.card - 4 ≤ edgeCountIn G S) :
    ∃ (c' : ℕ) (C' : Fin c' → V), (c' = 10 ∨ c' = 11) ∧ Function.Injective C' ∧
      (∀ r, C' r ∈ S) ∧
      (∀ r : Fin c', G.Adj (C' r) (C' ⟨(r.val + 1) % c', Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) r.isLt)⟩)) ∧
      (∀ L, c' < L → ¬ HasCycleIn G S L) ∧
      ∃ x ∈ S, (∀ r : Fin c', x ≠ C' r) ∧
        ∃ Uidx : Finset (Fin c'), Uidx.card = 5 ∧ ∀ r : Fin c', G.Adj x (C' r) ↔ r ∈ Uidx := by
  have hc3 : 3 ≤ c := by omega
  obtain ⟨hFsub, ord, hnd, hmem, hstep⟩ := hFdel4
  have hord_len : ord.length = S.card - 10 := by
    have h1 := List.toFinset_card_of_nodup hnd
    have h2 : ord.toFinset = S \ F := by ext x; simp [hmem]
    have h3 := card_sdiff_add_card_eq_card hFsub
    rw [h2] at h1; rw [hF10] at h3; omega
  have hsum_eq := IsDegDeletion.edgeCountIn_eq_sum (G := G) hFsub hnd hmem
  -- Every vertex in `ord` has exact back-degree 4!
  have hdeg_eq4 : ∀ k (hk : k < ord.length), degIn G (F ∪ (ord.take k).toFinset) (ord[k]'hk) = 4 := by
    intro k hk
    have hle4 : degIn G (F ∪ (ord.take k).toFinset) (ord[k]'hk) ≤ 4 :=
      card_filter_eq_degIn.symm.trans_le (hstep ⟨k, hk⟩)
    by_contra hne4
    have hlt4 : degIn G (F ∪ (ord.take k).toFinset) (ord[k]'hk) ≤ 3 := by omega
    let f : ℕ → ℕ := fun j => if hj : j < ord.length then degIn G (F ∪ (ord.take j).toFinset) (ord[j]'hj) else 0
    have hrest_le : ∑ j ∈ (Finset.range ord.length).erase k, f j ≤ 4 * (ord.length - 1) := by
      have h1 : ∑ j ∈ (Finset.range ord.length).erase k, f j ≤ ∑ _j ∈ (Finset.range ord.length).erase k, 4 :=
        sum_le_sum fun j _ => by
          dsimp only [f]; split_ifs with hjl
          · exact card_filter_eq_degIn.symm.trans_le (hstep ⟨j, hjl⟩)
          · omega
      rw [sum_const, card_erase_of_mem (mem_range.mpr hk), card_range, smul_eq_mul] at h1
      omega
    have htot := (add_sum_erase (Finset.range ord.length) f (mem_range.mpr hk)).symm
    have hfk : f k = degIn G (F ∪ (ord.take k).toFinset) (ord[k]'hk) := dif_pos hk
    have hsum_eq' : edgeCountIn G S = edgeCountIn G F + ∑ j ∈ Finset.range ord.length, f j := hsum_eq
    omega
  -- Pick the first vertex `w = ord[k0]` outside `Cset`.
  let Cset := Finset.univ.image C
  have hCcard : Cset.card = c := by rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
  have hCsub : Cset ⊆ S := fun v hv => by obtain ⟨i, _, rfl⟩ := mem_image.mp hv; exact hCmem i
  have hSC_pos : 0 < (S \ Cset).card := by
    have h1 := card_sdiff_add_card_eq_card hCsub; omega
  obtain ⟨v0, hv0⟩ := card_pos.mp hSC_pos
  have hv0_ord : v0 ∈ ord := (hmem v0).mpr (mem_sdiff.mpr ⟨(mem_sdiff.mp hv0).1, fun h => (mem_sdiff.mp hv0).2 (hFC h)⟩)
  obtain ⟨j0, hj0, hget0⟩ := List.getElem_of_mem hv0_ord
  let OutIdx := (Finset.range ord.length).filter (fun k => ∃ hk : k < ord.length, ord[k]'hk ∉ Cset)
  have hOut_ne : OutIdx.Nonempty := ⟨j0, mem_filter.mpr ⟨mem_range.mpr hj0, hj0, hget0 ▸ (mem_sdiff.mp hv0).2⟩⟩
  let k0 := OutIdx.min' hOut_ne
  obtain ⟨hk0, hwNCset⟩ := (mem_filter.mp (min'_mem OutIdx hOut_ne)).2
  let w := ord[k0]'hk0
  have hwS : w ∈ S := (mem_sdiff.mp ((hmem w).mp (List.getElem_mem hk0))).1
  have hwNC : ∀ i : Fin c, w ≠ C i := fun i h => hwNCset (show w ∈ Cset from h ▸ mem_image_of_mem C (mem_univ i))
  have hPrev_sub : F ∪ (ord.take k0).toFinset ⊆ Cset := by
    intro v hv
    rcases mem_union.mp hv with hvF | hvT
    · exact hFC hvF
    · rw [List.mem_toFinset] at hvT
      obtain ⟨j, hj, hgetj⟩ := List.getElem_of_mem hvT
      have hjk : j < k0 := by rw [List.length_take] at hj; omega
      rw [List.getElem_take] at hgetj
      by_contra hvNC
      have hle_min := min'_le OutIdx j (mem_filter.mpr ⟨mem_range.mpr (by omega), by omega, hgetj ▸ hvNC⟩)
      omega
  let Nw : Finset (Fin c) := univ.filter (fun i : Fin c => G.Adj w (C i))
  have hNw_card_eq : Nw.card = degIn G Cset w := by
    unfold degIn
    rw [← card_image_of_injective Nw hinj]
    congr 1; ext v; simp only [mem_image, mem_filter, mem_univ, true_and, Nw, Cset]
    constructor
    · rintro ⟨i, hadj, rfl⟩; exact ⟨⟨i, rfl⟩, hadj⟩
    · rintro ⟨⟨i, rfl⟩, hadj⟩; exact ⟨i, hadj, rfl⟩
  have hNw_ge4 : 4 ≤ Nw.card := by
    have h1 : degIn G (F ∪ (ord.take k0).toFinset) w = 4 := hdeg_eq4 k0 hk0
    have h2 := degIn_mono_set G hPrev_sub w
    omega
  have hNw_nc : ∀ i ∈ Nw, ∀ j ∈ Nw, i ≠ j → 2 ≤ cycDist c i j := by
    intro i hi j hj hij
    have hCiCj : C i ≠ C j := fun h => hij (hinj h)
    have hPsp : IsSimplePath G [C i, w, C j] :=
      ⟨by simp [hwNC j, hCiCj, (hwNC i).symm],
        List.isChain_cons_cons.mpr ⟨(mem_filter.mp hi).2.symm,
          List.isChain_cons_cons.mpr ⟨(mem_filter.mp hj).2, List.isChain_singleton _⟩⟩⟩
    have hPmem : ∀ a ∈ [C i, w, C j], a ∈ S := fun a ha => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl; exact hCmem i; exact hwS; exact hCmem j
    have hPint : ∀ k : Fin [C i, w, C j].length, 0 < k.val → k.val + 1 < [C i, w, C j].length →
        ∀ r : Fin c, [C i, w, C j][k] ≠ C r := by
      rintro ⟨kv, hkv⟩ hk0' hkl r; dsimp only at hk0' hkl
      cases kv with | zero => omega | succ m => cases m with | zero => exact hwNC r | succ _ => simp at hkl; omega
    have hear := ear_length_le_cycDist hc3 hinj hCmem hCadj hmax hij hPsp hPmem (by simp)
      (List.cons_ne_nil _ _) rfl rfl hPint
    simpa using hear
  have hNw_le5 : Nw.card ≤ 5 := by have := cyclic_nonconsec_bound hc3 hNw_nc; omega
  -- If `Nw.card = 5`, `w` already gives a 5-port exterior singleton on `C`!
  by_cases hNw5 : Nw.card = 5
  · exact ⟨c, C, hc, hinj, hCmem, hCadj, hmax, w, hwS, hwNC, Nw, hNw5, fun i => by simp [Nw]⟩
  have hNw4 : Nw.card = 4 := by omega
  -- Find a 2-gap `(a, b)` in `Nw` (`b = (a + 2) % c`).
  have hex_gap2 : ∃ a ∈ Nw, (⟨(a.val + 2) % c, Nat.mod_lt _ (by omega)⟩ : Fin c) ∈ Nw := by
    have hnot3 : ¬ ∀ i ∈ Nw, ∀ j ∈ Nw, i ≠ j → 3 ≤ cycDist c i j := fun hall => by
      have := cyclic_dist_bound hc3 (by omega : 2 ≤ Nw.card) hall; omega
    push Not at hnot3
    obtain ⟨i, hi, j, hj, hij, hlt3⟩ := hnot3
    have hd2 : cycDist c i j = 2 := by have := hNw_nc i hi j hj hij; omega
    unfold cycDist at hd2
    rcases min_choice (cycFwd c i j) (cycFwd c j i) with hmin | hmin
    · rw [hmin] at hd2
      have hjeq : j = ⟨(i.val + 2) % c, Nat.mod_lt _ (by omega)⟩ := Fin.ext (by rw [← cycFwd_step i j, hd2])
      exact ⟨i, hi, hjeq ▸ hj⟩
    · rw [hmin] at hd2
      have hieq : i = ⟨(j.val + 2) % c, Nat.mod_lt _ (by omega)⟩ := Fin.ext (by rw [← cycFwd_step j i, hd2])
      exact ⟨j, hj, hieq ▸ hi⟩
  obtain ⟨a0, ha0, ha02⟩ := hex_gap2
  by_cases hmidF : C ⟨(a0.val + 1) % c, Nat.mod_lt _ (by omega)⟩ ∈ F
  · exact cycle_swap_singleton h2c hFsub hFdeg hc3 (by omega) hinj hCmem hCadj hmax hFC hwS hwNC a0
      (mem_filter.mp ha0).2 (mem_filter.mp ha02).2 hmidF
  -- Otherwise `C (a0 + 1) ∉ F`, forcing `c = 11` and `Cset \ F = {C (a0 + 1)}`!
  have hc11 : c = 11 := by
    have h1 : (Cset \ F).card + F.card = Cset.card := card_sdiff_add_card_eq_card hFC
    have hpos : 0 < (Cset \ F).card := card_pos.mpr ⟨_, mem_sdiff.mpr ⟨mem_image_of_mem C (mem_univ _), hmidF⟩⟩
    omega
  subst hc11
  exact s4_case_z10_c11 h2c ⟨hFsub, ord, hnd, hmem, hstep⟩ hFdeg hinj hCmem hCadj hmax hFC hF10
    hRsub hR7 hRcliq hwS hwNC (hNw_card_eq.symm.trans hNw4) a0 (mem_filter.mp ha0).2 (mem_filter.mp ha02).2 hmidF

/-- Section 1.5.3 `z = 11` case: if `F = Finset.univ.image C` on a longest 11-cycle `C`,
    `5 ≤ deg_F`, `IsDegDeletion G S F 4`, `IsDegDeletion G S R 5` (`R = ∅` or 7-clique), and
    `4 * S.card - 4 ≤ edgeCountIn G S`, then there exists a longest 11-cycle with an exterior
    vertex having 5 cycle neighbors. -/
private lemma s4_case_z11 [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S F R : Finset V} {C : Fin 11 → V}
    (hS12 : 12 ≤ S.card) (h2c : IsTwoConnectedOn G S)
    (hFdel4 : IsDegDeletion G S F 4) (hFdeg : ∀ v ∈ F, 5 ≤ degIn G F v)
    (hdel5 : IsDegDeletion G S R 5)
    (hR : R = ∅ ∨ (R.card = 7 ∧ ∀ u ∈ R, ∀ v ∈ R, u ≠ v → G.Adj u v))
    (hinj : Function.Injective C) (hCmem : ∀ i, C i ∈ S)
    (hCadj : ∀ i : Fin 11, G.Adj (C i) (C ⟨(i.val + 1) % 11, Nat.mod_lt _ (by omega)⟩))
    (hmax : ∀ L, 11 < L → ¬ HasCycleIn G S L)
    (hFeq : F = Finset.univ.image C) (hE : 4 * S.card - 4 ≤ edgeCountIn G S) :
    ∃ (c' : ℕ) (C' : Fin c' → V), (c' = 10 ∨ c' = 11) ∧ Function.Injective C' ∧
      (∀ r, C' r ∈ S) ∧
      (∀ r : Fin c', G.Adj (C' r) (C' ⟨(r.val + 1) % c', Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) r.isLt)⟩)) ∧
      (∀ L, c' < L → ¬ HasCycleIn G S L) ∧
      ∃ x ∈ S, (∀ r : Fin c', x ≠ C' r) ∧
        ∃ Uidx : Finset (Fin c'), Uidx.card = 5 ∧ ∀ r : Fin c', G.Adj x (C' r) ↔ r ∈ Uidx := by
  have hF11 : F.card = 11 := by rw [hFeq, card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
  obtain ⟨hFsub, ord4, hnd4, hmem4, hstep4⟩ := hFdel4
  have hord4_len : ord4.length = S.card - 11 := by
    have h1 := List.toFinset_card_of_nodup hnd4
    have h2 : ord4.toFinset = S \ F := by ext x; simp [hmem4]
    have h3 := card_sdiff_add_card_eq_card hFsub
    rw [h2] at h1; rw [hF11] at h3; omega
  have hord4_pos : 0 < ord4.length := by omega
  let w := ord4[0]'hord4_pos
  have hw_sd : w ∈ S \ F := (hmem4 w).mp (List.getElem_mem hord4_pos)
  have hwS : w ∈ S := (mem_sdiff.mp hw_sd).1
  have hwNF : w ∉ F := (mem_sdiff.mp hw_sd).2
  have hwNC : ∀ i : Fin 11, w ≠ C i := fun i h => hwNF (hFeq ▸ h ▸ mem_image_of_mem C (mem_univ i))
  have hd0_le4 : degIn G F w ≤ 4 := by
    have h0 : degIn G (F ∪ (ord4.take 0).toFinset) w ≤ 4 :=
      card_filter_eq_degIn.symm.trans_le (hstep4 ⟨0, hord4_pos⟩)
    simp only [List.take_zero, List.toFinset_nil, union_empty] at h0; exact h0
  -- Exact sum on `ord4` gives `44 ≤ edgeCountIn G F + degIn G F w`!
  have h44_le : 44 ≤ edgeCountIn G F + degIn G F w := by
    have hsum_eq := IsDegDeletion.edgeCountIn_eq_sum (G := G) hFsub hnd4 hmem4
    let f : ℕ → ℕ := fun j => if hj : j < ord4.length then degIn G (F ∪ (ord4.take j).toFinset) (ord4[j]'hj) else 0
    have htot := (add_sum_erase (Finset.range ord4.length) f (mem_range.mpr hord4_pos)).symm
    have hf0 : f 0 = degIn G F w := by simp [f, hord4_pos, w]
    have hrest : ∑ j ∈ (Finset.range ord4.length).erase 0, f j ≤ 4 * (ord4.length - 1) := by
      have h1 : ∑ j ∈ (Finset.range ord4.length).erase 0, f j ≤ ∑ _j ∈ (Finset.range ord4.length).erase 0, 4 :=
        sum_le_sum fun j _ => by
          dsimp only [f]; split_ifs with hj
          · exact card_filter_eq_degIn.symm.trans_le (hstep4 ⟨j, hj⟩)
          · omega
      rw [sum_const, card_erase_of_mem (mem_range.mpr hord4_pos), card_range, smul_eq_mul] at h1
      omega
    have hsum_eq' : edgeCountIn G S = edgeCountIn G F + ∑ j ∈ Finset.range ord4.length, f j := hsum_eq
    omega
  -- Bound `edgeCountIn G F` via `hdel5.subset_edge_bound_deg5`.
  have hEF_le : edgeCountIn G F ≤ if R = ∅ then 40 else 41 := by
    rcases hR with hR0 | ⟨hR7, _⟩
    · rw [if_pos hR0]
      have h1 := hdel5.subset_edge_bound_deg5 (by rw [hR0]; simp) hFsub (by omega : 5 ≤ F.card)
      rw [hF11, hR0, if_neg Finset.not_nonempty_empty] at h1; omega
    · have hRn : R.Nonempty := card_pos.mp (by omega)
      rw [if_neg (fun h => by rw [h] at hR7; simp at hR7)]
      have h1 := hdel5.subset_edge_bound_deg5 (by omega : R.card ≤ 7) hFsub (by omega : 5 ≤ F.card)
      rw [hF11, if_pos hRn] at h1; omega
  have hd0_ge3 : 3 ≤ degIn G F w := by split_ifs at hEF_le <;> omega
  let Nw : Finset (Fin 11) := univ.filter (fun i : Fin 11 => G.Adj w (C i))
  have hNw_card : Nw.card = degIn G F w := by
    unfold degIn; rw [← card_image_of_injective Nw hinj]
    congr 1; ext v; simp only [mem_image, mem_filter, mem_univ, true_and, Nw, hFeq]
    exact ⟨fun ⟨i, hadj, hi⟩ => ⟨⟨i, hi⟩, hi ▸ hadj⟩, fun ⟨⟨i, hi⟩, hadj⟩ => ⟨i, hi ▸ hadj, hi⟩⟩
  have hNw_nc : ∀ i ∈ Nw, ∀ j ∈ Nw, i ≠ j → 2 ≤ cycDist 11 i j := by
    intro i hi j hj hij
    have hCiCj : C i ≠ C j := fun h => hij (hinj h)
    have hPsp : IsSimplePath G [C i, w, C j] :=
      ⟨by simp [hwNC j, hCiCj, (hwNC i).symm],
        List.isChain_cons_cons.mpr ⟨(mem_filter.mp hi).2.symm,
          List.isChain_cons_cons.mpr ⟨(mem_filter.mp hj).2, List.isChain_singleton _⟩⟩⟩
    have hPmem : ∀ a ∈ [C i, w, C j], a ∈ S := fun a ha => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl; exact hCmem i; exact hwS; exact hCmem j
    have hPint : ∀ k : Fin [C i, w, C j].length, 0 < k.val → k.val + 1 < [C i, w, C j].length →
        ∀ r : Fin 11, [C i, w, C j][k] ≠ C r := by
      rintro ⟨kv, hkv⟩ hk0' hkl r; dsimp only at hk0' hkl
      cases kv with | zero => omega | succ m => cases m with | zero => exact hwNC r | succ _ => simp at hkl; omega
    have hear := ear_length_le_cycDist (by omega) hinj hCmem hCadj hmax hij hPsp hPmem (by simp)
      (List.cons_ne_nil _ _) rfl rfl hPint
    simpa using hear
  -- If any two neighbors of `w` on `C` have `cycDist ≤ 2`, swap their midpoint (which lies in `F = Cset`)!
  by_cases hex2 : ∃ i ∈ Nw, ∃ j ∈ Nw, i ≠ j ∧ cycDist 11 i j ≤ 2
  · obtain ⟨i, hi, j, hj, hij, hle2⟩ := hex2
    have hd2 : cycDist 11 i j = 2 := by have := hNw_nc i hi j hj hij; omega
    unfold cycDist at hd2
    rcases min_choice (cycFwd 11 i j) (cycFwd 11 j i) with hmin | hmin
    · rw [hmin] at hd2
      have hjeq : j = ⟨(i.val + 2) % 11, Nat.mod_lt _ (by omega)⟩ := Fin.ext (by rw [← cycFwd_step i j, hd2])
      have hj' : (⟨(i.val + 2) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) ∈ Nw := hjeq ▸ hj
      exact cycle_swap_singleton h2c hFsub hFdeg (by omega) (by omega) hinj hCmem hCadj hmax
        (hFeq ▸ Subset.rfl) hwS hwNC i (mem_filter.mp hi).2 (mem_filter.mp hj').2
        (hFeq ▸ mem_image_of_mem C (mem_univ _))
    · rw [hmin] at hd2
      have hieq : i = ⟨(j.val + 2) % 11, Nat.mod_lt _ (by omega)⟩ := Fin.ext (by rw [← cycFwd_step j i, hd2])
      have hi' : (⟨(j.val + 2) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) ∈ Nw := hieq ▸ hi
      exact cycle_swap_singleton h2c hFsub hFdeg (by omega) (by omega) hinj hCmem hCadj hmax
        (hFeq ▸ Subset.rfl) hwS hwNC j (mem_filter.mp hj).2 (mem_filter.mp hi').2
        (hFeq ▸ mem_image_of_mem C (mem_univ _))
  -- Otherwise all gaps in `Nw` are `≥ 3`, forcing `Nw.card = 3`, `edgeCountIn G F = 41`, `R = K_7 ⊆ F`!
  push Not at hex2
  have hNw_dist3 : ∀ i ∈ Nw, ∀ j ∈ Nw, i ≠ j → 3 ≤ cycDist 11 i j := fun i hi j hj hij => by
    have := hex2 i hi j hj hij; omega
  have hNw3 : Nw.card = 3 := by
    have := cyclic_dist_bound (by omega) (by omega : 2 ≤ Nw.card) hNw_dist3; omega
  have hR_ne0 : R ≠ ∅ := by intro h0; rw [if_pos h0] at hEF_le; omega
  obtain ⟨hR7, hRcliq⟩ := hR.resolve_left hR_ne0
  have hEF41 : edgeCountIn G F = 41 := by rw [if_neg hR_ne0] at hEF_le; omega
  have hRdeg : ∀ v ∈ R, 4 + 1 ≤ degIn G R v := fun v hv => by
    have hEq : R.filter (G.Adj v) = R.erase v := by
      ext u; simp only [mem_filter, mem_erase]
      exact ⟨fun ⟨huR, hvu⟩ => ⟨hvu.ne.symm, huR⟩, fun ⟨huv, huR⟩ => ⟨huR, hRcliq v hv u huR huv.symm⟩⟩
    unfold degIn; rw [hEq, card_erase_of_mem hv, hR7]; omega
  have hRF : R ⊆ F := IsDegDeletion.subset_of_min_deg ⟨hFsub, ord4, hnd4, hmem4, hstep4⟩ hdel5.1 hRdeg
  -- Show `Nw.image C ⊆ R` (so `3 ≤ degIn G R w`) using disjoint independent triples `Succ` and `Pred`!
  let succ11 : Fin 11 → Fin 11 := fun i => ⟨(i.val + 1) % 11, Nat.mod_lt _ (by omega)⟩
  let pred11 : Fin 11 → Fin 11 := fun i => ⟨(i.val + 10) % 11, Nat.mod_lt _ (by omega)⟩
  have hsucc_inj : Function.Injective succ11 := fun i j heq => by
    have hv := congrArg Fin.val heq; dsimp only [succ11] at hv
    have := i.isLt; have := j.isLt; exact Fin.ext (by omega)
  have hpred_inj : Function.Injective pred11 := fun i j heq => by
    have hv := congrArg Fin.val heq; dsimp only [pred11] at hv
    have := i.isLt; have := j.isLt; exact Fin.ext (by omega)
  let NwV := Nw.image C
  let SuccV := (Nw.image succ11).image C
  let PredV := (Nw.image pred11).image C
  have hNwV3 : NwV.card = 3 := by rw [card_image_of_injective _ hinj, hNw3]
  have hSuccV3 : SuccV.card = 3 := by rw [card_image_of_injective _ hinj, card_image_of_injective _ hsucc_inj, hNw3]
  have hPredV3 : PredV.card = 3 := by rw [card_image_of_injective _ hinj, card_image_of_injective _ hpred_inj, hNw3]
  have hfwd_of_mod : ∀ (a b : Fin 11) (d : ℕ), d < 11 → (a.val + d) % 11 = b.val → cycFwd 11 a b = d := by
    intro a b d hd hstep
    have ha := a.isLt; have hb := b.isLt
    by_cases hlt : a.val + d < 11
    · rw [Nat.mod_eq_of_lt hlt] at hstep; rw [cycFwd_eq_sub_of_le (by omega)]; omega
    · have hm : (a.val + d) % 11 = a.val + d - 11 := by
        conv_lhs => rw [show a.val + d = (a.val + d - 11) + 11 by omega]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hm] at hstep; rw [cycFwd_eq_of_gt (by omega)]; omega
  have hdisj_NS : Disjoint NwV SuccV := by
    rw [Finset.disjoint_left]; intro v hv1 hv2
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hv1
    obtain ⟨b', hb', hba⟩ := mem_image.mp hv2
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hb'
    have hEq : succ11 b = a := hinj hba
    have hne : b ≠ a := fun h => by have := congrArg Fin.val (h ▸ hEq); dsimp only [succ11] at this; have := a.isLt; omega
    have hf := hfwd_of_mod b a 1 (by omega) (congrArg Fin.val hEq)
    have := hNw_dist3 b hb a ha hne; have := cycDist_le_cycFwd b a; omega
  have hdisj_NP : Disjoint NwV PredV := by
    rw [Finset.disjoint_left]; intro v hv1 hv2
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hv1
    obtain ⟨b', hb', hba⟩ := mem_image.mp hv2
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hb'
    have hEq : pred11 b = a := hinj hba
    have hstep : (a.val + 1) % 11 = b.val := by
      have hv := congrArg Fin.val hEq; dsimp only [pred11] at hv
      have := a.isLt; have := b.isLt; omega
    have hne : a ≠ b := fun h => by subst h; have := a.isLt; omega
    have hf := hfwd_of_mod a b 1 (by omega) hstep
    have := hNw_dist3 a ha b hb hne; have := cycDist_le_cycFwd a b; omega
  have hdisj_SP : Disjoint SuccV PredV := by
    rw [Finset.disjoint_left]; intro v hv1 hv2
    obtain ⟨a', ha', rfl⟩ := mem_image.mp hv1
    obtain ⟨a, ha, rfl⟩ := mem_image.mp ha'
    obtain ⟨b', hb', hba⟩ := mem_image.mp hv2
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hb'
    have hEq : pred11 b = succ11 a := hinj hba
    have hstep : (a.val + 2) % 11 = b.val := by
      have hv := congrArg Fin.val hEq; dsimp only [succ11, pred11] at hv
      have := a.isLt; have := b.isLt; omega
    have hne : a ≠ b := fun h => by subst h; have := a.isLt; omega
    have hf := hfwd_of_mod a b 2 (by omega) hstep
    have := hNw_dist3 a ha b hb hne; have := cycDist_le_cycFwd a b; omega
  have hRS_le1 : (R ∩ SuccV).card ≤ 1 := by
    by_contra hgt
    obtain ⟨u, hu, v, hv, huv⟩ := one_lt_card.mp (by omega : 1 < (R ∩ SuccV).card)
    obtain ⟨a', ha', rfl⟩ := mem_image.mp (mem_inter.mp hu).2
    obtain ⟨a, ha, rfl⟩ := mem_image.mp ha'
    obtain ⟨b', hb', rfl⟩ := mem_image.mp (mem_inter.mp hv).2
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hb'
    have hab : a ≠ b := fun h => huv (congrArg (C ∘ succ11) h)
    exact cycle_ext_indep_succ (by omega) hinj hCmem hCadj hmax hwS hwNC hab
      (mem_filter.mp ha).2 (mem_filter.mp hb).2 (hRcliq _ (mem_inter.mp hu).1 _ (mem_inter.mp hv).1 huv)
  have hRP_le1 : (R ∩ PredV).card ≤ 1 := by
    by_contra hgt
    obtain ⟨u, hu, v, hv, huv⟩ := one_lt_card.mp (by omega : 1 < (R ∩ PredV).card)
    obtain ⟨a', ha', rfl⟩ := mem_image.mp (mem_inter.mp hu).2
    obtain ⟨a, ha, rfl⟩ := mem_image.mp ha'
    obtain ⟨b', hb', rfl⟩ := mem_image.mp (mem_inter.mp hv).2
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hb'
    have hab : a ≠ b := fun h => huv (congrArg (C ∘ pred11) h)
    exact cycle_ext_indep_pred (by omega) hinj hCmem hCadj hmax hwS hwNC hab
      (mem_filter.mp ha).2 (mem_filter.mp hb).2 (hRcliq _ (mem_inter.mp hu).1 _ (mem_inter.mp hv).1 huv)
  have hU9_sub : NwV ∪ (SuccV ∪ PredV) ⊆ F := fun v hv => by
    rw [hFeq]
    rcases mem_union.mp hv with h | h
    · obtain ⟨i, _, rfl⟩ := mem_image.mp h; exact mem_image_of_mem C (mem_univ i)
    · rcases mem_union.mp h with h1 | h2
      · obtain ⟨i, _, rfl⟩ := mem_image.mp h1; exact mem_image_of_mem C (mem_univ i)
      · obtain ⟨i, _, rfl⟩ := mem_image.mp h2; exact mem_image_of_mem C (mem_univ i)
  have hU9_card : (NwV ∪ (SuccV ∪ PredV)).card = 9 := by
    rw [card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hdisj_NS, hdisj_NP⟩),
      card_union_of_disjoint hdisj_SP, hNwV3, hSuccV3, hPredV3]
  have hRest2 : (F \ (NwV ∪ (SuccV ∪ PredV))).card = 2 := by
    have h1 := card_sdiff_add_card_eq_card hU9_sub; omega
  have hNwV_sub_R : NwV ⊆ R := by
    have hcov : R ⊆ (R ∩ NwV) ∪ ((R ∩ SuccV) ∪ ((R ∩ PredV) ∪ (F \ (NwV ∪ (SuccV ∪ PredV))))) := fun v hvR => by
      by_cases h1 : v ∈ NwV
      · exact mem_union_left _ (mem_inter.mpr ⟨hvR, h1⟩)
      · by_cases h2 : v ∈ SuccV
        · exact mem_union_right _ (mem_union_left _ (mem_inter.mpr ⟨hvR, h2⟩))
        · by_cases h3 : v ∈ PredV
          · exact mem_union_right _ (mem_union_right _ (mem_union_left _ (mem_inter.mpr ⟨hvR, h3⟩)))
          · exact mem_union_right _ (mem_union_right _ (mem_union_right _
              (mem_sdiff.mpr ⟨hRF hvR, fun hU => by rcases mem_union.mp hU with h | h; exact h1 h; rcases mem_union.mp h with h' | h'; exact h2 h'; exact h3 h'⟩)))
    have h1 := card_le_card hcov
    have h2 := card_union_le (R ∩ NwV) ((R ∩ SuccV) ∪ ((R ∩ PredV) ∪ (F \ (NwV ∪ (SuccV ∪ PredV)))))
    have h3 := card_union_le (R ∩ SuccV) ((R ∩ PredV) ∪ (F \ (NwV ∪ (SuccV ∪ PredV))))
    have h4 := card_union_le (R ∩ PredV) (F \ (NwV ∪ (SuccV ∪ PredV)))
    have hRNw_eq : R ∩ NwV = NwV := eq_of_subset_of_card_le inter_subset_right (by omega)
    exact hRNw_eq ▸ inter_subset_left
  have hw_degR : 3 ≤ degIn G R w := by
    have hsub : NwV ⊆ R.filter (G.Adj w) := fun v hv => by
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hv
      exact mem_filter.mpr ⟨hNwV_sub_R hv, (mem_filter.mp hi).2⟩
    unfold degIn; exact (by omega : 3 ≤ NwV.card).trans (card_le_card hsub)
  -- Restrict `hdel5` to `F` to get `ordF = [u0, u1, u2, u3]` with back-degrees all equal to 5!
  have hdelF : IsDegDeletion G F R 5 := by
    have h := hdel5.restrict hFsub; rwa [inter_eq_right.mpr hRF] at h
  obtain ⟨_, ordF, hndF, hmemF, hstepF⟩ := hdelF
  have hordF_len : ordF.length = 4 := by
    have h1 := List.toFinset_card_of_nodup hndF
    have h2 : ordF.toFinset = F \ R := by ext x; simp [hmemF]
    have h3 := card_sdiff_add_card_eq_card hRF
    rw [h2] at h1; rw [hF11, hR7] at h3; omega
  have hER21 : edgeCountIn G R = 21 := by
    have h2e := two_mul_edgeCountIn G R
    unfold orderedEdgesIn at h2e
    have hdiag_sub : R.image (fun x => (x, x)) ⊆ R ×ˢ R := fun p hp => by
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hp; exact mem_product.mpr ⟨hx, hx⟩
    have hEq : (R ×ˢ R).filter (fun p => G.Adj p.1 p.2) = (R ×ˢ R) \ R.image (fun x => (x, x)) := by
      ext ⟨a, b⟩; simp only [mem_filter, mem_sdiff, mem_product, mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨ha, hb⟩, hadj⟩
        exact ⟨⟨ha, hb⟩, fun ⟨x, _, h1, h2⟩ => hadj.ne (h1.symm.trans h2)⟩
      · rintro ⟨⟨ha, hb⟩, hnd⟩
        exact ⟨⟨ha, hb⟩, hRcliq a ha b hb (fun h => hnd ⟨a, ha, rfl, h⟩)⟩
    have hadd := card_sdiff_add_card_eq_card hdiag_sub
    have hdiag_card : (R.image (fun x => (x, x))).card = R.card :=
      card_image_of_injective R (fun _ _ h => (Prod.mk.inj h).1)
    rw [card_product, hdiag_card, hR7] at hadd
    rw [hEq] at h2e; omega
  have hFsum := IsDegDeletion.edgeCountIn_eq_sum (G := G) hRF hndF hmemF
  have hdegF_eq5 : ∀ k (hk : k < ordF.length), degIn G (R ∪ (ordF.take k).toFinset) (ordF[k]'hk) = 5 := by
    intro k hk
    have hle5 : degIn G (R ∪ (ordF.take k).toFinset) (ordF[k]'hk) ≤ 5 :=
      card_filter_eq_degIn.symm.trans_le (hstepF ⟨k, hk⟩)
    by_contra hne5
    let f : ℕ → ℕ := fun j => if hj : j < ordF.length then degIn G (R ∪ (ordF.take j).toFinset) (ordF[j]'hj) else 0
    have hrest : ∑ j ∈ (Finset.range ordF.length).erase k, f j ≤ 5 * (ordF.length - 1) := by
      have h1 : ∑ j ∈ (Finset.range ordF.length).erase k, f j ≤ ∑ _j ∈ (Finset.range ordF.length).erase k, 5 :=
        sum_le_sum fun j _ => by
          dsimp only [f]; split_ifs with hjl
          · exact card_filter_eq_degIn.symm.trans_le (hstepF ⟨j, hjl⟩)
          · omega
      rw [sum_const, card_erase_of_mem (mem_range.mpr hk), card_range, smul_eq_mul] at h1
      omega
    have htot := (add_sum_erase (Finset.range ordF.length) f (mem_range.mpr hk)).symm
    have hfk : f k = degIn G (R ∪ (ordF.take k).toFinset) (ordF[k]'hk) := dif_pos hk
    have hFsum' : edgeCountIn G F = edgeCountIn G R + ∑ j ∈ Finset.range ordF.length, f j := hFsum
    omega
  let u0 := ordF[0]'(by omega)
  let u1 := ordF[1]'(by omega)
  let u2 := ordF[2]'(by omega)
  let u3 := ordF[3]'(by omega)
  have hu_memF : u0 ∈ F \ R ∧ u1 ∈ F \ R ∧ u2 ∈ F \ R ∧ u3 ∈ F \ R :=
    ⟨(hmemF _).mp (List.getElem_mem _), (hmemF _).mp (List.getElem_mem _),
     (hmemF _).mp (List.getElem_mem _), (hmemF _).mp (List.getElem_mem _)⟩
  have hu_ne : u0 ≠ u1 ∧ u0 ≠ u2 ∧ u0 ≠ u3 ∧ u1 ≠ u2 ∧ u1 ≠ u3 ∧ u2 ≠ u3 := by
    have hinjF := List.nodup_iff_injective_getElem.mp hndF
    refine ⟨fun h => by have := congrArg Fin.val (hinjF (a₁ := ⟨0, by omega⟩) (a₂ := ⟨1, by omega⟩) h); dsimp only at this; omega,
            fun h => by have := congrArg Fin.val (hinjF (a₁ := ⟨0, by omega⟩) (a₂ := ⟨2, by omega⟩) h); dsimp only at this; omega,
            fun h => by have := congrArg Fin.val (hinjF (a₁ := ⟨0, by omega⟩) (a₂ := ⟨3, by omega⟩) h); dsimp only at this; omega,
            fun h => by have := congrArg Fin.val (hinjF (a₁ := ⟨1, by omega⟩) (a₂ := ⟨2, by omega⟩) h); dsimp only at this; omega,
            fun h => by have := congrArg Fin.val (hinjF (a₁ := ⟨1, by omega⟩) (a₂ := ⟨3, by omega⟩) h); dsimp only at this; omega,
            fun h => by have := congrArg Fin.val (hinjF (a₁ := ⟨2, by omega⟩) (a₂ := ⟨3, by omega⟩) h); dsimp only at this; omega⟩
  have hw_ne_u : w ≠ u0 ∧ w ≠ u1 ∧ w ≠ u2 ∧ w ≠ u3 :=
    ⟨fun h => hwNF (h ▸ (mem_sdiff.mp hu_memF.1).1), fun h => hwNF (h ▸ (mem_sdiff.mp hu_memF.2.1).1),
     fun h => hwNF (h ▸ (mem_sdiff.mp hu_memF.2.2.1).1), fun h => hwNF (h ▸ (mem_sdiff.mp hu_memF.2.2.2).1)⟩
  have hu0_degR : 5 ≤ degIn G R u0 := by
    have h : degIn G (R ∪ (ordF.take 0).toFinset) u0 = 5 := hdegF_eq5 0 (by omega)
    simp only [List.take_zero, List.toFinset_nil, union_empty] at h; omega
  have hu1_degR : 4 ≤ degIn G R u1 := by
    have h : degIn G (R ∪ (ordF.take 1).toFinset) u1 = 5 := hdegF_eq5 1 (by omega)
    have hle : degIn G (R ∪ (ordF.take 1).toFinset) u1 ≤ degIn G R u1 + (ordF.take 1).toFinset.card := by
      unfold degIn
      have hsub : (R ∪ (ordF.take 1).toFinset).filter (G.Adj u1) ⊆ R.filter (G.Adj u1) ∪ (ordF.take 1).toFinset := by
        intro z hz; rcases mem_union.mp (mem_filter.mp hz).1 with hR' | hT
        · exact mem_union_left _ (mem_filter.mpr ⟨hR', (mem_filter.mp hz).2⟩)
        · exact mem_union_right _ hT
      exact (card_le_card hsub).trans (card_union_le _ _)
    have hc1 : (ordF.take 1).toFinset.card ≤ 1 := (List.toFinset_card_le _).trans (by rw [List.length_take]; omega)
    omega
  have hu2_degR : 3 ≤ degIn G R u2 := by
    have h : degIn G (R ∪ (ordF.take 2).toFinset) u2 = 5 := hdegF_eq5 2 (by omega)
    have hle : degIn G (R ∪ (ordF.take 2).toFinset) u2 ≤ degIn G R u2 + (ordF.take 2).toFinset.card := by
      unfold degIn
      have hsub : (R ∪ (ordF.take 2).toFinset).filter (G.Adj u2) ⊆ R.filter (G.Adj u2) ∪ (ordF.take 2).toFinset := by
        intro z hz; rcases mem_union.mp (mem_filter.mp hz).1 with hR' | hT
        · exact mem_union_left _ (mem_filter.mpr ⟨hR', (mem_filter.mp hz).2⟩)
        · exact mem_union_right _ hT
      exact (card_le_card hsub).trans (card_union_le _ _)
    have hc2 : (ordF.take 2).toFinset.card ≤ 2 := (List.toFinset_card_le _).trans (by rw [List.length_take]; omega)
    omega
  -- Insert `[w]`, `[u2]`, `[u1]`, `[u0]` into `R` (`K_7`) to build an 11-cycle missing only `u3` from `F`!
  let chains0 := R.toList.map (fun q => [q])
  obtain ⟨hcp0, hlen0, hfl0, hset0⟩ := cliqueChainPartition_init (G := G) hdel5.1 (by omega : 2 ≤ R.card)
  have hci0 : chainInternals R chains0 = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro q hq
    simp only [chainInternals, mem_filter] at hq
    obtain ⟨i, hi⟩ := cliqueChainPartition_init_ends hq.1
    exact hq.2 chains0[i] (List.getElem_mem i.isLt) (hi ▸ mem_singleton_self q)
  -- Step 1: insert `[w]` (`3 ≤ deg_R(w)`)
  obtain ⟨i0, j0, a0, b0, hij0, ha0, hb0, ha0e, hb0e⟩ :=
    cliqueChainPartition_pick_two hcp0 (A := R.filter (G.Adj w)) (filter_subset _ _)
      (by rw [show chainInternals R (R.toList.map (fun q => [q])) = ∅ from hci0, sdiff_empty]; exact hw_degR)
  have hw_disj0 : ∀ x ∈ [w], x ∉ chains0.flatten := fun x hx hfl => by
    rw [List.mem_singleton.mp hx] at hfl
    exact hwNF (hRF (hset0 ▸ List.mem_toFinset.mpr hfl))
  obtain ⟨chains1, hcp1, hlen1, hfl1, hmem1, _, _⟩ :=
    cliqueChainPartition_merge hcp0 (by omega) hij0 ⟨List.nodup_singleton w, List.isChain_singleton w⟩
      (fun x hx => by rw [List.mem_singleton.mp hx]; exact hwS) (List.cons_ne_nil _ _) hw_disj0
      ha0e hb0e (mem_filter.mp ha0).2.symm (mem_filter.mp hb0).2
  -- Step 2: insert `[u2]` (`3 ≤ deg_R(u2)`)
  obtain ⟨i1, j1, a1, b1, hij1, ha1, hb1, ha1e, hb1e⟩ :=
    cliqueChainPartition_pick_two_of_lt hcp1 (by omega) (A := R.filter (G.Adj u2)) (filter_subset _ _)
      (by unfold degIn at hu2_degR; omega)
  have hu2_disj1 : ∀ x ∈ [u2], x ∉ chains1.flatten := fun x hx hfl => by
    rw [List.mem_singleton.mp hx, hmem1] at hfl
    rcases hfl with h0 | h1
    · exact (mem_sdiff.mp hu_memF.2.2.1).2 (hset0 ▸ List.mem_toFinset.mpr h0)
    · exact hw_ne_u.2.2.1 (List.mem_singleton.mp h1).symm
  obtain ⟨chains2, hcp2, hlen2, hfl2, hmem2, _, _⟩ :=
    cliqueChainPartition_merge hcp1 (by omega) hij1 ⟨List.nodup_singleton u2, List.isChain_singleton u2⟩
      (fun x hx => by rw [List.mem_singleton.mp hx]; exact hFsub (mem_sdiff.mp hu_memF.2.2.1).1)
      (List.cons_ne_nil _ _) hu2_disj1 ha1e hb1e (mem_filter.mp ha1).2.symm (mem_filter.mp hb1).2
  -- Step 3: insert `[u1]` (`4 ≤ deg_R(u1)`)
  obtain ⟨i2, j2, a2, b2, hij2, ha2, hb2, ha2e, hb2e⟩ :=
    cliqueChainPartition_pick_two_of_lt hcp2 (by omega) (A := R.filter (G.Adj u1)) (filter_subset _ _)
      (by unfold degIn at hu1_degR; omega)
  have hu1_disj2 : ∀ x ∈ [u1], x ∉ chains2.flatten := fun x hx hfl => by
    rw [List.mem_singleton.mp hx, hmem2, hmem1] at hfl
    rcases hfl with (h0 | h1) | h2
    · exact (mem_sdiff.mp hu_memF.2.1).2 (hset0 ▸ List.mem_toFinset.mpr h0)
    · exact hw_ne_u.2.1 (List.mem_singleton.mp h1).symm
    · exact hu_ne.2.2.2.1 (List.mem_singleton.mp h2)
  obtain ⟨chains3, hcp3, hlen3, hfl3, hmem3, _, _⟩ :=
    cliqueChainPartition_merge hcp2 (by omega) hij2 ⟨List.nodup_singleton u1, List.isChain_singleton u1⟩
      (fun x hx => by rw [List.mem_singleton.mp hx]; exact hFsub (mem_sdiff.mp hu_memF.2.1).1)
      (List.cons_ne_nil _ _) hu1_disj2 ha2e hb2e (mem_filter.mp ha2).2.symm (mem_filter.mp hb2).2
  -- Step 4: insert `[u0]` (`5 ≤ deg_R(u0)`)
  obtain ⟨i3, j3, a3, b3, hij3, ha3, hb3, ha3e, hb3e⟩ :=
    cliqueChainPartition_pick_two_of_lt hcp3 (by omega) (A := R.filter (G.Adj u0)) (filter_subset _ _)
      (by unfold degIn at hu0_degR; omega)
  have hu0_disj3 : ∀ x ∈ [u0], x ∉ chains3.flatten := fun x hx hfl => by
    rw [List.mem_singleton.mp hx, hmem3, hmem2, hmem1] at hfl
    rcases hfl with ((h0 | h1) | h2) | h3
    · exact (mem_sdiff.mp hu_memF.1).2 (hset0 ▸ List.mem_toFinset.mpr h0)
    · exact hw_ne_u.1 (List.mem_singleton.mp h1).symm
    · exact hu_ne.2.1 (List.mem_singleton.mp h2)
    · exact hu_ne.1 (List.mem_singleton.mp h3)
  obtain ⟨chains4, hcp4, _, hfl4, hmem4', _, _⟩ :=
    cliqueChainPartition_merge hcp3 (by omega) hij3 ⟨List.nodup_singleton u0, List.isChain_singleton u0⟩
      (fun x hx => by rw [List.mem_singleton.mp hx]; exact hFsub (mem_sdiff.mp hu_memF.1).1)
      (List.cons_ne_nil _ _) hu0_disj3 ha3e hb3e (mem_filter.mp ha3).2.symm (mem_filter.mp hb3).2
  have hfl4_11 : chains4.flatten.length = 11 := by
    simp only [List.length_singleton] at hfl1 hfl2 hfl3 hfl4; omega
  obtain ⟨C0, hC0inj, hC0mem, hC0adj, hC0set⟩ := cliqueChainPartition_to_cycle hRcliq hcp4 (by omega)
  let C' : Fin 11 → V := fun i => C0 ⟨i.val, by omega⟩
  have hC'inj : Function.Injective C' := fun i j heq =>
    Fin.ext (by have := congrArg Fin.val (hC0inj heq); dsimp only at this; exact this)
  have hC'mem : ∀ i, C' i ∈ S := fun i => hC0mem _
  have hC'adj : ∀ i : Fin 11, G.Adj (C' i) (C' ⟨(i.val + 1) % 11, Nat.mod_lt _ (by omega)⟩) := fun i => by
    have h := hC0adj ⟨i.val, by omega⟩
    convert h using 2; apply Fin.ext; dsimp only; rw [hfl4_11]
  have hC'img : Finset.univ.image C' = chains4.flatten.toFinset := by
    rw [← hC0set]; ext v; simp only [mem_image, mem_univ, true_and, C']
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨⟨i.val, by omega⟩, rfl⟩
    · rintro ⟨i, rfl⟩; exact ⟨⟨i.val, by omega⟩, rfl⟩
  have hF_sdiff_C' : F \ Finset.univ.image C' = {u3} := by
    ext v; simp only [mem_sdiff, hC'img, List.mem_toFinset, hmem4', hmem3, hmem2, hmem1,
      List.mem_singleton, mem_singleton]
    have hfl0_iff : ∀ z, z ∈ (R.toList.map (fun q => [q])).flatten ↔ z ∈ R := fun z => by
      rw [← List.mem_toFinset, hset0]
    simp only [hfl0_iff]
    constructor
    · rintro ⟨hvF, hvNC⟩
      by_cases hvR : v ∈ R
      · exact (hvNC (Or.inl (Or.inl (Or.inl (Or.inl hvR))))).elim
      · have hv_ordF : v ∈ ordF := (hmemF v).mpr (mem_sdiff.mpr ⟨hvF, hvR⟩)
        obtain ⟨k, hk, hgetk⟩ := List.getElem_of_mem hv_ordF
        have hk4 : k < 4 := by omega
        interval_cases k
        · exact (hvNC (Or.inr hgetk.symm)).elim
        · exact (hvNC (Or.inl (Or.inr hgetk.symm))).elim
        · exact (hvNC (Or.inl (Or.inl (Or.inr hgetk.symm)))).elim
        · exact hgetk.symm
    · rintro rfl
      refine ⟨(mem_sdiff.mp hu_memF.2.2.2).1, ?_⟩
      rintro ((((hR' | hw') | hu2') | hu1') | hu0')
      · exact (mem_sdiff.mp hu_memF.2.2.2).2 hR'
      · exact hw_ne_u.2.2.2 hw'.symm
      · exact hu_ne.2.2.2.2.2 hu2'.symm
      · exact hu_ne.2.2.2.2.1 hu1'.symm
      · exact hu_ne.2.2.1 hu0'.symm
  have hu3_sd : u3 ∈ F \ Finset.univ.image C' := hF_sdiff_C' ▸ mem_singleton_self u3
  let H := compIn G (F \ Finset.univ.image C') u3
  have hHmem : H ∈ componentsIn G (F \ Finset.univ.image C') := mem_image_of_mem _ hu3_sd
  have hHeq : H = {u3} := Subset.antisymm (hF_sdiff_C' ▸ componentsIn_subset hHmem)
    (singleton_subset_iff.mpr (mem_filter.mpr ⟨hu3_sd, reachableIn_refl hu3_sd⟩))
  have hH1 : H.card = 1 := by rw [hHeq, card_singleton]
  rcases deg4_deletion_exterior_classification h2c hFsub hFdeg (by omega) (by omega) hC'inj hC'mem hC'adj hmax hHmem with
    ⟨_, hc1011, x, hxeq, Uidx, hU5, hUadj, _⟩ | ⟨h4, _⟩
  · have hx_eq : x = u3 := mem_singleton.mp (hHeq ▸ hxeq ▸ mem_singleton_self x)
    refine ⟨11, C', hc1011, hC'inj, hC'mem, hC'adj, hmax, x, hFsub (hx_eq ▸ (mem_sdiff.mp hu_memF.2.2.2).1), ?_, Uidx, hU5, hUadj⟩
    intro r hr; rw [hx_eq] at hr
    exact (mem_sdiff.mp hu3_sd).2 (hr ▸ mem_image_of_mem C' (mem_univ r))
  · omega

/-- **Section 1.5.3 Existence of an Exterior Singleton:** In a 2-connected `C_{≥12}`-free block `S`
    (`12 ≤ S.card`) with `IsDegDeletion G S R 5` (`R = ∅` or `K_7`) and
    `4 * S.card - 4 ≤ edgeCountIn G S`, there exists a longest cycle `C` (`c = 10 ∨ c = 11`) and an
    exterior vertex `x ∈ S \ C` with exactly 5 cycle neighbors on `C`. -/
private lemma exists_singleton_longest_cycle_12 [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {S R : Finset V}
    (hS12 : 12 ≤ S.card) (h2c : IsTwoConnectedOn G S)
    (hshort : ∀ L, 12 ≤ L → ¬ HasCycleIn G S L)
    (hdel5 : IsDegDeletion G S R 5)
    (hR : R = ∅ ∨ (R.card = 7 ∧ ∀ u ∈ R, ∀ v ∈ R, u ≠ v → G.Adj u v))
    (hE : 4 * S.card - 4 ≤ edgeCountIn G S) :
    ∃ (c : ℕ) (C : Fin c → V), (c = 10 ∨ c = 11) ∧ Function.Injective C ∧
      (∀ i, C i ∈ S) ∧
      (∀ i : Fin c, G.Adj (C i) (C ⟨(i.val + 1) % c, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩)) ∧
      (∀ L, c < L → ¬ HasCycleIn G S L) ∧
      ∃ x ∈ S, (∀ i : Fin c, x ≠ C i) ∧
        ∃ Uidx : Finset (Fin c), Uidx.card = 5 ∧ ∀ i : Fin c, G.Adj x (C i) ↔ i ∈ Uidx := by
  obtain ⟨F, hFdel4, hFdeg⟩ := exists_deg_deletion G S 4
  have hFsub : F ⊆ S := hFdel4.1
  have hFdeg5 : ∀ v ∈ F, 5 ≤ degIn G F v := fun v hv => hFdeg v hv
  obtain ⟨c, hc3, hc11, ⟨C, hinj, hCmem, hCadj⟩, hmax⟩ := exists_longest_cycle h2c hshort
  let Cset := Finset.univ.image C
  have hCcard : Cset.card = c := by rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
  -- If `F \ Cset` already has a singleton component, `deg4_deletion_exterior_classification` wins immediately!
  by_cases hex1 : ∃ H ∈ componentsIn G (F \ Cset), H.card = 1
  · obtain ⟨H, hH, hH1⟩ := hex1
    rcases deg4_deletion_exterior_classification h2c hFsub hFdeg5 hc3 hc11 hinj hCmem hCadj hmax hH with
      ⟨_, hc1011, x, hxeq, Uidx, hU5, hUadj, _⟩ | ⟨h4, _⟩
    · have hxH : x ∈ H := hxeq ▸ mem_singleton_self x
      have hx_sd := componentsIn_subset hH hxH
      refine ⟨c, C, hc1011, hinj, hCmem, hCadj, hmax, x, hFsub (mem_sdiff.mp hx_sd).1, ?_, Uidx, hU5, hUadj⟩
      intro i hi; exact (mem_sdiff.mp hx_sd).2 (hi ▸ mem_image_of_mem C (mem_univ i))
    · omega
  push Not at hex1
  -- Otherwise every component `H ∈ componentsIn G (F \ Cset)` is a `K_4` with 2 common ports in `Z := F ∩ Cset`!
  let Z := F ∩ Cset
  let ExtComps := componentsIn G (F \ Cset)
  have hH_K4 : ∀ H ∈ ExtComps, H.card = 4 ∧
      ∃ i1 i2 : Fin c, cycDist c i1 i2 = 5 ∧ C i1 ∈ Z ∧ C i2 ∈ Z ∧
        ∀ v ∈ H, ∀ i : Fin c, G.Adj v (C i) ↔ i = i1 ∨ i = i2 := by
    intro H hH
    rcases deg4_deletion_exterior_classification h2c hFsub hFdeg5 hc3 hc11 hinj hCmem hCadj hmax hH with
      ⟨h1, _⟩ | ⟨h4, _, _, i1, i2, hd5, hi1F, hi2F, hall⟩
    · exact (hex1 H hH h1).elim
    · exact ⟨h4, i1, i2, hd5, mem_inter.mpr ⟨hi1F, mem_image_of_mem C (mem_univ i1)⟩,
        mem_inter.mpr ⟨hi2F, mem_image_of_mem C (mem_univ i2)⟩, hall⟩
  have hb_eq : (F \ Cset).card = 4 * ExtComps.card := by
    rw [← componentsIn_card_sum G (F \ Cset),
      sum_congr rfl (fun H hH => (hH_K4 H hH).1), sum_const, smul_eq_mul, mul_comm]
  have hF_split : F = Z ∪ (F \ Cset) := by
    ext v; simp only [Z, mem_union, mem_inter, mem_sdiff]
    exact ⟨fun hv => if h : v ∈ Cset then Or.inl ⟨hv, h⟩ else Or.inr ⟨hv, h⟩,
      fun h => h.elim (fun h' => h'.1) (fun h' => h'.1)⟩
  have hZ_disj : Disjoint Z (F \ Cset) := Finset.disjoint_left.mpr fun v hv1 hv2 =>
    (mem_sdiff.mp hv2).2 (mem_inter.mp hv1).2
  have hFcard : F.card = Z.card + (F \ Cset).card := by
    conv_lhs => rw [hF_split]
    exact card_union_of_disjoint hZ_disj
  have hEF_bound : 2 * edgeCountIn G F ≤ 2 * edgeCountIn G Z + 7 * (F \ Cset).card := by
    have hsplit := edgeCountIn_union_disjoint G hZ_disj
    rw [← hF_split, componentsIn_crossEdges_sum G Z (F \ Cset), componentsIn_edgeCountIn_sum G (F \ Cset)] at hsplit
    have hH_le14 : ∀ H ∈ ExtComps, crossEdges G Z H + edgeCountIn G H ≤ 14 := by
      intro H hH
      obtain ⟨h4, i1, i2, _, hi1Z, hi2Z, hall⟩ := hH_K4 H hH
      have he6 : edgeCountIn G H ≤ 6 := by
        have := edgeCountIn_le_choose_two G H; rw [h4] at this; omega
      have hc8 : crossEdges G Z H ≤ 8 := by
        let W2 : Finset V := {C i1, C i2}
        have hW2sub : W2 ⊆ Z := fun v hv => by rcases mem_insert.mp hv with rfl | h; exact hi1Z; rw [mem_singleton.mp h]; exact hi2Z
        have hceq : crossEdges G Z H = crossEdges G W2 H :=
          crossEdges_eq_of_ports_subset hW2sub fun v hv w hw hvw => by
            obtain ⟨i, _, rfl⟩ := mem_image.mp (mem_inter.mp hw).2
            rcases (hall v hv i).mp hvw with rfl | rfl
            · exact mem_insert_self _ _
            · exact mem_insert_of_mem (mem_singleton_self _)
        rw [hceq]
        have h1 := crossEdges_le_mul G W2 H
        have h2 : W2.card ≤ 2 := card_le_two
        rw [h4] at h1; nlinarith
      omega
    have hsum14 : ∑ H ∈ ExtComps, crossEdges G Z H + ∑ H ∈ ExtComps, edgeCountIn G H ≤ 14 * ExtComps.card := by
      rw [← sum_add_distrib]
      exact (sum_le_sum hH_le14).trans (by rw [sum_const, smul_eq_mul, mul_comm])
    dsimp only [ExtComps] at hsum14
    have hExt_card_eq : (componentsIn G (F \ Cset)).card = ExtComps.card := rfl
    omega
  have hES_le : edgeCountIn G S ≤ edgeCountIn G F + 4 * (S.card - F.card) := hFdel4.edgeCountIn_le
  have hF_le_S : F.card ≤ S.card := card_le_card hFsub
  have hmain_ineq : 8 * Z.card + (F \ Cset).card ≤ 2 * edgeCountIn G Z + 8 := by omega
  have hZ_le_c : Z.card ≤ c := by rw [← hCcard]; exact card_le_card inter_subset_right
  -- Rule out `Z.card ≤ 4`!
  have hZ5 : 5 ≤ Z.card := by
    by_contra hlt5
    have hZle4 : Z.card ≤ 4 := by omega
    by_cases hZ0 : Z.card = 0
    · have hExt0 : ExtComps.card = 0 := by
        by_contra hpos
        obtain ⟨H, hH⟩ := card_pos.mp (by omega : 0 < ExtComps.card)
        obtain ⟨_, i1, _, _, hi1Z, _, _⟩ := hH_K4 H hH
        exact notMem_empty _ (card_eq_zero.mp hZ0 ▸ hi1Z)
      have hF0 : F = ∅ := card_eq_zero.mp (by omega)
      have hle := hFdel4.edgeCountIn_le_of_card_le_four (by omega : F.card ≤ 4) (by omega : 4 ≤ S.card)
      omega
    · by_cases hZ1 : Z.card = 1
      · have hExt0 : ExtComps.card = 0 := by
          by_contra hpos
          obtain ⟨H, hH⟩ := card_pos.mp (by omega : 0 < ExtComps.card)
          obtain ⟨_, i1, i2, hd5, hi1Z, hi2Z, _⟩ := hH_K4 H hH
          have hi12 : i1 ≠ i2 := fun h => by rw [h, cycDist_self] at hd5; omega
          have h2 : 2 ≤ Z.card := by
            have hsub : ({C i1, C i2} : Finset V) ⊆ Z := fun v hv => by rcases mem_insert.mp hv with rfl | h; exact hi1Z; rw [mem_singleton.mp h]; exact hi2Z
            exact (by rw [card_pair (fun h => hi12 (hinj h))] : 2 ≤ ({C i1, C i2} : Finset V).card).trans (card_le_card hsub)
          omega
        have hF1 : F.card = 1 := by omega
        obtain ⟨v, hveq⟩ := card_eq_one.mp hF1
        have hv5 := hFdeg5 v (hveq ▸ mem_singleton_self v)
        have hdeg0 : degIn G F v = 0 := by
          unfold degIn; rw [card_eq_zero, filter_eq_empty_iff]
          intro u hu huv; exact huv.ne (mem_singleton.mp (hveq ▸ hu)).symm
        omega
      · have hEZ_cliq : 2 * edgeCountIn G Z ≤ Z.card * (Z.card - 1) := by
          have := edgeCountIn_le_choose_two G Z
          have hch : 2 * Z.card.choose 2 = Z.card * (Z.card - 1) := by
            rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self Z.card).two_dvd
          omega
        have hZ24 : Z.card = 2 ∨ Z.card = 3 ∨ Z.card = 4 := by omega
        rcases hZ24 with h | h | h <;> (rw [h] at hEZ_cliq hmain_ineq; omega)
  -- Now `5 ≤ Z.card ≤ c ≤ 11`: use `hdel5.subset_edge_bound_deg5` on `Z`!
  let eps : ℕ := if R = ∅ then 0 else 1
  have hEZ_deg5 : edgeCountIn G Z ≤ 5 * Z.card - 15 + eps := by
    have hZsubS : Z ⊆ S := inter_subset_left.trans hFsub
    rcases hR with hR0 | ⟨hR7, _⟩
    · have h1 := hdel5.subset_edge_bound_deg5 (by rw [hR0]; simp) hZsubS hZ5
      rw [hR0, if_neg Finset.not_nonempty_empty] at h1
      dsimp only [eps]; rw [if_pos hR0]; omega
    · have hRn : R.Nonempty := card_pos.mp (by omega)
      have h1 := hdel5.subset_edge_bound_deg5 (by omega : R.card ≤ 7) hZsubS hZ5
      rw [if_pos hRn] at h1
      dsimp only [eps]; rw [if_neg (fun h => by rw [h] at hR7; simp at hR7)]; omega
  have h22 : 22 + (F \ Cset).card ≤ 2 * Z.card + 2 * eps := by omega
  have heps_le1 : eps ≤ 1 := by dsimp only [eps]; split_ifs <;> omega
  have hExt0 : ExtComps.card = 0 := by omega
  have hb0 : (F \ Cset).card = 0 := by omega
  have hFC : F ⊆ Cset := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hb0)
  have hFZ : F = Z := Subset.antisymm (fun v hv => mem_inter.mpr ⟨hv, hFC hv⟩) inter_subset_left
  by_cases hZ10 : Z.card = 10
  · have heps1 : eps = 1 := by omega
    have hRne0 : R ≠ ∅ := by intro h0; dsimp only [eps] at heps1; rw [if_pos h0] at heps1; omega
    obtain ⟨hR7, hRcliq⟩ := hR.resolve_left hRne0
    have hc1011 : c = 10 ∨ c = 11 := by omega
    exact s4_case_z10 hS12 h2c hFdel4 hFdeg5 hc1011 hinj hCmem hCadj hmax hFC (by rw [hFZ, hZ10])
      hdel5.1 hR7 hRcliq (by rw [hFZ]; omega) hE
  · have hZ11 : Z.card = 11 := by omega
    have hc11 : c = 11 := by omega
    subst hc11
    have hFeq : F = Cset := eq_of_subset_of_card_le hFC (by rw [hCcard, hFZ, hZ11])
    exact s4_case_z11 hS12 h2c hFdel4 hFdeg5 hdel5 hR hinj hCmem hCadj hmax hFeq hE

/-- **Main Short-Block Stability Theorem (`R_3(C_{12}) = 24`, Section 1.5):** In any 2-connected
    block `S` (`15 ≤ S.card ≤ 24`) with no cycle of length `≥ 12` and edge count above
    `max (2 * S.card + 25) (4 * S.card - 4)` (or equal to `64` at `S.card = 17` or `92` at
    `S.card = 24`), EITHER:
    1. There exists a 5-vertex port set `U ⊆ S` on `G` itself such that every component of
       `S \ U` is a singleton, edge, or star with sole leaf-port in `U`, together with the exact
       deficit bounds relative to `5 * S.card - 15`; OR
    2. Equality `edgeCountIn G S = 4 * S.card - 4` holds at `S.card = 17` or `S.card = 24`, and
       there exist an 8-vertex set `Q ⊆ S` and a 4-subset `U4 ⊆ Q` such that `S \ Q` is
       independent and sends no edges to `Q \ U4`. -/
theorem short_block_stability_12 {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {S : Finset V}
    (hSlo : 15 ≤ S.card) (hShi : S.card ≤ 24)
    (h2c : IsTwoConnectedOn G S) (hshort : ∀ L, 12 ≤ L → ¬ HasCycleIn G S L)
    (hE : max (2 * S.card + 25) (4 * S.card - 4) < edgeCountIn G S ∨
          (S.card = 17 ∧ edgeCountIn G S = 64) ∨
          (S.card = 24 ∧ edgeCountIn G S = 92)) :
    (∃ U : Finset V, U ⊆ S ∧ U.card = 5 ∧
      let Comps := componentsIn G (S \ U)
      let Nontriv := Comps.filter (fun J => 2 ≤ J.card)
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
        edgeCountIn G S + ∑ J ∈ Nontriv, (if J.card = 2 then 5 else 3 * J.card) ≤ 5 * S.card - 15)) ∨
    (edgeCountIn G S = 4 * S.card - 4 ∧ (S.card = 17 ∨ S.card = 24) ∧
      ∃ Q U4 : Finset V, Q ⊆ S ∧ U4 ⊆ Q ∧ Q.card = 8 ∧ U4.card = 4 ∧
        (∀ x ∈ S \ Q, ∀ y ∈ S \ Q, ¬ G.Adj x y) ∧
        (∀ x ∈ S \ Q, ∀ y ∈ Q \ U4, ¬ G.Adj x y)) := by
  have _ := hShi
  have hE_ge4 : 4 * S.card - 4 ≤ edgeCountIn G S := by
    rcases hE with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  have hE_gt2 : 2 * S.card + 25 < edgeCountIn G S := by
    rcases hE with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  have hE_gt3 : 3 * S.card + 9 < edgeCountIn G S := by omega
  obtain ⟨G', hle, h2c', hshort', hsat'⟩ := short_saturate h2c hshort
  let _ : DecidableRel G'.Adj := Classical.decRel G'.Adj
  have hE_mono : edgeCountIn G S ≤ edgeCountIn G' S := edgeCountIn_mono_graph hle S
  obtain ⟨R, hdel5, hRmin⟩ := exists_deg_deletion G' S 5
  obtain ⟨hRclass, hRdel_drop, _, _, hR8_eb, hR9_eb, hR10_eb⟩ :=
    deg5_deletion_remainder (by omega) h2c' hshort' hsat' hdel5 hRmin
  -- Helper for the `R = ∅ ∨ R = K_7` branch: build 5-port structure on `G'` and transfer to `G`!
  have hfive_of : (R = ∅ ∨ (R.card = 7 ∧ ∀ u ∈ R, ∀ v ∈ R, u ≠ v → G'.Adj u v)) →
      ∃ U : Finset V, U ⊆ S ∧ U.card = 5 ∧
        let Comps := componentsIn G (S \ U)
        let Nontriv := Comps.filter (fun J => 2 ≤ J.card)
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
          edgeCountIn G S + ∑ J ∈ Nontriv, (if J.card = 2 then 5 else 3 * J.card) ≤ 5 * S.card - 15) := by
    intro hR07
    obtain ⟨c, C, hc, hinj, hCmem, hCadj, hmax, x, hxS, hxNC, Uidx, hU5, hUadj⟩ :=
      exists_singleton_longest_cycle_12 (by omega) h2c' hshort' hdel5 hR07 (by omega)
    obtain ⟨hUsub, hUcard, hcomp', _, _, hN2'⟩ :=
      five_port_singleton_structure h2c' hc hinj hCmem hCadj hmax hxS hxNC hU5 hUadj
    have htr := transfer_five_port_to_subgraph (G := G) (G' := G') (by omega) h2c hle hUsub hUcard hcomp'
      (fun h2 => by obtain ⟨a, ha, b, hb, hab, honly, _⟩ := hN2' h2; exact ⟨a, ha, b, hb, hab, honly⟩)
    exact ⟨Uidx.image C, hUsub, hUcard, htr⟩
  rcases hRclass with hR0 | ⟨hRcliq, hR7 | hR8 | hR9 | hR10⟩
  · exact Or.inl (hfive_of (Or.inl hR0))
  · exact Or.inl (hfive_of (Or.inr ⟨hR7, hRcliq⟩))
  · -- `R` is an 8-clique: forces equality `edgeCountIn G S = edgeCountIn G' S = 4 * S.card - 4` at `17` or `24`!
    right
    have hEb' := hR8_eb hR8
    have hE_eq : edgeCountIn G S = 4 * S.card - 4 := by omega
    have hE'_eq : edgeCountIn G' S = 4 * S.card - 4 := by omega
    have hS1724 : S.card = 17 ∨ S.card = 24 := by
      rcases hE with hlt | ⟨h1, _⟩ | ⟨h1, _⟩
      · omega
      · exact Or.inl h1
      · exact Or.inr h1
    have hRne : R.Nonempty := card_pos.mp (by omega)
    have hdel4' : IsDegDeletion G' S R 4 := by
      have h := hRdel_drop hRne; rw [hR8] at h; exact h
    obtain ⟨U4, hU4R, hU4card, hind', hno_cross'⟩ :=
      k8_twin_of_deg4_equality (by omega) hR8 hRcliq hdel4' hE'_eq (hshort' 12 (le_refl _))
    exact ⟨hE_eq, hS1724, R, U4, hdel5.1, hU4R, hR8, hU4card,
      fun x hx y hy hxy => hind' x hx y hy (hle hxy),
      fun x hx y hy hxy => hno_cross' x hx y hy (hle hxy)⟩
  · exfalso; have := hR9_eb hR9; omega
  · exfalso; have := hR10_eb hR10; omega

end Section15S4

end
end C1
