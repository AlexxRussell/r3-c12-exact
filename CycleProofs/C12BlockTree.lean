module

public import CycleProofs.C12Common

@[expose] public section

/-!
# C12BlockTree: Bridge-Connection, Centroid Block Decomposition & Vertex-Centre Reduction (§2)

Proves the entire Section 2 block-reduction machinery on 24 vertices with zero black boxes:
1. `connect_with_bridges`: connects any finite graph `G` to a supergraph `G' ≥ G` by adding
   only bridges (so every 2-connected subset `B` of `G'` has `G'[B] = G[B]` and is 2-connected in `G`).
2. `block_centre_dichotomy_20`: for any graph `G` on 24 vertices with `92 ≤ edgeCountIn G univ`,
   either:
   - **(Vertex Centre)** there is `z : V` such that `univ.erase z` splits into pairwise disjoint
     nonempty `G`-anticomplete parts of sizes `≤ 12`, OR
   - **(Block Centre)** there is a 2-connected `G`-block `B` (`3 ≤ B.card ≤ 20`), grouped bags
     `Small : V → Finset V` (`|Small r| ≤ 10`), and sorted exterior branches `branches : List (V × Finset V)`
     with exact edge decomposition `edgeCountIn G univ = edgeCountIn G B + ∑ edgeCountIn G (insert r X)`
     and both quadratic charge bounds `92 ≤ edgeCountIn G B + ∑ T(|X|)` and
     `92 ≤ B.card * (B.card - 1) / 2 + ∑ r ∈ B, T(|Small r|)`.
3. `vertex_centre_reduction`: proves analytically that every vertex centre on 24 vertices yields
   either a `9 × 10` complete complementary bipartite graph (`H1`) or a complete complementary
   tripartite graph `K(8,6,3)`, `K(8,5,4)`, or `K(7,5,4)`.
-/

open SimpleGraph Finset

namespace C1

noncomputable section
open scoped Classical

/-! ## Section 1: Reachability & Connected Components on `Finset V` -/

section Components

variable {V : Type*}

/-- `u` reaches `v` inside `S` via a simple path in `G`. -/
def ReachableIn (G : SimpleGraph V) (S : Finset V) (u v : V) : Prop :=
  u ∈ S ∧ v ∈ S ∧ ∃ L : List V, IsSimplePath G L ∧ (∀ x ∈ L, x ∈ S) ∧
    ∃ h : L ≠ [], L.head h = u ∧ L.getLast h = v

lemma ReachableIn.refl {G : SimpleGraph V} {S : Finset V} {u : V} (hu : u ∈ S) :
    ReachableIn G S u u :=
  ⟨hu, hu, [u], ⟨List.nodup_singleton u, List.isChain_singleton u⟩,
    fun x hx => by rw [List.mem_singleton.mp hx]; exact hu,
    List.cons_ne_nil _ _, rfl, rfl⟩

lemma ReachableIn.of_adj {G : SimpleGraph V} {S : Finset V} {u v : V}
    (hu : u ∈ S) (hv : v ∈ S) (huv : G.Adj u v) : ReachableIn G S u v :=
  ⟨hu, hv, [u, v],
    ⟨by simp [huv.ne], by simp [huv]⟩,
    fun x hx => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl <;> assumption,
    List.cons_ne_nil _ _, rfl, rfl⟩

lemma ReachableIn.mono_set {G : SimpleGraph V} {S T : Finset V} {u v : V}
    (hST : S ⊆ T) (h : ReachableIn G S u v) : ReachableIn G T u v := by
  obtain ⟨hu, hv, L, hp, hmem, hne, hh, hl⟩ := h
  exact ⟨hST hu, hST hv, L, hp, fun x hx => hST (hmem x hx), hne, hh, hl⟩

lemma ReachableIn.mono_graph {G H : SimpleGraph V} {S : Finset V} {u v : V}
    (hGH : G ≤ H) (h : ReachableIn G S u v) : ReachableIn H S u v := by
  obtain ⟨hu, hv, L, ⟨hnd, hch⟩, hmem, hne, hh, hl⟩ := h
  exact ⟨hu, hv, L, ⟨hnd, hch.imp fun _ _ hab => hGH hab⟩, hmem, hne, hh, hl⟩

private lemma simple_path_prepend {G : SimpleGraph V} {S : Finset V} {u a w : V}
    (hu : u ∈ S) (hua : G.Adj u a)
    {P : List V} (hP : IsSimplePath G P) (hPmem : ∀ x ∈ P, x ∈ S)
    (hPne : P ≠ []) (hPhd : P.head hPne = a) (hPlast : P.getLast hPne = w) :
    ∃ Q : List V, IsSimplePath G Q ∧ (∀ x ∈ Q, x ∈ S) ∧
      ∃ hQ : Q ≠ [], Q.head hQ = u ∧ Q.getLast hQ = w := by
  by_cases huP : u ∈ P
  · obtain ⟨P1, P2, hEq⟩ := List.append_of_mem huP
    let Q := u :: P2
    have hsub : Q <:+ P := ⟨P1, by simpa [Q] using hEq.symm⟩
    have hQnd : Q.Nodup := hP.1.sublist hsub.sublist
    have hQch : Q.IsChain G.Adj := hP.2.suffix hsub
    have hQmem : ∀ x ∈ Q, x ∈ S := fun x hx => hPmem x (hsub.subset hx)
    have hQlast : Q.getLast (List.cons_ne_nil _ _) = w := by
      subst hEq
      have h1 : (P1 ++ u :: P2).getLast hPne = Q.getLast (List.cons_ne_nil _ _) :=
        List.getLast_append_of_ne_nil hPne (List.cons_ne_nil u P2)
      exact h1.symm.trans hPlast
    exact ⟨Q, ⟨hQnd, hQch⟩, hQmem, List.cons_ne_nil _ _, rfl, hQlast⟩
  · refine ⟨u :: P, ⟨List.nodup_cons.mpr ⟨huP, hP.1⟩, ?_⟩, ?_, List.cons_ne_nil _ _, rfl, ?_⟩
    · cases P with
      | nil => exact (hPne rfl).elim
      | cons b bs =>
          simp only [List.head_cons] at hPhd
          subst hPhd
          exact List.isChain_cons_cons.mpr ⟨hua, hP.2⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hxP
      · exact hu
      · exact hPmem x hxP
    · rw [List.getLast_cons hPne]; exact hPlast

lemma ReachableIn.trans {G : SimpleGraph V} {S : Finset V} {u v w : V}
    (h1 : ReachableIn G S u v) (h2 : ReachableIn G S v w) : ReachableIn G S u w := by
  obtain ⟨hu, hv, L1, hL1, hmem1, hne1, hh1, hl1⟩ := h1
  obtain ⟨_, hw, L2, hL2, hmem2, hne2, hh2, hl2⟩ := h2
  refine ⟨hu, hw, ?_⟩
  induction L1 generalizing u with
  | nil => exact (hne1 rfl).elim
  | cons x xs ih =>
      simp only [List.head_cons] at hh1
      subst hh1
      cases xs with
      | nil =>
          simp only [List.getLast_singleton] at hl1
          subst hl1
          exact ⟨L2, hL2, hmem2, hne2, hh2, hl2⟩
      | cons y ys =>
          have hxy : G.Adj x y := (List.isChain_cons_cons.mp hL1.2).1
          have hsub : IsSimplePath G (y :: ys) := ⟨(List.nodup_cons.mp hL1.1).2, (List.isChain_cons_cons.mp hL1.2).2⟩
          have hsub_mem : ∀ z ∈ y :: ys, z ∈ S := fun z hz => hmem1 z (List.mem_cons_of_mem x hz)
          have hsub_last : (y :: ys).getLast (List.cons_ne_nil _ _) = v := by
            rwa [List.getLast_cons (List.cons_ne_nil y ys)] at hl1
          obtain ⟨P, hP, hPmem, hPne, hPhd, hPlast⟩ :=
            ih (hmem1 y (List.mem_cons_of_mem x List.mem_cons_self)) hsub hsub_mem
              (List.cons_ne_nil _ _) rfl hsub_last
          exact simple_path_prepend hu hxy hP hPmem hPne hPhd hPlast

lemma ReachableIn.symm {G : SimpleGraph V} {S : Finset V} {u v : V}
    (h : ReachableIn G S u v) : ReachableIn G S v u := by
  obtain ⟨hu, hv, L, hL, hmem, hne, hh, hl⟩ := h
  induction L generalizing u with
  | nil => exact (hne rfl).elim
  | cons x xs ih =>
      simp only [List.head_cons] at hh
      subst hh
      cases xs with
      | nil =>
          simp only [List.getLast_singleton] at hl
          subst hl
          exact ReachableIn.refl hu
      | cons y ys =>
          have hxy : G.Adj x y := (List.isChain_cons_cons.mp hL.2).1
          have hyS : y ∈ S := hmem y (List.mem_cons_of_mem x List.mem_cons_self)
          have hsub : IsSimplePath G (y :: ys) := ⟨(List.nodup_cons.mp hL.1).2, (List.isChain_cons_cons.mp hL.2).2⟩
          have hsub_mem : ∀ z ∈ y :: ys, z ∈ S := fun z hz => hmem z (List.mem_cons_of_mem x hz)
          have hsub_last : (y :: ys).getLast (List.cons_ne_nil _ _) = v := by
            rwa [List.getLast_cons (List.cons_ne_nil y ys)] at hl
          have hvy : ReachableIn G S v y := ih hyS hsub hsub_mem (List.cons_ne_nil _ _) rfl hsub_last
          exact hvy.trans (ReachableIn.of_adj hyS hu hxy.symm)

lemma isConnectedOn_iff_reachable {G : SimpleGraph V} {S : Finset V} :
    IsConnectedOn G S ↔ ∀ u ∈ S, ∀ v ∈ S, ReachableIn G S u v := by
  constructor
  · intro h u hu v hv; exact ⟨hu, hv, h u hu v hv⟩
  · intro h u hu v hv; exact (h u hu v hv).2.2

/-- Connected component of `u` inside `G[S]`. -/
def compOf (G : SimpleGraph V) (S : Finset V) (u : V) : Finset V :=
  S.filter fun v => ReachableIn G S u v

/-- The set of connected components of `G[S]`. -/
def compsOf [DecidableEq V] (G : SimpleGraph V) (S : Finset V) : Finset (Finset V) :=
  S.image (compOf G S)

lemma mem_compOf_iff {G : SimpleGraph V} {S : Finset V} {u v : V} :
    v ∈ compOf G S u ↔ ReachableIn G S u v := by
  unfold compOf
  simp only [mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨h.2.1, h⟩⟩

lemma self_mem_compOf {G : SimpleGraph V} {S : Finset V} {u : V} (hu : u ∈ S) :
    u ∈ compOf G S u :=
  mem_compOf_iff.mpr (ReachableIn.refl hu)

lemma compOf_subset {G : SimpleGraph V} {S : Finset V} {u : V} : compOf G S u ⊆ S :=
  filter_subset _ _

lemma compOf_eq_of_mem {G : SimpleGraph V} {S : Finset V} {u v : V}
    (hv : v ∈ compOf G S u) : compOf G S v = compOf G S u := by
  have huv : ReachableIn G S u v := mem_compOf_iff.mp hv
  ext x
  simp only [mem_compOf_iff]
  exact ⟨fun h => huv.trans h, fun h => huv.symm.trans h⟩

lemma isConnectedOn_compOf {G : SimpleGraph V} {S : Finset V} {u : V} :
    IsConnectedOn G (compOf G S u) := by
  intro a ha b hb
  have hau : ReachableIn G S u a := mem_compOf_iff.mp ha
  have hbu : ReachableIn G S u b := mem_compOf_iff.mp hb
  obtain ⟨_, _, L, hL, hmem, hne, hh, hl⟩ := hau.symm.trans hbu
  refine ⟨L, hL, fun x hx => ?_, hne, hh, hl⟩
  obtain ⟨L1, L2, hEq⟩ := List.append_of_mem hx
  let P := L1 ++ [x]
  have hPsub : P <+: L := ⟨L2, by simpa [P] using hEq.symm⟩
  have hax : ReachableIn G S a x := by
    refine ⟨hau.2.1, hmem x hx, P, ⟨hL.1.sublist hPsub.sublist, hL.2.prefix hPsub⟩,
      fun y hy => hmem y (hPsub.subset hy), by simp [P], ?_, by simp [P]⟩
    subst hEq
    cases L1 with
    | nil => exact hh
    | cons z zs => exact hh
  exact mem_compOf_iff.mpr (hau.trans hax)

lemma compsOf_nonempty [DecidableEq V] {G : SimpleGraph V} {S : Finset V} {C : Finset V}
    (hC : C ∈ compsOf G S) : C.Nonempty := by
  obtain ⟨u, hu, rfl⟩ := mem_image.mp hC
  exact ⟨u, self_mem_compOf hu⟩

lemma compsOf_subset [DecidableEq V] {G : SimpleGraph V} {S : Finset V} {C : Finset V}
    (hC : C ∈ compsOf G S) : C ⊆ S := by
  obtain ⟨u, _, rfl⟩ := mem_image.mp hC
  exact compOf_subset

lemma compsOf_connected [DecidableEq V] {G : SimpleGraph V} {S : Finset V} {C : Finset V}
    (hC : C ∈ compsOf G S) : IsConnectedOn G C := by
  obtain ⟨u, _, rfl⟩ := mem_image.mp hC
  exact isConnectedOn_compOf

lemma compsOf_pairwiseDisjoint [DecidableEq V] {G : SimpleGraph V} {S : Finset V} :
    (compsOf G S : Set (Finset V)).PairwiseDisjoint id := by
  intro C1 h1 C2 h2 hne
  obtain ⟨u, _, rfl⟩ := mem_image.mp h1
  obtain ⟨v, _, rfl⟩ := mem_image.mp h2
  change Disjoint (compOf G S u) (compOf G S v)
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  apply hne
  exact (compOf_eq_of_mem hx1).symm.trans (compOf_eq_of_mem hx2)

lemma compsOf_biUnion [DecidableEq V] {G : SimpleGraph V} {S : Finset V} :
    (compsOf G S).biUnion id = S := by
  ext x
  simp only [mem_biUnion, id_eq, compsOf, mem_image]
  constructor
  · rintro ⟨_, ⟨u, _, rfl⟩, hx⟩; exact compOf_subset hx
  · intro hx; exact ⟨compOf G S x, ⟨x, hx, rfl⟩, self_mem_compOf hx⟩

lemma compsOf_no_cross_edge [DecidableEq V] {G : SimpleGraph V} {S : Finset V} {C1 C2 : Finset V}
    (h1 : C1 ∈ compsOf G S) (h2 : C2 ∈ compsOf G S) (hne : C1 ≠ C2)
    {x y : V} (hx : x ∈ C1) (hy : y ∈ C2) : ¬ G.Adj x y := by
  obtain ⟨u, _, rfl⟩ := mem_image.mp h1
  obtain ⟨v, _, rfl⟩ := mem_image.mp h2
  intro hadj
  have hux : ReachableIn G S u x := mem_compOf_iff.mp hx
  have hvy : ReachableIn G S v y := mem_compOf_iff.mp hy
  have hxy : ReachableIn G S x y := ReachableIn.of_adj hux.2.1 hvy.2.1 hadj
  have hy1 : y ∈ compOf G S u := mem_compOf_iff.mpr (hux.trans hxy)
  exact hne ((compOf_eq_of_mem hy1).symm.trans (compOf_eq_of_mem hy))

lemma connected_subset_compOf [DecidableEq V] {G : SimpleGraph V} {S T : Finset V}
    (hTS : T ⊆ S) (hTne : T.Nonempty) (hTconn : IsConnectedOn G T) :
    ∃ C ∈ compsOf G S, T ⊆ C := by
  obtain ⟨t, ht⟩ := hTne
  refine ⟨compOf G S t, mem_image.mpr ⟨t, hTS ht, rfl⟩, fun x hx => ?_⟩
  have htx : ReachableIn G T t x := (isConnectedOn_iff_reachable.mp hTconn) t ht x hx
  exact mem_compOf_iff.mpr (htx.mono_set hTS)

lemma isConnectedOn_insert_of_adj [DecidableEq V] {G : SimpleGraph V} {S : Finset V} {z w : V}
    (hS : IsConnectedOn G S) (hw : w ∈ S) (hzw : G.Adj z w) :
    IsConnectedOn G (insert z S) := by
  rw [isConnectedOn_iff_reachable] at hS ⊢
  intro a ha b hb
  have hzwR : ReachableIn G (insert z S) z w :=
    ReachableIn.of_adj (mem_insert_self _ _) (mem_insert_of_mem hw) hzw
  have hsub : S ⊆ insert z S := subset_insert z S
  rcases mem_insert.mp ha with rfl | haS <;> rcases mem_insert.mp hb with rfl | hbS
  · exact ReachableIn.refl (mem_insert_self _ _)
  · exact hzwR.trans ((hS w hw b hbS).mono_set hsub)
  · exact ((hS a haS w hw).mono_set hsub).trans hzwR.symm
  · exact (hS a haS b hbS).mono_set hsub

/-- Every component of `G[S.erase z]` inside a connected `G[S]` has a neighbour of `z`. -/
lemma compOf_erase_has_adj [DecidableEq V] {G : SimpleGraph V} {S : Finset V} {z : V}
    (hS : IsConnectedOn G S) (hz : z ∈ S) {C : Finset V}
    (hC : C ∈ compsOf G (S.erase z)) : ∃ w ∈ C, G.Adj z w := by
  by_contra hno
  push Not at hno
  obtain ⟨x, hx⟩ := compsOf_nonempty hC
  have hxS : x ∈ S := (erase_subset z S) (compsOf_subset hC hx)
  obtain ⟨L, hL, hmem, hne, hh, hl⟩ := hS z hz x hxS
  -- Walk along `L` from `z` to `x`: find the first element in `C`!
  have hstep : ∀ (P : List V), P.IsChain G.Adj → (∀ y ∈ P, y ∈ S) →
      ∀ hP : P ≠ [], P.head hP ∉ C → P.getLast hP ∈ C → False := by
    intro P
    induction P with
    | nil => intro _ _ hP; exact (hP rfl).elim
    | cons a as ih =>
        intro hch hPm _ haNot hlast
        cases as with
        | nil => simp only [List.getLast_singleton] at hlast; exact haNot hlast
        | cons b bs =>
            have hab : G.Adj a b := (List.isChain_cons_cons.mp hch).1
            by_cases hbC : b ∈ C
            · by_cases haz : a = z
              · subst haz; exact hno b hbC hab
              · have haEr : a ∈ S.erase z := mem_erase.mpr ⟨haz, hPm a List.mem_cons_self⟩
                have haC : a ∈ C := by
                  obtain ⟨u, _, rfl⟩ := mem_image.mp hC
                  have hub := mem_compOf_iff.mp hbC
                  exact mem_compOf_iff.mpr (hub.trans (ReachableIn.of_adj hub.2.1 haEr hab.symm))
                exact haNot haC
            · exact ih (List.isChain_cons_cons.mp hch).2
                (fun y hy => hPm y (List.mem_cons_of_mem a hy))
                (List.cons_ne_nil _ _) hbC
                (by rwa [List.getLast_cons (List.cons_ne_nil b bs)] at hlast)
  have hzNot : z ∉ C := fun hzC => (mem_erase.mp (compsOf_subset hC hzC)).1 rfl
  exact hstep L hL.2 hmem hne (hh ▸ hzNot) (hl ▸ hx)

end Components

/-! ## Section 2: Connecting a Graph with Bridges (`connect_with_bridges`) -/

section Bridges

variable {V : Type*}

private def addEdgeB (H : SimpleGraph V) (u v : V) (huv : u ≠ v) : SimpleGraph V where
  Adj x y := H.Adj x y ∨ (x = u ∧ y = v) ∨ (x = v ∧ y = u)
  symm := ⟨fun _ _ h => by rcases h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact Or.inl h.symm; exact Or.inr (Or.inr ⟨rfl, rfl⟩); exact Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  loopless := ⟨fun x h => by rcases h with h | ⟨rfl, h⟩ | ⟨rfl, h⟩; exact h.ne rfl; exact huv h; exact huv h.symm⟩

private def delEdgeB (H : SimpleGraph V) (a b : V) : SimpleGraph V where
  Adj x y := H.Adj x y ∧ ¬ ((x = a ∧ y = b) ∨ (x = b ∧ y = a))
  symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, fun h => h2 (by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact Or.inr ⟨rfl, rfl⟩; exact Or.inl ⟨rfl, rfl⟩])⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ => h.ne rfl⟩

/-- An edge `{a, b}` of `H` is a bridge if removing it disconnects `a` and `b`. -/
def IsBridge [Fintype V] (H : SimpleGraph V) (a b : V) : Prop :=
  H.Adj a b ∧ ¬ ReachableIn (delEdgeB H a b) univ a b

private lemma reachable_addEdgeB_split [Fintype V] {K : SimpleGraph V} {u v a b : V} (huv : u ≠ v)
    (hreach : ReachableIn (addEdgeB K u v huv) univ a b) (hno : ¬ ReachableIn K univ a b) :
    (ReachableIn K univ a u ∧ ReachableIn K univ v b) ∨
    (ReachableIn K univ a v ∧ ReachableIn K univ u b) := by
  obtain ⟨ha_u, hb_u, L, hL, hmem_u, hne, hh, hl⟩ := hreach
  clear ha_u hb_u hmem_u
  induction L generalizing a with
  | nil => exact (hne rfl).elim
  | cons x xs ih =>
      simp only [List.head_cons] at hh; subst hh
      cases xs with
      | nil =>
          simp only [List.getLast_singleton] at hl; subst hl
          exact (hno (ReachableIn.refl (mem_univ _))).elim
      | cons y ys =>
          have hxy := (List.isChain_cons_cons.mp hL.2).1
          have hsub_ne : y :: ys ≠ [] := List.cons_ne_nil _ _
          have hsub_last : (y :: ys).getLast hsub_ne = b := by rwa [List.getLast_cons hsub_ne] at hl
          have hsub_nd : (y :: ys).Nodup := (List.nodup_cons.mp hL.1).2
          have hsub_ch : (y :: ys).IsChain (addEdgeB K u v huv).Adj := (List.isChain_cons_cons.mp hL.2).2
          rcases hxy with hKxy | ⟨hx, hy⟩ | ⟨hx, hy⟩
          · -- First step is in `K`.
            have hno_yb : ¬ ReachableIn K univ y b := fun hyb =>
              hno ((ReachableIn.of_adj (mem_univ x) (mem_univ y) hKxy).trans hyb)
            rcases ih hno_yb ⟨hsub_nd, hsub_ch⟩ hsub_ne rfl hsub_last with ⟨hyu, hvb⟩ | ⟨hyv, hub⟩
            · exact Or.inl ⟨(ReachableIn.of_adj (mem_univ x) (mem_univ y) hKxy).trans hyu, hvb⟩
            · exact Or.inr ⟨(ReachableIn.of_adj (mem_univ x) (mem_univ y) hKxy).trans hyv, hub⟩
          · -- First step is `(u, v)`: `u ∉ y :: ys`, so `{u, v}` cannot occur in `y :: ys`!
            subst x; subst y
            have huNot : u ∉ v :: ys := (List.nodup_cons.mp hL.1).1
            have hKch : (v :: ys).IsChain K.Adj := by
              have haux : ∀ (P : List V), u ∉ P → P.IsChain (addEdgeB K u v huv).Adj → P.IsChain K.Adj := by
                intro P
                induction P with
                | nil => intro _ _; exact List.isChain_nil
                | cons p ps ihp =>
                    intro hnot hch
                    cases ps with
                    | nil => exact List.isChain_singleton p
                    | cons q qs =>
                        have hpq := (List.isChain_cons_cons.mp hch).1
                        have hpnu : p ≠ u := fun h => hnot (h ▸ List.mem_cons_self)
                        have hqnu : q ≠ u := fun h => hnot (List.mem_cons_of_mem p (h ▸ List.mem_cons_self))
                        have hKpq : K.Adj p q := by
                          rcases hpq with h | ⟨h1, _⟩ | ⟨_, h2⟩
                          · exact h
                          · exact (hpnu h1).elim
                          · exact (hqnu h2).elim
                        exact List.isChain_cons_cons.mpr ⟨hKpq, ihp (fun h => hnot (List.mem_cons_of_mem p h))
                          (List.isChain_cons_cons.mp hch).2⟩
              exact haux (v :: ys) huNot hsub_ch
            exact Or.inl ⟨ReachableIn.refl (mem_univ _),
              ⟨mem_univ _, mem_univ _, v :: ys, ⟨hsub_nd, hKch⟩, fun _ _ => mem_univ _, hsub_ne, rfl, hsub_last⟩⟩
          · -- First step is `(v, u)`: `v ∉ y :: ys`, so `{u, v}` cannot occur in `y :: ys`!
            subst x; subst y
            have hvNot : v ∉ u :: ys := (List.nodup_cons.mp hL.1).1
            have hKch : (u :: ys).IsChain K.Adj := by
              have haux : ∀ (P : List V), v ∉ P → P.IsChain (addEdgeB K u v huv).Adj → P.IsChain K.Adj := by
                intro P
                induction P with
                | nil => intro _ _; exact List.isChain_nil
                | cons p ps ihp =>
                    intro hnot hch
                    cases ps with
                    | nil => exact List.isChain_singleton p
                    | cons q qs =>
                        have hpq := (List.isChain_cons_cons.mp hch).1
                        have hpnv : p ≠ v := fun h => hnot (h ▸ List.mem_cons_self)
                        have hqnv : q ≠ v := fun h => hnot (List.mem_cons_of_mem p (h ▸ List.mem_cons_self))
                        have hKpq : K.Adj p q := by
                          rcases hpq with h | ⟨_, h2⟩ | ⟨h1, _⟩
                          · exact h
                          · exact (hqnv h2).elim
                          · exact (hpnv h1).elim
                        exact List.isChain_cons_cons.mpr ⟨hKpq, ihp (fun h => hnot (List.mem_cons_of_mem p h))
                          (List.isChain_cons_cons.mp hch).2⟩
              exact haux (u :: ys) hvNot hsub_ch
            exact Or.inr ⟨ReachableIn.refl (mem_univ _),
              ⟨mem_univ _, mem_univ _, u :: ys, ⟨hsub_nd, hKch⟩, fun _ _ => mem_univ _, hsub_ne, rfl, hsub_last⟩⟩

private lemma isBridge_addEdgeB_new [Fintype V] {H : SimpleGraph V} {u v : V} (huv : u ≠ v)
    (hno : ¬ ReachableIn H univ u v) : IsBridge (addEdgeB H u v huv) u v := by
  refine ⟨Or.inr (Or.inl ⟨rfl, rfl⟩), ?_⟩
  have hdel : delEdgeB (addEdgeB H u v huv) u v ≤ H := by
    intro x y ⟨h1, h2⟩
    rcases h1 with hH | hEq | hEq
    · exact hH
    · exact (h2 (Or.inl hEq)).elim
    · exact (h2 (Or.inr hEq)).elim
  exact fun hr => hno (hr.mono_graph hdel)

private lemma isBridge_addEdgeB_old [Fintype V] {H : SimpleGraph V} {u v a b : V} (huv : u ≠ v)
    (hno : ¬ ReachableIn H univ u v) (hbr : IsBridge H a b) :
    IsBridge (addEdgeB H u v huv) a b := by
  refine ⟨Or.inl hbr.1, ?_⟩
  intro hr
  have hdel_le : delEdgeB (addEdgeB H u v huv) a b ≤ addEdgeB (delEdgeB H a b) u v huv := by
    intro x y ⟨h1, h2⟩
    rcases h1 with hH | hEq | hEq
    · exact Or.inl ⟨hH, h2⟩
    · exact Or.inr (Or.inl hEq)
    · exact Or.inr (Or.inr hEq)
  have hr' : ReachableIn (addEdgeB (delEdgeB H a b) u v huv) univ a b := hr.mono_graph hdel_le
  have hsub : delEdgeB H a b ≤ H := fun _ _ h => h.1
  have habH : ReachableIn H univ a b := ReachableIn.of_adj (mem_univ a) (mem_univ b) hbr.1
  rcases reachable_addEdgeB_split huv hr' hbr.2 with ⟨hau, hvb⟩ | ⟨hav, hub⟩
  · exact hno (((hau.mono_graph hsub).symm.trans habH).trans (hvb.mono_graph hsub).symm)
  · exact hno (((hub.mono_graph hsub).trans habH.symm).trans (hav.mono_graph hsub))

/-- Connect any finite graph `G` to a connected supergraph `G' ≥ G` by adding only bridges! -/
theorem connect_with_bridges [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    ∃ G' : SimpleGraph V, G ≤ G' ∧ IsConnectedOn G' univ ∧
      ∀ a b : V, G'.Adj a b → ¬ G.Adj a b → IsBridge G' a b := by
  suffices ∀ m : ℕ, ∀ H : SimpleGraph V,
      G ≤ H →
      (∀ a b : V, H.Adj a b → ¬ G.Adj a b → IsBridge H a b) →
      Fintype.card V * Fintype.card V - orderedEdgesIn H univ ≤ m →
      ∃ G' : SimpleGraph V, G ≤ G' ∧ IsConnectedOn G' univ ∧
        ∀ a b : V, G'.Adj a b → ¬ G.Adj a b → IsBridge G' a b from
    this (Fintype.card V * Fintype.card V - orderedEdgesIn G univ) G (le_refl _)
      (fun _ _ h1 h2 => (h2 h1).elim) (le_refl _)
  intro m
  induction m with
  | zero =>
      intro H hGH hbr hm
      by_cases hconn : IsConnectedOn H univ
      · exact ⟨H, hGH, hconn, hbr⟩
      · exfalso
        rw [isConnectedOn_iff_reachable] at hconn
        push Not at hconn
        obtain ⟨u, _, v, _, hno⟩ := hconn
        have huv : u ≠ v := fun h => hno (h ▸ ReachableIn.refl (mem_univ u))
        have hnadj : ¬ H.Adj u v := fun h => hno (ReachableIn.of_adj (mem_univ u) (mem_univ v) h)
        have hlt : orderedEdgesIn H univ < Fintype.card V * Fintype.card V := by
          unfold orderedEdgesIn
          have hss : ((univ ×ˢ univ : Finset (V × V)).filter fun p => H.Adj p.1 p.2) ⊂ (univ ×ˢ univ) := by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨filter_subset _ _, fun hEq => ?_⟩
            have hmem : (u, v) ∈ ((univ ×ˢ univ : Finset (V × V)).filter fun p => H.Adj p.1 p.2) := by
              rw [hEq]; exact mem_product.mpr ⟨mem_univ u, mem_univ v⟩
            exact hnadj (mem_filter.mp hmem).2
          have := card_lt_card hss
          rwa [card_product, card_univ] at this
        omega
  | succ m ih =>
      intro H hGH hbr hm
      by_cases hconn : IsConnectedOn H univ
      · exact ⟨H, hGH, hconn, hbr⟩
      · rw [isConnectedOn_iff_reachable] at hconn
        push Not at hconn
        obtain ⟨u, _, v, _, hno⟩ := hconn
        have huv : u ≠ v := fun h => hno (h ▸ ReachableIn.refl (mem_univ u))
        have hnadj : ¬ H.Adj u v := fun h => hno (ReachableIn.of_adj (mem_univ u) (mem_univ v) h)
        let H' := addEdgeB H u v huv
        have hHH' : H ≤ H' := fun _ _ h => Or.inl h
        have hbr' : ∀ a b : V, H'.Adj a b → ¬ G.Adj a b → IsBridge H' a b := by
          intro a b hab hnotG
          rcases hab with hH | ⟨ha, hb⟩ | ⟨ha, hb⟩
          · exact isBridge_addEdgeB_old huv hno (hbr a b hH hnotG)
          · subst a; subst b; exact isBridge_addEdgeB_new huv hno
          · subst a; subst b
            have h1 := isBridge_addEdgeB_new huv hno
            refine ⟨h1.1.symm, fun hr => h1.2 ?_⟩
            have hsym : delEdgeB H' v u = delEdgeB H' u v := by
              ext x y; simp only [delEdgeB]; tauto
            rw [hsym] at hr; exact hr.symm
        have hgt : orderedEdgesIn H univ < orderedEdgesIn H' univ := by
          unfold orderedEdgesIn
          refine card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun p hp =>
            mem_filter.mpr ⟨(mem_filter.mp hp).1, Or.inl (mem_filter.mp hp).2⟩, fun hEq => ?_⟩)
          have hmem : (u, v) ∈ ((univ ×ˢ univ : Finset (V × V)).filter fun p => H'.Adj p.1 p.2) :=
            mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
          rw [← hEq] at hmem; exact hnadj (mem_filter.mp hmem).2
        exact ih H' (hGH.trans hHH') hbr' (by omega)

/-- No bridge of `G'` can lie inside a 2-connected subset `B` (`|B| ≥ 3`). -/
lemma not_isBridge_in_twoConnected [Fintype V] [DecidableEq V] {G' : SimpleGraph V} {B : Finset V}
    (hB : IsTwoConnectedOn G' B) {u v : V} (hu : u ∈ B) (hv : v ∈ B) (huv : G'.Adj u v) :
    ¬ IsBridge G' u v := by
  intro hbr
  have hcard : 1 ≤ ((B.erase u).erase v).card := by
    have h1 := card_erase_of_mem hu
    have h2 : v ∈ B.erase u := mem_erase.mpr ⟨huv.ne.symm, hv⟩
    have h3 := card_erase_of_mem h2
    have := hB.1
    omega
  obtain ⟨w, hw⟩ := card_pos.mp (by omega : 0 < ((B.erase u).erase v).card)
  have hwv : w ≠ v := (mem_erase.mp hw).1
  have hwu : w ≠ u := (mem_erase.mp (mem_erase.mp hw).2).1
  have hwB : w ∈ B := (mem_erase.mp (mem_erase.mp hw).2).2
  have huw : ReachableIn G' (B.erase v) u w :=
    (isConnectedOn_iff_reachable.mp (hB.2 v hv)) u (mem_erase.mpr ⟨huv.ne, hu⟩) w (mem_erase.mpr ⟨hwv, hwB⟩)
  have hwv' : ReachableIn G' (B.erase u) w v :=
    (isConnectedOn_iff_reachable.mp (hB.2 u hu)) w (mem_erase.mpr ⟨hwu, hwB⟩) v (mem_erase.mpr ⟨huv.ne.symm, hv⟩)
  have hlift : ∀ {S : Finset V} {x y : V}, (v ∉ S ∨ u ∉ S) →
      ReachableIn G' S x y → ReachableIn (delEdgeB G' u v) univ x y := by
    intro S x y hnot ⟨_, _, L, ⟨hnd, hch⟩, hmem, hne, hh, hl⟩
    refine ⟨mem_univ _, mem_univ _, L, ⟨hnd, ?_⟩, fun _ _ => mem_univ _, hne, hh, hl⟩
    have haux : ∀ P : List V, (∀ z ∈ P, z ∈ S) → P.IsChain G'.Adj → P.IsChain (delEdgeB G' u v).Adj := by
      intro P
      induction P with
      | nil => intro _ _; exact List.isChain_nil
      | cons p ps ihp =>
          intro hPm hPc
          cases ps with
          | nil => exact List.isChain_singleton p
          | cons q qs =>
              have hpq := (List.isChain_cons_cons.mp hPc).1
              have hpS : p ∈ S := hPm p List.mem_cons_self
              have hqS : q ∈ S := hPm q (List.mem_cons_of_mem p List.mem_cons_self)
              have hne_uv : ¬ ((p = u ∧ q = v) ∨ (p = v ∧ q = u)) := by
                rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> rcases hnot with hv' | hu' <;>
                  first | exact hv' hqS | exact hv' hpS | exact hu' hqS | exact hu' hpS
              exact List.isChain_cons_cons.mpr ⟨⟨hpq, hne_uv⟩,
                ihp (fun z hz => hPm z (List.mem_cons_of_mem p hz)) (List.isChain_cons_cons.mp hPc).2⟩
    exact haux L hmem hch
  have h1 := hlift (Or.inl (notMem_erase v B)) huw
  have h2 := hlift (Or.inr (notMem_erase u B)) hwv'
  exact hbr.2 (h1.trans h2)

end Bridges

/-! ## Section 3: Centroid Block-Centre Dichotomy on 20 Vertices -/

section BlockCentre24

variable {V : Type*}

/-- Every simple path between two vertices of `B` in a graph with separated `Small r` bags stays in `B`. -/
private lemma path_stays_in_core {G' : SimpleGraph V} {B : Finset V} {Small : V → Finset V}
    (hdisjB : ∀ r ∈ B, Disjoint B (Small r))
    (hcover : ∀ x, x ∉ B → ∃ r ∈ B, x ∈ Small r)
    (hnoEdge : ∀ r ∈ B, ∀ x ∈ Small r, ∀ y, G'.Adj x y → y = r ∨ y ∈ Small r)
    {L : List V} (hL : IsSimplePath G' L) (hne : L ≠ [])
    (hh : L.head hne ∈ B) (hl : L.getLast hne ∈ B) :
    ∀ x ∈ L, x ∈ B := by
  intro x hx
  by_contra hxB
  obtain ⟨r, hrB, hxr⟩ := hcover x hxB
  have hne_r : ∀ b ∈ B, b ∉ Small r := fun b hb => Finset.disjoint_left.mp (hdisjB r hrB) hb
  -- Split `L` around `x`: `L = L1 ++ x :: L2`.
  obtain ⟨L1, L2, hEq⟩ := List.append_of_mem hx
  -- In `L1 ++ [x]`, head is in `B` (not in `Small r`), last is `x ∈ Small r`, so some step enters `Small r` from `r`!
  have hpre_r : r ∈ L1 := by
    have haux : ∀ (P : List V) (y : V), (P ++ [y]).IsChain G'.Adj →
        y ∈ Small r → (∀ hP : P ≠ [], P.head hP ∉ Small r) → P ≠ [] → r ∈ P := by
      intro P
      induction P with
      | nil => intro _ _ _ _ hneP; exact (hneP rfl).elim
      | cons a as ih =>
          intro y hch hyr hhd _
          cases as with
          | nil =>
              simp only [List.cons_append, List.nil_append] at hch
              have hay : G'.Adj a y := (List.isChain_cons_cons.mp hch).1
              have haNot : a ∉ Small r := hhd (List.cons_ne_nil _ _)
              rcases hnoEdge r hrB y hyr a hay.symm with rfl | har
              · exact List.mem_cons_self
              · exact (haNot har).elim
          | cons b bs =>
              by_cases hbr : b ∈ Small r
              · have hab : G'.Adj a b := (List.isChain_cons_cons.mp hch).1
                have haNot : a ∉ Small r := hhd (List.cons_ne_nil _ _)
                rcases hnoEdge r hrB b hbr a hab.symm with rfl | har
                · exact List.mem_cons_self
                · exact (haNot har).elim
              · have hsub_ch : ((b :: bs) ++ [y]).IsChain G'.Adj := (List.isChain_cons_cons.mp hch).2
                exact List.mem_cons_of_mem a (ih y hsub_ch hyr (fun _ => hbr) (List.cons_ne_nil _ _))
    have hL1_ne : L1 ≠ [] := by
      intro h0; subst h0
      simp only [List.nil_append] at hEq
      have : L.head hne = x := by subst hEq; rfl
      exact hne_r (L.head hne) hh (this ▸ hxr)
    have hL1_hd : ∀ hP : L1 ≠ [], L1.head hP ∉ Small r := fun hP => by
      have : L1.head hP = L.head hne := by
        subst hEq; exact (List.head_append_of_ne_nil hP).symm
      rw [this]; exact hne_r _ hh
    have hpre_sub : (L1 ++ [x]) <+: L := ⟨L2, by simpa [List.append_assoc] using hEq.symm⟩
    exact haux L1 x (hL.2.prefix hpre_sub) hxr hL1_hd hL1_ne
  -- In `x :: L2`, head is `x ∈ Small r`, last is in `B` (not in `Small r`), so some step exits `Small r` to `r`!
  have hsuf_r : r ∈ L2 := by
    have haux : ∀ (y : V) (P : List V), (y :: P).IsChain G'.Adj →
        y ∈ Small r → (y :: P).getLast (List.cons_ne_nil _ _) ∉ Small r → r ∈ P := by
      intro y P
      induction P generalizing y with
      | nil => intro _ hyr hlast; simp only [List.getLast_singleton] at hlast; exact (hlast hyr).elim
      | cons b bs ih =>
          intro hch hyr hlast
          have hyb : G'.Adj y b := (List.isChain_cons_cons.mp hch).1
          rcases hnoEdge r hrB y hyr b hyb with rfl | hbr
          · exact List.mem_cons_self
          · have hlast' : (b :: bs).getLast (List.cons_ne_nil _ _) ∉ Small r := by
              rwa [List.getLast_cons (List.cons_ne_nil _ _)] at hlast
            exact List.mem_cons_of_mem b (ih b (List.isChain_cons_cons.mp hch).2 hbr hlast')
    have hsuf_sub : (x :: L2) <:+ L := ⟨L1, hEq.symm⟩
    have hsuf_last : (x :: L2).getLast (List.cons_ne_nil _ _) ∉ Small r := by
      have : (x :: L2).getLast (List.cons_ne_nil _ _) = L.getLast hne := by
        subst hEq; exact (List.getLast_append_of_ne_nil hne (List.cons_ne_nil x L2)).symm
      rw [this]; exact hne_r _ hl
    exact haux x L2 (hL.2.suffix hsuf_sub) hxr hsuf_last
  -- Now `r ∈ L1` and `r ∈ L2` contradicts `(L1 ++ x :: L2).Nodup`!
  have hnd : (L1 ++ x :: L2).Nodup := hEq ▸ hL.1
  rw [List.nodup_append] at hnd
  exact hnd.2.2 r hpre_r r (List.mem_cons_of_mem x hsuf_r) rfl

private lemma edgeCountIn_le_choose2 [DecidableEq V] (G : SimpleGraph V) (S : Finset V) :
    edgeCountIn G S ≤ S.card * (S.card - 1) / 2 := by
  have h1 := two_mul_edgeCountIn G S
  have h2 : orderedEdgesIn G S ≤ S.card * (S.card - 1) := by
    unfold orderedEdgesIn
    have hsub : ((S ×ˢ S).filter fun p => G.Adj p.1 p.2) ⊆ S.offDiag := by
      intro p hp
      obtain ⟨hpm, hadj⟩ := mem_filter.mp hp
      obtain ⟨h1, h2⟩ := mem_product.mp hpm
      exact mem_offDiag.mpr ⟨h1, h2, hadj.ne⟩
    have := card_le_card hsub
    rwa [offDiag_card, ← Nat.mul_sub_one] at this
  omega

/-- Edge-count additivity when `univ` is `B ∪ ⋃ branches` with no cross-edges outside `B` and `insert r X`. -/
private lemma orderedEdgesIn_block_branches [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (B : Finset V) (branches : List (V × Finset V))
    (hbr_mem : ∀ br ∈ branches, br.1 ∈ B ∧ br.2.Nonempty ∧ Disjoint B br.2)
    (hbr_disj : branches.Pairwise (fun b1 b2 => Disjoint b1.2 b2.2))
    (hbr_cover : ∀ x : V, x ∈ B ∨ ∃ br ∈ branches, x ∈ br.2)
    (hbr_noB : ∀ br ∈ branches, ∀ x ∈ br.2, ∀ y ∈ B.erase br.1, ¬ G.Adj x y)
    (hbr_noCross : ∀ b1 ∈ branches, ∀ b2 ∈ branches, b1 ≠ b2 → ∀ x ∈ b1.2, ∀ y ∈ b2.2, ¬ G.Adj x y) :
    orderedEdgesIn G univ =
      orderedEdgesIn G B + (branches.map fun br => orderedEdgesIn G (insert br.1 br.2)).sum := by
  let E (S : Finset V) : Finset (V × V) := (S ×ˢ S).filter fun p => G.Adj p.1 p.2
  have hE_eq : ∀ S, (E S).card = orderedEdgesIn G S := fun _ => rfl
  -- Prove by induction on a sublist of `branches`!
  have hdisj_B : ∀ br ∈ branches, Disjoint (E B) (E (insert br.1 br.2)) := by
    intro br hbr
    rw [Finset.disjoint_left]
    intro ⟨x, y⟩ h1 h2
    obtain ⟨h1m, hadj⟩ := mem_filter.mp h1
    obtain ⟨h2m, _⟩ := mem_filter.mp h2
    obtain ⟨hxB, hyB⟩ := mem_product.mp h1m
    obtain ⟨hx2, hy2⟩ := mem_product.mp h2m
    have hdisj := (hbr_mem br hbr).2.2
    rcases mem_insert.mp hx2 with rfl | hxbr
    · rcases mem_insert.mp hy2 with rfl | hybr
      · exact hadj.ne rfl
      · exact Finset.disjoint_left.mp hdisj hyB hybr
    · exact Finset.disjoint_left.mp hdisj hxB hxbr
  have hdisj_br : branches.Pairwise (fun b1 b2 => Disjoint (E (insert b1.1 b1.2)) (E (insert b2.1 b2.2))) := by
    refine hbr_disj.imp_of_mem ?_
    intro b1 b2 hb1 hb2 hd
    rw [Finset.disjoint_left]
    intro ⟨x, y⟩ h1 h2
    obtain ⟨h1m, hadj⟩ := mem_filter.mp h1
    obtain ⟨h2m, _⟩ := mem_filter.mp h2
    obtain ⟨hx1, hy1⟩ := mem_product.mp h1m
    obtain ⟨hx2, hy2⟩ := mem_product.mp h2m
    have hB1 := (hbr_mem b1 hb1).1
    have hB2 := (hbr_mem b2 hb2).1
    have hdB1 := (hbr_mem b1 hb1).2.2
    have hdB2 := (hbr_mem b2 hb2).2.2
    rcases mem_insert.mp hx1 with rfl | hx1' <;> rcases mem_insert.mp hy1 with rfl | hy1'
    · exact hadj.ne rfl
    · rcases mem_insert.mp hy2 with rfl | hy2'
      · exact Finset.disjoint_left.mp hdB1 hB2 hy1'
      · exact Finset.disjoint_left.mp hd hy1' hy2'
    · rcases mem_insert.mp hx2 with rfl | hx2'
      · exact Finset.disjoint_left.mp hdB1 hB2 hx1'
      · exact Finset.disjoint_left.mp hd hx1' hx2'
    · rcases mem_insert.mp hx2 with rfl | hx2'
      · exact Finset.disjoint_left.mp hdB1 hB2 hx1'
      · exact Finset.disjoint_left.mp hd hx1' hx2'
  -- Every edge in `E univ` belongs to `E B` or `E (insert br.1 br.2)` for some `br ∈ branches`.
  have hcov_E : ∀ p ∈ E univ, p ∈ E B ∨ ∃ br ∈ branches, p ∈ E (insert br.1 br.2) := by
    intro ⟨x, y⟩ hp
    obtain ⟨_, hadj⟩ := mem_filter.mp hp
    rcases hbr_cover x with hxB | ⟨b1, hb1, hx1⟩
    · rcases hbr_cover y with hyB | ⟨b2, hb2, hy2⟩
      · exact Or.inl (mem_filter.mpr ⟨mem_product.mpr ⟨hxB, hyB⟩, hadj⟩)
      · by_cases hxb2 : x = b2.1
        · subst hxb2
          exact Or.inr ⟨b2, hb2, mem_filter.mpr ⟨mem_product.mpr ⟨mem_insert_self _ _, mem_insert_of_mem hy2⟩, hadj⟩⟩
        · exact (hbr_noB b2 hb2 y hy2 x (mem_erase.mpr ⟨hxb2, hxB⟩) hadj.symm).elim
    · rcases hbr_cover y with hyB | ⟨b2, hb2, hy2⟩
      · by_cases hyb1 : y = b1.1
        · subst hyb1
          exact Or.inr ⟨b1, hb1, mem_filter.mpr ⟨mem_product.mpr ⟨mem_insert_of_mem hx1, mem_insert_self _ _⟩, hadj⟩⟩
        · exact (hbr_noB b1 hb1 x hx1 y (mem_erase.mpr ⟨hyb1, hyB⟩) hadj).elim
      · by_cases heq : b1 = b2
        · subst heq
          exact Or.inr ⟨b1, hb1, mem_filter.mpr ⟨mem_product.mpr ⟨mem_insert_of_mem hx1, mem_insert_of_mem hy2⟩, hadj⟩⟩
        · exact (hbr_noCross b1 hb1 b2 hb2 heq x hx1 y hy2 hadj).elim
  -- Compute cardinality of union of pairwise disjoint finsets along `branches`.
  have hfold_card : ∀ (L : List (V × Finset V)),
      L.Pairwise (fun b1 b2 => Disjoint (E (insert b1.1 b1.2)) (E (insert b2.1 b2.2))) →
      (L.foldr (fun br acc => E (insert br.1 br.2) ∪ acc) ∅).card =
        (L.map fun br => (E (insert br.1 br.2)).card).sum := by
    intro L
    induction L with
    | nil => intro _; simp
    | cons a as ih =>
        intro hpw
        rw [List.pairwise_cons] at hpw
        simp only [List.foldr_cons, List.map_cons, List.sum_cons]
        have hdisj_acc : Disjoint (E (insert a.1 a.2)) (as.foldr (fun br acc => E (insert br.1 br.2) ∪ acc) ∅) := by
          rw [Finset.disjoint_left]
          intro p hp1 hp2
          have hmem_fold : ∀ (M : List (V × Finset V)),
              p ∈ M.foldr (fun br acc => E (insert br.1 br.2) ∪ acc) ∅ →
              ∃ br ∈ M, p ∈ E (insert br.1 br.2) := by
            intro M
            induction M with
            | nil => simp
            | cons m ms ihm =>
                intro hm
                simp only [List.foldr_cons, mem_union] at hm
                rcases hm with h | h
                · exact ⟨m, List.mem_cons_self, h⟩
                · obtain ⟨br, hbr, hpb⟩ := ihm h; exact ⟨br, List.mem_cons_of_mem m hbr, hpb⟩
          obtain ⟨br, hbr, hpb⟩ := hmem_fold as hp2
          exact Finset.disjoint_left.mp (hpw.1 br hbr) hp1 hpb
        rw [card_union_of_disjoint hdisj_acc, ih hpw.2]
  have hmem_fold_iff : ∀ (L : List (V × Finset V)) (p : V × V),
      p ∈ L.foldr (fun br acc => E (insert br.1 br.2) ∪ acc) ∅ ↔ ∃ br ∈ L, p ∈ E (insert br.1 br.2) := by
    intro L p
    induction L with
    | nil => simp
    | cons a as ih =>
        simp only [List.foldr_cons, mem_union, List.mem_cons, exists_eq_or_imp, ih]
  have hunion : E univ = E B ∪ branches.foldr (fun br acc => E (insert br.1 br.2) ∪ acc) ∅ := by
    ext p
    simp only [mem_union, hmem_fold_iff]
    constructor
    · exact hcov_E p
    · rintro (h | ⟨br, _, h⟩)
      · exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩, (mem_filter.mp h).2⟩
      · exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩, (mem_filter.mp h).2⟩
  have hdisj_all : Disjoint (E B) (branches.foldr (fun br acc => E (insert br.1 br.2) ∪ acc) ∅) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    obtain ⟨br, hbr, hp2'⟩ := (hmem_fold_iff branches p).mp hp2
    exact Finset.disjoint_left.mp (hdisj_B br hbr) hp1 hp2'
  rw [← hE_eq, hunion, card_union_of_disjoint hdisj_all, hfold_card branches hdisj_br]
  rfl

private lemma list_map_toList_sum {α : Type*} (s : Finset α) (f : α → ℕ) :
    (s.toList.map f).sum = ∑ x ∈ s, f x := by
  have h : ((s.toList.map f : List ℕ) : Multiset ℕ) = s.val.map f := by
    rw [← Multiset.map_coe, Finset.coe_toList]
  rw [← Multiset.sum_coe, h]; rfl

/-- **Section 2 Block-Centre Dichotomy on 20 Vertices:**
    Any graph `G` on `V` (`|V| = 24`) with `92 ≤ edgeCountIn G univ` has either a vertex centre
    (all deleted components `≤ 10`) or a 2-connected block centre `B` (`3 ≤ |B| ≤ 20`) with
    separated exterior bags `Small r` (`|Small r| ≤ 10`) and nonincreasingly sorted exterior branches
    satisfying both quadratic edge-charge inequalities! -/
theorem block_centre_dichotomy_24 [Fintype V] [DecidableEq V] (hV : Fintype.card V = 24)
    (G : SimpleGraph V) (hE : 92 ≤ edgeCountIn G univ) :
    (∃ (z : V) (Cs : Finset (Finset V)),
      (∀ C ∈ Cs, C.Nonempty ∧ C.card ≤ 12) ∧
      (Cs : Set (Finset V)).PairwiseDisjoint id ∧
      Cs.biUnion id = univ.erase z ∧
      (∀ C1 ∈ Cs, ∀ C2 ∈ Cs, C1 ≠ C2 → ∀ x ∈ C1, ∀ y ∈ C2, ¬ G.Adj x y)) ∨
    (∃ (B : Finset V) (Small : V → Finset V) (branches : List (V × Finset V)),
      3 ≤ B.card ∧
      IsTwoConnectedOn G B ∧
      (∀ r ∈ B, Disjoint B (Small r) ∧ (Small r).card ≤ 10) ∧
      (B : Set V).PairwiseDisjoint Small ∧
      B ∪ B.biUnion Small = univ ∧
      (∀ r ∈ B, ∀ x ∈ Small r, ∀ y ∈ B.erase r, ¬ G.Adj x y) ∧
      (∀ r1 ∈ B, ∀ r2 ∈ B, r1 ≠ r2 → ∀ x ∈ Small r1, ∀ y ∈ Small r2, ¬ G.Adj x y) ∧
      92 ≤ B.card * (B.card - 1) / 2 + ∑ r ∈ B, (Small r).card * ((Small r).card + 1) / 2 ∧
      (∀ br ∈ branches, br.1 ∈ B ∧ br.2.Nonempty ∧ br.2 ⊆ Small br.1 ∧ br.2.card ≤ 10) ∧
      branches.Pairwise (fun b1 b2 => b2.2.card ≤ b1.2.card) ∧
      branches.Pairwise (fun b1 b2 => Disjoint b1.2 b2.2) ∧
      (branches.map fun br => br.2.card).sum = 24 - B.card ∧
      (∀ x : V, x ∈ B ∨ ∃ br ∈ branches, x ∈ br.2) ∧
      (∀ br ∈ branches, ∀ x ∈ br.2, ∀ y ∈ B.erase br.1, ¬ G.Adj x y) ∧
      (∀ b1 ∈ branches, ∀ b2 ∈ branches, b1 ≠ b2 → ∀ x ∈ b1.2, ∀ y ∈ b2.2, ¬ G.Adj x y) ∧
      92 ≤ edgeCountIn G B + (branches.map fun br => br.2.card * (br.2.card + 1) / 2).sum) := by
  obtain ⟨G', hGG', hconn, hbridge⟩ := connect_with_bridges G
  by_cases hvc : ∃ z : V, ∀ C ∈ compsOf G' (univ.erase z), C.card ≤ 12
  · left
    obtain ⟨z, hz⟩ := hvc
    refine ⟨z, compsOf G' (univ.erase z),
      fun C hC => ⟨compsOf_nonempty hC, hz C hC⟩,
      compsOf_pairwiseDisjoint, compsOf_biUnion,
      fun C1 h1 C2 h2 hne x hx y hy hadj =>
        compsOf_no_cross_edge h1 h2 hne hx hy (hGG' hadj)⟩
  · right
    push Not at hvc
    -- For every `w : V`, there is a unique component `Big w` of `G' - w` with `|Big w| ≥ 13`.
    have hexBig : ∀ w : V, ∃ C ∈ compsOf G' (univ.erase w), 13 ≤ C.card := fun w => by
      obtain ⟨C, hC, hgt⟩ := hvc w; exact ⟨C, hC, by omega⟩
    let Big : V → Finset V := fun w => Classical.choose (hexBig w)
    have hBig_mem : ∀ w, Big w ∈ compsOf G' (univ.erase w) := fun w => (Classical.choose_spec (hexBig w)).1
    have hBig_card : ∀ w, 13 ≤ (Big w).card := fun w => (Classical.choose_spec (hexBig w)).2
    have hBig_sub : ∀ w, Big w ⊆ univ.erase w := fun w => compsOf_subset (hBig_mem w)
    have hBig_conn : ∀ w, IsConnectedOn G' (Big w) := fun w => compsOf_connected (hBig_mem w)
    have hBig_uniq : ∀ (w : V) (C : Finset V), C ∈ compsOf G' (univ.erase w) → 13 ≤ C.card → C = Big w := by
      intro w C hC h13
      by_contra hne
      have hd : Disjoint C (Big w) := compsOf_pairwiseDisjoint hC (hBig_mem w) hne
      have hun : C ∪ Big w ⊆ univ.erase w := union_subset (compsOf_subset hC) (hBig_sub w)
      have hcard := card_le_card hun
      rw [card_union_of_disjoint hd, card_erase_of_mem (mem_univ w), card_univ, hV] at hcard
      have := hBig_card w
      omega
    let Small : V → Finset V := fun w => (univ.erase w) \ Big w
    have hSmall_card : ∀ w, (Small w).card ≤ 10 := fun w => by
      have h1 : (Small w).card = (univ.erase w).card - (Big w).card := card_sdiff_of_subset (hBig_sub w)
      rw [card_erase_of_mem (mem_univ w), card_univ, hV] at h1
      have := hBig_card w; omega
    have hSmall_no_Big : ∀ w, ∀ x ∈ Small w, ∀ y ∈ Big w, ¬ G'.Adj x y := by
      intro w x hx y hy
      have hxEr : x ∈ univ.erase w := (mem_sdiff.mp hx).1
      have hxNot : x ∉ Big w := (mem_sdiff.mp hx).2
      have hCx : compOf G' (univ.erase w) x ∈ compsOf G' (univ.erase w) := mem_image.mpr ⟨x, hxEr, rfl⟩
      have hne : compOf G' (univ.erase w) x ≠ Big w := fun h => hxNot (h ▸ self_mem_compOf hxEr)
      exact compsOf_no_cross_edge hCx (hBig_mem w) hne (self_mem_compOf hxEr) hy
    -- Claim A: Crossing Lemma. If `v ∈ Small u`, then `insert u (Big u) ⊆ Big v` and `insert v (Small v) ⊆ Small u`.
    have hcross : ∀ u v : V, v ∈ Small u →
        insert u (Big u) ⊆ Big v ∧ insert v (Small v) ⊆ Small u ∧ (Small v).card < (Small u).card := by
      intro u v hvu
      obtain ⟨w0, hw0, huw0⟩ := compOf_erase_has_adj hconn (mem_univ u) (hBig_mem u)
      have hTconn : IsConnectedOn G' (insert u (Big u)) := isConnectedOn_insert_of_adj (hBig_conn u) hw0 huw0
      have hvNotT : v ∉ insert u (Big u) := by
        rw [mem_insert]; push Not
        exact ⟨(mem_erase.mp (mem_sdiff.mp hvu).1).1, (mem_sdiff.mp hvu).2⟩
      have hTsub : insert u (Big u) ⊆ univ.erase v := fun x hx =>
        mem_erase.mpr ⟨fun h => hvNotT (h ▸ hx), mem_univ x⟩
      obtain ⟨C, hCmem, hTsubC⟩ := connected_subset_compOf hTsub ⟨u, mem_insert_self _ _⟩ hTconn
      have hC13 : 13 ≤ C.card := by
        have h1 : (Big u).card ≤ (insert u (Big u)).card := card_le_card (subset_insert _ _)
        have h2 : (insert u (Big u)).card ≤ C.card := card_le_card hTsubC
        have := hBig_card u; omega
      have hCeq : C = Big v := hBig_uniq v C hCmem hC13
      have h1 : insert u (Big u) ⊆ Big v := hCeq ▸ hTsubC
      have h2 : insert v (Small v) ⊆ Small u := by
        intro x hx
        rcases mem_insert.mp hx with rfl | hxv
        · exact hvu
        · have hxNotBv : x ∉ Big v := (mem_sdiff.mp hxv).2
          have hxNotT : x ∉ insert u (Big u) := fun h => hxNotBv (h1 h)
          rw [mem_insert] at hxNotT; push Not at hxNotT
          exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨hxNotT.1, mem_univ x⟩, hxNotT.2⟩
      have h3 : (Small v).card < (Small u).card := by
        have hvNotSv : v ∉ Small v := fun h => (mem_erase.mp (mem_sdiff.mp h).1).1 rfl
        have := card_le_card h2
        rw [card_insert_of_notMem hvNotSv] at this; omega
      exact ⟨h1, h2, h3⟩
    -- Define the core block `B`!
    let B : Finset V := univ.filter fun z => ∀ w : V, w ≠ z → z ∈ Big w
    have hmemB_iff : ∀ z, z ∈ B ↔ ∀ w : V, w ≠ z → z ∉ Small w := fun z => by
      simp only [B, mem_filter, mem_univ, true_and]
      constructor
      · intro h w hw hS; exact (mem_sdiff.mp hS).2 (h w hw)
      · intro h w hw
        by_contra hnb
        exact h w hw (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hw.symm, mem_univ z⟩, hnb⟩)
    -- Claim C: Every `x ∉ B` belongs to `Small r` for some `r ∈ B`.
    have hcover : ∀ x : V, x ∉ B → ∃ r ∈ B, x ∈ Small r := by
      intro x hxB
      rw [hmemB_iff] at hxB; push Not at hxB
      let Sx := univ.filter fun w => x ∈ Small w
      have hSx_ne : Sx.Nonempty := by
        obtain ⟨w, _, hxw⟩ := hxB; exact ⟨w, mem_filter.mpr ⟨mem_univ w, hxw⟩⟩
      obtain ⟨r, hrSx, hmax⟩ := exists_max_image Sx (fun w => (Small w).card) hSx_ne
      have hxr : x ∈ Small r := (mem_filter.mp hrSx).2
      refine ⟨r, ?_, hxr⟩
      rw [hmemB_iff]
      intro w hwr hrw
      obtain ⟨_, hsub, hlt⟩ := hcross w r hrw
      have hxw : x ∈ Small w := hsub (mem_insert_of_mem hxr)
      have hwSx : w ∈ Sx := mem_filter.mpr ⟨mem_univ w, hxw⟩
      have := hmax w hwSx
      omega
    -- Disjointness & containment: for distinct `r1, r2 ∈ B`, `Small r2 ⊆ Big r1` (hence disjoint from `Small r1`).
    have hSmall_in_Big : ∀ r1 ∈ B, ∀ r2 ∈ B, r1 ≠ r2 → Small r2 ⊆ Big r1 := by
      intro r1 hr1 r2 hr2 hne x hx2
      have hr2_Big1 : r2 ∈ Big r1 := (mem_filter.mp hr2).2 r1 hne
      have hr1_Big2 : r1 ∈ Big r2 := (mem_filter.mp hr1).2 r2 hne.symm
      have hxEr2 : x ∈ univ.erase r2 := (mem_sdiff.mp hx2).1
      let Cx := compOf G' (univ.erase r2) x
      have hCx_mem : Cx ∈ compsOf G' (univ.erase r2) := mem_image.mpr ⟨x, hxEr2, rfl⟩
      have hCx_ne_Big2 : Cx ≠ Big r2 := fun h => (mem_sdiff.mp hx2).2 (h ▸ self_mem_compOf hxEr2)
      have hCx_disj_Big2 : Disjoint Cx (Big r2) := compsOf_pairwiseDisjoint hCx_mem (hBig_mem r2) hCx_ne_Big2
      obtain ⟨w0, hw0, hr2w0⟩ := compOf_erase_has_adj hconn (mem_univ r2) hCx_mem
      have hTconn : IsConnectedOn G' (insert r2 Cx) := isConnectedOn_insert_of_adj (compsOf_connected hCx_mem) hw0 hr2w0
      have hr1NotT : r1 ∉ insert r2 Cx := by
        rw [mem_insert]; push Not
        exact ⟨hne, fun hr1Cx => Finset.disjoint_left.mp hCx_disj_Big2 hr1Cx hr1_Big2⟩
      have hTsub : insert r2 Cx ⊆ univ.erase r1 := fun y hy =>
        mem_erase.mpr ⟨fun h => hr1NotT (h ▸ hy), mem_univ y⟩
      obtain ⟨C, hCmem, hTsubC⟩ := connected_subset_compOf hTsub ⟨r2, mem_insert_self _ _⟩ hTconn
      have hr2C : r2 ∈ C := hTsubC (mem_insert_self _ _)
      have hCeq : C = Big r1 := by
        by_contra hne'
        exact Finset.disjoint_left.mp (compsOf_pairwiseDisjoint hCmem (hBig_mem r1) hne') hr2C hr2_Big1
      exact hCeq ▸ hTsubC (mem_insert_of_mem (self_mem_compOf hxEr2))
    have hdisjB : ∀ r ∈ B, Disjoint B (Small r) := fun r _ => by
      rw [Finset.disjoint_left]
      intro z hzB hzr
      have hne : r ≠ z := fun h => (mem_erase.mp (mem_sdiff.mp hzr).1).1 h.symm
      exact (mem_sdiff.mp hzr).2 ((mem_filter.mp hzB).2 r hne)
    have hpairSmall : (B : Set V).PairwiseDisjoint Small := by
      intro r1 hr1 r2 hr2 hne
      change Disjoint (Small r1) (Small r2)
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact (mem_sdiff.mp hx1).2 (hSmall_in_Big r1 hr1 r2 hr2 hne hx2)
    have hU : B ∪ B.biUnion Small = univ := by
      ext x; simp only [mem_union, mem_biUnion, mem_univ, iff_true]
      by_cases hx : x ∈ B
      · exact Or.inl hx
      · obtain ⟨r, hrB, hxr⟩ := hcover x hx; exact Or.inr ⟨r, hrB, hxr⟩
    -- Prove `3 ≤ B.card`!
    have hB3 : 3 ≤ B.card := by
      have hcard_sum : 24 = B.card + ∑ r ∈ B, (Small r).card := by
        have hdisjU : Disjoint B (B.biUnion Small) := by
          rw [Finset.disjoint_left]
          intro x hxB hxU
          obtain ⟨r, hrB, hxr⟩ := mem_biUnion.mp hxU
          exact Finset.disjoint_left.mp (hdisjB r hrB) hxB hxr
        have h1 : (B ∪ B.biUnion Small).card = 24 := by rw [hU, card_univ, hV]
        rw [card_union_of_disjoint hdisjU, card_biUnion hpairSmall] at h1
        omega
      have hsum_le : ∑ r ∈ B, (Small r).card ≤ 10 * B.card := by
        calc ∑ r ∈ B, (Small r).card ≤ ∑ _r ∈ B, 10 := sum_le_sum fun r _ => hSmall_card r
          _ = 10 * B.card := by rw [sum_const, smul_eq_mul, mul_comm]
      omega
    -- Edge separation for `Small r`:
    have hSmall_edge : ∀ r ∈ B, ∀ x ∈ Small r, ∀ y : V, G'.Adj x y → y = r ∨ y ∈ Small r := by
      intro r hr x hx y hxy
      by_cases hyr : y = r
      · exact Or.inl hyr
      · right
        by_contra hny
        have hyBig : y ∈ Big r := by
          have hyEr : y ∈ univ.erase r := mem_erase.mpr ⟨hyr, mem_univ y⟩
          by_contra hnb; exact hny (mem_sdiff.mpr ⟨hyEr, hnb⟩)
        exact hSmall_no_Big r x hx y hyBig hxy
    -- Prove `IsTwoConnectedOn G' B`!
    have hB2G' : IsTwoConnectedOn G' B := by
      refine ⟨hB3, fun z hzB u hu v hv => ?_⟩
      have huBig : u ∈ Big z := (mem_filter.mp (mem_erase.mp hu).2).2 z (mem_erase.mp hu).1.symm
      have hvBig : v ∈ Big z := (mem_filter.mp (mem_erase.mp hv).2).2 z (mem_erase.mp hv).1.symm
      obtain ⟨L, hL, hLmem, hne, hh, hl⟩ := hBig_conn z u huBig v hvBig
      have hLinB : ∀ x ∈ L, x ∈ B :=
        path_stays_in_core hdisjB hcover hSmall_edge hL hne (hh ▸ (mem_erase.mp hu).2) (hl ▸ (mem_erase.mp hv).2)
      refine ⟨L, hL, fun x hx => mem_erase.mpr ⟨?_, hLinB x hx⟩, hne, hh, hl⟩
      exact (mem_erase.mp (hBig_sub z (hLmem x hx))).1
    -- Since `B` is 2-connected in `G'`, no bridge of `G'` lies inside `B`, so `G'[B] = G[B]` and `IsTwoConnectedOn G B`!
    have hGB_iff : ∀ u ∈ B, ∀ v ∈ B, G'.Adj u v ↔ G.Adj u v := fun u hu v hv =>
      ⟨fun h => by
        by_contra hnotG
        exact not_isBridge_in_twoConnected hB2G' hu hv h (hbridge u v h hnotG),
       fun h => hGG' h⟩
    have hB2G : IsTwoConnectedOn G B := by
      refine ⟨hB3, fun z hz u hu v hv => ?_⟩
      obtain ⟨L, ⟨hnd, hch⟩, hmem, hne, hh, hl⟩ := hB2G'.2 z hz u hu v hv
      have hGch : L.IsChain G.Adj := by
        have haux : ∀ P : List V, (∀ x ∈ P, x ∈ B) → P.IsChain G'.Adj → P.IsChain G.Adj := by
          intro P
          induction P with
          | nil => intro _ _; exact List.isChain_nil
          | cons a as ih =>
              intro hPm hPc
              cases as with
              | nil => exact List.isChain_singleton a
              | cons b bs =>
                  exact List.isChain_cons_cons.mpr ⟨(hGB_iff a (hPm a List.mem_cons_self)
                    b (hPm b (List.mem_cons_of_mem a List.mem_cons_self))).mp
                    (List.isChain_cons_cons.mp hPc).1,
                    ih (fun x hx => hPm x (List.mem_cons_of_mem a hx)) (List.isChain_cons_cons.mp hPc).2⟩
        exact haux L (fun x hx => (mem_erase.mp (hmem x hx)).2) hch
      exact ⟨L, ⟨hnd, hGch⟩, hmem, hne, hh, hl⟩
    -- Build the list of separate branches `(r, C)` where `r ∈ B` and `C ∈ compsOf G' (Small r)`, sorted by `C.card` descending!
    let rawBranches : List (V × Finset V) :=
      B.toList.flatMap fun r => (compsOf G' (Small r)).toList.map fun C => (r, C)
    let branches : List (V × Finset V) := rawBranches.mergeSort (fun b1 b2 => decide (b2.2.card ≤ b1.2.card))
    have hperm : branches.Perm rawBranches := List.mergeSort_perm rawBranches _
    have hbr_mem_raw : ∀ br, br ∈ rawBranches ↔ br.1 ∈ B ∧ br.2 ∈ compsOf G' (Small br.1) := fun br => by
      simp only [rawBranches, List.mem_flatMap, mem_toList, List.mem_map]
      constructor
      · rintro ⟨r, hr, C, hC, hEq⟩
        cases hEq; exact ⟨hr, hC⟩
      · rintro ⟨hr, hC⟩
        exact ⟨br.1, hr, br.2, hC, rfl⟩
    have hbr_mem_iff : ∀ br, br ∈ branches ↔ br.1 ∈ B ∧ br.2 ∈ compsOf G' (Small br.1) :=
      fun br => (hperm.mem_iff).trans (hbr_mem_raw br)
    have hraw_disj : rawBranches.Pairwise (fun b1 b2 => Disjoint b1.2 b2.2) := by
      unfold rawBranches
      rw [List.pairwise_flatMap]
      refine ⟨fun r hr => ?_, ?_⟩
      · rw [List.pairwise_map]
        exact (nodup_toList (compsOf G' (Small r))).imp_of_mem fun {C1 C2} h1 h2 hne =>
          compsOf_pairwiseDisjoint (mem_toList.mp h1) (mem_toList.mp h2) hne
      · refine (nodup_toList B).imp_of_mem fun {r1 r2} hr1 hr2 hne => ?_
        intro b1 hb1 b2 hb2
        obtain ⟨C1, hC1, rfl⟩ := List.mem_map.mp hb1
        obtain ⟨C2, hC2, rfl⟩ := List.mem_map.mp hb2
        exact (hpairSmall (mem_toList.mp hr1) (mem_toList.mp hr2) hne).mono
          (compsOf_subset (mem_toList.mp hC1)) (compsOf_subset (mem_toList.mp hC2))
    have hbr_disj : branches.Pairwise (fun b1 b2 => Disjoint b1.2 b2.2) :=
      hperm.symm.pairwise_iff (fun {_ _} h => h.symm) |>.mp hraw_disj
    have hbr_sorted : branches.Pairwise (fun b1 b2 => b2.2.card ≤ b1.2.card) := by
      have hs := List.pairwise_mergeSort (le := fun b1 b2 : V × Finset V => decide (b2.2.card ≤ b1.2.card))
        (by intro a b c hab hbc; simp only [decide_eq_true_eq] at hab hbc ⊢; omega)
        (by intro a b; simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) rawBranches
      exact hs.imp fun h => decide_eq_true_eq.mp h
    have hbr_noCross : ∀ b1 ∈ branches, ∀ b2 ∈ branches, b1 ≠ b2 → ∀ x ∈ b1.2, ∀ y ∈ b2.2, ¬ G.Adj x y := by
      intro b1 hb1 b2 hb2 hne x hx y hy hadj
      obtain ⟨hr1, hC1⟩ := (hbr_mem_iff b1).mp hb1
      obtain ⟨hr2, hC2⟩ := (hbr_mem_iff b2).mp hb2
      by_cases hr : b1.1 = b2.1
      · have hCne : b1.2 ≠ b2.2 := fun h => hne (Prod.ext hr h)
        rw [← hr] at hC2
        exact compsOf_no_cross_edge hC1 hC2 hCne hx hy (hGG' hadj)
      · exact hSmall_no_Big b1.1 x (compsOf_subset hC1 hx) y (hSmall_in_Big b1.1 hr1 b2.1 hr2 hr (compsOf_subset hC2 hy)) (hGG' hadj)
    have hbr_noB : ∀ br ∈ branches, ∀ x ∈ br.2, ∀ y ∈ B.erase br.1, ¬ G.Adj x y := by
      intro br hbr x hx y hy hadj
      obtain ⟨hr, hC⟩ := (hbr_mem_iff br).mp hbr
      have hyBig : y ∈ Big br.1 := (mem_filter.mp (mem_erase.mp hy).2).2 br.1 (mem_erase.mp hy).1.symm
      exact hSmall_no_Big br.1 x (compsOf_subset hC hx) y hyBig (hGG' hadj)
    have hbr_cover : ∀ x : V, x ∈ B ∨ ∃ br ∈ branches, x ∈ br.2 := by
      intro x
      by_cases hxB : x ∈ B
      · exact Or.inl hxB
      · obtain ⟨r, hrB, hxr⟩ := hcover x hxB
        exact Or.inr ⟨(r, compOf G' (Small r) x), (hbr_mem_iff _).mpr ⟨hrB, mem_image.mpr ⟨x, hxr, rfl⟩⟩,
          self_mem_compOf hxr⟩
    have hsum_flat : ∀ (l : List V) (f : V → List ℕ),
        (l.flatMap f).sum = (l.map fun a => (f a).sum).sum := by
      intro l f; induction l with | nil => simp | cons a as ih => simp [ih]
    -- Sum of branch sizes equals `24 - B.card`!
    have hbr_sum : (branches.map fun br => br.2.card).sum = 24 - B.card := by
      have h1 : (branches.map fun br => br.2.card).sum = (rawBranches.map fun br => br.2.card).sum :=
        (hperm.map _).sum_eq
      rw [h1]
      have h2 : (rawBranches.map fun br => br.2.card).sum = ∑ r ∈ B, (Small r).card := by
        unfold rawBranches
        rw [List.map_flatMap, hsum_flat, list_map_toList_sum]
        refine sum_congr rfl fun r _ => ?_
        rw [List.map_map]
        change ((compsOf G' (Small r)).toList.map fun C => C.card).sum = (Small r).card
        rw [list_map_toList_sum]
        have hbi : (compsOf G' (Small r)).biUnion id = Small r := compsOf_biUnion
        have hc := card_biUnion (s := compsOf G' (Small r)) (t := id) compsOf_pairwiseDisjoint
        rw [hbi] at hc; exact hc.symm
      rw [h2]
      have hdisjU : Disjoint B (B.biUnion Small) := by
        rw [Finset.disjoint_left]
        intro x hxB hxU
        obtain ⟨r, hrB, hxr⟩ := mem_biUnion.mp hxU
        exact Finset.disjoint_left.mp (hdisjB r hrB) hxB hxr
      have htot : (B ∪ B.biUnion Small).card = 24 := by rw [hU, card_univ, hV]
      rw [card_union_of_disjoint hdisjU, card_biUnion hpairSmall] at htot
      omega
    -- Exact edge decomposition via `orderedEdgesIn_block_branches`!
    have hord := orderedEdgesIn_block_branches G B branches
      (fun br hbr => by
        obtain ⟨hr, hC⟩ := (hbr_mem_iff br).mp hbr
        exact ⟨hr, compsOf_nonempty hC, (hdisjB br.1 hr).mono_right (compsOf_subset hC)⟩)
      hbr_disj hbr_cover hbr_noB hbr_noCross
    have hbr_edge_eq : edgeCountIn G univ = edgeCountIn G B + (branches.map fun br => edgeCountIn G (insert br.1 br.2)).sum := by
      have h2u := two_mul_edgeCountIn G univ
      have h2B := two_mul_edgeCountIn G B
      have h2sum : 2 * (branches.map fun br => edgeCountIn G (insert br.1 br.2)).sum =
          (branches.map fun br => orderedEdgesIn G (insert br.1 br.2)).sum := by
        induction branches with
        | nil => simp
        | cons a as ih =>
            simp only [List.map_cons, List.sum_cons, Nat.mul_add, two_mul_edgeCountIn, ih]
      omega
    have hbr_quad : 92 ≤ edgeCountIn G B + (branches.map fun br => br.2.card * (br.2.card + 1) / 2).sum := by
      have hle : (branches.map fun br => edgeCountIn G (insert br.1 br.2)).sum ≤
          (branches.map fun br => br.2.card * (br.2.card + 1) / 2).sum := by
        have haux : ∀ L : List (V × Finset V), (∀ br ∈ L, br.1 ∉ br.2) →
            (L.map fun br => edgeCountIn G (insert br.1 br.2)).sum ≤
            (L.map fun br => br.2.card * (br.2.card + 1) / 2).sum := by
          intro L
          induction L with
          | nil => intro _; simp
          | cons a as ih =>
              intro hnot
              simp only [List.map_cons, List.sum_cons]
              have ha := edgeCountIn_le_choose2 G (insert a.1 a.2)
              rw [card_insert_of_notMem (hnot a List.mem_cons_self)] at ha
              have hmul : (a.2.card + 1) * (a.2.card + 1 - 1) / 2 = a.2.card * (a.2.card + 1) / 2 := by
                rw [Nat.add_sub_cancel, Nat.mul_comm]
              rw [hmul] at ha
              have has := ih (fun br hbr => hnot br (List.mem_cons_of_mem a hbr))
              omega
        exact haux branches (fun br hbr => by
          obtain ⟨hr, hC⟩ := (hbr_mem_iff br).mp hbr
          exact fun hmem => Finset.disjoint_left.mp (hdisjB br.1 hr) hr (compsOf_subset hC hmem))
      omega
    -- Superadditivity of `m * (m + 1) / 2` gives the grouped bag inequality too!
    have hT_super : ∀ S : Finset (Finset V),
        ∑ C ∈ S, C.card * (C.card + 1) / 2 ≤ (∑ C ∈ S, C.card) * ((∑ C ∈ S, C.card) + 1) / 2 := by
      intro S
      induction S using Finset.induction with
      | empty => simp
      | insert a s ha ih =>
          rw [sum_insert ha, sum_insert ha]
          have hpair : ∀ x y : ℕ, x * (x + 1) / 2 + y * (y + 1) / 2 ≤ (x + y) * (x + y + 1) / 2 := by
            intro x y
            have h2 : ∀ n : ℕ, 2 * (n * (n + 1) / 2) = n * (n + 1) := fun n =>
              Nat.mul_div_cancel' (Nat.even_mul_succ_self n).two_dvd
            have hx := h2 x; have hy := h2 y; have hxy := h2 (x + y)
            have hmul : x * (x + 1) + y * (y + 1) ≤ (x + y) * (x + y + 1) := by nlinarith
            omega
          exact le_trans (Nat.add_le_add_left ih _) (hpair a.card (∑ C ∈ s, C.card))
    have hbag_quad : 92 ≤ B.card * (B.card - 1) / 2 + ∑ r ∈ B, (Small r).card * ((Small r).card + 1) / 2 := by
      have hB_le := edgeCountIn_le_choose2 G B
      have hsum_eq : (branches.map fun br => br.2.card * (br.2.card + 1) / 2).sum =
          ∑ r ∈ B, ∑ C ∈ compsOf G' (Small r), C.card * (C.card + 1) / 2 := by
        rw [(hperm.map _).sum_eq]
        unfold rawBranches
        rw [List.map_flatMap, hsum_flat, list_map_toList_sum]
        refine sum_congr rfl fun r _ => ?_
        rw [List.map_map]
        change ((compsOf G' (Small r)).toList.map fun C => C.card * (C.card + 1) / 2).sum = _
        rw [list_map_toList_sum]
      have hsum_le : ∑ r ∈ B, ∑ C ∈ compsOf G' (Small r), C.card * (C.card + 1) / 2 ≤
          ∑ r ∈ B, (Small r).card * ((Small r).card + 1) / 2 := by
        refine sum_le_sum fun r _ => ?_
        have h1 := hT_super (compsOf G' (Small r))
        have hbi : (compsOf G' (Small r)).biUnion id = Small r := compsOf_biUnion
        have hc := card_biUnion (s := compsOf G' (Small r)) (t := id) compsOf_pairwiseDisjoint
        rw [hbi] at hc
        change (Small r).card = ∑ C ∈ compsOf G' (Small r), C.card at hc
        rwa [← hc] at h1
      omega
    exact ⟨B, Small, branches, hB3, hB2G,
      fun r hr => ⟨hdisjB r hr, hSmall_card r⟩,
      hpairSmall, hU,
      fun r hr x hx y hy hadj =>
        hSmall_no_Big r x hx y ((mem_filter.mp (mem_erase.mp hy).2).2 r (mem_erase.mp hy).1.symm) (hGG' hadj),
      fun r1 hr1 r2 hr2 hne x hx y hy hadj =>
        hSmall_no_Big r1 x hx y (hSmall_in_Big r1 hr1 r2 hr2 hne hy) (hGG' hadj),
      hbag_quad,
      fun br hbr => by
        obtain ⟨hr, hC⟩ := (hbr_mem_iff br).mp hbr
        exact ⟨hr, compsOf_nonempty hC, compsOf_subset hC, le_trans (card_le_card (compsOf_subset hC)) (hSmall_card br.1)⟩,
      hbr_sorted, hbr_disj, hbr_sum, hbr_cover, hbr_noB, hbr_noCross, hbr_quad⟩

end BlockCentre24

/-! ## Section 4: Analytic Vertex-Centre Packing Reduction (§2.1) -/

section VertexCentre

variable {V : Type*}

/-- Every vertex centre on 24 vertices yields either an `11 × 12` complete red-blue bipartite graph (`H1`)
    or a complete red-blue tripartite graph `K(10,10,3)`, `K(9,7,4)`, or `K(8,7,4)`. -/
theorem vertex_centre_reduction_24 [Fintype V] [DecidableEq V] (hV : Fintype.card V = 24)
    {R B G : SimpleGraph V}
    (hcov : ∀ u v : V, u ≠ v → ¬ G.Adj u v → R.Adj u v ∨ B.Adj u v)
    {z : V} {Cs : Finset (Finset V)}
    (hCs_ne : ∀ C ∈ Cs, C.Nonempty ∧ C.card ≤ 12)
    (hCs_disj : (Cs : Set (Finset V)).PairwiseDisjoint id)
    (hCs_union : Cs.biUnion id = univ.erase z)
    (hCs_noG : ∀ C1 ∈ Cs, ∀ C2 ∈ Cs, C1 ≠ C2 → ∀ x ∈ C1, ∀ y ∈ C2, ¬ G.Adj x y) :
    (∃ A Bset : Finset V, A.card = 11 ∧ Bset.card = 12 ∧ Disjoint A Bset ∧
      ∀ a ∈ A, ∀ b ∈ Bset, R.Adj a b ∨ B.Adj a b) ∨
    (∃ P1 P2 P3 : Finset V, CompleteTripartiteOn R B P1 P2 P3 ∧
      ((P1.card = 10 ∧ P2.card = 10 ∧ P3.card = 3) ∨
       (P1.card = 9 ∧ P2.card = 7 ∧ P3.card = 4) ∨
       (P1.card = 8 ∧ P2.card = 7 ∧ P3.card = 4))) := by
  suffices ∀ n : ℕ, ∀ (Ps : Finset (Finset V)),
      Ps.card ≤ n →
      (∀ C ∈ Ps, C.Nonempty ∧ C.card ≤ 12) →
      (Ps : Set (Finset V)).PairwiseDisjoint id →
      Ps.biUnion id = univ.erase z →
      (∀ C1 ∈ Ps, ∀ C2 ∈ Ps, C1 ≠ C2 → ∀ x ∈ C1, ∀ y ∈ C2, ¬ G.Adj x y) →
      (∃ A Bset : Finset V, A.card = 11 ∧ Bset.card = 12 ∧ Disjoint A Bset ∧
        ∀ a ∈ A, ∀ b ∈ Bset, R.Adj a b ∨ B.Adj a b) ∨
      (∃ P1 P2 P3 : Finset V, CompleteTripartiteOn R B P1 P2 P3 ∧
        ((P1.card = 10 ∧ P2.card = 10 ∧ P3.card = 3) ∨
         (P1.card = 9 ∧ P2.card = 7 ∧ P3.card = 4) ∨
         (P1.card = 8 ∧ P2.card = 7 ∧ P3.card = 4))) from
    this Cs.card Cs (le_refl _) hCs_ne hCs_disj hCs_union hCs_noG
  intro n
  induction n with
  | zero =>
      intro Ps hcard _ _ hun _
      have h0 : Ps = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
      subst h0
      have : (univ.erase z).card = 23 := by rw [card_erase_of_mem (mem_univ z), card_univ, hV]
      rw [← hun] at this; simp at this
  | succ n ih =>
      intro Ps hcard hne hdisj hun hnoG
      have hsum23 : ∑ C ∈ Ps, C.card = 23 := by
        have h1 := card_biUnion (s := Ps) (t := id) hdisj
        rw [hun, card_erase_of_mem (mem_univ z), card_univ, hV] at h1
        exact h1.symm
      by_cases hsub11 : ∃ Ds ⊆ Ps, (Ds.biUnion id).card = 11
      · left
        obtain ⟨Ds, hDsSub, hDs11⟩ := hsub11
        let A := Ds.biUnion id
        let Bset := (Ps \ Ds).biUnion id
        have hdisjAB : Disjoint A Bset := by
          rw [Finset.disjoint_left]
          intro x hxA hxB
          obtain ⟨C1, hC1, hx1⟩ := mem_biUnion.mp hxA
          obtain ⟨C2, hC2, hx2⟩ := mem_biUnion.mp hxB
          have hneC : C1 ≠ C2 := fun h => (mem_sdiff.mp hC2).2 (h ▸ hC1)
          exact Finset.disjoint_left.mp (hdisj (hDsSub hC1) (mem_sdiff.mp hC2).1 hneC) hx1 hx2
        have hunAB : A ∪ Bset = univ.erase z := by
          rw [← hun]
          ext x; simp only [A, Bset, mem_union, mem_biUnion, id_eq, mem_sdiff]
          constructor
          · rintro (⟨C, hC, hx⟩ | ⟨C, ⟨hC, _⟩, hx⟩)
            · exact ⟨C, hDsSub hC, hx⟩
            · exact ⟨C, hC, hx⟩
          · rintro ⟨C, hC, hx⟩
            by_cases hCD : C ∈ Ds
            · exact Or.inl ⟨C, hCD, hx⟩
            · exact Or.inr ⟨C, ⟨hC, hCD⟩, hx⟩
        have hB12 : Bset.card = 12 := by
          have h1 : (A ∪ Bset).card = 23 := by rw [hunAB, card_erase_of_mem (mem_univ z), card_univ, hV]
          rw [card_union_of_disjoint hdisjAB, hDs11] at h1; omega
        refine ⟨A, Bset, hDs11, hB12, hdisjAB, fun a ha b hb => ?_⟩
        obtain ⟨C1, hC1, ha1⟩ := mem_biUnion.mp ha
        obtain ⟨C2, hC2, hb2⟩ := mem_biUnion.mp hb
        have hneC : C1 ≠ C2 := fun h => (mem_sdiff.mp hC2).2 (h ▸ hC1)
        have hab : a ≠ b := fun h => Finset.disjoint_left.mp hdisjAB ha (h ▸ hb)
        exact hcov a b hab (hnoG C1 (hDsSub hC1) C2 (mem_sdiff.mp hC2).1 hneC a ha1 b hb2)
      · push Not at hsub11
        have hle10 : ∀ C ∈ Ps, C.card ≤ 10 := by
          intro C hC
          have hle12 := (hne C hC).2
          have hne11 : C.card ≠ 11 := by
            intro h11
            have := hsub11 {C} (singleton_subset_iff.mpr hC)
            simp [h11] at this
          have hne12 : C.card ≠ 12 := by
            intro h12
            have hsub : Ps.erase C ⊆ Ps := erase_subset C Ps
            have hcardE : ((Ps.erase C).biUnion id).card = 11 := by
              rw [card_biUnion (hdisj.subset (by exact_mod_cast hsub))]
              change ∑ X ∈ Ps.erase C, X.card = 11
              have := add_sum_erase Ps (fun X : Finset V => X.card) hC
              omega
            exact hsub11 (Ps.erase C) hsub hcardE
          omega
        by_cases h4 : 4 ≤ Ps.card
        · have hPs_ne : Ps.Nonempty := card_pos.mp (by omega)
          obtain ⟨C1, hC1, hmin1⟩ := exists_min_image Ps (fun C => C.card) hPs_ne
          have hEr_ne : (Ps.erase C1).Nonempty := card_pos.mp (by rw [card_erase_of_mem hC1]; omega)
          obtain ⟨C2, hC2e, hmin2⟩ := exists_min_image (Ps.erase C1) (fun C => C.card) hEr_ne
          have hC21 : C2 ≠ C1 := (mem_erase.mp hC2e).1
          have hC2 : C2 ∈ Ps := (mem_erase.mp hC2e).2
          have hsum_le11 : C1.card + C2.card ≤ 11 := by
            let rest := (Ps.erase C1).erase C2
            have hrest_card : 2 ≤ rest.card := by
              rw [card_erase_of_mem hC2e, card_erase_of_mem hC1]; omega
            have hrest_sum : ∑ C ∈ rest, C.card ≥ 2 * C2.card := by
              calc ∑ C ∈ rest, C.card ≥ ∑ _C ∈ rest, C2.card :=
                    sum_le_sum fun C hC => hmin2 C (mem_erase.mp hC).2
                _ = rest.card * C2.card := by rw [sum_const, smul_eq_mul]
                _ ≥ 2 * C2.card := Nat.mul_le_mul_right _ hrest_card
            have hsplit : C1.card + C2.card + ∑ C ∈ rest, C.card = 23 := by
              have h1 := add_sum_erase Ps (fun C : Finset V => C.card) hC1
              have h2 := add_sum_erase (Ps.erase C1) (fun C : Finset V => C.card) hC2e
              dsimp only [rest]; omega
            have hc12 : C1.card ≤ C2.card := hmin1 C2 hC2
            omega
          have hdisj12 : Disjoint C1 C2 := hdisj hC1 hC2 hC21.symm
          have hne11_12 : C1.card + C2.card ≠ 11 := by
            intro h11
            have hsub : ({C1, C2} : Finset (Finset V)) ⊆ Ps := by
              intro X hX; simp only [mem_insert, mem_singleton] at hX; rcases hX with rfl | rfl <;> assumption
            have hcard12 : (({C1, C2} : Finset (Finset V)).biUnion id).card = 11 := by
              rw [biUnion_insert, singleton_biUnion]
              exact (card_union_of_disjoint hdisj12).trans h11
            exact hsub11 {C1, C2} hsub hcard12
          have hle10_12 : (C1 ∪ C2).card ≤ 10 := by rw [card_union_of_disjoint hdisj12]; omega
          let rest := (Ps.erase C1).erase C2
          let Ps' := insert (C1 ∪ C2) rest
          have hnotMem : C1 ∪ C2 ∉ rest := by
            intro hm
            have hmPs : C1 ∪ C2 ∈ Ps := (mem_erase.mp (mem_erase.mp hm).2).2
            have hne1 : C1 ∪ C2 ≠ C1 := fun h => by
              have hcu := card_union_of_disjoint hdisj12
              have hpos := (hne C2 hC2).1.card_pos; rw [h] at hcu; omega
            have hd := hdisj hmPs hC1 hne1
            obtain ⟨x, hx⟩ := (hne C1 hC1).1
            exact Finset.disjoint_left.mp hd (mem_union_left C2 hx) hx
          have hPs'_card : Ps'.card ≤ n := by
            rw [card_insert_of_notMem hnotMem, card_erase_of_mem hC2e, card_erase_of_mem hC1]
            omega
          apply ih Ps' hPs'_card
          · intro C hC
            rcases mem_insert.mp hC with rfl | hCr
            · exact ⟨(hne C1 hC1).1.mono subset_union_left, by omega⟩
            · exact hne C (mem_erase.mp (mem_erase.mp hCr).2).2
          · intro X hX Y hY hXY
            rcases mem_insert.mp hX with rfl | hXr <;> rcases mem_insert.mp hY with rfl | hYr
            · exact (hXY rfl).elim
            · have hYP := (mem_erase.mp (mem_erase.mp hYr).2).2
              have hY1 : Y ≠ C1 := (mem_erase.mp (mem_erase.mp hYr).2).1
              have hY2 : Y ≠ C2 := (mem_erase.mp hYr).1
              exact Finset.disjoint_union_left.mpr ⟨hdisj hC1 hYP hY1.symm, hdisj hC2 hYP hY2.symm⟩
            · have hXP := (mem_erase.mp (mem_erase.mp hXr).2).2
              have hX1 : X ≠ C1 := (mem_erase.mp (mem_erase.mp hXr).2).1
              have hX2 : X ≠ C2 := (mem_erase.mp hXr).1
              exact Finset.disjoint_union_right.mpr ⟨hdisj hXP hC1 hX1, hdisj hXP hC2 hX2⟩
            · exact hdisj (mem_erase.mp (mem_erase.mp hXr).2).2 (mem_erase.mp (mem_erase.mp hYr).2).2 hXY
          · rw [← hun]
            ext x; simp only [Ps', rest, biUnion_insert, mem_union, mem_biUnion, id_eq, mem_erase]
            constructor
            · rintro ((hx1 | hx2) | ⟨C, ⟨_, _, hC⟩, hx⟩)
              · exact ⟨C1, hC1, hx1⟩
              · exact ⟨C2, hC2, hx2⟩
              · exact ⟨C, hC, hx⟩
            · rintro ⟨C, hC, hx⟩
              by_cases h1 : C = C1
              · subst h1; exact Or.inl (Or.inl hx)
              · by_cases h2 : C = C2
                · subst h2; exact Or.inl (Or.inr hx)
                · exact Or.inr ⟨C, ⟨h2, h1, hC⟩, hx⟩
          · intro X hX Y hY hXY x hx y hy
            rcases mem_insert.mp hX with rfl | hXr <;> rcases mem_insert.mp hY with rfl | hYr
            · exact (hXY rfl).elim
            · have hYP := (mem_erase.mp (mem_erase.mp hYr).2).2
              have hY1 : Y ≠ C1 := (mem_erase.mp (mem_erase.mp hYr).2).1
              have hY2 : Y ≠ C2 := (mem_erase.mp hYr).1
              rcases mem_union.mp hx with hx1 | hx2
              · exact hnoG C1 hC1 Y hYP hY1.symm x hx1 y hy
              · exact hnoG C2 hC2 Y hYP hY2.symm x hx2 y hy
            · have hXP := (mem_erase.mp (mem_erase.mp hXr).2).2
              have hX1 : X ≠ C1 := (mem_erase.mp (mem_erase.mp hXr).2).1
              have hX2 : X ≠ C2 := (mem_erase.mp hXr).1
              rcases mem_union.mp hy with hy1 | hy2
              · exact hnoG X hXP C1 hC1 hX1 x hx y hy1
              · exact hnoG X hXP C2 hC2 hX2 x hx y hy2
            · exact hnoG X (mem_erase.mp (mem_erase.mp hXr).2).2 Y (mem_erase.mp (mem_erase.mp hYr).2).2 hXY x hx y hy
        · have hcard3 : Ps.card = 3 := by
            have hle : ∑ C ∈ Ps, C.card ≤ 10 * Ps.card := by
              calc ∑ C ∈ Ps, C.card ≤ ∑ _C ∈ Ps, 10 := sum_le_sum fun C hC => hle10 C hC
                _ = 10 * Ps.card := by rw [sum_const, smul_eq_mul, mul_comm]
            omega
          obtain ⟨A1, A2, A3, h12, h13, h23, rfl⟩ := card_eq_three.mp hcard3
          have hA1 : A1 ∈ ({A1, A2, A3} : Finset (Finset V)) := mem_insert_self _ _
          have hA2 : A2 ∈ ({A1, A2, A3} : Finset (Finset V)) := mem_insert_of_mem (mem_insert_self _ _)
          have hA3 : A3 ∈ ({A1, A2, A3} : Finset (Finset V)) := mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
          have htrip : ∀ X Y Z : Finset V,
              X ∈ ({A1, A2, A3} : Finset (Finset V)) →
              Y ∈ ({A1, A2, A3} : Finset (Finset V)) →
              Z ∈ ({A1, A2, A3} : Finset (Finset V)) →
              X ≠ Y → X ≠ Z → Y ≠ Z → CompleteTripartiteOn R B X Y Z := by
            intro X Y Z hX hY hZ hXY hXZ hYZ
            refine ⟨hdisj hX hY hXY, hdisj hX hZ hXZ, hdisj hY hZ hYZ,
              fun u hu v hv => hcov u v (fun h => Finset.disjoint_left.mp (hdisj hX hY hXY) hu (h ▸ hv)) (hnoG X hX Y hY hXY u hu v hv),
              fun u hu v hv => hcov u v (fun h => Finset.disjoint_left.mp (hdisj hX hZ hXZ) hu (h ▸ hv)) (hnoG X hX Z hZ hXZ u hu v hv),
              fun u hu v hv => hcov u v (fun h => Finset.disjoint_left.mp (hdisj hY hZ hYZ) hu (h ▸ hv)) (hnoG Y hY Z hZ hYZ u hu v hv)⟩
          have hfin : ∀ X Y Z : Finset V,
              CompleteTripartiteOn R B X Y Z →
              X.card ≤ 10 → Y.card ≤ 10 → Z.card ≤ 10 →
              X.card + Y.card + Z.card = 23 →
              Y.card ≤ X.card → Z.card ≤ Y.card →
              ∃ P1 P2 P3 : Finset V, CompleteTripartiteOn R B P1 P2 P3 ∧
                ((P1.card = 10 ∧ P2.card = 10 ∧ P3.card = 3) ∨
                 (P1.card = 9 ∧ P2.card = 7 ∧ P3.card = 4) ∨
                 (P1.card = 8 ∧ P2.card = 7 ∧ P3.card = 4)) := by
            intro X Y Z ht hX hY hZ hsum hYX hZY
            by_cases hZ3 : Z.card = 3
            · exact ⟨X, Y, Z, ht, Or.inl ⟨by omega, by omega, hZ3⟩⟩
            · by_cases hX9 : 9 ≤ X.card
              · obtain ⟨X', hX's, hX'c⟩ := exists_subset_card_eq hX9
                obtain ⟨Y', hY's, hY'c⟩ := exists_subset_card_eq (by omega : 7 ≤ Y.card)
                obtain ⟨Z', hZ's, hZ'c⟩ := exists_subset_card_eq (by omega : 4 ≤ Z.card)
                exact ⟨X', Y', Z', ht.shrink hX's hY's hZ's, Or.inr (Or.inl ⟨hX'c, hY'c, hZ'c⟩)⟩
              · obtain ⟨X', hX's, hX'c⟩ := exists_subset_card_eq (by omega : 8 ≤ X.card)
                obtain ⟨Y', hY's, hY'c⟩ := exists_subset_card_eq (by omega : 7 ≤ Y.card)
                obtain ⟨Z', hZ's, hZ'c⟩ := exists_subset_card_eq (by omega : 4 ≤ Z.card)
                exact ⟨X', Y', Z', ht.shrink hX's hY's hZ's, Or.inr (Or.inr ⟨hX'c, hY'c, hZ'c⟩)⟩
          have hs3 : A1.card + A2.card + A3.card = 23 := by
            rw [sum_insert (by simp [h12, h13]), sum_insert (by simp [h23]), sum_singleton] at hsum23
            omega
          have h1 := hle10 A1 hA1; have h2 := hle10 A2 hA2; have h3 := hle10 A3 hA3
          right
          by_cases h12c : A2.card ≤ A1.card
          · by_cases h23c : A3.card ≤ A2.card
            · exact hfin A1 A2 A3 (htrip A1 A2 A3 hA1 hA2 hA3 h12 h13 h23) h1 h2 h3 hs3 h12c h23c
            · by_cases h13c : A3.card ≤ A1.card
              · exact hfin A1 A3 A2 (htrip A1 A3 A2 hA1 hA3 hA2 h13 h12 h23.symm) h1 h3 h2 (by omega) h13c (by omega)
              · exact hfin A3 A1 A2 (htrip A3 A1 A2 hA3 hA1 hA2 h13.symm h23.symm h12) h3 h1 h2 (by omega) (by omega) h12c
          · by_cases h13c : A3.card ≤ A1.card
            · exact hfin A2 A1 A3 (htrip A2 A1 A3 hA2 hA1 hA3 h12.symm h23 h13) h2 h1 h3 (by omega) (by omega) h13c
            · by_cases h23c : A3.card ≤ A2.card
              · exact hfin A2 A3 A1 (htrip A2 A3 A1 hA2 hA3 hA1 h23 h12.symm h13.symm) h2 h3 h1 (by omega) h23c (by omega)
              · exact hfin A3 A2 A1 (htrip A3 A2 A1 hA3 hA2 hA1 h23.symm h13.symm h12.symm) h3 h2 h1 (by omega) (by omega) (by omega)

end VertexCentre

end
end C1
