module

public import CycleProofs.C12HostT874Blue

@[expose] public section

/-!
# Section 10.2, 10.4, and 10.5 Intro for `T(8, 7, 4)`: Five-Port, `K_8`, Five-Ear, and Core Containment

Formalizes:
1. Degree-deletion monotonicity and subset-contribution utilities (`IsDegDeletion.*`).
2. Section 10.2 Five-Port Elimination (`t874_no_five_port`) via `five_port_singleton_structure`,
   `cert_t874_port_elims`, and the crossing subgraph `R_cross` fed to `bip6_c12_of_comp_le5`.
3. Reusable three-path crossing cycle builder (`three_paths_crossing_cycle`) and Section 10.5
   five-ear elimination (`t874_no_five_ear`).
4. Section 10.4 + 10.4.1 degree-5 deletion remainder (`t874_deg5_rem_le7`) and eight-clique
   elimination (`t874_no_k8`) using `cliqueChainPartition_*`, `port_component_classification`,
   and the 1-line blue finish `ctx.contra_of_del4_le16`.
5. Section 10.5 core containment in every longest cycle (`t874_core_in_longest_cycle`) and
   core order / red-edge bounds (`t874_core_card_bounds`, `t874_core_edge_bound`).
-/

namespace C1

open Finset SimpleGraph
open T874ShortCtx (withBags)

noncomputable section
open scoped Classical

variable {V : Type*}

/-! ## Section 1: Degree-Deletion and Graph-Component Utilities -/

section DegDelHelpers

/-- Monotonicity of `IsDegDeletion` in the graph argument: if `R ≤ G`, any degree-`≤ d`
    deletion order for `G` is also a degree-`≤ d` deletion order for `R`. -/
lemma IsDegDeletion.mono_graph [DecidableEq V] {R G : SimpleGraph V}
    {S Q : Finset V} {d : ℕ} (hRG : R ≤ G) (hdel : IsDegDeletion G S Q d) :
    IsDegDeletion R S Q d := by
  obtain ⟨hQS, ord, hnd, hmem, hdeg⟩ := hdel
  refine ⟨hQS, ord, hnd, hmem, fun i => ?_⟩
  exact (card_le_card fun v hv => mem_filter.mpr ⟨(mem_filter.mp hv).1, hRG (mem_filter.mp hv).2⟩).trans (hdeg i)

/-- Restricting a degree-`≤ d` deletion `IsDegDeletion G S Q d` to `Q ∪ Z` (`Z ⊆ S \ Q`) bounds
    the edges inside `Z` plus crossings between `Q` and `Z` by `d * Z.card`. -/
lemma IsDegDeletion.subset_contrib_le [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S Q Z : Finset V} {d : ℕ} (hdel : IsDegDeletion G S Q d) (hZ : Z ⊆ S \ Q) :
    edgeCountIn G Z + crossEdges G Q Z ≤ d * Z.card := by
  have hdisj : Disjoint Q Z := Finset.disjoint_left.mpr fun x hxQ hxZ => (mem_sdiff.mp (hZ hxZ)).2 hxQ
  have hQZsub : Q ∪ Z ⊆ S := union_subset hdel.1 (hZ.trans sdiff_subset)
  have hres := hdel.restrict hQZsub
  have hinter : (Q ∪ Z) ∩ Q = Q := by
    ext x; simp only [mem_inter, mem_union]; exact ⟨fun h => h.2, fun h => ⟨Or.inl h, h⟩⟩
  rw [hinter] at hres
  have hle := hres.edgeCountIn_le
  rw [edgeCountIn_union_disjoint G hdisj, card_union_of_disjoint hdisj, Nat.add_sub_cancel_left] at hle
  omega

/-- Every vertex outside `Q` has at most `d` neighbors inside `Q` under `IsDegDeletion G S Q d`. -/
lemma IsDegDeletion.degIn_le_of_not_mem [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S Q : Finset V} {d : ℕ} (hdel : IsDegDeletion G S Q d) {v : V} (hvS : v ∈ S) (hvQ : v ∉ Q) :
    degIn G Q v ≤ d := by
  have hsub := hdel.subset_contrib_le (Z := {v}) (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨hvS, hvQ⟩))
  have hcr : crossEdges G Q {v} = degIn G Q v := by
    rw [crossEdges_comm, crossEdges_eq_sum_degIn, sum_singleton]
  rw [hcr, card_singleton, mul_one] at hsub
  omega

/-- An empty degree-`≤ 4` deletion remainder on a tripartite block `H` (`12 ≤ H.card`) bounds
    actual red edges by `4 * H.card - 12`. -/
lemma empty_deg4_tripartite_edge_le [DecidableEq V] {R G : SimpleGraph V}
    [DecidableRel R.Adj] [DecidableRel G.Adj]
    {A1 A2 A3 H : Finset V}
    (h12 : Disjoint A1 A2) (h13 : Disjoint A1 A3) (h23 : Disjoint A2 A3)
    (hHsub : H ⊆ A1 ∪ A2 ∪ A3) (hH6 : 6 ≤ H.card)
    (hno1 : ∀ u ∈ A1, ∀ v ∈ A1, ¬ R.Adj u v)
    (hno2 : ∀ u ∈ A2, ∀ v ∈ A2, ¬ R.Adj u v)
    (hno3 : ∀ u ∈ A3, ∀ v ∈ A3, ¬ R.Adj u v)
    (hRG : R ≤ G) (hdel : IsDegDeletion G H ∅ 4) :
    edgeCountIn R H ≤ 4 * H.card - 12 := by
  obtain ⟨_, ord, hnd, hmem, hdeg⟩ := hdel
  have hto : ord.toFinset = H := by
    ext x; simp only [List.mem_toFinset, hmem, sdiff_empty]
  have hlen : ord.length = H.card := by
    rw [← List.toFinset_card_of_nodup hnd, hto]
  let F : Finset V := (ord.take 6).toFinset
  have hFsub : F ⊆ H := fun x hx => hto ▸ List.mem_toFinset.mpr (List.mem_of_mem_take (List.mem_toFinset.mp hx))
  have hFcard : F.card = 6 := by
    rw [List.toFinset_card_of_nodup (hnd.sublist (List.take_sublist 6 ord)),
      List.length_take, Nat.min_eq_left (by omega)]
  have hdelF : IsDegDeletion G H F 4 := by
    refine ⟨hFsub, ord.drop 6, hnd.sublist (List.drop_sublist 6 ord), ?_, ?_⟩
    · intro x
      rw [mem_sdiff, ← hto, List.mem_toFinset]
      constructor
      · intro hx
        have hxord := List.mem_of_mem_drop hx
        refine ⟨hxord, fun hxF => ?_⟩
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hxF)
        obtain ⟨j, hj, hEq⟩ := List.getElem_of_mem hx
        rw [List.getElem_take] at hEq
        rw [List.getElem_drop] at hEq
        have hlt1 : i < ord.length := by rw [List.length_take] at hi; omega
        have hlt2 : 6 + j < ord.length := by rw [List.length_drop] at hj; omega
        have hinj := List.nodup_iff_injective_getElem.mp hnd (a₁ := ⟨i, hlt1⟩) (a₂ := ⟨6 + j, hlt2⟩) hEq.symm
        have : i = 6 + j := congrArg Fin.val hinj
        rw [List.length_take] at hi; omega
      · rintro ⟨hxord, hxNF⟩
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hxord
        by_cases hk6 : k < 6
        · exfalso; apply hxNF
          rw [List.mem_toFinset]
          have hmem' : ord[k] = (ord.take 6)[k]'(by rw [List.length_take]; omega) := by rw [List.getElem_take]
          rw [hmem']; exact List.getElem_mem _
        · have hmem' : ord[k] = (ord.drop 6)[k - 6]'(by rw [List.length_drop]; omega) := by
            rw [List.getElem_drop]; congr 1; omega
          rw [hmem']; exact List.getElem_mem _
    · intro i
      have hi : i.val < (ord.drop 6).length := i.isLt
      have hld : (ord.drop 6).length = ord.length - 6 := List.length_drop
      have hi' : 6 + i.val < ord.length := by omega
      have hget : (ord.drop 6)[i] = ord[6 + i.val]'hi' := List.getElem_drop
      have hset : F ∪ ((ord.drop 6).take i.val).toFinset = ∅ ∪ (ord.take (6 + i.val)).toFinset := by
        rw [empty_union]
        dsimp only [F]
        rw [← List.toFinset_append]
        congr 1
        rw [← List.take_add]
      rw [hget, hset]
      exact hdeg ⟨6 + i.val, hi'⟩
  have hdelR := hdelF.mono_graph hRG
  have hle := hdelR.edgeCountIn_le
  have hFtri := tripartite_edgeCountIn_le_sq_div_three h12 h13 h23 (hFsub.trans hHsub) hno1 hno2 hno3
  rw [hFcard] at hle hFtri
  omega

/-- Extract a vertex-disjoint simple path inside a connected component `J` between any two
    vertices `x, y ∈ J`. -/
lemma exists_simplePath_in_comp [DecidableEq V] {G : SimpleGraph V} {T J : Finset V}
    (hJ : J ∈ componentsIn G T) {x y : V} (hx : x ∈ J) (hy : y ∈ J) :
    ∃ L : List V, IsSimplePath G L ∧ (∀ v ∈ L, v ∈ J) ∧
      ∃ hne : L ≠ [], L.head hne = x ∧ L.getLast hne = y :=
  componentsIn_connected hJ x hx y hy

/-- Given a connected nonempty subset `J ⊆ S \ W` with no `G`-edges leaving `J` into `(S \ W) \ J`,
    `J` is literally a member of `componentsIn G (S \ W)`. -/
lemma mem_componentsIn_of_isolated [DecidableEq V] {G : SimpleGraph V} {T J : Finset V}
    (hJsub : J ⊆ T) (hJne : J.Nonempty) (hJconn : IsConnectedOn G J)
    (hnoOut : ∀ x ∈ J, ∀ y ∈ T, G.Adj x y → y ∈ J) :
    J ∈ componentsIn G T := by
  obtain ⟨u, huJ⟩ := hJne
  have hEq : compIn G T u = J := by
    ext v
    simp only [compIn, mem_filter]
    constructor
    · rintro ⟨hvT, L, hsp, hLsub, hne, hhd, hlast⟩
      have hAll : ∀ i : ℕ, (hi : i < L.length) → L[i]'hi ∈ J := by
        intro i
        induction i with
        | zero =>
          intro hi; rw [← List.head_eq_getElem hne, hhd]; exact huJ
        | succ k ih =>
          intro hi
          have hprev := ih (by omega)
          have hadj := List.isChain_iff_getElem.mp hsp.2 k (by omega)
          exact hnoOut _ hprev _ (hLsub _ (List.getElem_mem hi)) hadj
      rw [← hlast, List.getLast_eq_getElem hne]
      exact hAll (L.length - 1) (by have := List.length_pos_iff.mpr hne; omega)
    · intro hvJ
      refine ⟨hJsub hvJ, ?_⟩
      obtain ⟨L, hsp, hLsub, hne, hhd, hlast⟩ := hJconn u huJ v hvJ
      exact ⟨L, hsp, fun w hw => hJsub (hLsub w hw), hne, hhd, hlast⟩
  rw [← hEq]
  exact mem_image.mpr ⟨u, hJsub huJ, rfl⟩

/-- In a 2-connected graph `H`, a proper nonempty subset `J ⊂ H` cannot attach to `H \ J`
    only through a single vertex `u ∈ J` unless `J = {u}`. -/
lemma card_eq_one_of_single_attachment [DecidableEq V] {G : SimpleGraph V} {H J : Finset V}
    (h2c : IsTwoConnectedOn G H) (hJH : J ⊆ H) {u : V} (huJ : u ∈ J)
    (hother : ∃ z ∈ H, z ∉ J)
    (honly : ∀ v ∈ J, ∀ w ∈ H \ J, G.Adj v w → v = u) :
    J = {u} := by
  by_contra hne
  have hsub : {u} ⊆ J := singleton_subset_iff.mpr huJ
  obtain ⟨v0, hv0J, hv0ne⟩ : ∃ v0 ∈ J, v0 ≠ u := by
    have hgt : 1 < J.card := by
      have hcard : 1 ≤ J.card := by simpa using card_le_card hsub
      by_contra hle
      exact hne (eq_of_subset_of_card_le hsub (by rw [card_singleton]; omega)).symm
    obtain ⟨v0, hv0⟩ := card_pos.mp (by rw [card_erase_of_mem huJ]; omega : 0 < (J.erase u).card)
    exact ⟨v0, (mem_erase.mp hv0).2, (mem_erase.mp hv0).1⟩
  obtain ⟨z, hzH, hzNJ⟩ := hother
  have hzu : z ≠ u := fun h => hzNJ (h ▸ huJ)
  obtain ⟨L, hLsp, hLmem, hLne, hLhd, hLlast⟩ :=
    h2c.2 u (hJH huJ) v0 (mem_erase.mpr ⟨hv0ne, hJH hv0J⟩) z (mem_erase.mpr ⟨hzu, hzH⟩)
  -- Walk from `v0 ∈ J` to `z ∉ J` inside `H.erase u` must cross from `J` to `H \ J`.
  have hex_cross : ∃ i : ℕ, ∃ hi : i + 1 < L.length, L[i]'(by omega) ∈ J ∧ L[i + 1]'hi ∉ J := by
    by_contra hall; push Not at hall
    have hAll : ∀ i : ℕ, (hi : i < L.length) → L[i]'hi ∈ J := by
      intro i
      induction i with
      | zero => intro hi; rw [← List.head_eq_getElem hLne, hLhd]; exact hv0J
      | succ k ih => intro hi; exact hall k hi (ih (by omega))
    have hzJ : z ∈ J := by
      rw [← hLlast, List.getLast_eq_getElem hLne]
      exact hAll (L.length - 1) (by have := List.length_pos_iff.mpr hLne; omega)
    exact hzNJ hzJ
  obtain ⟨i, hi, hiJ, hi1NJ⟩ := hex_cross
  have hiH : L[i]'(by omega) ∈ H.erase u := hLmem _ (List.getElem_mem _)
  have hi1H : L[i + 1]'hi ∈ H.erase u := hLmem _ (List.getElem_mem _)
  have hadj := List.isChain_iff_getElem.mp hLsp.2 i hi
  have heq := honly _ hiJ _ (mem_sdiff.mpr ⟨(mem_erase.mp hi1H).2, hi1NJ⟩) hadj
  exact (mem_erase.mp hiH).1 heq

end DegDelHelpers

/-! ## Section 2: Section 10.2 Five-Port Elimination (`t874_no_five_port`) -/

section FivePort

/-- Bipartite crossing subgraph of `R` between disjoint `X` and `Y`. -/
private def rCrossGraph (R : SimpleGraph V) (X Y : Finset V) : SimpleGraph V where
  Adj u v := R.Adj u v ∧ ((u ∈ X ∧ v ∈ Y) ∨ (u ∈ Y ∧ v ∈ X))
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm.imp (fun ⟨a, b⟩ => ⟨b, a⟩) (fun ⟨a, b⟩ => ⟨b, a⟩)⟩⟩
  loopless := ⟨fun _ h => R.loopless.irrefl _ h.1⟩

/-- Helper for `portWeightSum` when `u0 = 0`: any `a0 ≤ 8, a1 ≤ 7 - u1, a2 ≤ 4 - u2` with
    `a0 + a1 + a2 = k` satisfies the greedy bound `≤ portWeightSum k 0 u1 u2`. -/
private lemma port_weight_sum_u0_zero {k u1 u2 a0 a1 a2 : ℕ}
    (hu : u1 + u2 = 5) (hu2 : u2 ≤ 4)
    (ha0 : a0 ≤ 8) (ha1 : a1 ≤ 7 - u1) (ha2 : a2 ≤ 4 - u2) (hsum : a0 + a1 + a2 = k) :
    a0 * 5 + a1 * max 2 (5 - u1) + a2 * max 2 (5 - u2) ≤ portWeightSum k 0 u1 u2 := by
  have hu1_lo : 1 ≤ u1 := by omega
  have hu1_hi : u1 ≤ 5 := by omega
  interval_cases u1
  · have : u2 = 4 := by omega
    subst this; unfold portWeightSum takeWeighted3; norm_num; omega
  · have : u2 = 3 := by omega
    subst this; unfold portWeightSum takeWeighted3; norm_num; omega
  · have : u2 = 2 := by omega
    subst this; unfold portWeightSum takeWeighted3; norm_num; omega
  · have : u2 = 1 := by omega
    subst this; unfold portWeightSum takeWeighted3; norm_num; omega
  · have : u2 = 0 := by omega
    subst this; unfold portWeightSum takeWeighted3; norm_num; omega

/-- Helper: given a partition `P ⊔ Q = T` (`|P| ≥ 6, |Q| ≥ 6, |P| + |Q| = 14`) of `V19 \ U`
    where `P` is a single residual part (`A1 \ U` or `A2 \ U`), if there exists `D ⊆ T` such that
    `(P \ D).card = 6`, `(Q \ D).card = 6`, and every crossing `rCrossGraph`-component in
    `(P \ D) ∪ (Q \ D)` has cardinality `≤ 5`, then `False`! -/
private lemma contra_of_five_port_trim [DecidableEq V]
    {R B G : SimpleGraph V} [DecidableRel R.Adj] [DecidableRel B.Adj] [DecidableRel G.Adj]
    {A1 A2 A3 H : Finset V} {Small : V → Finset V}
    (ctx : T874ShortCtx R B G A1 A2 A3 H Small)
    {P Q X Y : Finset V}
    (hPQ_cross : ∀ x ∈ P, ∀ y ∈ Q, R.Adj x y ∨ B.Adj x y)
    (hXsub : X ⊆ P) (hYsub : Y ⊆ Q) (hdisj : Disjoint P Q)
    (hX6 : X.card = 6) (hY6 : Y.card = 6)
    (hcomp : ∀ K ∈ componentsIn (rCrossGraph R X Y) (X ∪ Y),
      (K ∩ X).Nonempty → (K ∩ Y).Nonempty → K.card ≤ 5) :
    False := by
  refine ctx.hnoB12 (bip6_c12_of_comp_le5 (hdisj.mono hXsub hYsub) hX6 hY6 ?_ hcomp)
  intro x hx y hy hnB
  exact ⟨(hPQ_cross x (hXsub hx) y (hYsub hy)).resolve_right hnB, Or.inl ⟨hx, hy⟩⟩

/-- Helper: given `P', Q'` with `Disjoint P' Q'`, `6 ≤ P'.card`, `6 ≤ Q'.card`,
    `P'.card + Q'.card ≥ 13` (so at least one spare deletion remains), if every `R`-component of
    `rCrossGraph R P' Q'` in `P' ∪ Q'` is contained in EITHER a set of size `≤ 5` OR
    `insert r (Small r)` for some `r ∈ H` (with at most ONE `r ∈ H` having `(Small r).card = 5`),
    then we can trim `P', Q'` down to `X ⊆ P'`, `Y ⊆ Q'` of sizes `6, 6` with all crossing
    `rCrossGraph`-components of size `≤ 5`! -/
private lemma trim_singleton_bags_to_6x6 [DecidableEq V]
    {R B G : SimpleGraph V} [DecidableRel R.Adj] [DecidableRel B.Adj] [DecidableRel G.Adj]
    {A1 A2 A3 H : Finset V} {Small : V → Finset V}
    (ctx : T874ShortCtx R B G A1 A2 A3 H Small)
    (hH13 : 13 ≤ H.card)
    {P' Q' : Finset V} (hdisj : Disjoint P' Q')
    (hP6 : 6 ≤ P'.card) (hQ6 : 6 ≤ Q'.card) (hPQ13 : 13 ≤ P'.card + Q'.card)
    (hcov_bag : ∀ K ∈ componentsIn (rCrossGraph R P' Q') (P' ∪ Q'),
      K.card ≤ 5 ∨ ∃ r ∈ H, K ⊆ insert r (Small r)) :
    ∃ X ⊆ P', ∃ Y ⊆ Q', X.card = 6 ∧ Y.card = 6 ∧
      ∀ K ∈ componentsIn (rCrossGraph R X Y) (X ∪ Y),
        (K ∩ X).Nonempty → (K ∩ Y).Nonempty → K.card ≤ 5 := by
  -- Notice every `K ⊆ insert r (Small r)` has size `≤ 6`, and at most ONE `r ∈ H` has `|Small r| = 5`!
  have huniq_big : ∀ r1 ∈ H, ∀ r2 ∈ H, 5 ≤ (Small r1).card → 5 ≤ (Small r2).card → r1 = r2 := by
    intro r1 hr1 r2 hr2 h51 h52
    by_contra hne
    have hsum := ctx.bag_verts_sum
    have hle : (Small r1).card + (Small r2).card ≤ ∑ r ∈ H, (Small r).card := by
      have hpair : ({r1, r2} : Finset V) ⊆ H := insert_subset hr1 (singleton_subset_iff.mpr hr2)
      calc (Small r1).card + (Small r2).card
          = ∑ r ∈ ({r1, r2} : Finset V), (Small r).card := by rw [sum_pair hne]
        _ ≤ ∑ r ∈ H, (Small r).card := sum_le_sum_of_subset hpair
    omega
  -- Helper: any `rCrossGraph R X Y`-component inside `X ∪ Y` (`X ⊆ P', Y ⊆ Q'`) is contained in
  -- an `rCrossGraph R P' Q'`-component inside `P' ∪ Q'`.
  have hcomp_sub : ∀ X ⊆ P', ∀ Y ⊆ Q', ∀ K ∈ componentsIn (rCrossGraph R X Y) (X ∪ Y),
      ∃ K0 ∈ componentsIn (rCrossGraph R P' Q') (P' ∪ Q'), K ⊆ K0 := by
    intro X hXP Y hYQ K hK
    obtain ⟨u, huK⟩ := componentsIn_nonempty hK
    have huXY : u ∈ X ∪ Y := componentsIn_subset hK huK
    have huPQ : u ∈ P' ∪ Q' := union_subset_union hXP hYQ huXY
    refine ⟨compIn (rCrossGraph R P' Q') (P' ∪ Q') u, mem_image.mpr ⟨u, huPQ, rfl⟩, fun v hvK => ?_⟩
    obtain ⟨L, hsp, hLsub, hne, hhd, hlast⟩ := componentsIn_connected hK u huK v hvK
    refine mem_filter.mpr ⟨union_subset_union hXP hYQ (componentsIn_subset hK hvK),
      L, ⟨hsp.1, ?_⟩, fun w hw => union_subset_union hXP hYQ (componentsIn_subset hK (hLsub w hw)),
      hne, hhd, hlast⟩
    refine List.isChain_iff_getElem.mpr fun i hi => ?_
    have hadj := List.isChain_iff_getElem.mp hsp.2 i hi
    exact ⟨hadj.1, hadj.2.imp (fun ⟨a, b⟩ => ⟨hXP a, hYQ b⟩) (fun ⟨a, b⟩ => ⟨hYQ a, hXP b⟩)⟩
  -- Check if there is a crossing `K0` of size `≥ 6`:
  by_cases hbig : ∃ K0 ∈ componentsIn (rCrossGraph R P' Q') (P' ∪ Q'),
      6 ≤ K0.card ∧ (K0 ∩ P').Nonempty ∧ (K0 ∩ Q').Nonempty
  · obtain ⟨K0, hK0, hK0_6, ⟨p0, hp0⟩, ⟨q0, hq0⟩⟩ := hbig
    obtain ⟨hp0K0, hp0P⟩ := mem_inter.mp hp0
    obtain ⟨hq0K0, hq0Q⟩ := mem_inter.mp hq0
    obtain ⟨r0, hr0H, hK0sub⟩ := (hcov_bag K0 hK0).resolve_left (by omega)
    have hr0_5 : (Small r0).card = 5 := by
      have hle := card_le_card hK0sub
      have hcard := card_insert_le r0 (Small r0)
      have hcap := ctx.hSmall_card r0 hr0H
      omega
    have hK0_le6 : K0.card ≤ 6 := (card_le_card hK0sub).trans ((card_insert_le _ _).trans (by omega))
    -- Every OTHER `K1 ∈ componentsIn` has `K1.card ≤ 5`!
    have hother_le5 : ∀ K1 ∈ componentsIn (rCrossGraph R P' Q') (P' ∪ Q'), K1 ≠ K0 → K1.card ≤ 5 := by
      intro K1 hK1 hne
      rcases hcov_bag K1 hK1 with h5 | ⟨r1, hr1H, hK1sub⟩
      · exact h5
      · by_cases hr15 : (Small r1).card = 5
        · have heq := huniq_big r1 hr1H r0 hr0H (by omega) (by omega)
          rw [heq] at hK1sub
          -- `K1` and `K0` are disjoint subsets of `insert r0 (Small r0)` (size 6), and `K0.card = 6`!
          have hD : Disjoint K1 K0 := componentsIn_pairwiseDisjoint (rCrossGraph R P' Q') (P' ∪ Q') hK1 hK0 hne
          have hU := card_le_card (union_subset hK1sub hK0sub)
          rw [card_union_of_disjoint hD] at hU
          have h1 := card_pos.mpr (componentsIn_nonempty hK1)
          have hcard := card_insert_le r0 (Small r0)
          omega
        · have hcap := ctx.hSmall_card r1 hr1H
          have hle := card_le_card hK1sub
          have hcard := card_insert_le r1 (Small r1)
          omega
    -- Pick a spare vertex to drop from `K0` on whichever side has `≥ 7` vertices!
    by_cases hP7 : 7 ≤ P'.card
    · obtain ⟨X, hXsub, hX6⟩ := exists_subset_card_eq (show 6 ≤ (P'.erase p0).card by rw [card_erase_of_mem hp0P]; omega)
      obtain ⟨Y, hYsub, hY6⟩ := exists_subset_card_eq hQ6
      refine ⟨X, hXsub.trans (erase_subset _ _), Y, hYsub, hX6, hY6, fun K hK _ _ => ?_⟩
      obtain ⟨K1, hK1, hKK1⟩ := hcomp_sub X (hXsub.trans (erase_subset _ _)) Y hYsub K hK
      by_cases heq : K1 = K0
      · subst heq
        have hp0NK : p0 ∉ K := fun hp0K => by
          rcases mem_union.mp (componentsIn_subset hK hp0K) with hX' | hY'
          · exact (mem_erase.mp (hXsub hX')).1 rfl
          · exact Finset.disjoint_left.mp hdisj hp0P (hYsub hY')
        have hsubE : K ⊆ K1.erase p0 := fun z hz => mem_erase.mpr ⟨fun h => hp0NK (h ▸ hz), hKK1 hz⟩
        have hle := card_le_card hsubE
        rw [card_erase_of_mem hp0K0] at hle; omega
      · exact (card_le_card hKK1).trans (hother_le5 K1 hK1 heq)
    · have hQ7 : 7 ≤ Q'.card := by omega
      obtain ⟨X, hXsub, hX6⟩ := exists_subset_card_eq hP6
      obtain ⟨Y, hYsub, hY6⟩ := exists_subset_card_eq (show 6 ≤ (Q'.erase q0).card by rw [card_erase_of_mem hq0Q]; omega)
      refine ⟨X, hXsub, Y, hYsub.trans (erase_subset _ _), hX6, hY6, fun K hK _ _ => ?_⟩
      obtain ⟨K1, hK1, hKK1⟩ := hcomp_sub X hXsub Y (hYsub.trans (erase_subset _ _)) K hK
      by_cases heq : K1 = K0
      · subst heq
        have hq0NK : q0 ∉ K := fun hq0K => by
          rcases mem_union.mp (componentsIn_subset hK hq0K) with hX' | hY'
          · exact Finset.disjoint_left.mp hdisj (hXsub hX') hq0Q
          · exact (mem_erase.mp (hYsub hY')).1 rfl
        have hsubE : K ⊆ K1.erase q0 := fun z hz => mem_erase.mpr ⟨fun h => hq0NK (h ▸ hz), hKK1 hz⟩
        have hle := card_le_card hsubE
        rw [card_erase_of_mem hq0K0] at hle; omega
      · exact (card_le_card hKK1).trans (hother_le5 K1 hK1 heq)
  · obtain ⟨X, hXsub, hX6⟩ := exists_subset_card_eq hP6
    obtain ⟨Y, hYsub, hY6⟩ := exists_subset_card_eq hQ6
    refine ⟨X, hXsub, Y, hYsub, hX6, hY6, fun K hK hKX hKY => ?_⟩
    obtain ⟨K0, hK0, hKK0⟩ := hcomp_sub X hXsub Y hYsub K hK
    have hK0P : (K0 ∩ P').Nonempty := hKX.mono (inter_subset_inter hKK0 hXsub)
    have hK0Q : (K0 ∩ Q').Nonempty := hKY.mono (inter_subset_inter hKK0 hYsub)
    by_contra hgt
    exact hbig ⟨K0, hK0, by have := card_le_card hKK0; omega, hK0P, hK0Q⟩

/-- Helper: red-edge port-weight bound (`hwt`) and `H \ U` edge decomposition for Section 10.2. -/
private lemma five_port_red_weight_bound [DecidableEq V]
    {R B G : SimpleGraph V} [DecidableRel R.Adj] [DecidableRel B.Adj] [DecidableRel G.Adj]
    {A1 A2 A3 H U : Finset V} {Small : V → Finset V}
    (ctx : T874ShortCtx R B G A1 A2 A3 H Small)
    (hUH : U ⊆ H) (hU5 : U.card = 5)
    (hJstruct : ∀ J ∈ componentsIn G (H \ U), J.card = 1 ∨ J.card = 2 ∨
      (3 ≤ J.card ∧ ∃ ctr ∈ J, ∃ w0 ∈ U,
        (∀ u ∈ J.erase ctr, G.Adj ctr u) ∧
        (∀ u ∈ J.erase ctr, ∀ v ∈ J.erase ctr, ¬ G.Adj u v) ∧
        (∀ u ∈ J.erase ctr, ∀ w ∈ U, G.Adj u w ↔ w = w0)))
    (hN2 : 2 ≤ ((componentsIn G (H \ U)).filter (fun J => 2 ≤ J.card)).card →
      ∃ a ∈ U, ∃ b ∈ U, a ≠ b ∧
        (∀ J ∈ (componentsIn G (H \ U)).filter (fun J => 2 ≤ J.card),
          ∀ v ∈ J, ∀ w ∈ U, G.Adj v w → w = a ∨ w = b) ∧
        edgeCountIn G H + ∑ J ∈ (componentsIn G (H \ U)).filter (fun J => 2 ≤ J.card),
          (if J.card = 2 then 5 else 3 * J.card) ≤ 5 * H.card - 15) :
    let u0 := (U ∩ A1).card
    let u1 := (U ∩ A2).card
    let u2 := (U ∩ A3).card
    edgeCountIn R H ≤ edgeCountIn R U + 1 +
      ((H \ U) ∩ A1).card * max 2 (5 - u0) +
      ((H \ U) ∩ A2).card * max 2 (5 - u1) +
      ((H \ U) ∩ A3).card * max 2 (5 - u2) := by
  let Comps := componentsIn G (H \ U)
  let Nontriv := Comps.filter (fun J => 2 ≤ J.card)
  let u0 := (U ∩ A1).card
  let u1 := (U ∩ A2).card
  let u2 := (U ∩ A3).card
  have hu_sum : u0 + u1 + u2 = 5 := by
    have hsum := tripartite_inter_sum ctx.hT.1 ctx.hT.2.1 ctx.hT.2.2.1 (hUH.trans ctx.hHsub)
    rw [hU5] at hsum; exact hsum
  -- Vertex weight function on `H \ U`.
  let wt : V → ℕ := fun v =>
    if v ∈ A1 then max 2 (5 - u0) else if v ∈ A2 then max 2 (5 - u1) else max 2 (5 - u2)
  have hwt_ge2 : ∀ v, 2 ≤ wt v := fun v => by dsimp only [wt]; split_ifs <;> omega
  have hdeg_le_wt : ∀ v ∈ H \ U, degIn R U v ≤ wt v := by
    intro v hv
    have hv19 := ctx.hHsub (mem_sdiff.mp hv).1
    have hle : ∀ (A : Finset V), v ∈ A → (∀ a ∈ A, ∀ b ∈ A, ¬ R.Adj a b) →
        degIn R U v ≤ 5 - (U ∩ A).card := by
      intro A hvA hnoA
      have hsub : U.filter (R.Adj v) ⊆ U \ (U ∩ A) := fun w hw => by
        obtain ⟨hwU, hadj⟩ := mem_filter.mp hw
        exact mem_sdiff.mpr ⟨hwU, fun h => hnoA v hvA w (mem_inter.mp h).2 hadj⟩
      have hc := card_le_card hsub
      rw [card_sdiff_of_subset inter_subset_left, hU5] at hc
      exact hc
    rcases mem_union.mp hv19 with h12 | h3
    · rcases mem_union.mp h12 with h1 | h2
      · have := hle A1 h1 ctx.hnoR1; dsimp only [wt, u0]; rw [ite_eq_left h1]; omega
      · have hnot1 : v ∉ A1 := fun h => Finset.disjoint_left.mp ctx.hT.1 h h2
        have := hle A2 h2 ctx.hnoR2; dsimp only [wt, u1]; rw [ite_eq_right hnot1, ite_eq_left h2]; omega
    · have hnot1 : v ∉ A1 := fun h => Finset.disjoint_left.mp ctx.hT.2.1 h h3
      have hnot2 : v ∉ A2 := fun h => Finset.disjoint_left.mp ctx.hT.2.2.1 h h3
      have := hle A3 h3 ctx.hnoR3; dsimp only [wt, u2]; rw [ite_eq_right hnot1, ite_eq_right hnot2]; omega
  -- Sum of `wt` over `H \ U` equals the tripartite weighted formula.
  have hwt_sum : ∑ v ∈ H \ U, wt v =
      ((H \ U) ∩ A1).card * max 2 (5 - u0) +
      ((H \ U) ∩ A2).card * max 2 (5 - u1) +
      ((H \ U) ∩ A3).card * max 2 (5 - u2) := by
    let S1 := (H \ U) ∩ A1
    let S2 := (H \ U) ∩ A2
    let S3 := (H \ U) ∩ A3
    have hd12 : Disjoint S1 S2 := ctx.hT.1.mono inter_subset_right inter_subset_right
    have hd13 : Disjoint S1 S3 := ctx.hT.2.1.mono inter_subset_right inter_subset_right
    have hd23 : Disjoint S2 S3 := ctx.hT.2.2.1.mono inter_subset_right inter_subset_right
    have hEq : H \ U = (S1 ∪ S2) ∪ S3 := by
      ext v; simp only [S1, S2, S3, mem_union, mem_inter]
      constructor
      · intro hv
        rcases mem_union.mp (ctx.hHsub (mem_sdiff.mp hv).1) with h12 | h3
        · rcases mem_union.mp h12 with h1 | h2
          · exact Or.inl (Or.inl ⟨hv, h1⟩)
          · exact Or.inl (Or.inr ⟨hv, h2⟩)
        · exact Or.inr ⟨hv, h3⟩
      · rintro ((⟨hv, _⟩ | ⟨hv, _⟩) | ⟨hv, _⟩) <;> exact hv
    conv_lhs => rw [hEq]
    rw [sum_union (disjoint_union_left.mpr ⟨hd13, hd23⟩), sum_union hd12]
    have hs1 : ∑ v ∈ S1, wt v = S1.card * max 2 (5 - u0) := by
      calc ∑ v ∈ S1, wt v = ∑ _v ∈ S1, max 2 (5 - u0) := sum_congr rfl fun v hv => by
            dsimp only [wt]; rw [ite_eq_left (mem_inter.mp hv).2]
        _ = S1.card * max 2 (5 - u0) := by rw [sum_const, smul_eq_mul]
    have hs2 : ∑ v ∈ S2, wt v = S2.card * max 2 (5 - u1) := by
      calc ∑ v ∈ S2, wt v = ∑ _v ∈ S2, max 2 (5 - u1) := sum_congr rfl fun v hv => by
            have h2 := (mem_inter.mp hv).2
            have hn1 : v ∉ A1 := fun h => Finset.disjoint_left.mp ctx.hT.1 h h2
            dsimp only [wt]; rw [ite_eq_right hn1, ite_eq_left h2]
        _ = S2.card * max 2 (5 - u1) := by rw [sum_const, smul_eq_mul]
    have hs3 : ∑ v ∈ S3, wt v = S3.card * max 2 (5 - u2) := by
      calc ∑ v ∈ S3, wt v = ∑ _v ∈ S3, max 2 (5 - u2) := sum_congr rfl fun v hv => by
            have h3 := (mem_inter.mp hv).2
            have hn1 : v ∉ A1 := fun h => Finset.disjoint_left.mp ctx.hT.2.1 h h3
            have hn2 : v ∉ A2 := fun h => Finset.disjoint_left.mp ctx.hT.2.2.1 h h3
            dsimp only [wt]; rw [ite_eq_right hn1, ite_eq_right hn2]
        _ = S3.card * max 2 (5 - u2) := by rw [sum_const, smul_eq_mul]
    rw [hs1, hs2, hs3]
  -- Decomposition of `edgeCountIn R H` across `U` and `Comps`.
  have hE_decomp : edgeCountIn R H =
      edgeCountIn R U + ∑ J ∈ Comps, (edgeCountIn R J + crossEdges R U J) := by
    have hEqH : H = U ∪ (H \ U) := (union_sdiff_of_subset hUH).symm
    have hdisjU : Disjoint U (H \ U) := disjoint_sdiff
    have h1 : edgeCountIn R H = edgeCountIn R U + edgeCountIn R (H \ U) + crossEdges R U (H \ U) := by
      conv_lhs => rw [hEqH]
      exact edgeCountIn_union_disjoint R hdisjU
    have h2 : edgeCountIn R (H \ U) = ∑ J ∈ Comps, edgeCountIn R J := by
      have h2m : 2 * edgeCountIn R (H \ U) = ∑ J ∈ Comps, 2 * edgeCountIn R J := by
        rw [two_mul_edgeCountIn_eq_sum_degIn]
        rw [show (∑ u ∈ H \ U, degIn R (H \ U) u) = ∑ u ∈ Comps.biUnion id, degIn R (H \ U) u by
          rw [componentsIn_biUnion]]
        rw [sum_biUnion (componentsIn_pairwiseDisjoint G (H \ U))]
        refine sum_congr rfl fun J hJ => ?_
        dsimp only [id]
        rw [two_mul_edgeCountIn_eq_sum_degIn]
        refine sum_congr rfl fun v hv => ?_
        unfold degIn; congr 1; ext w; simp only [mem_filter]
        exact ⟨fun ⟨hw, hadj⟩ => ⟨componentsIn_no_edge_out hJ hv hw (ctx.hRG hadj), hadj⟩,
          fun ⟨hwJ, hadj⟩ => ⟨componentsIn_subset hJ hwJ, hadj⟩⟩
      rw [← mul_sum] at h2m; omega
    have h3 : crossEdges R U (H \ U) = ∑ J ∈ Comps, crossEdges R U J := by
      rw [crossEdges_comm, crossEdges_eq_sum_degIn]
      rw [show (∑ u ∈ H \ U, degIn R U u) = ∑ u ∈ Comps.biUnion id, degIn R U u by
        rw [componentsIn_biUnion]]
      rw [sum_biUnion (componentsIn_pairwiseDisjoint G (H \ U))]
      refine sum_congr rfl fun J _ => ?_
      dsimp only [id]
      rw [crossEdges_comm, crossEdges_eq_sum_degIn]
    rw [h1, h2, h3, sum_add_distrib]; omega
  -- Per-component red-edge upper bounds.
  have hcomp_card1 : ∀ J ∈ Comps, J.card = 1 → edgeCountIn R J + crossEdges R U J ≤ ∑ v ∈ J, wt v := by
    intro J hJ hJ1
    obtain ⟨v, rfl⟩ := card_eq_one.mp hJ1
    have hv : v ∈ H \ U := componentsIn_subset hJ (mem_singleton_self v)
    have he0 : edgeCountIn R ({v} : Finset V) = 0 := by
      have h2 := two_mul_edgeCountIn_eq_sum_degIn R ({v} : Finset V)
      rw [sum_singleton] at h2
      have hd0 : degIn R ({v} : Finset V) v = 0 := by
        unfold degIn; rw [card_eq_zero, filter_eq_empty_iff]
        intro w hw; rw [mem_singleton.mp hw]; exact R.loopless.irrefl v
      omega
    have hcr : crossEdges R U {v} = degIn R U v := by
      rw [crossEdges_comm, crossEdges_eq_sum_degIn, sum_singleton]
    rw [he0, hcr, sum_singleton, zero_add]; exact hdeg_le_wt v hv
  have hcomp_star : ∀ J ∈ Comps, 3 ≤ J.card →
      edgeCountIn R J + crossEdges R U J ≤ ∑ v ∈ J, wt v := by
    intro J hJ hJ3
    rcases hJstruct J hJ with h1 | h2 | ⟨_, ctr, hctrJ, w0, hw0U, hstar_adj, hstar_ind, hstar_port⟩
    · omega
    · omega
    · -- Internal edges of `J` are all incident to `ctr`, so `edgeCountIn R J ≤ J.card - 1`.
      have hEJ : edgeCountIn R J ≤ (J.erase ctr).card := by
        have hsp := edgeCountIn_erase R hctrJ
        have h0 : edgeCountIn R (J.erase ctr) = 0 := by
          rw [edgeCountIn_eq_zero_iff]
          intro a ha b hb hadj; exact hstar_ind a ha b hb (ctx.hRG hadj)
        have hd : degIn R J ctr ≤ (J.erase ctr).card := by
          unfold degIn
          refine card_le_card fun y hy => ?_
          obtain ⟨hyJ, hadj⟩ := mem_filter.mp hy
          exact mem_erase.mpr ⟨hadj.ne.symm, hyJ⟩
        omega
      have hcrJ : crossEdges R U J = degIn R U ctr + ∑ u ∈ J.erase ctr, degIn R U u := by
        rw [crossEdges_comm, crossEdges_eq_sum_degIn, ← add_sum_erase _ _ hctrJ]
      have hleaf_deg : ∀ u ∈ J.erase ctr, degIn R U u ≤ 1 := fun u hu => by
        have hsub : U.filter (R.Adj u) ⊆ {w0} := fun w hw => by
          obtain ⟨hwU, hadj⟩ := mem_filter.mp hw
          exact mem_singleton.mpr ((hstar_port u hu w hwU).mp (ctx.hRG hadj))
        exact (card_le_card hsub).trans (by simp)
      have hsum_leaf : ∑ u ∈ J.erase ctr, degIn R U u ≤ (J.erase ctr).card := by
        calc ∑ u ∈ J.erase ctr, degIn R U u
            ≤ ∑ _u ∈ J.erase ctr, 1 := sum_le_sum hleaf_deg
          _ = (J.erase ctr).card := by simp
      have hctr_wt : degIn R U ctr ≤ wt ctr := hdeg_le_wt ctr (componentsIn_subset hJ hctrJ)
      have hsum_wt : ∑ v ∈ J, wt v = wt ctr + ∑ u ∈ J.erase ctr, wt u := (add_sum_erase _ _ hctrJ).symm
      have hleaf_wt : 2 * (J.erase ctr).card ≤ ∑ u ∈ J.erase ctr, wt u := by
        calc 2 * (J.erase ctr).card = ∑ _u ∈ J.erase ctr, 2 := by rw [sum_const, smul_eq_mul]; ring
          _ ≤ ∑ u ∈ J.erase ctr, wt u := sum_le_sum fun u _ => hwt_ge2 u
      omega
  have hcomp_card2_base : ∀ J ∈ Comps, J.card = 2 →
      edgeCountIn R J + crossEdges R U J ≤ 1 + ∑ v ∈ J, wt v := by
    intro J hJ hJ2
    obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp hJ2
    have hE1 : edgeCountIn R ({a, b} : Finset V) ≤ 1 := by
      have hsp := edgeCountIn_erase R (mem_insert_self a {b})
      have her : ({a, b} : Finset V).erase a = {b} := by
        ext z; simp only [mem_erase, mem_insert, mem_singleton]
        exact ⟨fun ⟨hne, h⟩ => h.resolve_left hne, fun h => ⟨h ▸ hab.symm, Or.inr h⟩⟩
      have h0 : edgeCountIn R ({b} : Finset V) = 0 := by
        rw [edgeCountIn_eq_zero_iff]; intro x hx y hy hadj
        rw [mem_singleton.mp hx, mem_singleton.mp hy] at hadj; exact R.loopless.irrefl _ hadj
      have hd : degIn R ({a, b} : Finset V) a ≤ 1 := by
        have hsub : ({a, b} : Finset V).filter (R.Adj a) ⊆ {b} := fun z hz => by
          obtain ⟨hzab, hadj⟩ := mem_filter.mp hz
          rcases mem_insert.mp hzab with rfl | hzb
          · exact (R.loopless.irrefl _ hadj).elim
          · exact hzb
        exact (card_le_card hsub).trans (by simp)
      rw [her, h0] at hsp; omega
    have hcr : crossEdges R U ({a, b} : Finset V) = degIn R U a + degIn R U b := by
      rw [crossEdges_comm, crossEdges_eq_sum_degIn, sum_pair hab]
    rw [hcr, sum_pair hab]
    have ha := hdeg_le_wt a (componentsIn_subset hJ (mem_insert_self a {b}))
    have hb := hdeg_le_wt b (componentsIn_subset hJ (mem_insert_of_mem (mem_singleton_self b)))
    omega
  -- Prove the port-weight bound `hwt` required by `cert_t874_port_elims`.
  have hsum_all : ∑ J ∈ Comps, ∑ v ∈ J, wt v = ∑ v ∈ H \ U, wt v := by
    change ∑ J ∈ Comps, ∑ v ∈ id J, wt v = ∑ v ∈ H \ U, wt v
    rw [← sum_biUnion (componentsIn_pairwiseDisjoint G (H \ U)), componentsIn_biUnion]
  suffices hS : ∑ J ∈ Comps, (edgeCountIn R J + crossEdges R U J) ≤ 1 + ∑ J ∈ Comps, ∑ v ∈ J, wt v by
    dsimp only [u0, u1, u2] at hwt_sum ⊢; omega
  by_cases hNge2 : 2 ≤ Nontriv.card
  · -- Multiple nontrivial components: EVERY `J ∈ Comps` satisfies `≤ ∑ v ∈ J, wt v` with ZERO `+ 1`!
    obtain ⟨pa, hpaU, pb, hpbU, hpab, hports2, _⟩ := hN2 hNge2
    have hzero : ∑ J ∈ Comps, (edgeCountIn R J + crossEdges R U J) ≤ ∑ J ∈ Comps, ∑ v ∈ J, wt v := by
      refine sum_le_sum fun J hJ => ?_
      rcases hJstruct J hJ with h1 | h2 | h3
      · exact hcomp_card1 J hJ h1
      · have hJN : J ∈ Nontriv := mem_filter.mpr ⟨hJ, by omega⟩
        obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp h2
        have ha_deg : degIn R U a ≤ 2 := by
          have hsub : U.filter (R.Adj a) ⊆ {pa, pb} := fun w hw => by
            obtain ⟨hwU, hadj⟩ := mem_filter.mp hw
            rcases hports2 _ hJN a (mem_insert_self a {b}) w hwU (ctx.hRG hadj) with rfl | rfl
            · exact mem_insert_self _ _
            · exact mem_insert_of_mem (mem_singleton_self _)
          exact (card_le_card hsub).trans card_le_two
        have hb_deg : degIn R U b ≤ 2 := by
          have hsub : U.filter (R.Adj b) ⊆ {pa, pb} := fun w hw => by
            obtain ⟨hwU, hadj⟩ := mem_filter.mp hw
            rcases hports2 _ hJN b (mem_insert_of_mem (mem_singleton_self b)) w hwU (ctx.hRG hadj) with rfl | rfl
            · exact mem_insert_self _ _
            · exact mem_insert_of_mem (mem_singleton_self _)
          exact (card_le_card hsub).trans card_le_two
        have hcr : crossEdges R U ({a, b} : Finset V) = degIn R U a + degIn R U b := by
          rw [crossEdges_comm, crossEdges_eq_sum_degIn, sum_pair hab]
        rw [hcr, sum_pair hab]
        by_cases hRab : R.Adj a b
        · -- `a` and `b` lie in different parts; check if `pa, pb` are in the same part or different parts!
          have hE1 : edgeCountIn R ({a, b} : Finset V) = 1 := by
            have hsp := edgeCountIn_erase R (mem_insert_self a {b})
            have her : ({a, b} : Finset V).erase a = {b} := by
              ext z; simp only [mem_erase, mem_insert, mem_singleton]
              exact ⟨fun ⟨hne, h⟩ => h.resolve_left hne, fun h => ⟨h ▸ hab.symm, Or.inr h⟩⟩
            have h0 : edgeCountIn R ({b} : Finset V) = 0 := by
              rw [edgeCountIn_eq_zero_iff]; intro x hx y hy hadj
              rw [mem_singleton.mp hx, mem_singleton.mp hy] at hadj; exact R.loopless.irrefl _ hadj
            have hd : degIn R ({a, b} : Finset V) a = 1 := by
              have hEq : ({a, b} : Finset V).filter (R.Adj a) = {b} := by
                ext z; simp only [mem_filter, mem_insert, mem_singleton]
                constructor
                · rintro ⟨rfl | rfl, hadj⟩; exact (R.loopless.irrefl _ hadj).elim; rfl
                · rintro rfl; exact ⟨Or.inr rfl, hRab⟩
              unfold degIn; rw [hEq, card_singleton]
            rw [her, h0, hd] at hsp; omega
          -- Either `degIn R U a + degIn R U b ≤ 3` (since `a, b` hit a part of `pa` or `pb`),
          -- or `pa, pb` share a part `A_k` (giving `u_k ≥ 2`, so `wt a + wt b ≥ 5`).
          have hwt_ab : 5 ≤ wt a + wt b ∨ degIn R U a + degIn R U b ≤ 3 := by
            have hdeg1_if : ∀ v ∈ ({a, b} : Finset V), ∀ p ∈ ({pa, pb} : Finset V), ¬ R.Adj v p →
                degIn R U v ≤ 1 := by
              intro v hv p hp hnp
              have hsub : U.filter (R.Adj v) ⊆ ({pa, pb} : Finset V).erase p := fun w hw => by
                obtain ⟨hwU, hadj⟩ := mem_filter.mp hw
                have hw2 : w ∈ ({pa, pb} : Finset V) := by
                  rcases hports2 _ hJN v hv w hwU (ctx.hRG hadj) with rfl | rfl
                  · exact mem_insert_self _ _
                  · exact mem_insert_of_mem (mem_singleton_self _)
                exact mem_erase.mpr ⟨fun h => hnp (h ▸ hadj), hw2⟩
              have hc := card_le_card hsub
              rw [card_erase_of_mem hp, card_pair hpab] at hc; exact hc
            have hparts_le : ∀ (A : Finset V), (∀ x ∈ A, ∀ y ∈ A, ¬ R.Adj x y) →
                pa ∈ A → pb ∈ A → 2 ≤ (U ∩ A).card := fun A _ h1 h2 => by
              have hsub : ({pa, pb} : Finset V) ⊆ U ∩ A :=
                insert_subset (mem_inter.mpr ⟨hpaU, h1⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hpbU, h2⟩))
              have := card_le_card hsub; rw [card_pair hpab] at this; exact this
            have ha19 := ctx.hHsub (mem_sdiff.mp (componentsIn_subset hJ (mem_insert_self a {b}))).1
            have hb19 := ctx.hHsub (mem_sdiff.mp (componentsIn_subset hJ (mem_insert_of_mem (mem_singleton_self b)))).1
            have hpa19 := ctx.hHsub (hUH hpaU)
            have hpb19 := ctx.hHsub (hUH hpbU)
            have hnot_same : ∀ A : Finset V, (∀ x ∈ A, ∀ y ∈ A, ¬ R.Adj x y) → ¬ (a ∈ A ∧ b ∈ A) :=
              fun A hno ⟨h1, h2⟩ => hno a h1 b h2 hRab
            -- Case split on parts of `pa, pb` vs `a, b`!
            rcases mem_union.mp hpa19 with hpa12 | hpa3
            · rcases mem_union.mp hpa12 with hpa1 | hpa2
              · rcases mem_union.mp hpb19 with hpb12 | hpb3
                · rcases mem_union.mp hpb12 with hpb1 | hpb2
                  · -- `pa, pb ∈ A1` → `u0 ≥ 2`. If `a ∈ A1` or `b ∈ A1` then deg ≤ 1; else `a, b` in `A2, A3` → `wt a + wt b = max 2 (5-u1) + max 2 (5-u2) ≥ (5-u1)+(5-u2) = 5+u0 ≥ 7`!
                    by_cases ha1 : a ∈ A1
                    · exact Or.inr (by have := hdeg1_if a (mem_insert_self _ _) pa (mem_insert_self _ _) (ctx.hnoR1 _ ha1 _ hpa1); omega)
                    · by_cases hb1 : b ∈ A1
                      · exact Or.inr (by have := hdeg1_if b (mem_insert_of_mem (mem_singleton_self _)) pa (mem_insert_self _ _) (ctx.hnoR1 _ hb1 _ hpa1); omega)
                      · left
                        have hu0_2 : 2 ≤ u0 := hparts_le A1 ctx.hnoR1 hpa1 hpb1
                        have ha23 : a ∈ A2 ∨ a ∈ A3 := by
                          rcases mem_union.mp ha19 with h | h; exact Or.inl ((mem_union.mp h).resolve_left ha1); exact Or.inr h
                        have hb23 : b ∈ A2 ∨ b ∈ A3 := by
                          rcases mem_union.mp hb19 with h | h; exact Or.inl ((mem_union.mp h).resolve_left hb1); exact Or.inr h
                        rcases ha23 with ha2 | ha3 <;> rcases hb23 with hb2 | hb3
                        · exact (hnot_same A2 ctx.hnoR2 ⟨ha2, hb2⟩).elim
                        · have hbn2 : b ∉ A2 := fun h => Finset.disjoint_left.mp ctx.hT.2.2.1 h hb3
                          dsimp only [wt]; rw [ite_eq_right ha1, ite_eq_left ha2, ite_eq_right hb1, ite_eq_right hbn2]; omega
                        · have han2 : a ∉ A2 := fun h => Finset.disjoint_left.mp ctx.hT.2.2.1 h ha3
                          dsimp only [wt]; rw [ite_eq_right ha1, ite_eq_right han2, ite_eq_right hb1, ite_eq_left hb2]; omega
                        · exact (hnot_same A3 ctx.hnoR3 ⟨ha3, hb3⟩).elim
                  · -- `pa ∈ A1, pb ∈ A2`: one of `a, b` lies in `A1 ∪ A2` (since not both in `A3`).
                    right
                    by_cases ha1 : a ∈ A1
                    · have := hdeg1_if a (mem_insert_self _ _) pa (mem_insert_self _ _) (ctx.hnoR1 _ ha1 _ hpa1); omega
                    · by_cases ha2 : a ∈ A2
                      · have := hdeg1_if a (mem_insert_self _ _) pb (mem_insert_of_mem (mem_singleton_self _)) (ctx.hnoR2 _ ha2 _ hpb2); omega
                      · have ha3 : a ∈ A3 := by rcases mem_union.mp ha19 with h | h; rcases mem_union.mp h with h1 | h2; exact (ha1 h1).elim; exact (ha2 h2).elim; exact h
                        have hb3 : b ∉ A3 := fun h => hnot_same A3 ctx.hnoR3 ⟨ha3, h⟩
                        rcases (mem_union.mp hb19).resolve_right hb3 |> mem_union.mp with hb1 | hb2
                        · have := hdeg1_if b (mem_insert_of_mem (mem_singleton_self _)) pa (mem_insert_self _ _) (ctx.hnoR1 _ hb1 _ hpa1); omega
                        · have := hdeg1_if b (mem_insert_of_mem (mem_singleton_self _)) pb (mem_insert_of_mem (mem_singleton_self _)) (ctx.hnoR2 _ hb2 _ hpb2); omega
                · -- `pa ∈ A1, pb ∈ A3`: one of `a, b` lies in `A1 ∪ A3`.
                  right
                  by_cases ha1 : a ∈ A1
                  · have := hdeg1_if a (mem_insert_self _ _) pa (mem_insert_self _ _) (ctx.hnoR1 _ ha1 _ hpa1); omega
                  · by_cases ha3 : a ∈ A3
                    · have := hdeg1_if a (mem_insert_self _ _) pb (mem_insert_of_mem (mem_singleton_self _)) (ctx.hnoR3 _ ha3 _ hpb3); omega
                    · have ha2 : a ∈ A2 := ((mem_union.mp ha19).resolve_right ha3 |> mem_union.mp).resolve_left ha1
                      have hb2 : b ∉ A2 := fun h => hnot_same A2 ctx.hnoR2 ⟨ha2, h⟩
                      rcases mem_union.mp hb19 with hb12 | hb3
                      · have hb1 : b ∈ A1 := (mem_union.mp hb12).resolve_right hb2
                        have := hdeg1_if b (mem_insert_of_mem (mem_singleton_self _)) pa (mem_insert_self _ _) (ctx.hnoR1 _ hb1 _ hpa1); omega
                      · have := hdeg1_if b (mem_insert_of_mem (mem_singleton_self _)) pb (mem_insert_of_mem (mem_singleton_self _)) (ctx.hnoR3 _ hb3 _ hpb3); omega
              · rcases mem_union.mp hpb19 with hpb12 | hpb3
                · rcases mem_union.mp hpb12 with hpb1 | hpb2
                  · -- `pa ∈ A2, pb ∈ A1`
                    right
                    by_cases ha2 : a ∈ A2
                    · have := hdeg1_if a (mem_insert_self _ _) pa (mem_insert_self _ _) (ctx.hnoR2 _ ha2 _ hpa2); omega
                    · by_cases ha1 : a ∈ A1
                      · have := hdeg1_if a (mem_insert_self _ _) pb (mem_insert_of_mem (mem_singleton_self _)) (ctx.hnoR1 _ ha1 _ hpb1); omega
                      · have ha3 : a ∈ A3 := by rcases mem_union.mp ha19 with h | h; rcases mem_union.mp h with h1 | h2; exact (ha1 h1).elim; exact (ha2 h2).elim; exact h
                        have hb3 : b ∉ A3 := fun h => hnot_same A3 ctx.hnoR3 ⟨ha3, h⟩
                        rcases (mem_union.mp hb19).resolve_right hb3 |> mem_union.mp with hb1 | hb2
                        · have := hdeg1_if b (mem_insert_of_mem (mem_singleton_self _)) pb (mem_insert_of_mem (mem_singleton_self _)) (ctx.hnoR1 _ hb1 _ hpb1); omega
                        · have := hdeg1_if b (mem_insert_of_mem (mem_singleton_self _)) pa (mem_insert_self _ _) (ctx.hnoR2 _ hb2 _ hpa2); omega
                  · -- `pa, pb ∈ A2` → `u1 ≥ 2`
                    by_cases ha2 : a ∈ A2
                    · exact Or.inr (by have := hdeg1_if a (mem_insert_self _ _) pa (mem_insert_self _ _) (ctx.hnoR2 _ ha2 _ hpa2); omega)
                    · by_cases hb2 : b ∈ A2
                      · exact Or.inr (by have := hdeg1_if b (mem_insert_of_mem (mem_singleton_self _)) pa (mem_insert_self _ _) (ctx.hnoR2 _ hb2 _ hpa2); omega)
                      · left
                        have hu1_2 : 2 ≤ u1 := hparts_le A2 ctx.hnoR2 hpa2 hpb2
                        have ha13 : a ∈ A1 ∨ a ∈ A3 := by
                          rcases mem_union.mp ha19 with h | h; exact Or.inl ((mem_union.mp h).resolve_right ha2); exact Or.inr h
                        have hb13 : b ∈ A1 ∨ b ∈ A3 := by
                          rcases mem_union.mp hb19 with h | h; exact Or.inl ((mem_union.mp h).resolve_right hb2); exact Or.inr h
                        rcases ha13 with ha1 | ha3 <;> rcases hb13 with hb1 | hb3
                        · exact (hnot_same A1 ctx.hnoR1 ⟨ha1, hb1⟩).elim
                        · have hbn1 : b ∉ A1 := fun h => Finset.disjoint_left.mp ctx.hT.2.1 h hb3
                          dsimp only [wt]; rw [ite_eq_left ha1, ite_eq_right hbn1, ite_eq_right hb2]; omega
                        · have han1 : a ∉ A1 := fun h => Finset.disjoint_left.mp ctx.hT.2.1 h ha3
                          dsimp only [wt]; rw [ite_eq_right han1, ite_eq_right ha2, ite_eq_left hb1]; omega
                        · exact (hnot_same A3 ctx.hnoR3 ⟨ha3, hb3⟩).elim
                · -- `pa ∈ A2, pb ∈ A3`
                  right
                  by_cases ha2 : a ∈ A2
                  · have := hdeg1_if a (mem_insert_self _ _) pa (mem_insert_self _ _) (ctx.hnoR2 _ ha2 _ hpa2); omega
                  · by_cases ha3 : a ∈ A3
                    · have := hdeg1_if a (mem_insert_self _ _) pb (mem_insert_of_mem (mem_singleton_self _)) (ctx.hnoR3 _ ha3 _ hpb3); omega
                    · have ha1 : a ∈ A1 := ((mem_union.mp ha19).resolve_right ha3 |> mem_union.mp).resolve_right ha2
                      have hb1 : b ∉ A1 := fun h => hnot_same A1 ctx.hnoR1 ⟨ha1, h⟩
                      rcases mem_union.mp hb19 with hb12 | hb3
                      · have hb2 : b ∈ A2 := (mem_union.mp hb12).resolve_left hb1
                        have := hdeg1_if b (mem_insert_of_mem (mem_singleton_self _)) pa (mem_insert_self _ _) (ctx.hnoR2 _ hb2 _ hpa2); omega
                      · have := hdeg1_if b (mem_insert_of_mem (mem_singleton_self _)) pb (mem_insert_of_mem (mem_singleton_self _)) (ctx.hnoR3 _ hb3 _ hpb3); omega
            · rcases mem_union.mp hpb19 with hpb12 | hpb3
              · rcases mem_union.mp hpb12 with hpb1 | hpb2
                · -- `pa ∈ A3, pb ∈ A1`
                  right
                  by_cases ha3 : a ∈ A3
                  · have := hdeg1_if a (mem_insert_self _ _) pa (mem_insert_self _ _) (ctx.hnoR3 _ ha3 _ hpa3); omega
                  · by_cases ha1 : a ∈ A1
                    · have := hdeg1_if a (mem_insert_self _ _) pb (mem_insert_of_mem (mem_singleton_self _)) (ctx.hnoR1 _ ha1 _ hpb1); omega
                    · have ha2 : a ∈ A2 := ((mem_union.mp ha19).resolve_right ha3 |> mem_union.mp).resolve_left ha1
                      have hb2 : b ∉ A2 := fun h => hnot_same A2 ctx.hnoR2 ⟨ha2, h⟩
                      rcases mem_union.mp hb19 with hb12 | hb3
                      · have hb1 : b ∈ A1 := (mem_union.mp hb12).resolve_right hb2
                        have := hdeg1_if b (mem_insert_of_mem (mem_singleton_self _)) pb (mem_insert_of_mem (mem_singleton_self _)) (ctx.hnoR1 _ hb1 _ hpb1); omega
                      · have := hdeg1_if b (mem_insert_of_mem (mem_singleton_self _)) pa (mem_insert_self _ _) (ctx.hnoR3 _ hb3 _ hpa3); omega
                · -- `pa ∈ A3, pb ∈ A2`
                  right
                  by_cases ha3 : a ∈ A3
                  · have := hdeg1_if a (mem_insert_self _ _) pa (mem_insert_self _ _) (ctx.hnoR3 _ ha3 _ hpa3); omega
                  · by_cases ha2 : a ∈ A2
                    · have := hdeg1_if a (mem_insert_self _ _) pb (mem_insert_of_mem (mem_singleton_self _)) (ctx.hnoR2 _ ha2 _ hpb2); omega
                    · have ha1 : a ∈ A1 := ((mem_union.mp ha19).resolve_right ha3 |> mem_union.mp).resolve_right ha2
                      have hb1 : b ∉ A1 := fun h => hnot_same A1 ctx.hnoR1 ⟨ha1, h⟩
                      rcases mem_union.mp hb19 with hb12 | hb3
                      · have hb2 : b ∈ A2 := (mem_union.mp hb12).resolve_left hb1
                        have := hdeg1_if b (mem_insert_of_mem (mem_singleton_self _)) pb (mem_insert_of_mem (mem_singleton_self _)) (ctx.hnoR2 _ hb2 _ hpb2); omega
                      · have := hdeg1_if b (mem_insert_of_mem (mem_singleton_self _)) pa (mem_insert_self _ _) (ctx.hnoR3 _ hb3 _ hpa3); omega
              · -- `pa, pb ∈ A3` → `u2 ≥ 2`
                by_cases ha3 : a ∈ A3
                · exact Or.inr (by have := hdeg1_if a (mem_insert_self _ _) pa (mem_insert_self _ _) (ctx.hnoR3 _ ha3 _ hpa3); omega)
                · by_cases hb3 : b ∈ A3
                  · exact Or.inr (by have := hdeg1_if b (mem_insert_of_mem (mem_singleton_self _)) pa (mem_insert_self _ _) (ctx.hnoR3 _ hb3 _ hpa3); omega)
                  · left
                    have hu2_2 : 2 ≤ u2 := hparts_le A3 ctx.hnoR3 hpa3 hpb3
                    have ha12 := mem_union.mp ((mem_union.mp ha19).resolve_right ha3)
                    have hb12 := mem_union.mp ((mem_union.mp hb19).resolve_right hb3)
                    rcases ha12 with ha1 | ha2 <;> rcases hb12 with hb1 | hb2
                    · exact (hnot_same A1 ctx.hnoR1 ⟨ha1, hb1⟩).elim
                    · have hbn1 : b ∉ A1 := fun h => Finset.disjoint_left.mp ctx.hT.1 h hb2
                      dsimp only [wt]; rw [ite_eq_left ha1, ite_eq_right hbn1, ite_eq_left hb2]; omega
                    · have han1 : a ∉ A1 := fun h => Finset.disjoint_left.mp ctx.hT.1 h ha2
                      dsimp only [wt]; rw [ite_eq_right han1, ite_eq_left ha2, ite_eq_left hb1]; omega
                    · exact (hnot_same A2 ctx.hnoR2 ⟨ha2, hb2⟩).elim
          have hwa := hwt_ge2 a; have hwb := hwt_ge2 b
          rcases hwt_ab with h5 | h3 <;> omega
        · -- `¬ R.Adj a b`, so `edgeCountIn R {a, b} = 0`!
          have hE0 : edgeCountIn R ({a, b} : Finset V) = 0 := by
            rw [edgeCountIn_eq_zero_iff]; intro x hx y hy hadj
            rcases mem_insert.mp hx with rfl | hxb <;> rcases mem_insert.mp hy with rfl | hyb
            · exact R.loopless.irrefl _ hadj
            · rw [mem_singleton.mp hyb] at hadj; exact hRab hadj
            · rw [mem_singleton.mp hxb] at hadj; exact hRab hadj.symm
            · rw [mem_singleton.mp hxb, mem_singleton.mp hyb] at hadj; exact R.loopless.irrefl _ hadj
          have hwa := hwt_ge2 a; have hwb := hwt_ge2 b; omega
      · exact hcomp_star J hJ h3.1
    omega
  · -- `Nontriv.card ≤ 1`: at most one component of size 2 gives `+ 1`!
    by_cases hN0' : Nontriv.card = 0
    · have hle : ∑ J ∈ Comps, (edgeCountIn R J + crossEdges R U J) ≤ ∑ J ∈ Comps, ∑ v ∈ J, wt v := by
        refine sum_le_sum fun J hJ => hcomp_card1 J hJ ?_
        have hlt : J.card < 2 := by
          by_contra hge; push Not at hge
          have hmem : J ∈ Nontriv := mem_filter.mpr ⟨hJ, hge⟩
          have := card_pos.mpr ⟨J, hmem⟩; omega
        have hpos := card_pos.mpr (componentsIn_nonempty hJ); omega
      omega
    · have hN1' : Nontriv.card = 1 := by omega
      obtain ⟨J0, hJ0eq⟩ := card_eq_one.mp hN1'
      have hJ0N : J0 ∈ Nontriv := hJ0eq ▸ mem_singleton_self J0
      have hJ0C : J0 ∈ Comps := (mem_filter.mp hJ0N).1
      have hrest : ∑ J ∈ Comps.erase J0, (edgeCountIn R J + crossEdges R U J) ≤
          ∑ J ∈ Comps.erase J0, ∑ v ∈ J, wt v := by
        refine sum_le_sum fun J hJ => hcomp_card1 J (erase_subset _ _ hJ) ?_
        have hne : J ≠ J0 := (mem_erase.mp hJ).1
        have hlt : J.card < 2 := by
          by_contra hge; push Not at hge
          have hmem : J ∈ Nontriv := mem_filter.mpr ⟨erase_subset _ _ hJ, hge⟩
          rw [hJ0eq, mem_singleton] at hmem; exact hne hmem
        have hpos := card_pos.mpr (componentsIn_nonempty (erase_subset _ _ hJ)); omega
      have hJ0_le : edgeCountIn R J0 + crossEdges R U J0 ≤ 1 + ∑ v ∈ J0, wt v := by
        rcases hJstruct J0 hJ0C with h1 | h2 | h3
        · have := hcomp_card1 J0 hJ0C h1; omega
        · exact hcomp_card2_base J0 hJ0C h2
        · have := hcomp_star J0 hJ0C h3.1; omega
      rw [← add_sum_erase _ _ hJ0C, ← add_sum_erase _ (fun J => ∑ v ∈ J, wt v) hJ0C]
      omega

/-- **Section 10.2 Five-Port Elimination (`t874_no_five_port`):**
    No vertex off a longest cycle (`c = 10` or `11`) of the saturated short block `G` on `H`
    can have 5 neighbors on that cycle. -/
theorem t874_no_five_port [DecidableEq V]
    {R B G : SimpleGraph V} [DecidableRel R.Adj] [DecidableRel B.Adj] [DecidableRel G.Adj]
    {A1 A2 A3 H : Finset V} {Small : V → Finset V}
    (ctx : T874ShortCtx R B G A1 A2 A3 H Small)
    {c : ℕ} {C : Fin c → V} (hc : c = 10 ∨ c = 11)
    (hinj : Function.Injective C) (hCmem : ∀ i, C i ∈ H)
    (hCadj : ∀ i : Fin c, G.Adj (C i) (C ⟨(i.val + 1) % c, Nat.mod_lt _ (by omega)⟩))
    (hmax : ∀ L, c < L → ¬ HasCycleIn G H L)
    {x : V} (hxH : x ∈ H) (hxNC : ∀ i : Fin c, x ≠ C i)
    {Uidx : Finset (Fin c)} (hUcard : Uidx.card = 5)
    (hUadj : ∀ i : Fin c, G.Adj x (C i) ↔ i ∈ Uidx) :
    False := by
  have h5 := five_port_singleton_structure ctx.h2cG hc hinj hCmem hCadj hmax hxH hxNC hUcard hUadj
  set U : Finset V := Uidx.image C
  set Comps := componentsIn G (H \ U)
  set Nontriv := Comps.filter (fun J => 2 ≤ J.card)
  obtain ⟨hUH, hU5, hJstruct, _, _, hN2⟩ := h5
  set u0 := (U ∩ A1).card
  set u1 := (U ∩ A2).card
  set u2 := (U ∩ A3).card
  have hu_sum : u0 + u1 + u2 = 5 := by
    have hsum := tripartite_inter_sum ctx.hT.1 ctx.hT.2.1 ctx.hT.2.2.1 (hUH.trans ctx.hHsub)
    rw [hU5] at hsum; exact hsum
  let wt : V → ℕ := fun v =>
    if v ∈ A1 then max 2 (5 - u0) else if v ∈ A2 then max 2 (5 - u1) else max 2 (5 - u2)
  have hwt_ge2 : ∀ v, 2 ≤ wt v := fun v => by dsimp only [wt]; split_ifs <;> omega
  have hdeg_le_wt : ∀ v ∈ H \ U, degIn R U v ≤ wt v := by
    intro v hv
    have hv19 := ctx.hHsub (mem_sdiff.mp hv).1
    have hle : ∀ (A : Finset V), v ∈ A → (∀ a ∈ A, ∀ b ∈ A, ¬ R.Adj a b) →
        degIn R U v ≤ 5 - (U ∩ A).card := fun A hvA hnoA => by
      have hsub : U.filter (R.Adj v) ⊆ U \ (U ∩ A) := fun w hw =>
        mem_sdiff.mpr ⟨(mem_filter.mp hw).1, fun h => hnoA v hvA w (mem_inter.mp h).2 (mem_filter.mp hw).2⟩
      have hc := card_le_card hsub; rw [card_sdiff_of_subset inter_subset_left, hU5] at hc; exact hc
    rcases mem_union.mp hv19 with h12 | h3
    · rcases mem_union.mp h12 with h1 | h2
      · have := hle A1 h1 ctx.hnoR1; dsimp only [wt, u0]; rw [ite_eq_left h1]; omega
      · have hn1 : v ∉ A1 := fun h => Finset.disjoint_left.mp ctx.hT.1 h h2
        have := hle A2 h2 ctx.hnoR2; dsimp only [wt, u1]; rw [ite_eq_right hn1, ite_eq_left h2]; omega
    · have hn1 : v ∉ A1 := fun h => Finset.disjoint_left.mp ctx.hT.2.1 h h3
      have hn2 : v ∉ A2 := fun h => Finset.disjoint_left.mp ctx.hT.2.2.1 h h3
      have := hle A3 h3 ctx.hnoR3; dsimp only [wt, u2]; rw [ite_eq_right hn1, ite_eq_right hn2]; omega
  have hwt_sum : ∑ v ∈ H \ U, wt v =
      ((H \ U) ∩ A1).card * max 2 (5 - u0) +
      ((H \ U) ∩ A2).card * max 2 (5 - u1) +
      ((H \ U) ∩ A3).card * max 2 (5 - u2) := by
    let S1 := (H \ U) ∩ A1; let S2 := (H \ U) ∩ A2; let S3 := (H \ U) ∩ A3
    have hd12 : Disjoint S1 S2 := ctx.hT.1.mono inter_subset_right inter_subset_right
    have hd13 : Disjoint S1 S3 := ctx.hT.2.1.mono inter_subset_right inter_subset_right
    have hd23 : Disjoint S2 S3 := ctx.hT.2.2.1.mono inter_subset_right inter_subset_right
    have hEq : H \ U = (S1 ∪ S2) ∪ S3 := by
      ext v; simp only [S1, S2, S3, mem_union, mem_inter]
      constructor
      · intro hv; rcases mem_union.mp (ctx.hHsub (mem_sdiff.mp hv).1) with h12 | h3
        · rcases mem_union.mp h12 with h1 | h2; exact Or.inl (Or.inl ⟨hv, h1⟩); exact Or.inl (Or.inr ⟨hv, h2⟩)
        · exact Or.inr ⟨hv, h3⟩
      · rintro ((⟨hv, _⟩ | ⟨hv, _⟩) | ⟨hv, _⟩) <;> exact hv
    conv_lhs => rw [hEq]
    rw [sum_union (disjoint_union_left.mpr ⟨hd13, hd23⟩), sum_union hd12]
    have hs1 : ∑ v ∈ S1, wt v = S1.card * max 2 (5 - u0) := by
      calc ∑ v ∈ S1, wt v = ∑ _v ∈ S1, max 2 (5 - u0) := sum_congr rfl fun v hv => by
            dsimp only [wt]; rw [ite_eq_left (mem_inter.mp hv).2]
        _ = S1.card * max 2 (5 - u0) := by rw [sum_const, smul_eq_mul]
    have hs2 : ∑ v ∈ S2, wt v = S2.card * max 2 (5 - u1) := by
      calc ∑ v ∈ S2, wt v = ∑ _v ∈ S2, max 2 (5 - u1) := sum_congr rfl fun v hv => by
            have h2 := (mem_inter.mp hv).2; have hn1 : v ∉ A1 := fun h => Finset.disjoint_left.mp ctx.hT.1 h h2
            dsimp only [wt]; rw [ite_eq_right hn1, ite_eq_left h2]
        _ = S2.card * max 2 (5 - u1) := by rw [sum_const, smul_eq_mul]
    have hs3 : ∑ v ∈ S3, wt v = S3.card * max 2 (5 - u2) := by
      calc ∑ v ∈ S3, wt v = ∑ _v ∈ S3, max 2 (5 - u2) := sum_congr rfl fun v hv => by
            have h3 := (mem_inter.mp hv).2; have hn1 : v ∉ A1 := fun h => Finset.disjoint_left.mp ctx.hT.2.1 h h3
            have hn2 : v ∉ A2 := fun h => Finset.disjoint_left.mp ctx.hT.2.2.1 h h3
            dsimp only [wt]; rw [ite_eq_right hn1, ite_eq_right hn2]
        _ = S3.card * max 2 (5 - u2) := by rw [sum_const, smul_eq_mul]
    rw [hs1, hs2, hs3]
  have hE_decomp : edgeCountIn R H =
      edgeCountIn R U + ∑ J ∈ Comps, (edgeCountIn R J + crossEdges R U J) := by
    have h1 : edgeCountIn R H = edgeCountIn R U + edgeCountIn R (H \ U) + crossEdges R U (H \ U) := by
      conv_lhs => rw [← union_sdiff_of_subset hUH]
      exact edgeCountIn_union_disjoint R disjoint_sdiff
    have h2 : edgeCountIn R (H \ U) = ∑ J ∈ Comps, edgeCountIn R J := by
      have h2m : 2 * edgeCountIn R (H \ U) = ∑ J ∈ Comps, 2 * edgeCountIn R J := by
        rw [two_mul_edgeCountIn_eq_sum_degIn]
        rw [show (∑ u ∈ H \ U, degIn R (H \ U) u) = ∑ u ∈ Comps.biUnion id, degIn R (H \ U) u by
          rw [componentsIn_biUnion]]
        rw [sum_biUnion (componentsIn_pairwiseDisjoint G (H \ U))]
        refine sum_congr rfl fun J hJ => ?_
        dsimp only [id]; rw [two_mul_edgeCountIn_eq_sum_degIn]
        refine sum_congr rfl fun v hv => ?_
        unfold degIn; congr 1; ext w; simp only [mem_filter]
        exact ⟨fun ⟨hw, hadj⟩ => ⟨componentsIn_no_edge_out hJ hv hw (ctx.hRG hadj), hadj⟩,
          fun ⟨hwJ, hadj⟩ => ⟨componentsIn_subset hJ hwJ, hadj⟩⟩
      rw [← mul_sum] at h2m; omega
    have h3 : crossEdges R U (H \ U) = ∑ J ∈ Comps, crossEdges R U J := by
      rw [crossEdges_comm, crossEdges_eq_sum_degIn]
      rw [show (∑ u ∈ H \ U, degIn R U u) = ∑ u ∈ Comps.biUnion id, degIn R U u by
        rw [componentsIn_biUnion]]
      rw [sum_biUnion (componentsIn_pairwiseDisjoint G (H \ U))]
      refine sum_congr rfl fun J _ => ?_
      dsimp only [id]; rw [crossEdges_comm, crossEdges_eq_sum_degIn]
    rw [h1, h2, h3, sum_add_distrib]; omega
  have hcomp_card1 : ∀ J ∈ Comps, J.card = 1 → edgeCountIn R J + crossEdges R U J ≤ ∑ v ∈ J, wt v := by
    intro J hJ hJ1
    obtain ⟨v, rfl⟩ := card_eq_one.mp hJ1
    have he0 : edgeCountIn R ({v} : Finset V) = 0 := by
      rw [edgeCountIn_eq_zero_iff]; intro a ha b hb hadj
      rw [mem_singleton.mp ha, mem_singleton.mp hb] at hadj; exact R.loopless.irrefl _ hadj
    have hcr : crossEdges R U {v} = degIn R U v := by rw [crossEdges_comm, crossEdges_eq_sum_degIn, sum_singleton]
    rw [he0, hcr, sum_singleton, zero_add]; exact hdeg_le_wt v (componentsIn_subset hJ (mem_singleton_self v))
  have hwt_bound := five_port_red_weight_bound ctx hUH hU5 hJstruct hN2
  -- Invoke the §10.2 five-port elimination certificate!
  have hcert := cert_t874_port_elims ctx.hT.1 ctx.hT.2.1 ctx.hT.2.2.1 ctx.h1 ctx.h2 ctx.h3
    hUH ctx.hHsub hU5 ctx.hHlo ctx.hHhi ctx.hnoR1 ctx.hnoR2 ctx.hnoR3 ctx.hfloor hwt_bound
  obtain ⟨hH13, hM78, hN2_cert, hM8_cert⟩ := hcert
  -- Build the residual cut `T = (A1 ∪ A2 ∪ A3) \ U = P ⊔ Q` with `|P| = M ∈ {7, 8}` and `|Q| = 14 - M ∈ {6, 7}`.
  let T := (A1 ∪ A2 ∪ A3) \ U
  have hT14 : T.card = 14 := by
    rw [card_sdiff_of_subset (hUH.trans ctx.hHsub), ctx.v19_card, hU5]
  have hcard_sdiff_A : ∀ A : Finset V, (A \ U).card = A.card - (U ∩ A).card := fun A => by
    have hEq : A \ U = A \ (U ∩ A) := by
      ext z; simp only [mem_sdiff, mem_inter]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun h => h2 h.1⟩, fun ⟨h1, h2⟩ => ⟨h1, fun h => h2 ⟨h, h1⟩⟩⟩
    rw [hEq, card_sdiff_of_subset inter_subset_right]
  have hA1U : (A1 \ U).card = 8 - u0 := by rw [hcard_sdiff_A, ctx.h1]
  have hA2U : (A2 \ U).card = 7 - u1 := by rw [hcard_sdiff_A, ctx.h2]
  have hA3U : (A3 \ U).card = 4 - u2 := by rw [hcard_sdiff_A, ctx.h3]
  set M := max (8 - u0) (max (7 - u1) (4 - u2))
  let P : Finset V := if 8 - u0 = M then A1 \ U else A2 \ U
  let Q : Finset V := T \ P
  have hPsubT : P ⊆ T := by
    dsimp only [P, T]; split_ifs <;> intro z hz <;>
    · obtain ⟨hA, hNU⟩ := mem_sdiff.mp hz
      refine mem_sdiff.mpr ⟨?_, hNU⟩
      first | exact mem_union_left _ (mem_union_left _ hA) | exact mem_union_left _ (mem_union_right _ hA)
  have hPcard : P.card = M := by
    dsimp only [P]
    split_ifs with h1
    · rw [hA1U, h1]
    · rw [hA2U]; dsimp only [M] at h1 ⊢; rcases hM78 with h7 | h8 <;> omega
  have hQcard : Q.card = 14 - M := by rw [card_sdiff_of_subset hPsubT, hT14, hPcard]
  have hdisjPQ : Disjoint P Q := disjoint_sdiff
  have hPQ_union : P ∪ Q = T := union_sdiff_of_subset hPsubT
  have hPQ_cross : ∀ a ∈ P, ∀ b ∈ Q, R.Adj a b ∨ B.Adj a b := by
    intro a ha b hb
    have hbT := (mem_sdiff.mp hb).1
    have hbNP := (mem_sdiff.mp hb).2
    have hb19 := (mem_sdiff.mp hbT).1
    have hbNU := (mem_sdiff.mp hbT).2
    dsimp only [P] at ha hbNP
    split_ifs at ha hbNP with h1
    · have ha1 := (mem_sdiff.mp ha).1
      have hbN1 : b ∉ A1 := fun h => hbNP (mem_sdiff.mpr ⟨h, hbNU⟩)
      rcases mem_union.mp hb19 with hb12 | hb3
      · exact ctx.hT.2.2.2.1 a ha1 b ((mem_union.mp hb12).resolve_left hbN1)
      · exact ctx.hT.2.2.2.2.1 a ha1 b hb3
    · have ha2 := (mem_sdiff.mp ha).1
      have hbN2 : b ∉ A2 := fun h => hbNP (mem_sdiff.mpr ⟨h, hbNU⟩)
      rcases mem_union.mp hb19 with hb12 | hb3
      · exact (ctx.hT.2.2.2.1 b ((mem_union.mp hb12).resolve_right hbN2) a ha2).imp
          (fun h => h.symm) (fun h => h.symm)
      · exact ctx.hT.2.2.2.2.2 a ha2 b hb3
  -- Crucial structural property of `R`-edges inside `T`:
  -- Every `R`-component inside any `Z ⊆ T` stays inside `Small u` (`u ∈ U`) OR `withBags Small J` (`J ∈ Comps`).
  have hR_edge_same_group : ∀ x1 ∈ T, ∀ x2 ∈ T, R.Adj x1 x2 →
      (∃ u ∈ U, x1 ∈ Small u ∧ x2 ∈ Small u) ∨
      (∃ J ∈ Comps, x1 ∈ withBags Small J ∧ x2 ∈ withBags Small J) := by
    intro x1 hx1 x2 hx2 hadj
    have hx1_19 : x1 ∈ H ∪ H.biUnion Small := ctx.hSmall_cov.symm ▸ (mem_sdiff.mp hx1).1
    have hx2_19 : x2 ∈ H ∪ H.biUnion Small := ctx.hSmall_cov.symm ▸ (mem_sdiff.mp hx2).1
    have hx1NU : x1 ∉ U := (mem_sdiff.mp hx1).2
    have hx2NU : x2 ∉ U := (mem_sdiff.mp hx2).2
    have hroot_mem : ∀ r ∈ H \ U, compIn G (H \ U) r ∈ Comps ∧ r ∈ withBags Small (compIn G (H \ U) r) ∧
        Small r ⊆ withBags Small (compIn G (H \ U) r) := fun r hr =>
      ⟨mem_image.mpr ⟨r, hr, rfl⟩,
       mem_union_left _ (mem_compIn_self hr),
       fun z hz => mem_union_right _ (mem_biUnion.mpr ⟨r, mem_compIn_self hr, hz⟩)⟩
    rcases mem_union.mp hx1_19 with h1H | h1B <;> rcases mem_union.mp hx2_19 with h2H | h2B
    · have h1SU : x1 ∈ H \ U := mem_sdiff.mpr ⟨h1H, hx1NU⟩
      have h2SU : x2 ∈ H \ U := mem_sdiff.mpr ⟨h2H, hx2NU⟩
      have hJ : compIn G (H \ U) x1 ∈ Comps := mem_image.mpr ⟨x1, h1SU, rfl⟩
      have hx2J : x2 ∈ compIn G (H \ U) x1 := componentsIn_no_edge_out hJ (mem_compIn_self h1SU) h2SU (ctx.hRG hadj)
      exact Or.inr ⟨compIn G (H \ U) x1, hJ, mem_union_left _ (mem_compIn_self h1SU), mem_union_left _ hx2J⟩
    · obtain ⟨r2, hr2H, hx2r2⟩ := mem_biUnion.mp h2B
      have hEq : x1 = r2 := by
        by_contra hne; exact ctx.hSmall_noH r2 hr2H x2 hx2r2 x1 (mem_erase.mpr ⟨hne, h1H⟩) hadj.symm
      subst hEq
      obtain ⟨hJ, h1, h2⟩ := hroot_mem x1 (mem_sdiff.mpr ⟨h1H, hx1NU⟩)
      exact Or.inr ⟨_, hJ, h1, h2 hx2r2⟩
    · obtain ⟨r1, hr1H, hx1r1⟩ := mem_biUnion.mp h1B
      have hEq : x2 = r1 := by
        by_contra hne; exact ctx.hSmall_noH r1 hr1H x1 hx1r1 x2 (mem_erase.mpr ⟨hne, h2H⟩) hadj
      subst hEq
      obtain ⟨hJ, h1, h2⟩ := hroot_mem x2 (mem_sdiff.mpr ⟨h2H, hx2NU⟩)
      exact Or.inr ⟨_, hJ, h2 hx1r1, h1⟩
    · obtain ⟨r1, hr1H, hx1r1⟩ := mem_biUnion.mp h1B
      obtain ⟨r2, hr2H, hx2r2⟩ := mem_biUnion.mp h2B
      have hEq : r1 = r2 := by
        by_contra hne; exact ctx.hSmall_noCross r1 hr1H r2 hr2H hne x1 hx1r1 x2 hx2r2 hadj
      subst hEq
      by_cases hr1U : r1 ∈ U
      · exact Or.inl ⟨r1, hr1U, hx1r1, hx2r2⟩
      · obtain ⟨hJ, _, h2⟩ := hroot_mem r1 (mem_sdiff.mpr ⟨hr1H, hr1U⟩)
        exact Or.inr ⟨_, hJ, h2 hx1r1, h2 hx2r2⟩
  -- Helper: any `rCrossGraph R P' Q'`-component inside `P' ∪ Q'` (`P' ⊆ P, Q' ⊆ Q`) where
  -- no `R`-edge crosses between `P'` and `Q'` INSIDE any `H \ U` vertices (i.e., `∀ a ∈ H \ U, ∀ b ∈ H \ U, ¬ (rCrossGraph R P' Q').Adj a b`)
  -- satisfies the `hcov_bag` hypothesis of `trim_singleton_bags_to_6x6`!
  have hcov_bag_of_no_HU_cross : ∀ P' ⊆ P, ∀ Q' ⊆ Q,
      (∀ a ∈ H \ U, ∀ b ∈ H \ U, ¬ (rCrossGraph R P' Q').Adj a b) →
      ∀ K ∈ componentsIn (rCrossGraph R P' Q') (P' ∪ Q'),
        K.card ≤ 5 ∨ ∃ r ∈ H, K ⊆ insert r (Small r) := by
    intro P' hP'P Q' hQ'Q hnoHU K hK
    have hKsubT : K ⊆ T := (componentsIn_subset hK).trans ((union_subset_union hP'P hQ'Q).trans (by rw [hPQ_union]))
    obtain ⟨u0, hu0K⟩ := componentsIn_nonempty hK
    have hstep_same : ∀ x1 ∈ K, ∀ x2 ∈ K, (rCrossGraph R P' Q').Adj x1 x2 →
        (∃ u ∈ U, x1 ∈ Small u ∧ x2 ∈ Small u) ∨
        (∃ r ∈ H, x1 ∈ insert r (Small r) ∧ x2 ∈ insert r (Small r)) := by
      intro x1 hx1 x2 hx2 hadj
      have h1T := hKsubT hx1; have h2T := hKsubT hx2
      have hx1_19 : x1 ∈ H ∪ H.biUnion Small := ctx.hSmall_cov.symm ▸ (mem_sdiff.mp h1T).1
      have hx2_19 : x2 ∈ H ∪ H.biUnion Small := ctx.hSmall_cov.symm ▸ (mem_sdiff.mp h2T).1
      rcases mem_union.mp hx1_19 with h1H | h1B <;> rcases mem_union.mp hx2_19 with h2H | h2B
      · exact (hnoHU x1 (mem_sdiff.mpr ⟨h1H, (mem_sdiff.mp h1T).2⟩)
          x2 (mem_sdiff.mpr ⟨h2H, (mem_sdiff.mp h2T).2⟩) hadj).elim
      · obtain ⟨r2, hr2H, hx2r2⟩ := mem_biUnion.mp h2B
        have hEq : x1 = r2 := by
          by_contra hne; exact ctx.hSmall_noH r2 hr2H x2 hx2r2 x1 (mem_erase.mpr ⟨hne, h1H⟩) hadj.1.symm
        subst hEq; exact Or.inr ⟨x1, hr2H, mem_insert_self _ _, mem_insert_of_mem hx2r2⟩
      · obtain ⟨r1, hr1H, hx1r1⟩ := mem_biUnion.mp h1B
        have hEq : x2 = r1 := by
          by_contra hne; exact ctx.hSmall_noH r1 hr1H x1 hx1r1 x2 (mem_erase.mpr ⟨hne, h2H⟩) hadj.1
        subst hEq; exact Or.inr ⟨x2, hr1H, mem_insert_of_mem hx1r1, mem_insert_self _ _⟩
      · obtain ⟨r1, hr1H, hx1r1⟩ := mem_biUnion.mp h1B
        obtain ⟨r2, hr2H, hx2r2⟩ := mem_biUnion.mp h2B
        have hEq : r1 = r2 := by
          by_contra hne; exact ctx.hSmall_noCross r1 hr1H r2 hr2H hne x1 hx1r1 x2 hx2r2 hadj.1
        subst hEq
        exact Or.inr ⟨r1, hr1H, mem_insert_of_mem hx1r1, mem_insert_of_mem hx2r2⟩
    -- Notice `Small u` (`u ∈ U`) and `insert r (Small r)` (`r ∈ H \ U`) are pairwise disjoint!
    have hdisj_groups : ∀ r1 ∈ H, ∀ r2 ∈ H, r1 ≠ r2 → Disjoint (insert r1 (Small r1)) (insert r2 (Small r2)) := by
      intro r1 hr1 r2 hr2 hne
      rw [Finset.disjoint_left]; intro z hz1 hz2
      rcases mem_insert.mp hz1 with rfl | hz1' <;> rcases mem_insert.mp hz2 with h | hz2'
      · exact hne h
      · exact Finset.disjoint_left.mp (ctx.hSmall_disj r2 hr2) hr1 hz2'
      · exact Finset.disjoint_left.mp (ctx.hSmall_disj r1 hr1) (h ▸ hr2) hz1'
      · exact Finset.disjoint_left.mp (ctx.hSmall_pair hr1 hr2 hne) hz1' hz2'
    -- Every vertex of `T` belongs to a unique `insert r (Small r)` (`r ∈ H`)!
    have huniq_r : ∀ z ∈ T, ∃ r ∈ H, z ∈ insert r (Small r) := fun z hz => by
      rcases mem_union.mp (ctx.hSmall_cov.symm ▸ (mem_sdiff.mp hz).1) with hzH | hzB
      · exact ⟨z, hzH, mem_insert_self _ _⟩
      · obtain ⟨r, hrH, hzr⟩ := mem_biUnion.mp hzB
        exact ⟨r, hrH, mem_insert_of_mem hzr⟩
    obtain ⟨r0, hr0H, hu0r0⟩ := huniq_r u0 (hKsubT hu0K)
    right; refine ⟨r0, hr0H, fun v hvK => ?_⟩
    obtain ⟨L, hsp, hLsub, hne, hhd, hlast⟩ := componentsIn_connected hK u0 hu0K v hvK
    have hAll : ∀ i : ℕ, (hi : i < L.length) → L[i]'hi ∈ insert r0 (Small r0) := by
      intro i
      induction i with
      | zero => intro hi; rw [← List.head_eq_getElem hne, hhd]; exact hu0r0
      | succ k ih =>
        intro hi
        have hprev := ih (by omega)
        have hadj := List.isChain_iff_getElem.mp hsp.2 k (by omega)
        rcases hstep_same _ (hLsub _ (List.getElem_mem _)) _ (hLsub _ (List.getElem_mem hi)) hadj with
          ⟨u, huU, h1, h2⟩ | ⟨r, hrH, h1, h2⟩
        · have heq : u = r0 := by
            by_contra hne'
            exact Finset.disjoint_left.mp (hdisj_groups u (hUH huU) r0 hr0H hne') (mem_insert_of_mem h1) hprev
          subst heq; exact mem_insert_of_mem h2
        · have heq : r = r0 := by
            by_contra hne'
            exact Finset.disjoint_left.mp (hdisj_groups r hrH r0 hr0H hne') h1 hprev
          subst heq; exact h2
    rw [← hlast, List.getLast_eq_getElem hne]
    exact hAll (L.length - 1) (by have := List.length_pos_iff.mpr hne; omega)
  -- Split on `Nontriv.card`!
  by_cases hNge2 : 2 ≤ Nontriv.card
  · -- Subcase A: `2 ≤ Nontriv.card`.
    obtain ⟨_, _, _, _, _, _, hN2_sum⟩ := hN2 hNge2
    change edgeCountIn G H + ∑ J ∈ Nontriv, (if J.card = 2 then 5 else 3 * J.card) ≤ 5 * H.card - 15 at hN2_sum
    have hR_le_G : edgeCountIn R H ≤ edgeCountIn G H := edgeCountIn_mono_graph ctx.hRG H
    have hfloor := ctx.hfloor
    have hsum_le : ∑ J ∈ Nontriv, (if J.card = 2 then 5 else 3 * J.card) ≤ 5 * H.card - 15 - t874Floor H.card := by omega
    have hterm_ge5 : ∀ J ∈ Nontriv, 5 ≤ (if J.card = 2 then 5 else 3 * J.card) := fun J hJ => by
      have h2 := (mem_filter.mp hJ).2; split_ifs <;> omega
    have hge10 : 10 ≤ 5 * H.card - 15 - t874Floor H.card := by
      have h1 : 5 * Nontriv.card ≤ ∑ J ∈ Nontriv, (if J.card = 2 then 5 else 3 * J.card) := by
        calc 5 * Nontriv.card = ∑ _J ∈ Nontriv, 5 := by rw [sum_const, smul_eq_mul]; ring
          _ ≤ ∑ J ∈ Nontriv, (if J.card = 2 then 5 else 3 * J.card) := sum_le_sum hterm_ge5
      omega
    have hJcard_le : ∀ J ∈ Comps, J.card ≤ max 2 ((5 * H.card - 15 - t874Floor H.card - 5) / 3) := by
      intro J hJ
      by_cases hJ2 : J.card ≤ 2
      · omega
      · have hJN : J ∈ Nontriv := mem_filter.mpr ⟨hJ, by omega⟩
        obtain ⟨J', hJ'N, hJ'ne⟩ : ∃ J' ∈ Nontriv, J' ≠ J := by
          obtain ⟨J', hJ'⟩ := card_pos.mp (by rw [card_erase_of_mem hJN]; omega : 0 < (Nontriv.erase J).card)
          exact ⟨J', (mem_erase.mp hJ').2, (mem_erase.mp hJ').1⟩
        have hpair : (if J.card = 2 then 5 else 3 * J.card) + (if J'.card = 2 then 5 else 3 * J'.card) ≤
            ∑ K ∈ Nontriv, (if K.card = 2 then 5 else 3 * K.card) := by
          rw [← sum_pair (f := fun K : Finset V => if K.card = 2 then 5 else 3 * K.card) hJ'ne.symm]
          exact sum_le_sum_of_subset (insert_subset hJN (singleton_subset_iff.mpr hJ'N))
        have h5' := hterm_ge5 J' hJ'N
        have hif : (if J.card = 2 then 5 else 3 * J.card) = 3 * J.card := ite_eq_right (by omega)
        omega
    -- Every `R`-component in `T` lies in `Small u` (`≤ 5`) or `withBags Small J` (`J ∈ Comps`).
    have hcomp_in_group : ∀ X ⊆ P, ∀ Y ⊆ Q, ∀ K ∈ componentsIn (rCrossGraph R X Y) (X ∪ Y),
        K.card ≤ 5 ∨ ∃ J ∈ Comps, K ⊆ withBags Small J := by
      intro X hXP Y hYQ K hK
      have hKsubT : K ⊆ T := (componentsIn_subset hK).trans ((union_subset_union hXP hYQ).trans (by rw [hPQ_union]))
      obtain ⟨u0, hu0K⟩ := componentsIn_nonempty hK
      have hdisj_wb_U : ∀ u ∈ U, ∀ J ∈ Comps, Disjoint (Small u) (withBags Small J) := fun u huU J hJ => by
        rw [Finset.disjoint_left]; intro z hzu hzwb
        rcases mem_union.mp hzwb with hzJ | hzB
        · exact Finset.disjoint_left.mp (ctx.hSmall_disj u (hUH huU)) (mem_sdiff.mp (componentsIn_subset hJ hzJ)).1 hzu
        · obtain ⟨r, hrJ, hzr⟩ := mem_biUnion.mp hzB
          have hne : u ≠ r := fun h => (mem_sdiff.mp (componentsIn_subset hJ hrJ)).2 (h ▸ huU)
          exact Finset.disjoint_left.mp (ctx.hSmall_pair (hUH huU) (mem_sdiff.mp (componentsIn_subset hJ hrJ)).1 hne) hzu hzr
      have hdisj_wb_wb : ∀ J1 ∈ Comps, ∀ J2 ∈ Comps, J1 ≠ J2 →
          Disjoint (withBags Small J1) (withBags Small J2) := fun J1 hJ1 J2 hJ2 hne =>
        ctx.withBags_disjoint (componentsIn_subset hJ1 |>.trans sdiff_subset)
          (componentsIn_subset hJ2 |>.trans sdiff_subset)
          (componentsIn_pairwiseDisjoint G (H \ U) hJ1 hJ2 hne)
      rcases mem_union.mp (ctx.hSmall_cov.symm ▸ (mem_sdiff.mp (hKsubT hu0K)).1) with h0H | h0B
      · have h0SU : u0 ∈ H \ U := mem_sdiff.mpr ⟨h0H, (mem_sdiff.mp (hKsubT hu0K)).2⟩
        let J0 := compIn G (H \ U) u0
        have hJ0 : J0 ∈ Comps := mem_image.mpr ⟨u0, h0SU, rfl⟩
        right; refine ⟨J0, hJ0, fun v hvK => ?_⟩
        obtain ⟨L, hsp, hLsub, hne, hhd, hlast⟩ := componentsIn_connected hK u0 hu0K v hvK
        have hAll : ∀ i : ℕ, (hi : i < L.length) → L[i]'hi ∈ withBags Small J0 := by
          intro i; induction i with
          | zero => intro hi; rw [← List.head_eq_getElem hne, hhd]; exact mem_union_left _ (mem_compIn_self h0SU)
          | succ k ih =>
            intro hi; have hprev := ih (by omega)
            have hadj := (List.isChain_iff_getElem.mp hsp.2 k (by omega)).1
            rcases hR_edge_same_group _ (hKsubT (hLsub _ (List.getElem_mem _)))
                _ (hKsubT (hLsub _ (List.getElem_mem hi))) hadj with ⟨u, huU, h1, _⟩ | ⟨J1, hJ1, h1, h2⟩
            · exact (Finset.disjoint_left.mp (hdisj_wb_U u huU J0 hJ0) h1 hprev).elim
            · have heq : J1 = J0 := by
                by_contra hne'; exact Finset.disjoint_left.mp (hdisj_wb_wb J1 hJ1 J0 hJ0 hne') h1 hprev
              exact heq ▸ h2
        rw [← hlast, List.getLast_eq_getElem hne]
        exact hAll (L.length - 1) (by have := List.length_pos_iff.mpr hne; omega)
      · obtain ⟨r0, hr0H, hu0r0⟩ := mem_biUnion.mp h0B
        by_cases hr0U : r0 ∈ U
        · left
          have hsub : K ⊆ Small r0 := fun v hvK => by
            obtain ⟨L, hsp, hLsub, hne, hhd, hlast⟩ := componentsIn_connected hK u0 hu0K v hvK
            have hAll : ∀ i : ℕ, (hi : i < L.length) → L[i]'hi ∈ Small r0 := by
              intro i; induction i with
              | zero => intro hi; rw [← List.head_eq_getElem hne, hhd]; exact hu0r0
              | succ k ih =>
                intro hi; have hprev := ih (by omega)
                have hadj := (List.isChain_iff_getElem.mp hsp.2 k (by omega)).1
                rcases hR_edge_same_group _ (hKsubT (hLsub _ (List.getElem_mem _)))
                    _ (hKsubT (hLsub _ (List.getElem_mem hi))) hadj with ⟨u, huU, h1, h2⟩ | ⟨J1, hJ1, h1, _⟩
                · have heq : u = r0 := by
                    by_contra hne'; exact Finset.disjoint_left.mp (ctx.hSmall_pair (hUH huU) hr0H hne') h1 hprev
                  exact heq ▸ h2
                · exact (Finset.disjoint_left.mp (hdisj_wb_U r0 hr0U J1 hJ1) hprev h1).elim
            rw [← hlast, List.getLast_eq_getElem hne]
            exact hAll (L.length - 1) (by have := List.length_pos_iff.mpr hne; omega)
          exact (card_le_card hsub).trans (ctx.hSmall_card r0 hr0H)
        · have hr0SU : r0 ∈ H \ U := mem_sdiff.mpr ⟨hr0H, hr0U⟩
          let J0 := compIn G (H \ U) r0
          have hJ0 : J0 ∈ Comps := mem_image.mpr ⟨r0, hr0SU, rfl⟩
          right; refine ⟨J0, hJ0, fun v hvK => ?_⟩
          obtain ⟨L, hsp, hLsub, hne, hhd, hlast⟩ := componentsIn_connected hK u0 hu0K v hvK
          have hAll : ∀ i : ℕ, (hi : i < L.length) → L[i]'hi ∈ withBags Small J0 := by
            intro i; induction i with
            | zero =>
              intro hi; rw [← List.head_eq_getElem hne, hhd]
              exact mem_union_right _ (mem_biUnion.mpr ⟨r0, mem_compIn_self hr0SU, hu0r0⟩)
            | succ k ih =>
              intro hi; have hprev := ih (by omega)
              have hadj := (List.isChain_iff_getElem.mp hsp.2 k (by omega)).1
              rcases hR_edge_same_group _ (hKsubT (hLsub _ (List.getElem_mem _)))
                  _ (hKsubT (hLsub _ (List.getElem_mem hi))) hadj with ⟨u, huU, h1, _⟩ | ⟨J1, hJ1, h1, h2⟩
              · exact (Finset.disjoint_left.mp (hdisj_wb_U u huU J0 hJ0) h1 hprev).elim
              · have heq : J1 = J0 := by
                  by_contra hne'; exact Finset.disjoint_left.mp (hdisj_wb_wb J1 hJ1 J0 hJ0 hne') h1 hprev
                exact heq ▸ h2
          rw [← hlast, List.getLast_eq_getElem hne]
          exact hAll (L.length - 1) (by have := List.length_pos_iff.mpr hne; omega)
    rcases hN2_cert hge10 with hle5 | ⟨hH15, hmax2, hbag4⟩
    · -- Every `withBags Small J` ALREADY has size `≤ 5`!
      obtain ⟨X, hXP, hX6⟩ := exists_subset_card_eq (show 6 ≤ P.card by rcases hM78 with h | h <;> omega)
      obtain ⟨Y, hYQ, hY6⟩ := exists_subset_card_eq (show 6 ≤ Q.card by rcases hM78 with h | h <;> omega)
      refine contra_of_five_port_trim ctx hPQ_cross hXP hYQ hdisjPQ hX6 hY6 fun K hK _ _ => ?_
      rcases hcomp_in_group X hXP Y hYQ K hK with h5 | ⟨J, hJ, hKsub⟩
      · exact h5
      · have hJH : J ⊆ H := (componentsIn_subset hJ).trans sdiff_subset
        have hwc := ctx.withBags_card hJH
        have hbag_le : ∑ r ∈ J, (Small r).card ≤ 19 - H.card := by
          rw [← ctx.bag_verts_sum]; exact sum_le_sum_of_subset hJH
        have hJle := hJcard_le J hJ
        have hKle := card_le_card hKsub
        omega
    · -- `H.card = 15`, `J.card ≤ 2`, `19 - H.card = 4`: at most ONE `J ∈ Comps` has `|withBags Small J| = 6`!
      have hbag_sum4 : ∑ r ∈ H, (Small r).card = 4 := by rw [ctx.bag_verts_sum]; omega
      have hwb_le6 : ∀ J ∈ Comps, (withBags Small J).card ≤ 6 := fun J hJ => by
        have hJH : J ⊆ H := (componentsIn_subset hJ).trans sdiff_subset
        have hwc := ctx.withBags_card hJH
        have hble : ∑ r ∈ J, (Small r).card ≤ 4 := hbag_sum4 ▸ sum_le_sum_of_subset hJH
        have hJ2 : J.card ≤ 2 := by have := hJcard_le J hJ; omega
        omega
      have hwb_uniq6 : ∀ J1 ∈ Comps, ∀ J2 ∈ Comps,
          6 ≤ (withBags Small J1).card → 6 ≤ (withBags Small J2).card → J1 = J2 := by
        intro J1 hJ1 J2 hJ2 h61 h62
        by_contra hne
        have hJ1H : J1 ⊆ H := (componentsIn_subset hJ1).trans sdiff_subset
        have hJ2H : J2 ⊆ H := (componentsIn_subset hJ2).trans sdiff_subset
        have hd : Disjoint J1 J2 := componentsIn_pairwiseDisjoint G (H \ U) hJ1 hJ2 hne
        have hc1 := ctx.withBags_card hJ1H; have hc2 := ctx.withBags_card hJ2H
        have hJ1le : J1.card ≤ 2 := by have := hJcard_le J1 hJ1; omega
        have hJ2le : J2.card ≤ 2 := by have := hJcard_le J2 hJ2; omega
        have hsum_le : ∑ r ∈ J1, (Small r).card + ∑ r ∈ J2, (Small r).card ≤ 4 := by
          rw [← sum_union hd, ← hbag_sum4]; exact sum_le_sum_of_subset (union_subset hJ1H hJ2H)
        omega
      by_cases hex6 : ∃ J0 ∈ Comps, 6 ≤ (withBags Small J0).card ∧ (withBags Small J0 ∩ P).Nonempty
      · obtain ⟨J0, hJ0, _, ⟨p0, hp0⟩⟩ := hex6
        obtain ⟨hp0wb, hp0P⟩ := mem_inter.mp hp0
        obtain ⟨X, hXsub, hX6⟩ := exists_subset_card_eq (show 6 ≤ (P.erase p0).card by
          rw [card_erase_of_mem hp0P]; rcases hM78 with h | h <;> omega)
        obtain ⟨Y, hYsub, hY6⟩ := exists_subset_card_eq (show 6 ≤ Q.card by rcases hM78 with h | h <;> omega)
        refine contra_of_five_port_trim ctx hPQ_cross (hXsub.trans (erase_subset _ _)) hYsub hdisjPQ hX6 hY6
          fun K hK _ _ => ?_
        rcases hcomp_in_group X (hXsub.trans (erase_subset _ _)) Y hYsub K hK with h5 | ⟨J, hJ, hKsub⟩
        · exact h5
        · by_cases heq : J = J0
          · subst J
            have hp0NK : p0 ∉ K := fun hp0K => by
              rcases mem_union.mp (componentsIn_subset hK hp0K) with hX' | hY'
              · exact (mem_erase.mp (hXsub hX')).1 rfl
              · exact Finset.disjoint_left.mp hdisjPQ hp0P (hYsub hY')
            have hle := card_le_card (show K ⊆ (withBags Small J0).erase p0 from
              fun z hz => mem_erase.mpr ⟨fun h => hp0NK (h ▸ hz), hKsub hz⟩)
            rw [card_erase_of_mem hp0wb] at hle
            have := hwb_le6 J0 hJ0; omega
          · by_contra hgt; exact heq (hwb_uniq6 J hJ J0 hJ0 (by have := card_le_card hKsub; omega) (by omega))
      · push Not at hex6
        obtain ⟨X, hXP, hX6⟩ := exists_subset_card_eq (show 6 ≤ P.card by rcases hM78 with h | h <;> omega)
        obtain ⟨Y, hYQ, hY6⟩ := exists_subset_card_eq (show 6 ≤ Q.card by rcases hM78 with h | h <;> omega)
        refine contra_of_five_port_trim ctx hPQ_cross hXP hYQ hdisjPQ hX6 hY6 fun K hK hKX _ => ?_
        rcases hcomp_in_group X hXP Y hYQ K hK with h5 | ⟨J, hJ, hKsub⟩
        · exact h5
        · by_contra hgt
          have h6 : 6 ≤ (withBags Small J).card := by have := card_le_card hKsub; omega
          obtain ⟨z, hz⟩ := hKX
          exact notMem_empty z ((hex6 J hJ h6) ▸ mem_inter.mpr ⟨hKsub (mem_inter.mp hz).1, hXP (mem_inter.mp hz).2⟩)
  · -- Subcase B: `Nontriv.card ≤ 1`!
    by_cases hN0' : Nontriv.card = 0
    · -- No nontrivial component in `H \ U` at all!
      have hnoHU : ∀ a ∈ H \ U, ∀ b ∈ H \ U, ¬ (rCrossGraph R P Q).Adj a b := fun a ha b hb hadj => by
        have hJa : compIn G (H \ U) a ∈ Comps := mem_image.mpr ⟨a, ha, rfl⟩
        have hbJa : b ∈ compIn G (H \ U) a := componentsIn_no_edge_out hJa (mem_compIn_self ha) hb (ctx.hRG hadj.1)
        have hne : a ≠ b := hadj.1.ne
        have h2 : 2 ≤ (compIn G (H \ U) a).card := by
          have hsub : ({a, b} : Finset V) ⊆ compIn G (H \ U) a :=
            insert_subset (mem_compIn_self ha) (singleton_subset_iff.mpr hbJa)
          have := card_le_card hsub; rw [card_pair hne] at this; exact this
        have hmem : compIn G (H \ U) a ∈ Nontriv := mem_filter.mpr ⟨hJa, h2⟩
        have := card_pos.mpr ⟨_, hmem⟩; omega
      obtain ⟨X, hXP, Y, hYQ, hX6, hY6, hcomp⟩ := trim_singleton_bags_to_6x6 ctx hH13 hdisjPQ
        (by rcases hM78 with h | h <;> omega) (by rcases hM78 with h | h <;> omega)
        (by omega) (hcov_bag_of_no_HU_cross P Subset.rfl Q Subset.rfl hnoHU)
      exact contra_of_five_port_trim ctx hPQ_cross hXP hYQ hdisjPQ hX6 hY6 hcomp
    · -- Unique nontrivial component `J0 ∈ Nontriv`!
      have hN1' : Nontriv.card = 1 := by omega
      obtain ⟨J0, hJ0eq⟩ := card_eq_one.mp hN1'
      have hJ0N : J0 ∈ Nontriv := hJ0eq ▸ mem_singleton_self J0
      have hJ0C : J0 ∈ Comps := (mem_filter.mp hJ0N).1
      have hJ0ge2 : 2 ≤ J0.card := (mem_filter.mp hJ0N).2
      -- Any two `G`-adjacent vertices in `H \ U` MUST both lie in `J0`!
      have hadj_in_J0 : ∀ a ∈ H \ U, ∀ b ∈ H \ U, G.Adj a b → a ∈ J0 ∧ b ∈ J0 := fun a ha b hb hadj => by
        have hJa : compIn G (H \ U) a ∈ Comps := mem_image.mpr ⟨a, ha, rfl⟩
        have hbJa : b ∈ compIn G (H \ U) a := componentsIn_no_edge_out hJa (mem_compIn_self ha) hb hadj
        have h2 : 2 ≤ (compIn G (H \ U) a).card := by
          have := card_le_card (insert_subset (mem_compIn_self ha) (singleton_subset_iff.mpr hbJa))
          rw [card_pair hadj.ne] at this; exact this
        have hEq : compIn G (H \ U) a = J0 := by
          have : compIn G (H \ U) a ∈ Nontriv := mem_filter.mpr ⟨hJa, h2⟩
          rw [hJ0eq, mem_singleton] at this; exact this
        exact ⟨hEq ▸ mem_compIn_self ha, hEq ▸ hbJa⟩
      -- Helper: if deleting a vertex `d ∈ J0` kills all `rCrossGraph`-edges inside `J0`, we finish!
      have hfinish_one_del_P : ∀ d ∈ P, (∀ a ∈ J0, ∀ b ∈ J0, ¬ (rCrossGraph R (P.erase d) Q).Adj a b) → False := by
        intro d hdP hkill
        have hnoHU : ∀ a ∈ H \ U, ∀ b ∈ H \ U, ¬ (rCrossGraph R (P.erase d) Q).Adj a b := fun a ha b hb hadj => by
          obtain ⟨ha0, hb0⟩ := hadj_in_J0 a ha b hb (ctx.hRG hadj.1)
          exact hkill a ha0 b hb0 hadj
        obtain ⟨X, hXsub, Y, hYsub, hX6, hY6, hcomp⟩ := trim_singleton_bags_to_6x6 ctx hH13
          (hdisjPQ.mono_left (erase_subset _ _))
          (by rw [card_erase_of_mem hdP]; rcases hM78 with h | h <;> omega)
          (by rcases hM78 with h | h <;> omega)
          (by rw [card_erase_of_mem hdP]; omega)
          (hcov_bag_of_no_HU_cross (P.erase d) (erase_subset _ _) Q Subset.rfl hnoHU)
        exact contra_of_five_port_trim ctx hPQ_cross (hXsub.trans (erase_subset _ _)) hYsub hdisjPQ hX6 hY6 hcomp
      have hfinish_one_del_Q : ∀ d ∈ Q, 7 ≤ Q.card →
          (∀ a ∈ J0, ∀ b ∈ J0, ¬ (rCrossGraph R P (Q.erase d)).Adj a b) → False := by
        intro d hdQ hQ7 hkill
        have hnoHU : ∀ a ∈ H \ U, ∀ b ∈ H \ U, ¬ (rCrossGraph R P (Q.erase d)).Adj a b := fun a ha b hb hadj => by
          obtain ⟨ha0, hb0⟩ := hadj_in_J0 a ha b hb (ctx.hRG hadj.1)
          exact hkill a ha0 b hb0 hadj
        obtain ⟨X, hXsub, Y, hYsub, hX6, hY6, hcomp⟩ := trim_singleton_bags_to_6x6 ctx hH13
          (hdisjPQ.mono_right (erase_subset _ _))
          (by rcases hM78 with h | h <;> omega)
          (by rw [card_erase_of_mem hdQ]; omega)
          (by rw [card_erase_of_mem hdQ]; omega)
          (hcov_bag_of_no_HU_cross P Subset.rfl (Q.erase d) (erase_subset _ _) hnoHU)
        exact contra_of_five_port_trim ctx hPQ_cross hXsub (hYsub.trans (erase_subset _ _)) hdisjPQ hX6 hY6 hcomp
      rcases hJstruct J0 hJ0C with h1 | h2 | ⟨hJ3, ctr, hctrJ0, w0, hw0U, hstar_adj, hstar_ind, hstar_port⟩
      · omega
      · -- `J0` is an edge `{a, b}`: if `J0 ∩ P` is nonempty, delete that element from `P`;
        -- else `J0 ⊆ Q`, so NO crossing edge exists in `J0` at all!
        by_cases hJ0P : (J0 ∩ P).Nonempty
        · obtain ⟨d, hd⟩ := hJ0P
          obtain ⟨hdJ0, hdP⟩ := mem_inter.mp hd
          refine hfinish_one_del_P d hdP fun a ha b hb hadj => ?_
          have hne : a ≠ b := hadj.1.ne
          have hEq : J0 = {a, b} := (eq_of_subset_of_card_le
            (insert_subset ha (singleton_subset_iff.mpr hb)) (by rw [card_pair hne]; omega)).symm
          rw [hEq] at hdJ0
          rcases mem_insert.mp hdJ0 with rfl | hdb
          · rcases hadj.2 with ⟨ha', _⟩ | ⟨ha', _⟩
            · exact (mem_erase.mp ha').1 rfl
            · exact Finset.disjoint_left.mp hdisjPQ hdP ha'
          · have hdeq : d = b := mem_singleton.mp hdb
            subst hdeq
            rcases hadj.2 with ⟨_, hb'⟩ | ⟨_, hb'⟩
            · exact Finset.disjoint_left.mp hdisjPQ hdP hb'
            · exact (mem_erase.mp hb').1 rfl
        · rw [not_nonempty_iff_eq_empty] at hJ0P
          have hnoHU : ∀ a ∈ H \ U, ∀ b ∈ H \ U, ¬ (rCrossGraph R P Q).Adj a b := fun a ha b hb hadj => by
            obtain ⟨ha0, hb0⟩ := hadj_in_J0 a ha b hb (ctx.hRG hadj.1)
            rcases hadj.2 with ⟨haP, _⟩ | ⟨_, hbP⟩
            · exact notMem_empty a (hJ0P ▸ mem_inter.mpr ⟨ha0, haP⟩)
            · exact notMem_empty b (hJ0P ▸ mem_inter.mpr ⟨hb0, hbP⟩)
          obtain ⟨X, hXP, Y, hYQ, hX6, hY6, hcomp⟩ := trim_singleton_bags_to_6x6 ctx hH13 hdisjPQ
            (by rcases hM78 with h | h <;> omega) (by rcases hM78 with h | h <;> omega)
            (by omega) (hcov_bag_of_no_HU_cross P Subset.rfl Q Subset.rfl hnoHU)
          exact contra_of_five_port_trim ctx hPQ_cross hXP hYQ hdisjPQ hX6 hY6 hcomp
      · -- `J0` is a star (`3 ≤ J0.card`) with center `ctr` and independent leaves `J0.erase ctr`!
        have hctrT : ctr ∈ T := mem_sdiff.mpr
          ⟨ctx.hHsub (mem_sdiff.mp (componentsIn_subset hJ0C hctrJ0)).1,
           (mem_sdiff.mp (componentsIn_subset hJ0C hctrJ0)).2⟩
        rcases mem_union.mp (hPQ_union.symm ▸ hctrT) with hctrP | hctrQ
        · -- `ctr ∈ P`: delete `ctr` from `P`!
          refine hfinish_one_del_P ctr hctrP fun a ha b hb hadj => ?_
          by_cases hac : a = ctr
          · subst hac
            rcases hadj.2 with ⟨ha', _⟩ | ⟨ha', _⟩
            · exact (mem_erase.mp ha').1 rfl
            · exact Finset.disjoint_left.mp hdisjPQ hctrP ha'
          · by_cases hbc : b = ctr
            · subst hbc
              rcases hadj.2 with ⟨_, hb'⟩ | ⟨_, hb'⟩
              · exact Finset.disjoint_left.mp hdisjPQ hctrP hb'
              · exact (mem_erase.mp hb').1 rfl
            · exact hstar_ind a (mem_erase.mpr ⟨hac, ha⟩) b (mem_erase.mpr ⟨hbc, hb⟩) (ctx.hRG hadj.1)
        · -- `ctr ∈ Q`!
          by_cases hM7 : M = 7
          · -- `|Q| = 7`: delete `ctr` from `Q`!
            refine hfinish_one_del_Q ctr hctrQ (by omega) fun a ha b hb hadj => ?_
            by_cases hac : a = ctr
            · subst hac
              rcases hadj.2 with ⟨ha', _⟩ | ⟨ha', _⟩
              · exact Finset.disjoint_left.mp hdisjPQ ha' hctrQ
              · exact (mem_erase.mp ha').1 rfl
            · by_cases hbc : b = ctr
              · subst hbc
                rcases hadj.2 with ⟨_, hb'⟩ | ⟨_, hb'⟩
                · exact (mem_erase.mp hb').1 rfl
                · exact Finset.disjoint_left.mp hdisjPQ hb' hctrQ
              · exact hstar_ind a (mem_erase.mpr ⟨hac, ha⟩) b (mem_erase.mpr ⟨hbc, hb⟩) (ctx.hRG hadj.1)
          · -- `M = 8` (`|P| = 8, |Q| = 6`), `ctr ∈ Q`, `u0 = 0`, `P = A1`!
            have hM8 : M = 8 := by rcases hM78 with h | h; exact (hM7 h).elim; exact h
            obtain ⟨hu0_zero, hM8_cases⟩ := hM8_cert hM8
            change u0 = 0 at hu0_zero
            change (portEdgeCap H.card u0 u1 u2 - t874Floor H.card - 1) / 3 ≤ 1 ∨
              (portEdgeCap H.card u0 u1 u2 - t874Floor H.card - 1) / 3 + 1 + (19 - H.card) ≤ 5 at hM8_cases
            have hPeqA1 : P = A1 := by
              have h8 : 8 - u0 = M := by omega
              dsimp only [P]; rw [ite_eq_left h8]
              ext z; simp only [mem_sdiff]
              refine ⟨fun h => h.1, fun hz => ⟨hz, fun hzU => ?_⟩⟩
              have : 0 < u0 := card_pos.mpr ⟨z, mem_inter.mpr ⟨hzU, hz⟩⟩
              omega
            -- Count the `A1`-leaves of `J0`: `k = (J0 ∩ P).card`.
            -- Since `ctr ∈ Q`, `ctr ∉ P`, so every vertex of `J0 ∩ P` is a leaf of `J0` with `wt v = 5`!
            let Kleaves := J0 ∩ P
            have hKsub_er : Kleaves ⊆ J0.erase ctr := fun v hv =>
              mem_erase.mpr ⟨fun h => Finset.disjoint_left.mp hdisjPQ (mem_inter.mp hv).2 (h ▸ hctrQ), (mem_inter.mp hv).1⟩
            -- Tighter edge bound on `J0`: each `v ∈ Kleaves` saves `5 - 2 = 3` from `wt v`!
            have hJ0_tight : edgeCountIn R J0 + crossEdges R U J0 + 3 * Kleaves.card ≤ ∑ v ∈ J0, wt v := by
              have hEJ : edgeCountIn R J0 ≤ (J0.erase ctr).card := by
                have hsp := edgeCountIn_erase R hctrJ0
                have h0 : edgeCountIn R (J0.erase ctr) = 0 := by
                  rw [edgeCountIn_eq_zero_iff]; intro a ha b hb hadj; exact hstar_ind a ha b hb (ctx.hRG hadj)
                have hd : degIn R J0 ctr ≤ (J0.erase ctr).card :=
                  card_le_card fun y hy => mem_erase.mpr ⟨(mem_filter.mp hy).2.ne.symm, (mem_filter.mp hy).1⟩
                omega
              have hcrJ : crossEdges R U J0 = degIn R U ctr + ∑ u ∈ J0.erase ctr, degIn R U u := by
                rw [crossEdges_comm, crossEdges_eq_sum_degIn, ← add_sum_erase _ _ hctrJ0]
              have hsum_leaf : ∑ u ∈ J0.erase ctr, degIn R U u ≤ (J0.erase ctr).card := by
                calc ∑ u ∈ J0.erase ctr, degIn R U u
                    ≤ ∑ _u ∈ J0.erase ctr, 1 := sum_le_sum fun u hu => by
                      have hsub : U.filter (R.Adj u) ⊆ {w0} := fun w hw =>
                        mem_singleton.mpr ((hstar_port u hu w (mem_filter.mp hw).1).mp (ctx.hRG (mem_filter.mp hw).2))
                      exact (card_le_card hsub).trans (by simp)
                  _ = (J0.erase ctr).card := by simp
              have hctr_wt : degIn R U ctr ≤ wt ctr := hdeg_le_wt ctr (componentsIn_subset hJ0C hctrJ0)
              have hsum_wt : ∑ v ∈ J0, wt v = wt ctr + ∑ u ∈ J0.erase ctr, wt u := (add_sum_erase _ _ hctrJ0).symm
              have hleaf_wt : 2 * (J0.erase ctr).card + 3 * Kleaves.card ≤ ∑ u ∈ J0.erase ctr, wt u := by
                have hsplit : ∑ u ∈ J0.erase ctr, wt u = ∑ u ∈ Kleaves, wt u + ∑ u ∈ (J0.erase ctr) \ Kleaves, wt u := by
                  rw [← sum_union disjoint_sdiff, union_sdiff_of_subset hKsub_er]
                have h1 : ∑ u ∈ Kleaves, wt u = 5 * Kleaves.card := by
                  calc ∑ u ∈ Kleaves, wt u = ∑ _u ∈ Kleaves, 5 := sum_congr rfl fun u hu => by
                        have huA1 : u ∈ A1 := hPeqA1 ▸ (mem_inter.mp hu).2
                        dsimp only [wt]; rw [ite_eq_left huA1, hu0_zero]; simp
                    _ = 5 * Kleaves.card := by rw [sum_const, smul_eq_mul]; ring
                have h2 : 2 * ((J0.erase ctr) \ Kleaves).card ≤ ∑ u ∈ (J0.erase ctr) \ Kleaves, wt u := by
                  calc 2 * ((J0.erase ctr) \ Kleaves).card = ∑ _u ∈ (J0.erase ctr) \ Kleaves, 2 := by
                        rw [sum_const, smul_eq_mul]; ring
                    _ ≤ ∑ u ∈ (J0.erase ctr) \ Kleaves, wt u := sum_le_sum fun u _ => hwt_ge2 u
                have hcs := card_sdiff_add_card_eq_card hKsub_er
                omega
              omega
            -- Summing over all `J ∈ Comps` (all others are singletons!) gives `edgeCountIn R H + 3 * k ≤ portEdgeCap - 1`!
            have hk_bound : Kleaves.card ≤ (portEdgeCap H.card u0 u1 u2 - t874Floor H.card - 1) / 3 := by
              have hrest : ∑ J ∈ Comps.erase J0, (edgeCountIn R J + crossEdges R U J) ≤
                  ∑ J ∈ Comps.erase J0, ∑ v ∈ J, wt v := by
                refine sum_le_sum fun J hJ => hcomp_card1 J (erase_subset _ _ hJ) ?_
                have hne : J ≠ J0 := (mem_erase.mp hJ).1
                have hlt : J.card < 2 := by
                  by_contra hge; push Not at hge
                  have hmem : J ∈ Nontriv := mem_filter.mpr ⟨erase_subset _ _ hJ, hge⟩
                  rw [hJ0eq, mem_singleton] at hmem; exact hne hmem
                have hpos := card_pos.mpr (componentsIn_nonempty (erase_subset _ _ hJ)); omega
              have hsum_all : ∑ J ∈ Comps, ∑ v ∈ J, wt v = ∑ v ∈ H \ U, wt v := by
                change ∑ J ∈ Comps, ∑ v ∈ id J, wt v = ∑ v ∈ H \ U, wt v
                rw [← sum_biUnion (componentsIn_pairwiseDisjoint G (H \ U)), componentsIn_biUnion]
              have hH_le : edgeCountIn R H + 3 * Kleaves.card ≤ edgeCountIn R U + ∑ v ∈ H \ U, wt v := by
                rw [hE_decomp, ← add_sum_erase _ _ hJ0C, ← hsum_all, ← add_sum_erase _ (fun J => ∑ v ∈ J, wt v) hJ0C]
                omega
              have hUedges : edgeCountIn R U ≤ (25 - (u0 * u0 + u1 * u1 + u2 * u2)) / 2 := by
                have hle := tripartite_edgeCountIn_le ctx.hT.1 ctx.hT.2.1 ctx.hT.2.2.1
                  (hUH.trans ctx.hHsub) ctx.hnoR1 ctx.hnoR2 ctx.hnoR3
                have hid : 2 * (u0 * u1 + u0 * u2 + u1 * u2) + (u0 * u0 + u1 * u1 + u2 * u2) = 25 := by
                  have : (u0 + u1 + u2) * (u0 + u1 + u2) = 25 := by rw [hu_sum]
                  linarith
                dsimp only [u0, u1, u2] at hid ⊢; omega
              have ha_le : ∀ A : Finset V, ((H \ U) ∩ A).card ≤ A.card - (U ∩ A).card := fun A => by
                have hd : Disjoint ((H \ U) ∩ A) (U ∩ A) :=
                  Finset.disjoint_left.mpr fun z h1 h2 => (mem_sdiff.mp (mem_inter.mp h1).1).2 (mem_inter.mp h2).1
                have hc := card_le_card (union_subset inter_subset_right inter_subset_right : ((H \ U) ∩ A) ∪ (U ∩ A) ⊆ A)
                rw [card_union_of_disjoint hd] at hc; omega
              have ha_sum := tripartite_inter_sum ctx.hT.1 ctx.hT.2.1 ctx.hT.2.2.1
                ((sdiff_subset (t := U)).trans ctx.hHsub)
              rw [card_sdiff_of_subset hUH, hU5] at ha_sum
              have hpw := port_weight_sum_u0_zero (k := H.card - 5) (u1 := u1) (u2 := u2)
                (by omega) ((card_le_card inter_subset_right).trans (by rw [ctx.h3]))
                ((ha_le A1).trans (by rw [ctx.h1]; omega))
                ((ha_le A2).trans (by rw [ctx.h2]))
                ((ha_le A3).trans (by rw [ctx.h3])) ha_sum
              have hfl := ctx.hfloor
              have hcap : portEdgeCap H.card u0 u1 u2 =
                  (25 - (u0 * u0 + u1 * u1 + u2 * u2)) / 2 + 1 + portWeightSum (H.card - 5) 0 u1 u2 := by
                unfold portEdgeCap; rw [hu0_zero]
              rw [hwt_sum, hu0_zero] at hH_le
              simp only [Nat.sub_zero] at hH_le
              change edgeCountIn R H + 3 * Kleaves.card ≤ edgeCountIn R U +
                (((H \ U) ∩ A1).card * 5 + ((H \ U) ∩ A2).card * max 2 (5 - u1) + ((H \ U) ∩ A3).card * max 2 (5 - u2)) at hH_le
              omega
            rcases hM8_cases with hk1 | hsmall
            · -- Branch 1: `Kleaves.card ≤ 1`! Drop the `≤ 1` vertex of `Kleaves` from `P`!
              by_cases hk0 : Kleaves.card = 0
              · have hnoHU : ∀ a ∈ H \ U, ∀ b ∈ H \ U, ¬ (rCrossGraph R P Q).Adj a b := fun a ha b hb hadj => by
                  obtain ⟨ha0, hb0⟩ := hadj_in_J0 a ha b hb (ctx.hRG hadj.1)
                  rcases hadj.2 with ⟨haP, _⟩ | ⟨_, hbP⟩
                  · have : 0 < Kleaves.card := card_pos.mpr ⟨a, mem_inter.mpr ⟨ha0, haP⟩⟩; omega
                  · have : 0 < Kleaves.card := card_pos.mpr ⟨b, mem_inter.mpr ⟨hb0, hbP⟩⟩; omega
                obtain ⟨X, hXP, Y, hYQ, hX6, hY6, hcomp⟩ := trim_singleton_bags_to_6x6 ctx hH13 hdisjPQ
                  (by omega) (by omega) (by omega)
                  (hcov_bag_of_no_HU_cross P Subset.rfl Q Subset.rfl hnoHU)
                exact contra_of_five_port_trim ctx hPQ_cross hXP hYQ hdisjPQ hX6 hY6 hcomp
              · obtain ⟨d, hdEq⟩ := card_eq_one.mp (show Kleaves.card = 1 by omega)
                have hdK : d ∈ Kleaves := hdEq ▸ mem_singleton_self d
                refine hfinish_one_del_P d (mem_inter.mp hdK).2 fun a ha b hb hadj => ?_
                rcases hadj.2 with ⟨haP, _⟩ | ⟨_, hbP⟩
                · have haK : a ∈ Kleaves := mem_inter.mpr ⟨ha, erase_subset _ _ haP⟩
                  rw [hdEq, mem_singleton] at haK
                  exact (mem_erase.mp haP).1 haK
                · have hbK : b ∈ Kleaves := mem_inter.mpr ⟨hb, erase_subset _ _ hbP⟩
                  rw [hdEq, mem_singleton] at hbK
                  exact (mem_erase.mp hbP).1 hbK
            · -- Branch 2: `Kleaves.card + 1 + (19 - H.card) ≤ 5`!
              -- Pick ANY 6-subset `X ⊆ P` and `Y = Q`: every `rCrossGraph R X Y`-component has size `≤ 5`!
              obtain ⟨X, hXP, hX6⟩ := exists_subset_card_eq (show 6 ≤ P.card by omega)
              refine contra_of_five_port_trim ctx hPQ_cross hXP Subset.rfl hdisjPQ hX6 (by omega) fun K hK _ _ => ?_
              have hKsubT : K ⊆ T := (componentsIn_subset hK).trans ((union_subset_union hXP Subset.rfl).trans (by rw [hPQ_union]))
              -- Every `rCrossGraph R X Q`-edge connects either within some `insert r (Small r)` (`r ∈ H`),
              -- OR between `ctr` and some `v ∈ Kleaves` (both inside `Sstar := withBags Small (insert ctr Kleaves)`!).
              let Sstar := withBags Small (insert ctr Kleaves)
              have hSstar_subH : insert ctr Kleaves ⊆ H := insert_subset
                (mem_sdiff.mp (componentsIn_subset hJ0C hctrJ0)).1
                (fun v hv => (mem_sdiff.mp (componentsIn_subset hJ0C (mem_inter.mp hv).1)).1)
              have hSstar_card : Sstar.card ≤ 5 := by
                have hwc := ctx.withBags_card hSstar_subH
                have hbag_le : ∑ r ∈ insert ctr Kleaves, (Small r).card ≤ 19 - H.card := by
                  rw [← ctx.bag_verts_sum]; exact sum_le_sum_of_subset hSstar_subH
                have hctrNK : ctr ∉ Kleaves := fun h => Finset.disjoint_left.mp hdisjPQ (mem_inter.mp h).2 hctrQ
                rw [card_insert_of_notMem hctrNK] at hwc
                dsimp only [Sstar]; omega
              -- Check if `K` hits `Sstar` or stays inside a single `insert r (Small r)` (`r ∉ insert ctr Kleaves`).
              have hno_cross_out : ∀ x1 ∈ K, ∀ x2 ∈ K, (rCrossGraph R X Q).Adj x1 x2 →
                  (x1 ∈ Sstar ∧ x2 ∈ Sstar) ∨
                  (∃ r ∈ H \ insert ctr Kleaves, x1 ∈ insert r (Small r) ∧ x2 ∈ insert r (Small r)) := by
                intro x1 hx1 x2 hx2 hadj
                have h1T := hKsubT hx1; have h2T := hKsubT hx2
                have hx1_19 : x1 ∈ H ∪ H.biUnion Small := ctx.hSmall_cov.symm ▸ (mem_sdiff.mp h1T).1
                have hx2_19 : x2 ∈ H ∪ H.biUnion Small := ctx.hSmall_cov.symm ▸ (mem_sdiff.mp h2T).1
                rcases mem_union.mp hx1_19 with h1H | h1B <;> rcases mem_union.mp hx2_19 with h2H | h2B
                · obtain ⟨h10, h20⟩ := hadj_in_J0 x1 (mem_sdiff.mpr ⟨h1H, (mem_sdiff.mp h1T).2⟩)
                    x2 (mem_sdiff.mpr ⟨h2H, (mem_sdiff.mp h2T).2⟩) (ctx.hRG hadj.1)
                  -- `x1, x2 ∈ J0` are adjacent in `G` and cross between `X ⊆ P` and `Q`: one is `ctr ∈ Q`, other is in `Kleaves`!
                  have hor : x1 = ctr ∨ x2 = ctr := by
                    by_contra h; push Not at h
                    exact hstar_ind x1 (mem_erase.mpr ⟨h.1, h10⟩) x2 (mem_erase.mpr ⟨h.2, h20⟩) (ctx.hRG hadj.1)
                  rcases hor with rfl | rfl
                  · have hx2P : x2 ∈ P := by
                      rcases hadj.2 with ⟨h1X, _⟩ | ⟨_, h2X⟩
                      · exact (Finset.disjoint_left.mp hdisjPQ (hXP h1X) hctrQ).elim
                      · exact hXP h2X
                    exact Or.inl ⟨mem_union_left _ (mem_insert_self _ _),
                      mem_union_left _ (mem_insert_of_mem (mem_inter.mpr ⟨h20, hx2P⟩))⟩
                  · have hx1P : x1 ∈ P := by
                      rcases hadj.2 with ⟨h1X, _⟩ | ⟨_, h2X⟩
                      · exact hXP h1X
                      · exact (Finset.disjoint_left.mp hdisjPQ (hXP h2X) hctrQ).elim
                    exact Or.inl ⟨mem_union_left _ (mem_insert_of_mem (mem_inter.mpr ⟨h10, hx1P⟩)),
                      mem_union_left _ (mem_insert_self _ _)⟩
                · obtain ⟨r2, hr2H, hx2r2⟩ := mem_biUnion.mp h2B
                  have hEq : x1 = r2 := by
                    by_contra hne; exact ctx.hSmall_noH r2 hr2H x2 hx2r2 x1 (mem_erase.mpr ⟨hne, h1H⟩) hadj.1.symm
                  subst hEq
                  by_cases hrS : x1 ∈ insert ctr Kleaves
                  · exact Or.inl ⟨mem_union_left _ hrS, mem_union_right _ (mem_biUnion.mpr ⟨x1, hrS, hx2r2⟩)⟩
                  · exact Or.inr ⟨x1, mem_sdiff.mpr ⟨hr2H, hrS⟩, mem_insert_self _ _, mem_insert_of_mem hx2r2⟩
                · obtain ⟨r1, hr1H, hx1r1⟩ := mem_biUnion.mp h1B
                  have hEq : x2 = r1 := by
                    by_contra hne; exact ctx.hSmall_noH r1 hr1H x1 hx1r1 x2 (mem_erase.mpr ⟨hne, h2H⟩) hadj.1
                  subst hEq
                  by_cases hrS : x2 ∈ insert ctr Kleaves
                  · exact Or.inl ⟨mem_union_right _ (mem_biUnion.mpr ⟨x2, hrS, hx1r1⟩), mem_union_left _ hrS⟩
                  · exact Or.inr ⟨x2, mem_sdiff.mpr ⟨hr1H, hrS⟩, mem_insert_of_mem hx1r1, mem_insert_self _ _⟩
                · obtain ⟨r1, hr1H, hx1r1⟩ := mem_biUnion.mp h1B
                  obtain ⟨r2, hr2H, hx2r2⟩ := mem_biUnion.mp h2B
                  have hEq : r1 = r2 := by
                    by_contra hne; exact ctx.hSmall_noCross r1 hr1H r2 hr2H hne x1 hx1r1 x2 hx2r2 hadj.1
                  subst hEq
                  by_cases hrS : r1 ∈ insert ctr Kleaves
                  · exact Or.inl ⟨mem_union_right _ (mem_biUnion.mpr ⟨r1, hrS, hx1r1⟩),
                      mem_union_right _ (mem_biUnion.mpr ⟨r1, hrS, hx2r2⟩)⟩
                  · exact Or.inr ⟨r1, mem_sdiff.mpr ⟨hr1H, hrS⟩, mem_insert_of_mem hx1r1, mem_insert_of_mem hx2r2⟩
              -- Pairwise disjointness of `Sstar` and `insert r (Small r)` (`r ∈ H \ insert ctr Kleaves`).
              have hdisj_Sstar : ∀ r ∈ H \ insert ctr Kleaves, Disjoint Sstar (insert r (Small r)) := fun r hr => by
                have h1 := ctx.withBags_disjoint hSstar_subH (singleton_subset_iff.mpr (mem_sdiff.mp hr).1)
                  (Finset.disjoint_right.mpr fun z hz => by rw [mem_singleton.mp hz]; exact (mem_sdiff.mp hr).2)
                have hEq : withBags Small {r} = insert r (Small r) := by
                  unfold withBags; simp
                exact hEq ▸ h1
              have hdisj_rr : ∀ r1 ∈ H, ∀ r2 ∈ H, r1 ≠ r2 → Disjoint (insert r1 (Small r1)) (insert r2 (Small r2)) :=
                fun r1 hr1 r2 hr2 hne => by
                  have h1 := ctx.withBags_disjoint (singleton_subset_iff.mpr hr1) (singleton_subset_iff.mpr hr2)
                    (disjoint_singleton.mpr hne)
                  have hE1 : withBags Small {r1} = insert r1 (Small r1) := by unfold withBags; simp
                  have hE2 : withBags Small {r2} = insert r2 (Small r2) := by unfold withBags; simp
                  exact hE1 ▸ hE2 ▸ h1
              obtain ⟨u0, hu0K⟩ := componentsIn_nonempty hK
              by_cases hu0S : u0 ∈ Sstar
              · have hsub : K ⊆ Sstar := fun v hvK => by
                  obtain ⟨L, hsp, hLsub, hne, hhd, hlast⟩ := componentsIn_connected hK u0 hu0K v hvK
                  have hAll : ∀ i : ℕ, (hi : i < L.length) → L[i]'hi ∈ Sstar := by
                    intro i; induction i with
                    | zero => intro hi; rw [← List.head_eq_getElem hne, hhd]; exact hu0S
                    | succ k ih =>
                      intro hi; have hprev := ih (by omega)
                      have hadj := List.isChain_iff_getElem.mp hsp.2 k (by omega)
                      rcases hno_cross_out _ (hLsub _ (List.getElem_mem _)) _ (hLsub _ (List.getElem_mem hi)) hadj with
                        ⟨_, h2⟩ | ⟨r, hr, h1, _⟩
                      · exact h2
                      · exact (Finset.disjoint_left.mp (hdisj_Sstar r hr) hprev h1).elim
                  rw [← hlast, List.getLast_eq_getElem hne]
                  exact hAll (L.length - 1) (by have := List.length_pos_iff.mpr hne; omega)
                exact (card_le_card hsub).trans hSstar_card
              · -- `u0 ∈ insert r0 (Small r0)` for some `r0 ∈ H \ insert ctr Kleaves`.
                have hr0_ex : ∃ r0 ∈ H \ insert ctr Kleaves, u0 ∈ insert r0 (Small r0) := by
                  rcases mem_union.mp (ctx.hSmall_cov.symm ▸ (mem_sdiff.mp (hKsubT hu0K)).1) with hH | hB
                  · exact ⟨u0, mem_sdiff.mpr ⟨hH, fun h => hu0S (mem_union_left _ h)⟩, mem_insert_self _ _⟩
                  · obtain ⟨r0, hr0H, hu0r0⟩ := mem_biUnion.mp hB
                    exact ⟨r0, mem_sdiff.mpr ⟨hr0H, fun h => hu0S (mem_union_right _ (mem_biUnion.mpr ⟨r0, h, hu0r0⟩))⟩,
                      mem_insert_of_mem hu0r0⟩
                obtain ⟨r0, hr0, hu0r0⟩ := hr0_ex
                have hsub : K ⊆ insert r0 (Small r0) := fun v hvK => by
                  obtain ⟨L, hsp, hLsub, hne, hhd, hlast⟩ := componentsIn_connected hK u0 hu0K v hvK
                  have hAll : ∀ i : ℕ, (hi : i < L.length) → L[i]'hi ∈ insert r0 (Small r0) := by
                    intro i; induction i with
                    | zero => intro hi; rw [← List.head_eq_getElem hne, hhd]; exact hu0r0
                    | succ k ih =>
                      intro hi; have hprev := ih (by omega)
                      have hadj := List.isChain_iff_getElem.mp hsp.2 k (by omega)
                      rcases hno_cross_out _ (hLsub _ (List.getElem_mem _)) _ (hLsub _ (List.getElem_mem hi)) hadj with
                        ⟨h1, _⟩ | ⟨r, hr, h1, h2⟩
                      · exact (Finset.disjoint_left.mp (hdisj_Sstar r0 hr0) h1 hprev).elim
                      · have heq : r = r0 := by
                          by_contra hne'
                          exact Finset.disjoint_left.mp (hdisj_rr r (mem_sdiff.mp hr).1 r0 (mem_sdiff.mp hr0).1 hne') h1 hprev
                        exact heq ▸ h2
                  rw [← hlast, List.getLast_eq_getElem hne]
                  exact hAll (L.length - 1) (by have := List.length_pos_iff.mpr hne; omega)
                have hbag_le : (Small r0).card ≤ 19 - H.card := by
                  rw [← ctx.bag_verts_sum]
                  exact single_le_sum (f := fun r => (Small r).card) (fun _ _ => Nat.zero_le _) (mem_sdiff.mp hr0).1
                exact (card_le_card hsub).trans ((card_insert_le _ _).trans (by omega))

end FivePort

/-! ## Section 3: Three-Path Crossing Cycle & Section 10.5 Five-Ear Elimination -/

section FiveEar

/-- Helper: given a simple path `P` from `u` to `v` (`P.length ≥ 3`) and a strict internal vertex
    `x = P[k]` (`0 < k`, `k + 1 < P.length`), split `P` into `P1 = P.take (k + 1)` (`u → x`,
    `length = k + 1`) and `P2 = P.drop k` (`x → v`, `length = P.length - k`). -/
lemma split_simplePath_at {G : SimpleGraph V} {P : List V} (hsp : IsSimplePath G P)
    {k : ℕ} (hk0 : 0 < k) (hkl : k + 1 < P.length) :
    let P1 := P.take (k + 1)
    let P2 := P.drop k
    IsSimplePath G P1 ∧ IsSimplePath G P2 ∧
    P1.length = k + 1 ∧ P2.length = P.length - k ∧
    (∃ h1 : P1 ≠ [], P1.head h1 = P.head (by intro h; simp [h] at hkl) ∧ P1.getLast h1 = P[k]'(by omega)) ∧
    (∃ h2 : P2 ≠ [], P2.head h2 = P[k]'(by omega) ∧ P2.getLast h2 = P.getLast (by intro h; simp [h] at hkl)) ∧
    (∀ z ∈ P1, z ∈ P) ∧ (∀ z ∈ P2, z ∈ P) ∧
    (∀ z ∈ P1.dropLast, z ∉ P2) := by
  intro P1 P2
  have hPne : P ≠ [] := by intro h; simp [h] at hkl
  have h1len : P1.length = k + 1 := by dsimp only [P1]; rw [List.length_take, Nat.min_eq_left (by omega)]
  have h2len : P2.length = P.length - k := by dsimp only [P2]; rw [List.length_drop]
  have h1ne : P1 ≠ [] := by intro h; rw [h] at h1len; simp at h1len
  have h2ne : P2 ≠ [] := by intro h; rw [h] at h2len; simp at h2len; omega
  have h1sp : IsSimplePath G P1 := by
    refine ⟨hsp.1.sublist (List.take_sublist _ _), List.isChain_iff_getElem.mpr fun i hi => ?_⟩
    have hi' : i + 1 < P.length := by omega
    have h1 : P1[i]'(by omega) = P[i]'(by omega) := List.getElem_take
    have h2 : P1[i + 1]'hi = P[i + 1]'hi' := List.getElem_take
    rw [h1, h2]; exact List.isChain_iff_getElem.mp hsp.2 i hi'
  have h2sp : IsSimplePath G P2 := by
    refine ⟨hsp.1.sublist (List.drop_sublist _ _), List.isChain_iff_getElem.mpr fun i hi => ?_⟩
    have hi' : k + i + 1 < P.length := by omega
    have h1 : P2[i]'(by omega) = P[k + i]'(by omega) := List.getElem_drop
    have h2 : P2[i + 1]'hi = P[k + (i + 1)]'(by omega) := List.getElem_drop
    rw [h1, h2]
    have hch := List.isChain_iff_getElem.mp hsp.2 (k + i) hi'
    simpa [Nat.add_assoc] using hch
  refine ⟨h1sp, h2sp, h1len, h2len, ⟨h1ne, ?_, ?_⟩, ⟨h2ne, ?_, ?_⟩,
    fun z hz => List.mem_of_mem_take hz, fun z hz => List.mem_of_mem_drop hz, ?_⟩
  · rw [List.head_eq_getElem h1ne, List.head_eq_getElem hPne]; exact List.getElem_take
  · rw [List.getLast_eq_getElem h1ne]
    have hgt : P1[P1.length - 1]'(by omega) = P[P1.length - 1]'(by omega) := List.getElem_take
    rw [hgt]; congr 1; omega
  · rw [List.head_eq_getElem h2ne]
    have hgt : P2[0]'(by omega) = P[k + 0]'(by omega) := List.getElem_drop
    rw [hgt]; simp
  · rw [List.getLast_eq_getElem h2ne, List.getLast_eq_getElem hPne]
    have hgt : P2[P2.length - 1]'(by omega) = P[k + (P2.length - 1)]'(by omega) := List.getElem_drop
    rw [hgt]; congr 1; omega
  · intro z hz1 hz2
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hz1
    obtain ⟨j, hj, hEq⟩ := List.getElem_of_mem hz2
    rw [List.length_dropLast, h1len] at hi
    rw [List.getElem_dropLast] at hEq
    have hg1 : P1[i]'(by omega) = P[i]'(by omega) := List.getElem_take
    have hg2 : P2[j]'hj = P[k + j]'(by omega) := List.getElem_drop
    rw [hg1, hg2] at hEq
    have hinj := List.nodup_iff_injective_getElem.mp hsp.1 (a₁ := ⟨i, by omega⟩) (a₂ := ⟨k + j, by omega⟩) hEq.symm
    have : i = k + j := congrArg Fin.val hinj
    omega

/-- Glue two simple paths `A` (`u → x`) and `B` (`x → v`) sharing ONLY `x` into a simple path `u → v`. -/
lemma glue_simplePaths {G : SimpleGraph V} {A B : List V}
    (hAsp : IsSimplePath G A) (hBsp : IsSimplePath G B)
    (hAne : A ≠ []) (hBne : B ≠ [])
    (hjoin : A.getLast hAne = B.head hBne)
    (hdisj : ∀ z ∈ A.dropLast, z ∉ B) :
    let L := A.dropLast ++ B
    IsSimplePath G L ∧ L.length = A.length + B.length - 1 ∧
    (∃ hne : L ≠ [], L.head hne = A.head hAne ∧ L.getLast hne = B.getLast hBne) ∧
    (∀ z, z ∈ L ↔ z ∈ A ∨ z ∈ B) := by
  intro L
  have hAlen : 1 ≤ A.length := List.length_pos_iff.mpr hAne
  have hBlen : 1 ≤ B.length := List.length_pos_iff.mpr hBne
  have hLlen : L.length = A.length + B.length - 1 := by
    dsimp only [L]; rw [List.length_append, List.length_dropLast]; omega
  have hLne : L ≠ [] := by intro h; rw [h] at hLlen; simp at hLlen; omega
  have hAdl_nd : A.dropLast.Nodup := hAsp.1.sublist (List.dropLast_sublist A)
  have hLnd : L.Nodup := List.nodup_append.mpr ⟨hAdl_nd, hBsp.1, fun x hx y hy hxy => hdisj x hx (hxy ▸ hy)⟩
  have hAdl_len : A.dropLast.length = A.length - 1 := List.length_dropLast
  have hLch : L.IsChain G.Adj := by
    refine List.isChain_iff_getElem.mpr fun i hi => ?_
    dsimp only [L]
    by_cases h1 : i + 1 < A.dropLast.length
    · rw [List.getElem_append_left (by omega), List.getElem_append_left h1,
        List.getElem_dropLast, List.getElem_dropLast]
      exact List.isChain_iff_getElem.mp hAsp.2 i (by omega)
    · by_cases h2 : i < A.dropLast.length
      · have hi_eq : i = A.length - 2 := by omega
        rw [List.getElem_append_left h2, List.getElem_append_right (by omega)]
        rw [List.getElem_dropLast]
        have hidx : i + 1 - A.dropLast.length = 0 := by omega
        simp only [hidx]
        rw [← List.head_eq_getElem hBne, ← hjoin, List.getLast_eq_getElem hAne]
        have hchA := List.isChain_iff_getElem.mp hAsp.2 i (by omega)
        have heq1 : i + 1 = A.length - 1 := by omega
        simpa [heq1] using hchA
      · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
        have hltB : i - A.dropLast.length + 1 < B.length := by dsimp only [L] at hi; rw [List.length_append] at hi; omega
        have hchB := List.isChain_iff_getElem.mp hBsp.2 (i - A.dropLast.length) hltB
        have heq2 : i + 1 - A.dropLast.length = i - A.dropLast.length + 1 := by omega
        exact (by simpa only [heq2] using hchB)
  have hLhd : L.head hLne = A.head hAne := by
    by_cases hA1 : A.length = 1
    · have hdl : A.dropLast = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hhead : A.head hAne = A.getLast hAne := by
        rw [List.head_eq_getElem hAne, List.getLast_eq_getElem hAne]; congr 1; omega
      have hLB : L = B := by dsimp only [L]; rw [hdl, List.nil_append]
      rw [hhead, hjoin]; simp only [hLB]
    · have hdlne : A.dropLast ≠ [] := fun h => by rw [h] at hAdl_len; simp at hAdl_len; omega
      dsimp only [L]; rw [List.head_append_of_ne_nil hdlne, List.head_eq_getElem hdlne, List.head_eq_getElem hAne, List.getElem_dropLast]
  have hLlast : L.getLast hLne = B.getLast hBne := by
    dsimp only [L]; exact List.getLast_append_of_ne_nil _ hBne
  have hLmem : ∀ z, z ∈ L ↔ z ∈ A ∨ z ∈ B := fun z => by
    dsimp only [L]; rw [List.mem_append]
    constructor
    · rintro (h | h); exact Or.inl (List.mem_of_mem_dropLast h); exact Or.inr h
    · rintro (hA | hB)
      · by_cases hlast : z = A.getLast hAne
        · exact Or.inr (hlast ▸ hjoin ▸ List.head_mem hBne)
        · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hA
          have hne : i ≠ A.length - 1 := fun h => hlast (by rw [List.getLast_eq_getElem hAne]; simp [h])
          have hlt : i < A.dropLast.length := by omega
          have heq : A.dropLast[i]'hlt = A[i]'hi := List.getElem_dropLast hlt
          exact Or.inl (heq ▸ List.getElem_mem hlt)
      · exact Or.inr hB
  exact ⟨⟨hLnd, hLch⟩, hLlen, ⟨hLne, hLhd, hLlast⟩, hLmem⟩

/-- Close two internally vertex-disjoint simple paths `R1, R2` (`u → v`, at least one of length `≥ 3`)
    in `H` into a cycle `C` of length `R1.length + R2.length - 2` whose image equals `R1 ∪ R2`. -/
lemma close_two_paths_to_cycle [DecidableEq V] {G : SimpleGraph V} {H : Finset V}
    {R1 R2 : List V} (h1sp : IsSimplePath G R1) (h2sp : IsSimplePath G R2)
    (h1mem : ∀ z ∈ R1, z ∈ H) (h2mem : ∀ z ∈ R2, z ∈ H)
    (h1len : 2 ≤ R1.length) (h2len : 2 ≤ R2.length) (hsum3 : 5 ≤ R1.length + R2.length)
    (h1ne : R1 ≠ []) (h2ne : R2 ≠ [])
    (hhd : R1.head h1ne = R2.head h2ne) (hlast : R1.getLast h1ne = R2.getLast h2ne)
    (hdisj : ∀ z ∈ R1, z ∈ R2 → z = R1.head h1ne ∨ z = R1.getLast h1ne) :
    let L := R1.length + R2.length - 2
    ∃ C : Fin L → V, Function.Injective C ∧ (∀ i, C i ∈ H) ∧
      (∀ i : Fin L, G.Adj (C i) (C ⟨(i.val + 1) % L, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)) ∧
      Finset.univ.image C = R1.toFinset ∪ R2.toFinset := by
  intro L
  let B := R2.reverse.dropLast
  have hR2rev_sp : IsSimplePath G R2.reverse := h2sp.reverse
  have hR2rev_ne : R2.reverse ≠ [] := List.reverse_ne_nil_iff.mpr h2ne
  let A := R1.dropLast
  let cyc := A ++ B
  have hAlen : A.length = R1.length - 1 := List.length_dropLast
  have hBlen : B.length = R2.length - 1 := by dsimp only [B]; rw [List.length_dropLast, List.length_reverse]
  have hclen : cyc.length = L := by dsimp only [cyc, L]; rw [List.length_append, hAlen, hBlen]; omega
  have hdisjAB : ∀ x ∈ A, ∀ y ∈ B, x ≠ y := by
    intro x hxA y hyB hxy
    subst hxy
    have hxR1 : x ∈ R1 := List.mem_of_mem_dropLast hxA
    have hxR2 : x ∈ R2 := List.mem_reverse.mp (List.mem_of_mem_dropLast hyB)
    rcases hdisj x hxR1 hxR2 with hhd' | hlast'
    · -- `x = R1.head = R2.head = R2.reverse.getLast`, impossible in `B = R2.reverse.dropLast`!
      obtain ⟨j, hj, hEq⟩ := List.getElem_of_mem hyB
      rw [List.getElem_dropLast] at hEq
      have hj' : j < R2.reverse.length - 1 := by rw [List.length_dropLast] at hj; omega
      have hlast_eq : R2.reverse[R2.reverse.length - 1]'(by simp; omega) = R1.head h1ne := by
        rw [← List.getLast_eq_getElem hR2rev_ne, List.getLast_reverse, hhd]
      have hinj := List.nodup_iff_injective_getElem.mp hR2rev_sp.1
        (a₁ := ⟨j, by omega⟩) (a₂ := ⟨R2.reverse.length - 1, by simp; omega⟩) (hEq.trans (hhd'.trans hlast_eq.symm))
      have : j = R2.reverse.length - 1 := congrArg Fin.val hinj; omega
    · -- `x = R1.getLast`, impossible in `A = R1.dropLast`!
      obtain ⟨i, hi, hEq⟩ := List.getElem_of_mem hxA
      rw [List.getElem_dropLast] at hEq
      have hi' : i < R1.length - 1 := by rw [List.length_dropLast] at hi; omega
      have hinj := List.nodup_iff_injective_getElem.mp h1sp.1
        (a₁ := ⟨i, by omega⟩) (a₂ := ⟨R1.length - 1, by omega⟩)
        (hEq.trans (hlast'.trans (List.getLast_eq_getElem h1ne)))
      have : i = R1.length - 1 := congrArg Fin.val hinj; omega
  have hcyc_nd : cyc.Nodup := List.nodup_append.mpr
    ⟨h1sp.1.sublist (List.dropLast_sublist _), hR2rev_sp.1.sublist (List.dropLast_sublist _), hdisjAB⟩
  let C : Fin L → V := fun i => cyc[i.val]'(by omega)
  refine ⟨C, ?_, ?_, ?_, ?_⟩
  · intro i j hEq
    have hinj := List.nodup_iff_injective_getElem.mp hcyc_nd
      (a₁ := ⟨i.val, by omega⟩) (a₂ := ⟨j.val, by omega⟩) hEq
    exact Fin.ext (congrArg (Fin.val (n := cyc.length)) hinj)
  · intro i
    rcases List.mem_append.mp (List.getElem_mem (show i.val < cyc.length by omega)) with hA | hB
    · exact h1mem _ (List.mem_of_mem_dropLast hA)
    · exact h2mem _ (List.mem_reverse.mp (List.mem_of_mem_dropLast hB))
  · intro i
    dsimp only [C]
    by_cases h1 : i.val + 1 < A.length
    · have hmod : (i.val + 1) % L = i.val + 1 := Nat.mod_eq_of_lt (by omega)
      simp only [hmod, cyc]
      rw [List.getElem_append_left (by omega), List.getElem_append_left h1, List.getElem_dropLast, List.getElem_dropLast]
      exact List.isChain_iff_getElem.mp h1sp.2 i.val (by omega)
    · by_cases h2 : i.val < A.length
      · have hmod : (i.val + 1) % L = i.val + 1 := Nat.mod_eq_of_lt (by omega)
        simp only [hmod, cyc]
        rw [List.getElem_append_left h2, List.getElem_append_right (by omega), List.getElem_dropLast]
        have hidx0 : i.val + 1 - A.length = 0 := by omega
        simp only [hidx0]
        rw [List.getElem_dropLast, ← List.head_eq_getElem hR2rev_ne, List.head_reverse, ← hlast, List.getLast_eq_getElem h1ne]
        have hch := List.isChain_iff_getElem.mp h1sp.2 i.val (by omega)
        have hi_eq : i.val + 1 = R1.length - 1 := by omega
        simpa [hi_eq] using hch
      · by_cases h3 : i.val + 1 < L
        · have hmod : (i.val + 1) % L = i.val + 1 := Nat.mod_eq_of_lt h3
          simp only [hmod, cyc]
          rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega),
            List.getElem_dropLast, List.getElem_dropLast]
          have hch := List.isChain_iff_getElem.mp hR2rev_sp.2 (i.val - A.length) (by simp; omega)
          have heq : i.val + 1 - A.length = i.val - A.length + 1 := by omega
          simpa [heq] using hch
        · have hmod : (i.val + 1) % L = 0 := by
            have hEqL : i.val + 1 = L := by omega
            rw [hEqL, Nat.mod_self]
          simp only [hmod, cyc]
          rw [List.getElem_append_right (by omega), List.getElem_append_left (by omega),
            List.getElem_dropLast, List.getElem_dropLast]
          rw [← List.head_eq_getElem h1ne, hhd, ← List.getLast_reverse (l := R2) (by exact hR2rev_ne),
            List.getLast_eq_getElem hR2rev_ne]
          have hch := List.isChain_iff_getElem.mp hR2rev_sp.2 (i.val - A.length) (by simp; omega)
          have heq : i.val - A.length + 1 = R2.reverse.length - 1 := by simp; omega
          simpa [heq] using hch
  · ext z
    simp only [mem_image, mem_univ, true_and, mem_union, List.mem_toFinset]
    constructor
    · rintro ⟨i, rfl⟩
      rcases List.mem_append.mp (List.getElem_mem (show i.val < cyc.length by omega)) with hA | hB
      · exact Or.inl (List.mem_of_mem_dropLast hA)
      · exact Or.inr (List.mem_reverse.mp (List.mem_of_mem_dropLast hB))
    · rintro (hR1 | hR2)
      · by_cases hlast' : z = R1.getLast h1ne
        · refine ⟨⟨A.length, by omega⟩, ?_⟩
          dsimp only [C, cyc]; rw [List.getElem_append_right le_rfl]
          simp only [Nat.sub_self]; dsimp only [B]
          rw [List.getElem_dropLast, ← List.head_eq_getElem hR2rev_ne, List.head_reverse, ← hlast, hlast']
        · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hR1
          have hiA : i < A.length := by
            rw [hAlen]; by_contra hge
            exact hlast' (by rw [List.getLast_eq_getElem h1ne]; congr 1; omega)
          refine ⟨⟨i, by omega⟩, ?_⟩
          dsimp only [C, cyc]; rw [List.getElem_append_left hiA, List.getElem_dropLast]
      · by_cases hhd' : z = R2.head h2ne
        · refine ⟨⟨0, by omega⟩, ?_⟩
          dsimp only [C, cyc]; rw [List.getElem_append_left (by omega), List.getElem_dropLast,
            ← List.head_eq_getElem h1ne, hhd, hhd']
        · have hzrev : z ∈ R2.reverse := List.mem_reverse.mpr hR2
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hzrev
          have hrl : R2.reverse.length = R2.length := List.length_reverse
          have hjB : j < B.length := by
            rw [hBlen]; by_contra hge
            have hlast_rev : R2.reverse[j]'hj = R2.head h2ne := by
              rw [← List.getLast_reverse (l := R2) hR2rev_ne, List.getLast_eq_getElem hR2rev_ne]
              congr 1; omega
            exact hhd' hlast_rev
          refine ⟨⟨A.length + j, by omega⟩, ?_⟩
          dsimp only [C, cyc]; rw [List.getElem_append_right (by omega)]
          simp only [Nat.add_sub_cancel_left]; dsimp only [B]; rw [List.getElem_dropLast]

/-- **Reusable Three-Path Crossing Cycle Builder:**
    Given two endpoints `u ≠ v ∈ H` and three internally vertex-disjoint simple paths `P1, P2, P3`
    from `u` to `v` in `H` (`P_k.length ≥ 3`) with strict interiors `I1, I2, I3`, if there is ANY
    simple path `Q` inside `(H.erase u).erase v` from `I1` to `I2` whose strict interior avoids
    `I1 ∪ I2 ∪ I3`, then there exists a simple cycle `C` in `H` of length
    `L ≥ (P3.length - 1) + (P1.length - 1 + (P2.length - 1) + 3) / 2`
    containing ALL vertices of `P3` and at least one vertex of `I1` and `I2`! -/
lemma three_paths_crossing_cycle [DecidableEq V] {G : SimpleGraph V} {H : Finset V}
    {u v : V} (_huv : u ≠ v)
    {P1 P2 P3 : List V}
    (h1sp : IsSimplePath G P1) (h2sp : IsSimplePath G P2) (h3sp : IsSimplePath G P3)
    (h1mem : ∀ z ∈ P1, z ∈ H) (h2mem : ∀ z ∈ P2, z ∈ H) (h3mem : ∀ z ∈ P3, z ∈ H)
    (h1len : 3 ≤ P1.length) (h2len : 3 ≤ P2.length) (h3len : 3 ≤ P3.length)
    (h1ne : P1 ≠ []) (h2ne : P2 ≠ []) (h3ne : P3 ≠ [])
    (h1ends : P1.head h1ne = u ∧ P1.getLast h1ne = v)
    (h2ends : P2.head h2ne = u ∧ P2.getLast h2ne = v)
    (h3ends : P3.head h3ne = u ∧ P3.getLast h3ne = v)
    (hd12 : ∀ z ∈ P1, z ∈ P2 → z = u ∨ z = v)
    (hd13 : ∀ z ∈ P1, z ∈ P3 → z = u ∨ z = v)
    (hd23 : ∀ z ∈ P2, z ∈ P3 → z = u ∨ z = v)
    {Q : List V} (hQsp : IsSimplePath G Q) (hQmem : ∀ z ∈ Q, z ∈ (H.erase u).erase v)
    (hQlen : 2 ≤ Q.length) (hQne : Q ≠ [])
    (hQhd : Q.head hQne ∈ P1) (hQlast : Q.getLast hQne ∈ P2)
    (hQint : ∀ k : Fin Q.length, 0 < k.val → k.val + 1 < Q.length →
      Q[k] ∉ P1 ∧ Q[k] ∉ P2 ∧ Q[k] ∉ P3) :
    ∃ L : ℕ, ∃ C : Fin L → V,
      (P3.length - 1) + ((P1.length - 1) + (P2.length - 1) + 3) / 2 ≤ L ∧
      Function.Injective C ∧ (∀ i, C i ∈ H) ∧
      (∀ i : Fin L, G.Adj (C i) (C ⟨(i.val + 1) % L, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)) ∧
      (∀ z ∈ P3, z ∈ Finset.univ.image C) ∧
      (Q.head hQne ∈ Finset.univ.image C) ∧ (Q.getLast hQne ∈ Finset.univ.image C) := by
  have hQnuv : ∀ z ∈ Q, z ≠ u ∧ z ≠ v := fun z hz => by
    have h := hQmem z hz
    exact ⟨(mem_erase.mp (mem_erase.mp h).2).1, (mem_erase.mp h).1⟩
  have hQhd_nuv := hQnuv _ (List.head_mem hQne)
  have hQlast_nuv := hQnuv _ (List.getLast_mem hQne)
  -- Locate `x = Q.head` inside `P1` at strict index `k1`, and `y = Q.getLast` inside `P2` at strict index `k2`.
  obtain ⟨k1, hk1_lt, hk1_eq⟩ := List.getElem_of_mem hQhd
  obtain ⟨k2, hk2_lt, hk2_eq⟩ := List.getElem_of_mem hQlast
  have hk1_0 : 0 < k1 := by
    by_contra h0; have : k1 = 0 := by omega
    subst this; rw [← List.head_eq_getElem h1ne, h1ends.1] at hk1_eq
    exact hQhd_nuv.1 hk1_eq.symm
  have hk1_hi : k1 + 1 < P1.length := by
    by_contra hhi; have : k1 = P1.length - 1 := by omega
    subst this; rw [← List.getLast_eq_getElem h1ne, h1ends.2] at hk1_eq
    exact hQhd_nuv.2 hk1_eq.symm
  have hk2_0 : 0 < k2 := by
    by_contra h0; have : k2 = 0 := by omega
    subst this; rw [← List.head_eq_getElem h2ne, h2ends.1] at hk2_eq
    exact hQlast_nuv.1 hk2_eq.symm
  have hk2_hi : k2 + 1 < P2.length := by
    by_contra hhi; have : k2 = P2.length - 1 := by omega
    subst this; rw [← List.getLast_eq_getElem h2ne, h2ends.2] at hk2_eq
    exact hQlast_nuv.2 hk2_eq.symm
  have hQ_avoid_P3 : ∀ z ∈ Q, z ∉ P3 := fun z hzQ hzP3 => by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hzQ
    by_cases hj0 : j = 0
    · subst hj0; rw [← List.head_eq_getElem hQne] at hzP3
      rcases hd13 _ hQhd hzP3 with h | h; exact hQhd_nuv.1 h; exact hQhd_nuv.2 h
    · by_cases hjl : j + 1 = Q.length
      · have heq : Q[j]'hj = Q.getLast hQne := by rw [List.getLast_eq_getElem hQne]; congr 1; omega
        rw [heq] at hzP3
        rcases hd23 _ hQlast hzP3 with h | h; exact hQlast_nuv.1 h; exact hQlast_nuv.2 h
      · exact (hQint ⟨j, hj⟩ (by dsimp only; omega) (by dsimp only; omega)).2.2 hzP3
  have hQ_hit_P1 : ∀ z ∈ Q, z ∈ P1 → z = Q.head hQne := fun z hzQ hzP1 => by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hzQ
    by_cases hj0 : j = 0
    · subst hj0; rw [← List.head_eq_getElem hQne]
    · by_cases hjl : j + 1 = Q.length
      · have heq : Q[j]'hj = Q.getLast hQne := by rw [List.getLast_eq_getElem hQne]; congr 1; omega
        rw [heq] at hzP1
        rcases hd12 _ hzP1 hQlast with h | h; exact (hQlast_nuv.1 h).elim; exact (hQlast_nuv.2 h).elim
      · exact ((hQint ⟨j, hj⟩ (by dsimp only; omega) (by dsimp only; omega)).1 hzP1).elim
  have hQ_hit_P2 : ∀ z ∈ Q, z ∈ P2 → z = Q.getLast hQne := fun z hzQ hzP2 => by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hzQ
    by_cases hj0 : j = 0
    · subst hj0; rw [← List.head_eq_getElem hQne] at hzP2
      rcases hd12 _ hQhd hzP2 with h | h; exact (hQhd_nuv.1 h).elim; exact (hQhd_nuv.2 h).elim
    · by_cases hjl : j + 1 = Q.length
      · rw [List.getLast_eq_getElem hQne]; congr 1; omega
      · exact ((hQint ⟨j, hj⟩ (by dsimp only; omega) (by dsimp only; omega)).2.1 hzP2).elim
  -- Split `P1` at `k1` (`A1 : u → x`, `B1 : x → v`) and `P2` at `k2` (`A2 : u → y`, `B2 : y → v`).
  obtain ⟨hA1sp, hB1sp, hA1len, hB1len, ⟨hA1ne, hA1hd, hA1last⟩, ⟨hB1ne, hB1hd, hB1last⟩, hA1sub, hB1sub, hA1B1⟩ :=
    split_simplePath_at h1sp hk1_0 hk1_hi
  obtain ⟨hA2sp, hB2sp, hA2len, hB2len, ⟨hA2ne, hA2hd, hA2last⟩, ⟨hB2ne, hB2hd, hB2last⟩, hA2sub, hB2sub, hA2B2⟩ :=
    split_simplePath_at h2sp hk2_0 hk2_hi
  -- Route 1: `A1 ++ Q ++ B2` (length `k1 + (Q.length - 1) + (P2.length - 1 - k2)`).
  -- Route 2: `A2 ++ Q.reverse ++ B1` (length `k2 + (Q.length - 1) + (P1.length - 1 - k1)`).
  -- Choose whichever route is longer!
  have hQmemH : ∀ z ∈ Q, z ∈ H := fun z hz => (mem_erase.mp (mem_erase.mp (hQmem z hz)).2).2
  by_cases hcmp : k1 + (P2.length - k2) ≥ k2 + (P1.length - k1)
  · -- Route 1: `M1 = A1.dropLast ++ Q`, then `R1 = M1.dropLast ++ B2`.
    have hA1_dl_notQ : ∀ z ∈ (P1.take (k1 + 1)).dropLast, z ∉ Q := fun z hz hzQ => by
      have hz1 := hA1sub z (List.mem_of_mem_dropLast hz)
      have hEq := hQ_hit_P1 z hzQ hz1
      exact hA1B1 z hz (hEq ▸ hk1_eq ▸ hB1hd ▸ List.head_mem hB1ne)
    obtain ⟨hM1sp, hM1len, ⟨hM1ne, hM1hd, hM1last⟩, hM1mem⟩ :=
      glue_simplePaths hA1sp hQsp hA1ne hQne (hA1last.trans hk1_eq) hA1_dl_notQ
    have hM1_dl_notB2 : ∀ z ∈ ((P1.take (k1 + 1)).dropLast ++ Q).dropLast, z ∉ P2.drop k2 := fun z hz hzB2 => by
      have hzM1 := List.mem_of_mem_dropLast hz
      rcases (hM1mem z).mp hzM1 with hzA1 | hzQ
      · rcases hd12 z (hA1sub z hzA1) (hB2sub z hzB2) with hzu | hzv
        · exact hA2B2 z (by
            have h0 : 0 < (P2.take (k2 + 1)).dropLast.length := by rw [List.length_dropLast, hA2len]; omega
            have heq : (P2.take (k2 + 1)).dropLast[0]'h0 = z := by
              rw [List.getElem_dropLast, ← List.head_eq_getElem hA2ne, hA2hd, h2ends.1, hzu]
            exact heq ▸ List.getElem_mem h0) hzB2
        · -- `v ∈ A1`, impossible since `v = P1.getLast` and `k1 + 1 < P1.length`!
          obtain ⟨i, hi, hEq⟩ := List.getElem_of_mem hzA1
          rw [List.getElem_take] at hEq
          have hinj := List.nodup_iff_injective_getElem.mp h1sp.1
            (a₁ := ⟨i, by omega⟩) (a₂ := ⟨P1.length - 1, by omega⟩)
            (hEq.trans (hzv.trans (h1ends.2.symm.trans (List.getLast_eq_getElem h1ne))))
          have : i = P1.length - 1 := congrArg Fin.val hinj; omega
      · have hEq := hQ_hit_P2 z hzQ (hB2sub z hzB2)
        obtain ⟨i, hi, hgi⟩ := List.getElem_of_mem hz
        rw [List.getElem_dropLast] at hgi
        have hi' : i < ((P1.take (k1 + 1)).dropLast ++ Q).length - 1 := by rw [List.length_dropLast] at hi; omega
        have hinj := List.nodup_iff_injective_getElem.mp hM1sp.1
          (a₁ := ⟨i, by omega⟩) (a₂ := ⟨((P1.take (k1 + 1)).dropLast ++ Q).length - 1, by omega⟩)
          (hgi.trans (hEq.trans (hM1last.symm.trans (List.getLast_eq_getElem hM1ne))))
        have : i = ((P1.take (k1 + 1)).dropLast ++ Q).length - 1 := congrArg Fin.val hinj; omega
    obtain ⟨hR1sp, hR1len, ⟨hR1ne, hR1hd, hR1last⟩, hR1mem⟩ :=
      glue_simplePaths hM1sp hB2sp hM1ne hB2ne (hM1last.trans (hk2_eq.symm.trans hB2hd.symm)) hM1_dl_notB2
    have hR1subH : ∀ z ∈ (((P1.take (k1 + 1)).dropLast ++ Q).dropLast ++ P2.drop k2), z ∈ H := fun z hz => by
      rcases (hR1mem z).mp hz with hzM | hzB2
      · rcases (hM1mem z).mp hzM with hzA1 | hzQ
        · exact h1mem z (hA1sub z hzA1)
        · exact hQmemH z hzQ
      · exact h2mem z (hB2sub z hzB2)
    have hR1_disj_P3 : ∀ z ∈ (((P1.take (k1 + 1)).dropLast ++ Q).dropLast ++ P2.drop k2), z ∈ P3 →
        z = (((P1.take (k1 + 1)).dropLast ++ Q).dropLast ++ P2.drop k2).head hR1ne ∨
        z = (((P1.take (k1 + 1)).dropLast ++ Q).dropLast ++ P2.drop k2).getLast hR1ne := fun z hz hzP3 => by
      rw [hR1hd, hM1hd, hA1hd, h1ends.1, hR1last, hB2last, h2ends.2]
      rcases (hR1mem z).mp hz with hzM | hzB2
      · rcases (hM1mem z).mp hzM with hzA1 | hzQ
        · exact hd13 z (hA1sub z hzA1) hzP3
        · exact (hQ_avoid_P3 z hzQ hzP3).elim
      · exact hd23 z (hB2sub z hzB2) hzP3
    obtain ⟨C, hCinj, hCmem, hCadj, hCim⟩ := close_two_paths_to_cycle hR1sp h3sp hR1subH h3mem
      (by omega) (by omega) (by omega) hR1ne h3ne
      (by rw [hR1hd, hM1hd, hA1hd, h1ends.1, h3ends.1])
      (by rw [hR1last, hB2last, h2ends.2, h3ends.2]) hR1_disj_P3
    refine ⟨_, C, by omega, hCinj, hCmem, hCadj,
      fun z hz => by rw [hCim]; exact mem_union_right _ (List.mem_toFinset.mpr hz),
      by rw [hCim]; exact mem_union_left _ (List.mem_toFinset.mpr ((hR1mem _).mpr (Or.inl ((hM1mem _).mpr (Or.inr (List.head_mem hQne)))))),
      by rw [hCim]; exact mem_union_left _ (List.mem_toFinset.mpr ((hR1mem _).mpr (Or.inr (hk2_eq.symm ▸ hB2hd ▸ List.head_mem hB2ne))))⟩
  · -- Route 2: `M2 = A2.dropLast ++ Q.reverse`, then `R2 = M2.dropLast ++ B1`.
    have hQr_sp := hQsp.reverse
    have hQr_ne : Q.reverse ≠ [] := List.reverse_ne_nil_iff.mpr hQne
    have hQr_hd : Q.reverse.head hQr_ne = Q.getLast hQne := List.head_reverse hQr_ne
    have hQr_last : Q.reverse.getLast hQr_ne = Q.head hQne := List.getLast_reverse hQr_ne
    have hA2_dl_notQr : ∀ z ∈ (P2.take (k2 + 1)).dropLast, z ∉ Q.reverse := fun z hz hzQ => by
      have hz2 := hA2sub z (List.mem_of_mem_dropLast hz)
      have hEq := hQ_hit_P2 z (List.mem_reverse.mp hzQ) hz2
      exact hA2B2 z hz (hEq ▸ hk2_eq ▸ hB2hd ▸ List.head_mem hB2ne)
    obtain ⟨hM2sp, hM2len, ⟨hM2ne, hM2hd, hM2last⟩, hM2mem⟩ :=
      glue_simplePaths hA2sp hQr_sp hA2ne hQr_ne (hA2last.trans (hk2_eq.trans hQr_hd.symm)) hA2_dl_notQr
    have hM2_dl_notB1 : ∀ z ∈ ((P2.take (k2 + 1)).dropLast ++ Q.reverse).dropLast, z ∉ P1.drop k1 := fun z hz hzB1 => by
      have hzM2 := List.mem_of_mem_dropLast hz
      rcases (hM2mem z).mp hzM2 with hzA2 | hzQr
      · rcases hd12 z (hB1sub z hzB1) (hA2sub z hzA2) with hzu | hzv
        · exact hA1B1 z (by
            have h0 : 0 < (P1.take (k1 + 1)).dropLast.length := by rw [List.length_dropLast, hA1len]; omega
            have heq : (P1.take (k1 + 1)).dropLast[0]'h0 = z := by
              rw [List.getElem_dropLast, ← List.head_eq_getElem hA1ne, hA1hd, h1ends.1, hzu]
            exact heq ▸ List.getElem_mem h0) hzB1
        · obtain ⟨i, hi, hEq⟩ := List.getElem_of_mem hzA2
          rw [List.getElem_take] at hEq
          have hinj := List.nodup_iff_injective_getElem.mp h2sp.1
            (a₁ := ⟨i, by omega⟩) (a₂ := ⟨P2.length - 1, by omega⟩)
            (hEq.trans (hzv.trans (h2ends.2.symm.trans (List.getLast_eq_getElem h2ne))))
          have : i = P2.length - 1 := congrArg Fin.val hinj; omega
      · have hEq := hQ_hit_P1 z (List.mem_reverse.mp hzQr) (hB1sub z hzB1)
        obtain ⟨i, hi, hgi⟩ := List.getElem_of_mem hz
        rw [List.getElem_dropLast] at hgi
        have hi' : i < ((P2.take (k2 + 1)).dropLast ++ Q.reverse).length - 1 := by rw [List.length_dropLast] at hi; omega
        have hinj := List.nodup_iff_injective_getElem.mp hM2sp.1
          (a₁ := ⟨i, by omega⟩) (a₂ := ⟨((P2.take (k2 + 1)).dropLast ++ Q.reverse).length - 1, by omega⟩)
          (hgi.trans (hEq.trans (hQr_last.symm.trans (hM2last.symm.trans (List.getLast_eq_getElem hM2ne)))))
        have : i = ((P2.take (k2 + 1)).dropLast ++ Q.reverse).length - 1 := congrArg Fin.val hinj; omega
    obtain ⟨hR2sp, hR2len, ⟨hR2ne, hR2hd, hR2last⟩, hR2mem⟩ :=
      glue_simplePaths hM2sp hB1sp hM2ne hB1ne (hM2last.trans (hQr_last.trans (hk1_eq.symm.trans hB1hd.symm))) hM2_dl_notB1
    have hR2subH : ∀ z ∈ (((P2.take (k2 + 1)).dropLast ++ Q.reverse).dropLast ++ P1.drop k1), z ∈ H := fun z hz => by
      rcases (hR2mem z).mp hz with hzM | hzB1
      · rcases (hM2mem z).mp hzM with hzA2 | hzQr
        · exact h2mem z (hA2sub z hzA2)
        · exact hQmemH z (List.mem_reverse.mp hzQr)
      · exact h1mem z (hB1sub z hzB1)
    have hR2_disj_P3 : ∀ z ∈ (((P2.take (k2 + 1)).dropLast ++ Q.reverse).dropLast ++ P1.drop k1), z ∈ P3 →
        z = (((P2.take (k2 + 1)).dropLast ++ Q.reverse).dropLast ++ P1.drop k1).head hR2ne ∨
        z = (((P2.take (k2 + 1)).dropLast ++ Q.reverse).dropLast ++ P1.drop k1).getLast hR2ne := fun z hz hzP3 => by
      rw [hR2hd, hM2hd, hA2hd, h2ends.1, hR2last, hB1last, h1ends.2]
      rcases (hR2mem z).mp hz with hzM | hzB1
      · rcases (hM2mem z).mp hzM with hzA2 | hzQr
        · exact hd23 z (hA2sub z hzA2) hzP3
        · exact (hQ_avoid_P3 z (List.mem_reverse.mp hzQr) hzP3).elim
      · exact hd13 z (hB1sub z hzB1) hzP3
    have hQrev_len : Q.reverse.length = Q.length := List.length_reverse
    obtain ⟨C, hCinj, hCmem, hCadj, hCim⟩ := close_two_paths_to_cycle hR2sp h3sp hR2subH h3mem
      (by omega) (by omega) (by omega) hR2ne h3ne
      (by rw [hR2hd, hM2hd, hA2hd, h2ends.1, h3ends.1])
      (by rw [hR2last, hB1last, h1ends.2, h3ends.2]) hR2_disj_P3
    refine ⟨_, C, by omega, hCinj, hCmem, hCadj,
      fun z hz => by rw [hCim]; exact mem_union_right _ (List.mem_toFinset.mpr hz),
      by rw [hCim]; exact mem_union_left _ (List.mem_toFinset.mpr ((hR2mem _).mpr (Or.inr (hk1_eq.symm ▸ hB1hd ▸ List.head_mem hB1ne)))),
      by rw [hCim]; exact mem_union_left _ (List.mem_toFinset.mpr ((hR2mem _).mpr (Or.inl ((hM2mem _).mpr (Or.inr (List.mem_reverse.mpr (List.getLast_mem hQne)))))))⟩

/-- Helper: given three internally disjoint simple paths `P1, P2, P3` from `u` to `v` in `H`
    with strict interiors `I1, I2, I3` (`|I1| ≥ 3, |I2| ≥ 4, |I3| ≥ 5` or all `≥ 4`), if no
    simple path in `(H.erase u).erase v` between two distinct interiors avoiding all three interiors
    internally exists, then `False` (via `ctx.contra_of_three_R_groups_del2`). -/
lemma contra_of_three_separated_paths [DecidableEq V]
    {R B G : SimpleGraph V} [DecidableRel R.Adj] [DecidableRel B.Adj] [DecidableRel G.Adj]
    {A1 A2 A3 H : Finset V} {Small : V → Finset V}
    (ctx : T874ShortCtx R B G A1 A2 A3 H Small)
    {u v : V} (huH : u ∈ H) (hvH : v ∈ H) (huv : u ≠ v)
    {I1 I2 I3 : Finset V}
    (h1sub : I1 ⊆ (H.erase u).erase v) (h2sub : I2 ⊆ (H.erase u).erase v) (h3sub : I3 ⊆ (H.erase u).erase v)
    (hd12 : Disjoint I1 I2) (hd13 : Disjoint I1 I3) (hd23 : Disjoint I2 I3)
    (hsz : (3 ≤ I1.card ∧ 4 ≤ I2.card ∧ 5 ≤ I3.card) ∨ (4 ≤ I1.card ∧ 4 ≤ I2.card ∧ 4 ≤ I3.card))
    (hno_link : ∀ Q : List V, IsSimplePath G Q → (∀ z ∈ Q, z ∈ (H.erase u).erase v) →
      2 ≤ Q.length → ∀ hne : Q ≠ [],
      (∀ k : Fin Q.length, 0 < k.val → k.val + 1 < Q.length → Q[k] ∉ I1 ∧ Q[k] ∉ I2 ∧ Q[k] ∉ I3) →
      ¬ ((Q.head hne ∈ I1 ∧ Q.getLast hne ∈ I2) ∨
         (Q.head hne ∈ I1 ∧ Q.getLast hne ∈ I3) ∨
         (Q.head hne ∈ I2 ∧ Q.getLast hne ∈ I3))) :
    False := by
  let Huv := (H.erase u).erase v
  -- First show no path in `Huv` connects distinct `I_r` and `I_s` (by trimming any such walk!).
  have hno_reach : ∀ x y : V, reachableIn G Huv x y →
      ¬ ((x ∈ I1 ∧ y ∈ I2) ∨ (x ∈ I1 ∧ y ∈ I3) ∨ (x ∈ I2 ∧ y ∈ I3)) := by
    intro x y hreach hpair
    obtain ⟨P, hPsp, hPmem, hPne, hPhd, hPlast⟩ := hreach
    -- Among all simple paths in `Huv` connecting distinct sets in `{I1, I2, I3}`, pick one of minimum length!
    let S := (Finset.Icc 2 Huv.card).filter fun m =>
      ∃ Q : List V, IsSimplePath G Q ∧ (∀ z ∈ Q, z ∈ Huv) ∧ Q.length = m ∧
        ∃ hq : Q ≠ [],
          (Q.head hq ∈ I1 ∧ Q.getLast hq ∈ I2) ∨ (Q.head hq ∈ I2 ∧ Q.getLast hq ∈ I1) ∨
          (Q.head hq ∈ I1 ∧ Q.getLast hq ∈ I3) ∨ (Q.head hq ∈ I3 ∧ Q.getLast hq ∈ I1) ∨
          (Q.head hq ∈ I2 ∧ Q.getLast hq ∈ I3) ∨ (Q.head hq ∈ I3 ∧ Q.getLast hq ∈ I2)
    have hPlen2 : 2 ≤ P.length := by
      have hne' : x ≠ y := by
        rcases hpair with ⟨h1, h2⟩ | ⟨h1, h3⟩ | ⟨h2, h3⟩
        · exact fun h => Finset.disjoint_left.mp hd12 h1 (h ▸ h2)
        · exact fun h => Finset.disjoint_left.mp hd13 h1 (h ▸ h3)
        · exact fun h => Finset.disjoint_left.mp hd23 h2 (h ▸ h3)
      by_contra hlt
      have h1 : P.length = 1 := by have := List.length_pos_iff.mpr hPne; omega
      have : P.head hPne = P.getLast hPne := by
        rw [List.head_eq_getElem hPne, List.getLast_eq_getElem hPne]; congr 1; omega
      rw [hPhd, hPlast] at this; exact hne' this
    have hPcard : P.length ≤ Huv.card := by
      rw [← List.toFinset_card_of_nodup hPsp.1]
      exact card_le_card fun z hz => hPmem z (List.mem_toFinset.mp hz)
    have hSne : S.Nonempty := ⟨P.length, mem_filter.mpr ⟨mem_Icc.mpr ⟨hPlen2, hPcard⟩,
      P, hPsp, hPmem, rfl, hPne, by
        rw [hPhd, hPlast]
        rcases hpair with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))⟩⟩
    let m0 := S.min' hSne
    have hm0_mem := mem_filter.mp (min'_mem S hSne)
    have hm0_ge2 : 2 ≤ m0 := (mem_Icc.mp hm0_mem.1).1
    obtain ⟨Q, hQsp, hQmem, hQlen, hQne, hQends⟩ := hm0_mem.2
    -- By minimality of `m0`, no strict internal vertex of `Q` lies in `I1 ∪ I2 ∪ I3`!
    have hQint : ∀ k : Fin Q.length, 0 < k.val → k.val + 1 < Q.length →
        Q[k] ∉ I1 ∧ Q[k] ∉ I2 ∧ Q[k] ∉ I3 := by
      intro k hk0 hkl
      obtain ⟨h1sp, h2sp, h1len, h2len, ⟨h1ne, h1hd, h1last⟩, ⟨h2ne, h2hd, h2last⟩, h1sub', h2sub', _⟩ :=
        split_simplePath_at hQsp hk0 hkl
      have hbad : ∀ (a b : V), (a ∈ I1 ∧ b ∈ I2) ∨ (a ∈ I2 ∧ b ∈ I1) ∨
          (a ∈ I1 ∧ b ∈ I3) ∨ (a ∈ I3 ∧ b ∈ I1) ∨ (a ∈ I2 ∧ b ∈ I3) ∨ (a ∈ I3 ∧ b ∈ I2) →
          (∀ z ∈ I1 ∪ I2 ∪ I3, z = Q[k] →
            ((a ∈ I1 ∧ z ∈ I2) ∨ (a ∈ I2 ∧ z ∈ I1) ∨ (a ∈ I1 ∧ z ∈ I3) ∨ (a ∈ I3 ∧ z ∈ I1) ∨ (a ∈ I2 ∧ z ∈ I3) ∨ (a ∈ I3 ∧ z ∈ I2)) ∨
            ((z ∈ I1 ∧ b ∈ I2) ∨ (z ∈ I2 ∧ b ∈ I1) ∨ (z ∈ I1 ∧ b ∈ I3) ∨ (z ∈ I3 ∧ b ∈ I1) ∨ (z ∈ I2 ∧ b ∈ I3) ∨ (z ∈ I3 ∧ b ∈ I2))) := by
        intro a b hab z hz _
        rcases mem_union.mp hz with hz12 | hz3
        · rcases mem_union.mp hz12 with hz1 | hz2
          · rcases hab with ⟨_, hb2⟩ | ⟨ha2, _⟩ | ⟨_, hb3⟩ | ⟨ha3, _⟩ | ⟨ha2, _⟩ | ⟨ha3, _⟩
            · exact Or.inr (Or.inl ⟨hz1, hb2⟩)
            · exact Or.inl (Or.inr (Or.inl ⟨ha2, hz1⟩))
            · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hz1, hb3⟩)))
            · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨ha3, hz1⟩))))
            · exact Or.inl (Or.inr (Or.inl ⟨ha2, hz1⟩))
            · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨ha3, hz1⟩))))
          · rcases hab with ⟨ha1, _⟩ | ⟨_, hb1⟩ | ⟨ha1, _⟩ | ⟨ha3, _⟩ | ⟨_, hb3⟩ | ⟨ha3, _⟩
            · exact Or.inl (Or.inl ⟨ha1, hz2⟩)
            · exact Or.inr (Or.inr (Or.inl ⟨hz2, hb1⟩))
            · exact Or.inl (Or.inl ⟨ha1, hz2⟩)
            · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨ha3, hz2⟩)))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hz2, hb3⟩)))))
            · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨ha3, hz2⟩)))))
        · rcases hab with ⟨ha1, _⟩ | ⟨ha2, _⟩ | ⟨ha1, _⟩ | ⟨_, hb1⟩ | ⟨ha2, _⟩ | ⟨_, hb2⟩
          · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨ha1, hz3⟩)))
          · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ha2, hz3⟩)))))
          · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨ha1, hz3⟩)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hz3, hb1⟩))))
          · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ha2, hz3⟩)))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hz3, hb2⟩)))))
      have hnotU : Q[k] ∉ I1 ∪ I2 ∪ I3 := fun hmem => by
        rcases hbad (Q.head hQne) (Q.getLast hQne) hQends Q[k] hmem rfl with hL1 | hL2
        · have hmem1 : (Q.take (k.val + 1)).length ∈ S := mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,
            by rw [← List.toFinset_card_of_nodup h1sp.1]; exact card_le_card fun z hz => hQmem z (h1sub' z (List.mem_toFinset.mp hz))⟩,
            Q.take (k.val + 1), h1sp, fun z hz => hQmem z (h1sub' z hz), rfl, h1ne, by rw [h1hd, h1last]; exact hL1⟩
          have := min'_le S _ hmem1; omega
        · have hmem2 : (Q.drop k.val).length ∈ S := mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,
            by rw [← List.toFinset_card_of_nodup h2sp.1]; exact card_le_card fun z hz => hQmem z (h2sub' z (List.mem_toFinset.mp hz))⟩,
            Q.drop k.val, h2sp, fun z hz => hQmem z (h2sub' z hz), rfl, h2ne, by rw [h2hd, h2last]; exact hL2⟩
          have := min'_le S _ hmem2; omega
      exact ⟨fun h => hnotU (mem_union_left _ (mem_union_left _ h)),
        fun h => hnotU (mem_union_left _ (mem_union_right _ h)),
        fun h => hnotU (mem_union_right _ h)⟩
    have hQr_int : ∀ k : Fin Q.reverse.length, 0 < k.val → k.val + 1 < Q.reverse.length →
        Q.reverse[k] ∉ I1 ∧ Q.reverse[k] ∉ I2 ∧ Q.reverse[k] ∉ I3 := by
      intro k hk0 hkl
      have hk' : k.val < Q.length := by simpa using k.isLt
      change Q.reverse[k.val]'k.isLt ∉ I1 ∧ _
      rw [List.getElem_reverse]
      simpa using hQint ⟨Q.length - 1 - k.val, by omega⟩ (by dsimp only; simp at hkl; omega) (by dsimp only; omega)
    have hQr_ne : Q.reverse ≠ [] := List.reverse_ne_nil_iff.mpr hQne
    rcases hQends with h12 | h21 | h13 | h31 | h23 | h32
    · exact hno_link Q hQsp hQmem (by omega) hQne hQint (Or.inl h12)
    · exact hno_link Q.reverse hQsp.reverse (fun z hz => hQmem z (List.mem_reverse.mp hz)) (by simp; omega)
        hQr_ne hQr_int (Or.inl (by rw [List.head_reverse, List.getLast_reverse]; exact ⟨h21.2, h21.1⟩))
    · exact hno_link Q hQsp hQmem (by omega) hQne hQint (Or.inr (Or.inl h13))
    · exact hno_link Q.reverse hQsp.reverse (fun z hz => hQmem z (List.mem_reverse.mp hz)) (by simp; omega)
        hQr_ne hQr_int (Or.inr (Or.inl (by rw [List.head_reverse, List.getLast_reverse]; exact ⟨h31.2, h31.1⟩)))
    · exact hno_link Q hQsp hQmem (by omega) hQne hQint (Or.inr (Or.inr h23))
    · exact hno_link Q.reverse hQsp.reverse (fun z hz => hQmem z (List.mem_reverse.mp hz)) (by simp; omega)
        hQr_ne hQr_int (Or.inr (Or.inr (by rw [List.head_reverse, List.getLast_reverse]; exact ⟨h32.2, h32.1⟩)))
  -- Grow `I1, I2, I3` to unions of `G[Huv]`-components meeting them!
  let G1 := (componentsIn G Huv).filter (fun J => (J ∩ I1).Nonempty) |>.biUnion id
  let G2 := (componentsIn G Huv).filter (fun J => (J ∩ I2).Nonempty) |>.biUnion id
  let G3 := (componentsIn G Huv).filter (fun J => (J ∩ I3).Nonempty) |>.biUnion id
  have hGsub : ∀ (I : Finset V), I ⊆ Huv →
      I ⊆ ((componentsIn G Huv).filter (fun J => (J ∩ I).Nonempty)).biUnion id ∧
      ((componentsIn G Huv).filter (fun J => (J ∩ I).Nonempty)).biUnion id ⊆ Huv := fun I hI => by
    refine ⟨fun x hx => mem_biUnion.mpr ⟨compIn G Huv x, mem_filter.mpr ⟨mem_image.mpr ⟨x, hI hx, rfl⟩,
      ⟨x, mem_inter.mpr ⟨mem_compIn_self (hI hx), hx⟩⟩⟩, mem_compIn_self (hI hx)⟩,
      fun x hx => by obtain ⟨J, hJ, hxJ⟩ := mem_biUnion.mp hx; exact componentsIn_subset (mem_filter.mp hJ).1 hxJ⟩
  have hGno_out : ∀ (I : Finset V) (a b : V),
      a ∈ ((componentsIn G Huv).filter (fun J => (J ∩ I).Nonempty)).biUnion id →
      b ∈ Huv → G.Adj a b →
      b ∈ ((componentsIn G Huv).filter (fun J => (J ∩ I).Nonempty)).biUnion id := fun I a b ha hb hadj => by
    obtain ⟨J, hJ, haJ⟩ := mem_biUnion.mp ha
    exact mem_biUnion.mpr ⟨J, hJ, componentsIn_no_edge_out (mem_filter.mp hJ).1 haJ hb hadj⟩
  have hGdisj : ∀ (Ia Ib : Finset V),
      (∀ x y, reachableIn G Huv x y → ¬ (x ∈ Ia ∧ y ∈ Ib)) →
      Disjoint (((componentsIn G Huv).filter (fun J => (J ∩ Ia).Nonempty)).biUnion id)
               (((componentsIn G Huv).filter (fun J => (J ∩ Ib).Nonempty)).biUnion id) := fun Ia Ib hnr => by
    rw [Finset.disjoint_left]; intro z hz1 hz2
    obtain ⟨J1, hJ1, hzJ1⟩ := mem_biUnion.mp hz1
    obtain ⟨J2, hJ2, hzJ2⟩ := mem_biUnion.mp hz2
    have hEq : J1 = J2 := by
      by_contra hne
      exact Finset.disjoint_left.mp (componentsIn_pairwiseDisjoint G Huv (mem_filter.mp hJ1).1 (mem_filter.mp hJ2).1 hne) hzJ1 hzJ2
    subst hEq
    obtain ⟨a, ha⟩ := (mem_filter.mp hJ1).2
    obtain ⟨b, hb⟩ := (mem_filter.mp hJ2).2
    have hr := componentsIn_connected (mem_filter.mp hJ1).1 a (mem_inter.mp ha).1 b (mem_inter.mp hb).1
    obtain ⟨L, hsp, hLsub, hne, hhd, hlast⟩ := hr
    exact hnr a b ⟨L, hsp, fun w hw => componentsIn_subset (mem_filter.mp hJ1).1 (hLsub w hw), hne, hhd, hlast⟩
      ⟨(mem_inter.mp ha).2, (mem_inter.mp hb).2⟩
  have h1p := hGsub I1 h1sub; have h2p := hGsub I2 h2sub; have h3p := hGsub I3 h3sub
  have hdG12 : Disjoint G1 G2 := hGdisj I1 I2 fun x y hr h => hno_reach x y hr (Or.inl h)
  have hdG13 : Disjoint G1 G3 := hGdisj I1 I3 fun x y hr h => hno_reach x y hr (Or.inr (Or.inl h))
  have hdG23 : Disjoint G2 G3 := hGdisj I2 I3 fun x y hr h => hno_reach x y hr (Or.inr (Or.inr h))
  have hG1ge := card_le_card h1p.1; have hG2ge := card_le_card h2p.1; have hG3ge := card_le_card h3p.1
  exact ctx.contra_of_three_R_groups_del2 huH hvH huv h1p.2 h2p.2 h3p.2 hdG12 hdG13 hdG23
    (by rcases hsz with h | h; exact Or.inl ⟨by omega, by omega, by omega⟩; exact Or.inr ⟨by omega, by omega, by omega⟩)
    (fun a ha b hb hadj => Finset.disjoint_left.mp hdG12 (hGno_out I1 a b ha (h2p.2 hb) (ctx.hRG hadj)) hb)
    (fun a ha b hb hadj => Finset.disjoint_left.mp hdG13 (hGno_out I1 a b ha (h3p.2 hb) (ctx.hRG hadj)) hb)
    (fun a ha b hb hadj => Finset.disjoint_left.mp hdG23 (hGno_out I2 a b ha (h3p.2 hb) (ctx.hRG hadj)) hb)
    (fun a ha b hb hadj => (mem_sdiff.mp hb).2 (mem_union_left _ (mem_union_right _ (hGno_out I2 a b ha (mem_sdiff.mp hb).1 (ctx.hRG hadj)))))
    (fun a ha b hb hadj => (mem_sdiff.mp hb).2 (mem_union_right _ (hGno_out I3 a b ha (mem_sdiff.mp hb).1 (ctx.hRG hadj))))

/-- Build the forward cycle arc list from `C i` to `C j` (`i ≠ j`) as a simple path of length `cycFwd c i j + 1`. -/
lemma cycle_arc_simplePath {G : SimpleGraph V} {H : Finset V} {c : ℕ} {C : Fin c → V}
    (hc3 : 3 ≤ c) (hinj : Function.Injective C) (hCmem : ∀ i, C i ∈ H)
    (hCadj : ∀ i : Fin c, G.Adj (C i) (C ⟨(i.val + 1) % c, Nat.mod_lt _ (by omega)⟩))
    {i j : Fin c} (hij : i ≠ j) :
    let d := cycFwd c i j
    let P := (List.range (d + 1)).map (fun k => C ⟨(i.val + k) % c, Nat.mod_lt _ (by omega)⟩)
    IsSimplePath G P ∧ (∀ z ∈ P, z ∈ H) ∧ P.length = d + 1 ∧
    (∃ hne : P ≠ [], P.head hne = C i ∧ P.getLast hne = C j) ∧
    (∀ k : ℕ, (hk : k < P.length) → P[k]'hk = C ⟨(i.val + k) % c, Nat.mod_lt _ (by omega)⟩) := by
  intro d P
  have ⟨hd1, hdc⟩ := cycFwd_pos_and_lt hij
  have hPlen : P.length = d + 1 := by simp [P]
  have hPne : P ≠ [] := by intro h; rw [h] at hPlen; simp at hPlen
  have hget : ∀ (k : ℕ) (hk : k < P.length), P[k]'hk = C ⟨(i.val + k) % c, Nat.mod_lt _ (by omega)⟩ := fun k hk => by
    dsimp only [P]; simp
  have hPnd : P.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro a b hEq
    change P[a.val]'a.isLt = P[b.val]'b.isLt at hEq
    rw [hget a.val a.isLt, hget b.val b.isLt] at hEq
    have hval := congrArg Fin.val (hinj hEq)
    dsimp only at hval
    have ha : a.val < d + 1 := by omega
    have hb : b.val < d + 1 := by omega
    have hmod : a.val = b.val := by
      by_cases h1 : i.val + a.val < c <;> by_cases h2 : i.val + b.val < c
      · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hval; omega
      · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hval; omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt h2] at hval; omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hval; omega
    exact Fin.ext hmod
  have hPch : P.IsChain G.Adj := by
    refine List.isChain_iff_getElem.mpr fun k hk => ?_
    rw [hget k (by omega), hget (k + 1) hk]
    have hstep := hCadj ⟨(i.val + k) % c, Nat.mod_lt _ (by omega)⟩
    have hmod : ((i.val + k) % c + 1) % c = (i.val + (k + 1)) % c := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
    simpa [hmod] using hstep
  refine ⟨⟨hPnd, hPch⟩, fun z hz => by obtain ⟨k, _, rfl⟩ := List.mem_map.mp hz; exact hCmem _, hPlen, ⟨hPne, ?_, ?_⟩, hget⟩
  · rw [List.head_eq_getElem hPne, hget 0 (by omega)]; congr 1; exact Fin.ext (Nat.mod_eq_of_lt i.isLt)
  · rw [List.getLast_eq_getElem hPne, hget (P.length - 1) (by omega)]
    have hd_eq : P.length - 1 = d := by omega
    rw [hd_eq]; congr 1; exact Fin.ext (cycFwd_step i j)

/-- **Section 10.5 Five-Ear Elimination (`t874_no_five_ear`):**
    No longest cycle `C` (`3 ≤ c ≤ 11`) of `G` in `H` admits an ear of length 5 (4 internal vertices). -/
theorem t874_no_five_ear [DecidableEq V]
    {R B G : SimpleGraph V} [DecidableRel R.Adj] [DecidableRel B.Adj] [DecidableRel G.Adj]
    {A1 A2 A3 H : Finset V} {Small : V → Finset V}
    (ctx : T874ShortCtx R B G A1 A2 A3 H Small)
    {c : ℕ} {C : Fin c → V} (hc3 : 3 ≤ c) (hc11 : c ≤ 11)
    (hinj : Function.Injective C) (hCmem : ∀ i, C i ∈ H)
    (hCadj : ∀ i : Fin c, G.Adj (C i) (C ⟨(i.val + 1) % c, Nat.mod_lt _ (by omega)⟩))
    (hmax : ∀ L, c < L → ¬ HasCycleIn G H L)
    {i1 i2 : Fin c} (hi12 : i1 ≠ i2) {P1 : List V}
    (hP1sp : IsSimplePath G P1) (hP1mem : ∀ z ∈ P1, z ∈ H) (hP1len : P1.length = 6)
    (hP1ne : P1 ≠ []) (hP1hd : P1.head hP1ne = C i1) (hP1last : P1.getLast hP1ne = C i2)
    (hP1int : ∀ k : Fin P1.length, 0 < k.val → k.val + 1 < P1.length → ∀ r : Fin c, P1[k] ≠ C r) :
    False := by
  have hear := ear_length_le_cycDist hc3 hinj hCmem hCadj hmax hi12 hP1sp hP1mem (by omega) hP1ne hP1hd hP1last hP1int
  have h2d := two_mul_cycDist_le i1 i2
  have hc1011 : c = 10 ∨ c = 11 := by omega
  have hadd := cycFwd_add_rev hi12
  have hf1 : 5 ≤ cycFwd c i1 i2 := by have := cycDist_le_cycFwd i1 i2; omega
  have hf2 : 5 ≤ cycFwd c i2 i1 := by have := cycDist_le_cycFwd i2 i1; rw [cycDist_symm] at this; omega
  -- Build `P2` (forward arc `i1 → i2`) and `P3` (reversed forward arc `i2 → i1`, so `i1 → i2`!).
  obtain ⟨hP2sp, hP2mem, hP2len, ⟨hP2ne, hP2hd, hP2last⟩, hP2get⟩ :=
    cycle_arc_simplePath hc3 hinj hCmem hCadj hi12
  obtain ⟨hP3rsp, hP3rmem, hP3rlen, ⟨hP3rne, hP3rhd, hP3rlast⟩, hP3rget⟩ :=
    cycle_arc_simplePath hc3 hinj hCmem hCadj hi12.symm
  let P2 := (List.range (cycFwd c i1 i2 + 1)).map (fun k => C ⟨(i1.val + k) % c, Nat.mod_lt _ (by omega)⟩)
  let P3 := ((List.range (cycFwd c i2 i1 + 1)).map (fun k => C ⟨(i2.val + k) % c, Nat.mod_lt _ (by omega)⟩)).reverse
  have hP3sp : IsSimplePath G P3 := hP3rsp.reverse
  have hP3mem : ∀ z ∈ P3, z ∈ H := fun z hz => hP3rmem z (List.mem_reverse.mp hz)
  have hP3len : P3.length = cycFwd c i2 i1 + 1 := by dsimp only [P3]; rw [List.length_reverse]; exact hP3rlen
  have hP3ne : P3 ≠ [] := List.reverse_ne_nil_iff.mpr hP3rne
  have hP3hd : P3.head hP3ne = C i1 := (List.head_reverse hP3ne).trans hP3rlast
  have hP3last : P3.getLast hP3ne = C i2 := (List.getLast_reverse hP3ne).trans hP3rhd
  have huv : C i1 ≠ C i2 := fun h => hi12 (hinj h)
  -- Internal disjointness of `P1, P2, P3`.
  have hP1_vs_C : ∀ z ∈ P1, ∀ r : Fin c, z = C r → z = C i1 ∨ z = C i2 := fun z hz r hzr => by
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hz
    by_cases hk0 : k = 0
    · subst hk0; left; rw [← List.head_eq_getElem hP1ne, hP1hd]
    · by_cases hkl : k + 1 = P1.length
      · right; rw [← hP1last, List.getLast_eq_getElem hP1ne]; congr 1; omega
      · exact (hP1int ⟨k, hk⟩ (by dsimp only; omega) (by dsimp only; omega) r hzr).elim
  have hd12 : ∀ z ∈ P1, z ∈ P2 → z = C i1 ∨ z = C i2 := fun z hz1 hz2 => by
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hz2; exact hP1_vs_C _ hz1 _ rfl
  have hd13 : ∀ z ∈ P1, z ∈ P3 → z = C i1 ∨ z = C i2 := fun z hz1 hz3 => by
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hz3); exact hP1_vs_C _ hz1 _ rfl
  have hd23 : ∀ z ∈ P2, z ∈ P3 → z = C i1 ∨ z = C i2 := fun z hz2 hz3 => by
    obtain ⟨k1, hk1, rfl⟩ := List.mem_map.mp hz2
    obtain ⟨k2, hk2, hEq⟩ := List.mem_map.mp (List.mem_reverse.mp hz3)
    rw [List.mem_range] at hk1 hk2
    have hval := congrArg Fin.val (hinj hEq)
    dsimp only at hval
    have hstep := cycFwd_step i1 i2
    -- `i2 + k2 ≡ i1 + cycFwd i1 i2 + k2 ≡ i1 + k1 (mod c)` with `0 ≤ k1 ≤ d1`, `0 ≤ k2 ≤ d2`, `d1 + d2 = c`.
    have hmod : (i1.val + cycFwd c i1 i2 + k2) % c = (i1.val + k1) % c := by
      have : (i2.val + k2) % c = ((i1.val + cycFwd c i1 i2) % c + k2) % c := by rw [← hstep]
      rw [Nat.mod_add_mod] at this
      exact this.symm.trans hval
    have hk_eq : k1 = 0 ∨ k1 = cycFwd c i1 i2 := by
      have hsub_mod : (cycFwd c i1 i2 + k2) % c = k1 % c := by
        -- From `(i1 + A) % c = (i1 + B) % c`, deduce `A % c = B % c`.
        have h1 : (i1.val + (cycFwd c i1 i2 + k2)) % c = (i1.val + k1) % c := by
          simpa [Nat.add_assoc] using hmod
        have h2 : ((i1.val + (cycFwd c i1 i2 + k2)) + (c - i1.val)) % c = ((i1.val + k1) + (c - i1.val)) % c := by
          rw [Nat.add_mod, h1, ← Nat.add_mod]
        have hL : (i1.val + (cycFwd c i1 i2 + k2)) + (c - i1.val) = c + (cycFwd c i1 i2 + k2) := by omega
        have hR : (i1.val + k1) + (c - i1.val) = c + k1 := by omega
        rw [hL, hR, Nat.add_mod_left, Nat.add_mod_left] at h2; exact h2
      by_cases hlt : cycFwd c i1 i2 + k2 < c
      · rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega)] at hsub_mod; omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hsub_mod; omega
    rcases hk_eq with rfl | rfl
    · left; congr 1; exact Fin.ext (Nat.mod_eq_of_lt i1.isLt)
    · right; congr 1; exact Fin.ext hstep
  -- Strict interiors `I1, I2, I3` as Finsets `(Pk.toFinset.erase (C i1)).erase (C i2)`.
  let I1 := (P1.toFinset.erase (C i1)).erase (C i2)
  let I2 := (P2.toFinset.erase (C i1)).erase (C i2)
  let I3 := (P3.toFinset.erase (C i1)).erase (C i2)
  have hIcard : ∀ (P : List V) (hsp : IsSimplePath G P) (hne : P ≠ []),
      P.head hne = C i1 → P.getLast hne = C i2 →
      ((P.toFinset.erase (C i1)).erase (C i2)).card = P.length - 2 := fun P hsp hne hhd hlast => by
    rw [card_erase_of_mem (mem_erase.mpr ⟨huv.symm, List.mem_toFinset.mpr (hlast ▸ List.getLast_mem hne)⟩),
      card_erase_of_mem (List.mem_toFinset.mpr (hhd ▸ List.head_mem hne)),
      List.toFinset_card_of_nodup hsp.1]; omega
  have hI1c : I1.card = 4 := by dsimp only [I1]; rw [hIcard P1 hP1sp hP1ne hP1hd hP1last]; omega
  have hI2c : 4 ≤ I2.card := by dsimp only [I2]; rw [hIcard P2 hP2sp hP2ne hP2hd hP2last]; dsimp only [P2]; rw [hP2len]; omega
  have hI3c : 4 ≤ I3.card := by dsimp only [I3]; rw [hIcard P3 hP3sp hP3ne hP3hd hP3last]; omega
  have hIsub : ∀ (P : List V), (∀ z ∈ P, z ∈ H) → (P.toFinset.erase (C i1)).erase (C i2) ⊆ (H.erase (C i1)).erase (C i2) :=
    fun P hP z hz => mem_erase.mpr ⟨(mem_erase.mp hz).1,
      mem_erase.mpr ⟨(mem_erase.mp (mem_erase.mp hz).2).1, hP z (List.mem_toFinset.mp (mem_erase.mp (mem_erase.mp hz).2).2)⟩⟩
  have hIdisj : ∀ (Pa Pb : List V), (∀ z ∈ Pa, z ∈ Pb → z = C i1 ∨ z = C i2) →
      Disjoint ((Pa.toFinset.erase (C i1)).erase (C i2)) ((Pb.toFinset.erase (C i1)).erase (C i2)) :=
    fun Pa Pb hd => Finset.disjoint_left.mpr fun z hz1 hz2 => by
      rcases hd z (List.mem_toFinset.mp (mem_erase.mp (mem_erase.mp hz1).2).2)
          (List.mem_toFinset.mp (mem_erase.mp (mem_erase.mp hz2).2).2) with h | h
      · exact (mem_erase.mp (mem_erase.mp hz1).2).1 h
      · exact (mem_erase.mp hz1).1 h
  refine contra_of_three_separated_paths ctx (hCmem i1) (hCmem i2) huv
    (hIsub P1 hP1mem) (hIsub P2 hP2mem) (hIsub P3 hP3mem)
    (hIdisj P1 P2 hd12) (hIdisj P1 P3 hd13) (hIdisj P2 P3 hd23)
    (Or.inr ⟨by dsimp only [I1] at hI1c; omega, hI2c, hI3c⟩) ?_
  intro Q hQsp hQmem hQlen hQne hQint hcases
  have hQintP : ∀ k : Fin Q.length, 0 < k.val → k.val + 1 < Q.length →
      Q[k] ∉ P1 ∧ Q[k] ∉ P2 ∧ Q[k] ∉ P3 := fun k hk0 hkl => by
    have hnuv := hQmem Q[k] (List.getElem_mem k.isLt)
    have h1 := (mem_erase.mp hnuv).1; have h2 := (mem_erase.mp (mem_erase.mp hnuv).2).1
    obtain ⟨hn1, hn2, hn3⟩ := hQint k hk0 hkl
    exact ⟨fun h => hn1 (mem_erase.mpr ⟨h1, mem_erase.mpr ⟨h2, List.mem_toFinset.mpr h⟩⟩),
      fun h => hn2 (mem_erase.mpr ⟨h1, mem_erase.mpr ⟨h2, List.mem_toFinset.mpr h⟩⟩),
      fun h => hn3 (mem_erase.mpr ⟨h1, mem_erase.mpr ⟨h2, List.mem_toFinset.mpr h⟩⟩)⟩
  rcases hcases with ⟨h1, h2⟩ | ⟨h1, h3⟩ | ⟨h2, h3⟩
  · obtain ⟨L, C', hLge, hC'inj, hC'mem, hC'adj, _, _, _⟩ :=
      three_paths_crossing_cycle huv hP1sp hP2sp hP3sp hP1mem hP2mem hP3mem
        (by omega) (by omega) (by omega) hP1ne hP2ne hP3ne
        ⟨hP1hd, hP1last⟩ ⟨hP2hd, hP2last⟩ ⟨hP3hd, hP3last⟩ hd12 hd13 hd23
        hQsp hQmem hQlen hQne
        (List.mem_toFinset.mp (mem_erase.mp (mem_erase.mp h1).2).2)
        (List.mem_toFinset.mp (mem_erase.mp (mem_erase.mp h2).2).2) hQintP
    exact hmax L (by omega) ⟨C', hC'inj, hC'mem, hC'adj⟩
  · obtain ⟨L, C', hLge, hC'inj, hC'mem, hC'adj, _, _, _⟩ :=
      three_paths_crossing_cycle huv hP1sp hP3sp hP2sp hP1mem hP3mem hP2mem
        (by omega) (by omega) (by omega) hP1ne hP3ne hP2ne
        ⟨hP1hd, hP1last⟩ ⟨hP3hd, hP3last⟩ ⟨hP2hd, hP2last⟩ hd13 hd12 (fun z h3' h2' => hd23 z h2' h3')
        hQsp hQmem hQlen hQne
        (List.mem_toFinset.mp (mem_erase.mp (mem_erase.mp h1).2).2)
        (List.mem_toFinset.mp (mem_erase.mp (mem_erase.mp h3).2).2)
        (fun k hk0 hkl => let ⟨a, b, c'⟩ := hQintP k hk0 hkl; ⟨a, c', b⟩)
    exact hmax L (by omega) ⟨C', hC'inj, hC'mem, hC'adj⟩
  · obtain ⟨L, C', hLge, hC'inj, hC'mem, hC'adj, _, _, _⟩ :=
      three_paths_crossing_cycle huv hP2sp hP3sp hP1sp hP2mem hP3mem hP1mem
        (by omega) (by omega) (by omega) hP2ne hP3ne hP1ne
        ⟨hP2hd, hP2last⟩ ⟨hP3hd, hP3last⟩ ⟨hP1hd, hP1last⟩ hd23 (fun z h2' h1' => hd12 z h1' h2') (fun z h3' h1' => hd13 z h1' h3')
        hQsp hQmem hQlen hQne
        (List.mem_toFinset.mp (mem_erase.mp (mem_erase.mp h2).2).2)
        (List.mem_toFinset.mp (mem_erase.mp (mem_erase.mp h3).2).2)
        (fun k hk0 hkl => let ⟨a, b, c'⟩ := hQintP k hk0 hkl; ⟨b, c', a⟩)
    exact hmax L (by omega) ⟨C', hC'inj, hC'mem, hC'adj⟩

end FiveEar

/-! ## Section 4: Section 10.4 + 10.4.1 Eight-Clique Elimination (`t874_no_k8`, `t874_deg5_rem_le7`) -/

section EightClique

/-- Helper: merge two distinct singleton chains `[p], [q]` of an 8-clique `Q` via a disjoint
    simple path `P` in `H \ Q`, obtaining a cycle of length `8 + P.length`. -/
private lemma k8_one_ear_cycle [DecidableEq V] {G : SimpleGraph V} {H Q : Finset V}
    (hQH : Q ⊆ H) (hQ8 : Q.card = 8) (hclique : ∀ u ∈ Q, ∀ v ∈ Q, u ≠ v → G.Adj u v)
    (hshort : ∀ L, 12 ≤ L → ¬ HasCycleIn G H L)
    {p q : V} (hp : p ∈ Q) (hq : q ∈ Q) (hpq : p ≠ q)
    {P : List V} (hPsp : IsSimplePath G P) (hPmem : ∀ z ∈ P, z ∈ H \ Q) (hPne : P ≠ [])
    (hpP : G.Adj p (P.head hPne)) (hqP : G.Adj (P.getLast hPne) q) :
    P.length ≤ 3 := by
  by_contra hgt
  obtain ⟨hcp0, hlen0, hfl0, hset0⟩ := cliqueChainPartition_init (G := G) hQH (by omega)
  let ch0 := Q.toList.map (fun x => [x])
  obtain ⟨ip, hip⟩ : ∃ i : Fin ch0.length, ch0[i] = [p] := by
    have hmem : [p] ∈ ch0 := List.mem_map.mpr ⟨p, Finset.mem_toList.mpr hp, rfl⟩
    obtain ⟨k, hk, hEq⟩ := List.getElem_of_mem hmem
    exact ⟨⟨k, hk⟩, hEq⟩
  obtain ⟨iq, hiq⟩ : ∃ i : Fin ch0.length, ch0[i] = [q] := by
    have hmem : [q] ∈ ch0 := List.mem_map.mpr ⟨q, Finset.mem_toList.mpr hq, rfl⟩
    obtain ⟨k, hk, hEq⟩ := List.getElem_of_mem hmem
    exact ⟨⟨k, hk⟩, hEq⟩
  have hne : ip ≠ iq := fun h => hpq (by have := hip.symm.trans (h ▸ hiq); simp at this; exact this)
  have hPdisj : ∀ z ∈ P, z ∉ ch0.flatten := fun z hz hfl =>
    (mem_sdiff.mp (hPmem z hz)).2 (hset0 ▸ List.mem_toFinset.mpr hfl)
  obtain ⟨ch1, hcp1, _, hfl1, _, _, _⟩ := cliqueChainPartition_merge hcp0 (by omega) hne
    hPsp (fun z hz => (mem_sdiff.mp (hPmem z hz)).1) hPne hPdisj
    (by rw [hip]; unfold chainEnds; simp) (by rw [hiq]; unfold chainEnds; simp) hpP hqP
  obtain ⟨C, hCinj, hCmem, hCadj, _⟩ := cliqueChainPartition_to_cycle hclique hcp1 (by omega)
  exact hshort ch1.flatten.length (by omega) ⟨C, hCinj, hCmem, hCadj⟩

/-- Helper: two vertex-disjoint ears `P1` (on `{p1, q1}`) and `P2` (on `{p2, q2} ≠ {p1, q1}`)
    of an 8-clique `Q` satisfy `P1.length + P2.length ≤ 3`. -/
private lemma k8_two_ears_diff_pairs [DecidableEq V] {G : SimpleGraph V} {H Q : Finset V}
    (hQH : Q ⊆ H) (hQ8 : Q.card = 8) (hclique : ∀ u ∈ Q, ∀ v ∈ Q, u ≠ v → G.Adj u v)
    (hshort : ∀ L, 12 ≤ L → ¬ HasCycleIn G H L)
    {p1 q1 p2 q2 : V} (hp1 : p1 ∈ Q) (hq1 : q1 ∈ Q) (hpq1 : p1 ≠ q1)
    (hp2 : p2 ∈ Q) (hq2 : q2 ∈ Q) (hpq2 : p2 ≠ q2)
    (hdiff : ({p1, q1} : Finset V) ≠ {p2, q2})
    {P1 P2 : List V}
    (h1sp : IsSimplePath G P1) (h1mem : ∀ z ∈ P1, z ∈ H \ Q) (h1ne : P1 ≠ [])
    (hp1P : G.Adj p1 (P1.head h1ne)) (hq1P : G.Adj (P1.getLast h1ne) q1)
    (h2sp : IsSimplePath G P2) (h2mem : ∀ z ∈ P2, z ∈ H \ Q) (h2ne : P2 ≠ [])
    (hp2P : G.Adj p2 (P2.head h2ne)) (hq2P : G.Adj (P2.getLast h2ne) q2)
    (hdisj12 : ∀ z ∈ P1, z ∉ P2) :
    P1.length + P2.length ≤ 3 := by
  by_contra hgt
  obtain ⟨hcp0, hlen0, hfl0, hset0⟩ := cliqueChainPartition_init (G := G) hQH (by omega)
  let ch0 := Q.toList.map (fun x => [x])
  obtain ⟨i1, hi1⟩ : ∃ i : Fin ch0.length, ch0[i] = [p1] := by
    obtain ⟨k, hk, hEq⟩ := List.getElem_of_mem (List.mem_map.mpr ⟨p1, Finset.mem_toList.mpr hp1, rfl⟩)
    exact ⟨⟨k, hk⟩, hEq⟩
  obtain ⟨j1, hj1⟩ : ∃ i : Fin ch0.length, ch0[i] = [q1] := by
    obtain ⟨k, hk, hEq⟩ := List.getElem_of_mem (List.mem_map.mpr ⟨q1, Finset.mem_toList.mpr hq1, rfl⟩)
    exact ⟨⟨k, hk⟩, hEq⟩
  have hij1 : i1 ≠ j1 := fun h => hpq1 (by have := hi1.symm.trans (h ▸ hj1); simp at this; exact this)
  have hP1disj : ∀ z ∈ P1, z ∉ ch0.flatten := fun z hz hfl =>
    (mem_sdiff.mp (h1mem z hz)).2 (hset0 ▸ List.mem_toFinset.mpr hfl)
  obtain ⟨ch1, hcp1, hlen1, hfl1, hmem1, _, ⟨c1, hc1, hp1c1, hq1c1, _⟩⟩ :=
    cliqueChainPartition_merge hcp0 (by omega) hij1
      h1sp (fun z hz => (mem_sdiff.mp (h1mem z hz)).1) h1ne hP1disj
      (by rw [hi1]; unfold chainEnds; simp) (by rw [hj1]; unfold chainEnds; simp) hp1P hq1P
  -- In `ch1`, EVERY `q ∈ Q` is STILL an endpoint of its chain (since `ch1` has 7 chains on 8 vertices of `Q`:
  -- `c1` has endpoints `{p1, q1}`, and every `r ∈ Q \ {p1, q1}` is a singleton chain `[r]`)!
  have hno_int1 : chainInternals Q ch1 = ∅ := by
    have hid := cliqueChainPartition_internal_identity hcp1
    obtain ⟨k1, hk1, rfl⟩ := List.getElem_of_mem hc1
    have hns_ge1 : 1 ≤ ((univ : Finset (Fin ch1.length)).filter fun i => 2 ≤ ch1[i].length).card := by
      refine card_pos.mpr ⟨⟨k1, hk1⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
      -- `p1 ≠ q1` both belong to `ch1[k1]`, so `2 ≤ ch1[k1].length`!
      have hnd := (hcp1.2.1 _ (List.getElem_mem hk1)).1.1
      have hle := card_le_card (insert_subset (List.mem_toFinset.mpr hp1c1)
        (singleton_subset_iff.mpr (List.mem_toFinset.mpr hq1c1)))
      rw [card_pair hpq1, List.toFinset_card_of_nodup hnd] at hle; exact hle
    have h0 : (chainInternals Q ch1).card = 0 := by omega
    exact card_eq_zero.mp h0
  have hend1 : ∀ q ∈ Q, ∃ i : Fin ch1.length, q ∈ chainEnds ch1[i] := fun q hq => by
    have hNI : q ∉ chainInternals Q ch1 := hno_int1 ▸ notMem_empty q
    simp only [chainInternals, mem_filter, hq, true_and, not_forall, not_not] at hNI
    obtain ⟨c, hc, hqc⟩ := hNI
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hc
    exact ⟨⟨k, hk⟩, hqc⟩
  obtain ⟨i2, hi2⟩ := hend1 p2 hp2
  obtain ⟨j2, hj2⟩ := hend1 q2 hq2
  have hij2 : i2 ≠ j2 := by
    intro hEq; subst hEq
    -- If `p2` and `q2` are both in `chainEnds ch1[i2]`, then `ch1[i2]` has `≥ 2` distinct elements `p2, q2`,
    -- so `ch1[i2]` MUST be the unique non-singleton chain `c1` (since `nonSing.card = 1`),
    -- hence `chainEnds ch1[i2] = {p2, q2}` AND `{p1, q1} ⊆ ch1[i2]` with no internals → `{p1, q1} = {p2, q2}`!
    have hid := cliqueChainPartition_internal_identity hcp1
    have hns1 : ((univ : Finset (Fin ch1.length)).filter fun i => 2 ≤ ch1[i].length).card = 1 := by
      rw [hno_int1, card_empty] at hid; omega
    obtain ⟨k1, hk1, hc1_eq⟩ := List.getElem_of_mem hc1
    have hc1_ns : 2 ≤ ch1[k1].length := by
      have hnd := (hcp1.2.1 _ (List.getElem_mem hk1)).1.1
      have hle := card_le_card (insert_subset (List.mem_toFinset.mpr (hc1_eq ▸ hp1c1))
        (singleton_subset_iff.mpr (List.mem_toFinset.mpr (hc1_eq ▸ hq1c1))))
      rw [card_pair hpq1, List.toFinset_card_of_nodup hnd] at hle; exact hle
    have hi2_ns : 2 ≤ ch1[i2].length := by
      have hsp : IsSimplePath G ch1[i2] := (hcp1.2.1 _ (List.getElem_mem i2.isLt)).1
      have hne : ch1[i2] ≠ [] := (hcp1.2.1 _ (List.getElem_mem i2.isLt)).2.2.1
      have hp2m : p2 ∈ ch1[i2] := by
        unfold chainEnds at hi2; rw [dite_eq_left hne] at hi2
        rcases mem_insert.mp hi2 with rfl | h'
        · exact List.head_mem hne
        · rw [mem_singleton.mp h']; exact List.getLast_mem hne
      have hq2m : q2 ∈ ch1[i2] := by
        unfold chainEnds at hj2; rw [dite_eq_left hne] at hj2
        rcases mem_insert.mp hj2 with rfl | h'
        · exact List.head_mem hne
        · rw [mem_singleton.mp h']; exact List.getLast_mem hne
      have hle := card_le_card (insert_subset (List.mem_toFinset.mpr hp2m)
        (singleton_subset_iff.mpr (List.mem_toFinset.mpr hq2m)))
      rw [card_pair hpq2, List.toFinset_card_of_nodup hsp.1] at hle; exact hle
    have hik : i2 = ⟨k1, hk1⟩ := by
      obtain ⟨idx, hidx⟩ := card_eq_one.mp hns1
      have h1 : i2 ∈ ({idx} : Finset _) := hidx ▸ mem_filter.mpr ⟨mem_univ _, hi2_ns⟩
      have h2 : (⟨k1, hk1⟩ : Fin ch1.length) ∈ ({idx} : Finset _) := hidx ▸ mem_filter.mpr ⟨mem_univ _, hc1_ns⟩
      rw [mem_singleton] at h1 h2; exact h1.trans h2.symm
    -- Now `p1, q1 ∈ ch1[i2]`, and neither is internal, so both are in `chainEnds ch1[i2]`, which is `{p2, q2}`!
    have hce_sub : chainEnds ch1[i2] = {p2, q2} := by
      have hsub : ({p2, q2} : Finset V) ⊆ chainEnds ch1[i2] := insert_subset hi2 (singleton_subset_iff.mpr hj2)
      have hle : (chainEnds ch1[i2]).card ≤ 2 := by unfold chainEnds; split_ifs; exact card_le_two; simp
      exact (eq_of_subset_of_card_le hsub (by rw [card_pair hpq2]; exact hle)).symm
    have hp1_end : p1 ∈ chainEnds ch1[i2] := by
      obtain ⟨j, hj⟩ := hend1 p1 hp1
      have hEqj : j = i2 := by
        by_contra hne'
        have hne_j : ch1[j] ≠ [] := (hcp1.2.1 _ (List.getElem_mem j.isLt)).2.2.1
        have hp1j : p1 ∈ ch1[j] := by
          unfold chainEnds at hj; rw [dite_eq_left hne_j] at hj
          rcases mem_insert.mp hj with rfl | h'
          · exact List.head_mem hne_j
          · rw [mem_singleton.mp h']; exact List.getLast_mem hne_j
        exact hcp1.2.2.1 j i2 hne' p1 hp1j (by rw [hik]; exact hc1_eq ▸ hp1c1)
      exact hEqj ▸ hj
    have hq1_end : q1 ∈ chainEnds ch1[i2] := by
      obtain ⟨j, hj⟩ := hend1 q1 hq1
      have hEqj : j = i2 := by
        by_contra hne'
        have hne_j : ch1[j] ≠ [] := (hcp1.2.1 _ (List.getElem_mem j.isLt)).2.2.1
        have hq1j : q1 ∈ ch1[j] := by
          unfold chainEnds at hj; rw [dite_eq_left hne_j] at hj
          rcases mem_insert.mp hj with rfl | h'
          · exact List.head_mem hne_j
          · rw [mem_singleton.mp h']; exact List.getLast_mem hne_j
        exact hcp1.2.2.1 j i2 hne' q1 hq1j (by rw [hik]; exact hc1_eq ▸ hq1c1)
      exact hEqj ▸ hj
    rw [hce_sub] at hp1_end hq1_end
    have hsub1 : ({p1, q1} : Finset V) ⊆ {p2, q2} := insert_subset hp1_end (singleton_subset_iff.mpr hq1_end)
    exact hdiff (eq_of_subset_of_card_le hsub1 (by rw [card_pair hpq1, card_pair hpq2]))
  have hP2disj : ∀ z ∈ P2, z ∉ ch1.flatten := fun z hz hfl => by
    rcases (hmem1 z).mp hfl with h0 | h1
    · exact (mem_sdiff.mp (h2mem z hz)).2 (hset0 ▸ List.mem_toFinset.mpr h0)
    · exact hdisj12 z h1 hz
  obtain ⟨ch2, hcp2, _, hfl2, _, _, _⟩ :=
    cliqueChainPartition_merge hcp1 (by omega) hij2
      h2sp (fun z hz => (mem_sdiff.mp (h2mem z hz)).1) h2ne hP2disj hi2 hj2 hp2P hq2P
  obtain ⟨C, hCinj, hCmem, hCadj, _⟩ := cliqueChainPartition_to_cycle hclique hcp2 (by omega)
  exact hshort ch2.flatten.length (by omega) ⟨C, hCinj, hCmem, hCadj⟩

/-- Helper: given a 3-interior ear `[a, b, c]` of an 8-clique `Q` on `{p, q}`, every component
    `J ∈ componentsIn G ((H \ Q) \ {a, b, c})` that touches `{a, b, c}` satisfies
    `edgeCountIn G J + crossEdges G (Q ∪ {a, b, c}) J ≤ 3 * J.card`. -/
private lemma k8_three_ear_touching_bound [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {H Q : Finset V} (h2c : IsTwoConnectedOn G H) (hQH : Q ⊆ H) (hQ8 : Q.card = 8)
    (hclique : ∀ u ∈ Q, ∀ v ∈ Q, u ≠ v → G.Adj u v)
    (hshort : ∀ L, 12 ≤ L → ¬ HasCycleIn G H L)
    {p q a b c : V} (hp : p ∈ Q) (hq : q ∈ Q) (hpq : p ≠ q)
    (haW : a ∈ H \ Q) (hbW : b ∈ H \ Q) (hcW : c ∈ H \ Q)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hpa : G.Adj p a) (hab_e : G.Adj a b) (hbc_e : G.Adj b c) (hcq : G.Adj c q)
    {J : Finset V} (hJ : J ∈ componentsIn G ((H \ Q) \ {a, b, c}))
    (htouch : ∃ x ∈ J, G.Adj x a ∨ G.Adj x b ∨ G.Adj x c) :
    edgeCountIn G J + crossEdges G (Q ∪ {a, b, c}) J ≤ 3 * J.card := by
  let D : Finset V := {a, b, c}
  let W := H \ Q
  have hJsub : J ⊆ W \ D := componentsIn_subset hJ
  have hJW : J ⊆ W := fun z hz => (mem_sdiff.mp (hJsub hz)).1
  have hJnotD : ∀ z ∈ J, z ≠ a ∧ z ≠ b ∧ z ≠ c := fun z hz => by
    have h := (mem_sdiff.mp (hJsub hz)).2
    simp only [D, mem_insert, mem_singleton, not_or] at h; exact ⟨h.1, h.2.1, h.2.2⟩
  have hJH : J ⊆ H := hJW.trans sdiff_subset
  have hDsubW : D ⊆ W := insert_subset haW (insert_subset hbW (singleton_subset_iff.mpr hcW))
  -- Reusable 1-ear contradiction builder from a simple path `L` in `J`!
  have hno_ear4 : ∀ (r1 r2 : V), r1 ∈ Q → r2 ∈ Q → r1 ≠ r2 → ∀ P : List V,
      IsSimplePath G P → (∀ z ∈ P, z ∈ W) → 4 ≤ P.length → ∀ hne : P ≠ [],
      G.Adj r1 (P.head hne) → G.Adj (P.getLast hne) r2 → False := fun r1 r2 hr1 hr2 hr12 P hsp hmem h4 hne hhd hlast =>
    by have := k8_one_ear_cycle hQH hQ8 hclique hshort hr1 hr2 hr12 hsp hmem hne hhd hlast; omega
  -- Helper: `J` cannot touch consecutive vertices of `D` (`{a, b}` or `{b, c}`).
  have hno_ab : ¬ ((∃ u ∈ J, G.Adj u a) ∧ (∃ v ∈ J, G.Adj v b)) := by
    rintro ⟨⟨u, hu, hua⟩, ⟨v, hv, hvb⟩⟩
    obtain ⟨L, hLsp, hLmem, hLne, hLhd, hLlast⟩ := exists_simplePath_in_comp hJ hu hv
    -- Ear `p - a - L - b - c - q` has length `L.length + 3 ≥ 4`!
    let P := a :: (L ++ [b, c])
    have hPnd : P.Nodup := by
      have haNL : a ∉ L := fun h => (hJnotD a (hLmem a h)).1 rfl
      have hbNL : b ∉ L := fun h => (hJnotD b (hLmem b h)).2.1 rfl
      have hcNL : c ∉ L := fun h => (hJnotD c (hLmem c h)).2.2 rfl
      refine List.nodup_cons.mpr ⟨by simp [haNL, hab, hac],
        List.nodup_append.mpr ⟨hLsp.1, by simp [hbc], fun x hx y hy hxy => by
          subst hxy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl; exact hbNL hx; exact hcNL hx⟩⟩
    have hPch : P.IsChain G.Adj := by
      have hLbc : (L ++ [b, c]).IsChain G.Adj := by
        have hbc_ch : ([b, c] : List V).IsChain G.Adj := List.isChain_cons_cons.mpr ⟨hbc_e, List.isChain_singleton _⟩
        rw [List.isChain_append]
        refine ⟨hLsp.2, hbc_ch, fun x hx y hy => ?_⟩
        rw [List.getLast?_eq_some_getLast hLne] at hx; cases hx
        simp at hy; subst hy; rw [hLlast]; exact hvb
      exact List.isChain_cons.mpr ⟨fun y hy => by
        rw [List.head?_append, List.head?_eq_some_head hLne, Option.some_or] at hy; cases hy
        rw [hLhd]; exact hua.symm, hLbc⟩
    have hPmem : ∀ z ∈ P, z ∈ W := fun z hz => by
      simp only [P, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | hL | rfl | rfl; exact haW; exact hJW (hLmem z hL); exact hbW; exact hcW
    have hPne : P ≠ [] := List.cons_ne_nil _ _
    have hPlast : P.getLast hPne = c := by simp [P]
    exact hno_ear4 p q hp hq hpq P ⟨hPnd, hPch⟩ hPmem (by simp [P]; have := List.length_pos_iff.mpr hLne; omega)
      hPne hpa (by rw [hPlast]; exact hcq)
  have hno_bc : ¬ ((∃ u ∈ J, G.Adj u b) ∧ (∃ v ∈ J, G.Adj v c)) := by
    rintro ⟨⟨u, hu, hub⟩, ⟨v, hv, hvc⟩⟩
    obtain ⟨L, hLsp, hLmem, hLne, hLhd, hLlast⟩ := exists_simplePath_in_comp hJ hu hv
    -- Ear `p - a - b - L - c - q` has length `L.length + 3 ≥ 4`!
    let P := a :: b :: (L ++ [c])
    have haNL : a ∉ L := fun h => (hJnotD a (hLmem a h)).1 rfl
    have hbNL : b ∉ L := fun h => (hJnotD b (hLmem b h)).2.1 rfl
    have hcNL : c ∉ L := fun h => (hJnotD c (hLmem c h)).2.2 rfl
    have hPnd : P.Nodup := List.nodup_cons.mpr ⟨by simp [hab, haNL, hac],
      List.nodup_cons.mpr ⟨by simp [hbNL, hbc],
        List.nodup_append.mpr ⟨hLsp.1, List.nodup_singleton c, fun x hx y hy hxy => by
          subst hxy; rw [List.mem_singleton.mp hy] at hx; exact hcNL hx⟩⟩⟩
    have hPch : P.IsChain G.Adj := by
      have hLc : (L ++ [c]).IsChain G.Adj := by
        rw [List.isChain_append]
        refine ⟨hLsp.2, List.isChain_singleton _, fun x hx y hy => ?_⟩
        rw [List.getLast?_eq_some_getLast hLne] at hx; cases hx
        simp at hy; subst hy; rw [hLlast]; exact hvc
      refine List.isChain_cons_cons.mpr ⟨hab_e, List.isChain_cons.mpr ⟨fun y hy => ?_, hLc⟩⟩
      rw [List.head?_append, List.head?_eq_some_head hLne, Option.some_or] at hy; cases hy
      rw [hLhd]; exact hub.symm
    have hPmem : ∀ z ∈ P, z ∈ W := fun z hz => by
      simp only [P, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | hL | rfl; exact haW; exact hbW; exact hJW (hLmem z hL); exact hcW
    have hPne : P ≠ [] := List.cons_ne_nil _ _
    have hPlast : P.getLast hPne = c := by simp [P]
    exact hno_ear4 p q hp hq hpq P ⟨hPnd, hPch⟩ hPmem (by simp [P]; have := List.length_pos_iff.mpr hLne; omega)
      hPne hpa (by rw [hPlast]; exact hcq)
  -- Helper: prefix `q - c - b - a` onto any path in `J` from a neighbor of `a` to a neighbor of `r ∈ Q` forces `r = q`!
  have ha_only_q : (∃ u ∈ J, G.Adj u a) → ∀ v ∈ J, ∀ r ∈ Q, G.Adj v r → r = q := by
    rintro ⟨u, hu, hua⟩ v hv r hr hvr
    by_contra hrq
    obtain ⟨L, hLsp, hLmem, hLne, hLhd, hLlast⟩ := exists_simplePath_in_comp hJ hu hv
    let P := c :: b :: a :: L
    have haNL : a ∉ L := fun h => (hJnotD a (hLmem a h)).1 rfl
    have hbNL : b ∉ L := fun h => (hJnotD b (hLmem b h)).2.1 rfl
    have hcNL : c ∉ L := fun h => (hJnotD c (hLmem c h)).2.2 rfl
    have hPnd : P.Nodup := List.nodup_cons.mpr ⟨by simp [hbc.symm, hac.symm, hcNL],
      List.nodup_cons.mpr ⟨by simp [hab.symm, hbNL], List.nodup_cons.mpr ⟨haNL, hLsp.1⟩⟩⟩
    have hPch : P.IsChain G.Adj := List.isChain_cons_cons.mpr ⟨hbc_e.symm,
      List.isChain_cons_cons.mpr ⟨hab_e.symm, List.isChain_cons.mpr ⟨fun y hy => by
        rw [List.head?_eq_some_head hLne] at hy; cases hy; rw [hLhd]; exact hua.symm, hLsp.2⟩⟩⟩
    have hPmem : ∀ z ∈ P, z ∈ W := fun z hz => by
      simp only [P, List.mem_cons] at hz
      rcases hz with rfl | rfl | rfl | hL; exact hcW; exact hbW; exact haW; exact hJW (hLmem z hL)
    have hPne : P ≠ [] := List.cons_ne_nil _ _
    have hPlast : P.getLast hPne = v := by simp [P, List.getLast_cons hLne, hLlast]
    exact hno_ear4 q r hq hr (Ne.symm hrq) P ⟨hPnd, hPch⟩ hPmem (by simp [P]; have := List.length_pos_iff.mpr hLne; omega)
      hPne hcq.symm (by rw [hPlast]; exact hvr)
  have hc_only_p : (∃ u ∈ J, G.Adj u c) → ∀ v ∈ J, ∀ r ∈ Q, G.Adj v r → r = p := by
    rintro ⟨u, hu, huc⟩ v hv r hr hvr
    by_contra hrp
    obtain ⟨L, hLsp, hLmem, hLne, hLhd, hLlast⟩ := exists_simplePath_in_comp hJ hu hv
    let P := a :: b :: c :: L
    have haNL : a ∉ L := fun h => (hJnotD a (hLmem a h)).1 rfl
    have hbNL : b ∉ L := fun h => (hJnotD b (hLmem b h)).2.1 rfl
    have hcNL : c ∉ L := fun h => (hJnotD c (hLmem c h)).2.2 rfl
    have hPnd : P.Nodup := List.nodup_cons.mpr ⟨by simp [hab, hac, haNL],
      List.nodup_cons.mpr ⟨by simp [hbc, hbNL], List.nodup_cons.mpr ⟨hcNL, hLsp.1⟩⟩⟩
    have hPch : P.IsChain G.Adj := List.isChain_cons_cons.mpr ⟨hab_e,
      List.isChain_cons_cons.mpr ⟨hbc_e, List.isChain_cons.mpr ⟨fun y hy => by
        rw [List.head?_eq_some_head hLne] at hy; cases hy; rw [hLhd]; exact huc.symm, hLsp.2⟩⟩⟩
    have hPmem : ∀ z ∈ P, z ∈ W := fun z hz => by
      simp only [P, List.mem_cons] at hz
      rcases hz with rfl | rfl | rfl | hL; exact haW; exact hbW; exact hcW; exact hJW (hLmem z hL)
    have hPne : P ≠ [] := List.cons_ne_nil _ _
    have hPlast : P.getLast hPne = v := by simp [P, List.getLast_cons hLne, hLlast]
    exact hno_ear4 p r hp hr (Ne.symm hrp) P ⟨hPnd, hPch⟩ hPmem (by simp [P]; have := List.length_pos_iff.mpr hLne; omega)
      hPne hpa (by rw [hPlast]; exact hvr)
  -- Case split on which vertices of `{a, b, c}` are touched by `J`!
  by_cases hta : ∃ u ∈ J, G.Adj u a
  · have hnb : ∀ v ∈ J, ¬ G.Adj v b := fun v hv hvb => hno_ab ⟨hta, ⟨v, hv, hvb⟩⟩
    by_cases htc : ∃ v ∈ J, G.Adj v c
    · -- Case 3a: touches `a` and `c` (misses `b`, misses all of `Q`)!
      have hnoQ : ∀ v ∈ J, ∀ r ∈ Q, ¬ G.Adj v r := fun v hv r hr hvr =>
        hpq ((hc_only_p htc v hv r hr hvr).symm.trans (ha_only_q hta v hv r hr hvr))
      -- Every neighbor of `a` equals every neighbor of `c` (else length ≥ 2 path gives `p - a - L - c - q` of length ≥ 4)!
      have hsame_ac : ∀ u ∈ J, ∀ v ∈ J, G.Adj u a → G.Adj v c → u = v := by
        intro u hu v hv hua hvc
        by_contra huv
        obtain ⟨L, hLsp, hLmem, hLne, hLhd, hLlast⟩ := exists_simplePath_in_comp hJ hu hv
        have hL2 : 2 ≤ L.length := by
          by_contra hlt; have h1 : L.length = 1 := by have := List.length_pos_iff.mpr hLne; omega
          have : L.head hLne = L.getLast hLne := by rw [List.head_eq_getElem hLne, List.getLast_eq_getElem hLne]; congr 1; omega
          rw [hLhd, hLlast] at this; exact huv this
        let P := a :: (L ++ [c])
        have haNL : a ∉ L := fun h => (hJnotD a (hLmem a h)).1 rfl
        have hcNL : c ∉ L := fun h => (hJnotD c (hLmem c h)).2.2 rfl
        have hPnd : P.Nodup := List.nodup_cons.mpr ⟨by simp [haNL, hac],
          List.nodup_append.mpr ⟨hLsp.1, List.nodup_singleton c, fun x hx y hy hxy => by
            subst hxy; rw [List.mem_singleton.mp hy] at hx; exact hcNL hx⟩⟩
        have hPch : P.IsChain G.Adj := List.isChain_cons.mpr ⟨fun y hy => by
          rw [List.head?_append, List.head?_eq_some_head hLne, Option.some_or] at hy; cases hy
          rw [hLhd]; exact hua.symm, by
            rw [List.isChain_append]; refine ⟨hLsp.2, List.isChain_singleton _, fun x hx y hy => ?_⟩
            rw [List.getLast?_eq_some_getLast hLne] at hx; cases hx
            simp at hy; subst hy; rw [hLlast]; exact hvc⟩
        have hPmem : ∀ z ∈ P, z ∈ W := fun z hz => by
          simp only [P, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hz
          rcases hz with rfl | hL | rfl; exact haW; exact hJW (hLmem z hL); exact hcW
        have hPne : P ≠ [] := List.cons_ne_nil _ _
        have hPlast : P.getLast hPne = c := by simp [P]
        exact hno_ear4 p q hp hq hpq P ⟨hPnd, hPch⟩ hPmem (by simp [P]; omega) hPne hpa (by rw [hPlast]; exact hcq)
      obtain ⟨u0, hu0J, hu0a⟩ := hta
      obtain ⟨v0, hv0J, hv0c⟩ := htc
      have huv0 : u0 = v0 := hsame_ac u0 hu0J v0 hv0J hu0a hv0c
      subst huv0
      have hJeq : J = {u0} := card_eq_one_of_single_attachment h2c hJH hu0J ⟨p, hQH hp, fun h => (mem_sdiff.mp (hJW h)).2 hp⟩
        fun v hv w hw hvw => by
          obtain ⟨hwH, hwNJ⟩ := mem_sdiff.mp hw
          by_cases hwQ : w ∈ Q
          · exact (hnoQ v hv w hwQ hvw).elim
          · by_cases hwD : w ∈ D
            · simp only [D, mem_insert, mem_singleton] at hwD
              rcases hwD with rfl | rfl | rfl
              · exact hsame_ac v hv u0 hu0J hvw hv0c
              · exact (hnb v hv hvw).elim
              · exact (hsame_ac u0 hu0J v hv hu0a hvw).symm
            · exact (hwNJ (componentsIn_no_edge_out hJ hv (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hwH, hwQ⟩, hwD⟩) hvw)).elim
      subst hJeq
      have hE0 : edgeCountIn G ({u0} : Finset V) = 0 := by
        rw [edgeCountIn_eq_zero_iff]; intro x hx y hy hadj
        rw [mem_singleton.mp hx, mem_singleton.mp hy] at hadj; exact G.loopless.irrefl _ hadj
      have hcr : crossEdges G (Q ∪ D) {u0} ≤ 2 := by
        rw [crossEdges_comm, crossEdges_eq_sum_degIn, sum_singleton]
        have hsub : (Q ∪ D).filter (G.Adj u0) ⊆ {a, c} := fun w hw => by
          obtain ⟨hwQD, hadj⟩ := mem_filter.mp hw
          rcases mem_union.mp hwQD with hwQ | hwD
          · exact (hnoQ u0 (mem_singleton_self _) w hwQ hadj).elim
          · simp only [D, mem_insert, mem_singleton] at hwD
            rcases hwD with rfl | rfl | rfl
            · exact mem_insert_self _ _
            · exact (hnb u0 (mem_singleton_self _) hadj).elim
            · exact mem_insert_of_mem (mem_singleton_self _)
        exact (card_le_card hsub).trans card_le_two
      dsimp only [D] at hcr; rw [hE0, card_singleton]; omega
    · -- Case 3c (at `a`): touches ONLY `a` in `D`, and ONLY `q` in `Q`!
      push Not at htc
      have hJ_comp_aq : J ∈ componentsIn G (H \ ({a, q} : Finset V)) := by
        refine mem_componentsIn_of_isolated (fun z hz => mem_sdiff.mpr ⟨hJH hz, fun h => by
          simp only [mem_insert, mem_singleton] at h
          rcases h with hza | hzq; exact (hJnotD z hz).1 hza; exact (mem_sdiff.mp (hJW hz)).2 (hzq ▸ hq)⟩)
          (componentsIn_nonempty hJ) (componentsIn_connected hJ) fun x hx y hy hxy => ?_
        obtain ⟨hyH, hyNaq⟩ := mem_sdiff.mp hy
        simp only [mem_insert, mem_singleton, not_or] at hyNaq
        by_cases hyQ : y ∈ Q
        · exact (hyNaq.2 (ha_only_q hta x hx y hyQ hxy)).elim
        · by_cases hyD : y ∈ D
          · simp only [D, mem_insert, mem_singleton] at hyD
            rcases hyD with rfl | rfl | rfl
            · exact (hyNaq.1 rfl).elim
            · exact (hnb x hx hxy).elim
            · exact (htc x hx hxy).elim
          · exact componentsIn_no_edge_out hJ hx (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hyH, hyQ⟩, hyD⟩) hxy
      have haq_ne : a ≠ q := fun h => (mem_sdiff.mp haW).2 (h ▸ hq)
      have hshort_aq : ∀ L : List V, IsSimplePath G L → (∀ x ∈ L, x ∈ J) → 3 ≤ L.length →
          ∀ hne : L ≠ [], ∀ w1 ∈ ({a, q} : Finset V), ∀ w2 ∈ ({a, q} : Finset V),
            G.Adj w1 (L.head hne) → G.Adj w2 (L.getLast hne) → w1 = w2 := by
        intro L hLsp hLmem hL3 hLne w1 hw1 w2 hw2 h1 h2
        by_contra h12
        simp only [mem_insert, mem_singleton] at hw1 hw2
        have hbad : ∀ M : List V, IsSimplePath G M → (∀ x ∈ M, x ∈ J) → 3 ≤ M.length →
            ∀ hM : M ≠ [], G.Adj a (M.head hM) → G.Adj (M.getLast hM) q → False := by
          intro M hMsp hMmem hM3 hM haM hMq
          have haNM : a ∉ M := fun h => (hJnotD a (hMmem a h)).1 rfl
          let P := a :: M
          have hPsp : IsSimplePath G P := ⟨List.nodup_cons.mpr ⟨haNM, hMsp.1⟩,
            List.isChain_cons.mpr ⟨fun y hy => by rw [List.head?_eq_some_head hM] at hy; cases hy; exact haM, hMsp.2⟩⟩
          exact hno_ear4 p q hp hq hpq P hPsp
            (fun z hz => by rcases List.mem_cons.mp hz with rfl | hM'; exact haW; exact hJW (hMmem z hM'))
            (by simp [P]; omega) (List.cons_ne_nil _ _) hpa (by simp [P, List.getLast_cons hM]; exact hMq)
        rcases hw1 with rfl | rfl <;> rcases hw2 with rfl | rfl
        · exact h12 rfl
        · exact hbad L hLsp hLmem hL3 hLne h1 h2.symm
        · exact hbad L.reverse hLsp.reverse (fun z hz => hLmem z (List.mem_reverse.mp hz)) (by simp; omega)
            (List.reverse_ne_nil_iff.mpr hLne) (by rw [List.head_reverse]; exact h2) (by rw [List.getLast_reverse]; exact h1.symm)
        · exact h12 rfl
      have hcr_eq : crossEdges G (Q ∪ D) J = crossEdges G ({a, q} : Finset V) J := by
        rw [crossEdges_comm, crossEdges_eq_sum_degIn, crossEdges_comm, crossEdges_eq_sum_degIn]
        refine sum_congr rfl fun v hv => ?_
        unfold degIn; congr 1; ext w; simp only [mem_filter, mem_union, mem_insert, mem_singleton]
        constructor
        · rintro ⟨hwQ | hwD, hadj⟩
          · exact ⟨Or.inr (ha_only_q hta v hv w hwQ hadj), hadj⟩
          · simp only [D, mem_insert, mem_singleton] at hwD
            rcases hwD with rfl | rfl | rfl
            · exact ⟨Or.inl rfl, hadj⟩
            · exact (hnb v hv hadj).elim
            · exact (htc v hv hadj).elim
        · rintro ⟨rfl | rfl, hadj⟩
          · exact ⟨Or.inr (mem_insert_self _ _), hadj⟩
          · exact ⟨Or.inl hq, hadj⟩
      rw [hcr_eq]
      rcases port_component_classification h2c (insert_subset (mem_sdiff.mp haW).1 (singleton_subset_iff.mpr (hQH hq)))
          (by rw [card_pair haq_ne]) hJ_comp_aq hshort_aq with hJ1 | hJ2 | ⟨_, ctr, hctrJ, w0, _, _, hstar_ind, hstar_port⟩
      · have hE0 : edgeCountIn G J = 0 := by
          obtain ⟨v, rfl⟩ := card_eq_one.mp hJ1
          rw [edgeCountIn_eq_zero_iff]; intro x hx y hy hadj
          rw [mem_singleton.mp hx, mem_singleton.mp hy] at hadj; exact G.loopless.irrefl _ hadj
        have hcr2 : crossEdges G ({a, q} : Finset V) J ≤ 2 * J.card := by
          have := crossEdges_le_mul G ({a, q} : Finset V) J; rw [card_pair haq_ne] at this; omega
        omega
      · have hE1 : edgeCountIn G J ≤ 1 := by
          have h2 := two_mul_edgeCountIn_eq_sum_degIn G J
          have hle : ∑ v ∈ J, degIn G J v ≤ ∑ _v ∈ J, 1 := sum_le_sum fun v hv => by
            have hsub : J.filter (G.Adj v) ⊆ J.erase v := fun w hw =>
              mem_erase.mpr ⟨(mem_filter.mp hw).2.ne.symm, (mem_filter.mp hw).1⟩
            have := card_le_card hsub; rw [card_erase_of_mem hv, hJ2] at this; exact this
          simp only [sum_const, smul_eq_mul, mul_one, hJ2] at hle; omega
        have hcr4 : crossEdges G ({a, q} : Finset V) J ≤ 4 := by
          have := crossEdges_le_mul G ({a, q} : Finset V) J; rw [card_pair haq_ne, hJ2] at this; exact this
        omega
      · have hEJ : edgeCountIn G J ≤ (J.erase ctr).card := by
          have hsp := edgeCountIn_erase G hctrJ
          have h0 : edgeCountIn G (J.erase ctr) = 0 := by
            rw [edgeCountIn_eq_zero_iff]; exact hstar_ind
          have hd : degIn G J ctr ≤ (J.erase ctr).card :=
            card_le_card fun y hy => mem_erase.mpr ⟨(mem_filter.mp hy).2.ne.symm, (mem_filter.mp hy).1⟩
          omega
        have hcrJ : crossEdges G ({a, q} : Finset V) J = degIn G ({a, q} : Finset V) ctr +
            ∑ u ∈ J.erase ctr, degIn G ({a, q} : Finset V) u := by
          rw [crossEdges_comm, crossEdges_eq_sum_degIn, ← add_sum_erase _ _ hctrJ]
        have hctr2 : degIn G ({a, q} : Finset V) ctr ≤ 2 := (degIn_le_card G _ _).trans card_le_two
        have hsum_leaf : ∑ u ∈ J.erase ctr, degIn G ({a, q} : Finset V) u ≤ (J.erase ctr).card := by
          calc ∑ u ∈ J.erase ctr, degIn G ({a, q} : Finset V) u
              ≤ ∑ _u ∈ J.erase ctr, 1 := sum_le_sum fun u hu => by
                have hsub : ({a, q} : Finset V).filter (G.Adj u) ⊆ {w0} := fun w hw =>
                  mem_singleton.mpr ((hstar_port u hu w (mem_filter.mp hw).1).mp (mem_filter.mp hw).2)
                exact (card_le_card hsub).trans (by simp)
            _ = (J.erase ctr).card := by simp
        have her := card_erase_of_mem hctrJ
        omega
  · -- Does NOT touch `a`!
    push Not at hta
    by_cases htc : ∃ u ∈ J, G.Adj u c
    · -- Case 3c (at `c`, symmetric to `a`): touches ONLY `c` in `D`, and ONLY `p` in `Q`!
      have hnb : ∀ v ∈ J, ¬ G.Adj v b := fun v hv hvb => hno_bc ⟨⟨v, hv, hvb⟩, htc⟩
      have hJ_comp_cp : J ∈ componentsIn G (H \ ({c, p} : Finset V)) := by
        refine mem_componentsIn_of_isolated (fun z hz => mem_sdiff.mpr ⟨hJH hz, fun h => by
          simp only [mem_insert, mem_singleton] at h
          rcases h with hzc | hzp; exact (hJnotD z hz).2.2 hzc; exact (mem_sdiff.mp (hJW hz)).2 (hzp ▸ hp)⟩)
          (componentsIn_nonempty hJ) (componentsIn_connected hJ) fun x hx y hy hxy => ?_
        obtain ⟨hyH, hyNcp⟩ := mem_sdiff.mp hy
        simp only [mem_insert, mem_singleton, not_or] at hyNcp
        by_cases hyQ : y ∈ Q
        · exact (hyNcp.2 (hc_only_p htc x hx y hyQ hxy)).elim
        · by_cases hyD : y ∈ D
          · simp only [D, mem_insert, mem_singleton] at hyD
            rcases hyD with rfl | rfl | rfl
            · exact (hta x hx hxy).elim
            · exact (hnb x hx hxy).elim
            · exact (hyNcp.1 rfl).elim
          · exact componentsIn_no_edge_out hJ hx (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hyH, hyQ⟩, hyD⟩) hxy
      have hcp_ne : c ≠ p := fun h => (mem_sdiff.mp hcW).2 (h ▸ hp)
      have hshort_cp : ∀ L : List V, IsSimplePath G L → (∀ x ∈ L, x ∈ J) → 3 ≤ L.length →
          ∀ hne : L ≠ [], ∀ w1 ∈ ({c, p} : Finset V), ∀ w2 ∈ ({c, p} : Finset V),
            G.Adj w1 (L.head hne) → G.Adj w2 (L.getLast hne) → w1 = w2 := by
        intro L hLsp hLmem hL3 hLne w1 hw1 w2 hw2 h1 h2
        by_contra h12
        simp only [mem_insert, mem_singleton] at hw1 hw2
        have hbad : ∀ M : List V, IsSimplePath G M → (∀ x ∈ M, x ∈ J) → 3 ≤ M.length →
            ∀ hM : M ≠ [], G.Adj c (M.head hM) → G.Adj (M.getLast hM) p → False := by
          intro M hMsp hMmem hM3 hM hcM hMp
          have hcNM : c ∉ M := fun h => (hJnotD c (hMmem c h)).2.2 rfl
          let P := c :: M
          have hPsp : IsSimplePath G P := ⟨List.nodup_cons.mpr ⟨hcNM, hMsp.1⟩,
            List.isChain_cons.mpr ⟨fun y hy => by rw [List.head?_eq_some_head hM] at hy; cases hy; exact hcM, hMsp.2⟩⟩
          exact hno_ear4 q p hq hp hpq.symm P hPsp
            (fun z hz => by rcases List.mem_cons.mp hz with rfl | hM'; exact hcW; exact hJW (hMmem z hM'))
            (by simp [P]; omega) (List.cons_ne_nil _ _) hcq.symm (by simp [P, List.getLast_cons hM]; exact hMp)
        rcases hw1 with rfl | rfl <;> rcases hw2 with rfl | rfl
        · exact h12 rfl
        · exact hbad L hLsp hLmem hL3 hLne h1 h2.symm
        · exact hbad L.reverse hLsp.reverse (fun z hz => hLmem z (List.mem_reverse.mp hz)) (by simp; omega)
            (List.reverse_ne_nil_iff.mpr hLne) (by rw [List.head_reverse]; exact h2) (by rw [List.getLast_reverse]; exact h1.symm)
        · exact h12 rfl
      have hcr_eq : crossEdges G (Q ∪ D) J = crossEdges G ({c, p} : Finset V) J := by
        rw [crossEdges_comm, crossEdges_eq_sum_degIn, crossEdges_comm, crossEdges_eq_sum_degIn]
        refine sum_congr rfl fun v hv => ?_
        unfold degIn; congr 1; ext w; simp only [mem_filter, mem_union, mem_insert, mem_singleton]
        constructor
        · rintro ⟨hwQ | hwD, hadj⟩
          · exact ⟨Or.inr (hc_only_p htc v hv w hwQ hadj), hadj⟩
          · simp only [D, mem_insert, mem_singleton] at hwD
            rcases hwD with rfl | rfl | rfl
            · exact (hta v hv hadj).elim
            · exact (hnb v hv hadj).elim
            · exact ⟨Or.inl rfl, hadj⟩
        · rintro ⟨rfl | rfl, hadj⟩
          · exact ⟨Or.inr (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))), hadj⟩
          · exact ⟨Or.inl hp, hadj⟩
      rw [hcr_eq]
      rcases port_component_classification h2c (insert_subset (mem_sdiff.mp hcW).1 (singleton_subset_iff.mpr (hQH hp)))
          (by rw [card_pair hcp_ne]) hJ_comp_cp hshort_cp with hJ1 | hJ2 | ⟨_, ctr, hctrJ, w0, _, _, hstar_ind, hstar_port⟩
      · have hE0 : edgeCountIn G J = 0 := by
          obtain ⟨v, rfl⟩ := card_eq_one.mp hJ1
          rw [edgeCountIn_eq_zero_iff]; intro x hx y hy hadj
          rw [mem_singleton.mp hx, mem_singleton.mp hy] at hadj; exact G.loopless.irrefl _ hadj
        have hcr2 : crossEdges G ({c, p} : Finset V) J ≤ 2 * J.card := by
          have := crossEdges_le_mul G ({c, p} : Finset V) J; rw [card_pair hcp_ne] at this; omega
        omega
      · have hE1 : edgeCountIn G J ≤ 1 := by
          have h2 := two_mul_edgeCountIn_eq_sum_degIn G J
          have hle : ∑ v ∈ J, degIn G J v ≤ ∑ _v ∈ J, 1 := sum_le_sum fun v hv => by
            have hsub : J.filter (G.Adj v) ⊆ J.erase v := fun w hw =>
              mem_erase.mpr ⟨(mem_filter.mp hw).2.ne.symm, (mem_filter.mp hw).1⟩
            have := card_le_card hsub; rw [card_erase_of_mem hv, hJ2] at this; exact this
          simp only [sum_const, smul_eq_mul, mul_one, hJ2] at hle; omega
        have hcr4 : crossEdges G ({c, p} : Finset V) J ≤ 4 := by
          have := crossEdges_le_mul G ({c, p} : Finset V) J; rw [card_pair hcp_ne, hJ2] at this; exact this
        omega
      · have hEJ : edgeCountIn G J ≤ (J.erase ctr).card := by
          have hsp := edgeCountIn_erase G hctrJ
          have h0 : edgeCountIn G (J.erase ctr) = 0 := by
            rw [edgeCountIn_eq_zero_iff]; exact hstar_ind
          have hd : degIn G J ctr ≤ (J.erase ctr).card :=
            card_le_card fun y hy => mem_erase.mpr ⟨(mem_filter.mp hy).2.ne.symm, (mem_filter.mp hy).1⟩
          omega
        have hcrJ : crossEdges G ({c, p} : Finset V) J = degIn G ({c, p} : Finset V) ctr +
            ∑ u ∈ J.erase ctr, degIn G ({c, p} : Finset V) u := by
          rw [crossEdges_comm, crossEdges_eq_sum_degIn, ← add_sum_erase _ _ hctrJ]
        have hctr2 : degIn G ({c, p} : Finset V) ctr ≤ 2 := (degIn_le_card G _ _).trans card_le_two
        have hsum_leaf : ∑ u ∈ J.erase ctr, degIn G ({c, p} : Finset V) u ≤ (J.erase ctr).card := by
          calc ∑ u ∈ J.erase ctr, degIn G ({c, p} : Finset V) u
              ≤ ∑ _u ∈ J.erase ctr, 1 := sum_le_sum fun u hu => by
                have hsub : ({c, p} : Finset V).filter (G.Adj u) ⊆ {w0} := fun w hw =>
                  mem_singleton.mpr ((hstar_port u hu w (mem_filter.mp hw).1).mp (mem_filter.mp hw).2)
                exact (card_le_card hsub).trans (by simp)
            _ = (J.erase ctr).card := by simp
        have her := card_erase_of_mem hctrJ
        omega
    · -- Case 3b: touches ONLY `b` in `D`!
      push Not at htc
      obtain ⟨u0, hu0J, hu0b⟩ : ∃ u ∈ J, G.Adj u b := by
        obtain ⟨x, hx, h⟩ := htouch
        rcases h with ha | hb | hc
        · exact (hta x hx ha).elim
        · exact ⟨x, hx, hb⟩
        · exact (htc x hx hc).elim
      -- No path of length `≥ 2` in `J` connects a neighbor of `b` to a neighbor of any `r ∈ Q`!
      have hsame_bQ : ∀ u ∈ J, ∀ v ∈ J, ∀ r ∈ Q, G.Adj u b → G.Adj v r → u = v := by
        intro u hu v hv r hr hub hvr
        by_contra huv
        obtain ⟨L, hLsp, hLmem, hLne, hLhd, hLlast⟩ := exists_simplePath_in_comp hJ hu hv
        have hL2 : 2 ≤ L.length := by
          by_contra hlt; have h1 : L.length = 1 := by have := List.length_pos_iff.mpr hLne; omega
          have : L.head hLne = L.getLast hLne := by rw [List.head_eq_getElem hLne, List.getLast_eq_getElem hLne]; congr 1; omega
          rw [hLhd, hLlast] at this; exact huv this
        have haNL : a ∉ L := fun h => (hJnotD a (hLmem a h)).1 rfl
        have hbNL : b ∉ L := fun h => (hJnotD b (hLmem b h)).2.1 rfl
        have hcNL : c ∉ L := fun h => (hJnotD c (hLmem c h)).2.2 rfl
        by_cases hrp : r = p
        · -- Use `q - c - b - L - p` (length `L.length + 2 ≥ 4`)!
          let P := c :: b :: L
          have hPsp : IsSimplePath G P := ⟨List.nodup_cons.mpr ⟨by simp [hbc.symm, hcNL],
            List.nodup_cons.mpr ⟨hbNL, hLsp.1⟩⟩,
            List.isChain_cons_cons.mpr ⟨hbc_e.symm, List.isChain_cons.mpr ⟨fun y hy => by
              rw [List.head?_eq_some_head hLne] at hy; cases hy; rw [hLhd]; exact hub.symm, hLsp.2⟩⟩⟩
          exact hno_ear4 q p hq hp hpq.symm P hPsp
            (fun z hz => by rcases List.mem_cons.mp hz with rfl | h'; exact hcW; rcases List.mem_cons.mp h' with rfl | hL; exact hbW; exact hJW (hLmem z hL))
            (by simp [P]; omega) (List.cons_ne_nil _ _) hcq.symm (by simp [P, List.getLast_cons hLne, hLlast]; exact hrp ▸ hvr)
        · -- Use `p - a - b - L - r` (length `L.length + 2 ≥ 4`)!
          let P := a :: b :: L
          have hPsp : IsSimplePath G P := ⟨List.nodup_cons.mpr ⟨by simp [hab, haNL],
            List.nodup_cons.mpr ⟨hbNL, hLsp.1⟩⟩,
            List.isChain_cons_cons.mpr ⟨hab_e, List.isChain_cons.mpr ⟨fun y hy => by
              rw [List.head?_eq_some_head hLne] at hy; cases hy; rw [hLhd]; exact hub.symm, hLsp.2⟩⟩⟩
          exact hno_ear4 p r hp hr (Ne.symm hrp) P hPsp
            (fun z hz => by rcases List.mem_cons.mp hz with rfl | h'; exact haW; rcases List.mem_cons.mp h' with rfl | hL; exact hbW; exact hJW (hLmem z hL))
            (by simp [P]; omega) (List.cons_ne_nil _ _) hpa (by simp [P, List.getLast_cons hLne, hLlast]; exact hvr)
      -- By 2-connectivity (`H.erase b` is connected), `J` MUST touch some `r0 ∈ Q`!
      have hexQ : ∃ v0 ∈ J, ∃ r0 ∈ Q, G.Adj v0 r0 := by
        by_contra hnoQ; push Not at hnoQ
        have hEq := card_eq_one_of_single_attachment h2c (insert_subset (mem_sdiff.mp hbW).1 hJH)
          (mem_insert_self b J) ⟨p, hQH hp, fun h => by
            rcases mem_insert.mp h with rfl | hpJ
            · exact (mem_sdiff.mp hbW).2 hp
            · exact (mem_sdiff.mp (hJW hpJ)).2 hp⟩ fun v hv w hw hvw => by
          rcases mem_insert.mp hv with rfl | hvJ
          · rfl
          · exfalso
            obtain ⟨hwH, hwN⟩ := mem_sdiff.mp hw
            by_cases hwQ : w ∈ Q
            · exact hnoQ v hvJ w hwQ hvw
            · by_cases hwD : w ∈ D
              · simp only [D, mem_insert, mem_singleton] at hwD
                rcases hwD with rfl | rfl | rfl
                · exact hta v hvJ hvw
                · exact hwN (mem_insert_self _ _)
                · exact htc v hvJ hvw
              · exact hwN (mem_insert_of_mem (componentsIn_no_edge_out hJ hvJ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hwH, hwQ⟩, hwD⟩) hvw))
        have hu0_eq : u0 = b := by
          have : u0 ∈ ({b} : Finset V) := hEq ▸ mem_insert_of_mem hu0J
          exact mem_singleton.mp this
        exact (hJnotD u0 hu0J).2.1 hu0_eq
      obtain ⟨v0, hv0J, r0, hr0Q, hv0r0⟩ := hexQ
      have huv0 : u0 = v0 := hsame_bQ u0 hu0J v0 hv0J r0 hr0Q hu0b hv0r0
      subst huv0
      -- Every attachment of `J` to `H \ J` is `u0`!
      have hJeq : J = {u0} := card_eq_one_of_single_attachment h2c hJH hu0J ⟨p, hQH hp, fun h => (mem_sdiff.mp (hJW h)).2 hp⟩
        fun v hv w hw hvw => by
          obtain ⟨hwH, hwNJ⟩ := mem_sdiff.mp hw
          by_cases hwQ : w ∈ Q
          · exact (hsame_bQ u0 hu0J v hv w hwQ hu0b hvw).symm
          · by_cases hwD : w ∈ D
            · simp only [D, mem_insert, mem_singleton] at hwD
              rcases hwD with rfl | rfl | rfl
              · exact (hta v hv hvw).elim
              · exact hsame_bQ v hv u0 hu0J r0 hr0Q hvw hv0r0
              · exact (htc v hv hvw).elim
            · exact (hwNJ (componentsIn_no_edge_out hJ hv (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hwH, hwQ⟩, hwD⟩) hvw)).elim
      subst hJeq
      -- `u0` sees at most 2 vertices of `Q` (else a pair `≠ {p, q}` inserts disjointly with `[a, b, c]`)!
      have hQdeg2 : degIn G Q u0 ≤ 2 := by
        by_contra hgt
        have h3 : 3 ≤ (Q.filter (G.Adj u0)).card := by unfold degIn at hgt; omega
        -- Pick `r1 ∈ Q.filter (G.Adj u0)` with `r1 ∉ {p, q}` and any `r2 ∈ (Q.filter (G.Adj u0)).erase r1`!
        have hdiff_ne : ((Q.filter (G.Adj u0)) \ ({p, q} : Finset V)).Nonempty := card_pos.mp (by
          have h1 := card_sdiff_add_card_inter (Q.filter (G.Adj u0)) ({p, q} : Finset V)
          have h2 : ((Q.filter (G.Adj u0)) ∩ ({p, q} : Finset V)).card ≤ 2 :=
            (card_le_card inter_subset_right).trans card_le_two
          omega)
        obtain ⟨r1, hr1⟩ := hdiff_ne
        have hr1F := (mem_sdiff.mp hr1).1
        have hr1Npq := (mem_sdiff.mp hr1).2
        obtain ⟨r2, hr2⟩ := card_pos.mp (by rw [card_erase_of_mem hr1F]; omega : 0 < ((Q.filter (G.Adj u0)).erase r1).card)
        have hr21 : r2 ≠ r1 := (mem_erase.mp hr2).1
        have hr2F := (mem_erase.mp hr2).2
        have hdiff_pairs : ({p, q} : Finset V) ≠ {r1, r2} := fun h => hr1Npq (h ▸ mem_insert_self r1 {r2})
        have hDsp : IsSimplePath G [a, b, c] := ⟨by simp [hab, hac, hbc],
          List.isChain_cons_cons.mpr ⟨hab_e, List.isChain_cons_cons.mpr ⟨hbc_e, List.isChain_singleton _⟩⟩⟩
        have hDmem : ∀ z ∈ [a, b, c], z ∈ W := fun z hz => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl | rfl; exact haW; exact hbW; exact hcW
        have hbound := k8_two_ears_diff_pairs hQH hQ8 hclique hshort hp hq hpq
          (mem_filter.mp hr1F).1 (mem_filter.mp hr2F).1 hr21.symm hdiff_pairs
          hDsp hDmem (List.cons_ne_nil _ _) hpa hcq
          ⟨List.nodup_singleton u0, List.isChain_singleton u0⟩
          (fun z hz => by rw [List.mem_singleton.mp hz]; exact hJW (mem_singleton_self u0))
          (List.cons_ne_nil _ _) (mem_filter.mp hr1F).2.symm (mem_filter.mp hr2F).2
          (fun z hz hzu => by
            rw [List.mem_singleton.mp hzu] at hz
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
            have hnu := hJnotD u0 (mem_singleton_self u0)
            rcases hz with h | h | h; exact hnu.1 h; exact hnu.2.1 h; exact hnu.2.2 h)
        simp at hbound
      have hE0 : edgeCountIn G ({u0} : Finset V) = 0 := by
        rw [edgeCountIn_eq_zero_iff]; intro x hx y hy hadj
        rw [mem_singleton.mp hx, mem_singleton.mp hy] at hadj; exact G.loopless.irrefl _ hadj
      have hcr : crossEdges G (Q ∪ D) {u0} ≤ 3 := by
        rw [crossEdges_comm, crossEdges_eq_sum_degIn, sum_singleton]
        have hdisjQD : Disjoint Q D := Finset.disjoint_right.mpr fun z hz => (mem_sdiff.mp (hDsubW hz)).2
        have hsplit : degIn G (Q ∪ D) u0 = degIn G Q u0 + degIn G D u0 := by
          unfold degIn; rw [filter_union, card_union_of_disjoint (hdisjQD.mono (filter_subset _ _) (filter_subset _ _))]
        have hD1 : degIn G D u0 ≤ 1 := by
          have hsub : D.filter (G.Adj u0) ⊆ {b} := fun w hw => by
            obtain ⟨hwD, hadj⟩ := mem_filter.mp hw
            simp only [D, mem_insert, mem_singleton] at hwD
            rcases hwD with rfl | rfl | rfl
            · exact (hta u0 (mem_singleton_self _) hadj).elim
            · exact mem_singleton_self _
            · exact (htc u0 (mem_singleton_self _) hadj).elim
          exact (card_le_card hsub).trans (by simp)
        omega
      dsimp only [D] at hcr; rw [hE0, card_singleton]; omega

/-- **Section 10.4.1 Eight-Clique Elimination (`t874_no_k8`):**
    The saturated short block `G` on `H` cannot contain an 8-clique `Q` with `IsDegDeletion G H Q 4`
    and `16 ≤ H.card`. -/
theorem t874_no_k8 [DecidableEq V]
    {R B G : SimpleGraph V} [DecidableRel R.Adj] [DecidableRel B.Adj] [DecidableRel G.Adj]
    {A1 A2 A3 H Q : Finset V} {Small : V → Finset V}
    (ctx : T874ShortCtx R B G A1 A2 A3 H Small)
    (hH16 : 16 ≤ H.card) (hQ8 : Q.card = 8)
    (hclique : ∀ u ∈ Q, ∀ v ∈ Q, u ≠ v → G.Adj u v)
    (hdel4 : IsDegDeletion G H Q 4) :
    False := by
  have hQH : Q ⊆ H := hdel4.1
  let W := H \ Q
  have hWcard : W.card = H.card - 8 := by rw [card_sdiff_of_subset hQH, hQ8]
  have hW_edges : 3 * W.card + 4 ≤ edgeCountIn G W + crossEdges G Q W := by
    have hRleG := edgeCountIn_mono_graph ctx.hRG H
    have hdisjQW : Disjoint Q W := disjoint_sdiff
    have hHsplit : edgeCountIn R H = edgeCountIn R Q + edgeCountIn R W + crossEdges R Q W := by
      conv_lhs => rw [← union_sdiff_of_subset hQH]
      exact edgeCountIn_union_disjoint R hdisjQW
    have hQtri := tripartite_edgeCountIn_le_sq_div_three ctx.hT.1 ctx.hT.2.1 ctx.hT.2.2.1
      (hQH.trans ctx.hHsub) ctx.hnoR1 ctx.hnoR2 ctx.hnoR3
    rw [hQ8] at hQtri
    have harith := (cert_t874_ten_core_arith ctx.hHlo ctx.hHhi).2.2.2.2.2.2 8 (by decide)
    have hdelR := hdel4.mono_graph ctx.hRG
    have hRbd := hdelR.edgeCountIn_le
    rw [hQ8] at hRbd
    have hfloor := ctx.hfloor
    have h4 := (harith (by omega)).2.2
    have hWle := edgeCountIn_mono_graph ctx.hRG W
    have hcrle : crossEdges R Q W ≤ crossEdges G Q W := by
      rw [crossEdges_comm, crossEdges_eq_sum_degIn, crossEdges_comm, crossEdges_eq_sum_degIn]
      exact sum_le_sum fun v _ => degIn_mono_graph ctx.hRG Q v
    omega
  -- Step 1: No 3-interior ear of `Q` inside `W`!
  have hno_three_ear : ∀ (p q : V), p ∈ Q → q ∈ Q → p ≠ q → ∀ P : List V,
      IsSimplePath G P → (∀ z ∈ P, z ∈ W) → P.length = 3 → ∀ hne : P ≠ [],
      G.Adj p (P.head hne) → G.Adj (P.getLast hne) q → False := by
    intro p q hp hq hpq P hPsp hPmem hP3 hPne hpP hqP
    -- Unpack `P = [a, b, c]`.
    rcases P with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, t⟩⟩⟩⟩
    · exact hPne rfl
    · simp at hP3
    · simp at hP3
    · simp only [List.head_cons, List.getLast_cons_cons, List.getLast_singleton] at hpP hqP
      have haW : a ∈ W := hPmem a (by simp)
      have hbW : b ∈ W := hPmem b (by simp)
      have hcW : c ∈ W := hPmem c (by simp)
      have hnd := hPsp.1
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
      have hab : a ≠ b := hnd.1.1; have hac : a ≠ c := hnd.1.2; have hbc : b ≠ c := hnd.2.1
      have hch := hPsp.2
      simp only [List.isChain_cons_cons, List.isChain_singleton, and_true] at hch
      have hab_e : G.Adj a b := hch.1; have hbc_e : G.Adj b c := hch.2
      let D : Finset V := {a, b, c}
      have hDsubW : D ⊆ W := insert_subset haW (insert_subset hbW (singleton_subset_iff.mpr hcW))
      have hD3 : D.card = 3 := by
        rw [card_insert_of_notMem (by simp [hab, hac]), card_pair hbc]
      -- Bound EVERY component `J ∈ componentsIn G (W \ D)` by `≤ 3 * J.card`!
      have hcomp3 : ∀ J ∈ componentsIn G (W \ D),
          edgeCountIn G J + crossEdges G (Q ∪ D) J ≤ 3 * J.card := by
        intro J hJ
        by_cases htouch : ∃ x ∈ J, G.Adj x a ∨ G.Adj x b ∨ G.Adj x c
        · exact k8_three_ear_touching_bound ctx.h2cG hQH hQ8 hclique ctx.hshortG
            hp hq hpq haW hbW hcW hab hac hbc hpP hab_e hbc_e hqP hJ htouch
        · -- `J` misses ALL of `D`! Every `Q`-neighbor of `J` must lie in `{p, q}`!
          push Not at htouch
          have hJsubWD := componentsIn_subset hJ
          have hJW : J ⊆ W := hJsubWD.trans sdiff_subset
          have hJ_comp_W : J ∈ componentsIn G W :=
            mem_componentsIn_of_isolated hJW (componentsIn_nonempty hJ) (componentsIn_connected hJ)
              fun x hx y hy hxy => by
                by_cases hyD : y ∈ D
                · simp only [D, mem_insert, mem_singleton] at hyD
                  rcases hyD with rfl | rfl | rfl
                  · exact ((htouch x hx).1 hxy).elim
                  · exact ((htouch x hx).2.1 hxy).elim
                  · exact ((htouch x hx).2.2 hxy).elim
                · exact componentsIn_no_edge_out hJ hx (mem_sdiff.mpr ⟨hy, hyD⟩) hxy
          have hJ_only_pq : ∀ x ∈ J, ∀ r ∈ Q, G.Adj x r → r = p ∨ r = q := by
            intro x hx r hr hxr
            by_contra hnpq; push Not at hnpq
            -- By 2-connectivity, `J` has a second port `r' ∈ Q \ {r}`!
            obtain ⟨w1, hw1Q, w2, hw2Q, hw12, ⟨u1, hu1, h1⟩, ⟨u2, hu2, h2⟩⟩ :=
              comp_has_two_ports ctx.h2cG hQH (by omega) hJ_comp_W
            obtain ⟨r', hr'Q, hrr', v', hv'J, hvr'⟩ : ∃ r' ∈ Q, r' ≠ r ∧ ∃ v' ∈ J, G.Adj v' r' := by
              by_cases h1r : w1 = r
              · exact ⟨w2, hw2Q, fun h => hw12 (h1r.trans h.symm), u2, hu2, h2.symm⟩
              · exact ⟨w1, hw1Q, h1r, u1, hu1, h1.symm⟩
            obtain ⟨L, hLsp, hLmem, hLne, hLhd, hLlast⟩ := exists_simplePath_in_comp hJ hx hv'J
            have hdiff : ({p, q} : Finset V) ≠ {r, r'} := fun h => by
              have : r ∈ ({p, q} : Finset V) := h ▸ mem_insert_self r {r'}
              simp only [mem_insert, mem_singleton] at this
              rcases this with h1' | h2'; exact hnpq.1 h1'; exact hnpq.2 h2'
            have hbound := k8_two_ears_diff_pairs hQH hQ8 hclique ctx.hshortG
              hp hq hpq hr hr'Q hrr'.symm hdiff
              hPsp hPmem hPne hpP hqP hLsp (fun z hz => hJW (hLmem z hz)) hLne
              (hLhd ▸ hxr.symm) (hLlast ▸ hvr')
              (fun z hzP hzL => (mem_sdiff.mp (hJsubWD (hLmem z hzL))).2 (by
                simp only [D, mem_insert, mem_singleton]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hzP; exact hzP))
            have hL1 : 1 ≤ L.length := List.length_pos_iff.mpr hLne
            omega
          have hcr_eq : crossEdges G (Q ∪ D) J = crossEdges G ({p, q} : Finset V) J := by
            rw [crossEdges_comm, crossEdges_eq_sum_degIn, crossEdges_comm, crossEdges_eq_sum_degIn]
            refine sum_congr rfl fun v hv => ?_
            unfold degIn; congr 1; ext w; simp only [mem_filter, mem_union, mem_insert, mem_singleton]
            constructor
            · rintro ⟨hwQ | hwD, hadj⟩
              · exact ⟨hJ_only_pq v hv w hwQ hadj, hadj⟩
              · simp only [D, mem_insert, mem_singleton] at hwD
                rcases hwD with rfl | rfl | rfl
                · exact ((htouch v hv).1 hadj).elim
                · exact ((htouch v hv).2.1 hadj).elim
                · exact ((htouch v hv).2.2 hadj).elim
            · rintro ⟨rfl | rfl, hadj⟩
              · exact ⟨Or.inl hp, hadj⟩
              · exact ⟨Or.inl hq, hadj⟩
          -- Does `J` contain a 3-interior ear of `{p, q}`?
          by_cases hJ3ear : ∃ L : List V, IsSimplePath G L ∧ (∀ z ∈ L, z ∈ J) ∧ 3 ≤ L.length ∧
              ∃ hLne : L ≠ [], G.Adj p (L.head hLne) ∧ G.Adj (L.getLast hLne) q
          · obtain ⟨L, hLsp, hLmem, hLge3, hLne, hpL, hqL⟩ := hJ3ear
            have hLle3 := k8_one_ear_cycle hQH hQ8 hclique ctx.hshortG hp hq hpq hLsp
              (fun z hz => hJW (hLmem z hz)) hLne hpL hqL
            have hL3 : L.length = 3 := by omega
            rcases L with _ | ⟨a', _ | ⟨b', _ | ⟨c', _ | ⟨d', t'⟩⟩⟩⟩
            · exact (hLne rfl).elim
            · simp at hL3
            · simp at hL3
            · simp only [List.head_cons, List.getLast_cons_cons, List.getLast_singleton] at hpL hqL
              have ha'J : a' ∈ J := hLmem a' (by simp)
              have hb'J : b' ∈ J := hLmem b' (by simp)
              have hc'J : c' ∈ J := hLmem c' (by simp)
              have hnd' := hLsp.1
              simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd'
              have hab' : a' ≠ b' := hnd'.1.1; have hac' : a' ≠ c' := hnd'.1.2; have hbc' : b' ≠ c' := hnd'.2.1
              have hch' := hLsp.2
              simp only [List.isChain_cons_cons, List.isChain_singleton, and_true] at hch'
              let D' : Finset V := {a', b', c'}
              have hD'subJ : D' ⊆ J := insert_subset ha'J (insert_subset hb'J (singleton_subset_iff.mpr hc'J))
              have hD'3 : D'.card = 3 := by rw [card_insert_of_notMem (by simp [hab', hac']), card_pair hbc']
              -- `D'` contributes `≤ 3 + 6 = 9 = 3 * 3` (since `D'` only sees `{p, q}` in `Q`!)!
              have hD'bd : edgeCountIn G D' + crossEdges G ({p, q} : Finset V) D' ≤ 9 := by
                have hE3 : edgeCountIn G D' ≤ 3 := by
                  have h2 := two_mul_edgeCountIn_eq_sum_degIn G D'
                  have hle : ∑ v ∈ D', degIn G D' v ≤ ∑ _v ∈ D', 2 := sum_le_sum fun v hv => by
                    have hsub : D'.filter (G.Adj v) ⊆ D'.erase v := fun w hw =>
                      mem_erase.mpr ⟨(mem_filter.mp hw).2.ne.symm, (mem_filter.mp hw).1⟩
                    have := card_le_card hsub; rw [card_erase_of_mem hv, hD'3] at this; exact this
                  simp only [sum_const, smul_eq_mul, hD'3] at hle; omega
                have hcr6 : crossEdges G ({p, q} : Finset V) D' ≤ 6 := by
                  have := crossEdges_le_mul G ({p, q} : Finset V) D'; rw [card_pair hpq, hD'3] at this; exact this
                omega
              -- Every component `J' ∈ componentsIn G (J \ D')` is ALSO in `componentsIn G (W \ D')` AND touches `D'`!
              have hJ'_bound : ∀ J' ∈ componentsIn G (J \ D'),
                  edgeCountIn G J' + crossEdges G (Q ∪ D') J' ≤ 3 * J'.card := by
                intro J' hJ'
                have hJ'subJD' := componentsIn_subset hJ'
                have hJ'subJ : J' ⊆ J := hJ'subJD'.trans sdiff_subset
                have hJ'compW : J' ∈ componentsIn G (W \ D') :=
                  mem_componentsIn_of_isolated (fun z hz => mem_sdiff.mpr ⟨hJW (hJ'subJ hz), (mem_sdiff.mp (hJ'subJD' hz)).2⟩)
                    (componentsIn_nonempty hJ') (componentsIn_connected hJ') fun x hx y hy hxy => by
                      have hyJ : y ∈ J := componentsIn_no_edge_out hJ_comp_W (hJ'subJ hx) (mem_sdiff.mp hy).1 hxy
                      exact componentsIn_no_edge_out hJ' hx (mem_sdiff.mpr ⟨hyJ, (mem_sdiff.mp hy).2⟩) hxy
                -- `J'` MUST touch `D'` because `J` is connected and `D' ⊆ J` is nonempty!
                have hJ'touch : ∃ x ∈ J', G.Adj x a' ∨ G.Adj x b' ∨ G.Adj x c' := by
                  obtain ⟨u', hu'J'⟩ := componentsIn_nonempty hJ'
                  obtain ⟨M, hMsp, hMsub, hMne, hMhd, hMlast⟩ := componentsIn_connected hJ u' (hJ'subJ hu'J') a' ha'J
                  have hex : ∃ i : ℕ, ∃ hi : i + 1 < M.length, M[i]'(by omega) ∈ J' ∧ M[i + 1]'hi ∉ J' := by
                    by_contra hall; push Not at hall
                    have hAll : ∀ i : ℕ, (hi : i < M.length) → M[i]'hi ∈ J' := by
                      intro i; induction i with
                      | zero => intro hi; rw [← List.head_eq_getElem hMne, hMhd]; exact hu'J'
                      | succ k ih => intro hi; exact hall k hi (ih (by omega))
                    have ha'J' : a' ∈ J' := by
                      rw [← hMlast, List.getLast_eq_getElem hMne]
                      exact hAll (M.length - 1) (by have := List.length_pos_iff.mpr hMne; omega)
                    exact (mem_sdiff.mp (hJ'subJD' ha'J')).2 (mem_insert_self _ _)
                  obtain ⟨i, hi, hiJ', hi1NJ'⟩ := hex
                  have hadj := List.isChain_iff_getElem.mp hMsp.2 i hi
                  have hi1J := hMsub _ (List.getElem_mem hi)
                  have hi1D' : M[i + 1]'hi ∈ D' := by
                    by_contra hND'
                    exact hi1NJ' (componentsIn_no_edge_out hJ' hiJ' (mem_sdiff.mpr ⟨hi1J, hND'⟩) hadj)
                  simp only [D', mem_insert, mem_singleton] at hi1D'
                  rcases hi1D' with h1 | h2 | h3
                  · exact ⟨_, hiJ', Or.inl (h1 ▸ hadj)⟩
                  · exact ⟨_, hiJ', Or.inr (Or.inl (h2 ▸ hadj))⟩
                  · exact ⟨_, hiJ', Or.inr (Or.inr (h3 ▸ hadj))⟩
                exact k8_three_ear_touching_bound ctx.h2cG hQH hQ8 hclique ctx.hshortG
                  hp hq hpq (hJW ha'J) (hJW hb'J) (hJW hc'J) hab' hac' hbc' hpL hch'.1 hch'.2 hqL hJ'compW hJ'touch
              -- Decompose `J = D' ⊔ (J \ D')` and sum!
              rw [hcr_eq]
              have hJsplit : edgeCountIn G J = edgeCountIn G D' + edgeCountIn G (J \ D') + crossEdges G D' (J \ D') := by
                conv_lhs => rw [← union_sdiff_of_subset hD'subJ]
                exact edgeCountIn_union_disjoint G disjoint_sdiff
              have hcrSplit : crossEdges G ({p, q} : Finset V) J =
                  crossEdges G ({p, q} : Finset V) D' + crossEdges G ({p, q} : Finset V) (J \ D') := by
                rw [crossEdges_comm, crossEdges_eq_sum_degIn]
                conv_lhs => rw [← union_sdiff_of_subset hD'subJ]
                rw [sum_union disjoint_sdiff, ← crossEdges_eq_sum_degIn, ← crossEdges_eq_sum_degIn,
                  crossEdges_comm G D', crossEdges_comm G (J \ D')]
              have hsumJD' : edgeCountIn G (J \ D') + crossEdges G D' (J \ D') + crossEdges G ({p, q} : Finset V) (J \ D') ≤
                  3 * (J \ D').card := by
                have h1 := componentsIn_edgeCountIn_sum G (J \ D')
                have h2 := componentsIn_crossEdges_sum G D' (J \ D')
                have h3 := componentsIn_crossEdges_sum G ({p, q} : Finset V) (J \ D')
                have h4 := componentsIn_card_sum G (J \ D')
                rw [h1, h2, h3, ← h4, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
                refine sum_le_sum fun J' hJ' => ?_
                have hb := hJ'_bound J' hJ'
                have hle : crossEdges G D' J' + crossEdges G ({p, q} : Finset V) J' ≤ crossEdges G (Q ∪ D') J' := by
                  have hdisjQD' : Disjoint Q D' := Finset.disjoint_right.mpr fun z hz => (mem_sdiff.mp (hJW (hD'subJ hz))).2
                  rw [crossEdges_comm, crossEdges_eq_sum_degIn, crossEdges_comm, crossEdges_eq_sum_degIn,
                    crossEdges_comm, crossEdges_eq_sum_degIn, ← sum_add_distrib]
                  refine sum_le_sum fun v _ => ?_
                  have hsub1 : degIn G ({p, q} : Finset V) v ≤ degIn G Q v :=
                    degIn_mono_set G (insert_subset hp (singleton_subset_iff.mpr hq)) v
                  have hEq : degIn G (Q ∪ D') v = degIn G Q v + degIn G D' v := by
                    unfold degIn; rw [filter_union, card_union_of_disjoint (hdisjQD'.mono (filter_subset _ _) (filter_subset _ _))]
                  omega
                omega
              have hcard_split := card_sdiff_add_card_eq_card hD'subJ
              omega
            · simp at hL3
          · -- No 3-interior ear of `{p, q}` in `J`: call `port_component_classification` on `{p, q}`!
            push Not at hJ3ear
            have hJ_comp_pq : J ∈ componentsIn G (H \ ({p, q} : Finset V)) :=
              mem_componentsIn_of_isolated (fun z hz => mem_sdiff.mpr ⟨(hJW.trans sdiff_subset) hz, fun h => by
                simp only [mem_insert, mem_singleton] at h
                rcases h with rfl | rfl; exact (mem_sdiff.mp (hJW hz)).2 hp; exact (mem_sdiff.mp (hJW hz)).2 hq⟩)
                (componentsIn_nonempty hJ) (componentsIn_connected hJ) fun x hx y hy hxy => by
                  obtain ⟨hyH, hyNpq⟩ := mem_sdiff.mp hy
                  simp only [mem_insert, mem_singleton, not_or] at hyNpq
                  by_cases hyQ : y ∈ Q
                  · rcases hJ_only_pq x hx y hyQ hxy with rfl | rfl
                    · exact (hyNpq.1 rfl).elim
                    · exact (hyNpq.2 rfl).elim
                  · exact componentsIn_no_edge_out hJ_comp_W hx (mem_sdiff.mpr ⟨hyH, hyQ⟩) hxy
            have hshort_pq : ∀ L : List V, IsSimplePath G L → (∀ x ∈ L, x ∈ J) → 3 ≤ L.length →
                ∀ hne : L ≠ [], ∀ w1 ∈ ({p, q} : Finset V), ∀ w2 ∈ ({p, q} : Finset V),
                  G.Adj w1 (L.head hne) → G.Adj w2 (L.getLast hne) → w1 = w2 := by
              intro L hLsp hLmem hL3 hLne w1 hw1 w2 hw2 h1 h2
              by_contra h12
              simp only [mem_insert, mem_singleton] at hw1 hw2
              rcases hw1 with rfl | rfl <;> rcases hw2 with rfl | rfl
              · exact h12 rfl
              · exact hJ3ear L hLsp hLmem hL3 hLne h1 h2.symm
              · exact hJ3ear L.reverse hLsp.reverse (fun z hz => hLmem z (List.mem_reverse.mp hz)) (by simp; omega)
                  (List.reverse_ne_nil_iff.mpr hLne) (by rw [List.head_reverse]; exact h2) (by rw [List.getLast_reverse]; exact h1.symm)
              · exact h12 rfl
            rw [hcr_eq]
            rcases port_component_classification ctx.h2cG (insert_subset (hQH hp) (singleton_subset_iff.mpr (hQH hq)))
                (by rw [card_pair hpq]) hJ_comp_pq hshort_pq with hJ1 | hJ2 | ⟨_, ctr, hctrJ, w0, _, _, hstar_ind, hstar_port⟩
            · have hE0 : edgeCountIn G J = 0 := by
                obtain ⟨v, rfl⟩ := card_eq_one.mp hJ1
                rw [edgeCountIn_eq_zero_iff]; intro x hx y hy hadj
                rw [mem_singleton.mp hx, mem_singleton.mp hy] at hadj; exact G.loopless.irrefl _ hadj
              have hcr2 : crossEdges G ({p, q} : Finset V) J ≤ 2 * J.card := by
                have := crossEdges_le_mul G ({p, q} : Finset V) J; rw [card_pair hpq] at this; omega
              omega
            · have hE1 : edgeCountIn G J ≤ 1 := by
                have h2 := two_mul_edgeCountIn_eq_sum_degIn G J
                have hle : ∑ v ∈ J, degIn G J v ≤ ∑ _v ∈ J, 1 := sum_le_sum fun v hv => by
                  have hsub : J.filter (G.Adj v) ⊆ J.erase v := fun w hw =>
                    mem_erase.mpr ⟨(mem_filter.mp hw).2.ne.symm, (mem_filter.mp hw).1⟩
                  have := card_le_card hsub; rw [card_erase_of_mem hv, hJ2] at this; exact this
                simp only [sum_const, smul_eq_mul, mul_one, hJ2] at hle; omega
              have hcr4 : crossEdges G ({p, q} : Finset V) J ≤ 4 := by
                have := crossEdges_le_mul G ({p, q} : Finset V) J; rw [card_pair hpq, hJ2] at this; exact this
              omega
            · have hEJ : edgeCountIn G J ≤ (J.erase ctr).card := by
                have hsp := edgeCountIn_erase G hctrJ
                have h0 : edgeCountIn G (J.erase ctr) = 0 := by
                  rw [edgeCountIn_eq_zero_iff]; exact hstar_ind
                have hd : degIn G J ctr ≤ (J.erase ctr).card :=
                  card_le_card fun y hy => mem_erase.mpr ⟨(mem_filter.mp hy).2.ne.symm, (mem_filter.mp hy).1⟩
                omega
              have hcrJ : crossEdges G ({p, q} : Finset V) J = degIn G ({p, q} : Finset V) ctr +
                  ∑ u ∈ J.erase ctr, degIn G ({p, q} : Finset V) u := by
                rw [crossEdges_comm, crossEdges_eq_sum_degIn, ← add_sum_erase _ _ hctrJ]
              have hctr2 : degIn G ({p, q} : Finset V) ctr ≤ 2 := (degIn_le_card G _ _).trans card_le_two
              have hsum_leaf : ∑ u ∈ J.erase ctr, degIn G ({p, q} : Finset V) u ≤ (J.erase ctr).card := by
                calc ∑ u ∈ J.erase ctr, degIn G ({p, q} : Finset V) u
                    ≤ ∑ _u ∈ J.erase ctr, 1 := sum_le_sum fun u hu => by
                      have hsub : ({p, q} : Finset V).filter (G.Adj u) ⊆ {w0} := fun w hw =>
                        mem_singleton.mpr ((hstar_port u hu w (mem_filter.mp hw).1).mp (mem_filter.mp hw).2)
                      exact (card_le_card hsub).trans (by simp)
                  _ = (J.erase ctr).card := by simp
              have her := card_erase_of_mem hctrJ
              omega
      -- Charge `D` at `≤ 12` (via `hdel4.subset_contrib_le`) and all `J ∈ componentsIn G (W \ D)` at `≤ 3 * J.card`!
      have hD12 := hdel4.subset_contrib_le hDsubW
      rw [hD3] at hD12
      have hWsplit : edgeCountIn G W = edgeCountIn G D + edgeCountIn G (W \ D) + crossEdges G D (W \ D) := by
        conv_lhs => rw [← union_sdiff_of_subset hDsubW]
        exact edgeCountIn_union_disjoint G disjoint_sdiff
      have hcrW : crossEdges G Q W = crossEdges G Q D + crossEdges G Q (W \ D) := by
        rw [crossEdges_comm, crossEdges_eq_sum_degIn]
        conv_lhs => rw [← union_sdiff_of_subset hDsubW]
        rw [sum_union disjoint_sdiff, ← crossEdges_eq_sum_degIn, ← crossEdges_eq_sum_degIn,
          crossEdges_comm G D, crossEdges_comm G (W \ D)]
      have hWD_sum : edgeCountIn G (W \ D) + crossEdges G D (W \ D) + crossEdges G Q (W \ D) ≤ 3 * (W \ D).card := by
        rw [componentsIn_edgeCountIn_sum G (W \ D), componentsIn_crossEdges_sum G D (W \ D),
          componentsIn_crossEdges_sum G Q (W \ D), ← componentsIn_card_sum G (W \ D), mul_sum,
          ← sum_add_distrib, ← sum_add_distrib]
        refine sum_le_sum fun J hJ => ?_
        have hb := hcomp3 J hJ
        have hdisjQD : Disjoint Q D := Finset.disjoint_right.mpr fun z hz => (mem_sdiff.mp (hDsubW hz)).2
        have hEq : crossEdges G (Q ∪ D) J = crossEdges G Q J + crossEdges G D J := by
          rw [crossEdges_comm, crossEdges_eq_sum_degIn, crossEdges_comm, crossEdges_eq_sum_degIn,
            crossEdges_comm, crossEdges_eq_sum_degIn, ← sum_add_distrib]
          refine sum_congr rfl fun v _ => ?_
          unfold degIn; rw [filter_union, card_union_of_disjoint (hdisjQD.mono (filter_subset _ _) (filter_subset _ _))]
        omega
      have hcs := card_sdiff_add_card_eq_card hDsubW
      omega
    · simp at hP3
  -- Step 2: Classify every `J ∈ componentsIn G W` via `port_component_classification`!
  let CompsW := componentsIn G W
  let NontrivW := CompsW.filter (fun J => 2 ≤ J.card)
  have hJ_class : ∀ J ∈ CompsW, J.card = 1 ∨ J.card = 2 ∨
      (3 ≤ J.card ∧ ∃ ctr ∈ J, ∃ w0 ∈ Q,
        (∀ u ∈ J.erase ctr, G.Adj ctr u) ∧
        (∀ u ∈ J.erase ctr, ∀ v ∈ J.erase ctr, ¬ G.Adj u v) ∧
        (∀ u ∈ J.erase ctr, ∀ w ∈ Q, G.Adj u w ↔ w = w0)) := fun J hJ => by
    refine port_component_classification ctx.h2cG hQH (by omega) hJ fun L hLsp hLmem hL3 hLne w1 hw1 w2 hw2 h1 h2 => ?_
    by_contra h12
    have hLle3 := k8_one_ear_cycle hQH hQ8 hclique ctx.hshortG hw1 hw2 h12 hLsp
      (fun z hz => componentsIn_subset hJ (hLmem z hz)) hLne h1 h2.symm
    exact hno_three_ear w1 w2 hw1 hw2 h12 L hLsp (fun z hz => componentsIn_subset hJ (hLmem z hz))
      (by omega) hLne h1 h2.symm
  -- Helper: every `J ∈ NontrivW` contains a 2-interior ear `[u, v]` on some `{p, q} ⊆ Q`!
  have hex_two_ear : ∀ J ∈ NontrivW, ∃ p ∈ Q, ∃ q ∈ Q, p ≠ q ∧ ∃ u ∈ J, ∃ v ∈ J,
      u ≠ v ∧ G.Adj p u ∧ G.Adj u v ∧ G.Adj v q := by
    intro J hJN
    have hJC := (mem_filter.mp hJN).1
    have hJge2 := (mem_filter.mp hJN).2
    rcases hJ_class J hJC with h1 | h2 | ⟨h3, ctr, hctrJ, w0, hw0Q, hstar_adj, _, hstar_port⟩
    · omega
    · obtain ⟨u, v, huv, rfl⟩ := card_eq_two.mp h2
      have hconn := componentsIn_connected hJC u (mem_insert_self _ _) v (mem_insert_of_mem (mem_singleton_self _))
      have huv_adj : G.Adj u v := by
        obtain ⟨P, hPsp, hPsub, hPne, hPhd, hPlast⟩ := hconn
        have hP2 : P.length = 2 := by
          have hle : P.length ≤ 2 := by
            rw [← List.toFinset_card_of_nodup hPsp.1]
            have := card_le_card (show P.toFinset ⊆ ({u, v} : Finset V) from fun z hz => hPsub z (List.mem_toFinset.mp hz))
            rw [card_pair huv] at this; exact this
          have hge : 2 ≤ P.length := by
            by_contra hlt; have h1 : P.length = 1 := by have := List.length_pos_iff.mpr hPne; omega
            have : P.head hPne = P.getLast hPne := by rw [List.head_eq_getElem hPne, List.getLast_eq_getElem hPne]; congr 1; omega
            rw [hPhd, hPlast] at this; exact huv this
          omega
        rcases P with _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, t⟩⟩⟩
        · exact (hPne rfl).elim
        · simp at hP2
        · simp only [List.head_cons, List.getLast_cons_cons, List.getLast_singleton] at hPhd hPlast
          rw [← hPhd, ← hPlast]
          exact (List.isChain_cons_cons.mp hPsp.2).1
        · simp at hP2
      -- Both `u` and `v` see `Q` (by 2-connectivity: `v` cannot separate `u` from `Q`, and `N_Q({u,v})` has size ≥ 2)!
      have huQ : ∃ p ∈ Q, G.Adj p u := by
        by_contra hno; push Not at hno
        have hEq := card_eq_one_of_single_attachment ctx.h2cG ((componentsIn_subset hJC).trans sdiff_subset)
          (mem_insert_of_mem (mem_singleton_self v)) ⟨Q.toList.head (by intro h; have := Finset.length_toList (s := Q); rw [h, hQ8] at this; simp at this),
            hQH (Finset.mem_toList.mp (List.head_mem _)), fun h => (mem_sdiff.mp (componentsIn_subset hJC h)).2 (Finset.mem_toList.mp (List.head_mem _))⟩
          fun x hx w hw hxw => by
            rcases mem_insert.mp hx with rfl | hxv
            · exfalso; obtain ⟨hwH, hwN⟩ := mem_sdiff.mp hw
              by_cases hwQ : w ∈ Q
              · exact hno w hwQ hxw.symm
              · exact hwN (componentsIn_no_edge_out hJC hx (mem_sdiff.mpr ⟨hwH, hwQ⟩) hxw)
            · exact mem_singleton.mp hxv
        have : u ∈ ({v} : Finset V) := hEq ▸ mem_insert_self u {v}
        exact huv (mem_singleton.mp this)
      have hvQ : ∃ q ∈ Q, G.Adj q v := by
        by_contra hno; push Not at hno
        have hEq := card_eq_one_of_single_attachment ctx.h2cG ((componentsIn_subset hJC).trans sdiff_subset)
          (mem_insert_self u {v}) ⟨Q.toList.head (by intro h; have := Finset.length_toList (s := Q); rw [h, hQ8] at this; simp at this),
            hQH (Finset.mem_toList.mp (List.head_mem _)), fun h => (mem_sdiff.mp (componentsIn_subset hJC h)).2 (Finset.mem_toList.mp (List.head_mem _))⟩
          fun x hx w hw hxw => by
            rcases mem_insert.mp hx with rfl | hxv
            · rfl
            · exfalso; rw [mem_singleton.mp hxv] at hx hxw; obtain ⟨hwH, hwN⟩ := mem_sdiff.mp hw
              by_cases hwQ : w ∈ Q
              · exact hno w hwQ hxw.symm
              · exact hwN (componentsIn_no_edge_out hJC hx (mem_sdiff.mpr ⟨hwH, hwQ⟩) hxw)
        have : v ∈ ({u} : Finset V) := hEq ▸ mem_insert_of_mem (mem_singleton_self v)
        exact huv.symm (mem_singleton.mp this)
      obtain ⟨p, hpQ, hpu⟩ := huQ
      obtain ⟨q, hqQ, hqv⟩ := hvQ
      by_cases hpq : p = q
      · subst hpq
        -- `N_Q({u, v})` has a second port `r ≠ p` by `comp_has_two_ports`!
        obtain ⟨w1, hw1Q, w2, hw2Q, hw12, ⟨x1, hx1, h1⟩, ⟨x2, hx2, h2⟩⟩ :=
          comp_has_two_ports ctx.h2cG hQH (by omega) hJC
        obtain ⟨r, hrQ, hrp, xr, hxr, hrx⟩ : ∃ r ∈ Q, r ≠ p ∧ ∃ xr ∈ ({u, v} : Finset V), G.Adj r xr := by
          by_cases h1p : w1 = p; exact ⟨w2, hw2Q, fun h => hw12 (h1p.trans h.symm), x2, hx2, h2⟩
          exact ⟨w1, hw1Q, h1p, x1, hx1, h1⟩
        rcases mem_insert.mp hxr with hxru | hxv
        · exact ⟨r, hrQ, p, hpQ, hrp, u, mem_insert_self _ _, v, mem_insert_of_mem (mem_singleton_self _), huv, hxru ▸ hrx, huv_adj, hqv.symm⟩
        · rw [mem_singleton.mp hxv] at hrx
          exact ⟨p, hpQ, r, hrQ, hrp.symm, u, mem_insert_self _ _, v, mem_insert_of_mem (mem_singleton_self _), huv, hpu, huv_adj, hrx.symm⟩
      · exact ⟨p, hpQ, q, hqQ, hpq, u, mem_insert_self _ _, v, mem_insert_of_mem (mem_singleton_self _), huv, hpu, huv_adj, hqv.symm⟩
    · -- Star with center `ctr` and leaf-port `w0`: pick a leaf `lf ∈ J.erase ctr` and a port `p ≠ w0` of `ctr`!
      obtain ⟨lf, hlf⟩ := card_pos.mp (by rw [card_erase_of_mem hctrJ]; omega : 0 < (J.erase ctr).card)
      obtain ⟨w1, hw1Q, w2, hw2Q, hw12, ⟨x1, hx1, h1⟩, ⟨x2, hx2, h2⟩⟩ :=
        comp_has_two_ports ctx.h2cG hQH (by omega) hJC
      obtain ⟨p, hpQ, hpw0, xp, hxp, hpx⟩ : ∃ p ∈ Q, p ≠ w0 ∧ ∃ xp ∈ J, G.Adj p xp := by
        by_cases h1w : w1 = w0; exact ⟨w2, hw2Q, fun h => hw12 (h1w.trans h.symm), x2, hx2, h2⟩
        exact ⟨w1, hw1Q, h1w, x1, hx1, h1⟩
      have hxp_ctr : xp = ctr := by
        by_contra hne
        exact hpw0 ((hstar_port xp (mem_erase.mpr ⟨hne, hxp⟩) p hpQ).mp hpx.symm)
      exact ⟨p, hpQ, w0, hw0Q, hpw0, ctr, hctrJ, lf, (mem_erase.mp hlf).2, (mem_erase.mp hlf).1.symm,
        hxp_ctr ▸ hpx, hstar_adj lf hlf, (hstar_port lf hlf w0 hw0Q).mpr rfl⟩
  -- Step 3: Prove `NontrivW = ∅`!
  have hNontriv_empty : NontrivW = ∅ := by
    by_contra hne
    have hpos : NontrivW.Nonempty := nonempty_iff_ne_empty.mpr hne
    -- Every vertex `v ∈ W` has `degIn G Q v ≤ 4` (by `hdel4.degIn_le_of_not_mem`).
    have hdegQ4 : ∀ v ∈ W, degIn G Q v ≤ 4 := fun v hv => hdel4.degIn_le_of_not_mem (mem_sdiff.mp hv).1 (mem_sdiff.mp hv).2
    -- Prove total surplus of `NontrivW` over `3 * |J|` is at most `2`!
    have hNT_surplus : ∑ J ∈ NontrivW, (edgeCountIn G J + crossEdges G Q J) ≤
        2 + ∑ J ∈ NontrivW, 3 * J.card := by
      by_cases hNge2 : 2 ≤ NontrivW.card
      · suffices h0 : ∑ J ∈ NontrivW, (edgeCountIn G J + crossEdges G Q J) ≤ ∑ J ∈ NontrivW, 3 * J.card by omega
        refine sum_le_sum fun J hJN => ?_
        -- Pick another `J' ∈ NontrivW`, `J' ≠ J`, with a 2-interior ear on `{p, q}`!
        obtain ⟨J', hJ'N⟩ := card_pos.mp (by rw [card_erase_of_mem hJN]; omega : 0 < (NontrivW.erase J).card)
        have hJJ' : J ≠ J' := (mem_erase.mp hJ'N).1.symm
        have hJ'N' := (mem_erase.mp hJ'N).2
        obtain ⟨p, hpQ, q, hqQ, hpq, u', hu'J', v', hv'J', huv', hpu', huv'e, hv'q⟩ := hex_two_ear J' hJ'N'
        have hJ_disj_J' := componentsIn_pairwiseDisjoint G W (mem_filter.mp hJN).1 (mem_filter.mp hJ'N').1 hJJ'
        have hJ_only_pq : ∀ x ∈ J, ∀ r ∈ Q, G.Adj x r → r = p ∨ r = q := by
          intro x hx r hr hxr
          by_contra hnpq; push Not at hnpq
          have hJC := (mem_filter.mp hJN).1
          rcases hJ_class J hJC with h1 | h2 | ⟨h3, ctr, hctrJ, w0, hw0Q, hstar_adj, _, hstar_port⟩
          · have := (mem_filter.mp hJN).2; omega
          · -- `J = {x, y}`: `y` sees some `r' ∈ Q`; if `r' ≠ r` we get a 2-interior ear on `{r, r'} ≠ {p, q}`!
            obtain ⟨y, hyJ, hyx⟩ : ∃ y ∈ J, y ≠ x := by
              obtain ⟨y, hy⟩ := card_pos.mp (by rw [card_erase_of_mem hx, h2]; omega : 0 < (J.erase x).card)
              exact ⟨y, (mem_erase.mp hy).2, (mem_erase.mp hy).1⟩
            have hJeq : J = {x, y} := (eq_of_subset_of_card_le (insert_subset hx (singleton_subset_iff.mpr hyJ))
              (by rw [card_pair hyx.symm, h2])).symm
            have hxy_adj : G.Adj x y := by
              obtain ⟨P, hPsp, hPsub, hPne, hPhd, hPlast⟩ := componentsIn_connected hJC x hx y hyJ
              have hP2 : P.length = 2 := by
                have hle : P.length ≤ 2 := by
                  rw [← List.toFinset_card_of_nodup hPsp.1]
                  exact (card_le_card fun z hz => hPsub z (List.mem_toFinset.mp hz)).trans (by omega)
                have hge : 2 ≤ P.length := by
                  by_contra hlt; have h1' : P.length = 1 := by have := List.length_pos_iff.mpr hPne; omega
                  have : P.head hPne = P.getLast hPne := by rw [List.head_eq_getElem hPne, List.getLast_eq_getElem hPne]; congr 1; omega
                  rw [hPhd, hPlast] at this; exact hyx.symm this
                omega
              rcases P with _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, t⟩⟩⟩
              · exact (hPne rfl).elim
              · simp at hP2
              · simp only [List.head_cons, List.getLast_cons_cons, List.getLast_singleton] at hPhd hPlast
                rw [← hPhd, ← hPlast]
                exact (List.isChain_cons_cons.mp hPsp.2).1
              · simp at hP2
            -- By 2-connectivity (`comp_has_two_ports`), `J` has a port `r' ≠ r`!
            obtain ⟨w1, hw1Q, w2, hw2Q, hw12, ⟨z1, hz1, hz1e⟩, ⟨z2, hz2, hz2e⟩⟩ := comp_has_two_ports ctx.h2cG hQH (by omega) hJC
            obtain ⟨r', hr'Q, hrr', zr, hzr, hrz⟩ : ∃ r' ∈ Q, r' ≠ r ∧ ∃ zr ∈ J, G.Adj r' zr := by
              by_cases h1r : w1 = r; exact ⟨w2, hw2Q, fun h => hw12 (h1r.trans h.symm), z2, hz2, hz2e⟩
              exact ⟨w1, hw1Q, h1r, z1, hz1, hz1e⟩
            have hmake2 : ∀ (r1 r2 : V), r1 ∈ Q → r2 ∈ Q → r1 ≠ r2 → (r1 = r ∨ r2 = r) →
                ∀ a1 ∈ J, ∀ a2 ∈ J, a1 ≠ a2 → G.Adj r1 a1 → G.Adj a1 a2 → G.Adj a2 r2 → False := by
              intro r1 r2 hr1 hr2 hr12 hhasr a1 ha1 a2 ha2 ha12 h1a hab h2a
              have hdiff : ({p, q} : Finset V) ≠ {r1, r2} := fun h => by
                have hrm : r ∈ ({p, q} : Finset V) := h ▸ (by rcases hhasr with rfl | rfl; exact mem_insert_self _ _; exact mem_insert_of_mem (mem_singleton_self _))
                simp only [mem_insert, mem_singleton] at hrm
                rcases hrm with h1' | h2'; exact hnpq.1 h1'; exact hnpq.2 h2'
              have hbd := k8_two_ears_diff_pairs hQH hQ8 hclique ctx.hshortG hpQ hqQ hpq hr1 hr2 hr12 hdiff
                ⟨by simp [huv'], List.isChain_cons_cons.mpr ⟨huv'e, List.isChain_singleton _⟩⟩
                (fun z hz => by simp at hz; rcases hz with rfl | rfl <;> exact componentsIn_subset (mem_filter.mp hJ'N').1 (by assumption))
                (List.cons_ne_nil _ _) hpu' hv'q
                ⟨by simp [ha12], List.isChain_cons_cons.mpr ⟨hab, List.isChain_singleton _⟩⟩
                (fun z hz => by simp at hz; rcases hz with rfl | rfl <;> exact componentsIn_subset hJC (by assumption))
                (List.cons_ne_nil _ _) h1a h2a
                (fun z hz1 hz2 => by
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz1 hz2
                  have h1 : z ∈ J' := by rcases hz1 with rfl | rfl; exact hu'J'; exact hv'J'
                  have h2 : z ∈ J := by rcases hz2 with rfl | rfl; exact ha1; exact ha2
                  exact Finset.disjoint_left.mp hJ_disj_J' h2 h1)
              simp at hbd
            rw [hJeq] at hzr
            rcases mem_insert.mp hzr with hzrx | hzy
            · -- `x` sees both `r` and `r'`; `y` MUST see some `r'' ∈ Q` (by 2-connectivity: `x` cannot separate `y` from `Q`)!
              have hyQ : ∃ r'' ∈ Q, G.Adj y r'' := by
                by_contra hno; push Not at hno
                have hEq := card_eq_one_of_single_attachment ctx.h2cG ((componentsIn_subset hJC).trans sdiff_subset) hx
                  ⟨p, hQH hpQ, fun h => (mem_sdiff.mp (componentsIn_subset hJC h)).2 hpQ⟩
                  fun z hz w hw hzw => by
                    rw [hJeq] at hz; rcases mem_insert.mp hz with hzx | hzy'
                    · exact hzx
                    · exfalso; rw [mem_singleton.mp hzy'] at hz hzw; obtain ⟨hwH, hwN⟩ := mem_sdiff.mp hw
                      by_cases hwQ : w ∈ Q; exact hno w hwQ hzw
                      exact hwN (componentsIn_no_edge_out hJC (hJeq ▸ hz) (mem_sdiff.mpr ⟨hwH, hwQ⟩) hzw)
                have : y ∈ ({x} : Finset V) := hEq ▸ hyJ
                exact hyx (mem_singleton.mp this)
              obtain ⟨r'', hr''Q, hyr''⟩ := hyQ
              by_cases hrr'' : r'' = r
              · exact hmake2 r' r hr'Q hr hrr' (Or.inr rfl) x hx y hyJ hyx.symm (hzrx ▸ hrz) hxy_adj (hrr'' ▸ hyr'')
              · exact hmake2 r r'' hr hr''Q (Ne.symm hrr'') (Or.inl rfl) x hx y hyJ hyx.symm hxr.symm hxy_adj hyr''
            · rw [mem_singleton.mp hzy] at hrz
              exact hmake2 r r' hr hr'Q hrr'.symm (Or.inl rfl) x hx y hyJ hyx.symm hxr.symm hxy_adj hrz.symm
          · -- Star `J` with center `ctr`, leaf-port `w0`: every port `r` of `J` participates in a 2-interior ear!
            obtain ⟨lf, hlf⟩ := card_pos.mp (by rw [card_erase_of_mem hctrJ]; omega : 0 < (J.erase ctr).card)
            by_cases hxw0 : r = w0
            · subst hxw0
              -- `ctr` has another port `r' ≠ r` (by `comp_has_two_ports`)!
              obtain ⟨w1, hw1Q, w2, hw2Q, hw12, ⟨z1, hz1, hz1e⟩, ⟨z2, hz2, hz2e⟩⟩ := comp_has_two_ports ctx.h2cG hQH (by omega) hJC
              obtain ⟨r', hr'Q, hrr', zr, hzr, hrz⟩ : ∃ r' ∈ Q, r' ≠ r ∧ ∃ zr ∈ J, G.Adj r' zr := by
                by_cases h1r : w1 = r; exact ⟨w2, hw2Q, fun h => hw12 (h1r.trans h.symm), z2, hz2, hz2e⟩
                exact ⟨w1, hw1Q, h1r, z1, hz1, hz1e⟩
              have hzr_ctr : zr = ctr := by
                by_contra hne; exact hrr' ((hstar_port zr (mem_erase.mpr ⟨hne, hzr⟩) r' hr'Q).mp hrz.symm)
              have hdiff : ({p, q} : Finset V) ≠ {r', r} := fun h => by
                have : r ∈ ({p, q} : Finset V) := h ▸ mem_insert_of_mem (mem_singleton_self r)
                simp only [mem_insert, mem_singleton] at this
                rcases this with h1' | h2'; exact hnpq.1 h1'; exact hnpq.2 h2'
              have hbd := k8_two_ears_diff_pairs hQH hQ8 hclique ctx.hshortG hpQ hqQ hpq hr'Q hr hrr' hdiff
                ⟨by simp [huv'], List.isChain_cons_cons.mpr ⟨huv'e, List.isChain_singleton _⟩⟩
                (fun z hz => by simp at hz; rcases hz with rfl | rfl <;> exact componentsIn_subset (mem_filter.mp hJ'N').1 (by assumption))
                (List.cons_ne_nil _ _) hpu' hv'q
                ⟨by simp [(mem_erase.mp hlf).1.symm], List.isChain_cons_cons.mpr ⟨hstar_adj lf hlf, List.isChain_singleton _⟩⟩
                (fun z hz => by simp at hz; rcases hz with rfl | rfl; exact componentsIn_subset hJC hctrJ; exact componentsIn_subset hJC (mem_erase.mp hlf).2)
                (List.cons_ne_nil _ _) (hzr_ctr ▸ hrz) ((hstar_port lf hlf r hr).mpr rfl)
                (fun z hz1 hz2 => by
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz1 hz2
                  have h1 : z ∈ J' := by rcases hz1 with rfl | rfl; exact hu'J'; exact hv'J'
                  have h2 : z ∈ J := by rcases hz2 with rfl | rfl; exact hctrJ; exact (mem_erase.mp hlf).2
                  exact Finset.disjoint_left.mp hJ_disj_J' h2 h1)
              simp at hbd
            · -- `r ≠ w0`, so `x = ctr`! Form `[ctr, lf]` on `{r, w0}`!
              have hx_ctr : x = ctr := by
                by_contra hne; exact hxw0 ((hstar_port x (mem_erase.mpr ⟨hne, hx⟩) r hr).mp hxr)
              have hdiff : ({p, q} : Finset V) ≠ {r, w0} := fun h => by
                have : r ∈ ({p, q} : Finset V) := h ▸ mem_insert_self r {w0}
                simp only [mem_insert, mem_singleton] at this
                rcases this with h1' | h2'; exact hnpq.1 h1'; exact hnpq.2 h2'
              have hbd := k8_two_ears_diff_pairs hQH hQ8 hclique ctx.hshortG hpQ hqQ hpq hr hw0Q hxw0 hdiff
                ⟨by simp [huv'], List.isChain_cons_cons.mpr ⟨huv'e, List.isChain_singleton _⟩⟩
                (fun z hz => by simp at hz; rcases hz with rfl | rfl <;> exact componentsIn_subset (mem_filter.mp hJ'N').1 (by assumption))
                (List.cons_ne_nil _ _) hpu' hv'q
                ⟨by simp [(mem_erase.mp hlf).1.symm], List.isChain_cons_cons.mpr ⟨hstar_adj lf hlf, List.isChain_singleton _⟩⟩
                (fun z hz => by simp at hz; rcases hz with rfl | rfl; exact componentsIn_subset hJC hctrJ; exact componentsIn_subset hJC (mem_erase.mp hlf).2)
                (List.cons_ne_nil _ _) (hx_ctr ▸ hxr.symm) ((hstar_port lf hlf w0 hw0Q).mpr rfl)
                (fun z hz1 hz2 => by
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz1 hz2
                  have h1 : z ∈ J' := by rcases hz1 with rfl | rfl; exact hu'J'; exact hv'J'
                  have h2 : z ∈ J := by rcases hz2 with rfl | rfl; exact hctrJ; exact (mem_erase.mp hlf).2
                  exact Finset.disjoint_left.mp hJ_disj_J' h2 h1)
              simp at hbd
        -- Now every `x ∈ J` has `degIn G Q x ≤ 2`!
        have hcr_le : crossEdges G Q J ≤ 2 * J.card := by
          rw [crossEdges_comm, crossEdges_eq_sum_degIn]
          calc ∑ v ∈ J, degIn G Q v ≤ ∑ _v ∈ J, 2 := sum_le_sum fun v hv => by
                have hsub : Q.filter (G.Adj v) ⊆ {p, q} := fun r hr => by
                  rcases hJ_only_pq v hv r (mem_filter.mp hr).1 (mem_filter.mp hr).2 with rfl | rfl
                  · exact mem_insert_self _ _
                  · exact mem_insert_of_mem (mem_singleton_self _)
                exact (card_le_card hsub).trans card_le_two
            _ = 2 * J.card := by rw [sum_const, smul_eq_mul]; ring
        rcases hJ_class J (mem_filter.mp hJN).1 with h1 | h2 | ⟨_, ctr, hctrJ, _, _, _, hstar_ind, _⟩
        · have := (mem_filter.mp hJN).2; omega
        · have hE1 : edgeCountIn G J ≤ 1 := by
            have h2m := two_mul_edgeCountIn_eq_sum_degIn G J
            have hle : ∑ v ∈ J, degIn G J v ≤ ∑ _v ∈ J, 1 := sum_le_sum fun v hv => by
              have hsub : J.filter (G.Adj v) ⊆ J.erase v := fun w hw =>
                mem_erase.mpr ⟨(mem_filter.mp hw).2.ne.symm, (mem_filter.mp hw).1⟩
              have := card_le_card hsub; rw [card_erase_of_mem hv, h2] at this; exact this
            simp only [sum_const, smul_eq_mul, mul_one, h2] at hle; omega
          omega
        · have hEJ : edgeCountIn G J ≤ (J.erase ctr).card := by
            have hsp := edgeCountIn_erase G hctrJ
            have h0 : edgeCountIn G (J.erase ctr) = 0 := by rw [edgeCountIn_eq_zero_iff]; exact hstar_ind
            have hd : degIn G J ctr ≤ (J.erase ctr).card :=
              card_le_card fun y hy => mem_erase.mpr ⟨(mem_filter.mp hy).2.ne.symm, (mem_filter.mp hy).1⟩
            omega
          have her := card_erase_of_mem hctrJ; omega
      · -- `NontrivW.card = 1`: unique `J0 ∈ NontrivW` contributes `≤ 3 * J0.card + 2`!
        have hN1 : NontrivW.card = 1 := by have := card_pos.mpr hpos; omega
        obtain ⟨J0, hJ0eq⟩ := card_eq_one.mp hN1
        rw [hJ0eq, sum_singleton, sum_singleton]
        have hJ0N : J0 ∈ NontrivW := hJ0eq ▸ mem_singleton_self J0
        have hJ0C := (mem_filter.mp hJ0N).1
        rcases hJ_class J0 hJ0C with h1 | h2 | ⟨h3, ctr, hctrJ, w0, _, _, hstar_ind, hstar_port⟩
        · have := (mem_filter.mp hJ0N).2; omega
        · have hle := hdel4.subset_contrib_le (componentsIn_subset hJ0C); omega
        · have hEJ : edgeCountIn G J0 ≤ (J0.erase ctr).card := by
            have hsp := edgeCountIn_erase G hctrJ
            have h0 : edgeCountIn G (J0.erase ctr) = 0 := by rw [edgeCountIn_eq_zero_iff]; exact hstar_ind
            have hd : degIn G J0 ctr ≤ (J0.erase ctr).card :=
              card_le_card fun y hy => mem_erase.mpr ⟨(mem_filter.mp hy).2.ne.symm, (mem_filter.mp hy).1⟩
            omega
          have hcrJ : crossEdges G Q J0 = degIn G Q ctr + ∑ u ∈ J0.erase ctr, degIn G Q u := by
            rw [crossEdges_comm, crossEdges_eq_sum_degIn, ← add_sum_erase _ _ hctrJ]
          have hctr4 := hdegQ4 ctr (componentsIn_subset hJ0C hctrJ)
          have hsum_leaf : ∑ u ∈ J0.erase ctr, degIn G Q u ≤ (J0.erase ctr).card := by
            calc ∑ u ∈ J0.erase ctr, degIn G Q u
                ≤ ∑ _u ∈ J0.erase ctr, 1 := sum_le_sum fun u hu => by
                  have hsub : Q.filter (G.Adj u) ⊆ {w0} := fun w hw =>
                    mem_singleton.mpr ((hstar_port u hu w (mem_filter.mp hw).1).mp (mem_filter.mp hw).2)
                  exact (card_le_card hsub).trans (by simp)
              _ = (J0.erase ctr).card := by simp
          have her := card_erase_of_mem hctrJ; omega
    -- Hence there are at least 2 singleton components `{x1}, {x2} ∈ CompsW \ NontrivW` with `degIn G Q = 4`!
    let Sing4 := (CompsW \ NontrivW).filter fun J => crossEdges G Q J = 4
    have hSing4_ge2 : 2 ≤ Sing4.card := by
      have hdecomp : edgeCountIn G W + crossEdges G Q W =
          ∑ J ∈ NontrivW, (edgeCountIn G J + crossEdges G Q J) +
          ∑ J ∈ CompsW \ NontrivW, (edgeCountIn G J + crossEdges G Q J) := by
        rw [componentsIn_edgeCountIn_sum G W, componentsIn_crossEdges_sum G Q W, ← sum_add_distrib,
          ← sum_union disjoint_sdiff, union_sdiff_of_subset (filter_subset _ _)]
      have hsing_le : ∑ J ∈ CompsW \ NontrivW, (edgeCountIn G J + crossEdges G Q J) ≤
          ∑ J ∈ CompsW \ NontrivW, 3 * J.card + Sing4.card := by
        have h1 : ∀ J ∈ CompsW \ NontrivW, edgeCountIn G J + crossEdges G Q J ≤
            3 * J.card + if crossEdges G Q J = 4 then 1 else 0 := by
          intro J hJ
          have hJC := (mem_sdiff.mp hJ).1
          have hJ1 : J.card = 1 := by
            have hlt : J.card < 2 := by
              by_contra hge; exact (mem_sdiff.mp hJ).2 (mem_filter.mpr ⟨hJC, by omega⟩)
            have hpos' := card_pos.mpr (componentsIn_nonempty hJC); omega
          obtain ⟨v, rfl⟩ := card_eq_one.mp hJ1
          have hE0 : edgeCountIn G ({v} : Finset V) = 0 := by
            rw [edgeCountIn_eq_zero_iff]; intro x hx y hy hadj
            rw [mem_singleton.mp hx, mem_singleton.mp hy] at hadj; exact G.loopless.irrefl _ hadj
          have hcr : crossEdges G Q {v} = degIn G Q v := by
            rw [crossEdges_comm, crossEdges_eq_sum_degIn, sum_singleton]
          have hd4 := hdegQ4 v (componentsIn_subset hJC (mem_singleton_self v))
          rw [hE0, card_singleton]; split_ifs <;> omega
        calc ∑ J ∈ CompsW \ NontrivW, (edgeCountIn G J + crossEdges G Q J)
            ≤ ∑ J ∈ CompsW \ NontrivW, (3 * J.card + if crossEdges G Q J = 4 then 1 else 0) := sum_le_sum h1
          _ = ∑ J ∈ CompsW \ NontrivW, 3 * J.card + Sing4.card := by
              rw [sum_add_distrib, sum_ite, sum_const, sum_const_zero, add_zero, smul_eq_mul, mul_one]
      have hcard_all : ∑ J ∈ NontrivW, 3 * J.card + ∑ J ∈ CompsW \ NontrivW, 3 * J.card = 3 * W.card := by
        rw [← sum_union disjoint_sdiff, union_sdiff_of_subset (filter_subset _ _), ← mul_sum, componentsIn_card_sum]
      omega
    -- Pick `J0 ∈ NontrivW` (giving 2-interior ear `[u0, v0]` on `{p, q}`) and two distinct `J1, J2 ∈ Sing4` (`{x1}, {x2}`)!
    obtain ⟨J0, hJ0N⟩ := hpos
    obtain ⟨p, hpQ, q, hqQ, hpq, u0, hu0J0, v0, hv0J0, huv0, hpu0, huv0e, hv0q⟩ := hex_two_ear J0 hJ0N
    obtain ⟨J1, hJ1S⟩ := card_pos.mp (by omega : 0 < Sing4.card)
    obtain ⟨J2, hJ2S⟩ := card_pos.mp (by rw [card_erase_of_mem hJ1S]; omega : 0 < (Sing4.erase J1).card)
    have hJ12 : J1 ≠ J2 := (mem_erase.mp hJ2S).1.symm
    have hJ2S' := (mem_erase.mp hJ2S).2
    have hget_sing : ∀ J ∈ Sing4, ∃ x ∈ W, J = {x} ∧ degIn G Q x = 4 ∧ x ∉ J0 := fun J hJS => by
      have hJsd := (mem_filter.mp hJS).1
      have hJcr := (mem_filter.mp hJS).2
      have hJC := (mem_sdiff.mp hJsd).1
      have hJ1 : J.card = 1 := by
        have hlt : J.card < 2 := by by_contra hge; exact (mem_sdiff.mp hJsd).2 (mem_filter.mpr ⟨hJC, by omega⟩)
        have hpos' := card_pos.mpr (componentsIn_nonempty hJC); omega
      obtain ⟨x, rfl⟩ := card_eq_one.mp hJ1
      have hcr : crossEdges G Q {x} = degIn G Q x := by rw [crossEdges_comm, crossEdges_eq_sum_degIn, sum_singleton]
      have hne0 : ({x} : Finset V) ≠ J0 := fun h => (mem_sdiff.mp hJsd).2 (h ▸ hJ0N)
      have hxNJ0 : x ∉ J0 := fun hx0 =>
        Finset.disjoint_left.mp (componentsIn_pairwiseDisjoint G W hJC (mem_filter.mp hJ0N).1 hne0) (mem_singleton_self x) hx0
      exact ⟨x, componentsIn_subset hJC (mem_singleton_self x), rfl, by omega, hxNJ0⟩
    obtain ⟨x1, hx1W, hJ1eq, hx1deg, hx1NJ0⟩ := hget_sing J1 hJ1S
    obtain ⟨x2, hx2W, hJ2eq, hx2deg, hx2NJ0⟩ := hget_sing J2 hJ2S'
    have hx12 : x1 ≠ x2 := fun h => hJ12 (hJ1eq.trans (h ▸ hJ2eq.symm))
    -- Insert `[u0, v0]` (`+2`), `[x1]` (`+1`), `[x2]` (`+1`) into `Q` (`8 + 4 = 12`) via `cliqueChainPartition`!
    obtain ⟨hcp0, hlen0, hfl0, hset0⟩ := cliqueChainPartition_init (G := G) hQH (by omega)
    let ch0 := Q.toList.map (fun z => [z])
    change IsCliqueChainPartition G H Q ch0 at hcp0
    change ch0.length = Q.card at hlen0
    change ch0.flatten.length = Q.card at hfl0
    obtain ⟨ip, hip⟩ : ∃ i : Fin ch0.length, ch0[i] = [p] := by
      obtain ⟨k, hk, hEq⟩ := List.getElem_of_mem (List.mem_map.mpr ⟨p, Finset.mem_toList.mpr hpQ, rfl⟩); exact ⟨⟨k, hk⟩, hEq⟩
    obtain ⟨iq, hiq⟩ : ∃ i : Fin ch0.length, ch0[i] = [q] := by
      obtain ⟨k, hk, hEq⟩ := List.getElem_of_mem (List.mem_map.mpr ⟨q, Finset.mem_toList.mpr hqQ, rfl⟩); exact ⟨⟨k, hk⟩, hEq⟩
    have hipq : ip ≠ iq := fun h => hpq (by have := hip.symm.trans (h ▸ hiq); simp at this; exact this)
    have hP0disj : ∀ z ∈ [u0, v0], z ∉ ch0.flatten := fun z hz hfl => by
      have hzQ : z ∈ Q := hset0 ▸ List.mem_toFinset.mpr hfl
      simp at hz; rcases hz with rfl | rfl
      · exact (mem_sdiff.mp (componentsIn_subset (mem_filter.mp hJ0N).1 hu0J0)).2 hzQ
      · exact (mem_sdiff.mp (componentsIn_subset (mem_filter.mp hJ0N).1 hv0J0)).2 hzQ
    obtain ⟨ch1, hcp1, hlen1, hfl1, hmem1, _, _⟩ := cliqueChainPartition_merge hcp0 (by omega) hipq
      ⟨by simp [huv0], List.isChain_cons_cons.mpr ⟨huv0e, List.isChain_singleton _⟩⟩
      (fun z hz => by simp at hz; rcases hz with rfl | rfl; exact (mem_sdiff.mp (componentsIn_subset (mem_filter.mp hJ0N).1 hu0J0)).1; exact (mem_sdiff.mp (componentsIn_subset (mem_filter.mp hJ0N).1 hv0J0)).1)
      (List.cons_ne_nil _ _) hP0disj (by dsimp only [chainEnds]; rw [hip]; simp) (by dsimp only [chainEnds]; rw [hiq]; simp) hpu0 hv0q
    -- Step 2: insert `x1`! Notice `chainInternals Q ch1` has card `≤ Q.card - ch1.length = 1`!
    have hI1le : (chainInternals Q ch1).card ≤ 1 := by have := cliqueChainPartition_internal_identity hcp1; omega
    have hA1_3 : 3 ≤ ((Q.filter (G.Adj x1)) \ chainInternals Q ch1).card := by
      have h1 := card_sdiff_add_card_inter (Q.filter (G.Adj x1)) (chainInternals Q ch1)
      have h2 := card_le_card (inter_subset_right (s₁ := Q.filter (G.Adj x1)) (s₂ := chainInternals Q ch1))
      unfold degIn at hx1deg; omega
    obtain ⟨i1, j1, a1, b1, hij1, ha1, hb1, ha1e, hb1e⟩ :=
      cliqueChainPartition_pick_two hcp1 (filter_subset _ _) hA1_3
    have hx1disj : ∀ z ∈ [x1], z ∉ ch1.flatten := fun z hz hfl => by
      rw [List.mem_singleton.mp hz] at hfl
      rcases (hmem1 x1).mp hfl with h0 | h0'
      · exact (mem_sdiff.mp hx1W).2 (hset0 ▸ List.mem_toFinset.mpr h0)
      · simp at h0'; rcases h0' with rfl | rfl; exact hx1NJ0 hu0J0; exact hx1NJ0 hv0J0
    obtain ⟨ch2, hcp2, hlen2, hfl2, hmem2, _, _⟩ := cliqueChainPartition_merge hcp1 (by omega) hij1
      ⟨List.nodup_singleton x1, List.isChain_singleton x1⟩
      (fun z hz => by rw [List.mem_singleton.mp hz]; exact (mem_sdiff.mp hx1W).1)
      (List.cons_ne_nil _ _) hx1disj ha1e hb1e (mem_filter.mp ha1).2.symm (mem_filter.mp hb1).2
    -- Step 3: insert `x2`! `chainInternals Q ch2` has card `≤ 1` (since `Q.card - ch2.length = 2` and `nonSing.card ≥ 1`)!
    have hI2le : (chainInternals Q ch2).card ≤ 1 := by
      have hid := cliqueChainPartition_internal_identity hcp2
      have hns1 : 1 ≤ ((univ : Finset (Fin ch2.length)).filter fun i => 2 ≤ ch2[i].length).card := by
        -- `ch2` has `6` chains covering `Q` of size `8`, so at least one chain has length `≥ 2`!
        by_contra h0
        have hAll1 : ∀ i : Fin ch2.length, ch2[i].length ≤ 1 := fun i => by
          by_contra hge
          have hmem : i ∈ (univ : Finset (Fin ch2.length)).filter fun i => 2 ≤ ch2[i].length :=
            mem_filter.mpr ⟨mem_univ _, by omega⟩
          have := card_pos.mpr ⟨i, hmem⟩; omega
        have hfl_le : ch2.flatten.length ≤ ch2.length := by
          rw [List.length_flatten]
          calc (ch2.map List.length).sum ≤ (ch2.map (fun _ => 1)).sum := by
                have hpt : ∀ (ls : List (List V)), (∀ c ∈ ls, c.length ≤ 1) → (ls.map List.length).sum ≤ (ls.map (fun _ => 1)).sum := by
                  intro ls; induction ls with
                  | nil => intro _; simp
                  | cons hd tl ih => intro h; simp only [List.map_cons, List.sum_cons]; have := h hd (by simp); have := ih (fun c hc => h c (by simp [hc])); omega
                exact hpt ch2 fun c hc => by obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hc; exact hAll1 ⟨k, hk⟩
            _ = ch2.length := by simp
        omega
      omega
    have hA2_3 : 3 ≤ ((Q.filter (G.Adj x2)) \ chainInternals Q ch2).card := by
      have h1 := card_sdiff_add_card_inter (Q.filter (G.Adj x2)) (chainInternals Q ch2)
      have h2 := card_le_card (inter_subset_right (s₁ := Q.filter (G.Adj x2)) (s₂ := chainInternals Q ch2))
      unfold degIn at hx2deg; omega
    obtain ⟨i2, j2, a2, b2, hij2, ha2, hb2, ha2e, hb2e⟩ :=
      cliqueChainPartition_pick_two hcp2 (filter_subset _ _) hA2_3
    have hx2disj : ∀ z ∈ [x2], z ∉ ch2.flatten := fun z hz hfl => by
      rw [List.mem_singleton.mp hz] at hfl
      rcases (hmem2 x2).mp hfl with h1 | h1'
      · rcases (hmem1 x2).mp h1 with h0 | h0'
        · exact (mem_sdiff.mp hx2W).2 (hset0 ▸ List.mem_toFinset.mpr h0)
        · simp at h0'; rcases h0' with rfl | rfl; exact hx2NJ0 hu0J0; exact hx2NJ0 hv0J0
      · rw [List.mem_singleton.mp h1'] at hx12; exact hx12 rfl
    obtain ⟨ch3, hcp3, _, hfl3, _, _, _⟩ := cliqueChainPartition_merge hcp2 (by omega) hij2
      ⟨List.nodup_singleton x2, List.isChain_singleton x2⟩
      (fun z hz => by rw [List.mem_singleton.mp hz]; exact (mem_sdiff.mp hx2W).1)
      (List.cons_ne_nil _ _) hx2disj ha2e hb2e (mem_filter.mp ha2).2.symm (mem_filter.mp hb2).2
    obtain ⟨C, hCinj, hCmem, hCadj, _⟩ := cliqueChainPartition_to_cycle hclique hcp3
      (by simp only [List.length_cons, List.length_nil] at hfl1 hfl2 hfl3; omega)
    exact ctx.hshortG ch3.flatten.length
      (by simp only [List.length_cons, List.length_nil] at hfl1 hfl2 hfl3; omega) ⟨C, hCinj, hCmem, hCadj⟩
  -- Step 4: `W` is independent in `G` (hence in `R`), has ≥ 4 vertices of `degIn G Q = 4`,
  -- and ALL vertices of `W` confine their `Q`-neighbors to ONE common 4-set `U4 ⊆ Q`!
  have hW_ind : ∀ u ∈ W, ∀ v ∈ W, ¬ G.Adj u v := fun u hu v hv hadj => by
    have hJu : compIn G W u ∈ CompsW := mem_image.mpr ⟨u, hu, rfl⟩
    have hvJu : v ∈ compIn G W u := componentsIn_no_edge_out hJu (mem_compIn_self hu) hv hadj
    have h2 : 2 ≤ (compIn G W u).card := by
      have := card_le_card (insert_subset (mem_compIn_self hu) (singleton_subset_iff.mpr hvJu))
      rw [card_pair hadj.ne] at this; exact this
    have hmem : compIn G W u ∈ NontrivW := mem_filter.mpr ⟨hJu, h2⟩
    rw [hNontriv_empty] at hmem; exact notMem_empty _ hmem
  have hW_E0 : edgeCountIn G W = 0 := by rw [edgeCountIn_eq_zero_iff]; exact hW_ind
  have hdegQ4 : ∀ v ∈ W, degIn G Q v ≤ 4 := fun v hv => hdel4.degIn_le_of_not_mem (mem_sdiff.mp hv).1 (mem_sdiff.mp hv).2
  have hdegQ2 : ∀ v ∈ W, 2 ≤ degIn G Q v := fun v hv => by
    have hJv : ({v} : Finset V) ∈ CompsW := mem_componentsIn_of_isolated
      (singleton_subset_iff.mpr hv) ⟨v, mem_singleton_self v⟩
      (fun x hx y hy => by rw [mem_singleton.mp hx, mem_singleton.mp hy]; exact ⟨[v], ⟨List.nodup_singleton _, List.isChain_singleton _⟩, by simp, List.cons_ne_nil _ _, rfl, rfl⟩)
      (fun x hx y hy hxy => (hW_ind x (mem_singleton.mp hx ▸ hv) y hy hxy).elim)
    obtain ⟨w1, hw1Q, w2, hw2Q, hw12, ⟨u1, hu1, h1⟩, ⟨u2, hu2, h2⟩⟩ := comp_has_two_ports ctx.h2cG hQH (by omega) hJv
    rw [mem_singleton.mp hu1] at h1; rw [mem_singleton.mp hu2] at h2
    have hsub : ({w1, w2} : Finset V) ⊆ Q.filter (G.Adj v) :=
      insert_subset (mem_filter.mpr ⟨hw1Q, h1.symm⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨hw2Q, h2.symm⟩))
    have := card_le_card hsub; rw [card_pair hw12] at this; exact this
  let F4 := W.filter fun v => degIn G Q v = 4
  have hF4_ge4 : 4 ≤ F4.card := by
    have hsum : crossEdges G Q W ≤ 3 * W.card + F4.card := by
      rw [crossEdges_comm, crossEdges_eq_sum_degIn]
      calc ∑ v ∈ W, degIn G Q v ≤ ∑ v ∈ W, (3 + if degIn G Q v = 4 then 1 else 0) :=
            sum_le_sum fun v hv => by have := hdegQ4 v hv; split_ifs <;> omega
        _ = 3 * W.card + F4.card := by
            rw [sum_add_distrib, sum_const, smul_eq_mul, sum_ite, sum_const, sum_const_zero, add_zero, smul_eq_mul, mul_one]
            ring
    omega
  -- Pick 3 distinct vertices `x1, x2, x3 ∈ F4`, and set `U4 := Q.filter (G.Adj x3)` (`U4.card = 4`).
  obtain ⟨x3, hx3F⟩ := card_pos.mp (by omega : 0 < F4.card)
  let U4 := Q.filter (G.Adj x3)
  have hU4_sub : U4 ⊆ Q := filter_subset _ _
  have hU4_4 : U4.card = 4 := (mem_filter.mp hx3F).2
  -- Prove EVERY `y ∈ W` has `Q.filter (G.Adj y) ⊆ U4`!
  have hconfine : ∀ y ∈ W, Q.filter (G.Adj y) ⊆ U4 := by
    intro y hyW
    by_contra hnot
    obtain ⟨q0, hq0⟩ := Finset.sdiff_nonempty.mpr hnot
    have hq0y := (mem_sdiff.mp hq0).1
    have hq0NU4 := (mem_sdiff.mp hq0).2
    have hq0Q : q0 ∈ Q := (mem_filter.mp hq0y).1
    have hy_ne_x3 : y ≠ x3 := fun h => hq0NU4 (by dsimp only [U4]; rwa [← h])
    -- Pick two other distinct vertices `z2, z3 ∈ (F4.erase x3).erase y`!
    have hcard_rem : 2 ≤ ((F4.erase x3).erase y).card := by
      have h1 : (F4.erase x3).card = F4.card - 1 := card_erase_of_mem hx3F
      by_cases hyF : y ∈ F4.erase x3
      · rw [card_erase_of_mem hyF, h1]; omega
      · rw [erase_eq_of_notMem hyF, h1]; omega
    obtain ⟨z2, hz2⟩ := card_pos.mp (by omega : 0 < ((F4.erase x3).erase y).card)
    obtain ⟨z3, hz3⟩ := card_pos.mp (by rw [card_erase_of_mem hz2]; omega : 0 < (((F4.erase x3).erase y).erase z2).card)
    have hz2_ne_y : z2 ≠ y := (mem_erase.mp hz2).1
    have hz2_ne_x3 : z2 ≠ x3 := (mem_erase.mp (mem_erase.mp hz2).2).1
    have hz2F : z2 ∈ F4 := (mem_erase.mp (mem_erase.mp hz2).2).2
    have hz3_ne_z2 : z3 ≠ z2 := (mem_erase.mp hz3).1
    have hz3_ne_y : z3 ≠ y := (mem_erase.mp (mem_erase.mp hz3).2).1
    have hz3_ne_x3 : z3 ≠ x3 := (mem_erase.mp (mem_erase.mp (mem_erase.mp hz3).2).2).1
    have hz3F : z3 ∈ F4 := (mem_erase.mp (mem_erase.mp (mem_erase.mp hz3).2).2).2
    -- Insert `y` (using `q0` + a second neighbor `q1`), `z2`, `z3`, and `x3` (via `cliqueChainPartition_pick_two_avoiding`)!
    obtain ⟨q1, hq1⟩ := card_pos.mp (by
      rw [card_erase_of_mem hq0y]; have := hdegQ2 y hyW; unfold degIn at this; omega :
      0 < ((Q.filter (G.Adj y)).erase q0).card)
    have hq10 : q1 ≠ q0 := (mem_erase.mp hq1).1
    have hq1y := (mem_erase.mp hq1).2
    obtain ⟨hcp0, hlen0, hfl0, hset0⟩ := cliqueChainPartition_init (G := G) hQH (by omega)
    let ch0 := Q.toList.map (fun z => [z])
    change IsCliqueChainPartition G H Q ch0 at hcp0
    change ch0.length = Q.card at hlen0
    change ch0.flatten.length = Q.card at hfl0
    obtain ⟨i0, hi0⟩ : ∃ i : Fin ch0.length, ch0[i] = [q0] := by
      obtain ⟨k, hk, hEq⟩ := List.getElem_of_mem (List.mem_map.mpr ⟨q0, Finset.mem_toList.mpr hq0Q, rfl⟩); exact ⟨⟨k, hk⟩, hEq⟩
    obtain ⟨j0, hj0⟩ : ∃ i : Fin ch0.length, ch0[i] = [q1] := by
      obtain ⟨k, hk, hEq⟩ := List.getElem_of_mem (List.mem_map.mpr ⟨q1, Finset.mem_toList.mpr (mem_filter.mp hq1y).1, rfl⟩); exact ⟨⟨k, hk⟩, hEq⟩
    have hij0 : i0 ≠ j0 := fun h => hq10.symm (by have := hi0.symm.trans (h ▸ hj0); simp at this; exact this)
    have hydisj : ∀ z ∈ [y], z ∉ ch0.flatten := fun z hz hfl => by
      rw [List.mem_singleton.mp hz] at hfl; exact (mem_sdiff.mp hyW).2 (hset0 ▸ List.mem_toFinset.mpr hfl)
    obtain ⟨ch1, hcp1, hlen1, hfl1, hmem1, _, ⟨c1, hc1, hq0c1, _, hc1_2⟩⟩ :=
      cliqueChainPartition_merge hcp0 (by omega) hij0
        ⟨List.nodup_singleton y, List.isChain_singleton y⟩
        (fun z hz => by rw [List.mem_singleton.mp hz]; exact (mem_sdiff.mp hyW).1)
        (List.cons_ne_nil _ _) hydisj (by dsimp only [chainEnds]; rw [hi0]; simp) (by dsimp only [chainEnds]; rw [hj0]; simp)
        (mem_filter.mp hq0y).2.symm (mem_filter.mp hq1y).2
    -- Step 2: insert `z2`!
    have hI1le : (chainInternals Q ch1).card ≤ 1 := by have := cliqueChainPartition_internal_identity hcp1; omega
    have hAz2 : 3 ≤ ((Q.filter (G.Adj z2)) \ chainInternals Q ch1).card := by
      have h1 := card_sdiff_add_card_inter (Q.filter (G.Adj z2)) (chainInternals Q ch1)
      have h2 := card_le_card (inter_subset_right (s₁ := Q.filter (G.Adj z2)) (s₂ := chainInternals Q ch1))
      have hd := (mem_filter.mp hz2F).2; unfold degIn at hd; omega
    obtain ⟨i2, j2, a2, b2, hij2, ha2, hb2, ha2e, hb2e⟩ := cliqueChainPartition_pick_two hcp1 (filter_subset _ _) hAz2
    have hz2W : z2 ∈ W := (mem_filter.mp hz2F).1
    have hz2disj : ∀ z ∈ [z2], z ∉ ch1.flatten := fun z hz hfl => by
      rw [List.mem_singleton.mp hz] at hfl
      rcases (hmem1 z2).mp hfl with h0 | h1
      · exact (mem_sdiff.mp hz2W).2 (hset0 ▸ List.mem_toFinset.mpr h0)
      · exact hz2_ne_y (List.mem_singleton.mp h1)
    obtain ⟨ch2, hcp2, hlen2, hfl2, hmem2, hpres2, _⟩ :=
      cliqueChainPartition_merge hcp1 (by omega) hij2
        ⟨List.nodup_singleton z2, List.isChain_singleton z2⟩
        (fun z hz => by rw [List.mem_singleton.mp hz]; exact (mem_sdiff.mp hz2W).1)
        (List.cons_ne_nil _ _) hz2disj ha2e hb2e (mem_filter.mp ha2).2.symm (mem_filter.mp hb2).2
    have hq0_ns2 : ∃ c ∈ ch2, q0 ∈ c ∧ 2 ≤ c.length := hpres2 q0 ⟨c1, hc1, hq0c1, hc1_2⟩
    -- Step 3: insert `z3`!
    have hI2le : (chainInternals Q ch2).card ≤ 1 := by
      have hid := cliqueChainPartition_internal_identity hcp2
      obtain ⟨c2, hc2, _, hc2_2⟩ := hq0_ns2
      obtain ⟨k2, hk2, rfl⟩ := List.getElem_of_mem hc2
      have hns1 : 1 ≤ ((univ : Finset (Fin ch2.length)).filter fun i => 2 ≤ ch2[i].length).card :=
        card_pos.mpr ⟨⟨k2, hk2⟩, mem_filter.mpr ⟨mem_univ _, hc2_2⟩⟩
      omega
    have hAz3 : 3 ≤ ((Q.filter (G.Adj z3)) \ chainInternals Q ch2).card := by
      have h1 := card_sdiff_add_card_inter (Q.filter (G.Adj z3)) (chainInternals Q ch2)
      have h2 := card_le_card (inter_subset_right (s₁ := Q.filter (G.Adj z3)) (s₂ := chainInternals Q ch2))
      have hd := (mem_filter.mp hz3F).2; unfold degIn at hd; omega
    obtain ⟨i3, j3, a3, b3, hij3, ha3, hb3, ha3e, hb3e⟩ := cliqueChainPartition_pick_two hcp2 (filter_subset _ _) hAz3
    have hz3W : z3 ∈ W := (mem_filter.mp hz3F).1
    have hz3disj : ∀ z ∈ [z3], z ∉ ch2.flatten := fun z hz hfl => by
      rw [List.mem_singleton.mp hz] at hfl
      rcases (hmem2 z3).mp hfl with h1 | h2
      · rcases (hmem1 z3).mp h1 with h0 | h1'
        · exact (mem_sdiff.mp hz3W).2 (hset0 ▸ List.mem_toFinset.mpr h0)
        · exact hz3_ne_y (List.mem_singleton.mp h1')
      · exact hz3_ne_z2 (List.mem_singleton.mp h2)
    obtain ⟨ch3, hcp3, hlen3, hfl3, hmem3, hpres3, _⟩ :=
      cliqueChainPartition_merge hcp2 (by omega) hij3
        ⟨List.nodup_singleton z3, List.isChain_singleton z3⟩
        (fun z hz => by rw [List.mem_singleton.mp hz]; exact (mem_sdiff.mp hz3W).1)
        (List.cons_ne_nil _ _) hz3disj ha3e hb3e (mem_filter.mp ha3).2.symm (mem_filter.mp hb3).2
    have hq0_ns3 : ∃ c ∈ ch3, q0 ∈ c ∧ 2 ≤ c.length := hpres3 q0 hq0_ns2
    -- Step 4: insert `x3` using `cliqueChainPartition_pick_two_avoiding`!
    obtain ⟨i4, j4, a4, b4, hij4, ha4, hb4, ha4e, hb4e⟩ :=
      cliqueChainPartition_pick_two_avoiding hcp3 (by omega) hU4_sub (by omega) hq0Q hq0NU4 hq0_ns3
    have hx3W : x3 ∈ W := (mem_filter.mp hx3F).1
    have hx3disj : ∀ z ∈ [x3], z ∉ ch3.flatten := fun z hz hfl => by
      rw [List.mem_singleton.mp hz] at hfl
      rcases (hmem3 x3).mp hfl with h2 | h3
      · rcases (hmem2 x3).mp h2 with h1 | h2'
        · rcases (hmem1 x3).mp h1 with h0 | h1'
          · exact (mem_sdiff.mp hx3W).2 (hset0 ▸ List.mem_toFinset.mpr h0)
          · exact hy_ne_x3.symm (List.mem_singleton.mp h1')
        · exact hz2_ne_x3.symm (List.mem_singleton.mp h2')
      · exact hz3_ne_x3.symm (List.mem_singleton.mp h3)
    obtain ⟨ch4, hcp4, _, hfl4, _, _, _⟩ :=
      cliqueChainPartition_merge hcp3 (by omega) hij4
        ⟨List.nodup_singleton x3, List.isChain_singleton x3⟩
        (fun z hz => by rw [List.mem_singleton.mp hz]; exact (mem_sdiff.mp hx3W).1)
        (List.cons_ne_nil _ _) hx3disj ha4e hb4e (mem_filter.mp ha4).2.symm (mem_filter.mp hb4).2
    obtain ⟨C, hCinj, hCmem, hCadj, _⟩ := cliqueChainPartition_to_cycle hclique hcp4
      (by simp only [List.length_cons, List.length_nil] at hfl1 hfl2 hfl3 hfl4; omega)
    exact ctx.hshortG ch4.flatten.length
      (by simp only [List.length_cons, List.length_nil] at hfl1 hfl2 hfl3 hfl4; omega) ⟨C, hCinj, hCmem, hCadj⟩
  -- Step 5: 1-line blue finish via `ctx.contra_of_del4_le16` on `U4`!
  have hU4_H : U4 ⊆ H := hU4_sub.trans hQH
  have hH_sdiff_E : edgeCountIn R (H \ U4) ≤ 5 := by
    have hEq : H \ U4 = (Q \ U4) ∪ W := by
      ext z; simp only [W, mem_sdiff, mem_union]
      constructor
      · intro ⟨hzH, hzNU4⟩; by_cases hzQ : z ∈ Q; exact Or.inl ⟨hzQ, hzNU4⟩; exact Or.inr ⟨hzH, hzQ⟩
      · rintro (⟨hzQ, hzNU4⟩ | ⟨hzH, hzNQ⟩); exact ⟨hQH hzQ, hzNU4⟩; exact ⟨hzH, fun h => hzNQ (hU4_sub h)⟩
    have hdisj : Disjoint (Q \ U4) W := Finset.disjoint_left.mpr fun z h1 h2 => (mem_sdiff.mp h2).2 (mem_sdiff.mp h1).1
    rw [hEq, edgeCountIn_union_disjoint R hdisj]
    have hW0 : edgeCountIn R W = 0 := by
      rw [edgeCountIn_eq_zero_iff]; intro u hu v hv hadj; exact hW_ind u hu v hv (ctx.hRG hadj)
    have hcr0 : crossEdges R (Q \ U4) W = 0 := by
      rw [crossEdges_eq_zero_iff]; intro q' hq' y hy hadj
      exact (mem_sdiff.mp hq').2 (hconfine y hy (mem_filter.mpr ⟨(mem_sdiff.mp hq').1, (ctx.hRG hadj).symm⟩))
    have hQU4_tri := tripartite_edgeCountIn_le_sq_div_three ctx.hT.1 ctx.hT.2.1 ctx.hT.2.2.1
      (((sdiff_subset (t := U4)).trans hQH).trans ctx.hHsub) ctx.hnoR1 ctx.hnoR2 ctx.hnoR3
    rw [card_sdiff_of_subset hU4_sub, hQ8, hU4_4] at hQU4_tri
    omega
  have hfl53 : 53 ≤ t874Floor H.card := by
    have h1 := ctx.hHhi
    have hvals := t874Floor_values
    have h16 : H.card = 16 ∨ H.card = 17 ∨ H.card = 18 ∨ H.card = 19 := by omega
    rcases h16 with h | h | h | h <;> rw [h] <;> omega
  have h15_le := ctx.edgeCountIn_sdiff_le hU4_H
  exact ctx.contra_of_del4_le16 hU4_H hU4_4 (by omega)

/-- **Section 10.4 Degree-5 Deletion Remainder (`t874_deg5_rem_le7`):**
    In `T(8, 7, 4)`, the degree-`≤ 5` deletion remainder `Q` of `G` in `H` is either empty
    or a 7-clique. -/
theorem t874_deg5_rem_le7 [DecidableEq V]
    {R B G : SimpleGraph V} [DecidableRel R.Adj] [DecidableRel B.Adj] [DecidableRel G.Adj]
    {A1 A2 A3 H : Finset V} {Small : V → Finset V}
    (ctx : T874ShortCtx R B G A1 A2 A3 H Small) :
    ∃ Q : Finset V, IsDegDeletion G H Q 5 ∧ (∀ x ∈ Q, 5 < degIn G Q x) ∧
      (Q = ∅ ∨ (Q.card = 7 ∧ ∀ u ∈ Q, ∀ v ∈ Q, u ≠ v → G.Adj u v)) := by
  obtain ⟨Q, hdel5, hQmin⟩ := exists_deg_deletion G H 5
  obtain ⟨hQshape, htight, _, _, _, _, _⟩ :=
    deg5_deletion_remainder ctx.hHlo ctx.h2cG ctx.hshortG ctx.hsatG hdel5 hQmin
  rcases hQshape with rfl | ⟨hclique, hQcard⟩
  · exact ⟨∅, hdel5, hQmin, Or.inl rfl⟩
  · rcases hQcard with h7 | h8 | h9 | h10
    · exact ⟨Q, hdel5, hQmin, Or.inr ⟨h7, hclique⟩⟩
    · have hne : Q.Nonempty := card_pos.mp (by omega)
      have hdel_t := htight hne
      have hdelR := hdel_t.mono_graph ctx.hRG
      have hRbd := hdelR.edgeCountIn_le
      have hQtri := tripartite_edgeCountIn_le_sq_div_three ctx.hT.1 ctx.hT.2.1 ctx.hT.2.2.1
        (hdel5.1.trans ctx.hHsub) ctx.hnoR1 ctx.hnoR2 ctx.hnoR3
      have harith := (cert_t874_ten_core_arith ctx.hHlo ctx.hHhi).2.2.2.2.2.2 8 (by decide)
      rw [h8] at hRbd hQtri hdel_t
      have hfloor := ctx.hfloor
      have h16 := (harith (by omega)).2.1
      exact (t874_no_k8 ctx h16 h8 hclique hdel_t).elim
    · exfalso
      have hne : Q.Nonempty := card_pos.mp (by omega)
      have hdelR := (htight hne).mono_graph ctx.hRG
      have hRbd := hdelR.edgeCountIn_le
      have hQtri := tripartite_edgeCountIn_le_sq_div_three ctx.hT.1 ctx.hT.2.1 ctx.hT.2.2.1
        (hdel5.1.trans ctx.hHsub) ctx.hnoR1 ctx.hnoR2 ctx.hnoR3
      have harith := (cert_t874_ten_core_arith ctx.hHlo ctx.hHhi).2.2.2.2.2.2 9 (by decide)
      rw [h9] at hRbd hQtri
      have hfloor := ctx.hfloor
      have := (harith (by omega)).1; omega
    · exfalso
      have hne : Q.Nonempty := card_pos.mp (by omega)
      have hdelR := (htight hne).mono_graph ctx.hRG
      have hRbd := hdelR.edgeCountIn_le
      have hQtri := tripartite_edgeCountIn_le_sq_div_three ctx.hT.1 ctx.hT.2.1 ctx.hT.2.2.1
        (hdel5.1.trans ctx.hHsub) ctx.hnoR1 ctx.hnoR2 ctx.hnoR3
      have harith := (cert_t874_ten_core_arith ctx.hHlo ctx.hHhi).2.2.2.2.2.2 10 (by decide)
      rw [h10] at hRbd hQtri
      have hfloor := ctx.hfloor
      have := (harith (by omega)).1; omega

end EightClique

/-! ## Section 5: Section 10.5 Core Containment in Every Longest Cycle -/

section CoreInCycle

/-- **Section 10.5 Core Containment (`t874_core_in_longest_cycle`):**
    If `P ⊆ H` is the degree-`≤ 4` deletion core (`IsDegDeletion G H P 4`, `∀ v ∈ P, 5 ≤ degIn G P v`),
    then EVERY longest cycle `C` (`3 ≤ c ≤ 11`) of `G` in `H` contains ALL vertices of `P`! -/
theorem t874_core_in_longest_cycle [DecidableEq V]
    {R B G : SimpleGraph V} [DecidableRel R.Adj] [DecidableRel B.Adj] [DecidableRel G.Adj]
    {A1 A2 A3 H P : Finset V} {Small : V → Finset V}
    (ctx : T874ShortCtx R B G A1 A2 A3 H Small)
    (hdel4 : IsDegDeletion G H P 4) (hPmin : ∀ v ∈ P, 5 ≤ degIn G P v)
    {c : ℕ} {C : Fin c → V} (hc3 : 3 ≤ c) (hc11 : c ≤ 11)
    (hinj : Function.Injective C) (hCmem : ∀ i, C i ∈ H)
    (hCadj : ∀ i : Fin c, G.Adj (C i) (C ⟨(i.val + 1) % c, Nat.mod_lt _ (by omega)⟩))
    (hmax : ∀ L, c < L → ¬ HasCycleIn G H L) :
    P ⊆ Finset.univ.image C := by
  by_contra hnot
  obtain ⟨v0, hv0⟩ := Finset.sdiff_nonempty.mpr hnot
  let K := compIn G (P \ Finset.univ.image C) v0
  have hK : K ∈ componentsIn G (P \ Finset.univ.image C) := mem_image.mpr ⟨v0, hv0, rfl⟩
  rcases deg4_deletion_exterior_classification ctx.h2cG hdel4.1 hPmin hc3 hc11 hinj hCmem hCadj hmax hK with
    ⟨_, hc1011, x, hKeq, Uidx, hU5, hUadj, _⟩ | ⟨hK4, _, hKcl, i1, i2, hdist5, _, _, hKports⟩
  · have hxP : x ∈ P := (mem_sdiff.mp (componentsIn_subset hK (hKeq ▸ mem_singleton_self x))).1
    have hxNC : ∀ i : Fin c, x ≠ C i := fun i h =>
      (mem_sdiff.mp (componentsIn_subset hK (hKeq ▸ mem_singleton_self x))).2 (h ▸ mem_image_of_mem C (mem_univ i))
    exact t874_no_five_port ctx hc1011 hinj hCmem hCadj hmax (hdel4.1 hxP) hxNC hU5 hUadj
  · -- `K` is a 4-clique whose vertices all see `C i1` and `C i2` (`cycDist c i1 i2 = 5`): build a 5-edge ear!
    have hKlist := K.toList
    have hlen : K.toList.length = 4 := by rw [Finset.length_toList, hK4]
    have hnd : K.toList.Nodup := Finset.nodup_toList K
    rcases hL : K.toList with _ | ⟨a, _ | ⟨b, _ | ⟨d, _ | ⟨e, _ | ⟨f, t⟩⟩⟩⟩⟩
    · rw [hL] at hlen; simp at hlen
    · rw [hL] at hlen; simp at hlen
    · rw [hL] at hlen; simp at hlen
    · rw [hL] at hlen; simp at hlen
    · rw [hL] at hnd
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
      have hmemK : ∀ z ∈ [a, b, d, e], z ∈ K := fun z hz => Finset.mem_toList.mp (hL ▸ hz)
      have haK := hmemK a (by simp); have hbK := hmemK b (by simp)
      have hdK := hmemK d (by simp); have heK := hmemK e (by simp)
      have hnotC : ∀ z ∈ [a, b, d, e], ∀ r : Fin c, z ≠ C r := fun z hz r h =>
        (mem_sdiff.mp (componentsIn_subset hK (hmemK z hz))).2 (h ▸ mem_image_of_mem C (mem_univ r))
      have hi12 : i1 ≠ i2 := fun h => by rw [h, cycDist_self] at hdist5; omega
      have hCi12 : C i1 ≠ C i2 := fun h => hi12 (hinj h)
      let P1 := [C i1, a, b, d, e, C i2]
      have hP1nd : P1.Nodup := by
        simp only [P1, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          not_false_eq_true, List.nodup_nil, and_true]
        refine ⟨⟨(hnotC a (by simp) i1).symm, (hnotC b (by simp) i1).symm, (hnotC d (by simp) i1).symm,
          (hnotC e (by simp) i1).symm, hCi12⟩,
          ⟨hnd.1.1, hnd.1.2.1, hnd.1.2.2, hnotC a (by simp) i2⟩,
          ⟨hnd.2.1.1, hnd.2.1.2, hnotC b (by simp) i2⟩,
          ⟨hnd.2.2.1, hnotC d (by simp) i2⟩,
          hnotC e (by simp) i2⟩
      have hP1ch : P1.IsChain G.Adj := by
        simp only [P1, List.isChain_cons_cons, List.isChain_singleton, and_true]
        exact ⟨((hKports a haK i1).mpr (Or.inl rfl)).symm,
          hKcl a haK b hbK hnd.1.1,
          hKcl b hbK d hdK hnd.2.1.1,
          hKcl d hdK e heK hnd.2.2.1,
          (hKports e heK i2).mpr (Or.inr rfl)⟩
      have hP1mem : ∀ z ∈ P1, z ∈ H := fun z hz => by
        simp only [P1, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
        · exact hCmem i1
        · exact hdel4.1 (mem_sdiff.mp (componentsIn_subset hK haK)).1
        · exact hdel4.1 (mem_sdiff.mp (componentsIn_subset hK hbK)).1
        · exact hdel4.1 (mem_sdiff.mp (componentsIn_subset hK hdK)).1
        · exact hdel4.1 (mem_sdiff.mp (componentsIn_subset hK heK)).1
        · exact hCmem i2
      have hP1int : ∀ k : Fin P1.length, 0 < k.val → k.val + 1 < P1.length → ∀ r : Fin c, P1[k] ≠ C r := by
        rintro ⟨kv, hkv⟩ hk0 hkl r
        dsimp only [P1] at hkv hk0 hkl ⊢
        simp only [List.length_cons, List.length_nil] at hkv hkl
        have hkv4 : kv ≤ 4 := by omega
        interval_cases kv
        · exact hnotC a (by simp) r
        · exact hnotC b (by simp) r
        · exact hnotC d (by simp) r
        · exact hnotC e (by simp) r
      exact t874_no_five_ear ctx hc3 hc11 hinj hCmem hCadj hmax hi12
        ⟨hP1nd, hP1ch⟩ hP1mem rfl (List.cons_ne_nil _ _) rfl rfl hP1int
    · rw [hL] at hlen; simp at hlen

/-- **Section 10.5 Core Size and Edge Bounds (`t874_core_bounds`):**
    For the degree-`≤ 4` deletion core `P` of `G` in `H`, either `P = ∅` or `6 ≤ P.card ≤ 11`,
    and `t874Floor H.card ≤ if P.card = 0 then 4 * H.card - 12 else P.card^2 / 3 + 4 * (H.card - P.card)`. -/
theorem t874_core_bounds [DecidableEq V]
    {R B G : SimpleGraph V} [DecidableRel R.Adj] [DecidableRel B.Adj] [DecidableRel G.Adj]
    {A1 A2 A3 H P : Finset V} {Small : V → Finset V}
    (ctx : T874ShortCtx R B G A1 A2 A3 H Small)
    (hdel4 : IsDegDeletion G H P 4) (hPmin : ∀ v ∈ P, 5 ≤ degIn G P v) :
    (P.card = 0 ∨ (6 ≤ P.card ∧ P.card ≤ 11)) ∧
    t874Floor H.card ≤
      if P.card = 0 then 4 * H.card - 12 else P.card * P.card / 3 + 4 * (H.card - P.card) := by
  constructor
  · by_cases hP0 : P.card = 0
    · exact Or.inl hP0
    · right
      obtain ⟨v0, hv0⟩ := card_pos.mp (by omega : 0 < P.card)
      have h6 : 6 ≤ P.card := by
        have h5 := hPmin v0 hv0
        have hsub : P.filter (G.Adj v0) ⊆ P.erase v0 := fun w hw =>
          mem_erase.mpr ⟨(mem_filter.mp hw).2.ne.symm, (mem_filter.mp hw).1⟩
        have := card_le_card hsub; rw [card_erase_of_mem hv0] at this; unfold degIn at h5; omega
      obtain ⟨c, hc3, hc11, ⟨C, hCinj, hCmem, hCadj⟩, hmax⟩ := exists_longest_cycle ctx.h2cG ctx.hshortG
      have hPsubC := t874_core_in_longest_cycle ctx hdel4 hPmin hc3 hc11 hCinj hCmem hCadj hmax
      have h11 : P.card ≤ 11 := by
        have := card_le_card hPsubC
        rw [card_image_of_injective _ hCinj, card_univ, Fintype.card_fin] at this; omega
      exact ⟨h6, h11⟩
  · by_cases hP0 : P.card = 0
    · rw [ite_eq_left hP0]
      have hPe : P = ∅ := card_eq_zero.mp hP0
      subst hPe
      exact ctx.hfloor.trans (empty_deg4_tripartite_edge_le ctx.hT.1 ctx.hT.2.1 ctx.hT.2.2.1
        ctx.hHsub (by have := ctx.hHlo; omega) ctx.hnoR1 ctx.hnoR2 ctx.hnoR3 ctx.hRG hdel4)
    · rw [ite_eq_right hP0]
      have hdelR := hdel4.mono_graph ctx.hRG
      have hRbd := hdelR.edgeCountIn_le
      have hPtri := tripartite_edgeCountIn_le_sq_div_three ctx.hT.1 ctx.hT.2.1 ctx.hT.2.2.1
        (hdel4.1.trans ctx.hHsub) ctx.hnoR1 ctx.hnoR2 ctx.hnoR3
      have hfloor := ctx.hfloor
      omega

end CoreInCycle

end
end C1
