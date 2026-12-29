module

public import CycleProofs.C12Common

@[expose] public section

/-!
# C12CertT874Short: Short-Block, Port, Ten-Core, and 13-Skeleton Certificates for `T(8,7,4)`

Covers Paper Section 10.1 (floor function), Section 10.2 (71 surviving five-port allocations),
Section 10.5.2 (path-list exclusions for `h = 7, 8`, ten-core profiles, and 14 remaining short
`(s, k)` rows), and Section 10.6 (all 13 canonical contact skeletons `2222..2333` and `333..344`,
exact `L(u,v)` path-length tables, spoke incompatibilities, and nonport chord upper bounds via
pre-extracted proper colourings and explicit fixed-path witnesses).
-/

open SimpleGraph Finset

namespace C1

/-! ## Section 1: Floor Function, Port Allocations (§10.2), Path Lists & Ten-Core (§10.5) -/

/-- Exact central-block edge floor `f(s)` for `T(8,7,4)` (Paper Section 10.1). -/
def t874Floor (s : ℕ) : ℕ :=
  58 - 12 * ((19 - s) / 5) - (((19 - s) % 5) + 1) * (((19 - s) % 5) + 1) / 3

theorem t874Floor_values :
    t874Floor 12 = 43 ∧ t874Floor 13 = 45 ∧ t874Floor 14 = 46 ∧ t874Floor 15 = 50 ∧
    t874Floor 16 = 53 ∧ t874Floor 17 = 55 ∧ t874Floor 18 = 57 ∧ t874Floor 19 = 58 := by
  decide

theorem t874Floor_gt_turan :
    ∀ s : ℕ, 2 ≤ s → s ≤ 11 → s * s / 3 < t874Floor s := by
  intro s hs1 hs2
  interval_cases s <;> decide

/-- Greedy top-`k` sum of three descending weight buckets `(w0, v0), (w1, v1), (w2, v2)`. -/
def takeWeighted3 (k w0 v0 w1 v1 w2 v2 : ℕ) : ℕ :=
  let c0 := min k v0
  let k1 := k - c0
  let c1 := min k1 v1
  let k2 := k1 - c1
  let c2 := min k2 v2
  c0 * w0 + c1 * w1 + c2 * w2

/-- Maximum sum of `k` weights chosen from `8 - u0` copies of `max 2 (5 - u0)`,
    `7 - u1` copies of `max 2 (5 - u1)`, and `4 - u2` copies of `max 2 (5 - u2)`. -/
def portWeightSum (k u0 u1 u2 : ℕ) : ℕ :=
  let v0 := 8 - u0; let v1 := 7 - u1; let v2 := 4 - u2
  let w0 := max 2 (5 - u0); let w1 := max 2 (5 - u1); let w2 := max 2 (5 - u2)
  if w0 ≥ w1 then
    if w1 ≥ w2 then takeWeighted3 k w0 v0 w1 v1 w2 v2
    else if w0 ≥ w2 then takeWeighted3 k w0 v0 w2 v2 w1 v1
    else takeWeighted3 k w2 v2 w0 v0 w1 v1
  else
    if w0 ≥ w2 then takeWeighted3 k w1 v1 w0 v0 w2 v2
    else if w1 ≥ w2 then takeWeighted3 k w1 v1 w2 v2 w0 v0
    else takeWeighted3 k w2 v2 w1 v1 w0 v0

/-- Port-allocation edge upper bound for a 5-port configuration `(u0, u1, u2)` in `T(8,7,4)`. -/
def portEdgeCap (s u0 u1 u2 : ℕ) : ℕ :=
  (25 - (u0 * u0 + u1 * u1 + u2 * u2)) / 2 + 1 + portWeightSum (s - 5) u0 u1 u2

private lemma weighted_sum_le_takeWeighted3 {k w0 v0 w1 v1 w2 v2 a0 a1 a2 : ℕ}
    (hw01 : w1 ≤ w0) (hw12 : w2 ≤ w1)
    (ha0 : a0 ≤ v0) (ha1 : a1 ≤ v1) (ha2 : a2 ≤ v2)
    (hsum : a0 + a1 + a2 = k) :
    a0 * w0 + a1 * w1 + a2 * w2 ≤ takeWeighted3 k w0 v0 w1 v1 w2 v2 := by
  dsimp only [takeWeighted3]
  set c0 := min k v0
  set c1 := min (k - c0) v1
  set c2 := min (k - c0 - c1) v2
  have hc0_le : c0 ≤ k := Nat.min_le_left _ _
  have hc0_ge : a0 ≤ c0 := Nat.le_min.mpr ⟨by omega, ha0⟩
  have hc01_ge : a0 + a1 ≤ c0 + c1 := by
    have h1 : k - c0 ≤ v1 ∨ v1 ≤ k - c0 := le_total _ _
    rcases h1 with h | h
    · have hc1 : c1 = k - c0 := Nat.min_eq_left h
      omega
    · have hc1 : c1 = v1 := Nat.min_eq_right h
      omega
  have hc012_eq : c0 + c1 + c2 = k := by
    have h1 : c0 = k ∨ c0 = v0 := by
      rcases le_total k v0 with h | h
      · exact Or.inl (Nat.min_eq_left h)
      · exact Or.inr (Nat.min_eq_right h)
    have h2 : c1 = k - c0 ∨ c1 = v1 := by
      rcases le_total (k - c0) v1 with h | h
      · exact Or.inl (Nat.min_eq_left h)
      · exact Or.inr (Nat.min_eq_right h)
    have h3 : c2 = k - c0 - c1 ∨ c2 = v2 := by
      rcases le_total (k - c0 - c1) v2 with h | h
      · exact Or.inl (Nat.min_eq_left h)
      · exact Or.inr (Nat.min_eq_right h)
    omega
  have h1 : (c0 - a0) * w1 ≤ (c0 - a0) * w0 := Nat.mul_le_mul_left _ hw01
  have h2 : (c0 + c1 - (a0 + a1)) * w2 ≤ (c0 + c1 - (a0 + a1)) * w1 := Nat.mul_le_mul_left _ hw12
  zify [hc0_ge, hc01_ge, hw01, hw12] at h1 h2 hc012_eq hsum ⊢
  nlinarith

private lemma weighted_sum_le_portWeightSum {k u0 u1 u2 a0 a1 a2 : ℕ}
    (ha0 : a0 ≤ 8 - u0) (ha1 : a1 ≤ 7 - u1) (ha2 : a2 ≤ 4 - u2)
    (hsum : a0 + a1 + a2 = k) :
    a0 * max 2 (5 - u0) + a1 * max 2 (5 - u1) + a2 * max 2 (5 - u2) ≤
      portWeightSum k u0 u1 u2 := by
  unfold portWeightSum; dsimp only
  set w0 := max 2 (5 - u0)
  set w1 := max 2 (5 - u1)
  set w2 := max 2 (5 - u2)
  split_ifs with h01 h12 h02 h02' h12'
  · exact weighted_sum_le_takeWeighted3 (k := k) (w0 := w0) (v0 := 8 - u0) (w1 := w1) (v1 := 7 - u1) (w2 := w2) (v2 := 4 - u2) h01 h12 ha0 ha1 ha2 hsum
  · have h := weighted_sum_le_takeWeighted3 (k := k) (w0 := w0) (v0 := 8 - u0) (w1 := w2) (v1 := 4 - u2) (w2 := w1) (v2 := 7 - u1) h02 (by omega) ha0 ha2 ha1 (by omega)
    linarith
  · have h := weighted_sum_le_takeWeighted3 (k := k) (w0 := w2) (v0 := 4 - u2) (w1 := w0) (v1 := 8 - u0) (w2 := w1) (v2 := 7 - u1) (by omega) h01 ha2 ha0 ha1 (by omega)
    linarith
  · have h := weighted_sum_le_takeWeighted3 (k := k) (w0 := w1) (v0 := 7 - u1) (w1 := w0) (v1 := 8 - u0) (w2 := w2) (v2 := 4 - u2) (by omega) h02' ha1 ha0 ha2 (by omega)
    linarith
  · have h := weighted_sum_le_takeWeighted3 (k := k) (w0 := w1) (v0 := 7 - u1) (w1 := w2) (v1 := 4 - u2) (w2 := w0) (v2 := 8 - u0) h12' (by omega) ha1 ha2 ha0 (by omega)
    linarith
  · have h := weighted_sum_le_takeWeighted3 (k := k) (w0 := w2) (v0 := 4 - u2) (w1 := w1) (v1 := 7 - u1) (w2 := w0) (v2 := 8 - u0) (by omega) (by omega) ha2 ha1 ha0 (by omega)
    linarith

private def checkPortRow (s u0 u1 u2 : ℕ) : Bool :=
  if u0 + u1 + u2 != 5 || u2 > 4 then true
  else if portEdgeCap s u0 u1 u2 < t874Floor s then true
  else
    let v0 := 8 - u0; let v1 := 7 - u1; let v2 := 4 - u2
    let mv := max v0 (max v1 v2)
    let bags := 19 - s
    let budget := 5 * s - 15 - t874Floor s
    let size := max 2 ((budget - 5) / 3)
    let slack := portEdgeCap s u0 u1 u2 - t874Floor s
    let leaves := (slack - 1) / 3
    decide (13 ≤ s) &&
    decide (mv = 7 ∨ mv = 8) &&
    decide (v0 + v1 + v2 = 14) &&
    decide (bags ≤ 6) &&
    (if budget ≥ 10 then decide (size + bags ≤ 5 ∨ (s = 15 ∧ size = 2 ∧ bags = 4)) else true) &&
    (if mv = 8 then decide (u0 = 0 ∧ (leaves ≤ 1 ∨ leaves + 1 + bags ≤ 5)) else true)

private theorem checkPortAll_ok :
    (List.range 8).all (fun ds =>
      (List.range 6).all (fun u0 =>
        (List.range 6).all (fun u1 =>
          (List.range 5).all (fun u2 =>
            checkPortRow (12 + ds) u0 u1 u2)))) = true := by
  decide

private theorem checkPortSurvCount_ok :
    (((List.range 8).flatMap fun ds =>
      (List.range 6).flatMap fun u0 =>
        (List.range 6).flatMap fun u1 =>
          (List.range 5).filter fun u2 =>
            u0 + u1 + u2 == 5 && t874Floor (12 + ds) ≤ portEdgeCap (12 + ds) u0 u1 u2).length) = 71 := by
  decide

private lemma list_all_range_short {n : ℕ} {f : ℕ → Bool}
    (h : (List.range n).all f = true) {q : ℕ} (hq : q < n) : f q = true :=
  (List.all_eq_true.mp h) q (List.mem_range.mpr hq)

/-- **Section 10.2 Arithmetic Port Elimination (all 71 surviving allocations):**
    Every `(s, u0, u1, u2)` with `12 ≤ s ≤ 19`, `u0 + u1 + u2 = 5`, `u2 ≤ 4`, and
    `t874Floor s ≤ portEdgeCap s u0 u1 u2` satisfies all four structural bounds of §10.2. -/
theorem t874_port_alloc_bounds {s u0 u1 u2 : ℕ}
    (hs1 : 12 ≤ s) (hs2 : s ≤ 19)
    (hu : u0 + u1 + u2 = 5) (hu2 : u2 ≤ 4)
    (hcap : t874Floor s ≤ portEdgeCap s u0 u1 u2) :
    13 ≤ s ∧
    (max (8 - u0) (max (7 - u1) (4 - u2)) = 7 ∨ max (8 - u0) (max (7 - u1) (4 - u2)) = 8) ∧
    (10 ≤ 5 * s - 15 - t874Floor s →
      max 2 ((5 * s - 15 - t874Floor s - 5) / 3) + (19 - s) ≤ 5 ∨
      (s = 15 ∧ max 2 ((5 * s - 15 - t874Floor s - 5) / 3) = 2 ∧ 19 - s = 4)) ∧
    (max (8 - u0) (max (7 - u1) (4 - u2)) = 8 →
      u0 = 0 ∧
      ((portEdgeCap s u0 u1 u2 - t874Floor s - 1) / 3 ≤ 1 ∨
       (portEdgeCap s u0 u1 u2 - t874Floor s - 1) / 3 + 1 + (19 - s) ≤ 5)) := by
  have h1 := list_all_range_short checkPortAll_ok (q := s - 12) (by omega)
  have h2 := list_all_range_short h1 (q := u0) (by omega)
  have h3 := list_all_range_short h2 (q := u1) (by omega)
  have h4 := list_all_range_short h3 (q := u2) (by omega)
  rw [show 12 + (s - 12) = s by omega] at h4
  unfold checkPortRow at h4
  have hcond1 : (u0 + u1 + u2 != 5 || u2 > 4) = false := by
    simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq, decide_eq_false_iff_not]
    exact ⟨hu, by omega⟩
  have hcond2 : decide (portEdgeCap s u0 u1 u2 < t874Floor s) = false := by
    simp only [decide_eq_false_iff_not]; omega
  rw [hcond1, ite_eq_right Bool.false_ne_true, ite_eq_right (by omega : ¬ portEdgeCap s u0 u1 u2 < t874Floor s)] at h4
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h4
  obtain ⟨⟨⟨⟨⟨hs13, hmv⟩, _⟩, _⟩, hbud⟩, hmax8⟩ := h4
  refine ⟨hs13, hmv, fun hb => ?_, fun hm8 => ?_⟩
  · rw [ite_eq_left hb] at hbud; exact of_decide_eq_true hbud
  · rw [ite_eq_left hm8] at hmax8; exact of_decide_eq_true hmax8

section TripartiteHelpers

variable {V : Type*}

/-- Undirected edge count of a tripartite graph on pairwise disjoint `A1, A2, A3` inside `T ⊆ A1 ∪ A2 ∪ A3`. -/
theorem tripartite_edgeCountIn_le [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {A1 A2 A3 T : Finset V}
    (h12 : Disjoint A1 A2) (h13 : Disjoint A1 A3) (h23 : Disjoint A2 A3)
    (hTsub : T ⊆ A1 ∪ A2 ∪ A3)
    (hno1 : ∀ u ∈ A1, ∀ v ∈ A1, ¬ G.Adj u v)
    (hno2 : ∀ u ∈ A2, ∀ v ∈ A2, ¬ G.Adj u v)
    (hno3 : ∀ u ∈ A3, ∀ v ∈ A3, ¬ G.Adj u v) :
    edgeCountIn G T ≤
      (T ∩ A1).card * (T ∩ A2).card +
      (T ∩ A1).card * (T ∩ A3).card +
      (T ∩ A2).card * (T ∩ A3).card := by
  let T1 := T ∩ A1; let T2 := T ∩ A2; let T3 := T ∩ A3
  have hd12 : Disjoint T1 T2 := h12.mono inter_subset_right inter_subset_right
  have hd13 : Disjoint T1 T3 := h13.mono inter_subset_right inter_subset_right
  have hd23 : Disjoint T2 T3 := h23.mono inter_subset_right inter_subset_right
  have hTeq : T = (T1 ∪ T2) ∪ T3 := by
    ext x; simp only [T1, T2, T3, mem_union, mem_inter]
    constructor
    · intro hx
      have hm := hTsub hx
      simp only [mem_union] at hm
      rcases hm with (h1 | h2) | h3
      · exact Or.inl (Or.inl ⟨hx, h1⟩)
      · exact Or.inl (Or.inr ⟨hx, h2⟩)
      · exact Or.inr ⟨hx, h3⟩
    · rintro ((⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩) <;> exact hx
  have hzero : ∀ X : Finset V, (∀ u ∈ X, ∀ v ∈ X, ¬ G.Adj u v) → edgeCountIn G X = 0 := by
    intro X hno
    have h2 := two_mul_edgeCountIn G X
    have h0 : orderedEdgesIn G X = 0 := by
      unfold orderedEdgesIn
      rw [card_eq_zero, filter_eq_empty_iff]
      intro p hp hadj
      obtain ⟨h1, h2⟩ := mem_product.mp hp
      exact hno p.1 h1 p.2 h2 hadj
    omega
  have hcross_le : ∀ X Y : Finset V, crossEdges G X Y ≤ X.card * Y.card := fun X Y => by
    unfold crossEdges
    exact (card_le_card (filter_subset _ _)).trans (by rw [card_product])
  have hce1 : edgeCountIn G T1 = 0 := hzero T1 fun u hu v hv => hno1 u (mem_inter.mp hu).2 v (mem_inter.mp hv).2
  have hce2 : edgeCountIn G T2 = 0 := hzero T2 fun u hu v hv => hno2 u (mem_inter.mp hu).2 v (mem_inter.mp hv).2
  have hce3 : edgeCountIn G T3 = 0 := hzero T3 fun u hu v hv => hno3 u (mem_inter.mp hu).2 v (mem_inter.mp hv).2
  have hd12_3 : Disjoint (T1 ∪ T2) T3 := disjoint_union_left.mpr ⟨hd13, hd23⟩
  have heq1 := edgeCountIn_union_disjoint G hd12_3
  have heq2 := edgeCountIn_union_disjoint G hd12
  rw [← hTeq] at heq1
  have hcr_split : crossEdges G (T1 ∪ T2) T3 = crossEdges G T1 T3 + crossEdges G T2 T3 := by
    rw [crossEdges_eq_sum_degIn, sum_union hd12, ← crossEdges_eq_sum_degIn, ← crossEdges_eq_sum_degIn]
  have h1 := hcross_le T1 T2
  have h2 := hcross_le T1 T3
  have h3 := hcross_le T2 T3
  dsimp only [T1, T2, T3] at h1 h2 h3 heq1 heq2 hcr_split hce1 hce2 hce3
  omega

/-- Tripartite Turan bound: `edgeCountIn G T ≤ T.card * T.card / 3`. -/
theorem tripartite_edgeCountIn_le_sq_div_three [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {A1 A2 A3 T : Finset V}
    (h12 : Disjoint A1 A2) (h13 : Disjoint A1 A3) (h23 : Disjoint A2 A3)
    (hTsub : T ⊆ A1 ∪ A2 ∪ A3)
    (hno1 : ∀ u ∈ A1, ∀ v ∈ A1, ¬ G.Adj u v)
    (hno2 : ∀ u ∈ A2, ∀ v ∈ A2, ¬ G.Adj u v)
    (hno3 : ∀ u ∈ A3, ∀ v ∈ A3, ¬ G.Adj u v) :
    edgeCountIn G T ≤ T.card * T.card / 3 := by
  have hle := tripartite_edgeCountIn_le h12 h13 h23 hTsub hno1 hno2 hno3
  have hsum : (T ∩ A1).card + (T ∩ A2).card + (T ∩ A3).card = T.card := by
    have hd12 : Disjoint (T ∩ A1) (T ∩ A2) := h12.mono inter_subset_right inter_subset_right
    have hd13 : Disjoint (T ∩ A1) (T ∩ A3) := h13.mono inter_subset_right inter_subset_right
    have hd23 : Disjoint (T ∩ A2) (T ∩ A3) := h23.mono inter_subset_right inter_subset_right
    have hTeq : T = (T ∩ A1 ∪ T ∩ A2) ∪ T ∩ A3 := by
      ext x; simp only [mem_union, mem_inter]
      constructor
      · intro hx; rcases mem_union.mp (hTsub hx) with h12' | h3
        · rcases mem_union.mp h12' with h1 | h2
          · exact Or.inl (Or.inl ⟨hx, h1⟩)
          · exact Or.inl (Or.inr ⟨hx, h2⟩)
        · exact Or.inr ⟨hx, h3⟩
      · rintro ((⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩) <;> exact hx
    conv_rhs => rw [hTeq]
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hd13, hd23⟩), card_union_of_disjoint hd12]
  set a := (T ∩ A1).card; set b := (T ∩ A2).card; set c := (T ∩ A3).card
  have h3 : 3 * (a * b + a * c + b * c) ≤ (a + b + c) * (a + b + c) := by
    zify; nlinarith [sq_nonneg ((a : ℤ) - b), sq_nonneg ((a : ℤ) - c), sq_nonneg ((b : ℤ) - c)]
  rw [← hsum]
  omega

/-- **Section 10.2 `Finset V` Five-Port Elimination Certificate (`cert_t874_port_elims`):**
    Bridges a tripartite `(8, 7, 4)` block `S ⊇ U` (`|U| = 5`, `12 ≤ |S| ≤ 19`) whose edges satisfy
    the port-weight upper bound directly to all four §10.2 structural conclusions on the 71 survivors. -/
theorem cert_t874_port_elims [DecidableEq V] {R : SimpleGraph V} [DecidableRel R.Adj]
    {A1 A2 A3 U S : Finset V}
    (h12 : Disjoint A1 A2) (h13 : Disjoint A1 A3) (h23 : Disjoint A2 A3)
    (hA1 : A1.card = 8) (hA2 : A2.card = 7) (hA3 : A3.card = 4)
    (hUS : U ⊆ S) (hSsub : S ⊆ A1 ∪ A2 ∪ A3)
    (hU5 : U.card = 5) (hSlo : 12 ≤ S.card) (hShi : S.card ≤ 19)
    (hno1 : ∀ u ∈ A1, ∀ v ∈ A1, ¬ R.Adj u v)
    (hno2 : ∀ u ∈ A2, ∀ v ∈ A2, ¬ R.Adj u v)
    (hno3 : ∀ u ∈ A3, ∀ v ∈ A3, ¬ R.Adj u v)
    (hfloor : t874Floor S.card ≤ edgeCountIn R S)
    (hwt : edgeCountIn R S ≤ edgeCountIn R U + 1 +
      ((S \ U) ∩ A1).card * max 2 (5 - (U ∩ A1).card) +
      ((S \ U) ∩ A2).card * max 2 (5 - (U ∩ A2).card) +
      ((S \ U) ∩ A3).card * max 2 (5 - (U ∩ A3).card)) :
    let u0 := (U ∩ A1).card
    let u1 := (U ∩ A2).card
    let u2 := (U ∩ A3).card
    13 ≤ S.card ∧
    (max (8 - u0) (max (7 - u1) (4 - u2)) = 7 ∨ max (8 - u0) (max (7 - u1) (4 - u2)) = 8) ∧
    (10 ≤ 5 * S.card - 15 - t874Floor S.card →
      max 2 ((5 * S.card - 15 - t874Floor S.card - 5) / 3) + (19 - S.card) ≤ 5 ∨
      (S.card = 15 ∧ max 2 ((5 * S.card - 15 - t874Floor S.card - 5) / 3) = 2 ∧ 19 - S.card = 4)) ∧
    (max (8 - u0) (max (7 - u1) (4 - u2)) = 8 →
      u0 = 0 ∧
      ((portEdgeCap S.card u0 u1 u2 - t874Floor S.card - 1) / 3 ≤ 1 ∨
       (portEdgeCap S.card u0 u1 u2 - t874Floor S.card - 1) / 3 + 1 + (19 - S.card) ≤ 5)) := by
  intro u0 u1 u2
  have hUsub : U ⊆ A1 ∪ A2 ∪ A3 := hUS.trans hSsub
  have hu_sum : u0 + u1 + u2 = 5 := by
    have hd12 : Disjoint (U ∩ A1) (U ∩ A2) := h12.mono inter_subset_right inter_subset_right
    have hd13 : Disjoint (U ∩ A1) (U ∩ A3) := h13.mono inter_subset_right inter_subset_right
    have hd23 : Disjoint (U ∩ A2) (U ∩ A3) := h23.mono inter_subset_right inter_subset_right
    have hUeq : U = (U ∩ A1 ∪ U ∩ A2) ∪ U ∩ A3 := by
      ext x; simp only [mem_union, mem_inter]
      constructor
      · intro hx; rcases mem_union.mp (hUsub hx) with h12' | h3
        · rcases mem_union.mp h12' with h1 | h2
          · exact Or.inl (Or.inl ⟨hx, h1⟩)
          · exact Or.inl (Or.inr ⟨hx, h2⟩)
        · exact Or.inr ⟨hx, h3⟩
      · rintro ((⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩) <;> exact hx
    have hc : U.card = u0 + u1 + u2 := by
      rw [hUeq, card_union_of_disjoint (disjoint_union_left.mpr ⟨hd13, hd23⟩), card_union_of_disjoint hd12]
    omega
  have hu2_le : u2 ≤ 4 := (card_le_card inter_subset_right).trans (by omega)
  have hUedges : edgeCountIn R U ≤ (25 - (u0 * u0 + u1 * u1 + u2 * u2)) / 2 := by
    have hle := tripartite_edgeCountIn_le h12 h13 h23 hUsub hno1 hno2 hno3
    have hid : 2 * (u0 * u1 + u0 * u2 + u1 * u2) + (u0 * u0 + u1 * u1 + u2 * u2) = 25 := by
      have : (u0 + u1 + u2) * (u0 + u1 + u2) = 25 := by rw [hu_sum]
      linarith
    dsimp only [u0, u1, u2] at hid ⊢
    omega
  have ha_le : ∀ A : Finset V, ((S \ U) ∩ A).card ≤ A.card - (U ∩ A).card := fun A => by
    have hd : Disjoint ((S \ U) ∩ A) (U ∩ A) :=
      Finset.disjoint_left.mpr fun x h1 h2 => (mem_sdiff.mp (mem_inter.mp h1).1).2 (mem_inter.mp h2).1
    have hsub : ((S \ U) ∩ A) ∪ (U ∩ A) ⊆ A := union_subset inter_subset_right inter_subset_right
    have hc := card_le_card hsub
    rw [card_union_of_disjoint hd] at hc
    omega
  have ha0 : ((S \ U) ∩ A1).card ≤ 8 - u0 := by have := ha_le A1; rw [hA1] at this; exact this
  have ha1 : ((S \ U) ∩ A2).card ≤ 7 - u1 := by have := ha_le A2; rw [hA2] at this; exact this
  have ha2 : ((S \ U) ∩ A3).card ≤ 4 - u2 := by have := ha_le A3; rw [hA3] at this; exact this
  have ha_sum : ((S \ U) ∩ A1).card + ((S \ U) ∩ A2).card + ((S \ U) ∩ A3).card = S.card - 5 := by
    have hSUsub : S \ U ⊆ A1 ∪ A2 ∪ A3 := sdiff_subset.trans hSsub
    have hd12 : Disjoint ((S \ U) ∩ A1) ((S \ U) ∩ A2) := h12.mono inter_subset_right inter_subset_right
    have hd13 : Disjoint ((S \ U) ∩ A1) ((S \ U) ∩ A3) := h13.mono inter_subset_right inter_subset_right
    have hd23 : Disjoint ((S \ U) ∩ A2) ((S \ U) ∩ A3) := h23.mono inter_subset_right inter_subset_right
    have hEq : S \ U = (((S \ U) ∩ A1) ∪ ((S \ U) ∩ A2)) ∪ ((S \ U) ∩ A3) := by
      ext x; simp only [mem_union, mem_inter]
      constructor
      · intro hx; rcases mem_union.mp (hSUsub hx) with h12' | h3
        · rcases mem_union.mp h12' with h1 | h2
          · exact Or.inl (Or.inl ⟨hx, h1⟩)
          · exact Or.inl (Or.inr ⟨hx, h2⟩)
        · exact Or.inr ⟨hx, h3⟩
      · rintro ((⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩) <;> exact hx
    have hc : (S \ U).card = ((S \ U) ∩ A1).card + ((S \ U) ∩ A2).card + ((S \ U) ∩ A3).card := by
      conv_lhs => rw [hEq]
      rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hd13, hd23⟩), card_union_of_disjoint hd12]
    rw [card_sdiff, inter_eq_left.mpr hUS, hU5] at hc
    omega
  have hwsum := weighted_sum_le_portWeightSum ha0 ha1 ha2 ha_sum
  have hcap : t874Floor S.card ≤ portEdgeCap S.card u0 u1 u2 := by
    unfold portEdgeCap
    dsimp only [u0, u1, u2] at hUedges hwsum ⊢
    omega
  exact t874_port_alloc_bounds hSlo hShi hu_sum hu2_le hcap

end TripartiteHelpers

/-! ### Section 1.2: Ten-Core Path Lists (`h = 7, 8`), Ten-Core Profiles, and Remaining Short Rows -/

private def maskBit (m i : ℕ) : Bool := (m / (2 ^ i)) % 2 == 1

private def maskCard (h m : ℕ) : ℕ :=
  ((List.range h).filter (fun i => maskBit m i)).length

private def maskNonConsec (h m : ℕ) : Bool :=
  (List.range h).all fun i =>
    (List.range h).all fun j =>
      if maskBit m i && maskBit m j && i != j then
        decide (i + 2 ≤ j ∨ j + 2 ≤ i)
      else true

private def maskPairSep3 (h m1 m2 : ℕ) : Bool :=
  (List.range h).all fun i =>
    (List.range h).all fun j =>
      if maskBit m1 i && maskBit m2 j then
        decide (i = j ∨ i + 3 ≤ j ∨ j + 3 ≤ i)
      else true

private def validPathMasks (h minCard : ℕ) : List ℕ :=
  (List.range (2 ^ h)).filter fun m => decide (minCard ≤ maskCard h m) && maskNonConsec h m

private theorem pathLists8_check_ok :
    (validPathMasks 8 4).all (fun m1 =>
      (validPathMasks 8 4).all (fun m2 => !maskPairSep3 8 m1 m2)) = true := by
  decide

private theorem pathLists7_check_ok :
    (validPathMasks 7 3).all (fun m1 =>
      (validPathMasks 7 3).all (fun m2 =>
        if maskPairSep3 7 m1 m2 then decide (m1 = 73 ∧ m2 = 73) else true)) = true := by
  decide

private lemma finset_to_mask_props {h : ℕ} (X : Finset (Fin h)) :
    let m := ∑ i ∈ X, 2 ^ i.val
    m < 2 ^ h ∧
    (∀ i : Fin h, maskBit m i.val = true ↔ i ∈ X) ∧
    maskCard h m = X.card := by
  intro m
  have hbit : ∀ (S : Finset (Fin h)) (i : Fin h),
      (∑ j ∈ S, 2 ^ j.val) / (2 ^ i.val) % 2 = if i ∈ S then 1 else 0 := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro i; simp
    | @insert a s ha ih =>
      intro i
      rw [sum_insert ha]
      by_cases hia : i = a
      · subst hia
        have hdiv : (2 ^ i.val + ∑ j ∈ s, 2 ^ j.val) / 2 ^ i.val = 1 + (∑ j ∈ s, 2 ^ j.val) / 2 ^ i.val := by
          rw [Nat.add_div_left _ (Nat.two_pow_pos i.val), Nat.add_comm]
        rw [hdiv, ite_eq_left (mem_insert_self _ _)]
        have hih := ih i
        rw [ite_eq_right ha] at hih
        omega
      · simp only [mem_insert, hia, false_or]
        have hne : a.val ≠ i.val := fun h => hia (Fin.ext h.symm)
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hlow : ∀ T : Finset (Fin h), (∀ j ∈ T, j.val < i.val) → ∑ j ∈ T, 2 ^ j.val < 2 ^ i.val := by
            intro T hT
            calc ∑ j ∈ T, 2 ^ j.val
                = ∑ k ∈ T.image Fin.val, 2 ^ k := by
                  rw [sum_image (fun x _ y _ h => Fin.ext h)]
              _ ≤ ∑ k ∈ Finset.range i.val, 2 ^ k :=
                  sum_le_sum_of_subset fun k hk => by
                    obtain ⟨j, hj, rfl⟩ := mem_image.mp hk
                    exact mem_range.mpr (hT j hj)
              _ < 2 ^ i.val := by
                  have hgeom : ∀ n : ℕ, ∑ k ∈ Finset.range n, 2 ^ k + 1 = 2 ^ n := by
                    intro n; induction n with
                    | zero => simp
                    | succ n ihn => rw [sum_range_succ, Nat.pow_succ]; omega
                  have := hgeom i.val; omega
          let sL := s.filter fun j => j.val < i.val
          let sH := s.filter fun j => i.val ≤ j.val
          have hs_split : ∑ j ∈ s, 2 ^ j.val = (∑ j ∈ sL, 2 ^ j.val) + ∑ j ∈ sH, 2 ^ j.val := by
            rw [← sum_filter_add_sum_filter_not s (fun j : Fin h => j.val < i.val)]
            congr 1; refine sum_congr ?_ (fun _ _ => rfl)
            ext j; simp [sH]
          have hdiv_sH : 2 ^ i.val ∣ ∑ j ∈ sH, 2 ^ j.val :=
            Finset.dvd_sum fun j hj => Nat.pow_dvd_pow 2 (mem_filter.mp hj).2
          obtain ⟨q, hq⟩ := hdiv_sH
          have hL1 : ∑ j ∈ sL, 2 ^ j.val < 2 ^ i.val := hlow sL fun j hj => (mem_filter.mp hj).2
          have hL2 : 2 ^ a.val + ∑ j ∈ sL, 2 ^ j.val < 2 ^ i.val := by
            have haNot : a ∉ sL := fun h => ha (mem_filter.mp h).1
            have hins : 2 ^ a.val + ∑ j ∈ sL, 2 ^ j.val = ∑ j ∈ insert a sL, 2 ^ j.val :=
              (Finset.sum_insert (f := fun j : Fin h => 2 ^ j.val) haNot).symm
            rw [hins]
            exact hlow (insert a sL) fun j hj => by
              rcases mem_insert.mp hj with rfl | hj'
              · exact hlt
              · exact (mem_filter.mp hj').2
          have h1 : (2 ^ a.val + ∑ j ∈ s, 2 ^ j.val) / 2 ^ i.val = q := by
            rw [hs_split, ← Nat.add_assoc, hq, Nat.mul_comm (2 ^ i.val) q,
                Nat.add_mul_div_right _ _ (Nat.two_pow_pos i.val), Nat.div_eq_of_lt hL2, Nat.zero_add]
          have h2 : (∑ j ∈ s, 2 ^ j.val) / 2 ^ i.val = q := by
            rw [hs_split, hq, Nat.mul_comm (2 ^ i.val) q,
                Nat.add_mul_div_right _ _ (Nat.two_pow_pos i.val), Nat.div_eq_of_lt hL1, Nat.zero_add]
          rw [h1, ← h2, ih i]
        · have hdvd : 2 ^ (i.val + 1) ∣ 2 ^ a.val := Nat.pow_dvd_pow 2 (by omega)
          obtain ⟨r, hr⟩ := hdvd
          have hr' : 2 ^ a.val = 2 ^ i.val * (2 * r) := by rw [hr, Nat.pow_succ]; ring
          rw [hr', Nat.mul_add_div (Nat.two_pow_pos i.val)]
          have hmod : (2 * r + (∑ j ∈ s, 2 ^ j.val) / 2 ^ i.val) % 2 =
              (∑ j ∈ s, 2 ^ j.val) / 2 ^ i.val % 2 := by omega
          rw [hmod, ih i]
  have hlt : m < 2 ^ h := by
    calc m = ∑ k ∈ X.image Fin.val, 2 ^ k := by rw [sum_image (fun x _ y _ h => Fin.ext h)]
      _ ≤ ∑ k ∈ Finset.range h, 2 ^ k := sum_le_sum_of_subset fun k hk => by
          obtain ⟨j, _, rfl⟩ := mem_image.mp hk; exact mem_range.mpr j.isLt
      _ < 2 ^ h := by
          have hgeom : ∀ n : ℕ, ∑ k ∈ Finset.range n, 2 ^ k + 1 = 2 ^ n := by
            intro n; induction n with
            | zero => simp
            | succ n ihn => rw [sum_range_succ, Nat.pow_succ]; omega
          have := hgeom h; omega
  have hiff : ∀ i : Fin h, maskBit m i.val = true ↔ i ∈ X := fun i => by
    unfold maskBit
    rw [hbit X i]
    by_cases hi : i ∈ X <;> simp [hi]
  have hcard : maskCard h m = X.card := by
    unfold maskCard
    have hnd : ((List.range h).filter fun i => maskBit m i).Nodup :=
      List.nodup_range.filter _
    rw [← List.toFinset_card_of_nodup hnd]
    refine card_bij (fun k hk => ⟨k, by
      have hm := List.mem_toFinset.mp hk
      exact List.mem_range.mp (List.mem_filter.mp hm).1⟩) ?_ ?_ ?_
    · intro k hk
      have hm := List.mem_filter.mp (List.mem_toFinset.mp hk)
      exact (hiff ⟨k, List.mem_range.mp hm.1⟩).mp hm.2
    · intro k1 _ k2 _ hEq; exact congrArg Fin.val hEq
    · intro i hi
      refine ⟨i.val, List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_range.mpr i.isLt, (hiff i).mpr hi⟩), rfl⟩
  exact ⟨hlt, hiff, hcard⟩

/-- **Section 10.5.2 Path-List Exclusion (`h = 8`):**
    No two nonconsecutive subsets `X, Y ⊆ Fin 8` of size `≥ 4` have pairwise separation `0` or `≥ 3`. -/
theorem cert_t874_path_lists_8 {X Y : Finset (Fin 8)}
    (hX4 : 4 ≤ X.card) (hY4 : 4 ≤ Y.card)
    (hXnc : ∀ i ∈ X, ∀ j ∈ X, i ≠ j → i.val + 2 ≤ j.val ∨ j.val + 2 ≤ i.val)
    (hYnc : ∀ i ∈ Y, ∀ j ∈ Y, i ≠ j → i.val + 2 ≤ j.val ∨ j.val + 2 ≤ i.val)
    (hsep : ∀ i ∈ X, ∀ j ∈ Y, i = j ∨ i.val + 3 ≤ j.val ∨ j.val + 3 ≤ i.val) :
    False := by
  obtain ⟨hm1lt, hm1iff, hm1card⟩ := finset_to_mask_props X
  obtain ⟨hm2lt, hm2iff, hm2card⟩ := finset_to_mask_props Y
  set m1 := ∑ i ∈ X, 2 ^ i.val
  set m2 := ∑ i ∈ Y, 2 ^ i.val
  have hm1_in : m1 ∈ validPathMasks 8 4 := by
    rw [validPathMasks, List.mem_filter]
    refine ⟨List.mem_range.mpr hm1lt, Bool.and_eq_true_iff.mpr ⟨decide_eq_true (by omega), ?_⟩⟩
    rw [maskNonConsec, List.all_eq_true]; intro i hi
    rw [List.all_eq_true]; intro j hj
    have hi' := List.mem_range.mp hi; have hj' := List.mem_range.mp hj
    split_ifs with hcond
    · simp only [Bool.and_eq_true, bne_iff_ne] at hcond
      exact decide_eq_true (hXnc ⟨i, hi'⟩ ((hm1iff _).mp hcond.1.1) ⟨j, hj'⟩ ((hm1iff _).mp hcond.1.2)
        (fun h => hcond.2 (congrArg Fin.val h)))
    · rfl
  have hm2_in : m2 ∈ validPathMasks 8 4 := by
    rw [validPathMasks, List.mem_filter]
    refine ⟨List.mem_range.mpr hm2lt, Bool.and_eq_true_iff.mpr ⟨decide_eq_true (by omega), ?_⟩⟩
    rw [maskNonConsec, List.all_eq_true]; intro i hi
    rw [List.all_eq_true]; intro j hj
    have hi' := List.mem_range.mp hi; have hj' := List.mem_range.mp hj
    split_ifs with hcond
    · simp only [Bool.and_eq_true, bne_iff_ne] at hcond
      exact decide_eq_true (hYnc ⟨i, hi'⟩ ((hm2iff _).mp hcond.1.1) ⟨j, hj'⟩ ((hm2iff _).mp hcond.1.2)
        (fun h => hcond.2 (congrArg Fin.val h)))
    · rfl
  have hsep_b : maskPairSep3 8 m1 m2 = true := by
    rw [maskPairSep3, List.all_eq_true]; intro i hi
    rw [List.all_eq_true]; intro j hj
    have hi' := List.mem_range.mp hi; have hj' := List.mem_range.mp hj
    split_ifs with hcond
    · simp only [Bool.and_eq_true] at hcond
      have h := hsep ⟨i, hi'⟩ ((hm1iff _).mp hcond.1) ⟨j, hj'⟩ ((hm2iff _).mp hcond.2)
      exact decide_eq_true (h.imp (fun heq => congrArg Fin.val heq) id)
    · rfl
  have h1 := (List.all_eq_true.mp pathLists8_check_ok) m1 hm1_in
  have h2 := (List.all_eq_true.mp h1) m2 hm2_in
  rw [hsep_b] at h2; cases h2

/-- **Section 10.5.2 Path-List Classification (`h = 7`):**
    Any two nonconsecutive subsets `X, Y ⊆ Fin 7` of size `≥ 3` with pairwise separation `0` or `≥ 3`
    must both equal `{0, 3, 6}` (1-indexed `{1, 4, 7}`). -/
theorem cert_t874_path_lists_7 {X Y : Finset (Fin 7)}
    (hX3 : 3 ≤ X.card) (hY3 : 3 ≤ Y.card)
    (hXnc : ∀ i ∈ X, ∀ j ∈ X, i ≠ j → i.val + 2 ≤ j.val ∨ j.val + 2 ≤ i.val)
    (hYnc : ∀ i ∈ Y, ∀ j ∈ Y, i ≠ j → i.val + 2 ≤ j.val ∨ j.val + 2 ≤ i.val)
    (hsep : ∀ i ∈ X, ∀ j ∈ Y, i = j ∨ i.val + 3 ≤ j.val ∨ j.val + 3 ≤ i.val) :
    X = {⟨0, by decide⟩, ⟨3, by decide⟩, ⟨6, by decide⟩} ∧
    Y = {⟨0, by decide⟩, ⟨3, by decide⟩, ⟨6, by decide⟩} := by
  obtain ⟨hm1lt, hm1iff, hm1card⟩ := finset_to_mask_props X
  obtain ⟨hm2lt, hm2iff, hm2card⟩ := finset_to_mask_props Y
  set m1 := ∑ i ∈ X, 2 ^ i.val
  set m2 := ∑ i ∈ Y, 2 ^ i.val
  have hm1_in : m1 ∈ validPathMasks 7 3 := by
    rw [validPathMasks, List.mem_filter]
    refine ⟨List.mem_range.mpr hm1lt, Bool.and_eq_true_iff.mpr ⟨decide_eq_true (by omega), ?_⟩⟩
    rw [maskNonConsec, List.all_eq_true]; intro i hi
    rw [List.all_eq_true]; intro j hj
    have hi' := List.mem_range.mp hi; have hj' := List.mem_range.mp hj
    split_ifs with hcond
    · simp only [Bool.and_eq_true, bne_iff_ne] at hcond
      exact decide_eq_true (hXnc ⟨i, hi'⟩ ((hm1iff _).mp hcond.1.1) ⟨j, hj'⟩ ((hm1iff _).mp hcond.1.2)
        (fun h => hcond.2 (congrArg Fin.val h)))
    · rfl
  have hm2_in : m2 ∈ validPathMasks 7 3 := by
    rw [validPathMasks, List.mem_filter]
    refine ⟨List.mem_range.mpr hm2lt, Bool.and_eq_true_iff.mpr ⟨decide_eq_true (by omega), ?_⟩⟩
    rw [maskNonConsec, List.all_eq_true]; intro i hi
    rw [List.all_eq_true]; intro j hj
    have hi' := List.mem_range.mp hi; have hj' := List.mem_range.mp hj
    split_ifs with hcond
    · simp only [Bool.and_eq_true, bne_iff_ne] at hcond
      exact decide_eq_true (hYnc ⟨i, hi'⟩ ((hm2iff _).mp hcond.1.1) ⟨j, hj'⟩ ((hm2iff _).mp hcond.1.2)
        (fun h => hcond.2 (congrArg Fin.val h)))
    · rfl
  have hsep_b : maskPairSep3 7 m1 m2 = true := by
    rw [maskPairSep3, List.all_eq_true]; intro i hi
    rw [List.all_eq_true]; intro j hj
    have hi' := List.mem_range.mp hi; have hj' := List.mem_range.mp hj
    split_ifs with hcond
    · simp only [Bool.and_eq_true] at hcond
      have h := hsep ⟨i, hi'⟩ ((hm1iff _).mp hcond.1) ⟨j, hj'⟩ ((hm2iff _).mp hcond.2)
      exact decide_eq_true (h.imp (fun heq => congrArg Fin.val heq) id)
    · rfl
  have h1 := (List.all_eq_true.mp pathLists7_check_ok) m1 hm1_in
  have h2 := (List.all_eq_true.mp h1) m2 hm2_in
  rw [ite_eq_left hsep_b] at h2
  obtain ⟨hm1eq, hm2eq⟩ := of_decide_eq_true h2
  have hrec : ∀ (Z : Finset (Fin 7)), (∀ i : Fin 7, maskBit 73 i.val = true ↔ i ∈ Z) →
      Z = {⟨0, by decide⟩, ⟨3, by decide⟩, ⟨6, by decide⟩} := fun Z hZ => by
    ext ⟨i, hi⟩
    rw [← hZ ⟨i, hi⟩]
    simp only [mem_insert, mem_singleton, Fin.mk.injEq]
    interval_cases i <;> simp [maskBit]
  exact ⟨hrec X (by rwa [hm1eq] at hm1iff), hrec Y (by rwa [hm2eq] at hm2iff)⟩

/-- **Section 10.5.2 Ten-Core Part-Size Classification:**
    The only descending triples `(t0, t1, t2)` summing to `10` with tripartite capacity `≥ 30`
    are `(4, 3, 3)`, `(4, 4, 2)`, and `(5, 3, 2)`. -/
theorem cert_t874_ten_core_totals {t0 t1 t2 : ℕ}
    (h1 : t1 ≤ t0) (h2 : t2 ≤ t1) (hsum : t0 + t1 + t2 = 10)
    (hcap : 30 ≤ t0 * t1 + t0 * t2 + t1 * t2) :
    (t0 = 4 ∧ t1 = 3 ∧ t2 = 3) ∨ (t0 = 4 ∧ t1 = 4 ∧ t2 = 2) ∨ (t0 = 5 ∧ t1 = 3 ∧ t2 = 2) := by
  have hchk : (List.range 11).all (fun a =>
      (List.range 11).all (fun b =>
        (List.range 11).all (fun c =>
          if b ≤ a && c ≤ b && a + b + c == 10 && 30 ≤ a * b + a * c + b * c then
            decide ((a = 4 ∧ b = 3 ∧ c = 3) ∨ (a = 4 ∧ b = 4 ∧ c = 2) ∨ (a = 5 ∧ b = 3 ∧ c = 2))
          else true))) = true := by decide
  have ha := list_all_range_short hchk (q := t0) (by omega)
  have hb := list_all_range_short ha (q := t1) (by omega)
  have hc := list_all_range_short hb (q := t2) (by omega)
  rw [ite_eq_left (by simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]; exact ⟨⟨⟨h1, h2⟩, hsum⟩, hcap⟩)] at hc
  exact of_decide_eq_true hc

/-- **Section 10.5.2 Ten-Core Support Profile Classification:**
    Exact 6 surviving `(z, u0, u1, u2, v0, v1, v2, h)` ten-core tuples. -/
theorem cert_t874_ten_core_profiles {t0 t1 t2 u0 u1 u2 : ℕ}
    (h1 : t1 ≤ t0) (h2 : t2 ≤ t1) (hsum : t0 + t1 + t2 = 10)
    (hcap : 30 ≤ t0 * t1 + t0 * t2 + t1 * t2)
    (hu0 : u0 ≤ t0) (hu1 : u1 ≤ t1) (hu2 : u2 ≤ t2) :
    let v0 := t0 - u0; let v1 := t1 - u1; let v2 := t2 - u2
    let z := v0 + v1 + v2
    let h := min ((z * (z - 4) - 3) / 2)
        (min (v0 * v1 + v0 * v2 + v1 * v2) ((z - max v0 (max v1 v2)) * (z - 4))) +
      (u0 * u1 + u0 * u2 + u1 * u2) + (u0 * (z - v0) + u1 * (z - v1) + u2 * (z - v2))
    5 ≤ z → z ≤ 9 → 30 ≤ h →
    (z = 5 ∧ u0 = 0 ∧ u1 = 2 ∧ u2 = 3 ∧ v0 = 4 ∧ v1 = 1 ∧ v2 = 0 ∧ h = 30) ∨
    (z = 5 ∧ u0 = 0 ∧ u1 = 3 ∧ u2 = 2 ∧ v0 = 4 ∧ v1 = 0 ∧ v2 = 1 ∧ h = 30) ∨
    (z = 5 ∧ u0 = 0 ∧ u1 = 3 ∧ u2 = 2 ∧ v0 = 5 ∧ v1 = 0 ∧ v2 = 0 ∧ h = 31) ∨
    (z = 7 ∧ u0 = 0 ∧ u1 = 0 ∧ u2 = 3 ∧ v0 = 4 ∧ v1 = 3 ∧ v2 = 0 ∧ h = 30) ∨
    (z = 7 ∧ u0 = 0 ∧ u1 = 3 ∧ u2 = 0 ∧ v0 = 4 ∧ v1 = 0 ∧ v2 = 3 ∧ h = 30) ∨
    (z = 8 ∧ u0 = 0 ∧ u1 = 0 ∧ u2 = 2 ∧ v0 = 4 ∧ v1 = 4 ∧ v2 = 0 ∧ h = 30) := by
  intro v0 v1 v2 z h hz1 hz2 hh
  have htot := cert_t874_ten_core_totals h1 h2 hsum hcap
  have hchk : ∀ a b c : ℕ,
      (a = 4 ∧ b = 3 ∧ c = 3) ∨ (a = 4 ∧ b = 4 ∧ c = 2) ∨ (a = 5 ∧ b = 3 ∧ c = 2) →
      (List.range (a + 1)).all (fun x0 =>
        (List.range (b + 1)).all (fun x1 =>
          (List.range (c + 1)).all (fun x2 =>
            let y0 := a - x0; let y1 := b - x1; let y2 := c - x2
            let zz := y0 + y1 + y2
            let hv := min ((zz * (zz - 4) - 3) / 2)
                (min (y0 * y1 + y0 * y2 + y1 * y2) ((zz - max y0 (max y1 y2)) * (zz - 4))) +
              (x0 * x1 + x0 * x2 + x1 * x2) + (x0 * (zz - y0) + x1 * (zz - y1) + x2 * (zz - y2))
            if 5 ≤ zz && zz ≤ 9 && 30 ≤ hv then
              decide (
                (zz = 5 ∧ x0 = 0 ∧ x1 = 2 ∧ x2 = 3 ∧ y0 = 4 ∧ y1 = 1 ∧ y2 = 0 ∧ hv = 30) ∨
                (zz = 5 ∧ x0 = 0 ∧ x1 = 3 ∧ x2 = 2 ∧ y0 = 4 ∧ y1 = 0 ∧ y2 = 1 ∧ hv = 30) ∨
                (zz = 5 ∧ x0 = 0 ∧ x1 = 3 ∧ x2 = 2 ∧ y0 = 5 ∧ y1 = 0 ∧ y2 = 0 ∧ hv = 31) ∨
                (zz = 7 ∧ x0 = 0 ∧ x1 = 0 ∧ x2 = 3 ∧ y0 = 4 ∧ y1 = 3 ∧ y2 = 0 ∧ hv = 30) ∨
                (zz = 7 ∧ x0 = 0 ∧ x1 = 3 ∧ x2 = 0 ∧ y0 = 4 ∧ y1 = 0 ∧ y2 = 3 ∧ hv = 30) ∨
                (zz = 8 ∧ x0 = 0 ∧ x1 = 0 ∧ x2 = 2 ∧ y0 = 4 ∧ y1 = 4 ∧ y2 = 0 ∧ hv = 30))
            else true))) = true := by
    rintro a b c (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;> decide
  have hx0 := list_all_range_short (hchk t0 t1 t2 htot) (q := u0) (by omega)
  have hx1 := list_all_range_short hx0 (q := u1) (by omega)
  have hx2 := list_all_range_short hx1 (q := u2) (by omega)
  rw [ite_eq_left (by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨⟨hz1, hz2⟩, hh⟩)] at hx2
  exact of_decide_eq_true hx2

/-- **Section 10.4 / 10.5 Arithmetic Core Bounds:** -/
theorem cert_t874_ten_core_arith {s : ℕ} (hs1 : 12 ≤ s) (hs2 : s ≤ 19) :
    38 ≤ t874Floor s - 5 * (s - 11) / 2 ∧
    22 ≤ t874Floor s - 4 * (s - 10) ∧
    (if s < 19 then 32 else 30) ≤ t874Floor s - 3 * (s - 10) - 1 ∧
    33 + 2 * (s - 10) + 2 < t874Floor s ∧
    (s < 19 → 24 < t874Floor s - 4 * (s - 10)) ∧
    (s < 16 → 29 < t874Floor s - 4 * (s - 10)) ∧
    (∀ r : ℕ, r ∈ ({8, 9, 10} : List ℕ) → t874Floor s ≤ r * r / 3 + (12 - r) * (s - r) →
      r = 8 ∧ 16 ≤ s ∧ 4 ≤ t874Floor s - 21 - 3 * (s - 8)) := by
  interval_cases s <;> decide

/-- **Section 10.5 / 10.6 Remaining Short-Block `(s, k)` Row Classification:**
    Replays all 40 `(s, k)` rows (`12 ≤ s ≤ 19`, `k ∈ {0, 6, 7, 8, 9}`) from `remaining_short()`:
    either `upper < t874Floor s`, or `k = 9 ∧ s < 19` (with exact excess bounds), or `(s, k)` is
    one of the 14 open pairs (`(16,8)`, `{17,18,19} × {0,6,7,8}`, `(19,9)`). -/
theorem cert_t874_short_rows {s k : ℕ}
    (hs1 : 12 ≤ s) (hs2 : s ≤ 19)
    (hk : k = 0 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9)
    (hge : t874Floor s ≤ if k = 0 then 4 * s - 12 else k * k / 3 + 4 * (s - k)) :
    (k = 9 ∧ s < 19 ∧ 14 ≤ s ∧
      3 ≤ t874Floor s - 27 - 3 * (s - 9) ∧
      (t874Floor s - 27 - 3 * (s - 9) ≤ (s - 9) / 2 →
        17 ≤ s ∧ 26 ≤ 27 + (t874Floor s - 27 - 3 * (s - 9)) - (s - 9) / 2)) ∨
    (s = 16 ∧ k = 8) ∨
    ((s = 17 ∨ s = 18 ∨ s = 19) ∧ (k = 0 ∨ k = 6 ∨ k = 7 ∨ k = 8)) ∨
    (s = 19 ∧ k = 9) := by
  interval_cases s <;> rcases hk with rfl | rfl | rfl | rfl | rfl <;> revert hge <;> decide

/-! ## Section 2: 13 Contact Skeleton Definitions and Computable Witness Checkers (§10.6) -/

/-- Canonical 4-mark contact skeletons (`k = 4`, gaps `≥ 2`, cycle length `8 ≤ c ≤ 11`). -/
inductive Skel4Id where
  | w2222 | w2223 | w2224 | w2233 | w2323 | w2225 | w2234 | w2324 | w2333
  deriving DecidableEq, Repr

/-- Canonical 3-mark contact skeletons (`k = 3`, gaps `≥ 3`, cycle length `9 ≤ c ≤ 11`). -/
inductive Skel3Id where
  | w333 | w334 | w335 | w344
  deriving DecidableEq, Repr

def Skel4Id.c : Skel4Id → Nat
  | .w2222 => 8 | .w2223 => 9 | .w2224 => 10 | .w2233 => 10 | .w2323 => 10
  | .w2225 => 11 | .w2234 => 11 | .w2324 => 11 | .w2333 => 11

def Skel4Id.n (id : Skel4Id) : Nat := id.c + 1

def Skel4Id.ports : Skel4Id → List Nat
  | .w2222 => [0, 2, 4, 6]
  | .w2223 => [0, 2, 4, 6]
  | .w2224 => [0, 2, 4, 6]
  | .w2233 => [0, 2, 4, 7]
  | .w2323 => [0, 2, 5, 7]
  | .w2225 => [0, 2, 4, 6]
  | .w2234 => [0, 2, 4, 7]
  | .w2324 => [0, 2, 5, 7]
  | .w2333 => [0, 2, 5, 8]

def Skel4Id.mids : Skel4Id → List Nat
  | .w2222 => [1, 3, 5, 7, 8]
  | .w2223 => [1, 3, 5, 9]
  | .w2224 => [1, 3, 5, 10]
  | .w2233 => [1, 3, 10]
  | .w2323 => [1, 6, 10]
  | .w2225 => [1, 3, 5, 11]
  | .w2234 => [1, 3, 11]
  | .w2324 => [1, 6, 11]
  | .w2333 => [1, 11]

def Skel4Id.hubs : Skel4Id → List Nat
  | .w2224 => [8]
  | .w2225 => [8, 9]
  | .w2234 => [9]
  | .w2324 => [9]
  | _ => []

def Skel4Id.noSpokeBound : Skel4Id → Nat
  | .w2222 => 0 | .w2223 => 1 | .w2224 => 3 | .w2233 => 4 | .w2323 => 4
  | .w2225 => 5 | .w2234 => 5 | .w2324 => 5 | .w2333 => 6

def Skel3Id.c : Skel3Id → Nat
  | .w333 => 9 | .w334 => 10 | .w335 => 11 | .w344 => 11

def Skel3Id.n (id : Skel3Id) : Nat := id.c + 2

def Skel3Id.ports : Skel3Id → List Nat
  | .w333 => [0, 3, 6]
  | .w334 => [0, 3, 6]
  | .w335 => [0, 3, 6]
  | .w344 => [0, 3, 7]

def Skel3Id.bound : Skel3Id → Nat
  | .w333 => 3 | .w334 => 5 | .w335 => 8 | .w344 => 8

def memNatList (x : Nat) : List Nat → Bool
  | [] => false
  | y :: ys => match Nat.beq x y with | true => true | false => memNatList x ys

def isCycleStepFast (c a b : Nat) : Bool :=
  match Nat.ble (Nat.add a 1) c with
  | false => false
  | true =>
    match Nat.ble (Nat.add b 1) c with
    | false => false
    | true =>
      let a1 := Nat.add a 1
      let ma := match Nat.beq a1 c with | true => 0 | false => a1
      match Nat.beq ma b with
      | true => true
      | false =>
        let b1 := Nat.add b 1
        let mb := match Nat.beq b1 c with | true => 0 | false => b1
        Nat.beq mb a

/-- Fixed adjacency relation of a canonical 4-mark skeleton (`C_c` plus `x = c` joined to `ports`). -/
def Skel4Id.fixedAdj (id : Skel4Id) (a b : Nat) : Bool :=
  let c := id.c
  match isCycleStepFast c a b with
  | true => true
  | false =>
    match Nat.beq a c with
    | true => memNatList b id.ports
    | false =>
      match Nat.beq b c with
      | true => memNatList a id.ports
      | false => false

/-- Fixed adjacency relation of a canonical 3-mark skeleton (`C_c`, edge `(c, c+1)`, both joined to `ports`). -/
def Skel3Id.fixedAdj (id : Skel3Id) (a b : Nat) : Bool :=
  let c := id.c
  let c1 := Nat.add c 1
  match isCycleStepFast c a b with
  | true => true
  | false =>
    match Nat.beq a c with
    | true => match Nat.beq b c1 with | true => true | false => memNatList b id.ports
    | false =>
      match Nat.beq b c with
      | true => match Nat.beq a c1 with | true => true | false => memNatList a id.ports
      | false =>
        match Nat.beq a c1 with
        | true => memNatList b id.ports
        | false =>
          match Nat.beq b c1 with
          | true => memNatList a id.ports
          | false => false

def Skel4Id.isSpokePair (id : Skel4Id) (a b : Nat) : Bool :=
  (memNatList a id.mids && memNatList b id.hubs) ||
  (memNatList b id.mids && memNatList a id.hubs)

def listGetNat : List Nat → Nat → Nat
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, n + 1 => listGetNat xs n

def listGetRow : List (List Nat) → Nat → List Nat
  | [], _ => []
  | r :: _, 0 => r
  | _ :: rs, n + 1 => listGetRow rs n

private inductive ShortCliqueCert where
  | color (classes : List (List Nat)) : ShortCliqueCert
  | branch (v : Nat) (withV : ShortCliqueCert) (withoutV : ShortCliqueCert) : ShortCliqueCert

private structure ShortChordCertData where
  bad2 : List (Nat × List (Nat × Nat × Nat))
  cert : ShortCliqueCert

private structure ShortSpokeCertData where
  incompatSpoke : List (Nat × Nat × Nat)
  bad2 : List (Nat × List (Nat × Nat × Nat))
  cert : ShortCliqueCert
  earIncompat : List (Nat × Nat × Nat × Nat × Nat)

private def sBitPos (c : Nat) : Nat :=
  let i := Nat.div c 14
  let j := Nat.mod c 14
  Nat.add (Nat.div (Nat.mul j (Nat.sub j 1)) 2) i

private def sValidKey (c : Nat) : Bool :=
  Nat.ble (Nat.add (Nat.div c 14) 1) (Nat.mod c 14)

private def sHasBit (mask k : Nat) : Bool :=
  Nat.beq (Nat.mod (Nat.div mask (Nat.pow 2 (sBitPos k))) 2) 1

private def sEqPair (u v a b : Nat) : Bool :=
  match Nat.beq a u with
  | true => Nat.beq b v
  | false => match Nat.beq a v with | true => Nat.beq b u | false => false

/-- Decode and validate a base-14 packed fixed simple path from `start` to `goal` inside `Fin n`,
    returning `some (seenMask, vertexCount)` on success. -/
private def checkShortPathLoop (adj : Nat → Nat → Bool) (n prev seen len : Nat) :
    Nat → Nat → Option (Nat × Nat × Nat)
  | 0, _ => none
  | fuel + 1, w =>
    match Nat.beq w 0 with
    | true => some (prev, seen, len)
    | false =>
      let v := Nat.sub (Nat.mod w 14) 1
      match Nat.ble (Nat.add v 1) n with
      | false => none
      | true =>
        let bv := Nat.pow 2 v
        match Nat.beq (Nat.mod (Nat.div seen bv) 2) 0 with
        | false => none
        | true =>
          match adj prev v with
          | false => none
          | true => checkShortPathLoop adj n v (Nat.add seen bv) (Nat.add len 1) fuel (Nat.div w 14)

private def decodeShortPath (adj : Nat → Nat → Bool) (n w : Nat) : Option (Nat × Nat × Nat × Nat) :=
  match Nat.beq w 0 with
  | true => none
  | false =>
    let first := Nat.sub (Nat.mod w 14) 1
    match Nat.ble (Nat.add first 1) n with
    | false => none
    | true =>
      match checkShortPathLoop adj n first (Nat.pow 2 first) 1 15 (Nat.div w 14) with
      | none => none
      | some (last, seen, len) => some (first, last, seen, len)

/-- Verify a packed fixed simple path joining `{a, b}` of at least `minVerts` vertices. -/
private def checkShortPathLen (adj : Nat → Nat → Bool) (n a b minVerts w : Nat) : Bool :=
  match decodeShortPath adj n w with
  | none => false
  | some (first, last, _, len) =>
    match sEqPair a b first last with
    | false => false
    | true => Nat.ble minVerts len

/-- Verify two vertex-disjoint packed fixed simple paths `(w1, w2)` connecting `(a, b)` to
    `(u, v)` or `(v, u)` with `(len1 - 1) + (len2 - 1) + r + t > c`. -/
private def checkTwoShortPaths (adj : Nat → Nat → Bool) (n c a b u v r t w1 w2 : Nat) : Bool :=
  match decodeShortPath adj n w1 with
  | none => false
  | some (f1, l1, seen1, len1) =>
    match decodeShortPath adj n w2 with
    | none => false
    | some (f2, l2, seen2, len2) =>
      match Nat.beq (Nat.land seen1 seen2) 0 with
      | false => false
      | true =>
        let matchEnds :=
          (Nat.beq f1 a && Nat.beq f2 b && sEqPair u v l1 l2) ||
          (Nat.beq f1 b && Nat.beq f2 a && sEqPair u v l1 l2)
        match matchEnds with
        | false => false
        | true =>
          Nat.ble (Nat.add c 1) (Nat.add (Nat.add (Nat.sub len1 1) (Nat.sub len2 1)) (Nat.add r t))

private def lookupShortLWit (i j : Nat) : List (Nat × Nat × Nat) → Option Nat
  | [] => none
  | (a, b, w) :: rest =>
    match Nat.beq a i with
    | true => match Nat.beq b j with | true => some w | false => lookupShortLWit i j rest
    | false => lookupShortLWit i j rest

private def checkAllLWitsInner (adj : Nat → Nat → Bool) (n c : Nat) (Lfn : Nat → Nat → Nat)
    (wits : List (Nat × Nat × Nat)) (i : Nat) : Nat → Bool
  | 0 => true
  | j + 1 =>
    match Nat.ble (Nat.add i 1) j with
    | false => true
    | true =>
      match lookupShortLWit i j wits with
      | none => false
      | some w =>
        match checkShortPathLen adj n i j (Nat.sub (Nat.add c 1) (Lfn i j)) w with
        | false => false
        | true => checkAllLWitsInner adj n c Lfn wits i j

private def checkAllLWits (adj : Nat → Nat → Bool) (n c : Nat) (Lfn : Nat → Nat → Nat)
    (wits : List (Nat × Nat × Nat)) : Nat → Bool
  | 0 => true
  | i + 1 =>
    match checkAllLWitsInner adj n c Lfn wits i n with
    | false => false
    | true => checkAllLWits adj n c Lfn wits i

private def sHasKey (target : Nat) : List (Nat × Nat × Nat) → Bool
  | [] => false
  | (k, _, _) :: rest => match Nat.beq k target with | true => true | false => sHasKey target rest

private def sLookupBucket (a b : Nat) : List (Nat × List (Nat × Nat × Nat)) → Bool
  | [] => false
  | (k, row) :: rest => match Nat.beq k a with | true => sHasKey b row | false => sLookupBucket a b rest

private def sInBuckets (tbl : List (Nat × List (Nat × Nat × Nat))) (x y : Nat) : Bool :=
  match Nat.ble (Nat.add x 1) y with
  | true => sLookupBucket x y tbl
  | false =>
    match Nat.ble (Nat.add y 1) x with
    | true => sLookupBucket y x tbl
    | false => false

private def checkShortBad2Row (adj : Nat → Nat → Bool) (n c c1 : Nat) : List (Nat × Nat × Nat) → Bool
  | [] => true
  | (c2, w1, w2) :: rest =>
    match checkTwoShortPaths adj n c (Nat.div c1 14) (Nat.mod c1 14) (Nat.div c2 14) (Nat.mod c2 14) 1 1 w1 w2 with
    | false => false
    | true => checkShortBad2Row adj n c c1 rest

private def checkShortBad2 (adj : Nat → Nat → Bool) (n c : Nat) : List (Nat × List (Nat × Nat × Nat)) → Bool
  | [] => true
  | (c1, row) :: rest =>
    match checkShortBad2Row adj n c c1 row with
    | false => false
    | true => checkShortBad2 adj n c rest

private def sAllIncompatWith (incompat : Nat → Nat → Bool) (x : Nat) : List Nat → Bool
  | [] => true
  | y :: ys => match incompat x y with | true => sAllIncompatWith incompat x ys | false => false

private def sAllIncompatPair (incompat : Nat → Nat → Bool) : List Nat → Bool
  | [] => true
  | x :: xs => match sAllIncompatWith incompat x xs with | true => sAllIncompatPair incompat xs | false => false

private def sAddClassMask (mask : Nat) : List Nat → Option Nat
  | [] => some mask
  | x :: xs =>
    match sValidKey x with
    | false => none
    | true =>
      let b := Nat.pow 2 (sBitPos x)
      match Nat.beq (Nat.mod (Nat.div mask b) 2) 0 with
      | true => sAddClassMask (Nat.add mask b) xs
      | false => sAddClassMask mask xs

private def sClassesCheckMask (incompat : Nat → Nat → Bool) (mask rem : Nat) : List (List Nat) → Option Nat
  | [] => some mask
  | c :: cs =>
    match rem with
    | 0 => none
    | rem' + 1 =>
      match sAllIncompatPair incompat c with
      | false => none
      | true =>
        match sAddClassMask mask c with
        | none => none
        | some mask' => sClassesCheckMask incompat mask' rem' cs

private def sAllInMask (mask : Nat) : List Nat → Bool
  | [] => true
  | u :: us => match sHasBit mask u with | true => sAllInMask mask us | false => false

private def sFilterWith (incompat : Nat → Nat → Bool) (v : Nat) : List Nat → List Nat
  | [] => []
  | u :: us =>
    let rest := sFilterWith incompat v us
    match Nat.beq u v with
    | true => rest
    | false => match incompat v u with | true => rest | false => u :: rest

private def sFilterWithout (v : Nat) : List Nat → List Nat
  | [] => []
  | u :: us =>
    let rest := sFilterWithout v us
    match Nat.beq u v with | true => rest | false => u :: rest

private def checkShortCert (incompat : Nat → Nat → Bool) (U : List Nat) (k : Nat) : ShortCliqueCert → Bool
  | .color classes =>
    match sClassesCheckMask incompat 0 k classes with
    | none => false
    | some mask => sAllInMask mask U
  | .branch v withV withoutV =>
    match k with
    | 0 => false
    | k' + 1 =>
      match checkShortCert incompat (sFilterWith incompat v U) k' withV with
      | false => false
      | true => checkShortCert incompat (sFilterWithout v U) (Nat.add k' 1) withoutV

private def buildShortCandInner (n : Nat) (keep : Nat → Nat → Bool) (i : Nat) : Nat → List Nat → List Nat
  | 0, tail => tail
  | j + 1, tail =>
    match Nat.ble (Nat.add i 1) j with
    | false => tail
    | true =>
      match keep i j with
      | true => Nat.add (Nat.mul i 14) j :: buildShortCandInner n keep i j tail
      | false => buildShortCandInner n keep i j tail

private def buildShortCand (n : Nat) (keep : Nat → Nat → Bool) : Nat → List Nat
  | 0 => []
  | i + 1 => buildShortCandInner n keep i n (buildShortCand n keep i)

/-- Allowed `(i, j, r)` (`i < j`, `r ∈ {2, 3, 4}`) compatible with a spoke at hub `h` in a 4-mark skeleton. -/
def isAllowedSpokeEar (id : Skel4Id) (h i j r : Nat) : Bool :=
  if r ≥ 4 then false
  else
    let iI := !memNatList i id.ports
    let jI := !memNatList j id.ports
    if iI && jI then
      if r != 2 then false
      else if !(i == h || j == h) then false
      else if id == .w2225 then
        (h == 8 && i == 8 && j == 10) || (h == 9 && i == 7 && j == 9)
      else true
    else if r == 3 && (iI || jI) then
      if !((iI && i == h && !jI) || (jI && j == h && !iI)) then false
      else if id == .w2225 then
        (h == 8 && i == 0 && j == 8) || (h == 9 && i == 6 && j == 9)
      else true
    else true

private def checkSpokeIncompatList (id : Skel4Id) (mv hv : Nat) : List (Nat × Nat × Nat) → Bool
  | [] => true
  | (code, w1, w2) :: rest =>
    match checkTwoShortPaths id.fixedAdj id.n id.c mv hv (Nat.div code 14) (Nat.mod code 14) 1 1 w1 w2 with
    | false => false
    | true => checkSpokeIncompatList id mv hv rest

private def checkSpokeEarList (id : Skel4Id) (mv hv : Nat) : List (Nat × Nat × Nat × Nat × Nat) → Bool
  | [] => true
  | (i, j, r, w1, w2) :: rest =>
    match checkTwoShortPaths id.fixedAdj id.n id.c mv hv i j 1 r w1 w2 with
    | false => false
    | true => checkSpokeEarList id mv hv rest

private def hasEarWit (i j r : Nat) : List (Nat × Nat × Nat × Nat × Nat) → Bool
  | [] => false
  | (a, b, t, _, _) :: rest =>
    if a == i && b == j && t == r then true else hasEarWit i j r rest

private def checkAllSpokeEarsCovered (id : Skel4Id) (hv : Nat) (Lfn : Nat → Nat → Nat)
    (wits : List (Nat × Nat × Nat × Nat × Nat)) : Bool :=
  (List.range id.n).all fun i =>
    (List.range id.n).all fun j =>
      if i < j then
        [2, 3, 4].all fun r =>
          if r ≤ Lfn i j && !isAllowedSpokeEar id hv i j r then hasEarWit i j r wits else true
      else true

/-! ## Section 3: Generated L-Tables and Kernel-Verified Certificates for All 13 Skeletons -/

def skel4LTable (id : Skel4Id) : List (List Nat) :=
  match id with
  | .w2222 => [[0, 1, 2, 1, 2, 1, 2, 1, 1], [1, 0, 1, 0, 1, 0, 1, 0, 0], [2, 1, 0, 1, 2, 1, 2, 1, 1], [1, 0, 1, 0, 1, 0, 1, 0, 0], [2, 1, 2, 1, 0, 1, 2, 1, 1], [1, 0, 1, 0, 1, 0, 1, 0, 0], [2, 1, 2, 1, 2, 1, 0, 1, 1], [1, 0, 1, 0, 1, 0, 1, 0, 0], [1, 0, 1, 0, 1, 0, 1, 0, 0]]
  | .w2223 => [[0, 1, 2, 1, 2, 1, 3, 2, 1, 1], [1, 0, 1, 0, 1, 0, 1, 0, 0, 0], [2, 1, 0, 1, 2, 1, 2, 1, 1, 1], [1, 0, 1, 0, 1, 0, 1, 0, 0, 0], [2, 1, 2, 1, 0, 1, 2, 1, 1, 1], [1, 0, 1, 0, 1, 0, 1, 0, 0, 0], [3, 1, 2, 1, 2, 1, 0, 1, 2, 1], [2, 0, 1, 0, 1, 0, 1, 0, 1, 0], [1, 0, 1, 0, 1, 0, 2, 1, 0, 0], [1, 0, 1, 0, 1, 0, 1, 0, 0, 0]]
  | .w2224 => [[0, 1, 2, 1, 2, 1, 4, 3, 2, 1, 1], [1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0], [2, 1, 0, 1, 2, 1, 2, 1, 2, 1, 1], [1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0], [2, 1, 2, 1, 0, 1, 2, 1, 2, 1, 1], [1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0], [4, 1, 2, 1, 2, 1, 0, 1, 2, 3, 1], [3, 0, 1, 0, 1, 0, 1, 0, 1, 2, 0], [2, 1, 2, 1, 2, 1, 2, 1, 0, 1, 1], [1, 0, 1, 0, 1, 0, 3, 2, 1, 0, 0], [1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0]]
  | .w2233 => [[0, 1, 2, 1, 3, 2, 1, 3, 2, 1, 1], [1, 0, 1, 0, 1, 0, 0, 2, 0, 0, 0], [2, 1, 0, 1, 2, 1, 1, 3, 1, 1, 1], [1, 0, 1, 0, 1, 0, 0, 2, 0, 0, 0], [3, 1, 2, 1, 0, 1, 2, 3, 1, 2, 1], [2, 0, 1, 0, 1, 0, 1, 2, 0, 1, 0], [1, 0, 1, 0, 2, 1, 0, 1, 1, 0, 0], [3, 2, 3, 2, 3, 2, 1, 0, 1, 2, 2], [2, 0, 1, 0, 1, 0, 1, 1, 0, 1, 0], [1, 0, 1, 0, 2, 1, 0, 2, 1, 0, 0], [1, 0, 1, 0, 1, 0, 0, 2, 0, 0, 0]]
  | .w2323 => [[0, 1, 2, 2, 1, 2, 1, 3, 2, 1, 1], [1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0], [2, 1, 0, 1, 2, 3, 1, 2, 1, 2, 1], [2, 0, 1, 0, 1, 2, 0, 1, 0, 1, 0], [1, 0, 2, 1, 0, 1, 0, 2, 1, 0, 0], [2, 1, 3, 2, 1, 0, 1, 2, 2, 1, 1], [1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0], [3, 1, 2, 1, 2, 2, 1, 0, 1, 2, 1], [2, 0, 1, 0, 1, 2, 0, 1, 0, 1, 0], [1, 0, 2, 1, 0, 1, 0, 2, 1, 0, 0], [1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0]]
  | .w2225 => [[0, 1, 2, 1, 2, 1, 5, 4, 3, 2, 1, 1], [1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0], [2, 1, 0, 1, 2, 1, 2, 1, 2, 2, 1, 1], [1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0], [2, 1, 2, 1, 0, 1, 2, 1, 2, 2, 1, 1], [1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0], [5, 1, 2, 1, 2, 1, 0, 1, 2, 3, 4, 1], [4, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 0], [3, 1, 2, 1, 2, 1, 2, 1, 0, 1, 2, 1], [2, 1, 2, 1, 2, 1, 3, 2, 1, 0, 1, 1], [1, 0, 1, 0, 1, 0, 4, 3, 2, 1, 0, 0], [1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0]]
  | .w2234 => [[0, 1, 2, 1, 3, 2, 1, 4, 3, 2, 1, 1], [1, 0, 1, 0, 1, 0, 0, 2, 0, 1, 0, 0], [2, 1, 0, 1, 2, 1, 1, 3, 1, 2, 1, 1], [1, 0, 1, 0, 1, 0, 0, 2, 0, 1, 0, 0], [3, 1, 2, 1, 0, 1, 2, 3, 1, 2, 2, 1], [2, 0, 1, 0, 1, 0, 1, 2, 0, 1, 1, 0], [1, 0, 1, 0, 2, 1, 0, 1, 1, 1, 0, 0], [4, 2, 3, 2, 3, 2, 1, 0, 1, 2, 3, 2], [3, 0, 1, 0, 1, 0, 1, 1, 0, 1, 2, 0], [2, 1, 2, 1, 2, 1, 1, 2, 1, 0, 1, 1], [1, 0, 1, 0, 2, 1, 0, 3, 2, 1, 0, 0], [1, 0, 1, 0, 1, 0, 0, 2, 0, 1, 0, 0]]
  | .w2324 => [[0, 1, 2, 2, 1, 2, 1, 4, 3, 2, 1, 1], [1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0], [2, 1, 0, 1, 2, 3, 1, 2, 1, 2, 2, 1], [2, 0, 1, 0, 1, 2, 0, 1, 0, 1, 1, 0], [1, 0, 2, 1, 0, 1, 0, 2, 1, 1, 0, 0], [2, 1, 3, 2, 1, 0, 1, 2, 2, 2, 1, 1], [1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0], [4, 1, 2, 1, 2, 2, 1, 0, 1, 2, 3, 1], [3, 0, 1, 0, 1, 2, 0, 1, 0, 1, 2, 0], [2, 1, 2, 1, 1, 2, 1, 2, 1, 0, 1, 1], [1, 0, 2, 1, 0, 1, 0, 3, 2, 1, 0, 0], [1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0]]
  | .w2333 => [[0, 1, 2, 2, 1, 3, 2, 1, 3, 2, 1, 1], [1, 0, 1, 0, 0, 2, 0, 0, 2, 0, 0, 0], [2, 1, 0, 1, 2, 3, 1, 2, 3, 1, 2, 1], [2, 0, 1, 0, 1, 2, 0, 1, 2, 0, 1, 0], [1, 0, 2, 1, 0, 1, 1, 0, 2, 1, 0, 0], [3, 2, 3, 2, 1, 0, 1, 2, 3, 2, 2, 2], [2, 0, 1, 0, 1, 1, 0, 1, 2, 0, 1, 0], [1, 0, 2, 1, 0, 2, 1, 0, 1, 1, 0, 0], [3, 2, 3, 2, 2, 3, 2, 1, 0, 1, 2, 2], [2, 0, 1, 0, 1, 2, 0, 1, 1, 0, 1, 0], [1, 0, 2, 1, 0, 2, 1, 0, 2, 1, 0, 0], [1, 0, 1, 0, 0, 2, 0, 0, 2, 0, 0, 0]]

def skel3LTable (id : Skel3Id) : List (List Nat) :=
  match id with
  | .w333 => [[0, 1, 2, 3, 1, 1, 3, 2, 1, 1, 1], [1, 0, 1, 2, 0, 0, 1, 0, 0, 0, 0], [2, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0], [3, 2, 1, 0, 1, 2, 3, 1, 1, 1, 1], [1, 0, 0, 1, 0, 1, 2, 0, 0, 0, 0], [1, 0, 0, 2, 1, 0, 1, 0, 0, 0, 0], [3, 1, 1, 3, 2, 1, 0, 1, 2, 1, 1], [2, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0], [1, 0, 0, 1, 0, 0, 2, 1, 0, 0, 0], [1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1], [1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0]]
  | .w334 => [[0, 1, 2, 3, 2, 1, 4, 3, 2, 1, 1, 1], [1, 0, 1, 2, 0, 0, 1, 0, 0, 0, 0, 0], [2, 1, 0, 1, 0, 0, 2, 0, 0, 0, 0, 0], [3, 2, 1, 0, 1, 2, 3, 1, 2, 1, 1, 1], [2, 0, 0, 1, 0, 1, 2, 0, 0, 0, 0, 0], [1, 0, 0, 2, 1, 0, 1, 0, 0, 0, 0, 0], [4, 1, 2, 3, 2, 1, 0, 1, 2, 3, 1, 1], [3, 0, 0, 1, 0, 0, 1, 0, 1, 2, 0, 0], [2, 0, 0, 2, 0, 0, 2, 1, 0, 1, 0, 0], [1, 0, 0, 1, 0, 0, 3, 2, 1, 0, 0, 0], [1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 1], [1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0]]
  | .w335 => [[0, 1, 2, 3, 2, 1, 5, 4, 3, 2, 1, 1, 1], [1, 0, 1, 2, 0, 0, 1, 0, 0, 1, 0, 0, 0], [2, 1, 0, 1, 0, 0, 2, 0, 1, 0, 0, 0, 0], [3, 2, 1, 0, 1, 2, 3, 1, 2, 2, 1, 1, 1], [2, 0, 0, 1, 0, 1, 2, 0, 0, 1, 0, 0, 0], [1, 0, 0, 2, 1, 0, 1, 0, 1, 0, 0, 0, 0], [5, 1, 2, 3, 2, 1, 0, 1, 2, 3, 4, 1, 1], [4, 0, 0, 1, 0, 0, 1, 0, 1, 2, 3, 0, 0], [3, 0, 1, 2, 0, 1, 2, 1, 0, 1, 2, 0, 0], [2, 1, 0, 2, 1, 0, 3, 2, 1, 0, 1, 0, 0], [1, 0, 0, 1, 0, 0, 4, 3, 2, 1, 0, 0, 0], [1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1], [1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 1, 0]]
  | .w344 => [[0, 1, 2, 3, 2, 2, 1, 4, 3, 2, 1, 1, 1], [1, 0, 1, 2, 0, 0, 0, 2, 0, 0, 0, 0, 0], [2, 1, 0, 1, 0, 0, 0, 2, 0, 0, 0, 0, 0], [3, 2, 1, 0, 1, 2, 3, 4, 1, 2, 2, 1, 1], [2, 0, 0, 1, 0, 1, 2, 3, 0, 0, 1, 0, 0], [2, 0, 0, 2, 1, 0, 1, 2, 0, 1, 0, 0, 0], [1, 0, 0, 3, 2, 1, 0, 1, 1, 0, 0, 0, 0], [4, 2, 2, 4, 3, 2, 1, 0, 1, 2, 3, 2, 2], [3, 0, 0, 1, 0, 0, 1, 1, 0, 1, 2, 0, 0], [2, 0, 0, 2, 0, 1, 0, 2, 1, 0, 1, 0, 0], [1, 0, 0, 2, 1, 0, 0, 3, 2, 1, 0, 0, 0], [1, 0, 0, 1, 0, 0, 0, 2, 0, 0, 0, 0, 1], [1, 0, 0, 1, 0, 0, 0, 2, 0, 0, 0, 1, 0]]


def skel4L (id : Skel4Id) (i j : Nat) : Nat :=
  listGetNat (listGetRow (skel4LTable id) i) j

def skel3L (id : Skel3Id) (i j : Nat) : Nat :=
  listGetNat (listGetRow (skel3LTable id) i) j

private def checkSkel4LWits (id : Skel4Id) (wits : List (Nat × Nat × Nat)) : Bool :=
  checkAllLWits id.fixedAdj id.n id.c (skel4L id) wits id.n

private def checkSkel3LWits (id : Skel3Id) (wits : List (Nat × Nat × Nat)) : Bool :=
  checkAllLWits id.fixedAdj id.n id.c (skel3L id) wits id.n

private def checkSkel3ChordCert (id : Skel3Id) (k : Nat) (data : ShortChordCertData) : Bool :=
  match checkShortBad2 id.fixedAdj id.n id.c data.bad2 with
  | false => false
  | true =>
    let U := buildShortCand id.n (fun i j =>
      !memNatList i id.ports && !memNatList j id.ports &&
      !id.fixedAdj i j && Nat.ble 1 (skel3L id i j)) id.n
    checkShortCert (sInBuckets data.bad2) U k data.cert

private def checkSkel4NoSpokeCert (id : Skel4Id) (k : Nat) (data : ShortChordCertData) : Bool :=
  match checkShortBad2 id.fixedAdj id.n id.c data.bad2 with
  | false => false
  | true =>
    let U := buildShortCand id.n (fun i j =>
      !memNatList i id.ports && !memNatList j id.ports &&
      !id.fixedAdj i j && !id.isSpokePair i j && Nat.ble 1 (skel4L id i j)) id.n
    checkShortCert (sInBuckets data.bad2) U k data.cert

private def checkSkel4SpokeCert (id : Skel4Id) (mv hv k : Nat) (data : ShortSpokeCertData) : Bool :=
  match checkSpokeIncompatList id mv hv data.incompatSpoke with
  | false => false
  | true =>
    match checkShortBad2 id.fixedAdj id.n id.c data.bad2 with
    | false => false
    | true =>
      match checkSpokeEarList id mv hv data.earIncompat with
      | false => false
      | true =>
        match checkAllSpokeEarsCovered id hv (skel4L id) data.earIncompat with
        | false => false
        | true =>
          let U := buildShortCand id.n (fun i j =>
            !memNatList i id.ports && !memNatList j id.ports &&
            i != hv && j != hv && !id.fixedAdj i j &&
            Nat.ble 1 (skel4L id i j) &&
            !sHasKey (Nat.add (Nat.mul i 14) j) data.incompatSpoke) id.n
          checkShortCert (sInBuckets data.bad2) U k data.cert

private def skel4LWit_2222 : List (Nat × Nat × Nat) := [(0, 1, 235776941), (0, 2, 24949933), (0, 3, 462822865), (0, 4, 41168849), (0, 5, 690231865), (0, 6, 56137369), (0, 7, 899445401), (0, 8, 1004858905), (1, 2, 349299064), (1, 3, 6290102968), (1, 4, 559165672), (1, 5, 9413900008), (1, 6, 785924540), (1, 7, 12592236988), (1, 8, 13631400568), (2, 3, 462819731), (2, 4, 41165715), (2, 5, 675260211), (2, 6, 56150699), (2, 7, 899458731), (2, 8, 989887251), (3, 4, 576320014), (3, 5, 9453642958), (3, 6, 786109790), (3, 7, 12592422238), (3, 8, 13858421518), (4, 5, 689534921), (4, 6, 57053897), (4, 7, 900899753), (4, 8, 1005775433), (5, 6, 798754564), (5, 7, 12612596548), (5, 8, 14080856068), (6, 7, 852040511), (6, 8, 957454015), (7, 8, 14068024678)]
private theorem skel4LWit_2222_ok : checkSkel4LWits .w2222 skel4LWit_2222 = true := by decide
private def skel4LWit_2223 : List (Nat × Nat × Nat) := [(0, 1, 3300877287), (0, 2, 349299175), (0, 3, 6297632615), (0, 4, 559204199), (0, 5, 9413938535), (0, 6, 56137369), (0, 7, 899445401), (0, 8, 14181546905), (0, 9, 15107189735), (1, 2, 4890188452), (1, 3, 88166856612), (1, 4, 7828858788), (1, 5, 131795139492), (1, 6, 11242533780), (1, 7, 178755194452), (1, 8, 198541658240), (1, 9, 211500656292), (2, 3, 6479497979), (2, 4, 576341755), (2, 5, 9461194235), (2, 6, 803038127), (2, 7, 12768228175), (2, 8, 14181562979), (2, 9, 15334232315), (3, 4, 8068784574), (3, 5, 132456719294), (3, 6, 11242222170), (3, 7, 178692966442), (3, 8, 198541881710), (3, 9, 214679252414), (4, 5, 9657750121), (4, 6, 803015785), (4, 7, 12763783317), (4, 8, 14183539081), (4, 9, 15560906345), (5, 6, 11242220996), (5, 7, 178692731272), (5, 8, 198569547140), (5, 9, 217852688836), (6, 7, 12763766463), (6, 8, 957454015), (6, 9, 15316771155), (7, 8, 13404356218), (7, 9, 217613392298), (8, 9, 208322033845)]
private theorem skel4LWit_2223_ok : checkSkel4LWits .w2223 skel4LWit_2223 = true := by decide
private def skel4LWit_2224 : List (Nat × Nat × Nat) := [(0, 1, 46212282145), (0, 2, 4890188577), (0, 3, 88272270241), (0, 4, 7829396737), (0, 5, 131795677441), (0, 6, 56137369), (0, 7, 899445401), (0, 8, 14181546905), (0, 9, 220792014745), (0, 10, 232161703201), (1, 2, 68462640080), (1, 3, 1235811783376), (1, 4, 109611554320), (1, 5, 1845139484176), (1, 6, 157458631780), (1, 7, 2514936799636), (1, 8, 198541658436), (1, 9, 3091088208196), (1, 10, 3250263844816), (2, 3, 90712996195), (2, 4, 8068809059), (2, 5, 132562157283), (2, 6, 11247045127), (2, 7, 179638342831), (2, 8, 14181565723), (2, 9, 220792033563), (2, 10, 235340323683), (3, 4, 112963326830), (3, 5, 1855870201966), (3, 6, 157458281950), (3, 7, 2514867080506), (3, 8, 198541920126), (3, 9, 3091088469886), (3, 10, 3294764531566), (4, 5, 135213300745), (4, 6, 11247020041), (4, 7, 179633362893), (4, 8, 14184076905), (4, 9, 220794544745), (4, 10, 238518534665), (5, 6, 157458280580), (5, 7, 2514866807116), (5, 8, 198577076676), (5, 9, 3091123626436), (5, 10, 3339259485316), (6, 7, 179633343295), (6, 8, 14344969023), (6, 9, 1062867519), (6, 10, 235095845915), (7, 8, 200829566330), (7, 9, 14880145274), (7, 10, 3335842147366), (8, 9, 208322033845), (8, 10, 228983080629), (9, 10, 3205763128816)]
private theorem skel4LWit_2224_ok : checkSkel4LWits .w2224 skel4LWit_2224 = true := by decide
private def skel4LWit_2233 : List (Nat × Nat × Nat) := [(0, 1, 46212282145), (0, 2, 4890188577), (0, 3, 88272270241), (0, 4, 576347633), (0, 5, 9658984889), (0, 6, 154041307393), (0, 7, 899445401), (0, 8, 14181546905), (0, 9, 220792014745), (0, 10, 232161703201), (1, 2, 68462640080), (1, 3, 1235811783376), (1, 4, 112963328592), (1, 5, 1892986561636), (1, 6, 2156578303504), (1, 7, 12592237380), (1, 8, 2812601946324), (1, 9, 3091088208196), (1, 10, 3250263844816), (2, 3, 90712996195), (2, 4, 8068809059), (2, 5, 135213325831), (2, 6, 154096630243), (2, 7, 899464219), (2, 8, 200900139023), (2, 9, 220792033563), (2, 10, 235340323683), (3, 4, 112963326830), (3, 5, 1892986211806), (3, 6, 2157352823406), (3, 7, 12592499070), (3, 8, 2811617811146), (3, 9, 3091088469886), (3, 10, 3294764531566), (4, 5, 135213300745), (4, 6, 11247020041), (4, 7, 916496649), (4, 8, 200829843653), (4, 9, 15772809001), (4, 10, 231922985733), (5, 6, 157458280580), (5, 7, 12830953092), (5, 8, 2811613942528), (5, 9, 220819326020), (5, 10, 3291341842816), (6, 7, 179633343295), (6, 8, 198924014527), (6, 9, 3091470564287), (6, 10, 3361434548031), (7, 8, 200829566330), (7, 9, 14880145274), (7, 10, 16355934330), (8, 9, 208322033845), (8, 10, 3358092503481), (9, 10, 3205763128816)]
private theorem skel4LWit_2233_ok : checkSkel4LWits .w2233 skel4LWit_2233 = true := by decide
private def skel4LWit_2323 : List (Nat × Nat × Nat) := [(0, 1, 46212282145), (0, 2, 4890188577), (0, 3, 6479503857), (0, 4, 109610975265), (0, 5, 9413979905), (0, 6, 154041307393), (0, 7, 899445401), (0, 8, 14181546905), (0, 9, 220792014745), (0, 10, 232161703201), (1, 2, 68462640080), (1, 3, 1269981948496), (1, 4, 1534553653712), (1, 5, 131795718672), (1, 6, 2156578303504), (1, 7, 179638301460), (1, 8, 2812601946324), (1, 9, 3091088208196), (1, 10, 3250263844816), (2, 3, 90712996195), (2, 4, 8068809059), (2, 5, 689863779), (2, 6, 157458634735), (2, 7, 12831307247), (2, 8, 200900139023), (2, 9, 15770874059), (2, 10, 229873793551), (3, 4, 112963326830), (3, 5, 9658092910), (3, 6, 2204415947514), (3, 7, 179633362682), (3, 8, 2811617811146), (3, 9, 220792236830), (3, 10, 3246921800266), (4, 5, 135213300745), (4, 6, 2165899041801), (4, 7, 12595344809), (4, 8, 198544765865), (4, 9, 3091091315625), (4, 10, 3317014505481), (5, 6, 157458280580), (5, 7, 12830953092), (5, 8, 14208858180), (5, 9, 220819326020), (5, 10, 240102467716), (6, 7, 179633343295), (6, 8, 2811613929411), (6, 9, 3091470564287), (6, 10, 3361434548031), (7, 8, 200829566330), (7, 9, 14880145274), (7, 10, 236685129766), (8, 9, 208322033845), (8, 10, 3358092503481), (9, 10, 3205763128816)]
private theorem skel4LWit_2323_ok : checkSkel4LWits .w2323 skel4LWit_2323 = true := by decide
private def skel4LWit_2225 : List (Nat × Nat × Nat) := [(0, 1, 646971950171), (0, 2, 68462640219), (0, 3, 1237287572571), (0, 4, 109619083995), (0, 5, 1845147013851), (0, 6, 56137369), (0, 7, 899445401), (0, 8, 14181546905), (0, 9, 220792014745), (0, 10, 3402593219481), (0, 11, 3539518499931), (1, 2, 958476963068), (1, 3, 17322026015996), (1, 4, 1534667175932), (1, 5, 25832058193916), (1, 6, 2204491033908), (1, 7, 35222857177300), (1, 8, 2826335819988), (1, 9, 3091088208392), (1, 10, 47636305074696), (1, 11, 49553258999036), (2, 3, 1269981973963), (2, 4, 112963354059), (2, 5, 1857346018251), (2, 6, 157463645279), (2, 7, 2515918369807), (2, 8, 201881129999), (2, 9, 220792036307), (2, 10, 3402593241043), (2, 11, 3584019213771), (3, 4, 1581486956830), (3, 5, 26002844255518), (3, 6, 2204490645858), (3, 7, 35222779967050), (3, 8, 2826258609738), (3, 9, 3091088508302), (3, 10, 47636305374606), (3, 11, 50176268992798), (4, 5, 1892991547305), (4, 6, 157463617449), (4, 7, 2515912854789), (4, 8, 201875614981), (4, 9, 220795082569), (4, 10, 3402596287305), (4, 11, 3628519477161), (5, 6, 2204490644292), (5, 7, 35222779655440), (5, 8, 2826258298128), (5, 9, 3091131155972), (5, 10, 47636348022276), (5, 11, 50799272680260), (6, 7, 2515912832447), (6, 8, 201875592639), (6, 9, 15926171583), (6, 10, 1168281023), (6, 11, 3580596539163), (7, 8, 2826258296954), (7, 9, 222966402170), (7, 10, 16355934330), (7, 11, 50751355235750), (8, 9, 3121529630389), (8, 10, 228983080629), (8, 11, 3625096802553), (9, 10, 3205763128816), (9, 11, 3495017783792), (10, 11, 48930248973099)]
private theorem skel4LWit_2225_ok : checkSkel4LWits .w2225 skel4LWit_2225 = true := by decide
private def skel4LWit_2234 : List (Nat × Nat × Nat) := [(0, 1, 646971950171), (0, 2, 68462640219), (0, 3, 1237287572571), (0, 4, 7829975931), (0, 5, 131796256635), (0, 6, 2156578841467), (0, 7, 899445401), (0, 8, 14181546905), (0, 9, 220792014745), (0, 10, 3402593219481), (0, 11, 3539518499931), (1, 2, 958476963068), (1, 3, 17322026015996), (1, 4, 1581486958788), (1, 5, 26501882051892), (1, 6, 30192103780540), (1, 7, 179708449076), (1, 8, 39568709588564), (1, 9, 3091088208392), (1, 10, 47636305074696), (1, 11, 49553258999036), (2, 3, 1269981973963), (2, 4, 112963354059), (2, 5, 1892991575135), (2, 6, 2157458264139), (2, 7, 12836317791), (2, 8, 2826336399183), (2, 9, 220792036307), (2, 10, 3402593241043), (2, 11, 3584019213771), (3, 4, 1581486956830), (3, 5, 26501881663842), (3, 6, 30204415697950), (3, 7, 179708061026), (3, 8, 39567620577706), (3, 9, 3091088508302), (3, 10, 47636305374606), (3, 11, 50176268992798), (4, 5, 1892991547305), (4, 6, 157463617449), (4, 7, 12836289961), (4, 8, 2826258612693), (4, 9, 222966717909), (4, 10, 243044861449), (4, 11, 3536184563973), (5, 6, 2204490644292), (5, 7, 179708059460), (5, 8, 39567616174008), (5, 9, 3121529647032), (5, 10, 3402628060292), (5, 11, 50128351548288), (6, 7, 2515912832447), (6, 8, 2826258298143), (6, 9, 3091575977791), (6, 10, 47636792844095), (6, 11, 51110694868415), (7, 8, 2826258296954), (7, 9, 222966402170), (7, 10, 16355934330), (7, 11, 255756895654), (8, 9, 3121529630389), (8, 10, 228983080629), (8, 11, 51062860218617), (9, 10, 3205763128816), (9, 11, 3495017783792), (10, 11, 48930248973099)]
private theorem skel4LWit_2234_ok : checkSkel4LWits .w2234 skel4LWit_2234 = true := by decide
private def skel4LWit_2324 : List (Nat × Nat × Nat) := [(0, 1, 646971950171), (0, 2, 68462640219), (0, 3, 88385792475), (0, 4, 1534659067355), (0, 5, 131796256635), (0, 6, 2156578841467), (0, 7, 899445401), (0, 8, 14181546905), (0, 9, 220792014745), (0, 10, 3402593219481), (0, 11, 3539518499931), (1, 2, 958476963068), (1, 3, 17779747637444), (1, 4, 21485226942972), (1, 5, 1845147592892), (1, 6, 30192103780540), (1, 7, 2515918328436), (1, 8, 39568709588564), (1, 9, 3091088208392), (1, 10, 47636305074696), (1, 11, 49553258999036), (2, 3, 1269981973963), (2, 4, 112963354059), (2, 5, 9658120139), (2, 6, 2204491036863), (2, 7, 179708452031), (2, 8, 2826336399183), (2, 9, 223044504399), (2, 10, 243042391427), (2, 11, 3509077075983), (3, 4, 1581486956830), (3, 5, 135213681950), (3, 6, 30862869042226), (3, 7, 2515912854578), (3, 8, 39567620577706), (3, 9, 3121534050730), (3, 10, 3402593479982), (3, 11, 49506583895626), (4, 5, 1892991547305), (4, 6, 30343252968873), (4, 7, 179708061041), (4, 8, 2826258612693), (4, 9, 3091091853449), (4, 10, 47636308719753), (4, 11, 50487773583273), (5, 6, 2204490644292), (5, 7, 179708059460), (5, 8, 201875615192), (5, 9, 220826855556), (5, 10, 3402628060292), (5, 11, 3650763919172), (6, 7, 2515912832447), (6, 8, 39567616158343), (6, 9, 3091575977791), (6, 10, 47636792844095), (6, 11, 51110694868415), (7, 8, 2826258296954), (7, 9, 222966402170), (7, 10, 16355934330), (7, 11, 3602846474662), (8, 9, 3121529630389), (8, 10, 228983080629), (8, 11, 51062860218617), (9, 10, 3205763128816), (9, 11, 3495017783792), (10, 11, 48930248973099)]
private theorem skel4LWit_2324_ok : checkSkel4LWits .w2324 skel4LWit_2324 = true := by decide
private def skel4LWit_2333 : List (Nat × Nat × Nat) := [(0, 1, 646971950171), (0, 2, 68462640219), (0, 3, 90713002073), (0, 4, 1534659067355), (0, 5, 9414021275), (0, 6, 157476146521), (0, 7, 2468078588571), (0, 8, 14181546905), (0, 9, 220792014745), (0, 10, 3402593219481), (0, 11, 3539518499931), (1, 2, 958476963068), (1, 3, 17779747637444), (1, 4, 21485226942972), (1, 5, 131796297852), (1, 6, 30862874516084), (1, 7, 34553100239996), (1, 8, 198541658632), (1, 9, 43716836384468), (1, 10, 47636305074696), (1, 11, 49553258999036), (2, 3, 1269981973963), (2, 4, 112963354059), (2, 5, 9658120139), (2, 6, 2204491036863), (2, 7, 176346988107), (2, 8, 14420077759), (2, 9, 3122631170319), (2, 10, 243042391427), (2, 11, 3509077075983), (3, 4, 1581486956830), (3, 5, 135213681950), (3, 6, 30862869042226), (3, 7, 2468857833502), (3, 8, 201875614770), (3, 9, 43701477289418), (3, 10, 3402593479982), (3, 11, 49506583895626), (4, 5, 1892991547305), (4, 6, 2167488311721), (4, 7, 34564009669033), (4, 8, 198545303689), (4, 9, 3091091853449), (4, 10, 47636308719753), (4, 11, 50487773583273), (5, 6, 2204490644292), (5, 7, 179708059460), (5, 8, 14419685188), (5, 9, 222966720864), (5, 10, 243069104900), (5, 11, 262352246596), (6, 7, 2515912832447), (6, 8, 201875592639), (6, 9, 43701414839355), (6, 10, 3402967468607), (6, 11, 50439850645275), (7, 8, 2826258296954), (7, 9, 3096327694202), (7, 10, 47641544560506), (7, 11, 51421040332922), (8, 9, 3121529630389), (8, 10, 228983080629), (8, 11, 249644127413), (9, 10, 3205763128816), (9, 11, 51374365229512), (10, 11, 48930248973099)]
private theorem skel4LWit_2333_ok : checkSkel4LWits .w2333 skel4LWit_2333 = true := by decide

private def skel3LWit_333 : List (Nat × Nat × Nat) := [(0, 1, 3300877287), (0, 2, 349299175), (0, 3, 33058663), (0, 4, 8070444873), (0, 5, 9418241127), (0, 6, 56137369), (0, 7, 899445401), (0, 8, 14181546905), (0, 9, 15973576473), (0, 10, 17343952025), (1, 2, 4890188452), (1, 3, 462821284), (1, 4, 1581482141500), (1, 5, 131855375780), (1, 6, 11242585916), (1, 7, 2502701303636), (1, 8, 198541680192), (1, 9, 3122306821076), (1, 10, 3390900429268), (2, 3, 6479497979), (2, 4, 110447331067), (2, 5, 1845975260923), (2, 6, 11003253635), (2, 7, 176291627907), (2, 8, 2779583522691), (2, 9, 3126297562363), (2, 10, 3394891170555), (3, 4, 8068784574), (3, 5, 689839294), (3, 6, 57358270), (3, 7, 12768884202), (3, 8, 14184419694), (3, 9, 15974797374), (3, 10, 17345172926), (4, 5, 9657750121), (4, 6, 803015785), (4, 7, 2501698468309), (4, 8, 198581875721), (4, 9, 3126053427173), (4, 10, 3394647035365), (5, 6, 11242220996), (5, 7, 176854365316), (5, 8, 2780146260100), (5, 9, 3131060285380), (5, 10, 3399653893572), (6, 7, 12763766463), (6, 8, 957454015), (6, 9, 15926171583), (6, 10, 17296547135), (7, 8, 13404356218), (7, 9, 3130820988842), (7, 10, 3399414597034), (8, 9, 3121529630389), (8, 10, 3390123238581), (9, 10, 17019602792)]
private theorem skel3LWit_333_ok : checkSkel3LWits .w333 skel3LWit_333 = true := by decide
private def skel3LWit_334 : List (Nat × Nat × Nat) := [(0, 1, 46212282145), (0, 2, 4890188577), (0, 3, 462821409), (0, 4, 8071021113), (0, 5, 131863443265), (0, 6, 56137369), (0, 7, 899445401), (0, 8, 14181546905), (0, 9, 220792014745), (0, 10, 245443804705), (0, 11, 264629062433), (1, 2, 68462640080), (1, 3, 6479499728), (1, 4, 22140812464836), (1, 5, 1846088205712), (1, 6, 157458686660), (1, 7, 35209251305748), (1, 8, 2812729948436), (1, 9, 3091088232892), (1, 10, 48052704630996), (1, 11, 51813015145684), (2, 3, 90712996195), (2, 4, 1547843861987), (2, 5, 25845234879971), (2, 6, 11003294795), (2, 7, 2514946521839), (2, 8, 2779583563851), (2, 9, 43275235260491), (2, 10, 48106985722211), (2, 11, 51867296236899), (3, 4, 112963326830), (3, 5, 9658092910), (3, 6, 803358574), (3, 7, 179639037274), (3, 8, 14184995934), (3, 9, 220795463774), (3, 10, 245784341870), (3, 11, 264969599598), (4, 5, 135213300745), (4, 6, 11247020041), (4, 7, 35208135568541), (4, 8, 2811614211229), (4, 9, 3091136492841), (4, 10, 48103568384261), (4, 11, 51863878898949), (5, 6, 157458280580), (5, 7, 2514866826324), (5, 8, 2780259203140), (5, 9, 43275910899780), (5, 10, 48173731006596), (5, 11, 51934041521284), (6, 7, 179633343295), (6, 8, 14344969023), (6, 9, 1062867519), (6, 10, 245426369307), (6, 11, 264611627035), (7, 8, 200829566330), (7, 9, 14880145274), (7, 10, 48170313668646), (7, 11, 51930624183334), (8, 9, 208322033845), (8, 10, 3431445332149), (8, 11, 3700038940341), (9, 10, 48040234650096), (9, 11, 51800545164784), (10, 11, 254412061145)]
private theorem skel3LWit_334_ok : checkSkel3LWits .w334 skel3LWit_334 = true := by decide
private def skel3LWit_335 : List (Nat × Nat × Nat) := [(0, 1, 646971950171), (0, 2, 68462640219), (0, 3, 6479499867), (0, 4, 110673219035), (0, 5, 1846201148891), (0, 6, 56137369), (0, 7, 899445401), (0, 8, 14181546905), (0, 9, 220792014745), (0, 10, 3402593219481), (0, 11, 3746128967771), (0, 12, 4014722575963), (1, 2, 958476963068), (1, 3, 90712998140), (1, 4, 309971443985996), (1, 5, 25846816084476), (1, 6, 2204491091532), (1, 7, 493120144122580), (1, 8, 39568845120212), (1, 9, 3091088235832), (1, 10, 47636305102136), (1, 11, 733503592736980), (1, 12, 786147939942612), (2, 3, 1269981973963), (2, 4, 21691950930891), (2, 5, 361855425182667), (2, 6, 157463649395), (2, 7, 35222867437327), (2, 8, 2779583605011), (2, 9, 43275235301651), (2, 10, 666908271429907), (2, 11, 734241277683147), (2, 12, 786885624888779), (3, 4, 1581486956830), (3, 5, 135213681950), (3, 6, 11247401246), (3, 7, 2515919102666), (3, 8, 201881862858), (3, 9, 220796040014), (3, 10, 3402597244750), (3, 11, 3750896869150), (3, 12, 4019490477342), (4, 5, 1892991547305), (4, 6, 157463617449), (4, 7, 493118915483493), (4, 8, 39567616481125), (4, 9, 3091144560201), (4, 10, 47636361426505), (4, 11, 734193443033349), (4, 12, 786837790238981), (5, 6, 2204490644292), (5, 7, 35222779677392), (5, 8, 2780372146180), (5, 9, 43276023842820), (5, 10, 666909059971076), (5, 11, 735175786353476), (5, 12, 787820133559108), (6, 7, 2515912832447), (6, 8, 201875592639), (6, 9, 15926171583), (6, 10, 1168281023), (6, 11, 3745884913435), (6, 12, 4014478521627), (7, 8, 2826258296954), (7, 9, 222966402170), (7, 10, 16355934330), (7, 11, 735127868908966), (7, 12, 787772216114598), (8, 9, 3121529630389), (8, 10, 228983080629), (8, 11, 52509133493497), (8, 12, 56269444008185), (9, 10, 3205763128816), (9, 11, 52379054474736), (9, 12, 56139364989424), (10, 11, 733306762646315), (10, 12, 785951109851947), (11, 12, 3851023512838)]
private theorem skel3LWit_335_ok : checkSkel3LWits .w335 skel3LWit_335 = true := by decide
private def skel3LWit_344 : List (Nat × Nat × Nat) := [(0, 1, 646971950171), (0, 2, 68462640219), (0, 3, 6479499867), (0, 4, 112965563369), (0, 5, 131871551995), (0, 6, 2156654136827), (0, 7, 899445401), (0, 8, 14181546905), (0, 9, 220792014745), (0, 10, 3402593219481), (0, 11, 3746128967771), (0, 12, 4014722575963), (1, 2, 958476963068), (1, 3, 90712998140), (1, 4, 309971443985996), (1, 5, 26501882109516), (1, 6, 30193157915580), (1, 7, 179708506700), (1, 8, 553963839791700), (1, 9, 43718628414036), (1, 10, 47636305102136), (1, 11, 733503592736980), (1, 12, 786147939942612), (2, 3, 1269981973963), (2, 4, 22140817427571), (2, 5, 25846824191051), (2, 6, 422704210818123), (2, 7, 176291710227), (2, 8, 39568845699407), (2, 9, 43275235301651), (2, 10, 666908271429907), (2, 11, 734241277683147), (2, 12, 786885624888779), (3, 4, 1581486956830), (3, 5, 135213681950), (3, 6, 11247401246), (3, 7, 916877854), (3, 8, 2826346121386), (3, 9, 223054226602), (3, 10, 243045818894), (3, 11, 3742365269066), (3, 12, 4010958877258), (4, 5, 1892991547305), (4, 6, 157463617449), (4, 7, 12836289961), (4, 8, 553946630738709), (4, 9, 43701419361045), (4, 10, 3402641464521), (4, 11, 734193443033349), (4, 12, 786837790238981), (5, 6, 2204490644292), (5, 7, 179708059460), (5, 8, 39567616481336), (5, 9, 3091763636996), (5, 10, 47636980503300), (5, 11, 52534800610116), (5, 12, 56295111124804), (6, 7, 2515912832447), (6, 8, 2789039221311), (6, 9, 43284690917951), (6, 10, 666917727046207), (6, 11, 735487208541631), (6, 12, 788131555747263), (7, 8, 2826258296954), (7, 9, 222966402170), (7, 10, 16355934330), (7, 11, 267240073850), (7, 12, 286425331578), (8, 9, 3121529630389), (8, 10, 228983080629), (8, 11, 735439373891833), (8, 12, 788083721097465), (9, 10, 3205763128816), (9, 11, 52379054474736), (9, 12, 56139364989424), (10, 11, 733306762646315), (10, 12, 785951109851947), (11, 12, 3851023512838)]
private theorem skel3LWit_344_ok : checkSkel3LWits .w344 skel3LWit_344 = true := by decide

/-! ### Generated 3-Mark Nonport Chord Certificates -/
private def skel3ChordCert_333 : ShortChordCertData :=
  { bad2 := [], cert := .color [] }
private theorem skel3ChordCert_333_ok :
    checkSkel3ChordCert .w333 0 skel3ChordCert_333 = true := by decide
private def skel3ChordCert_334 : ShortChordCertData :=
  { bad2 := [], cert := .color [[107]] }
private theorem skel3ChordCert_334_ok :
    checkSkel3ChordCert .w334 1 skel3ChordCert_334 = true := by decide
private def skel3ChordCert_335 : ShortChordCertData :=
  { bad2 := [(23, [(122, 198541686072, 164)]), (36, [(107, 176291710227, 149)]), (65, [(78, 89, 198586254856), (108, 16355953717, 1704)]), (78, [(108, 12635185156, 2305)])], cert := .color [[65, 78, 108], [36, 107], [23, 122]] }
private theorem skel3ChordCert_335_ok :
    checkSkel3ChordCert .w335 3 skel3ChordCert_335 = true := by decide
private def skel3ChordCert_344 : ShortChordCertData :=
  { bad2 := [(62, [(79, 89, 222966425311)]), (66, [(92, 11278213833, 1915)])], cert := .color [[62, 79], [66, 92], [122]] }
private theorem skel3ChordCert_344_ok :
    checkSkel3ChordCert .w344 3 skel3ChordCert_344 = true := by decide

/-! ### Generated 4-Mark No-Spoke Nonport Chord Certificates -/
private def skel4NoSpokeCert_2222 : ShortChordCertData :=
  { bad2 := [], cert := .color [] }
private theorem skel4NoSpokeCert_2222_ok :
    checkSkel4NoSpokeCert .w2222 0 skel4NoSpokeCert_2222 = true := by decide
private def skel4NoSpokeCert_2223 : ShortChordCertData :=
  { bad2 := [], cert := .color [] }
private theorem skel4NoSpokeCert_2223_ok :
    checkSkel4NoSpokeCert .w2223 0 skel4NoSpokeCert_2223 = true := by decide
private def skel4NoSpokeCert_2224 : ShortChordCertData :=
  { bad2 := [], cert := .color [[107]] }
private theorem skel4NoSpokeCert_2224_ok :
    checkSkel4NoSpokeCert .w2224 1 skel4NoSpokeCert_2224 = true := by decide
private def skel4NoSpokeCert_2233 : ShortChordCertData :=
  { bad2 := [], cert := .color [[79], [92]] }
private theorem skel4NoSpokeCert_2233_ok :
    checkSkel4NoSpokeCert .w2233 2 skel4NoSpokeCert_2233 = true := by decide
private def skel4NoSpokeCert_2323 : ShortChordCertData :=
  { bad2 := [], cert := .color [[51], [64]] }
private theorem skel4NoSpokeCert_2323_ok :
    checkSkel4NoSpokeCert .w2323 2 skel4NoSpokeCert_2323 = true := by decide
private def skel4NoSpokeCert_2234 : ShortChordCertData :=
  { bad2 := [(79, [(92, 104, 199060615624), (122, 228983097272, 136)]), (80, [(92, 11264809604, 1915), (93, 104, 220829083241)]), (93, [(122, 199029428031, 164)])], cert := .branch 122 (.color [[80, 92]]) (.color [[79, 92], [80, 93]]) }
private theorem skel4NoSpokeCert_2234_ok :
    checkSkel4NoSpokeCert .w2234 2 skel4NoSpokeCert_2234 = true := by decide
private def skel4NoSpokeCert_2324 : ShortChordCertData :=
  { bad2 := [(51, [(64, 74, 198545380232), (122, 228987500970, 136)]), (52, [(64, 8068899822, 1915), (65, 74, 220792280713)]), (65, [(122, 198545303689, 164)])], cert := .branch 122 (.color [[52, 64]]) (.color [[51, 64], [52, 65]]) }
private theorem skel4NoSpokeCert_2324_ok :
    checkSkel4NoSpokeCert .w2324 2 skel4NoSpokeCert_2324 = true := by decide
private def skel4NoSpokeCert_2333 : ShortChordCertData :=
  { bad2 := [(49, [(62, 113498500126, 106)]), (52, [(65, 112963403662, 151)]), (94, [(107, 179844170303, 151)])], cert := .color [[49, 62], [52, 65], [94, 107]] }
private theorem skel4NoSpokeCert_2333_ok :
    checkSkel4NoSpokeCert .w2333 3 skel4NoSpokeCert_2333 = true := by decide

/-! ### Generated 4-Mark Spoke-Present Certificates and Spoke-Ear Witnesses -/
private def skel4SpokeCert_2224_1_8 : ShortSpokeCertData :=
  { incompatSpoke := [(107, 12592237380, 149)],
    bad2 := [],
    cert := .color [],
    earIncompat := [(0, 6, 3, 974948, 1493), (0, 6, 4, 974948, 1493), (0, 7, 2, 192248212, 121), (0, 7, 3, 192248212, 121), (6, 9, 2, 785924932, 149), (6, 9, 3, 785924932, 149), (7, 9, 2, 12592237380, 149)] }
private theorem skel4SpokeCert_2224_1_8_ok :
    checkSkel4SpokeCert .w2224 1 8 1 skel4SpokeCert_2224_1_8 = true := by decide
private def skel4SpokeCert_2224_3_8 : ShortSpokeCertData :=
  { incompatSpoke := [(107, 12592499070, 149)],
    bad2 := [],
    cert := .color [],
    earIncompat := [(0, 6, 3, 625118, 1493), (0, 6, 4, 625118, 1493), (0, 7, 2, 122529082, 121), (0, 7, 3, 122529082, 121), (6, 9, 2, 786186622, 149), (6, 9, 3, 786186622, 149), (7, 9, 2, 12592499070, 149)] }
private theorem skel4SpokeCert_2224_3_8_ok :
    checkSkel4SpokeCert .w2224 3 8 1 skel4SpokeCert_2224_3_8 = true := by decide
private def skel4SpokeCert_2224_5_8 : ShortSpokeCertData :=
  { incompatSpoke := [(107, 12627655620, 149)],
    bad2 := [],
    cert := .color [],
    earIncompat := [(0, 6, 3, 623748, 1493), (0, 6, 4, 623748, 1493), (0, 7, 2, 122255692, 121), (0, 7, 3, 122255692, 121), (6, 9, 2, 821343172, 149), (6, 9, 3, 821343172, 149), (7, 9, 2, 12627655620, 149)] }
private theorem skel4SpokeCert_2224_5_8_ok :
    checkSkel4SpokeCert .w2224 5 8 1 skel4SpokeCert_2224_5_8 = true := by decide
private def skel4SpokeCert_2224_10_8 : ShortSpokeCertData :=
  { incompatSpoke := [(107, 121, 14880145277)],
    bad2 := [],
    cert := .color [],
    earIncompat := [(0, 6, 3, 345, 4009821), (0, 6, 4, 345, 4009821), (0, 7, 2, 345, 64246109), (0, 7, 3, 345, 64246109), (6, 9, 2, 1493, 75919113), (6, 9, 3, 1493, 75919113), (7, 9, 2, 121, 14880145277)] }
private theorem skel4SpokeCert_2224_10_8_ok :
    checkSkel4SpokeCert .w2224 10 8 1 skel4SpokeCert_2224_10_8 = true := by decide
private def skel4SpokeCert_2225_1_8 : ShortSpokeCertData :=
  { incompatSpoke := [(23, 2, 3122583765429), (51, 828, 15931632565), (79, 245044, 81284261), (107, 223043925204, 121), (108, 12592237576, 2305), (137, 29612, 1289911989)],
    bad2 := [],
    cert := .color [],
    earIncompat := [(0, 6, 3, 4009812, 5049), (0, 6, 4, 1013364, 1493), (0, 7, 2, 64246100, 5049), (0, 7, 3, 199777748, 121), (0, 7, 4, 199777748, 121), (2, 9, 2, 44, 15931632565), (4, 9, 2, 14548, 81284261), (6, 9, 2, 1137973300, 1493), (6, 9, 3, 785925128, 149), (6, 10, 2, 785925128, 2305), (6, 10, 3, 785925128, 2305), (6, 10, 4, 785925128, 2305), (7, 9, 2, 12592237576, 149), (7, 10, 2, 12592237576, 2305), (7, 10, 3, 12592237576, 2305)] }
private theorem skel4SpokeCert_2225_1_8_ok :
    checkSkel4SpokeCert .w2225 1 8 1 skel4SpokeCert_2225_1_8 = true := by decide
private def skel4SpokeCert_2225_1_9 : ShortSpokeCertData :=
  { incompatSpoke := [(22, 2, 2779583220984), (50, 828, 14181568600), (78, 245044, 72370616), (108, 16433457364, 1704), (122, 198541658632, 164), (123, 1012967636, 33288)],
    bad2 := [],
    cert := .color [],
    earIncompat := [(0, 6, 3, 1013364, 20912), (0, 6, 4, 1013364, 20912), (0, 7, 2, 199777748, 1704), (0, 7, 3, 199777748, 1704), (0, 7, 4, 199777748, 1704), (0, 8, 2, 1012967636, 360), (0, 8, 3, 199777748, 136), (2, 8, 2, 44, 14181568600), (4, 8, 2, 14548, 72370616), (6, 10, 2, 83838260, 20912), (6, 10, 3, 785925128, 164), (6, 10, 4, 785925128, 164), (7, 10, 2, 12592237576, 164), (7, 10, 3, 12592237576, 164), (8, 10, 2, 198541658632, 164)] }
private theorem skel4SpokeCert_2225_1_9_ok :
    checkSkel4SpokeCert .w2225 1 9 1 skel4SpokeCert_2225_1_9 = true := by decide
private def skel4SpokeCert_2225_3_8 : ShortSpokeCertData :=
  { incompatSpoke := [(23, 438, 15931632565), (51, 4, 3121533932981), (79, 1250, 15926193957), (107, 222966714954, 121), (108, 12592537486, 2305), (137, 5803998, 6663925)],
    bad2 := [],
    cert := .color [],
    earIncompat := [(0, 6, 3, 4011382, 5049), (0, 6, 4, 625314, 1493), (0, 7, 2, 64247670, 5049), (0, 7, 3, 122567498, 121), (0, 7, 4, 122567498, 121), (2, 9, 2, 46, 15931632565), (4, 9, 2, 74, 15926193957), (6, 9, 2, 1137585250, 1493), (6, 9, 3, 786225038, 149), (6, 10, 2, 786225038, 2305), (6, 10, 3, 786225038, 2305), (6, 10, 4, 786225038, 2305), (7, 9, 2, 12592537486, 149), (7, 10, 2, 12592537486, 2305), (7, 10, 3, 12592537486, 2305)] }
private theorem skel4SpokeCert_2225_3_8_ok :
    checkSkel4SpokeCert .w2225 3 8 1 skel4SpokeCert_2225_3_8 = true := by decide
private def skel4SpokeCert_2225_3_9 : ShortSpokeCertData :=
  { incompatSpoke := [(22, 438, 14181568600), (50, 4, 2779587496136), (78, 1250, 14184691272), (108, 16356247114, 1704), (122, 198541958542, 164), (123, 5168202, 6574984)],
    bad2 := [],
    cert := .color [],
    earIncompat := [(0, 6, 3, 625314, 20912), (0, 6, 4, 625314, 20912), (0, 7, 2, 122567498, 1704), (0, 7, 3, 122567498, 1704), (0, 7, 4, 1019274, 1704), (0, 8, 2, 1012969206, 360), (0, 8, 3, 122567498, 136), (2, 8, 2, 46, 14181568600), (4, 8, 2, 74, 14184691272), (6, 10, 2, 83450210, 20912), (6, 10, 3, 786225038, 164), (6, 10, 4, 786225038, 164), (7, 10, 2, 12592537486, 164), (7, 10, 3, 12592537486, 164), (8, 10, 2, 198541958542, 164)] }
private theorem skel4SpokeCert_2225_3_9_ok :
    checkSkel4SpokeCert .w2225 3 9 1 skel4SpokeCert_2225_3_9 = true := by decide
private def skel4SpokeCert_2225_5_8 : ShortSpokeCertData :=
  { incompatSpoke := [(23, 85924, 81284261), (51, 860, 15926193957), (79, 6, 3121529646853), (107, 222966403344, 121), (108, 12635185156, 2305), (137, 1137583684, 34421)],
    bad2 := [],
    cert := .color [],
    earIncompat := [(0, 6, 3, 4234852, 5049), (0, 6, 4, 623748, 1493), (0, 7, 2, 64471140, 5049), (0, 7, 3, 122255888, 121), (0, 7, 4, 122255888, 121), (2, 9, 2, 9092, 81284261), (4, 9, 2, 76, 15926193957), (6, 9, 2, 1137583684, 1493), (6, 9, 3, 828872708, 149), (6, 10, 2, 828872708, 2305), (6, 10, 3, 828872708, 2305), (6, 10, 4, 828872708, 2305), (7, 9, 2, 12635185156, 149), (7, 10, 2, 12635185156, 2305), (7, 10, 3, 12635185156, 2305)] }
private theorem skel4SpokeCert_2225_5_8_ok :
    checkSkel4SpokeCert .w2225 5 8 1 skel4SpokeCert_2225_5_8 = true := by decide
private def skel4SpokeCert_2225_5_9 : ShortSpokeCertData :=
  { incompatSpoke := [(22, 85924, 72370616), (50, 860, 14184691272), (78, 6, 2780215674568), (108, 16355935504, 1704), (122, 198584606212, 164), (123, 26368, 1304882120)],
    bad2 := [],
    cert := .color [],
    earIncompat := [(0, 6, 3, 623748, 20912), (0, 6, 4, 623748, 20912), (0, 7, 2, 122255888, 1704), (0, 7, 3, 122255888, 1704), (0, 7, 4, 623748, 1704), (0, 8, 2, 1013192676, 360), (0, 8, 3, 122255888, 136), (2, 8, 2, 9092, 72370616), (4, 8, 2, 76, 14184691272), (6, 10, 2, 83448644, 20912), (6, 10, 3, 828872708, 164), (6, 10, 4, 828872708, 164), (7, 10, 2, 12635185156, 164), (7, 10, 3, 12635185156, 164), (8, 10, 2, 198584606212, 164)] }
private theorem skel4SpokeCert_2225_5_9_ok :
    checkSkel4SpokeCert .w2225 5 9 1 skel4SpokeCert_2225_5_9 = true := by decide
private def skel4SpokeCert_2225_11_8 : ShortSpokeCertData :=
  { incompatSpoke := [(23, 235776949, 29622), (51, 2361333, 5804006), (79, 17957, 1137583690), (107, 121, 222966402174), (108, 2305, 12592235626), (137, 3121529630389, 12)],
    bad2 := [],
    cert := .color [],
    earIncompat := [(0, 6, 3, 5049, 4009822), (0, 6, 4, 5049, 4009822), (0, 7, 2, 5049, 64246110), (0, 7, 3, 5049, 64246110), (0, 7, 4, 5049, 64246110), (2, 9, 2, 24949941, 29622), (4, 9, 2, 210037, 5804006), (6, 9, 2, 1493, 1137583690), (6, 9, 3, 1493, 1137583690), (6, 10, 2, 2305, 785923178), (6, 10, 3, 1493, 83448650), (6, 10, 4, 1493, 83448650), (7, 9, 2, 121, 222966402174), (7, 10, 2, 121, 16355934334), (7, 10, 3, 121, 16355934334)] }
private theorem skel4SpokeCert_2225_11_8_ok :
    checkSkel4SpokeCert .w2225 11 8 1 skel4SpokeCert_2225_11_8 = true := by decide
private def skel4SpokeCert_2225_11_9 : ShortSpokeCertData :=
  { incompatSpoke := [(22, 5848, 1012967646), (50, 2272392, 5168210), (78, 672401096, 26374), (108, 1704, 16355934334), (122, 164, 198541656682), (123, 2779583193544, 12)],
    bad2 := [],
    cert := .color [],
    earIncompat := [(0, 6, 3, 20912, 623754), (0, 6, 4, 360, 4009822), (0, 7, 2, 1704, 122254718), (0, 7, 3, 360, 64246110), (0, 7, 4, 360, 64246110), (0, 8, 2, 360, 1012967646), (0, 8, 3, 360, 1012967646), (2, 8, 2, 121096, 5168210), (4, 8, 2, 39920072, 26374), (6, 10, 2, 20912, 83448650), (6, 10, 3, 20912, 83448650), (6, 10, 4, 20912, 425766), (7, 10, 2, 1704, 16355934334), (7, 10, 3, 1704, 83448650), (8, 10, 2, 136, 16355934334)] }
private theorem skel4SpokeCert_2225_11_9_ok :
    checkSkel4SpokeCert .w2225 11 9 1 skel4SpokeCert_2225_11_9 = true := by decide
private def skel4SpokeCert_2234_1_9 : ShortSpokeCertData :=
  { incompatSpoke := [(80, 83838260, 251408), (92, 4009812, 5181032), (122, 198541658632, 164)],
    bad2 := [],
    cert := .color [],
    earIncompat := [(0, 4, 3, 5140, 2940528), (0, 5, 2, 1013364, 251408), (0, 7, 3, 64246100, 360), (0, 7, 4, 1013364, 1704), (0, 8, 2, 2804997204, 136), (0, 8, 3, 2804997204, 136), (1, 7, 2, 2, 176291326200), (2, 7, 3, 44, 899467096), (3, 7, 2, 828, 899467096), (4, 10, 2, 427716, 2940528), (7, 10, 2, 12592237576, 164), (7, 10, 3, 12592237576, 164), (7, 11, 2, 64246100, 33288), (8, 10, 2, 198541658632, 164)] }
private theorem skel4SpokeCert_2234_1_9_ok :
    checkSkel4SpokeCert .w2234 1 9 1 skel4SpokeCert_2234_1_9 = true := by decide
private def skel4SpokeCert_2234_3_9 : ShortSpokeCertData :=
  { incompatSpoke := [(80, 83450210, 251408), (92, 20458, 1015532808), (122, 198541958542, 164)],
    bad2 := [],
    cert := .color [],
    earIncompat := [(0, 4, 3, 3182, 2940528), (0, 5, 2, 625314, 251408), (0, 7, 3, 64247670, 360), (0, 7, 4, 625314, 1704), (0, 8, 2, 1715986346, 136), (0, 8, 3, 1715986346, 136), (1, 7, 2, 438, 899467096), (2, 7, 3, 46, 899467096), (3, 7, 2, 4, 176295601352), (4, 10, 2, 8068899822, 164), (7, 10, 2, 12592537486, 164), (7, 10, 3, 12592537486, 164), (7, 11, 2, 327786, 6574984), (8, 10, 2, 198541958542, 164)] }
private theorem skel4SpokeCert_2234_3_9_ok :
    checkSkel4SpokeCert .w2234 3 9 1 skel4SpokeCert_2234_3_9 = true := by decide
private def skel4SpokeCert_2234_11_9 : ShortSpokeCertData :=
  { incompatSpoke := [(80, 251408, 83448650), (92, 11002924488, 1888), (122, 136, 228983080632)],
    bad2 := [],
    cert := .color [],
    earIncompat := [(0, 4, 3, 2940528, 3190), (0, 5, 2, 251408, 623754), (0, 7, 3, 360, 64246110), (0, 7, 4, 360, 64246110), (0, 8, 2, 360, 1012967646), (0, 8, 3, 360, 1012967646), (1, 7, 2, 5848, 64246110), (2, 7, 3, 121096, 327794), (3, 7, 2, 2272392, 327794), (4, 10, 2, 2940528, 425766), (7, 10, 2, 164, 12592235626), (7, 10, 3, 1704, 83448650), (7, 11, 2, 176291298760, 12), (8, 10, 2, 136, 228983080632)] }
private theorem skel4SpokeCert_2234_11_9_ok :
    checkSkel4SpokeCert .w2234 11 9 1 skel4SpokeCert_2234_11_9 = true := by decide
private def skel4SpokeCert_2324_1_9 : ShortSpokeCertData :=
  { incompatSpoke := [(52, 427716, 33058672), (64, 14548, 1012986376), (122, 198541658632, 164)],
    bad2 := [],
    cert := .color [],
    earIncompat := [(0, 3, 2, 5140, 33058672), (0, 7, 3, 14228468, 1704), (0, 7, 4, 14228468, 1704), (0, 8, 2, 2804997204, 136), (0, 8, 3, 2804997204, 136), (2, 10, 2, 4890189040, 164), (4, 7, 2, 14548, 64264840), (5, 8, 2, 245044, 5181032), (7, 10, 2, 12592237576, 164), (7, 10, 3, 12592237576, 164), (8, 10, 2, 198541658632, 164)] }
private theorem skel4SpokeCert_2324_1_9_ok :
    checkSkel4SpokeCert .w2324 1 9 1 skel4SpokeCert_2324_1_9 = true := by decide
private def skel4SpokeCert_2324_6_9 : ShortSpokeCertData :=
  { incompatSpoke := [(52, 12047, 1168303608), (64, 370139, 39920072), (122, 199029428031, 164)],
    bad2 := [],
    cert := .color [],
    earIncompat := [(0, 3, 2, 12047, 8755064), (0, 7, 3, 8732479, 1704), (0, 7, 4, 8732479, 1704), (0, 8, 2, 1711566983, 136), (0, 8, 3, 1711566983, 136), (2, 10, 2, 127295, 5989112), (4, 7, 2, 558881155, 1704), (5, 8, 2, 9413615519, 136), (7, 10, 2, 13080006975, 164), (7, 10, 3, 13080006975, 164), (8, 10, 2, 199029428031, 164)] }
private theorem skel4SpokeCert_2324_6_9_ok :
    checkSkel4SpokeCert .w2324 6 9 1 skel4SpokeCert_2324_6_9 = true := by decide
private def skel4SpokeCert_2324_11_9 : ShortSpokeCertData :=
  { incompatSpoke := [(52, 33058672, 425766), (64, 39920072, 369164), (122, 136, 228983080632)],
    bad2 := [],
    cert := .color [],
    earIncompat := [(0, 3, 2, 33058672, 3190), (0, 7, 3, 360, 64246110), (0, 7, 4, 360, 64246110), (0, 8, 2, 360, 1012967646), (0, 8, 3, 360, 1012967646), (2, 10, 2, 349299184, 2182), (4, 7, 2, 39920072, 23420), (5, 8, 2, 672401096, 1888), (7, 10, 2, 1704, 1168281028), (7, 10, 3, 1704, 1168281028), (8, 10, 2, 136, 228983080632)] }
private theorem skel4SpokeCert_2324_11_9_ok :
    checkSkel4SpokeCert .w2324 11 9 1 skel4SpokeCert_2324_11_9 = true := by decide


/-! ## Section 4: Universal Soundness Proofs and Public Exports for All 13 Skeletons (§10.6) -/

section ShortSoundness

variable {V : Type*}

private lemma nat_add_eq (a b : ℕ) : Nat.add a b = a + b := rfl
private lemma nat_sub_eq (a b : ℕ) : Nat.sub a b = a - b := rfl
private lemma nat_mul_eq (a b : ℕ) : Nat.mul a b = a * b := rfl
private lemma nat_div_eq (a b : ℕ) : Nat.div a b = a / b := rfl
private lemma nat_mod_eq (a b : ℕ) : Nat.mod a b = a % b := rfl
private lemma nat_pow_eq (a b : ℕ) : Nat.pow a b = a ^ b := rfl

private lemma nat_beq_true_of_eq {a b : ℕ} (h : a = b) : Nat.beq a b = true := by
  subst h; exact Nat.beq_refl a

private lemma nat_beq_false_of_ne {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false := by
  cases hb : Nat.beq a b with
  | false => rfl
  | true => exact (h (Nat.eq_of_beq_eq_true hb)).elim

private lemma nat_ne_of_beq_false {a b : ℕ} (h : Nat.beq a b = false) : a ≠ b := by
  intro hEq; subst hEq
  have ht : Nat.beq a a = true := Nat.beq_refl a
  rw [ht] at h; cases h

private lemma memNatList_iff_mem {x : ℕ} {L : List ℕ} : memNatList x L = true ↔ x ∈ L := by
  induction L with
  | nil => simp [memNatList]
  | cons a as ih =>
    unfold memNatList
    cases hx : Nat.beq x a with
    | true =>
      have hEq : x = a := Nat.eq_of_beq_eq_true hx
      subst hEq; simp
    | false =>
      have hne : x ≠ a := nat_ne_of_beq_false hx
      simp [ih, hne]

private lemma short_head_congr {α : Type*} {L1 L2 : List α} (h : L1 = L2)
    (h1 : L1 ≠ []) (h2 : L2 ≠ []) : L1.head h1 = L2.head h2 := by
  subst h; rfl

/-- Build `HasCycleIn G B L.length` from a duplicate-free cyclic `List V`. -/
private lemma short_list_to_hasCycleIn {G : SimpleGraph V} {B : Finset V} {L : List V}
    (hne : L ≠ []) (hnd : L.Nodup) (hmem : ∀ x ∈ L, x ∈ B)
    (hch : L.IsChain G.Adj) (hclose : G.Adj (L.getLast hne) (L.head hne)) :
    HasCycleIn G B L.length := by
  let v : Fin L.length → V := fun i => L[i.val]'i.isLt
  refine ⟨v, ?_, fun i => hmem _ (List.getElem_mem i.isLt), ?_⟩
  · intro a b hEq
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hEq)
  · intro i
    have hi := i.isLt
    by_cases hlast : i.val + 1 < L.length
    · have hmod : (i.val + 1) % L.length = i.val + 1 := Nat.mod_eq_of_lt hlast
      have hstep := List.isChain_iff_getElem.mp hch i.val hlast
      dsimp only [v]; convert hstep using 2
    · have htop : i.val + 1 = L.length := by omega
      have hmod : (i.val + 1) % L.length = 0 := by rw [htop, Nat.mod_self]
      dsimp only [v]
      have h1 : L[i.val]'hi = L.getLast hne := by rw [List.getLast_eq_getElem]; congr 1; omega
      have h2 : L[(i.val + 1) % L.length]'(Nat.mod_lt _ (by omega)) = L.head hne := by
        rw [List.head_eq_getElem]; congr 1
      rw [h1, h2]; exact hclose

private lemma short_isChain_reverse {G : SimpleGraph V} :
    ∀ {L : List V}, L.IsChain G.Adj → L.reverse.IsChain G.Adj
  | [], _ => List.isChain_nil
  | [x], _ => List.isChain_singleton x
  | a :: b :: rest, h => by
    have hab : G.Adj a b := (List.isChain_cons_cons.mp h).1
    have htl : (b :: rest).IsChain G.Adj := (List.isChain_cons_cons.mp h).2
    have hrev := short_isChain_reverse htl
    rw [List.reverse_cons]
    refine List.isChain_append.mpr ⟨hrev, List.isChain_singleton a, ?_⟩
    intro x hx y hy
    have hy' : y = a := (by simpa using hy : a = y).symm
    have hne : (b :: rest).reverse ≠ [] := by simp
    rw [List.getLast?_eq_some_getLast hne] at hx
    have hx' : x = b := by
      have h1 := Option.some.inj hx
      rw [List.getLast_reverse] at h1
      exact h1.symm
    rw [hx', hy']; exact hab.symm

private lemma short_simplePath_reverse {G : SimpleGraph V} {L : List V} (h : IsSimplePath G L) :
    IsSimplePath G L.reverse :=
  ⟨List.nodup_reverse.mpr h.1, short_isChain_reverse h.2⟩

private lemma short_simplePath_prefix {G : SimpleGraph V} {L1 L2 : List V}
    (h : IsSimplePath G (L1 ++ L2)) : IsSimplePath G L1 :=
  ⟨h.1.sublist (List.sublist_append_left L1 L2), h.2.prefix ⟨L2, rfl⟩⟩

private lemma short_simplePath_append_adj {G : SimpleGraph V} {L1 L2 : List V}
    (h1 : IsSimplePath G L1) (h2 : IsSimplePath G L2)
    (hdisj : ∀ x ∈ L1, x ∉ L2)
    (hjoin : ∀ (hne1 : L1 ≠ []) (hne2 : L2 ≠ []), G.Adj (L1.getLast hne1) (L2.head hne2)) :
    IsSimplePath G (L1 ++ L2) := by
  refine ⟨List.nodup_append.mpr ⟨h1.1, h2.1, fun x hx y hy hEq => hdisj x hx (hEq ▸ hy)⟩, ?_⟩
  rw [List.isChain_append]
  refine ⟨h1.2, h2.2, fun x hx y hy => ?_⟩
  cases L1 with
  | nil => simp at hx
  | cons a as =>
    cases L2 with
    | nil => simp at hy
    | cons b bs =>
      have hne1 : a :: as ≠ [] := List.cons_ne_nil _ _
      have hne2 : b :: bs ≠ [] := List.cons_ne_nil _ _
      rw [List.getLast?_eq_some_getLast hne1] at hx
      have hx' : x = (a :: as).getLast hne1 := (Option.some.inj hx).symm
      have hy' : y = (b :: bs).head hne2 := by simpa using hy.symm
      rw [hx', hy']
      exact hjoin hne1 hne2

/-- An `S`-ear of length `r ≥ 1` (`r + 1` vertices) in `G` inside `B` joining `u, v ∈ VS`
    whose internal vertices all lie in `B \ VS`. -/
def HasEarOff [DecidableEq V] (G : SimpleGraph V) (B VS : Finset V) (r : ℕ) (u v : V) : Prop :=
  1 ≤ r ∧ u ∈ VS ∧ v ∈ VS ∧ u ≠ v ∧
  ∃ (P : List V) (hPne : P ≠ []),
    IsSimplePath G P ∧ (∀ x ∈ P, x ∈ B) ∧ P.length = r + 1 ∧
    P.head hPne = u ∧ P.getLast hPne = v ∧
    ∀ k : Fin P.length, 0 < k.val → k.val + 1 < P.length → P[k.val] ∉ VS

lemma HasEarOff.symm [DecidableEq V] {G : SimpleGraph V} {B VS : Finset V} {r : ℕ} {u v : V}
    (h : HasEarOff G B VS r u v) : HasEarOff G B VS r v u := by
  obtain ⟨hr, hu, hv, hne, P, hPne, hP, hPmem, hPlen, hPhd, hPlast, hPint⟩ := h
  refine ⟨hr, hv, hu, hne.symm, P.reverse, by simp [hPne], short_simplePath_reverse hP,
    fun x hx => hPmem x (List.mem_reverse.mp hx), by simpa using hPlen,
    by rw [List.head_reverse]; exact hPlast, by rw [List.getLast_reverse]; exact hPhd, ?_⟩
  intro k hk0 hklt
  have hlen : P.reverse.length = P.length := List.length_reverse
  rw [List.getElem_reverse]
  exact hPint ⟨P.length - 1 - k.val, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)

lemma HasEarOff.of_adj [DecidableEq V] {G : SimpleGraph V} {B VS : Finset V} {u v : V}
    (hVS : VS ⊆ B) (hu : u ∈ VS) (hv : v ∈ VS) (hadj : G.Adj u v) :
    HasEarOff G B VS 1 u v := by
  refine ⟨le_refl 1, hu, hv, hadj.ne, [u, v], List.cons_ne_nil _ _,
    ⟨List.nodup_cons.mpr ⟨by simp [hadj.ne], List.nodup_singleton _⟩,
     List.isChain_cons_cons.mpr ⟨hadj, List.isChain_singleton _⟩⟩,
    fun x hx => by rcases List.mem_cons.mp hx with rfl | hx'; exact hVS hu; rw [List.mem_singleton.mp hx']; exact hVS hv,
    rfl, rfl, rfl, fun k hk0 hklt => by simp at hklt; omega⟩

/-- Two internally disjoint `S`-ears of lengths `r, t ≥ 1` joining `(u1, v1)` and `(u2, v2)`. -/
def HasTwoDisjointEarsOff [DecidableEq V] (G : SimpleGraph V) (B VS : Finset V)
    (r t : ℕ) (u1 v1 u2 v2 : V) : Prop :=
  1 ≤ r ∧ 1 ≤ t ∧ u1 ∈ VS ∧ v1 ∈ VS ∧ u1 ≠ v1 ∧ u2 ∈ VS ∧ v2 ∈ VS ∧ u2 ≠ v2 ∧
  ∃ (P1 P2 : List V) (h1 : P1 ≠ []) (h2 : P2 ≠ []),
    IsSimplePath G P1 ∧ IsSimplePath G P2 ∧
    (∀ x ∈ P1, x ∈ B) ∧ (∀ x ∈ P2, x ∈ B) ∧
    P1.length = r + 1 ∧ P2.length = t + 1 ∧
    P1.head h1 = u1 ∧ P1.getLast h1 = v1 ∧
    P2.head h2 = u2 ∧ P2.getLast h2 = v2 ∧
    (∀ k : Fin P1.length, 0 < k.val → k.val + 1 < P1.length → P1[k.val] ∉ VS) ∧
    (∀ k : Fin P2.length, 0 < k.val → k.val + 1 < P2.length → P2[k.val] ∉ VS) ∧
    (∀ k1 : Fin P1.length, 0 < k1.val → k1.val + 1 < P1.length →
      ∀ k2 : Fin P2.length, 0 < k2.val → k2.val + 1 < P2.length → P1[k1.val] ≠ P2[k2.val])

lemma HasTwoDisjointEarsOff.of_adj_and_ear [DecidableEq V] {G : SimpleGraph V} {B VS : Finset V}
    (hVS : VS ⊆ B) {u1 v1 u2 v2 : V} {t : ℕ}
    (hu1 : u1 ∈ VS) (hv1 : v1 ∈ VS) (hadj : G.Adj u1 v1)
    (hear : HasEarOff G B VS t u2 v2) :
    HasTwoDisjointEarsOff G B VS 1 t u1 v1 u2 v2 := by
  obtain ⟨ht, hu2, hv2, hne2, P2, h2, hP2, hP2mem, hP2len, hP2hd, hP2last, hP2int⟩ := hear
  refine ⟨le_refl 1, ht, hu1, hv1, hadj.ne, hu2, hv2, hne2,
    [u1, v1], P2, List.cons_ne_nil _ _, h2,
    ⟨List.nodup_cons.mpr ⟨by simp [hadj.ne], List.nodup_singleton _⟩,
     List.isChain_cons_cons.mpr ⟨hadj, List.isChain_singleton _⟩⟩, hP2,
    fun x hx => by rcases List.mem_cons.mp hx with rfl | hx'; exact hVS hu1; rw [List.mem_singleton.mp hx']; exact hVS hv1,
    hP2mem, rfl, hP2len, rfl, rfl, hP2hd, hP2last,
    fun k hk0 hklt => by simp at hklt; omega,
    hP2int,
    fun k1 hk10 hk1lt => by simp at hk1lt; omega⟩

/-- Embedding of a canonical 4-mark contact skeleton into `(G, B)`. -/
structure IsSkel4 (G : SimpleGraph V) (B : Finset V) (id : Skel4Id) (φ : Fin id.n → V) : Prop where
  inj : Function.Injective φ
  mem : ∀ i : Fin id.n, φ i ∈ B
  fixedAdj : ∀ i j : Fin id.n, id.fixedAdj i.val j.val = true → G.Adj (φ i) (φ j)

/-- Embedding of a canonical 3-mark contact skeleton into `(G, B)`. -/
structure IsSkel3 (G : SimpleGraph V) (B : Finset V) (id : Skel3Id) (φ : Fin id.n → V) : Prop where
  inj : Function.Injective φ
  mem : ∀ i : Fin id.n, φ i ∈ B
  fixedAdj : ∀ i j : Fin id.n, id.fixedAdj i.val j.val = true → G.Adj (φ i) (φ j)

/-- Nonport vertex set `I = S \ M` of a 4-mark skeleton embedding `φ`. -/
def skel4Nonports [DecidableEq V] (id : Skel4Id) (φ : Fin id.n → V) : Finset V :=
  (univ.filter fun i : Fin id.n => !memNatList i.val id.ports).image φ

/-- Nonport vertex set `I = S \ M` of a 3-mark skeleton embedding `φ`. -/
def skel3Nonports [DecidableEq V] (id : Skel3Id) (φ : Fin id.n → V) : Finset V :=
  (univ.filter fun i : Fin id.n => !memNatList i.val id.ports).image φ

/-! ### Bitmask and Packed Fixed-Path Soundness -/

private lemma div_pow2_mod2_add {mask pos k : ℕ} (hzero : mask / 2 ^ pos % 2 = 0) :
    (mask + 2 ^ pos) / 2 ^ k % 2 = if k = pos then 1 else mask / 2 ^ k % 2 := by
  by_cases hkp : k = pos
  · subst hkp
    rw [ite_eq_left rfl, Nat.add_div_right _ (Nat.two_pow_pos k)]
    omega
  · rw [ite_eq_right hkp]
    rcases lt_or_gt_of_ne hkp with hlt | hgt
    · have hdvd : 2 ^ (k + 1) ∣ 2 ^ pos := Nat.pow_dvd_pow 2 (by omega)
      obtain ⟨r, hr⟩ := hdvd
      have hr' : 2 ^ pos = 2 ^ k * (2 * r) := by rw [hr, Nat.pow_succ]; ring
      rw [hr', Nat.add_mul_div_left _ _ (Nat.two_pow_pos k)]
      omega
    · -- `pos < k`, and bit `pos` of `mask` is 0, so `mask % 2^k + 2^pos < 2^k`!
      set r := mask % 2 ^ k
      set q := mask / 2 ^ k
      have hmask : mask = 2 ^ k * q + r := (Nat.div_add_mod mask (2 ^ k)).symm
      have hr_lt : r < 2 ^ k := Nat.mod_lt mask (Nat.two_pow_pos k)
      have hr_bit : r / 2 ^ pos % 2 = 0 := by
        have hdvd : 2 ^ (pos + 1) ∣ 2 ^ k := Nat.pow_dvd_pow 2 (by omega)
        obtain ⟨t, ht⟩ := hdvd
        have ht' : 2 ^ k * q = 2 ^ pos * (2 * (t * q)) := by rw [ht, Nat.pow_succ]; ring
        have hdiv : mask / 2 ^ pos = 2 * (t * q) + r / 2 ^ pos := by
          rw [hmask, ht', Nat.mul_add_div (Nat.two_pow_pos pos)]
        omega
      have hr_add_lt : r + 2 ^ pos < 2 ^ k := by
        set r0 := r % 2 ^ pos
        set r1 := r / 2 ^ pos
        have hr_eq : r = 2 ^ pos * r1 + r0 := (Nat.div_add_mod r (2 ^ pos)).symm
        have hr0_lt : r0 < 2 ^ pos := Nat.mod_lt r (Nat.two_pow_pos pos)
        have hr1_even : r1 % 2 = 0 := hr_bit
        have hpow : 2 ^ k = 2 ^ pos * 2 ^ (k - pos) := by rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
        have hge2 : 2 ∣ 2 ^ (k - pos) := by
          have : 1 ≤ k - pos := by omega
          exact ⟨2 ^ (k - pos - 1), by
            rw [← Nat.pow_succ', Nat.succ_eq_add_one, show k - pos - 1 + 1 = k - pos by omega]⟩
        obtain ⟨half, hhalf⟩ := hge2
        have hr1_lt : r1 < 2 * half := by
          have hmul : 2 ^ pos * r1 < 2 ^ pos * (2 * half) := by rw [← hhalf, ← hpow]; omega
          exact Nat.lt_of_mul_lt_mul_left hmul
        have hr1_le : r1 + 1 < 2 * half := by omega
        have hmul2 : 2 ^ pos * (r1 + 1) + r0 < 2 ^ pos * (2 * half) := by
          have : 2 ^ pos * (r1 + 1) + 2 ^ pos ≤ 2 ^ pos * (2 * half) := by
            calc 2 ^ pos * (r1 + 1) + 2 ^ pos = 2 ^ pos * (r1 + 2) := by ring
              _ ≤ 2 ^ pos * (2 * half) := Nat.mul_le_mul_left _ (by omega)
          omega
        rw [hpow, hhalf]; linarith
      have hdiv_eq : (mask + 2 ^ pos) / 2 ^ k = q := by
        rw [hmask, Nat.add_assoc, Nat.mul_add_div (Nat.two_pow_pos k), Nat.div_eq_of_lt hr_add_lt, Nat.add_zero]
      rw [hdiv_eq]

private lemma land_eq_zero_disjoint {a b k : ℕ} (h : Nat.land a b = 0)
    (ha : a / 2 ^ k % 2 = 1) (hb : b / 2 ^ k % 2 = 1) : False := by
  have h1 : a.testBit k = true := by rw [Nat.testBit_eq_decide_div_mod_eq]; exact decide_eq_true ha
  have h2 : b.testBit k = true := by rw [Nat.testBit_eq_decide_div_mod_eq]; exact decide_eq_true hb
  have h3 : (Nat.land a b).testBit k = false := by rw [h]; exact Nat.zero_testBit k
  change (a &&& b).testBit k = false at h3
  rw [Nat.testBit_and, h1, h2] at h3
  cases h3

private lemma checkShortPathLoop_sound {n : ℕ} {adj : Nat → Nat → Bool}
    {G : SimpleGraph V} {φ : Fin n → V}
    (hinj : Function.Injective φ)
    (hadj : ∀ i j : Fin n, adj i.val j.val = true → G.Adj (φ i) (φ j)) :
    ∀ (fuel w prev seen len : ℕ) (hprev : prev < n)
      (P0 : List V) (hP0ne : P0 ≠ []),
      IsSimplePath G P0 →
      P0.length = len →
      P0.getLast hP0ne = φ ⟨prev, hprev⟩ →
      (∀ x ∈ P0, ∃ i : Fin n, φ i = x) →
      (∀ i : Fin n, seen / 2 ^ i.val % 2 = 1 ↔ φ i ∈ P0) →
      ∀ (last seen' len' : ℕ),
        checkShortPathLoop adj n prev seen len fuel w = some (last, seen', len') →
        ∃ (hlast : last < n), len ≤ len' ∧
        ∃ (P : List V) (hPne : P ≠ []),
          IsSimplePath G P ∧ P.length = len' ∧
          P.head hPne = P0.head hP0ne ∧ P.getLast hPne = φ ⟨last, hlast⟩ ∧
          (∀ x ∈ P, ∃ i : Fin n, φ i = x) ∧
          ∀ i : Fin n, seen' / 2 ^ i.val % 2 = 1 ↔ φ i ∈ P := by
  intro fuel
  induction fuel with
  | zero => intro w prev seen len _ _ _ _ _ _ _ _ last seen' len' h; cases h
  | succ fuel ih =>
    intro w prev seen len hprev P0 hP0ne hP0 hP0len hP0last hP0range hseen last seen' len' h
    unfold checkShortPathLoop at h
    cases hw : Nat.beq w 0 with
    | true =>
      rw [hw] at h; dsimp only at h
      injection h with hEq
      injection hEq with h1 h23
      injection h23 with h2 h3
      subst h1; subst h2; subst h3
      exact ⟨hprev, le_refl _, P0, hP0ne, hP0, hP0len, rfl, hP0last, hP0range, hseen⟩
    | false =>
      rw [hw] at h; dsimp only at h
      set v := Nat.sub (Nat.mod w 14) 1
      cases hv_lt : Nat.ble (Nat.add v 1) n with
      | false => rw [hv_lt] at h; cases h
      | true =>
        rw [hv_lt] at h; dsimp only at h
        have hv : v < n := by have := Nat.le_of_ble_eq_true hv_lt; rw [nat_add_eq] at this; omega
        cases hnotseen : Nat.beq (Nat.mod (Nat.div seen (Nat.pow 2 v)) 2) 0 with
        | false => rw [hnotseen] at h; cases h
        | true =>
          rw [hnotseen] at h; dsimp only at h
          have hbit0 : seen / 2 ^ v % 2 = 0 := Nat.eq_of_beq_eq_true hnotseen
          cases hadj_b : adj prev v with
          | false => rw [hadj_b] at h; cases h
          | true =>
            rw [hadj_b] at h; dsimp only at h
            have hstep : G.Adj (φ ⟨prev, hprev⟩) (φ ⟨v, hv⟩) := hadj ⟨prev, hprev⟩ ⟨v, hv⟩ hadj_b
            have hvNotP0 : φ ⟨v, hv⟩ ∉ P0 := fun hmem => by
              have h1 := (hseen ⟨v, hv⟩).mpr hmem; dsimp only at h1; omega
            let P1 := P0 ++ [φ ⟨v, hv⟩]
            have hP1ne : P1 ≠ [] := by simp [P1]
            have hP1 : IsSimplePath G P1 :=
              short_simplePath_append_adj hP0 ⟨List.nodup_singleton _, List.isChain_singleton _⟩
                (fun x hx hmem => hvNotP0 (by rw [List.mem_singleton.mp hmem] at hx; exact hx))
                (fun _ _ => by rw [hP0last]; exact hstep)
            have hP1len : P1.length = len + 1 := by simp [P1, hP0len]
            have hP1last : P1.getLast hP1ne = φ ⟨v, hv⟩ :=
              List.getLast_append_of_ne_nil hP1ne (List.cons_ne_nil _ _)
            have hP1hd : P1.head hP1ne = P0.head hP0ne := List.head_append_of_ne_nil hP0ne
            have hP1range : ∀ x ∈ P1, ∃ i : Fin n, φ i = x := fun x hx => by
              rcases List.mem_append.mp hx with h1 | h2
              · exact hP0range x h1
              · exact ⟨⟨v, hv⟩, (List.mem_singleton.mp h2).symm⟩
            have hseen1 : ∀ i : Fin n, (Nat.add seen (Nat.pow 2 v)) / 2 ^ i.val % 2 = 1 ↔ φ i ∈ P1 := by
              intro i
              change (seen + 2 ^ v) / 2 ^ i.val % 2 = 1 ↔ φ i ∈ P0 ++ [φ ⟨v, hv⟩]
              rw [div_pow2_mod2_add hbit0, List.mem_append, List.mem_singleton]
              by_cases hiv : i.val = v
              · rw [ite_eq_left hiv]
                have hiEq : i = ⟨v, hv⟩ := Fin.ext hiv
                simp [hiEq]
              · rw [ite_eq_right hiv, hseen i]
                have hne : φ i ≠ φ ⟨v, hv⟩ := fun hEq => hiv (congrArg Fin.val (hinj hEq))
                simp [hne]
            obtain ⟨hlast_lt, hlen_le, P, hPne, hP, hPlen, hPhd, hPlast, hPrange, hseen'⟩ :=
              ih (Nat.div w 14) v (Nat.add seen (Nat.pow 2 v)) (Nat.add len 1) hv P1 hP1ne hP1 hP1len hP1last hP1range hseen1 last seen' len' h
            rw [nat_add_eq] at hlen_le
            exact ⟨hlast_lt, by omega, P, hPne, hP, hPlen, hPhd.trans hP1hd, hPlast, hPrange, hseen'⟩

private lemma decodeShortPath_sound {n : ℕ} {adj : Nat → Nat → Bool}
    {G : SimpleGraph V} {φ : Fin n → V}
    (hinj : Function.Injective φ)
    (hadj : ∀ i j : Fin n, adj i.val j.val = true → G.Adj (φ i) (φ j))
    {w first last seen len : ℕ}
    (h : decodeShortPath adj n w = some (first, last, seen, len)) :
    ∃ (hf : first < n) (hl : last < n), 1 ≤ len ∧
      ∃ (P : List V) (hPne : P ≠ []),
        IsSimplePath G P ∧ P.length = len ∧
        P.head hPne = φ ⟨first, hf⟩ ∧ P.getLast hPne = φ ⟨last, hl⟩ ∧
        (∀ x ∈ P, ∃ i : Fin n, φ i = x ∧ seen / 2 ^ i.val % 2 = 1) ∧
        (∀ i : Fin n, seen / 2 ^ i.val % 2 = 1 ↔ φ i ∈ P) := by
  unfold decodeShortPath at h
  cases hw : Nat.beq w 0 with
  | true => rw [hw] at h; cases h
  | false =>
    rw [hw] at h; dsimp only at h
    set f0 := Nat.sub (Nat.mod w 14) 1
    cases hf_lt : Nat.ble (Nat.add f0 1) n with
    | false => rw [hf_lt] at h; cases h
    | true =>
      rw [hf_lt] at h; dsimp only at h
      have hf : f0 < n := by have := Nat.le_of_ble_eq_true hf_lt; rw [nat_add_eq] at this; omega
      cases hloop : checkShortPathLoop adj n f0 (Nat.pow 2 f0) 1 15 (Nat.div w 14) with
      | none => rw [hloop] at h; cases h
      | some res =>
        rw [hloop] at h; dsimp only at h
        rcases res with ⟨l0, s0, len0⟩
        injection h with hEq
        injection hEq with h1 h234
        injection h234 with h2 h34
        injection h34 with h3 h4
        subst h1; subst h2; subst h3; subst h4
        have hseen0 : ∀ i : Fin n, (Nat.pow 2 f0) / 2 ^ i.val % 2 = 1 ↔ φ i ∈ [φ ⟨f0, hf⟩] := by
          intro i
          rw [List.mem_singleton]
          have h0 : (0 + 2 ^ f0) / 2 ^ i.val % 2 = if i.val = f0 then 1 else 0 / 2 ^ i.val % 2 :=
            div_pow2_mod2_add (by simp)
          simp only [Nat.zero_add, Nat.zero_div, Nat.zero_mod] at h0
          change (2 ^ f0) / 2 ^ i.val % 2 = 1 ↔ φ i = φ ⟨f0, hf⟩
          rw [h0]
          by_cases hEq : i.val = f0
          · rw [ite_eq_left hEq]; have hi : i = ⟨f0, hf⟩ := Fin.ext hEq; simp [hi]
          · rw [ite_eq_right hEq]; have hne : φ i ≠ φ ⟨f0, hf⟩ := fun h => hEq (congrArg Fin.val (hinj h)); simp [hne]
        obtain ⟨hl, hlen1, P, hPne, hP, hPlen, hPhd, hPlast, hPrange, hseen'⟩ :=
          checkShortPathLoop_sound hinj hadj 15 (Nat.div w 14) f0 (Nat.pow 2 f0) 1 hf
            [φ ⟨f0, hf⟩] (List.cons_ne_nil _ _) ⟨List.nodup_singleton _, List.isChain_singleton _⟩
            rfl rfl (fun x hx => ⟨⟨f0, hf⟩, (List.mem_singleton.mp hx).symm⟩) hseen0 l0 s0 len0 hloop
        have hmem_inv : ∀ x ∈ P, ∃ i : Fin n, φ i = x ∧ s0 / 2 ^ i.val % 2 = 1 := fun x hx => by
          obtain ⟨i, hi⟩ := hPrange x hx
          exact ⟨i, hi, (hseen' i).mpr (hi ▸ hx)⟩
        exact ⟨hf, hl, hlen1, P, hPne, hP, hPlen, hPhd, hPlast, hmem_inv, hseen'⟩

/-! ### Cycle Closure from Fixed Path(s) and `S`-Ear(s) -/

private lemma dropLast_mem_ne_last {P : List V} (hPne : P ≠ []) (hnd : P.Nodup) {x : V}
    (hx : x ∈ P.dropLast) : x ∈ P ∧ x ≠ P.getLast hPne := by
  have hEq : P.dropLast ++ [P.getLast hPne] = P := List.dropLast_append_getLast hPne
  have hmem : x ∈ P := by rw [← hEq]; exact List.mem_append_left _ hx
  have hne : x ≠ P.getLast hPne := by
    intro h
    rw [← hEq, List.nodup_append] at hnd
    exact hnd.2.2 x hx (P.getLast hPne) List.mem_cons_self h
  exact ⟨hmem, hne⟩

private lemma dropLast_adj_getLast {G : SimpleGraph V} {P : List V} (hPne : P ≠ [])
    (hch : P.IsChain G.Adj) (hdne : P.dropLast ≠ []) :
    G.Adj (P.dropLast.getLast hdne) (P.getLast hPne) := by
  have hEq : P.dropLast ++ [P.getLast hPne] = P := List.dropLast_append_getLast hPne
  rw [← hEq, List.isChain_append] at hch
  exact hch.2.2 (P.dropLast.getLast hdne) (List.getLast?_eq_some_getLast hdne) (P.getLast hPne) (by simp)

private lemma dropLast_head {P : List V} (hPne : P ≠ []) (hdne : P.dropLast ≠ []) :
    P.dropLast.head hdne = P.head hPne := by
  have hEq : P.dropLast ++ [P.getLast hPne] = P := List.dropLast_append_getLast hPne
  have h1 : (P.dropLast ++ [P.getLast hPne]).head (List.append_ne_nil_of_left_ne_nil hdne _) =
      P.dropLast.head hdne := List.head_append_of_ne_nil hdne
  exact h1.symm.trans (short_head_congr hEq _ hPne)

/-- Close one fixed simple path `P` in `VS` from `u` to `v` and one `S`-ear `Q` from `u` to `v`
    of length `r ≥ 1` into a simple cycle of length `(P.length - 1) + r`. -/
private lemma cycle_of_fixed_path_and_ear [DecidableEq V] {G : SimpleGraph V} {B VS : Finset V}
    (hVS : VS ⊆ B) {u v : V} {r : ℕ}
    {P : List V} (hPne : P ≠ []) (hP : IsSimplePath G P) (hPVS : ∀ x ∈ P, x ∈ VS)
    (hPhd : P.head hPne = u) (hPlast : P.getLast hPne = v)
    (hear : HasEarOff G B VS r u v) :
    HasCycleIn G B ((P.length - 1) + r) := by
  obtain ⟨hr, hu, hv, huv, Q, hQne, hQ, hQmem, hQlen, hQhd, hQlast, hQint⟩ := hear
  have hP2 : 2 ≤ P.length := by
    by_contra hlt
    have h1 : P.length = 1 := by have := List.length_pos_iff.mpr hPne; omega
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp h1
    simp only [List.head_cons, List.getLast_singleton] at hPhd hPlast
    exact huv (hPhd.symm.trans hPlast)
  have hPd_ne : P.dropLast ≠ [] := List.length_pos_iff.mp (by rw [List.length_dropLast]; omega)
  let Qr := Q.reverse
  have hQrne : Qr ≠ [] := by simp [Qr, hQne]
  have hQr : IsSimplePath G Qr := short_simplePath_reverse hQ
  have hQrlen : Qr.length = r + 1 := by simp [Qr, hQlen]
  have hQrhd : Qr.head hQrne = v := by simp [Qr, hQlast]
  have hQrlast : Qr.getLast hQrne = u := by simp [Qr, hQhd]
  have hQrd_ne : Qr.dropLast ≠ [] := List.length_pos_iff.mp (by rw [List.length_dropLast]; omega)
  have hPd_path : IsSimplePath G P.dropLast :=
    short_simplePath_prefix (by rw [List.dropLast_append_getLast hPne]; exact hP)
  have hQrd_path : IsSimplePath G Qr.dropLast :=
    short_simplePath_prefix (by rw [List.dropLast_append_getLast hQrne]; exact hQr)
  have hQrd_notVS : ∀ x ∈ Qr.dropLast, x ∈ VS → x = v := by
    intro x hx hxVS
    have ⟨hxQr, hxneU⟩ := dropLast_mem_ne_last hQrne hQr.1 hx
    have hxQ : x ∈ Q := List.mem_reverse.mp hxQr
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hxQ
    by_cases hk0 : k = 0
    · subst hk0
      have : Q[0]'hk = Q.head hQne := (List.head_eq_getElem hQne).symm
      rw [this, hQhd] at hxneU; exact (hxneU hQrlast.symm).elim
    · by_cases hklast : k + 1 < Q.length
      · exact (hQint ⟨k, hk⟩ (by dsimp only; omega) hklast hxVS).elim
      · have : k = Q.length - 1 := by omega
        subst this; rw [← List.getLast_eq_getElem hQne]; exact hQlast
  have hdisj : ∀ x ∈ P.dropLast, x ∉ Qr.dropLast := by
    intro x hx1 hx2
    have ⟨hxP, hxneV⟩ := dropLast_mem_ne_last hPne hP.1 hx1
    have hxv : x = v := hQrd_notVS x hx2 (hPVS x hxP)
    exact hxneV (hxv.trans hPlast.symm)
  let C := P.dropLast ++ Qr.dropLast
  have hC : IsSimplePath G C :=
    short_simplePath_append_adj hPd_path hQrd_path hdisj fun h1 h2 => by
      rw [dropLast_head hQrne h2, hQrhd, ← hPlast]
      exact dropLast_adj_getLast hPne hP.2 h1
  have hCne : C ≠ [] := by simp [C, hPd_ne]
  have hClen : C.length = (P.length - 1) + r := by
    simp only [C, List.length_append, List.length_dropLast, hQrlen]; omega
  have hChd : C.head hCne = u := by
    rw [show C.head hCne = P.dropLast.head hPd_ne from List.head_append_of_ne_nil hPd_ne,
        dropLast_head hPne hPd_ne, hPhd]
  have hCclose : G.Adj (C.getLast hCne) (C.head hCne) := by
    rw [show C.getLast hCne = Qr.dropLast.getLast hQrd_ne from List.getLast_append_of_ne_nil hCne hQrd_ne,
        hChd, ← hQrlast]
    exact dropLast_adj_getLast hQrne hQr.2 hQrd_ne
  have hCmem : ∀ x ∈ C, x ∈ B := fun x hx => by
    rcases List.mem_append.mp hx with h1 | h2
    · exact hVS (hPVS x (dropLast_mem_ne_last hPne hP.1 h1).1)
    · exact hQmem x (List.mem_reverse.mp (dropLast_mem_ne_last hQrne hQr.1 h2).1)
  exact hClen ▸ short_list_to_hasCycleIn hCne hC.1 hCmem hC.2 hCclose

/-- Close two vertex-disjoint fixed simple paths `P1` (`u1 → x`), `P2` (`v1 → y`) in `VS`
    together with two internally disjoint `S`-ears `Q1` (`u1 → v1`, length `r`) and
    `Q2` (`x → y`, length `t`) into a simple cycle of length `(P1.length - 1) + (P2.length - 1) + r + t`. -/
private lemma cycle_of_two_fixed_paths_and_two_ears [DecidableEq V] {G : SimpleGraph V}
    {B VS : Finset V} (hVS : VS ⊆ B) {u1 v1 x y : V} {r t : ℕ}
    {P1 P2 : List V} (hP1ne : P1 ≠ []) (hP2ne : P2 ≠ [])
    (hP1 : IsSimplePath G P1) (hP2 : IsSimplePath G P2)
    (hP1VS : ∀ z ∈ P1, z ∈ VS) (hP2VS : ∀ z ∈ P2, z ∈ VS)
    (hP12disj : ∀ z ∈ P1, z ∉ P2)
    (hP1hd : P1.head hP1ne = u1) (hP1last : P1.getLast hP1ne = x)
    (hP2hd : P2.head hP2ne = v1) (hP2last : P2.getLast hP2ne = y)
    (hears : HasTwoDisjointEarsOff G B VS r t u1 v1 x y) :
    HasCycleIn G B ((P1.length - 1) + (P2.length - 1) + r + t) := by
  obtain ⟨hr, ht, _, _, _, _, _, _, Q1, Q2, hQ1ne, hQ2ne, hQ1, hQ2, hQ1mem, hQ2mem,
    hQ1len, hQ2len, hQ1hd, hQ1last, hQ2hd, hQ2last, hQ1int, hQ2int, hQ12int⟩ := hears
  let P2r := P2.reverse
  let Q1r := Q1.reverse
  have hP2rne : P2r ≠ [] := by simp [P2r, hP2ne]
  have hQ1rne : Q1r ≠ [] := by simp [Q1r, hQ1ne]
  have hP2r : IsSimplePath G P2r := short_simplePath_reverse hP2
  have hQ1r : IsSimplePath G Q1r := short_simplePath_reverse hQ1
  have hP2rhd : P2r.head hP2rne = y := by simp [P2r, hP2last]
  have hP2rlast : P2r.getLast hP2rne = v1 := by simp [P2r, hP2hd]
  have hQ1rhd : Q1r.head hQ1rne = v1 := by simp [Q1r, hQ1last]
  have hQ1rlast : Q1r.getLast hQ1rne = u1 := by simp [Q1r, hQ1hd]
  have hQ2d_ne : Q2.dropLast ≠ [] := List.length_pos_iff.mp (by rw [List.length_dropLast]; omega)
  have hQ1rd_ne : Q1r.dropLast ≠ [] := List.length_pos_iff.mp (by rw [List.length_dropLast]; simp [Q1r, hQ1len]; omega)
  -- Helper: elements of `Q2.dropLast` are either `x` or strictly internal (off `VS`), and similarly for `Q1r.dropLast`.
  have hQ2d_cls : ∀ z ∈ Q2.dropLast, z = x ∨ (z ∉ VS ∧ ∃ k : Fin Q2.length, 0 < k.val ∧ k.val + 1 < Q2.length ∧ Q2[k.val] = z) := by
    intro z hz
    have ⟨hzQ2, hzneY⟩ := dropLast_mem_ne_last hQ2ne hQ2.1 hz
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hzQ2
    by_cases hk0 : k = 0
    · subst hk0; left; rw [← List.head_eq_getElem hQ2ne]; exact hQ2hd
    · by_cases hklast : k + 1 < Q2.length
      · right; exact ⟨hQ2int ⟨k, hk⟩ (by dsimp only; omega) hklast, ⟨k, hk⟩, by dsimp only; omega, hklast, rfl⟩
      · have : k = Q2.length - 1 := by omega
        subst this; rw [← List.getLast_eq_getElem hQ2ne] at hzneY; exact (hzneY rfl).elim
  have hQ1rd_cls : ∀ z ∈ Q1r.dropLast, z = v1 ∨ (z ∉ VS ∧ ∃ k : Fin Q1.length, 0 < k.val ∧ k.val + 1 < Q1.length ∧ Q1[k.val] = z) := by
    intro z hz
    have ⟨hzQ1r, hzneU⟩ := dropLast_mem_ne_last hQ1rne hQ1r.1 hz
    have hzQ1 : z ∈ Q1 := List.mem_reverse.mp hzQ1r
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hzQ1
    by_cases hk0 : k = 0
    · subst hk0; rw [← List.head_eq_getElem hQ1ne] at hzneU
      exact (hzneU (hQ1hd.trans hQ1rlast.symm)).elim
    · by_cases hklast : k + 1 < Q1.length
      · right; exact ⟨hQ1int ⟨k, hk⟩ (by dsimp only; omega) hklast, ⟨k, hk⟩, by dsimp only; omega, hklast, rfl⟩
      · have : k = Q1.length - 1 := by omega
        subst this; left; rw [← List.getLast_eq_getElem hQ1ne]; exact hQ1last
  -- Build four pieces: `A := P1.dropLast`, `B' := Q2.dropLast`, `D := P2r.dropLast`, `E := Q1r.dropLast`!
  let A := P1.dropLast
  let B' := Q2.dropLast
  let D := P2r.dropLast
  let E := Q1r.dropLast
  have hA_path : IsSimplePath G A := short_simplePath_prefix (by rw [List.dropLast_append_getLast hP1ne]; exact hP1)
  have hB'_path : IsSimplePath G B' := short_simplePath_prefix (by rw [List.dropLast_append_getLast hQ2ne]; exact hQ2)
  have hD_path : IsSimplePath G D := short_simplePath_prefix (by rw [List.dropLast_append_getLast hP2rne]; exact hP2r)
  have hE_path : IsSimplePath G E := short_simplePath_prefix (by rw [List.dropLast_append_getLast hQ1rne]; exact hQ1r)
  -- Piece 1: `AB := A ++ B'` (always nonempty since `B' ≠ []`, head `u1`, last `B'.getLast`).
  have hAB_disj : ∀ z ∈ A, z ∉ B' := fun z hzA hzB => by
    have ⟨hzP1, hzneX⟩ := dropLast_mem_ne_last hP1ne hP1.1 hzA
    rcases hQ2d_cls z hzB with rfl | ⟨hzOff, _⟩
    · exact hzneX hP1last.symm
    · exact hzOff (hP1VS z hzP1)
  let AB := A ++ B'
  have hAB : IsSimplePath G AB :=
    short_simplePath_append_adj hA_path hB'_path hAB_disj fun h1 h2 => by
      rw [dropLast_head hQ2ne h2, hQ2hd, ← hP1last]
      exact dropLast_adj_getLast hP1ne hP1.2 h1
  have hAB_ne : AB ≠ [] := List.append_ne_nil_of_right_ne_nil A hQ2d_ne
  have hAB_hd : AB.head hAB_ne = u1 := by
    by_cases hAne : A = []
    · have hP1len1 : P1.length = 1 := by
        have := congrArg List.length hAne; simp [A] at this
        have := List.length_pos_iff.mpr hP1ne; omega
      obtain ⟨w, hw⟩ := List.length_eq_one_iff.mp hP1len1
      have hux : u1 = x := by rw [← hP1hd, ← hP1last]; subst hw; rfl
      have hABeq : AB = B' := by simp [AB, hAne]
      rw [short_head_congr hABeq hAB_ne hQ2d_ne, dropLast_head hQ2ne hQ2d_ne, hQ2hd, ← hux]
    · rw [show AB.head hAB_ne = A.head hAne from List.head_append_of_ne_nil hAne,
          dropLast_head hP1ne hAne, hP1hd]
  have hAB_last : AB.getLast hAB_ne = B'.getLast hQ2d_ne :=
    List.getLast_append_of_ne_nil hAB_ne hQ2d_ne
  -- Piece 2: `DE := D ++ E` (always nonempty since `E ≠ []`, head `y`, last `E.getLast`).
  have hDE_disj : ∀ z ∈ D, z ∉ E := fun z hzD hzE => by
    have ⟨hzP2r, hzneV1⟩ := dropLast_mem_ne_last hP2rne hP2r.1 hzD
    rcases hQ1rd_cls z hzE with rfl | ⟨hzOff, _⟩
    · exact hzneV1 hP2rlast.symm
    · exact hzOff (hP2VS z (List.mem_reverse.mp hzP2r))
  let DE := D ++ E
  have hDE : IsSimplePath G DE :=
    short_simplePath_append_adj hD_path hE_path hDE_disj fun h1 h2 => by
      rw [dropLast_head hQ1rne h2, hQ1rhd, ← hP2rlast]
      exact dropLast_adj_getLast hP2rne hP2r.2 h1
  have hDE_ne : DE ≠ [] := List.append_ne_nil_of_right_ne_nil D hQ1rd_ne
  have hDE_hd : DE.head hDE_ne = y := by
    by_cases hDne : D = []
    · have hP2rlen1 : P2r.length = 1 := by
        have := congrArg List.length hDne; simp [D] at this
        have := List.length_pos_iff.mpr hP2rne; omega
      obtain ⟨w, hw⟩ := List.length_eq_one_iff.mp hP2rlen1
      have hP2eq : P2 = [w] := by
        have h1 : P2r.reverse = [w] := by rw [hw]; rfl
        simpa [P2r] using h1
      have hyv : y = v1 := by rw [← hP2hd, ← hP2last]; subst hP2eq; rfl
      have hDEeq : DE = E := by simp [DE, hDne]
      rw [short_head_congr hDEeq hDE_ne hQ1rd_ne, dropLast_head hQ1rne hQ1rd_ne, hQ1rhd, ← hyv]
    · rw [show DE.head hDE_ne = D.head hDne from List.head_append_of_ne_nil hDne,
          dropLast_head hP2rne hDne, hP2rhd]
  have hDE_last : DE.getLast hDE_ne = E.getLast hQ1rd_ne :=
    List.getLast_append_of_ne_nil hDE_ne hQ1rd_ne
  -- Final cycle `C := AB ++ DE`!
  have hABDE_disj : ∀ z ∈ AB, z ∉ DE := by
    intro z hz1 hz2
    rcases List.mem_append.mp hz1 with hzA | hzB
    · have hzP1 : z ∈ P1 := (dropLast_mem_ne_last hP1ne hP1.1 hzA).1
      rcases List.mem_append.mp hz2 with hzD | hzE
      · exact hP12disj z hzP1 (List.mem_reverse.mp (dropLast_mem_ne_last hP2rne hP2r.1 hzD).1)
      · rcases hQ1rd_cls z hzE with hzEq | ⟨hzOff, _⟩
        · exact hP12disj z hzP1 (hzEq ▸ hP2hd ▸ List.head_mem hP2ne)
        · exact hzOff (hP1VS z hzP1)
    · rcases hQ2d_cls z hzB with hzEq | ⟨hzOff, k2, hk20, hk2lt, hk2eq⟩
      · have hxP1 : x ∈ P1 := hP1last ▸ List.getLast_mem hP1ne
        rw [hzEq] at hz2
        rcases List.mem_append.mp hz2 with hzD | hzE
        · exact hP12disj x hxP1 (List.mem_reverse.mp (dropLast_mem_ne_last hP2rne hP2r.1 hzD).1)
        · rcases hQ1rd_cls x hzE with hxEq | ⟨hxOff, _⟩
          · exact hP12disj x hxP1 (hxEq ▸ hP2hd ▸ List.head_mem hP2ne)
          · exact hxOff (hP1VS x hxP1)
      · rcases List.mem_append.mp hz2 with hzD | hzE
        · exact hzOff (hP2VS z (List.mem_reverse.mp (dropLast_mem_ne_last hP2rne hP2r.1 hzD).1))
        · rcases hQ1rd_cls z hzE with hzEq | ⟨_, k1, hk10, hk1lt, hk1eq⟩
          · exact hzOff (hP2VS z (hzEq ▸ hP2hd ▸ List.head_mem hP2ne))
          · exact hQ12int k1 hk10 hk1lt k2 hk20 hk2lt (hk1eq.trans hk2eq.symm)
  let C := AB ++ DE
  have hC : IsSimplePath G C :=
    short_simplePath_append_adj hAB hDE hABDE_disj fun _ _ => by
      rw [hAB_last, hDE_hd, ← hQ2last]
      exact dropLast_adj_getLast hQ2ne hQ2.2 hQ2d_ne
  have hCne : C ≠ [] := by simp [C, hAB_ne]
  have hClen : C.length = (P1.length - 1) + (P2.length - 1) + r + t := by
    simp only [C, AB, DE, A, B', D, E, P2r, Q1r, List.length_append, List.length_dropLast,
      List.length_reverse, hQ1len, hQ2len]
    omega
  have hChd : C.head hCne = u1 := by
    rw [show C.head hCne = AB.head hAB_ne from List.head_append_of_ne_nil hAB_ne, hAB_hd]
  have hCclose : G.Adj (C.getLast hCne) (C.head hCne) := by
    rw [show C.getLast hCne = DE.getLast hDE_ne from List.getLast_append_of_ne_nil hCne hDE_ne,
        hDE_last, hChd, ← hQ1rlast]
    exact dropLast_adj_getLast hQ1rne hQ1r.2 hQ1rd_ne
  have hCmem : ∀ z ∈ C, z ∈ B := fun z hz => by
    rcases List.mem_append.mp hz with h1 | h2
    · rcases List.mem_append.mp h1 with hA | hB'
      · exact hVS (hP1VS z (dropLast_mem_ne_last hP1ne hP1.1 hA).1)
      · exact hQ2mem z (dropLast_mem_ne_last hQ2ne hQ2.1 hB').1
    · rcases List.mem_append.mp h2 with hD | hE
      · exact hVS (hP2VS z (List.mem_reverse.mp (dropLast_mem_ne_last hP2rne hP2r.1 hD).1))
      · exact hQ1mem z (List.mem_reverse.mp (dropLast_mem_ne_last hQ1rne hQ1r.1 hE).1)
  exact hClen ▸ short_list_to_hasCycleIn hCne hC.1 hCmem hC.2 hCclose

private lemma checkTwoShortPaths_sound [DecidableEq V] {n c : ℕ} {adj : Nat → Nat → Bool}
    {G : SimpleGraph V} {B : Finset V} {φ : Fin n → V}
    (hinj : Function.Injective φ) (hmem : ∀ i, φ i ∈ B)
    (hadj : ∀ i j : Fin n, adj i.val j.val = true → G.Adj (φ i) (φ j))
    (hnoLong : ∀ L, c < L → ¬ HasCycleIn G B L)
    {a b u v : Fin n} {r t w1 w2 : ℕ}
    (hchk : checkTwoShortPaths adj n c a.val b.val u.val v.val r t w1 w2 = true) :
    ¬ HasTwoDisjointEarsOff G B (univ.image φ) r t (φ a) (φ b) (φ u) (φ v) := by
  intro hears
  unfold checkTwoShortPaths at hchk
  cases hd1 : decodeShortPath adj n w1 with
  | none => rw [hd1] at hchk; cases hchk
  | some r1 =>
    rw [hd1] at hchk; dsimp only at hchk; rcases r1 with ⟨f1, l1, s1, len1⟩
    cases hd2 : decodeShortPath adj n w2 with
    | none => rw [hd2] at hchk; cases hchk
    | some r2 =>
      rw [hd2] at hchk; dsimp only at hchk; rcases r2 with ⟨f2, l2, s2, len2⟩
      cases hland : Nat.beq (Nat.land s1 s2) 0 with
      | false => rw [hland] at hchk; cases hchk
      | true =>
        rw [hland] at hchk; dsimp only at hchk
        have hland0 : Nat.land s1 s2 = 0 := Nat.eq_of_beq_eq_true hland
        obtain ⟨hf1, hl1, hlen1, P1, hP1ne, hP1, hP1len, hP1hd, hP1last, hP1inv, _⟩ :=
          decodeShortPath_sound hinj hadj hd1
        obtain ⟨hf2, hl2, hlen2, P2, hP2ne, hP2, hP2len, hP2hd, hP2last, hP2inv, _⟩ :=
          decodeShortPath_sound hinj hadj hd2
        have hVS_sub : univ.image φ ⊆ B := fun z hz => by
          obtain ⟨i, _, rfl⟩ := mem_image.mp hz; exact hmem i
        have hP1VS : ∀ z ∈ P1, z ∈ univ.image φ := fun z hz => by
          obtain ⟨i, rfl, _⟩ := hP1inv z hz; exact mem_image.mpr ⟨i, mem_univ _, rfl⟩
        have hP2VS : ∀ z ∈ P2, z ∈ univ.image φ := fun z hz => by
          obtain ⟨i, rfl, _⟩ := hP2inv z hz; exact mem_image.mpr ⟨i, mem_univ _, rfl⟩
        have hP12disj : ∀ z ∈ P1, z ∉ P2 := fun z hz1 hz2 => by
          obtain ⟨i1, hi1, hb1⟩ := hP1inv z hz1
          obtain ⟨i2, hi2, hb2⟩ := hP2inv z hz2
          have hiEq : i1 = i2 := hinj (hi1.trans hi2.symm)
          subst hiEq
          exact land_eq_zero_disjoint hland0 hb1 hb2
        -- Split `matchEnds` and `c + 1 ≤ (len1 - 1) + (len2 - 1) + r + t`!
        cases hme : ((Nat.beq f1 a.val && Nat.beq f2 b.val && sEqPair u.val v.val l1 l2) ||
                     (Nat.beq f1 b.val && Nat.beq f2 a.val && sEqPair u.val v.val l1 l2)) with
        | false => rw [hme] at hchk; cases hchk
        | true =>
          rw [hme] at hchk
          have hgt : c < (len1 - 1) + (len2 - 1) + r + t := by
            have := Nat.le_of_ble_eq_true hchk
            simp only [nat_add_eq, nat_sub_eq] at this; omega
          have hpair_eq : ∀ {x y : Fin n}, sEqPair u.val v.val x.val y.val = true →
              (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
            intro x y h
            unfold sEqPair at h
            cases hx1 : Nat.beq x.val u.val with
            | true =>
              rw [hx1] at h
              exact Or.inl ⟨Fin.ext (Nat.eq_of_beq_eq_true hx1), Fin.ext (Nat.eq_of_beq_eq_true h)⟩
            | false =>
              rw [hx1] at h
              cases hx2 : Nat.beq x.val v.val with
              | false => rw [hx2] at h; cases h
              | true =>
                rw [hx2] at h
                exact Or.inr ⟨Fin.ext (Nat.eq_of_beq_eq_true hx2), Fin.ext (Nat.eq_of_beq_eq_true h)⟩
          have hears_sym2 : HasTwoDisjointEarsOff G B (univ.image φ) r t (φ a) (φ b) (φ v) (φ u) := by
            obtain ⟨hr, ht, ha, hb, hab, hu, hv, huv, Q1, Q2, h1, h2, hQ1, hQ2, hQ1m, hQ2m, hQ1l, hQ2l,
              hQ1h, hQ1la, hQ2h, hQ2la, hQ1i, hQ2i, hQ12i⟩ := hears
            refine ⟨hr, ht, ha, hb, hab, hv, hu, huv.symm, Q1, Q2.reverse, h1, by simp [h2], hQ1,
              short_simplePath_reverse hQ2, hQ1m, fun z hz => hQ2m z (List.mem_reverse.mp hz),
              hQ1l, by simpa using hQ2l, hQ1h, hQ1la, by simp [hQ2la], by simp [hQ2h], hQ1i, ?_, ?_⟩
            · intro k hk0 hklt; have hlen : Q2.reverse.length = Q2.length := List.length_reverse
              rw [List.getElem_reverse]; exact hQ2i ⟨Q2.length - 1 - k.val, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
            · intro k1 hk10 hk1lt k2 hk20 hk2lt; have hlen : Q2.reverse.length = Q2.length := List.length_reverse
              rw [List.getElem_reverse]; exact hQ12i k1 hk10 hk1lt ⟨Q2.length - 1 - k2.val, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
          have hears_sym1 : HasTwoDisjointEarsOff G B (univ.image φ) r t (φ b) (φ a) (φ u) (φ v) := by
            obtain ⟨hr, ht, ha, hb, hab, hu, hv, huv, Q1, Q2, h1, h2, hQ1, hQ2, hQ1m, hQ2m, hQ1l, hQ2l,
              hQ1h, hQ1la, hQ2h, hQ2la, hQ1i, hQ2i, hQ12i⟩ := hears
            refine ⟨hr, ht, hb, ha, hab.symm, hu, hv, huv, Q1.reverse, Q2, by simp [h1], h2,
              short_simplePath_reverse hQ1, hQ2, fun z hz => hQ1m z (List.mem_reverse.mp hz), hQ2m,
              by simpa using hQ1l, hQ2l, by simp [hQ1la], by simp [hQ1h], hQ2h, hQ2la, ?_, hQ2i, ?_⟩
            · intro k hk0 hklt; have hlen : Q1.reverse.length = Q1.length := List.length_reverse
              rw [List.getElem_reverse]; exact hQ1i ⟨Q1.length - 1 - k.val, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
            · intro k1 hk10 hk1lt k2 hk20 hk2lt; have hlen : Q1.reverse.length = Q1.length := List.length_reverse
              rw [List.getElem_reverse]; exact hQ12i ⟨Q1.length - 1 - k1.val, by omega⟩ (by dsimp only; omega) (by dsimp only; omega) k2 hk20 hk2lt
          have hears_sym12 : HasTwoDisjointEarsOff G B (univ.image φ) r t (φ b) (φ a) (φ v) (φ u) := by
            obtain ⟨hr, ht, ha, hb, hab, hu, hv, huv, Q1, Q2, h1, h2, hQ1, hQ2, hQ1m, hQ2m, hQ1l, hQ2l,
              hQ1h, hQ1la, hQ2h, hQ2la, hQ1i, hQ2i, hQ12i⟩ := hears_sym1
            refine ⟨hr, ht, ha, hb, hab, hv, hu, huv.symm, Q1, Q2.reverse, h1, by simp [h2], hQ1,
              short_simplePath_reverse hQ2, hQ1m, fun z hz => hQ2m z (List.mem_reverse.mp hz),
              hQ1l, by simpa using hQ2l, hQ1h, hQ1la, by simp [hQ2la], by simp [hQ2h], hQ1i, ?_, ?_⟩
            · intro k hk0 hklt; have hlen : Q2.reverse.length = Q2.length := List.length_reverse
              rw [List.getElem_reverse]; exact hQ2i ⟨Q2.length - 1 - k.val, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
            · intro k1 hk10 hk1lt k2 hk20 hk2lt; have hlen : Q2.reverse.length = Q2.length := List.length_reverse
              rw [List.getElem_reverse]; exact hQ12i k1 hk10 hk1lt ⟨Q2.length - 1 - k2.val, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
          rcases Bool.or_eq_true_iff.mp hme with hdir1 | hdir2
          · obtain ⟨⟨hf1a, hf2b⟩, hll⟩ := by
              simp only [Bool.and_eq_true] at hdir1; exact hdir1
            have hf1' : (⟨f1, hf1⟩ : Fin n) = a := Fin.ext (Nat.eq_of_beq_eq_true hf1a)
            have hf2' : (⟨f2, hf2⟩ : Fin n) = b := Fin.ext (Nat.eq_of_beq_eq_true hf2b)
            rcases hpair_eq (x := ⟨l1, hl1⟩) (y := ⟨l2, hl2⟩) hll with ⟨hl1u, hl2v⟩ | ⟨hl1v, hl2u⟩
            · have hcyc := cycle_of_two_fixed_paths_and_two_ears hVS_sub hP1ne hP2ne hP1 hP2 hP1VS hP2VS hP12disj
                (by rw [hP1hd, hf1']) (by rw [hP1last, hl1u]) (by rw [hP2hd, hf2']) (by rw [hP2last, hl2v]) hears
              rw [hP1len, hP2len] at hcyc; exact hnoLong _ hgt hcyc
            · have hcyc := cycle_of_two_fixed_paths_and_two_ears hVS_sub hP1ne hP2ne hP1 hP2 hP1VS hP2VS hP12disj
                (by rw [hP1hd, hf1']) (by rw [hP1last, hl1v]) (by rw [hP2hd, hf2']) (by rw [hP2last, hl2u]) hears_sym2
              rw [hP1len, hP2len] at hcyc; exact hnoLong _ hgt hcyc
          · obtain ⟨⟨hf1b, hf2a⟩, hll⟩ := by
              simp only [Bool.and_eq_true] at hdir2; exact hdir2
            have hf1' : (⟨f1, hf1⟩ : Fin n) = b := Fin.ext (Nat.eq_of_beq_eq_true hf1b)
            have hf2' : (⟨f2, hf2⟩ : Fin n) = a := Fin.ext (Nat.eq_of_beq_eq_true hf2a)
            rcases hpair_eq (x := ⟨l1, hl1⟩) (y := ⟨l2, hl2⟩) hll with ⟨hl1u, hl2v⟩ | ⟨hl1v, hl2u⟩
            · have hcyc := cycle_of_two_fixed_paths_and_two_ears hVS_sub hP1ne hP2ne hP1 hP2 hP1VS hP2VS hP12disj
                (by rw [hP1hd, hf1']) (by rw [hP1last, hl1u]) (by rw [hP2hd, hf2']) (by rw [hP2last, hl2v]) hears_sym1
              rw [hP1len, hP2len] at hcyc; exact hnoLong _ hgt hcyc
            · have hcyc := cycle_of_two_fixed_paths_and_two_ears hVS_sub hP1ne hP2ne hP1 hP2 hP1VS hP2VS hP12disj
                (by rw [hP1hd, hf1']) (by rw [hP1last, hl1v]) (by rw [hP2hd, hf2']) (by rw [hP2last, hl2u]) hears_sym12
              rw [hP1len, hP2len] at hcyc; exact hnoLong _ hgt hcyc

/-! ### `ShortCliqueCert` Soundness -/

private lemma sBitPos_inj {c1 c2 : ℕ} (h1 : sValidKey c1 = true) (h2 : sValidKey c2 = true)
    (hEq : sBitPos c1 = sBitPos c2) : c1 = c2 := by
  unfold sValidKey at h1 h2
  unfold sBitPos at hEq
  simp only [nat_add_eq, nat_sub_eq, nat_mul_eq, nat_div_eq, nat_mod_eq] at h1 h2 hEq
  have hlt1 : c1 / 14 < c1 % 14 := by have := Nat.le_of_ble_eq_true h1; omega
  have hlt2 : c2 / 14 < c2 % 14 := by have := Nat.le_of_ble_eq_true h2; omega
  set i1 := c1 / 14; set j1 := c1 % 14
  set i2 := c2 / 14; set j2 := c2 % 14
  have hj : j1 = j2 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : j1 * (j1 - 1) / 2 + i1 < j2 * (j2 - 1) / 2 := by
        have hstep : j1 * (j1 - 1) + 2 * j1 ≤ j2 * (j2 - 1) := by
          have h1' : 1 ≤ j1 := by omega
          have h2' : 1 ≤ j2 := by omega
          zify [h1', h2'] at hlt ⊢
          nlinarith
        omega
      dsimp only [i1, j1, i2, j2] at *
      omega
    · have : j2 * (j2 - 1) / 2 + i2 < j1 * (j1 - 1) / 2 := by
        have hstep : j2 * (j2 - 1) + 2 * j2 ≤ j1 * (j1 - 1) := by
          have h1' : 1 ≤ j1 := by omega
          have h2' : 1 ≤ j2 := by omega
          zify [h1', h2'] at hgt ⊢
          nlinarith
        omega
      dsimp only [i1, j1, i2, j2] at *
      omega
  have hi : i1 = i2 := by
    dsimp only [i1, j1, i2, j2] at *
    rw [hj] at hEq; omega
  have hc1 := Nat.div_add_mod c1 14
  have hc2 := Nat.div_add_mod c2 14
  omega

private lemma sAddClassMask_sound {mask mask' : ℕ} {cls : List ℕ}
    (h : sAddClassMask mask cls = some mask') :
    (∀ x ∈ cls, sValidKey x = true) ∧
    ∀ k : ℕ, sValidKey k = true → sHasBit mask' k = true → sHasBit mask k = true ∨ k ∈ cls := by
  induction cls generalizing mask mask' with
  | nil =>
    injection h with hEq; subst hEq
    exact ⟨fun _ hx => (List.not_mem_nil hx).elim, fun _ _ hb => Or.inl hb⟩
  | cons x xs ih =>
    unfold sAddClassMask at h
    cases hv : sValidKey x with
    | false => rw [hv] at h; cases h
    | true =>
      rw [hv] at h; dsimp only at h
      cases hbit : Nat.beq (Nat.mod (Nat.div mask (Nat.pow 2 (sBitPos x))) 2) 0 with
      | true =>
        rw [hbit] at h; dsimp only at h
        have h0 : mask / 2 ^ sBitPos x % 2 = 0 := Nat.eq_of_beq_eq_true hbit
        obtain ⟨hval, hcov⟩ := ih h
        refine ⟨fun y hy => by rcases List.mem_cons.mp hy with rfl | hy'; exact hv; exact hval y hy', ?_⟩
        intro k hk hbk
        rcases hcov k hk hbk with hmask1 | hxs
        · unfold sHasBit at hmask1
          have h1 : (mask + 2 ^ sBitPos x) / 2 ^ sBitPos k % 2 = 1 := Nat.eq_of_beq_eq_true hmask1
          rw [div_pow2_mod2_add h0] at h1
          by_cases hpos : sBitPos k = sBitPos x
          · exact Or.inr (by rw [sBitPos_inj hk hv hpos]; exact List.mem_cons_self)
          · rw [ite_eq_right hpos] at h1
            left; unfold sHasBit; exact nat_beq_true_of_eq h1
        · exact Or.inr (List.mem_cons_of_mem x hxs)
      | false =>
        rw [hbit] at h; dsimp only at h
        obtain ⟨hval, hcov⟩ := ih h
        exact ⟨fun y hy => by rcases List.mem_cons.mp hy with rfl | hy'; exact hv; exact hval y hy',
          fun k hk hbk => (hcov k hk hbk).imp_right (List.mem_cons_of_mem x)⟩

private lemma sAllIncompatPair_sound {incompat : Nat → Nat → Bool}
    (hsym : ∀ a b, incompat a b = true → incompat b a = true)
    {cls : List ℕ} (h : sAllIncompatPair incompat cls = true)
    {D : Finset ℕ} (hD : ∀ x ∈ D, ∀ y ∈ D, incompat x y = false) :
    (D.filter (· ∈ cls)).card ≤ 1 := by
  have hpair : ∀ x ∈ cls, ∀ y ∈ cls, x ≠ y → incompat x y = true := by
    clear D hD
    induction cls with
    | nil => intro _ hx; exact (List.not_mem_nil hx).elim
    | cons a as ih =>
      unfold sAllIncompatPair at h
      cases h1 : sAllIncompatWith incompat a as with
      | false => rw [h1] at h; cases h
      | true =>
        rw [h1] at h
        have ha_all : ∀ y ∈ as, incompat a y = true := by
          clear h ih
          induction as with
          | nil => intro _ hy; exact (List.not_mem_nil hy).elim
          | cons b bs ihb =>
            unfold sAllIncompatWith at h1
            cases hab : incompat a b with
            | false => rw [hab] at h1; cases h1
            | true =>
              rw [hab] at h1
              intro y hy; rcases List.mem_cons.mp hy with rfl | hy'
              · exact hab
              · exact ihb h1 y hy'
        intro x hx y hy hxy
        rcases List.mem_cons.mp hx with rfl | hx'
        · rcases List.mem_cons.mp hy with rfl | hy'
          · exact (hxy rfl).elim
          · exact ha_all y hy'
        · rcases List.mem_cons.mp hy with rfl | hy'
          · exact hsym _ _ (ha_all x hx')
          · exact ih h x hx' y hy' hxy
  rw [Finset.card_le_one]
  intro x hx y hy
  by_contra hne
  have h1 := hpair x (mem_filter.mp hx).2 y (mem_filter.mp hy).2 hne
  have h2 := hD x (mem_filter.mp hx).1 y (mem_filter.mp hy).1
  rw [h1] at h2; cases h2

private lemma sClassesCheckMask_sound {incompat : Nat → Nat → Bool}
    (hsym : ∀ a b, incompat a b = true → incompat b a = true) :
    ∀ (classes : List (List ℕ)) (mask mask' rem : ℕ),
      sClassesCheckMask incompat mask rem classes = some mask' →
      ∀ (D : Finset ℕ), (∀ x ∈ D, sValidKey x = true) →
        (∀ x ∈ D, ∀ y ∈ D, incompat x y = false) →
        (D.filter fun x => sHasBit mask' x = true).card ≤
          (D.filter fun x => sHasBit mask x = true).card + rem := by
  intro classes
  induction classes with
  | nil =>
    intro mask mask' rem h D _ _
    unfold sClassesCheckMask at h
    injection h with hEq; subst hEq; omega
  | cons c cs ih =>
    intro mask mask' rem h D hDval hDinc
    unfold sClassesCheckMask at h
    cases rem with
    | zero => cases h
    | succ rem' =>
      cases hp : sAllIncompatPair incompat c with
      | false => rw [hp] at h; cases h
      | true =>
        rw [hp] at h
        cases ha : sAddClassMask mask c with
        | none => rw [ha] at h; cases h
        | some mask1 =>
          rw [ha] at h
          have hih := ih mask1 mask' rem' h D hDval hDinc
          obtain ⟨_, hcov⟩ := sAddClassMask_sound ha
          have hsub : D.filter (fun x => sHasBit mask1 x = true) ⊆
              (D.filter fun x => sHasBit mask x = true) ∪ (D.filter (· ∈ c)) := by
            intro x hx
            obtain ⟨hxD, hbx⟩ := mem_filter.mp hx
            rcases hcov x (hDval x hxD) hbx with h0 | hc
            · exact mem_union_left _ (mem_filter.mpr ⟨hxD, h0⟩)
            · exact mem_union_right _ (mem_filter.mpr ⟨hxD, hc⟩)
          have hle1 : (D.filter fun x => sHasBit mask1 x = true).card ≤
              (D.filter fun x => sHasBit mask x = true).card + (D.filter (· ∈ c)).card :=
            (card_le_card hsub).trans (card_union_le _ _)
          have hle_c := sAllIncompatPair_sound hsym hp hDinc
          omega

private lemma sAllInMask_sound {mask : ℕ} {U : List ℕ} (h : sAllInMask mask U = true)
    {x : ℕ} (hx : x ∈ U) : sHasBit mask x = true := by
  induction U with
  | nil => exact (List.not_mem_nil hx).elim
  | cons u us ih =>
    unfold sAllInMask at h
    cases hb : sHasBit mask u with
    | false => rw [hb] at h; cases h
    | true =>
      rw [hb] at h
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hb
      · exact ih h hx'

private lemma mem_sFilterWith {incompat : Nat → Nat → Bool} {v x : ℕ} {U : List ℕ}
    (hx : x ∈ U) (hne : x ≠ v) (hinc : incompat v x = false) :
    x ∈ sFilterWith incompat v U := by
  induction U with
  | nil => exact (List.not_mem_nil hx).elim
  | cons u us ih =>
    unfold sFilterWith
    rcases List.mem_cons.mp hx with rfl | hx'
    · have h1 : Nat.beq x v = false := nat_beq_false_of_ne hne
      rw [h1, hinc]; exact List.mem_cons_self
    · cases Nat.beq u v <;> [ (cases incompat v u <;> [exact List.mem_cons_of_mem u (ih hx'); exact ih hx']); exact ih hx' ]

private lemma mem_sFilterWithout {v x : ℕ} {U : List ℕ} (hx : x ∈ U) (hne : x ≠ v) :
    x ∈ sFilterWithout v U := by
  induction U with
  | nil => exact (List.not_mem_nil hx).elim
  | cons u us ih =>
    unfold sFilterWithout
    rcases List.mem_cons.mp hx with rfl | hx'
    · rw [nat_beq_false_of_ne hne]; exact List.mem_cons_self
    · cases Nat.beq u v <;> [exact List.mem_cons_of_mem u (ih hx'); exact ih hx']

private lemma checkShortCert_sound {incompat : Nat → Nat → Bool}
    (hsym : ∀ a b, incompat a b = true → incompat b a = true) :
    ∀ (cert : ShortCliqueCert) (U : List ℕ) (k : ℕ),
      checkShortCert incompat U k cert = true →
      ∀ (D : Finset ℕ), (∀ x ∈ D, x ∈ U) → (∀ x ∈ D, sValidKey x = true) →
        (∀ x ∈ D, ∀ y ∈ D, incompat x y = false) → D.card ≤ k := by
  intro cert
  induction cert with
  | color classes =>
    intro U k h D hDU hDval hDinc
    unfold checkShortCert at h
    cases hc : sClassesCheckMask incompat 0 k classes with
    | none => rw [hc] at h; cases h
    | some mask =>
      rw [hc] at h
      have hbound := sClassesCheckMask_sound hsym classes 0 mask k hc D hDval hDinc
      have h0 : (D.filter fun x => sHasBit 0 x = true).card = 0 := by
        rw [card_eq_zero, filter_eq_empty_iff]
        intro x _; unfold sHasBit; simp [nat_div_eq, nat_mod_eq, Nat.beq]
      have hall : D.filter (fun x => sHasBit mask x = true) = D :=
        filter_true_of_mem fun x hx => sAllInMask_sound h (hDU x hx)
      rw [h0, hall] at hbound; omega
  | branch v withV withoutV ih1 ih2 =>
    intro U k h D hDU hDval hDinc
    cases k with
    | zero => unfold checkShortCert at h; cases h
    | succ k' =>
      unfold checkShortCert at h; dsimp only at h
      cases h1 : checkShortCert incompat (sFilterWith incompat v U) k' withV with
      | false => rw [h1] at h; cases h
      | true =>
        rw [h1] at h; dsimp only at h
        by_cases hv : v ∈ D
        · have hsub := ih1 (sFilterWith incompat v U) k' h1 (D.erase v)
            (fun x hx => mem_sFilterWith (hDU x (mem_erase.mp hx).2) (mem_erase.mp hx).1 (hDinc v hv x (mem_erase.mp hx).2))
            (fun x hx => hDval x (mem_erase.mp hx).2)
            (fun x hx y hy => hDinc x (mem_erase.mp hx).2 y (mem_erase.mp hy).2)
          rw [card_erase_of_mem hv] at hsub; omega
        · exact ih2 (sFilterWithout v U) (k' + 1) h D
            (fun x hx => mem_sFilterWithout (hDU x hx) (fun hEq => hv (hEq ▸ hx)))
            hDval hDinc

/-! ### Lookup & Table-Membership Helpers -/

private lemma checkAllLWitsInner_mem {adj : Nat → Nat → Bool} {n c : ℕ} {Lfn : Nat → Nat → Nat}
    {wits : List (Nat × Nat × Nat)} {i : ℕ} :
    ∀ {m : ℕ}, checkAllLWitsInner adj n c Lfn wits i m = true →
      ∀ j, i < j → j < m → ∃ w, checkShortPathLen adj n i j (c + 1 - Lfn i j) w = true
  | 0, _, _, _, hjm => by omega
  | j + 1, h, j', hij', hj'lt => by
    unfold checkAllLWitsInner at h
    cases hle : Nat.ble (Nat.add i 1) j with
    | false =>
      have : j < i + 1 := by
        by_contra hc; push Not at hc
        rw [Nat.ble_eq_true_of_le hc] at hle; cases hle
      omega
    | true =>
      rw [hle] at h; dsimp only at h
      cases hlu : lookupShortLWit i j wits with
      | none => rw [hlu] at h; cases h
      | some w =>
        rw [hlu] at h; dsimp only at h
        cases hchk : checkShortPathLen adj n i j (Nat.sub (Nat.add c 1) (Lfn i j)) w with
        | false => rw [hchk] at h; cases h
        | true =>
          rw [hchk] at h; dsimp only at h
          by_cases hEq : j' = j
          · subst hEq; exact ⟨w, hchk⟩
          · exact checkAllLWitsInner_mem h j' hij' (by omega)

private lemma checkAllLWits_mem {adj : Nat → Nat → Bool} {n c : ℕ} {Lfn : Nat → Nat → Nat}
    {wits : List (Nat × Nat × Nat)} :
    ∀ {m : ℕ}, checkAllLWits adj n c Lfn wits m = true →
      ∀ i j, i < j → j < n → i < m → ∃ w, checkShortPathLen adj n i j (c + 1 - Lfn i j) w = true
  | 0, _, _, _, _, _, him => by omega
  | i + 1, h, i', j', hij', hj'n, hi'lt => by
    unfold checkAllLWits at h
    cases h1 : checkAllLWitsInner adj n c Lfn wits i n with
    | false => rw [h1] at h; cases h
    | true =>
      rw [h1] at h
      by_cases hEq : i' = i
      · subst hEq; exact checkAllLWitsInner_mem h1 j' hij' hj'n
      · exact checkAllLWits_mem h i' j' hij' hj'n (by omega)

private lemma sHasKey_mem {target : ℕ} {row : List (Nat × Nat × Nat)} (h : sHasKey target row = true) :
    ∃ w1 w2, (target, w1, w2) ∈ row := by
  induction row with
  | nil => cases h
  | cons hd tl ih =>
    rcases hd with ⟨k, w1, w2⟩
    unfold sHasKey at h
    cases hk : Nat.beq k target with
    | true => rw [Nat.eq_of_beq_eq_true hk]; exact ⟨w1, w2, List.mem_cons_self⟩
    | false => rw [hk] at h; obtain ⟨a, b, hm⟩ := ih h; exact ⟨a, b, List.mem_cons_of_mem _ hm⟩

private lemma sLookupBucket_mem {a b : ℕ} {tbl : List (Nat × List (Nat × Nat × Nat))}
    (h : sLookupBucket a b tbl = true) :
    ∃ row w1 w2, (a, row) ∈ tbl ∧ (b, w1, w2) ∈ row := by
  induction tbl with
  | nil => cases h
  | cons hd tl ih =>
    rcases hd with ⟨k, row⟩
    unfold sLookupBucket at h
    cases hk : Nat.beq k a with
    | true =>
      rw [hk] at h; obtain ⟨w1, w2, hm⟩ := sHasKey_mem h
      rw [Nat.eq_of_beq_eq_true hk]; exact ⟨row, w1, w2, List.mem_cons_self, hm⟩
    | false =>
      rw [hk] at h; obtain ⟨r, w1, w2, h1, h2⟩ := ih h
      exact ⟨r, w1, w2, List.mem_cons_of_mem _ h1, h2⟩

private lemma checkShortBad2_mem {adj : Nat → Nat → Bool} {n c : ℕ}
    {tbl : List (Nat × List (Nat × Nat × Nat))} (h : checkShortBad2 adj n c tbl = true)
    {c1 c2 w1 w2 : ℕ} {row : List (Nat × Nat × Nat)}
    (h1 : (c1, row) ∈ tbl) (h2 : (c2, w1, w2) ∈ row) :
    checkTwoShortPaths adj n c (c1 / 14) (c1 % 14) (c2 / 14) (c2 % 14) 1 1 w1 w2 = true := by
  induction tbl with
  | nil => exact (List.not_mem_nil h1).elim
  | cons hd tl ih =>
    rcases hd with ⟨k, r⟩
    unfold checkShortBad2 at h
    cases hr : checkShortBad2Row adj n c k r with
    | false => rw [hr] at h; cases h
    | true =>
      rw [hr] at h
      rcases List.mem_cons.mp h1 with hEq | htl
      · injection hEq with hk hreq; subst hk; subst hreq
        clear h ih h1
        induction row with
        | nil => exact (List.not_mem_nil h2).elim
        | cons e es ihe =>
          rcases e with ⟨k2, x1, x2⟩
          unfold checkShortBad2Row at hr; simp only [nat_div_eq, nat_mod_eq] at hr
          cases he : checkTwoShortPaths adj n c (c1 / 14) (c1 % 14) (k2 / 14) (k2 % 14) 1 1 x1 x2 with
          | false => rw [he] at hr; cases hr
          | true =>
            rw [he] at hr; dsimp only at hr
            rcases List.mem_cons.mp h2 with hEq2 | hes
            · injection hEq2 with h1' h23; injection h23 with h2' h3'
              subst h1'; subst h2'; subst h3'; exact he
            · exact ihe hes hr
      · exact ih h htl

private lemma sInBuckets_symm {tbl : List (Nat × List (Nat × Nat × Nat))} {x y : ℕ}
    (h : sInBuckets tbl x y = true) : sInBuckets tbl y x = true := by
  unfold sInBuckets at h ⊢
  cases h1 : Nat.ble (Nat.add x 1) y with
  | true =>
    rw [h1] at h; dsimp only at h
    have hlt : x < y := by have := Nat.le_of_ble_eq_true h1; rw [nat_add_eq] at this; omega
    have h2 : Nat.ble (Nat.add y 1) x = false := by
      cases hc : Nat.ble (Nat.add y 1) x with
      | false => rfl
      | true => have := Nat.le_of_ble_eq_true hc; rw [nat_add_eq] at this; omega
    rw [h2]; exact h
  | false =>
    rw [h1] at h; dsimp only at h
    cases h2 : Nat.ble (Nat.add y 1) x with
    | false => rw [h2] at h; cases h
    | true => rw [h2] at h; dsimp only at h; exact h

private lemma mem_buildShortCandInner {n : ℕ} {keep : Nat → Nat → Bool} {i : ℕ} :
    ∀ {m : ℕ} {tail : List ℕ} {j : ℕ}, i < j → j < m → keep i j = true →
      i * 14 + j ∈ buildShortCandInner n keep i m tail
  | 0, _, _, _, hjm, _ => by omega
  | m + 1, tail, j, hij, hjm, hk => by
    unfold buildShortCandInner
    cases hle : Nat.ble (Nat.add i 1) m with
    | false =>
      have : m < i + 1 := by
        by_contra hc; push Not at hc
        rw [Nat.ble_eq_true_of_le hc] at hle; cases hle
      omega
    | true =>
      by_cases hEq : j = m
      · subst hEq; rw [hk]; exact List.mem_cons_self
      · cases keep i m
        · exact mem_buildShortCandInner hij (by omega) hk
        · exact List.mem_cons_of_mem _ (mem_buildShortCandInner hij (by omega) hk)

private lemma mem_buildShortCandInner_tail {n : ℕ} {keep : Nat → Nat → Bool} {i : ℕ} :
    ∀ {m : ℕ} {tail : List ℕ} {x : ℕ}, x ∈ tail → x ∈ buildShortCandInner n keep i m tail
  | 0, _, _, hx => hx
  | m + 1, tail, x, hx => by
    unfold buildShortCandInner
    cases Nat.ble (Nat.add i 1) m
    · exact hx
    · cases keep i m
      · exact mem_buildShortCandInner_tail hx
      · exact List.mem_cons_of_mem _ (mem_buildShortCandInner_tail hx)

private lemma mem_buildShortCand {n : ℕ} {keep : Nat → Nat → Bool} :
    ∀ {m : ℕ} {i j : ℕ}, i < j → j < n → i < m → keep i j = true →
      i * 14 + j ∈ buildShortCand n keep m
  | 0, _, _, _, _, him, _ => by omega
  | m + 1, i, j, hij, hjn, him, hk => by
    unfold buildShortCand
    by_cases hEq : i = m
    · subst hEq; exact mem_buildShortCandInner hij hjn hk
    · exact mem_buildShortCandInner_tail (mem_buildShortCand hij hjn (by omega) hk)

/-! ### Generic Ear-Length Upper Bound (`L`-Table Soundness) -/

private lemma checkAllLWits_sound [DecidableEq V] {n c : ℕ} {adj : Nat → Nat → Bool}
    {Lfn : Nat → Nat → Nat} {wits : List (Nat × Nat × Nat)}
    (hsymL : ∀ i j, i < n → j < n → Lfn i j = Lfn j i)
    (hchk : checkAllLWits adj n c Lfn wits n = true)
    {G : SimpleGraph V} {B : Finset V} {φ : Fin n → V}
    (hinj : Function.Injective φ) (hmem : ∀ i, φ i ∈ B)
    (hadj : ∀ i j : Fin n, adj i.val j.val = true → G.Adj (φ i) (φ j))
    (hnoLong : ∀ L, c < L → ¬ HasCycleIn G B L) :
    ∀ i j : Fin n, i ≠ j → ∀ r, HasEarOff G B (univ.image φ) r (φ i) (φ j) → r ≤ Lfn i.val j.val := by
  have hord : ∀ i j : Fin n, i.val < j.val → ∀ r,
      HasEarOff G B (univ.image φ) r (φ i) (φ j) → r ≤ Lfn i.val j.val := by
    intro i j hij r hear
    by_contra hgt
    obtain ⟨w, hw⟩ := checkAllLWits_mem hchk i.val j.val hij j.isLt i.isLt
    unfold checkShortPathLen at hw
    cases hd : decodeShortPath adj n w with
    | none => rw [hd] at hw; cases hw
    | some res =>
      rw [hd] at hw; dsimp only at hw; rcases res with ⟨f0, l0, s0, len0⟩
      cases heq : sEqPair i.val j.val f0 l0 with
      | false => rw [heq] at hw; cases hw
      | true =>
        rw [heq] at hw; dsimp only at hw
        have hlen_ge : c + 1 - Lfn i.val j.val ≤ len0 := Nat.le_of_ble_eq_true hw
        obtain ⟨hf, hl, hlen1, P, hPne, hP, hPlen, hPhd, hPlast, hPinv, _⟩ :=
          decodeShortPath_sound hinj hadj hd
        have hVS_sub : univ.image φ ⊆ B := fun z hz => by
          obtain ⟨k, _, rfl⟩ := mem_image.mp hz; exact hmem k
        have hPVS : ∀ z ∈ P, z ∈ univ.image φ := fun z hz => by
          obtain ⟨k, rfl, _⟩ := hPinv z hz; exact mem_image.mpr ⟨k, mem_univ _, rfl⟩
        unfold sEqPair at heq
        cases hf1 : Nat.beq f0 i.val with
        | true =>
          rw [hf1] at heq
          have hfEq : (⟨f0, hf⟩ : Fin n) = i := Fin.ext (Nat.eq_of_beq_eq_true hf1)
          have hlEq : (⟨l0, hl⟩ : Fin n) = j := Fin.ext (Nat.eq_of_beq_eq_true heq)
          have hcyc := cycle_of_fixed_path_and_ear hVS_sub hPne hP hPVS
            (by rw [hPhd, hfEq]) (by rw [hPlast, hlEq]) hear
          rw [hPlen] at hcyc
          exact hnoLong _ (by omega) hcyc
        | false =>
          rw [hf1] at heq
          cases hf2 : Nat.beq f0 j.val with
          | false => rw [hf2] at heq; cases heq
          | true =>
            rw [hf2] at heq
            have hfEq : (⟨f0, hf⟩ : Fin n) = j := Fin.ext (Nat.eq_of_beq_eq_true hf2)
            have hlEq : (⟨l0, hl⟩ : Fin n) = i := Fin.ext (Nat.eq_of_beq_eq_true heq)
            have hcyc := cycle_of_fixed_path_and_ear hVS_sub hPne hP hPVS
              (by rw [hPhd, hfEq]) (by rw [hPlast, hlEq]) hear.symm
            rw [hPlen] at hcyc
            exact hnoLong _ (by omega) hcyc
  intro i j hij r hear
  rcases lt_or_gt_of_ne (fun h => hij (Fin.ext h)) with hlt | hgt
  · exact hord i j hlt r hear
  · rw [hsymL i.val j.val i.isLt j.isLt]
    exact hord j i hgt r hear.symm

private theorem skel4L_symm : ∀ id : Skel4Id,
    (List.range id.n).all (fun i => (List.range id.n).all (fun j => skel4L id i j == skel4L id j i)) = true := by
  intro id; cases id <;> decide

private theorem skel3L_symm : ∀ id : Skel3Id,
    (List.range id.n).all (fun i => (List.range id.n).all (fun j => skel3L id i j == skel3L id j i)) = true := by
  intro id; cases id <;> decide

/-- **Section 10.6 `L(u,v)` Soundness for All 9 Four-Mark Contact Skeletons:** -/
theorem cert_skel4_ear_le_L [DecidableEq V] {G : SimpleGraph V} {B : Finset V}
    {id : Skel4Id} {φ : Fin id.n → V} (hsk : IsSkel4 G B id φ)
    (hnoLong : ∀ t, id.c < t → ¬ HasCycleIn G B t) :
    ∀ i j : Fin id.n, i ≠ j → ∀ r,
      HasEarOff G B (univ.image φ) r (φ i) (φ j) → r ≤ skel4L id i.val j.val := by
  have hsym : ∀ i j, i < id.n → j < id.n → skel4L id i j = skel4L id j i := fun i j hi hj =>
    beq_iff_eq.mp (list_all_range_short (list_all_range_short (skel4L_symm id) hi) hj)
  cases id
  · exact checkAllLWits_sound hsym skel4LWit_2222_ok hsk.inj hsk.mem hsk.fixedAdj hnoLong
  · exact checkAllLWits_sound hsym skel4LWit_2223_ok hsk.inj hsk.mem hsk.fixedAdj hnoLong
  · exact checkAllLWits_sound hsym skel4LWit_2224_ok hsk.inj hsk.mem hsk.fixedAdj hnoLong
  · exact checkAllLWits_sound hsym skel4LWit_2233_ok hsk.inj hsk.mem hsk.fixedAdj hnoLong
  · exact checkAllLWits_sound hsym skel4LWit_2323_ok hsk.inj hsk.mem hsk.fixedAdj hnoLong
  · exact checkAllLWits_sound hsym skel4LWit_2225_ok hsk.inj hsk.mem hsk.fixedAdj hnoLong
  · exact checkAllLWits_sound hsym skel4LWit_2234_ok hsk.inj hsk.mem hsk.fixedAdj hnoLong
  · exact checkAllLWits_sound hsym skel4LWit_2324_ok hsk.inj hsk.mem hsk.fixedAdj hnoLong
  · exact checkAllLWits_sound hsym skel4LWit_2333_ok hsk.inj hsk.mem hsk.fixedAdj hnoLong

/-- **Section 10.6 `L(u,v)` Soundness for All 4 Three-Mark Contact Skeletons:** -/
theorem cert_skel3_ear_le_L [DecidableEq V] {G : SimpleGraph V} {B : Finset V}
    {id : Skel3Id} {φ : Fin id.n → V} (hsk : IsSkel3 G B id φ)
    (hnoLong : ∀ t, id.c < t → ¬ HasCycleIn G B t) :
    ∀ i j : Fin id.n, i ≠ j → ∀ r,
      HasEarOff G B (univ.image φ) r (φ i) (φ j) → r ≤ skel3L id i.val j.val := by
  have hsym : ∀ i j, i < id.n → j < id.n → skel3L id i j = skel3L id j i := fun i j hi hj =>
    beq_iff_eq.mp (list_all_range_short (list_all_range_short (skel3L_symm id) hi) hj)
  cases id
  · exact checkAllLWits_sound hsym skel3LWit_333_ok hsk.inj hsk.mem hsk.fixedAdj hnoLong
  · exact checkAllLWits_sound hsym skel3LWit_334_ok hsk.inj hsk.mem hsk.fixedAdj hnoLong
  · exact checkAllLWits_sound hsym skel3LWit_335_ok hsk.inj hsk.mem hsk.fixedAdj hnoLong
  · exact checkAllLWits_sound hsym skel3LWit_344_ok hsk.inj hsk.mem hsk.fixedAdj hnoLong

/-! ### Exact `L`-Table Structural Properties -/

/-- All nonport `L ≥ 2` pairs, `L ≥ 3` pairs, common ports, `x`-contact caps, and `L ≥ 4` long-pair
    restrictions for all 9 four-mark skeletons (certified by kernel `decide` on `skel4L`). -/
theorem cert_skel4_L_properties (id : Skel4Id) :
    -- 1. Exact nonport pairs `i < j` with `2 ≤ skel4L id i j`
    (∀ i j : Fin id.n, i.val < j.val → !memNatList i.val id.ports → !memNatList j.val id.ports →
      2 ≤ skel4L id i.val j.val →
      (id = .w2224 ∧ i.val = 7 ∧ j.val = 9) ∨
      (id = .w2225 ∧ ((i.val = 7 ∧ j.val = 9) ∨ (i.val = 7 ∧ j.val = 10) ∨ (i.val = 8 ∧ j.val = 10))) ∨
      (id = .w2234 ∧ i.val = 8 ∧ j.val = 10) ∨
      (id = .w2324 ∧ i.val = 8 ∧ j.val = 10)) ∧
    -- 2. No nonport triple has all pairwise `L ≥ 2`
    (∀ i j k : Fin id.n, i.val < j.val → j.val < k.val →
      !memNatList i.val id.ports → !memNatList j.val id.ports → !memNatList k.val id.ports →
      ¬ (2 ≤ skel4L id i.val j.val ∧ 2 ≤ skel4L id i.val k.val ∧ 2 ≤ skel4L id j.val k.val)) ∧
    -- 3. `L ≥ 3` on nonports occurs ONLY at `(7, 10)` in `2225` (with `L = 3`)
    (∀ i j : Fin id.n, i.val < j.val → !memNatList i.val id.ports → !memNatList j.val id.ports →
      3 ≤ skel4L id i.val j.val → id = .w2225 ∧ i.val = 7 ∧ j.val = 10 ∧ skel4L id i.val j.val = 3) ∧
    -- 4. Common port `p ∈ ports` with `min(L[i][p], L[j][p]) ≥ 2` for nonport `L ≥ 2` pairs
    (∀ i j p : Fin id.n, i.val < j.val → !memNatList i.val id.ports → !memNatList j.val id.ports →
      memNatList p.val id.ports → 2 ≤ skel4L id i.val j.val →
      2 ≤ skel4L id i.val p.val → 2 ≤ skel4L id j.val p.val →
      id = .w2225 ∧ ((i.val = 7 ∧ j.val = 9 ∧ p.val = 0 ∧ skel4L id 9 0 = 2) ∨
                     (i.val = 8 ∧ j.val = 10 ∧ p.val = 6 ∧ skel4L id 8 6 = 2))) ∧
    -- 5. Vertex `x = id.c` has `L[c][j] ≤ 2` for all `j < c` and at most 2 ports with `L[c][p] ≥ 2`
    (∀ j : Fin id.n, j.val < id.c → skel4L id id.c j.val ≤ 2) ∧
    ((univ.filter fun p : Fin id.n => memNatList p.val id.ports && decide (2 ≤ skel4L id id.c p.val)).card ≤ 2) ∧
    -- 6. Every nonport `i` has at most 1 port `p` with `L[i][p] ≥ 3`, and 0 when `id ∉ {2224,2225,2234,2324}`
    (∀ i : Fin id.n, !memNatList i.val id.ports →
      (univ.filter fun p : Fin id.n => memNatList p.val id.ports && decide (3 ≤ skel4L id i.val p.val)).card ≤ 1) ∧
    (id ∈ ([.w2222, .w2223, .w2233, .w2323, .w2333] : List Skel4Id) →
      ∀ i p : Fin id.n, !memNatList i.val id.ports → memNatList p.val id.ports → skel4L id i.val p.val < 3) ∧
    -- 7. Exact `L ≥ 4` pairs `(p < q)` and third-vertex attachment bounds
    (∀ p q : Fin id.n, p.val < q.val → 4 ≤ skel4L id p.val q.val →
      ((id = .w2224 ∧ p.val = 0 ∧ q.val = 6) ∨
       (id = .w2225 ∧ ((p.val = 0 ∧ q.val = 6) ∨ (p.val = 0 ∧ q.val = 7) ∨ (p.val = 6 ∧ q.val = 10))) ∨
       (id = .w2234 ∧ p.val = 0 ∧ q.val = 7) ∨
       (id = .w2324 ∧ p.val = 0 ∧ q.val = 7)) ∧
      ∀ i : Fin id.n, i ≠ p → i ≠ q →
        min (skel4L id i.val p.val) (skel4L id i.val q.val) < 4 ∧
        (skel4L id i.val p.val < 2 ∨ skel4L id i.val q.val < 4) ∧
        (skel4L id i.val q.val < 2 ∨ skel4L id i.val p.val < 4) ∧
        (3 ≤ min (skel4L id i.val p.val) (skel4L id i.val q.val) → id = .w2234 ∧ i.val = 4)) := by
  cases id <;>
    refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      fun p q hpq h4 => ⟨by revert p q hpq h4; decide,
        fun i hip hiq => ⟨by revert p q hpq h4 i hip hiq; decide,
          by revert p q hpq h4 i hip hiq; decide,
          by revert p q hpq h4 i hip hiq; decide,
          by revert p q hpq h4 i hip hiq; decide⟩⟩⟩

/-- All nonport `L ≥ 2` pairs, unique `L ≥ 3` cycle triple `M`, and exterior-edge contact bounds
    for all 4 three-mark skeletons (certified by kernel `decide` on `skel3L`). -/
theorem cert_skel3_L_properties (id : Skel3Id) :
    -- 1. Exact nonport pairs `i < j` with `2 ≤ skel3L id i j`
    (∀ i j : Fin id.n, i.val < j.val → !memNatList i.val id.ports → !memNatList j.val id.ports →
      2 ≤ skel3L id i.val j.val →
      (id = .w334 ∧ i.val = 7 ∧ j.val = 9) ∨
      (id = .w335 ∧ ((i.val = 7 ∧ j.val = 9) ∨ (i.val = 7 ∧ j.val = 10) ∨ (i.val = 8 ∧ j.val = 10))) ∨
      (id = .w344 ∧ ((i.val = 4 ∧ j.val = 6) ∨ (i.val = 8 ∧ j.val = 10)))) ∧
    -- 2. No nonport triple has all pairwise `L ≥ 2`
    (∀ i j k : Fin id.n, i.val < j.val → j.val < k.val →
      !memNatList i.val id.ports → !memNatList j.val id.ports → !memNatList k.val id.ports →
      ¬ (2 ≤ skel3L id i.val j.val ∧ 2 ≤ skel3L id i.val k.val ∧ 2 ≤ skel3L id j.val k.val)) ∧
    -- 3. `L ≥ 3` on nonports occurs ONLY at `(7, 10)` in `335` (with `L = 3`)
    (∀ i j : Fin id.n, i.val < j.val → !memNatList i.val id.ports → !memNatList j.val id.ports →
      3 ≤ skel3L id i.val j.val → id = .w335 ∧ i.val = 7 ∧ j.val = 10 ∧ skel3L id i.val j.val = 3) ∧
    -- 4. Common port `p ∈ ports` with `min(L[i][p], L[j][p]) ≥ 2` for nonport `L ≥ 2` pairs
    (∀ i j p : Fin id.n, i.val < j.val → !memNatList i.val id.ports → !memNatList j.val id.ports →
      memNatList p.val id.ports → 2 ≤ skel3L id i.val j.val →
      2 ≤ skel3L id i.val p.val → 2 ≤ skel3L id j.val p.val →
      id = .w335 ∧ ((i.val = 7 ∧ j.val = 9 ∧ p.val = 0 ∧ skel3L id 9 0 = 2) ∨
                    (i.val = 8 ∧ j.val = 10 ∧ p.val = 6 ∧ skel3L id 8 6 = 2))) ∧
    -- 5. Unique triple on `Fin id.c` with pairwise `L ≥ 3` is `id.ports`
    (∀ i j k : Fin id.n, i.val < j.val → j.val < k.val → k.val < id.c →
      3 ≤ skel3L id i.val j.val → 3 ≤ skel3L id i.val k.val → 3 ≤ skel3L id j.val k.val →
      memNatList i.val id.ports ∧ memNatList j.val id.ports ∧ memNatList k.val id.ports) ∧
    -- 6. For `v ∈ {c, c + 1}`, `L[v][w] ≤ 1` for all `w ∈ I \ {v}` and at most 1 port has `L[v][p] ≥ 2`
    (∀ v : Fin id.n, (v.val = id.c ∨ v.val = id.c + 1) →
      (∀ w : Fin id.n, w ≠ v → !memNatList w.val id.ports → skel3L id v.val w.val ≤ 1) ∧
      (univ.filter fun p : Fin id.n => memNatList p.val id.ports && decide (2 ≤ skel3L id v.val p.val)).card ≤ 1) := by
  cases id <;> refine ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

/-! ### Nonport Edge Counting Helpers for Skeletons -/

private lemma edgeCountIn_image_subset_eq_pairs [DecidableEq V] {n : ℕ}
    {H : SimpleGraph V} [DecidableRel H.Adj] {φ : Fin n → V} (hinj : Function.Injective φ)
    (P : Fin n → Bool) :
    edgeCountIn H ((univ.filter fun i : Fin n => P i = true).image φ) =
      ((univ ×ˢ univ : Finset (Fin n × Fin n)).filter fun q =>
        q.1.val < q.2.val ∧ P q.1 = true ∧ P q.2 = true ∧ H.Adj (φ q.1) (φ q.2)).card := by
  let S := (univ.filter fun i : Fin n => P i = true).image φ
  let Elt := (univ ×ˢ univ : Finset (Fin n × Fin n)).filter fun q =>
    q.1.val < q.2.val ∧ P q.1 = true ∧ P q.2 = true ∧ H.Adj (φ q.1) (φ q.2)
  let Egt := (univ ×ˢ univ : Finset (Fin n × Fin n)).filter fun q =>
    q.2.val < q.1.val ∧ P q.1 = true ∧ P q.2 = true ∧ H.Adj (φ q.1) (φ q.2)
  have h2 := two_mul_edgeCountIn H S
  have hdisj : Disjoint Elt Egt := Finset.disjoint_left.mpr fun q h1 h2 => by
    have := (mem_filter.mp h1).2.1; have := (mem_filter.mp h2).2.1; omega
  have hswap : Elt.card = Egt.card :=
    card_bij (fun q _ => (q.2, q.1))
      (fun q hq => by
        obtain ⟨_, hlt, h1, h2, hadj⟩ := mem_filter.mp hq
        exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩, hlt, h2, h1, hadj.symm⟩)
      (fun q1 _ q2 _ h => by rw [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1)
      (fun q hq => by
        obtain ⟨_, hgt, h1, h2, hadj⟩ := mem_filter.mp hq
        exact ⟨(q.2, q.1), mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩, hgt, h2, h1, hadj.symm⟩, rfl⟩)
  have hord : orderedEdgesIn H S = (Elt ∪ Egt).card := by
    unfold orderedEdgesIn
    refine card_bij (fun p hp => by
      have hmem := mem_product.mp (mem_filter.mp hp).1
      exact ((mem_image.mp hmem.1).choose, (mem_image.mp hmem.2).choose)) ?_ ?_ ?_
    · intro p hp
      obtain ⟨hprod, hadj⟩ := mem_filter.mp hp
      obtain ⟨h1, h2⟩ := mem_product.mp hprod
      set i := (mem_image.mp h1).choose
      set j := (mem_image.mp h2).choose
      have hi_sp := (mem_image.mp h1).choose_spec
      have hj_sp := (mem_image.mp h2).choose_spec
      have hij : i.val ≠ j.val := fun hEq => hadj.ne (by
        have h := congrArg φ (Fin.ext hEq)
        rw [hi_sp.2, hj_sp.2] at h; exact h)
      have hadj' : H.Adj (φ i) (φ j) := by rw [hi_sp.2, hj_sp.2]; exact hadj
      have hPi := (mem_filter.mp hi_sp.1).2
      have hPj := (mem_filter.mp hj_sp.1).2
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩, hlt, hPi, hPj, hadj'⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩, hgt, hPi, hPj, hadj'⟩)
    · intro p1 hp1 p2 hp2 hEq
      rw [Prod.mk.injEq] at hEq
      have h1a := (mem_image.mp (mem_product.mp (mem_filter.mp hp1).1).1).choose_spec.2
      have h1b := (mem_image.mp (mem_product.mp (mem_filter.mp hp1).1).2).choose_spec.2
      have h2a := (mem_image.mp (mem_product.mp (mem_filter.mp hp2).1).1).choose_spec.2
      have h2b := (mem_image.mp (mem_product.mp (mem_filter.mp hp2).1).2).choose_spec.2
      exact Prod.ext (by rw [← h1a, hEq.1, h2a]) (by rw [← h1b, hEq.2, h2b])
    · intro q hq
      have ⟨hPi, hPj, hadj⟩ : P q.1 = true ∧ P q.2 = true ∧ H.Adj (φ q.1) (φ q.2) := by
        rcases mem_union.mp hq with h1 | h2
        · exact (mem_filter.mp h1).2.2
        · exact (mem_filter.mp h2).2.2
      have hm1 : φ q.1 ∈ S := mem_image.mpr ⟨q.1, mem_filter.mpr ⟨mem_univ _, hPi⟩, rfl⟩
      have hm2 : φ q.2 ∈ S := mem_image.mpr ⟨q.2, mem_filter.mpr ⟨mem_univ _, hPj⟩, rfl⟩
      refine ⟨(φ q.1, φ q.2), mem_filter.mpr ⟨mem_product.mpr ⟨hm1, hm2⟩, hadj⟩, ?_⟩
      apply Prod.ext
      · exact hinj (mem_image.mp hm1).choose_spec.2
      · exact hinj (mem_image.mp hm2).choose_spec.2
  rw [card_union_of_disjoint hdisj, ← hswap] at hord
  dsimp only [S, Elt, Egt] at h2 hord hswap
  omega

private lemma short_chord_cert_bound [DecidableEq V] {n c k : ℕ}
    {adj : Nat → Nat → Bool} {Lfn : Nat → Nat → Nat}
    {H G : SimpleGraph V} [DecidableRel H.Adj]
    (hHG : H ≤ G) {B : Finset V} {φ : Fin n → V}
    (hn14 : n ≤ 14)
    (hinj : Function.Injective φ) (hmem : ∀ i, φ i ∈ B)
    (hadj : ∀ i j : Fin n, adj i.val j.val = true → G.Adj (φ i) (φ j))
    (hnoLong : ∀ L, c < L → ¬ HasCycleIn G B L)
    (hL : ∀ i j : Fin n, i ≠ j → ∀ r, HasEarOff G B (univ.image φ) r (φ i) (φ j) → r ≤ Lfn i.val j.val)
    (P : Fin n → Bool) (extraKeep : Nat → Nat → Bool)
    (hHextra : ∀ i j : Fin n, i.val < j.val → P i = true → P j = true →
      adj i.val j.val = false → H.Adj (φ i) (φ j) → extraKeep i.val j.val = true)
    (data : ShortChordCertData)
    (hbad2 : checkShortBad2 adj n c data.bad2 = true)
    (hcert : checkShortCert (sInBuckets data.bad2)
      (buildShortCand n (fun i j =>
        (if hi : i < n then P ⟨i, hi⟩ else false) &&
        (if hj : j < n then P ⟨j, hj⟩ else false) &&
        !adj i j && extraKeep i j && Nat.ble 1 (Lfn i j)) n) k data.cert = true) :
    edgeCountIn H ((univ.filter fun i : Fin n => P i = true).image φ) ≤
      ((univ ×ˢ univ : Finset (Fin n × Fin n)).filter fun q =>
        q.1.val < q.2.val ∧ P q.1 = true ∧ P q.2 = true ∧ adj q.1.val q.2.val = true).card + k := by
  rw [edgeCountIn_image_subset_eq_pairs hinj P]
  let AllE := (univ ×ˢ univ : Finset (Fin n × Fin n)).filter fun q =>
    q.1.val < q.2.val ∧ P q.1 = true ∧ P q.2 = true ∧ H.Adj (φ q.1) (φ q.2)
  let FixE := (univ ×ˢ univ : Finset (Fin n × Fin n)).filter fun q =>
    q.1.val < q.2.val ∧ P q.1 = true ∧ P q.2 = true ∧ adj q.1.val q.2.val = true
  let ChE := AllE.filter fun q => adj q.1.val q.2.val = false
  have hsub_split : AllE ⊆ FixE ∪ ChE := by
    intro q hq
    obtain ⟨hm, hlt, h1, h2, hH⟩ := mem_filter.mp hq
    cases ha : adj q.1.val q.2.val with
    | true => exact mem_union_left _ (mem_filter.mpr ⟨hm, hlt, h1, h2, ha⟩)
    | false => exact mem_union_right _ (mem_filter.mpr ⟨hq, ha⟩)
  have hsplit_le : AllE.card ≤ FixE.card + ChE.card :=
    (card_le_card hsub_split).trans (card_union_le _ _)
  -- Map `ChE` injectively into `D : Finset Nat` via `(i, j) ↦ i.val * 14 + j.val`.
  let code : Fin n × Fin n → ℕ := fun q => q.1.val * 14 + q.2.val
  let D : Finset ℕ := ChE.image code
  have hcode_inj : Set.InjOn code (ChE : Set (Fin n × Fin n)) := by
    intro q1 _ q2 _ hEq
    dsimp only [code] at hEq
    have h1 := q1.1.isLt; have h2 := q1.2.isLt; have h3 := q2.1.isLt; have h4 := q2.2.isLt
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  have hDcard : D.card = ChE.card := card_image_of_injOn hcode_inj
  have hVS_sub : univ.image φ ⊆ B := fun z hz => by obtain ⟨i, _, rfl⟩ := mem_image.mp hz; exact hmem i
  have hD_in_U : ∀ x ∈ D, x ∈ buildShortCand n (fun i j =>
      (if hi : i < n then P ⟨i, hi⟩ else false) &&
      (if hj : j < n then P ⟨j, hj⟩ else false) &&
      !adj i j && extraKeep i j && Nat.ble 1 (Lfn i j)) n := by
    intro x hx
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hx
    obtain ⟨hqAll, hnotFix⟩ := mem_filter.mp hq
    obtain ⟨_, hlt, hP1, hP2, hHadj⟩ := mem_filter.mp hqAll
    have hGadj : G.Adj (φ q.1) (φ q.2) := hHG hHadj
    have hear : HasEarOff G B (univ.image φ) 1 (φ q.1) (φ q.2) :=
      HasEarOff.of_adj hVS_sub (mem_image.mpr ⟨q.1, mem_univ _, rfl⟩) (mem_image.mpr ⟨q.2, mem_univ _, rfl⟩) hGadj
    have hL1 : 1 ≤ Lfn q.1.val q.2.val := hL q.1 q.2 (fun h => by have := congrArg Fin.val h; omega) 1 hear
    have hex := hHextra q.1 q.2 hlt hP1 hP2 hnotFix hHadj
    refine mem_buildShortCand hlt q.2.isLt q.1.isLt ?_
    rw [dite_eq_left q.1.isLt, dite_eq_left q.2.isLt]
    simp only [Bool.and_eq_true, Bool.not_eq_true']
    exact ⟨⟨⟨⟨hP1, hP2⟩, hnotFix⟩, hex⟩, Nat.ble_eq_true_of_le hL1⟩
  have hD_val : ∀ x ∈ D, sValidKey x = true := by
    intro x hx
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hx
    have hlt := (mem_filter.mp (mem_filter.mp hq).1).2.1
    have h1 := q.1.isLt; have h2 := q.2.isLt
    unfold sValidKey
    dsimp only [code]
    simp only [nat_add_eq, nat_div_eq, nat_mod_eq]
    have hd : (q.1.val * 14 + q.2.val) / 14 = q.1.val := by omega
    have hm : (q.1.val * 14 + q.2.val) % 14 = q.2.val := by omega
    rw [hd, hm]; exact Nat.ble_eq_true_of_le (by omega)
  have hD_inc : ∀ x ∈ D, ∀ y ∈ D, sInBuckets data.bad2 x y = false := by
    intro x hx y hy
    by_contra htrue
    have hinc : sInBuckets data.bad2 x y = true := by cases h : sInBuckets data.bad2 x y <;> simp_all
    obtain ⟨q1, hq1, rfl⟩ := mem_image.mp hx
    obtain ⟨q2, hq2, rfl⟩ := mem_image.mp hy
    have hH1 := (mem_filter.mp (mem_filter.mp hq1).1).2.2.2.2
    have hH2 := (mem_filter.mp (mem_filter.mp hq2).1).2.2.2.2
    have hG1 : G.Adj (φ q1.1) (φ q1.2) := hHG hH1
    have hG2 : G.Adj (φ q2.1) (φ q2.2) := hHG hH2
    have hear2 : HasEarOff G B (univ.image φ) 1 (φ q2.1) (φ q2.2) :=
      HasEarOff.of_adj hVS_sub (mem_image.mpr ⟨q2.1, mem_univ _, rfl⟩) (mem_image.mpr ⟨q2.2, mem_univ _, rfl⟩) hG2
    have htwo : HasTwoDisjointEarsOff G B (univ.image φ) 1 1 (φ q1.1) (φ q1.2) (φ q2.1) (φ q2.2) :=
      HasTwoDisjointEarsOff.of_adj_and_ear hVS_sub (mem_image.mpr ⟨q1.1, mem_univ _, rfl⟩)
        (mem_image.mpr ⟨q1.2, mem_univ _, rfl⟩) hG1 hear2
    have htwo_sym : HasTwoDisjointEarsOff G B (univ.image φ) 1 1 (φ q2.1) (φ q2.2) (φ q1.1) (φ q1.2) :=
      HasTwoDisjointEarsOff.of_adj_and_ear hVS_sub (mem_image.mpr ⟨q2.1, mem_univ _, rfl⟩)
        (mem_image.mpr ⟨q2.2, mem_univ _, rfl⟩) hG2
        (HasEarOff.of_adj hVS_sub (mem_image.mpr ⟨q1.1, mem_univ _, rfl⟩) (mem_image.mpr ⟨q1.2, mem_univ _, rfl⟩) hG1)
    have hdiv1 : code q1 / 14 = q1.1.val := by dsimp only [code]; have := q1.2.isLt; omega
    have hmod1 : code q1 % 14 = q1.2.val := by dsimp only [code]; have := q1.2.isLt; omega
    have hdiv2 : code q2 / 14 = q2.1.val := by dsimp only [code]; have := q2.2.isLt; omega
    have hmod2 : code q2 % 14 = q2.2.val := by dsimp only [code]; have := q2.2.isLt; omega
    unfold sInBuckets at hinc
    cases hlt : Nat.ble (Nat.add (code q1) 1) (code q2) with
    | true =>
      rw [hlt] at hinc
      obtain ⟨row, w1, w2, hr1, hr2⟩ := sLookupBucket_mem hinc
      have hw := checkShortBad2_mem hbad2 hr1 hr2
      rw [hdiv1, hmod1, hdiv2, hmod2] at hw
      exact checkTwoShortPaths_sound hinj hmem hadj hnoLong hw htwo
    | false =>
      rw [hlt] at hinc
      cases hgt : Nat.ble (Nat.add (code q2) 1) (code q1) with
      | false => rw [hgt] at hinc; cases hinc
      | true =>
        rw [hgt] at hinc
        obtain ⟨row, w1, w2, hr1, hr2⟩ := sLookupBucket_mem hinc
        have hw := checkShortBad2_mem hbad2 hr1 hr2
        rw [hdiv2, hmod2, hdiv1, hmod1] at hw
        exact checkTwoShortPaths_sound hinj hmem hadj hnoLong hw htwo_sym
  have hDle : D.card ≤ k := checkShortCert_sound (fun _ _ => sInBuckets_symm) data.cert _ k hcert D hD_in_U hD_val hD_inc
  dsimp only [AllE, FixE, ChE, D] at *
  omega

/-! ### Main 13-Skeleton Exported Soundness Theorems -/

/-- **Section 10.6 Three-Mark Nonport Chord Bound (`333 → 3, 334 → 5, 335 → 8, 344 → 8`):**
    Including the fixed exterior edge `{φ c, φ (c+1)}`, `edgeCountIn G (skel3Nonports id φ) ≤ id.bound + 1`
    (so excluding `{φ c, φ (c+1)}`, at most `id.bound` edges remain on `I`). -/
theorem cert_skel3_nonport_edges [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {B : Finset V} {id : Skel3Id} {φ : Fin id.n → V}
    (hsk : IsSkel3 G B id φ) (hnoLong : ∀ t, id.c < t → ¬ HasCycleIn G B t) :
    edgeCountIn G (skel3Nonports id φ) ≤ id.bound + 1 := by
  have hL := cert_skel3_ear_le_L hsk hnoLong
  have hrun : ∀ (k : ℕ) (data : ShortChordCertData),
      checkSkel3ChordCert id k data = true →
      ((univ ×ˢ univ : Finset (Fin id.n × Fin id.n)).filter fun q =>
        q.1.val < q.2.val ∧ (!memNatList q.1.val id.ports) = true ∧
        (!memNatList q.2.val id.ports) = true ∧ id.fixedAdj q.1.val q.2.val = true).card + k ≤ id.bound + 1 →
      edgeCountIn G (skel3Nonports id φ) ≤ id.bound + 1 := by
    intro k data hchk hsum
    unfold checkSkel3ChordCert at hchk
    cases hb2 : checkShortBad2 id.fixedAdj id.n id.c data.bad2 with
    | false => rw [hb2] at hchk; cases hchk
    | true =>
      rw [hb2] at hchk
      have hUeq : buildShortCand id.n (fun i j =>
          (if hi : i < id.n then !memNatList (⟨i, hi⟩ : Fin id.n).val id.ports else false) &&
          (if hj : j < id.n then !memNatList (⟨j, hj⟩ : Fin id.n).val id.ports else false) &&
          !id.fixedAdj i j && (fun _ _ => true) i j && Nat.ble 1 (skel3L id i j)) id.n =
        buildShortCand id.n (fun i j =>
          !memNatList i id.ports && !memNatList j id.ports &&
          !id.fixedAdj i j && Nat.ble 1 (skel3L id i j)) id.n := by
        have hkeep : ∀ i j, i < id.n → j < id.n →
            ((if hi : i < id.n then !memNatList (⟨i, hi⟩ : Fin id.n).val id.ports else false) &&
             (if hj : j < id.n then !memNatList (⟨j, hj⟩ : Fin id.n).val id.ports else false) &&
             !id.fixedAdj i j && true && Nat.ble 1 (skel3L id i j)) =
            (!memNatList i id.ports && !memNatList j id.ports &&
             !id.fixedAdj i j && Nat.ble 1 (skel3L id i j)) := fun i j hi hj => by
          rw [dite_eq_left hi, dite_eq_left hj, Bool.and_true]
        have hinner : ∀ (m i : ℕ) (t : List ℕ), m ≤ id.n → i < id.n →
            buildShortCandInner id.n (fun a b =>
              (if ha : a < id.n then !memNatList (⟨a, ha⟩ : Fin id.n).val id.ports else false) &&
              (if hb : b < id.n then !memNatList (⟨b, hb⟩ : Fin id.n).val id.ports else false) &&
              !id.fixedAdj a b && true && Nat.ble 1 (skel3L id a b)) i m t =
            buildShortCandInner id.n (fun a b =>
              !memNatList a id.ports && !memNatList b id.ports &&
              !id.fixedAdj a b && Nat.ble 1 (skel3L id a b)) i m t := by
          intro m i t hm hi; induction m with
          | zero => rfl
          | succ m ihm =>
            unfold buildShortCandInner
            cases Nat.ble (Nat.add i 1) m
            · rfl
            · rw [hkeep i m hi (by omega), ihm (by omega)]
        have houter : ∀ m, m ≤ id.n →
            buildShortCand id.n (fun a b =>
              (if ha : a < id.n then !memNatList (⟨a, ha⟩ : Fin id.n).val id.ports else false) &&
              (if hb : b < id.n then !memNatList (⟨b, hb⟩ : Fin id.n).val id.ports else false) &&
              !id.fixedAdj a b && true && Nat.ble 1 (skel3L id a b)) m =
            buildShortCand id.n (fun a b =>
              !memNatList a id.ports && !memNatList b id.ports &&
              !id.fixedAdj a b && Nat.ble 1 (skel3L id a b)) m := by
          intro m hm; induction m with
          | zero => rfl
          | succ m ihm =>
            unfold buildShortCand
            rw [ihm (by omega), hinner id.n m _ (le_refl _) (by omega)]
        exact houter id.n (le_refl _)
      have hbound := short_chord_cert_bound (H := G) (G := G) (le_refl G)
        (by cases id <;> decide) hsk.inj hsk.mem hsk.fixedAdj hnoLong hL
        (fun i => !memNatList i.val id.ports) (fun _ _ => true) (fun _ _ _ _ _ _ _ => rfl)
        data hb2 (by rw [hUeq]; exact hchk)
      exact hbound.trans hsum
  cases id
  · exact hrun 0 skel3ChordCert_333 skel3ChordCert_333_ok (by decide)
  · exact hrun 1 skel3ChordCert_334 skel3ChordCert_334_ok (by decide)
  · exact hrun 3 skel3ChordCert_335 skel3ChordCert_335_ok (by decide)
  · exact hrun 3 skel3ChordCert_344 skel3ChordCert_344_ok (by decide)

/-- **Section 10.6 Four-Mark No-Spoke Nonport Bounds (`2222..2333 → 0,1,3,4,4,5,5,5,6`):**
    For `H ≤ G`, `IsSkel4 G B id φ`, no cycle `> id.c` in `G` inside `B`, and no spoke in `H`:
    - When `id ≠ .w2225`: `edgeCountIn H (skel4Nonports id φ) ≤ id.noSpokeBound`.
    - When `id = .w2225`: every `H`-edge inside `skel4Nonports .w2225 φ` has both endpoints
      inside `{φ 7, φ 8, φ 9, φ 10}`. -/
theorem cert_skel4_no_spoke [DecidableEq V] {H G : SimpleGraph V} [DecidableRel H.Adj]
    (hHG : H ≤ G) {B : Finset V} {id : Skel4Id} {φ : Fin id.n → V}
    (hsk : IsSkel4 G B id φ) (hnoLong : ∀ t, id.c < t → ¬ HasCycleIn G B t)
    (hnoSpoke : ∀ i j : Fin id.n, id.isSpokePair i.val j.val = true → ¬ H.Adj (φ i) (φ j)) :
    (id ≠ .w2225 → edgeCountIn H (skel4Nonports id φ) ≤ id.noSpokeBound) ∧
    (id = .w2225 → ∀ i j : Fin id.n,
      !memNatList i.val id.ports → !memNatList j.val id.ports → H.Adj (φ i) (φ j) →
      (7 ≤ i.val ∧ i.val ≤ 10) ∧ (7 ≤ j.val ∧ j.val ≤ 10)) := by
  have hL := cert_skel4_ear_le_L hsk hnoLong
  have hVS_sub : univ.image φ ⊆ B := fun z hz => by obtain ⟨i, _, rfl⟩ := mem_image.mp hz; exact hsk.mem i
  constructor
  · intro hne
    have hrun : ∀ (k : ℕ) (data : ShortChordCertData),
        checkSkel4NoSpokeCert id k data = true →
        ((univ ×ˢ univ : Finset (Fin id.n × Fin id.n)).filter fun q =>
          q.1.val < q.2.val ∧ (!memNatList q.1.val id.ports) = true ∧
          (!memNatList q.2.val id.ports) = true ∧ id.fixedAdj q.1.val q.2.val = true).card + k ≤ id.noSpokeBound →
        edgeCountIn H (skel4Nonports id φ) ≤ id.noSpokeBound := by
      intro k data hchk hsum
      unfold checkSkel4NoSpokeCert at hchk
      cases hb2 : checkShortBad2 id.fixedAdj id.n id.c data.bad2 with
      | false => rw [hb2] at hchk; cases hchk
      | true =>
        rw [hb2] at hchk
        have hUeq : buildShortCand id.n (fun i j =>
            (if hi : i < id.n then !memNatList (⟨i, hi⟩ : Fin id.n).val id.ports else false) &&
            (if hj : j < id.n then !memNatList (⟨j, hj⟩ : Fin id.n).val id.ports else false) &&
            !id.fixedAdj i j && !id.isSpokePair i j && Nat.ble 1 (skel4L id i j)) id.n =
          buildShortCand id.n (fun i j =>
            !memNatList i id.ports && !memNatList j id.ports &&
            !id.fixedAdj i j && !id.isSpokePair i j && Nat.ble 1 (skel4L id i j)) id.n := by
          have hkeep : ∀ i j, i < id.n → j < id.n →
              ((if hi : i < id.n then !memNatList (⟨i, hi⟩ : Fin id.n).val id.ports else false) &&
               (if hj : j < id.n then !memNatList (⟨j, hj⟩ : Fin id.n).val id.ports else false) &&
               !id.fixedAdj i j && !id.isSpokePair i j && Nat.ble 1 (skel4L id i j)) =
              (!memNatList i id.ports && !memNatList j id.ports &&
               !id.fixedAdj i j && !id.isSpokePair i j && Nat.ble 1 (skel4L id i j)) := fun i j hi hj => by
            rw [dite_eq_left hi, dite_eq_left hj]
          have hinner : ∀ (m i : ℕ) (t : List ℕ), m ≤ id.n → i < id.n →
              buildShortCandInner id.n (fun a b =>
                (if ha : a < id.n then !memNatList (⟨a, ha⟩ : Fin id.n).val id.ports else false) &&
                (if hb : b < id.n then !memNatList (⟨b, hb⟩ : Fin id.n).val id.ports else false) &&
                !id.fixedAdj a b && !id.isSpokePair a b && Nat.ble 1 (skel4L id a b)) i m t =
              buildShortCandInner id.n (fun a b =>
                !memNatList a id.ports && !memNatList b id.ports &&
                !id.fixedAdj a b && !id.isSpokePair a b && Nat.ble 1 (skel4L id a b)) i m t := by
            intro m i t hm hi; induction m with
            | zero => rfl
            | succ m ihm =>
              unfold buildShortCandInner
              cases Nat.ble (Nat.add i 1) m
              · rfl
              · rw [hkeep i m hi (by omega), ihm (by omega)]
          have houter : ∀ m, m ≤ id.n →
              buildShortCand id.n (fun a b =>
                (if ha : a < id.n then !memNatList (⟨a, ha⟩ : Fin id.n).val id.ports else false) &&
                (if hb : b < id.n then !memNatList (⟨b, hb⟩ : Fin id.n).val id.ports else false) &&
                !id.fixedAdj a b && !id.isSpokePair a b && Nat.ble 1 (skel4L id a b)) m =
              buildShortCand id.n (fun a b =>
                !memNatList a id.ports && !memNatList b id.ports &&
                !id.fixedAdj a b && !id.isSpokePair a b && Nat.ble 1 (skel4L id a b)) m := by
            intro m hm; induction m with
            | zero => rfl
            | succ m ihm =>
              unfold buildShortCand
              rw [ihm (by omega), hinner id.n m _ (le_refl _) (by omega)]
          exact houter id.n (le_refl _)
        have hHextra : ∀ i j : Fin id.n, i.val < j.val →
            (!memNatList i.val id.ports) = true → (!memNatList j.val id.ports) = true →
            id.fixedAdj i.val j.val = false → H.Adj (φ i) (φ j) → (!id.isSpokePair i.val j.val) = true := by
          intro i j _ _ _ _ hH
          cases hsp : id.isSpokePair i.val j.val with
          | false => rfl
          | true => exact (hnoSpoke i j hsp hH).elim
        have hbound := short_chord_cert_bound hHG (by cases id <;> decide)
          hsk.inj hsk.mem hsk.fixedAdj hnoLong hL
          (fun i => !memNatList i.val id.ports) (fun a b => !id.isSpokePair a b) hHextra
          data hb2 (by rw [hUeq]; exact hchk)
        exact hbound.trans hsum
    cases id
    · exact hrun 0 skel4NoSpokeCert_2222 skel4NoSpokeCert_2222_ok (by decide)
    · exact hrun 0 skel4NoSpokeCert_2223 skel4NoSpokeCert_2223_ok (by decide)
    · exact hrun 1 skel4NoSpokeCert_2224 skel4NoSpokeCert_2224_ok (by decide)
    · exact hrun 2 skel4NoSpokeCert_2233 skel4NoSpokeCert_2233_ok (by decide)
    · exact hrun 2 skel4NoSpokeCert_2323 skel4NoSpokeCert_2323_ok (by decide)
    · exact (hne rfl).elim
    · exact hrun 2 skel4NoSpokeCert_2234 skel4NoSpokeCert_2234_ok (by decide)
    · exact hrun 2 skel4NoSpokeCert_2324 skel4NoSpokeCert_2324_ok (by decide)
    · exact hrun 3 skel4NoSpokeCert_2333 skel4NoSpokeCert_2333_ok (by decide)
  · rintro rfl i j hi hj hH
    have hG : G.Adj (φ i) (φ j) := hHG hH
    have hne : i ≠ j := fun h => hG.ne (congrArg φ h)
    have hL1 : 1 ≤ skel4L .w2225 i.val j.val :=
      hL i j hne 1 (HasEarOff.of_adj hVS_sub (mem_image.mpr ⟨i, mem_univ _, rfl⟩) (mem_image.mpr ⟨j, mem_univ _, rfl⟩) hG)
    have hnotSp : Skel4Id.w2225.isSpokePair i.val j.val = false := by
      cases hs : Skel4Id.w2225.isSpokePair i.val j.val with
      | false => rfl
      | true => exact (hnoSpoke i j hs hH).elim
    have hdec : ∀ a b : Fin Skel4Id.w2225.n, a ≠ b →
        !memNatList a.val Skel4Id.w2225.ports → !memNatList b.val Skel4Id.w2225.ports →
        1 ≤ skel4L .w2225 a.val b.val → Skel4Id.w2225.isSpokePair a.val b.val = false →
        (7 ≤ a.val ∧ a.val ≤ 10) ∧ (7 ≤ b.val ∧ b.val ≤ 10) := by decide
    exact hdec i j hne hi hj hL1 hnotSp

/-- If every `H`-edge inside `N` has both ends in `T`, then `N` spans at most as many `H`-edges as `T`. -/
private lemma edgeCountIn_le_of_adj_mem [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]
    {N T : Finset V} (h : ∀ u ∈ N, ∀ v ∈ N, H.Adj u v → u ∈ T ∧ v ∈ T) :
    edgeCountIn H N ≤ edgeCountIn H T := by
  have h1 := two_mul_edgeCountIn H N
  have h2 := two_mul_edgeCountIn H T
  have hsub : ((N ×ˢ N).filter fun p => H.Adj p.1 p.2) ⊆ (T ×ˢ T).filter fun p => H.Adj p.1 p.2 := by
    intro p hp
    obtain ⟨hprod, hH⟩ := mem_filter.mp hp
    obtain ⟨hp1, hp2⟩ := mem_product.mp hprod
    exact mem_filter.mpr ⟨mem_product.mpr (h p.1 hp1 p.2 hp2 hH), hH⟩
  have hc := card_le_card hsub
  change orderedEdgesIn H N ≤ orderedEdgesIn H T at hc
  omega

/-- Tripartite corollary for `2225` with no spoke in `H`: `edgeCountIn H (skel4Nonports .w2225 φ) ≤ 5`. -/
theorem cert_skel4_no_spoke_2225_tripartite [DecidableEq V] {H G : SimpleGraph V} [DecidableRel H.Adj]
    (hHG : H ≤ G) {B A1 A2 A3 : Finset V} {φ : Fin Skel4Id.w2225.n → V}
    (h12 : Disjoint A1 A2) (h13 : Disjoint A1 A3) (h23 : Disjoint A2 A3)
    (hBsub : B ⊆ A1 ∪ A2 ∪ A3)
    (hno1 : ∀ u ∈ A1, ∀ v ∈ A1, ¬ H.Adj u v)
    (hno2 : ∀ u ∈ A2, ∀ v ∈ A2, ¬ H.Adj u v)
    (hno3 : ∀ u ∈ A3, ∀ v ∈ A3, ¬ H.Adj u v)
    (hsk : IsSkel4 G B .w2225 φ) (hnoLong : ∀ t, 11 < t → ¬ HasCycleIn G B t)
    (hnoSpoke : ∀ i j : Fin Skel4Id.w2225.n, Skel4Id.w2225.isSpokePair i.val j.val = true → ¬ H.Adj (φ i) (φ j)) :
    edgeCountIn H (skel4Nonports .w2225 φ) ≤ 5 := by
  have hsup := (cert_skel4_no_spoke hHG hsk hnoLong hnoSpoke).2 rfl
  let T : Finset V := (univ.filter fun i : Fin Skel4Id.w2225.n => 7 ≤ i.val ∧ i.val ≤ 10).image φ
  have hTcard : T.card ≤ 4 := by
    calc T.card ≤ (univ.filter fun i : Fin Skel4Id.w2225.n => 7 ≤ i.val ∧ i.val ≤ 10).card := card_image_le
      _ = 4 := by decide
  have hTsub : T ⊆ A1 ∪ A2 ∪ A3 := fun z hz => by
    obtain ⟨i, _, rfl⟩ := mem_image.mp hz; exact hBsub (hsk.mem i)
  have hT_le : edgeCountIn H T ≤ 5 := by
    have htr := tripartite_edgeCountIn_le_sq_div_three h12 h13 h23 hTsub hno1 hno2 hno3
    have : T.card * T.card / 3 ≤ 5 := by
      have : T.card ≤ 4 := hTcard
      interval_cases T.card <;> decide
    omega
  have hle : edgeCountIn H (skel4Nonports .w2225 φ) ≤ edgeCountIn H T := by
    refine edgeCountIn_le_of_adj_mem fun u hu v hv hH => ?_
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hu
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hv
    have ⟨h7i, h7j⟩ := hsup i j (mem_filter.mp hi).2 (mem_filter.mp hj).2 hH
    exact ⟨mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, h7i⟩, rfl⟩,
      mem_image.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, h7j⟩, rfl⟩⟩
  omega

/-- **Section 10.6 Four-Mark Spoke-Present Soundness (`2224, 2225, 2234, 2324`):**
    If a spoke `G.Adj (φ mv) (φ hv)` (`mv ∈ id.mids`, `hv ∈ id.hubs`) is present:
    1. `edgeCountIn G ((skel4Nonports id φ).erase (φ hv)) ≤ (if id.c = 10 then 1 else 2)`.
    2. Every `S`-ear of length `r ∈ {2, 3, 4}` satisfies `isAllowedSpokeEar id hv.val (min i j) (max i j) r = true`
       (in particular: `r ≤ 3`, any nonport-to-nonport ear has `r = 2` and touches `hv`, any length-3 ear
       touching a nonport touches `hv` as its sole nonport, and in `2225` exact pairs `(8,10)/(7,9)` and `(0,8)/(6,9)`). -/
theorem cert_skel4_with_spoke [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {B : Finset V} {id : Skel4Id} {φ : Fin id.n → V}
    (hsk : IsSkel4 G B id φ) (hnoLong : ∀ t, id.c < t → ¬ HasCycleIn G B t)
    {mv hv : Fin id.n} (hmv : memNatList mv.val id.mids = true) (hhv : memNatList hv.val id.hubs = true)
    (hsp : G.Adj (φ mv) (φ hv)) :
    edgeCountIn G ((skel4Nonports id φ).erase (φ hv)) ≤ (if id.c = 10 then 1 else 2) ∧
    ∀ i j : Fin id.n, i ≠ j → ∀ r : ℕ, (r = 2 ∨ r = 3 ∨ r = 4) →
      HasEarOff G B (univ.image φ) r (φ i) (φ j) →
      r ≤ 3 ∧
      ((!memNatList i.val id.ports) = true → (!memNatList j.val id.ports) = true →
        (i = hv ∨ j = hv) ∧ r = 2 ∧
        (id = .w2225 →
          (hv.val = 8 ∧ ((i.val = 8 ∧ j.val = 10) ∨ (i.val = 10 ∧ j.val = 8))) ∨
          (hv.val = 9 ∧ ((i.val = 7 ∧ j.val = 9) ∨ (i.val = 9 ∧ j.val = 7))))) ∧
      (r = 3 → ((!memNatList i.val id.ports) = true ∨ (!memNatList j.val id.ports) = true) →
        (((!memNatList i.val id.ports) = true ∧ i = hv ∧ memNatList j.val id.ports = true) ∨
         ((!memNatList j.val id.ports) = true ∧ j = hv ∧ memNatList i.val id.ports = true)) ∧
        (id = .w2225 →
          (hv.val = 8 ∧ ((i.val = 0 ∧ j.val = 8) ∨ (i.val = 8 ∧ j.val = 0))) ∨
          (hv.val = 9 ∧ ((i.val = 6 ∧ j.val = 9) ∨ (i.val = 9 ∧ j.val = 6))))) := by
  have hL := cert_skel4_ear_le_L hsk hnoLong
  have hVS_sub : univ.image φ ⊆ B := fun z hz => by obtain ⟨i, _, rfl⟩ := mem_image.mp hz; exact hsk.mem i
  have hrun : ∀ (mvVal hvVal k : ℕ) (data : ShortSpokeCertData),
      mv.val = mvVal → hv.val = hvVal →
      checkSkel4SpokeCert id mvVal hvVal k data = true →
      ((univ ×ˢ univ : Finset (Fin id.n × Fin id.n)).filter fun q =>
        q.1.val < q.2.val ∧
        (!memNatList q.1.val id.ports && q.1.val != hvVal) = true ∧
        (!memNatList q.2.val id.ports && q.2.val != hvVal) = true ∧
        id.fixedAdj q.1.val q.2.val = true).card + k ≤ (if id.c = 10 then 1 else 2) →
      edgeCountIn G ((skel4Nonports id φ).erase (φ hv)) ≤ (if id.c = 10 then 1 else 2) ∧
      ∀ i j : Fin id.n, i ≠ j → ∀ r : ℕ, (r = 2 ∨ r = 3 ∨ r = 4) →
        HasEarOff G B (univ.image φ) r (φ i) (φ j) →
        isAllowedSpokeEar id hv.val (min i.val j.val) (max i.val j.val) r = true := by
    intro mvVal hvVal k data hmvEq hhvEq hchk hsum
    rw [← hmvEq, ← hhvEq] at hchk
    rw [← hhvEq] at hsum
    unfold checkSkel4SpokeCert at hchk
    cases hspInc : checkSpokeIncompatList id mv.val hv.val data.incompatSpoke with
    | false => rw [hspInc] at hchk; cases hchk
    | true =>
      rw [hspInc] at hchk; dsimp only at hchk
      cases hb2 : checkShortBad2 id.fixedAdj id.n id.c data.bad2 with
      | false => rw [hb2] at hchk; cases hchk
      | true =>
        rw [hb2] at hchk; dsimp only at hchk
        cases hea : checkSpokeEarList id mv.val hv.val data.earIncompat with
        | false => rw [hea] at hchk; cases hchk
        | true =>
          rw [hea] at hchk; dsimp only at hchk
          cases hcov : checkAllSpokeEarsCovered id hv.val (skel4L id) data.earIncompat with
          | false => rw [hcov] at hchk; cases hchk
          | true =>
            rw [hcov] at hchk; dsimp only at hchk
            -- Part 1: edge count on `(skel4Nonports id φ).erase (φ hv)`
            have her_eq : (skel4Nonports id φ).erase (φ hv) =
                (univ.filter fun i : Fin id.n => (!memNatList i.val id.ports && i.val != hv.val) = true).image φ := by
              ext z; simp only [skel4Nonports, mem_erase, mem_image, mem_filter, mem_univ, true_and,
                Bool.and_eq_true, bne_iff_ne]
              constructor
              · rintro ⟨hne, i, hi, rfl⟩
                exact ⟨i, ⟨hi, fun hEq => hne (congrArg φ (Fin.ext hEq))⟩, rfl⟩
              · rintro ⟨i, ⟨hi, hne⟩, rfl⟩
                exact ⟨fun hEq => hne (congrArg Fin.val (hsk.inj hEq)), i, hi, rfl⟩
            have hnot_incomp : ∀ i j : Fin id.n, i.val < j.val →
                (!memNatList i.val id.ports && i.val != hv.val) = true →
                (!memNatList j.val id.ports && j.val != hv.val) = true →
                id.fixedAdj i.val j.val = false → G.Adj (φ i) (φ j) →
                (!sHasKey (Nat.add (Nat.mul i.val 14) j.val) data.incompatSpoke) = true := by
              intro i j _ _ _ _ hGij
              cases hhk : sHasKey (Nat.add (Nat.mul i.val 14) j.val) data.incompatSpoke with
              | false => rfl
              | true =>
                exfalso
                obtain ⟨w1, w2, hmem_sp⟩ := sHasKey_mem hhk
                have hw : checkTwoShortPaths id.fixedAdj id.n id.c mv.val hv.val
                    ((i.val * 14 + j.val) / 14) ((i.val * 14 + j.val) % 14) 1 1 w1 w2 = true := by
                  clear hchk hcov hea hb2
                  simp only [nat_add_eq, nat_mul_eq] at hmem_sp
                  generalize data.incompatSpoke = Lsp at hspInc hmem_sp
                  induction Lsp with
                  | nil => exact (List.not_mem_nil hmem_sp).elim
                  | cons hd tl ih =>
                    rcases hd with ⟨cd, x1, x2⟩
                    unfold checkSpokeIncompatList at hspInc
                    simp only [nat_div_eq, nat_mod_eq] at hspInc
                    cases h1 : checkTwoShortPaths id.fixedAdj id.n id.c mv.val hv.val (cd / 14) (cd % 14) 1 1 x1 x2 with
                    | false => rw [h1] at hspInc; cases hspInc
                    | true =>
                      rw [h1] at hspInc; dsimp only at hspInc
                      rcases List.mem_cons.mp hmem_sp with hEq | htl
                      · injection hEq with h1' h23; injection h23 with h2' h3'
                        subst h1'; subst h2'; subst h3'; exact h1
                      · exact ih hspInc htl
                have hn14 : id.n ≤ 14 := by cases id <;> decide
                have hdiv : (i.val * 14 + j.val) / 14 = i.val := by have := j.isLt; omega
                have hmod : (i.val * 14 + j.val) % 14 = j.val := by have := j.isLt; omega
                rw [hdiv, hmod] at hw
                have htwo := HasTwoDisjointEarsOff.of_adj_and_ear hVS_sub
                  (mem_image.mpr ⟨mv, mem_univ _, rfl⟩) (mem_image.mpr ⟨hv, mem_univ _, rfl⟩) hsp
                  (HasEarOff.of_adj hVS_sub (mem_image.mpr ⟨i, mem_univ _, rfl⟩) (mem_image.mpr ⟨j, mem_univ _, rfl⟩) hGij)
                exact checkTwoShortPaths_sound hsk.inj hsk.mem hsk.fixedAdj hnoLong hw htwo
            have hUeq : buildShortCand id.n (fun i j =>
                (if hi : i < id.n then !memNatList (⟨i, hi⟩ : Fin id.n).val id.ports && (⟨i, hi⟩ : Fin id.n).val != hv.val else false) &&
                (if hj : j < id.n then !memNatList (⟨j, hj⟩ : Fin id.n).val id.ports && (⟨j, hj⟩ : Fin id.n).val != hv.val else false) &&
                !id.fixedAdj i j && !sHasKey (Nat.add (Nat.mul i 14) j) data.incompatSpoke && Nat.ble 1 (skel4L id i j)) id.n =
              buildShortCand id.n (fun i j =>
                !memNatList i id.ports && !memNatList j id.ports &&
                i != hv.val && j != hv.val && !id.fixedAdj i j &&
                Nat.ble 1 (skel4L id i j) &&
                !sHasKey (Nat.add (Nat.mul i 14) j) data.incompatSpoke) id.n := by
              have hkeep : ∀ i j, i < id.n → j < id.n →
                  ((if hi : i < id.n then !memNatList (⟨i, hi⟩ : Fin id.n).val id.ports && (⟨i, hi⟩ : Fin id.n).val != hv.val else false) &&
                   (if hj : j < id.n then !memNatList (⟨j, hj⟩ : Fin id.n).val id.ports && (⟨j, hj⟩ : Fin id.n).val != hv.val else false) &&
                   !id.fixedAdj i j && !sHasKey (Nat.add (Nat.mul i 14) j) data.incompatSpoke && Nat.ble 1 (skel4L id i j)) =
                  (!memNatList i id.ports && !memNatList j id.ports &&
                   i != hv.val && j != hv.val && !id.fixedAdj i j &&
                   Nat.ble 1 (skel4L id i j) &&
                   !sHasKey (Nat.add (Nat.mul i 14) j) data.incompatSpoke) := fun i j hi hj => by
                rw [dite_eq_left hi, dite_eq_left hj]
                cases memNatList i id.ports <;> cases memNatList j id.ports <;>
                cases (i != hv.val) <;> cases (j != hv.val) <;> cases id.fixedAdj i j <;>
                cases sHasKey (Nat.add (Nat.mul i 14) j) data.incompatSpoke <;> cases Nat.ble 1 (skel4L id i j) <;> rfl
              have hinner : ∀ (m i : ℕ) (t : List ℕ), m ≤ id.n → i < id.n →
                  buildShortCandInner id.n (fun a b =>
                    (if ha : a < id.n then !memNatList (⟨a, ha⟩ : Fin id.n).val id.ports && (⟨a, ha⟩ : Fin id.n).val != hv.val else false) &&
                    (if hb : b < id.n then !memNatList (⟨b, hb⟩ : Fin id.n).val id.ports && (⟨b, hb⟩ : Fin id.n).val != hv.val else false) &&
                    !id.fixedAdj a b && !sHasKey (Nat.add (Nat.mul a 14) b) data.incompatSpoke && Nat.ble 1 (skel4L id a b)) i m t =
                  buildShortCandInner id.n (fun a b =>
                    !memNatList a id.ports && !memNatList b id.ports &&
                    a != hv.val && b != hv.val && !id.fixedAdj a b &&
                    Nat.ble 1 (skel4L id a b) &&
                    !sHasKey (Nat.add (Nat.mul a 14) b) data.incompatSpoke) i m t := by
                intro m i t hm hi; induction m with
                | zero => rfl
                | succ m ihm =>
                  unfold buildShortCandInner
                  cases Nat.ble (Nat.add i 1) m
                  · rfl
                  · rw [hkeep i m hi (by omega), ihm (by omega)]
              have houter : ∀ m, m ≤ id.n →
                  buildShortCand id.n (fun a b =>
                    (if ha : a < id.n then !memNatList (⟨a, ha⟩ : Fin id.n).val id.ports && (⟨a, ha⟩ : Fin id.n).val != hv.val else false) &&
                    (if hb : b < id.n then !memNatList (⟨b, hb⟩ : Fin id.n).val id.ports && (⟨b, hb⟩ : Fin id.n).val != hv.val else false) &&
                    !id.fixedAdj a b && !sHasKey (Nat.add (Nat.mul a 14) b) data.incompatSpoke && Nat.ble 1 (skel4L id a b)) m =
                  buildShortCand id.n (fun a b =>
                    !memNatList a id.ports && !memNatList b id.ports &&
                    a != hv.val && b != hv.val && !id.fixedAdj a b &&
                    Nat.ble 1 (skel4L id a b) &&
                    !sHasKey (Nat.add (Nat.mul a 14) b) data.incompatSpoke) m := by
                intro m hm; induction m with
                | zero => rfl
                | succ m ihm =>
                  unfold buildShortCand
                  rw [ihm (by omega), hinner id.n m _ (le_refl _) (by omega)]
              exact houter id.n (le_refl _)
            have hbound1 : edgeCountIn G ((skel4Nonports id φ).erase (φ hv)) ≤ (if id.c = 10 then 1 else 2) := by
              rw [her_eq]
              have hb := short_chord_cert_bound (H := G) (G := G) (le_refl G)
                (by cases id <;> decide) hsk.inj hsk.mem hsk.fixedAdj hnoLong hL
                (fun i => !memNatList i.val id.ports && i.val != hv.val)
                (fun a b => !sHasKey (Nat.add (Nat.mul a 14) b) data.incompatSpoke)
                hnot_incomp { bad2 := data.bad2, cert := data.cert } hb2 (by rw [hUeq]; exact hchk)
              exact hb.trans hsum
            refine ⟨hbound1, ?_⟩
            -- Part 2: spoke-ear exclusions for `r ∈ {2, 3, 4}`!
            have hear_ord : ∀ i j : Fin id.n, i.val < j.val → ∀ r : ℕ, (r = 2 ∨ r = 3 ∨ r = 4) →
                HasEarOff G B (univ.image φ) r (φ i) (φ j) →
                isAllowedSpokeEar id hv.val i.val j.val r = true := by
              intro i j hij r hr hear
              cases hal : isAllowedSpokeEar id hv.val i.val j.val r with
              | true => rfl
              | false =>
                exfalso
                have hrL : r ≤ skel4L id i.val j.val :=
                  hL i j (fun h => by have := congrArg Fin.val h; omega) r hear
                have hcov1 := list_all_range_short hcov i.isLt
                have hcov2 := list_all_range_short hcov1 j.isLt
                rw [ite_eq_left hij] at hcov2
                have hr_mem : r ∈ ([2, 3, 4] : List ℕ) := by
                  rcases hr with rfl | rfl | rfl <;> simp
                have hcov3 := (List.all_eq_true.mp hcov2) r hr_mem
                rw [ite_eq_left (by simp [hrL, hal])] at hcov3
                -- Extract `(i, j, r, w1, w2) ∈ data.earIncompat`!
                have hex : ∃ w1 w2, (i.val, j.val, r, w1, w2) ∈ data.earIncompat := by
                  clear hea hcov hcov1 hcov2 hchk
                  generalize data.earIncompat = Lear at hcov3
                  induction Lear with
                  | nil => cases hcov3
                  | cons hd tl ih =>
                    rcases hd with ⟨a, b, t, w1, w2⟩
                    unfold hasEarWit at hcov3
                    split_ifs at hcov3 with hcond
                    · simp only [Bool.and_eq_true, beq_iff_eq] at hcond
                      rcases hcond with ⟨⟨rfl, rfl⟩, rfl⟩
                      exact ⟨w1, w2, List.mem_cons_self⟩
                    · obtain ⟨w1', w2', hm⟩ := ih hcov3
                      exact ⟨w1', w2', List.mem_cons_of_mem _ hm⟩
                obtain ⟨w1, w2, hmem_e⟩ := hex
                have hw : checkTwoShortPaths id.fixedAdj id.n id.c mv.val hv.val i.val j.val 1 r w1 w2 = true := by
                  clear hcov hcov1 hcov2 hchk
                  generalize data.earIncompat = Lear at hea hmem_e
                  induction Lear with
                  | nil => exact (List.not_mem_nil hmem_e).elim
                  | cons hd tl ih =>
                    rcases hd with ⟨a, b, t, x1, x2⟩
                    unfold checkSpokeEarList at hea
                    cases h1 : checkTwoShortPaths id.fixedAdj id.n id.c mv.val hv.val a b 1 t x1 x2 with
                    | false => rw [h1] at hea; cases hea
                    | true =>
                      rw [h1] at hea; dsimp only at hea
                      rcases List.mem_cons.mp hmem_e with hEq | htl
                      · injection hEq with ha hrest; injection hrest with hb hrest2
                        injection hrest2 with ht hrest3; injection hrest3 with hw1 hw2
                        subst ha; subst hb; subst ht; subst hw1; subst hw2; exact h1
                      · exact ih hea htl
                have htwo := HasTwoDisjointEarsOff.of_adj_and_ear hVS_sub
                  (mem_image.mpr ⟨mv, mem_univ _, rfl⟩) (mem_image.mpr ⟨hv, mem_univ _, rfl⟩) hsp hear
                exact checkTwoShortPaths_sound hsk.inj hsk.mem hsk.fixedAdj hnoLong hw htwo
            intro i j hij r hr hear
            rcases lt_or_gt_of_ne (fun h => hij (Fin.ext h)) with hlt | hgt
            · rw [Nat.min_eq_left (le_of_lt hlt), Nat.max_eq_right (le_of_lt hlt)]
              exact hear_ord i j hlt r hr hear
            · rw [Nat.min_eq_right (le_of_lt hgt), Nat.max_eq_left (le_of_lt hgt)]
              exact hear_ord j i hgt r hr hear.symm
  -- Dispatch all 18 spoke instances and unpack `isAllowedSpokeEar`!
  have hmain : edgeCountIn G ((skel4Nonports id φ).erase (φ hv)) ≤ (if id.c = 10 then 1 else 2) ∧
      ∀ i j : Fin id.n, i ≠ j → ∀ r : ℕ, (r = 2 ∨ r = 3 ∨ r = 4) →
        HasEarOff G B (univ.image φ) r (φ i) (φ j) →
        isAllowedSpokeEar id hv.val (min i.val j.val) (max i.val j.val) r = true := by
    have hmv_mem : mv.val ∈ id.mids := memNatList_iff_mem.mp hmv
    have hhv_mem : hv.val ∈ id.hubs := memNatList_iff_mem.mp hhv
    cases id
    · simp [Skel4Id.hubs] at hhv_mem
    · simp [Skel4Id.hubs] at hhv_mem
    · have hvEq : hv.val = 8 := by simp [Skel4Id.hubs] at hhv_mem; exact hhv_mem
      have mvCases : mv.val = 1 ∨ mv.val = 3 ∨ mv.val = 5 ∨ mv.val = 10 := by
        simp [Skel4Id.mids] at hmv_mem; exact hmv_mem
      rcases mvCases with hmv' | hmv' | hmv' | hmv'
      · exact hrun 1 8 0 skel4SpokeCert_2224_1_8 hmv' hvEq skel4SpokeCert_2224_1_8_ok (by decide)
      · exact hrun 3 8 0 skel4SpokeCert_2224_3_8 hmv' hvEq skel4SpokeCert_2224_3_8_ok (by decide)
      · exact hrun 5 8 0 skel4SpokeCert_2224_5_8 hmv' hvEq skel4SpokeCert_2224_5_8_ok (by decide)
      · exact hrun 10 8 1 skel4SpokeCert_2224_10_8 hmv' hvEq skel4SpokeCert_2224_10_8_ok (by decide)
    · simp [Skel4Id.hubs] at hhv_mem
    · simp [Skel4Id.hubs] at hhv_mem
    · have hvCases : hv.val = 8 ∨ hv.val = 9 := by simp [Skel4Id.hubs] at hhv_mem; exact hhv_mem
      have mvCases : mv.val = 1 ∨ mv.val = 3 ∨ mv.val = 5 ∨ mv.val = 11 := by
        simp [Skel4Id.mids] at hmv_mem; exact hmv_mem
      rcases hvCases with hvEq | hvEq <;> rcases mvCases with hmv' | hmv' | hmv' | hmv'
      · exact hrun 1 8 1 skel4SpokeCert_2225_1_8 hmv' hvEq skel4SpokeCert_2225_1_8_ok (by decide)
      · exact hrun 3 8 1 skel4SpokeCert_2225_3_8 hmv' hvEq skel4SpokeCert_2225_3_8_ok (by decide)
      · exact hrun 5 8 1 skel4SpokeCert_2225_5_8 hmv' hvEq skel4SpokeCert_2225_5_8_ok (by decide)
      · exact hrun 11 8 1 skel4SpokeCert_2225_11_8 hmv' hvEq skel4SpokeCert_2225_11_8_ok (by decide)
      · exact hrun 1 9 1 skel4SpokeCert_2225_1_9 hmv' hvEq skel4SpokeCert_2225_1_9_ok (by decide)
      · exact hrun 3 9 1 skel4SpokeCert_2225_3_9 hmv' hvEq skel4SpokeCert_2225_3_9_ok (by decide)
      · exact hrun 5 9 1 skel4SpokeCert_2225_5_9 hmv' hvEq skel4SpokeCert_2225_5_9_ok (by decide)
      · exact hrun 11 9 1 skel4SpokeCert_2225_11_9 hmv' hvEq skel4SpokeCert_2225_11_9_ok (by decide)
    · have hvEq : hv.val = 9 := by simp [Skel4Id.hubs] at hhv_mem; exact hhv_mem
      have mvCases : mv.val = 1 ∨ mv.val = 3 ∨ mv.val = 11 := by simp [Skel4Id.mids] at hmv_mem; exact hmv_mem
      rcases mvCases with hmv' | hmv' | hmv'
      · exact hrun 1 9 1 skel4SpokeCert_2234_1_9 hmv' hvEq skel4SpokeCert_2234_1_9_ok (by decide)
      · exact hrun 3 9 1 skel4SpokeCert_2234_3_9 hmv' hvEq skel4SpokeCert_2234_3_9_ok (by decide)
      · exact hrun 11 9 1 skel4SpokeCert_2234_11_9 hmv' hvEq skel4SpokeCert_2234_11_9_ok (by decide)
    · have hvEq : hv.val = 9 := by simp [Skel4Id.hubs] at hhv_mem; exact hhv_mem
      have mvCases : mv.val = 1 ∨ mv.val = 6 ∨ mv.val = 11 := by simp [Skel4Id.mids] at hmv_mem; exact hmv_mem
      rcases mvCases with hmv' | hmv' | hmv'
      · exact hrun 1 9 1 skel4SpokeCert_2324_1_9 hmv' hvEq skel4SpokeCert_2324_1_9_ok (by decide)
      · exact hrun 6 9 1 skel4SpokeCert_2324_6_9 hmv' hvEq skel4SpokeCert_2324_6_9_ok (by decide)
      · exact hrun 11 9 1 skel4SpokeCert_2324_11_9 hmv' hvEq skel4SpokeCert_2324_11_9_ok (by decide)
    · simp [Skel4Id.hubs] at hhv_mem
  refine ⟨hmain.1, fun i j hij r hr hear => ?_⟩
  have hal := hmain.2 i j hij r hr hear
  set a := min i.val j.val
  set b := max i.val j.val
  have hab_cases : (a = i.val ∧ b = j.val) ∨ (a = j.val ∧ b = i.val) := by
    rcases le_total i.val j.val with hle | hle
    · exact Or.inl ⟨Nat.min_eq_left hle, Nat.max_eq_right hle⟩
    · exact Or.inr ⟨Nat.min_eq_right hle, Nat.max_eq_left hle⟩
  unfold isAllowedSpokeEar at hal
  have hr3 : r ≤ 3 := by
    by_contra hgt
    rw [ite_eq_left (by omega)] at hal
    cases hal
  rw [ite_eq_right (by omega)] at hal
  dsimp only at hal
  refine ⟨hr3, ?_, ?_⟩
  · intro hiI hjI
    have haI : (!memNatList a id.ports) = true := by rcases hab_cases with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1] <;> assumption
    have hbI : (!memNatList b id.ports) = true := by rcases hab_cases with ⟨_, h2⟩ | ⟨_, h2⟩ <;> rw [h2] <;> assumption
    rw [ite_eq_left (by simp [haI, hbI])] at hal
    have hr2 : r = 2 := by
      by_contra hne
      rw [ite_eq_left (by simp [hne])] at hal
      cases hal
    rw [ite_eq_right (by simp [hr2])] at hal
    have hab_h : a = hv.val ∨ b = hv.val := by
      by_contra hnh
      push Not at hnh
      rw [ite_eq_left (by simp [hnh.1, hnh.2])] at hal
      cases hal
    rw [ite_eq_right (by rcases hab_h with h | h <;> simp [h])] at hal
    have hij_h : i = hv ∨ j = hv := by
      rcases hab_cases with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hab_h with hh | hh
      · exact Or.inl (Fin.ext (h1.symm.trans hh))
      · exact Or.inr (Fin.ext (h2.symm.trans hh))
      · exact Or.inr (Fin.ext (h1.symm.trans hh))
      · exact Or.inl (Fin.ext (h2.symm.trans hh))
    refine ⟨hij_h, hr2, fun hid => ?_⟩
    subst hid; rw [ite_eq_left (by decide)] at hal
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hal
    rcases hal with ⟨⟨hh, ha8⟩, hb10⟩ | ⟨⟨hh, ha7⟩, hb9⟩
    · left; refine ⟨hh, ?_⟩
      rcases hab_cases with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨h1.symm.trans ha8, h2.symm.trans hb10⟩
      · exact Or.inr ⟨h2.symm.trans hb10, h1.symm.trans ha8⟩
    · right; refine ⟨hh, ?_⟩
      rcases hab_cases with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨h1.symm.trans ha7, h2.symm.trans hb9⟩
      · exact Or.inr ⟨h2.symm.trans hb9, h1.symm.trans ha7⟩
  · intro hrEq hor
    have hab_or : (!memNatList a id.ports) = true ∨ (!memNatList b id.ports) = true := by
      rcases hab_cases with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hor with h | h
      · exact Or.inl (h1.symm ▸ h)
      · exact Or.inr (h2.symm ▸ h)
      · exact Or.inr (h2.symm ▸ h)
      · exact Or.inl (h1.symm ▸ h)
    have hnot_both : ¬ ((!memNatList a id.ports) = true ∧ (!memNatList b id.ports) = true) := by
      rintro ⟨haI, hbI⟩
      rw [ite_eq_left (by simp [haI, hbI]), ite_eq_left (by simp [hrEq])] at hal
      cases hal
    rw [ite_eq_right (by simp only [Bool.and_eq_true]; exact hnot_both)] at hal
    rw [ite_eq_left (by simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true]; exact ⟨hrEq, hab_or⟩)] at hal
    have hcond_b : ((!memNatList a id.ports && a == hv.val && !(!memNatList b id.ports)) ||
        (!memNatList b id.ports && b == hv.val && !(!memNatList a id.ports))) = true := by
      cases hc : ((!memNatList a id.ports && a == hv.val && !(!memNatList b id.ports)) ||
          (!memNatList b id.ports && b == hv.val && !(!memNatList a id.ports))) with
      | true => rfl
      | false =>
        rw [hc] at hal
        rw [ite_eq_left (by decide)] at hal
        cases hal
    have hcond : ((!memNatList a id.ports) = true ∧ a = hv.val ∧ memNatList b id.ports = true) ∨
        ((!memNatList b id.ports) = true ∧ b = hv.val ∧ memNatList a id.ports = true) := by
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Bool.not_not] at hcond_b
      rcases hcond_b with ⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩
      · exact Or.inl ⟨h1, h2, h3⟩
      · exact Or.inr ⟨h1, h2, h3⟩
    rw [hcond_b] at hal
    rw [ite_eq_right (by decide)] at hal
    refine ⟨?_, fun hid => ?_⟩
    · rcases hab_cases with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hcond with ⟨hc1, hc2, hc3⟩ | ⟨hc1, hc2, hc3⟩
      · exact Or.inl ⟨h1 ▸ hc1, Fin.ext (h1.symm.trans hc2), h2 ▸ hc3⟩
      · exact Or.inr ⟨h2 ▸ hc1, Fin.ext (h2.symm.trans hc2), h1 ▸ hc3⟩
      · exact Or.inr ⟨h1 ▸ hc1, Fin.ext (h1.symm.trans hc2), h2 ▸ hc3⟩
      · exact Or.inl ⟨h2 ▸ hc1, Fin.ext (h2.symm.trans hc2), h1 ▸ hc3⟩
    · subst hid; rw [ite_eq_left (by decide)] at hal
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hal
      rcases hal with ⟨⟨hh, ha0⟩, hb8⟩ | ⟨⟨hh, ha6⟩, hb9⟩
      · left; refine ⟨hh, ?_⟩
        rcases hab_cases with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨h1.symm.trans ha0, h2.symm.trans hb8⟩
        · exact Or.inr ⟨h2.symm.trans hb8, h1.symm.trans ha0⟩
      · right; refine ⟨hh, ?_⟩
        rcases hab_cases with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨h1.symm.trans ha6, h2.symm.trans hb9⟩
        · exact Or.inr ⟨h2.symm.trans hb9, h1.symm.trans ha6⟩

/-! ### Cycle Canonicalization into the 13 Contact Skeletons -/

private lemma short_cycle_rotate [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {c : ℕ} (hc : 3 ≤ c)
    {v : Fin c → V} (hinj : Function.Injective v) (hmem : ∀ i, v i ∈ B)
    (hadj : ∀ i : Fin c, G.Adj (v i) (v ⟨(i.val + 1) % c, Nat.mod_lt _ (by omega)⟩))
    (r : ℕ) :
    let v' : Fin c → V := fun i => v ⟨(r + i.val) % c, Nat.mod_lt _ (by omega)⟩
    Function.Injective v' ∧ (∀ i, v' i ∈ B) ∧
    (∀ i : Fin c, G.Adj (v' i) (v' ⟨(i.val + 1) % c, Nat.mod_lt _ (by omega)⟩)) ∧
    univ.image v' = univ.image v := by
  intro v'
  have hsub : ∀ a b : ℕ, a < c → b < c → (r % c + a) % c = (r % c + b) % c → a = b := by
    intro a b ha hb hEq
    have hr := Nat.mod_lt r (by omega : 0 < c)
    set r0 := r % c
    by_cases c1 : r0 + a < c <;> by_cases c2 : r0 + b < c
    · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_of_lt c2] at hEq; omega
    · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hEq; omega
    · rw [Nat.mod_eq_of_lt c2, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hEq; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hEq; omega
  have hinj' : Function.Injective v' := by
    intro i j hEq
    have hv := congrArg Fin.val (hinj hEq); dsimp only at hv
    rw [← Nat.mod_add_mod r c i.val, ← Nat.mod_add_mod r c j.val] at hv
    exact Fin.ext (hsub i.val j.val i.isLt j.isLt hv)
  refine ⟨hinj', fun i => hmem _, ?_, ?_⟩
  · intro i
    let idx : Fin c := ⟨(r + i.val) % c, Nat.mod_lt _ (by omega)⟩
    have hst := hadj idx
    have hnext : (⟨(idx.val + 1) % c, Nat.mod_lt _ (by omega)⟩ : Fin c) =
        ⟨(r + (i.val + 1) % c) % c, Nat.mod_lt _ (by omega)⟩ := by
      apply Fin.ext; dsimp only [idx]; rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
    dsimp only [v']; rw [← hnext]; exact hst
  · ext x; simp only [mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨_, rfl⟩
    · rintro ⟨j, rfl⟩
      refine ⟨⟨(j.val + c - r % c) % c, Nat.mod_lt _ (by omega)⟩, ?_⟩
      dsimp only [v']; congr 1; apply Fin.ext; dsimp only
      rw [← Nat.mod_add_mod r c _, Nat.add_mod_mod]
      have hr := Nat.mod_lt r (by omega : 0 < c); have hj := j.isLt
      rw [show r % c + (j.val + c - r % c) = j.val + c by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hj]

private lemma short_cycle_reflect [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {c : ℕ} (hc : 3 ≤ c)
    {v : Fin c → V} (hinj : Function.Injective v) (hmem : ∀ i, v i ∈ B)
    (hadj : ∀ i : Fin c, G.Adj (v i) (v ⟨(i.val + 1) % c, Nat.mod_lt _ (by omega)⟩)) :
    let v' : Fin c → V := fun i => v ⟨(c - i.val) % c, Nat.mod_lt _ (by omega)⟩
    Function.Injective v' ∧ (∀ i, v' i ∈ B) ∧
    (∀ i : Fin c, G.Adj (v' i) (v' ⟨(i.val + 1) % c, Nat.mod_lt _ (by omega)⟩)) ∧
    univ.image v' = univ.image v := by
  intro v'
  have hval : ∀ i : Fin c, (c - i.val) % c = if i.val = 0 then 0 else c - i.val := fun i => by
    split_ifs with h0
    · rw [h0, Nat.sub_zero, Nat.mod_self]
    · exact Nat.mod_eq_of_lt (by have := i.isLt; omega)
  have hinj' : Function.Injective v' := by
    intro i j hEq
    have hv := congrArg Fin.val (hinj hEq); dsimp only at hv
    rw [hval i, hval j] at hv
    have hi := i.isLt; have hj := j.isLt
    split_ifs at hv <;> exact Fin.ext (by omega)
  refine ⟨hinj', fun i => hmem _, ?_, ?_⟩
  · intro i
    have hi := i.isLt
    let next : Fin c := ⟨(i.val + 1) % c, Nat.mod_lt _ (by omega)⟩
    let j : Fin c := ⟨(c - next.val) % c, Nat.mod_lt _ (by omega)⟩
    have hst := (hadj j).symm
    have hEq : (⟨(j.val + 1) % c, Nat.mod_lt _ (by omega)⟩ : Fin c) =
        ⟨(c - i.val) % c, Nat.mod_lt _ (by omega)⟩ := by
      apply Fin.ext; dsimp only [j, next]
      by_cases hlast : i.val + 1 < c
      · rw [Nat.mod_eq_of_lt hlast, Nat.mod_eq_of_lt (by omega : c - (i.val + 1) < c),
            show c - (i.val + 1) + 1 = c - i.val by omega]
      · rw [show i.val + 1 = c by omega, Nat.mod_self, Nat.sub_zero, Nat.mod_self, Nat.zero_add,
            Nat.mod_eq_of_lt (by omega : 1 < c), show c - i.val = 1 by omega,
            Nat.mod_eq_of_lt (by omega : 1 < c)]
    rw [hEq] at hst; exact hst
  · ext x; simp only [mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨_, rfl⟩
    · rintro ⟨j, rfl⟩
      refine ⟨⟨(c - j.val) % c, Nat.mod_lt _ (by omega)⟩, ?_⟩
      dsimp only [v']; congr 1; apply Fin.ext; dsimp only; rw [hval j]
      by_cases hj0 : j.val = 0
      · rw [ite_eq_left hj0, Nat.sub_zero, Nat.mod_self, hj0]
      · rw [ite_eq_right hj0, Nat.sub_sub_self (by have := j.isLt; omega), Nat.mod_eq_of_lt j.isLt]

private theorem canonical_skel4_exists :
    ∀ c : ℕ, 8 ≤ c → c ≤ 11 →
      ∀ m0 m1 m2 m3 : ℕ,
        m0 < m1 → m1 < m2 → m2 < m3 → m3 < c →
        2 ≤ m1 - m0 → 2 ≤ m2 - m1 → 2 ≤ m3 - m2 → 2 ≤ c + m0 - m3 →
        ∃ (id : Skel4Id) (r : ℕ) (rev : Bool),
          id.c = c ∧ r < c ∧
          ∀ p ∈ id.ports,
            (let idx := if rev then (r + (c - p) % c) % c else (r + p) % c
             idx = m0 ∨ idx = m1 ∨ idx = m2 ∨ idx = m3) := by
  intro c hc1 hc2 m0 m1 m2 m3 h01 h12 h23 h3c hg0 hg1 hg2 hg3
  have hchk : (List.range c).all (fun d1 => (List.range c).all (fun d2 =>
    (List.range c).all (fun d3 =>
      if 2 ≤ d1 && 2 ≤ d2 - d1 && 2 ≤ d3 - d2 && 2 ≤ c - d3 && d1 < d2 && d2 < d3 then
        ([Skel4Id.w2222, .w2223, .w2224, .w2233, .w2323, .w2225, .w2234, .w2324, .w2333] : List Skel4Id).any
          (fun id => id.c == c && (List.range id.c).any (fun r0 => [false, true].any (fun rev =>
            id.ports.all (fun p =>
              let idx := if rev then (r0 + (id.c - p) % id.c) % id.c else (r0 + p) % id.c
              idx == 0 || idx == d1 || idx == d2 || idx == d3))))
      else true))) = true := by
    interval_cases c <;> decide
  set d1 := m1 - m0
  set d2 := m2 - m0
  set d3 := m3 - m0
  have h1 := list_all_range_short hchk (q := d1) (by omega)
  have h2 := list_all_range_short h1 (q := d2) (by omega)
  have h3 := list_all_range_short h2 (q := d3) (by omega)
  rw [ite_eq_left (by
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩, by omega⟩, by omega⟩)] at h3
  obtain ⟨id, _, h5⟩ := List.any_eq_true.mp h3
  obtain ⟨hidc, h6⟩ := Bool.and_eq_true_iff.mp h5
  have hidc' : id.c = c := beq_iff_eq.mp hidc
  obtain ⟨r0, hr0, h7⟩ := List.any_eq_true.mp h6
  obtain ⟨rev, _, h8⟩ := List.any_eq_true.mp h7
  have hr0_lt : r0 < c := by rw [← hidc']; exact List.mem_range.mp hr0
  refine ⟨id, (m0 + r0) % c, rev, hidc', Nat.mod_lt _ (by omega), fun p hp => ?_⟩
  have hp' := (List.all_eq_true.mp h8) p hp
  rw [hidc'] at hp'
  simp only [Bool.or_eq_true, beq_iff_eq] at hp'
  have hshift : ∀ t : ℕ, ((m0 + r0) % c + t) % c = (m0 + (r0 + t) % c) % c := fun t => by
    rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
  cases rev <;> simp only [Bool.false_eq_true, ↓reduceIte] at hp' ⊢
  · rw [hshift p]
    rcases hp' with ((h | h) | h) | h <;> rw [h]
    · left; exact Nat.mod_eq_of_lt (by omega)
    · right; left; rw [show m0 + d1 = m1 by omega]; exact Nat.mod_eq_of_lt (by omega)
    · right; right; left; rw [show m0 + d2 = m2 by omega]; exact Nat.mod_eq_of_lt (by omega)
    · right; right; right; rw [show m0 + d3 = m3 by omega]; exact Nat.mod_eq_of_lt (by omega)
  · rw [hshift ((c - p) % c)]
    rcases hp' with ((h | h) | h) | h <;> rw [h]
    · left; exact Nat.mod_eq_of_lt (by omega)
    · right; left; rw [show m0 + d1 = m1 by omega]; exact Nat.mod_eq_of_lt (by omega)
    · right; right; left; rw [show m0 + d2 = m2 by omega]; exact Nat.mod_eq_of_lt (by omega)
    · right; right; right; rw [show m0 + d3 = m3 by omega]; exact Nat.mod_eq_of_lt (by omega)

private theorem canonical_skel3_exists :
    ∀ c : ℕ, 9 ≤ c → c ≤ 11 →
      ∀ m0 m1 m2 : ℕ,
        m0 < m1 → m1 < m2 → m2 < c →
        3 ≤ m1 - m0 → 3 ≤ m2 - m1 → 3 ≤ c + m0 - m2 →
        ∃ (id : Skel3Id) (r : ℕ) (rev : Bool),
          id.c = c ∧ r < c ∧
          ∀ p ∈ id.ports,
            (let idx := if rev then (r + (c - p) % c) % c else (r + p) % c
             idx = m0 ∨ idx = m1 ∨ idx = m2) := by
  intro c hc1 hc2 m0 m1 m2 h01 h12 h2c hg0 hg1 hg2
  have hchk : (List.range c).all (fun d1 => (List.range c).all (fun d2 =>
      if 3 ≤ d1 && 3 ≤ d2 - d1 && 3 ≤ c - d2 && d1 < d2 then
        ([Skel3Id.w333, .w334, .w335, .w344] : List Skel3Id).any
          (fun id => id.c == c && (List.range id.c).any (fun r0 => [false, true].any (fun rev =>
            id.ports.all (fun p =>
              let idx := if rev then (r0 + (id.c - p) % id.c) % id.c else (r0 + p) % id.c
              idx == 0 || idx == d1 || idx == d2))))
      else true)) = true := by
    interval_cases c <;> decide
  set d1 := m1 - m0
  set d2 := m2 - m0
  have h1 := list_all_range_short hchk (q := d1) (by omega)
  have h2 := list_all_range_short h1 (q := d2) (by omega)
  rw [ite_eq_left (by
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩)] at h2
  obtain ⟨id, _, h4⟩ := List.any_eq_true.mp h2
  obtain ⟨hidc, h5⟩ := Bool.and_eq_true_iff.mp h4
  have hidc' : id.c = c := beq_iff_eq.mp hidc
  obtain ⟨r0, hr0, h6⟩ := List.any_eq_true.mp h5
  obtain ⟨rev, _, h7⟩ := List.any_eq_true.mp h6
  have hr0_lt : r0 < c := by rw [← hidc']; exact List.mem_range.mp hr0
  refine ⟨id, (m0 + r0) % c, rev, hidc', Nat.mod_lt _ (by omega), fun p hp => ?_⟩
  have hp' := (List.all_eq_true.mp h7) p hp
  rw [hidc'] at hp'
  simp only [Bool.or_eq_true, beq_iff_eq] at hp'
  have hshift : ∀ t : ℕ, ((m0 + r0) % c + t) % c = (m0 + (r0 + t) % c) % c := fun t => by
    rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
  cases rev <;> simp only [Bool.false_eq_true, ↓reduceIte] at hp' ⊢
  · rw [hshift p]
    rcases hp' with (h | h) | h <;> rw [h]
    · left; exact Nat.mod_eq_of_lt (by omega)
    · right; left; rw [show m0 + d1 = m1 by omega]; exact Nat.mod_eq_of_lt (by omega)
    · right; right; rw [show m0 + d2 = m2 by omega]; exact Nat.mod_eq_of_lt (by omega)
  · rw [hshift ((c - p) % c)]
    rcases hp' with (h | h) | h <;> rw [h]
    · left; exact Nat.mod_eq_of_lt (by omega)
    · right; left; rw [show m0 + d1 = m1 by omega]; exact Nat.mod_eq_of_lt (by omega)
    · right; right; rw [show m0 + d2 = m2 by omega]; exact Nat.mod_eq_of_lt (by omega)

/-- **Section 10.6 Four-Mark Canonicalization:**
    Any `c`-cycle (`8 ≤ c ≤ 11`) with an outside vertex `x` adjacent to 4 ports of gaps `≥ 2`
    rotates/reflects to an embedding `IsSkel4 G B id φ` preserving the cycle vertex set, port set, and `x`. -/
theorem exists_skel4_of_four_ports [DecidableEq V] {G : SimpleGraph V} {B : Finset V}
    {c : ℕ} (hc1 : 8 ≤ c) (hc2 : c ≤ 11)
    {cyc : Fin c → V} (hcyc_inj : Function.Injective cyc) (hcyc_mem : ∀ i, cyc i ∈ B)
    (hcyc_adj : ∀ i : Fin c, G.Adj (cyc i) (cyc ⟨(i.val + 1) % c, Nat.mod_lt _ (by omega)⟩))
    {x : V} (hxB : x ∈ B) (hxOff : x ∉ univ.image cyc)
    {m0 m1 m2 m3 : Fin c}
    (h01 : m0.val < m1.val) (h12 : m1.val < m2.val) (h23 : m2.val < m3.val)
    (hg0 : 2 ≤ m1.val - m0.val) (hg1 : 2 ≤ m2.val - m1.val)
    (hg2 : 2 ≤ m3.val - m2.val) (hg3 : 2 ≤ c + m0.val - m3.val)
    (ha0 : G.Adj x (cyc m0)) (ha1 : G.Adj x (cyc m1))
    (ha2 : G.Adj x (cyc m2)) (ha3 : G.Adj x (cyc m3)) :
    ∃ (id : Skel4Id) (φ : Fin id.n → V),
      id.c = c ∧ IsSkel4 G B id φ ∧
      univ.image φ = insert x (univ.image cyc) ∧
      ((univ.filter fun i : Fin id.n => memNatList i.val id.ports = true).image φ =
        {cyc m0, cyc m1, cyc m2, cyc m3}) ∧
      φ ⟨id.c, by simp [Skel4Id.n]⟩ = x := by
  obtain ⟨id, r, rev, hidc, hrc, hports⟩ :=
    canonical_skel4_exists c hc1 hc2 m0.val m1.val m2.val m3.val h01 h12 h23 m3.isLt hg0 hg1 hg2 hg3
  obtain ⟨hrot_inj, hrot_mem, hrot_adj, hrot_img⟩ := short_cycle_rotate (by omega) hcyc_inj hcyc_mem hcyc_adj r
  let cyc1 : Fin c → V := fun i => cyc ⟨(r + i.val) % c, Nat.mod_lt _ (by omega)⟩
  obtain ⟨href_inj, href_mem, href_adj, href_img⟩ := short_cycle_reflect (by omega) hrot_inj hrot_mem hrot_adj
  let cyc' : Fin c → V := if rev then fun i => cyc1 ⟨(c - i.val) % c, Nat.mod_lt _ (by omega)⟩ else cyc1
  have hcyc'_inj : Function.Injective cyc' := by dsimp only [cyc']; cases rev <;> [exact hrot_inj; exact href_inj]
  have hcyc'_mem : ∀ i, cyc' i ∈ B := by dsimp only [cyc']; cases rev <;> [exact hrot_mem; exact href_mem]
  have hcyc'_adj : ∀ i : Fin c, G.Adj (cyc' i) (cyc' ⟨(i.val + 1) % c, Nat.mod_lt _ (by omega)⟩) := by
    dsimp only [cyc']; cases rev <;> [exact hrot_adj; exact href_adj]
  have hcyc'_img : univ.image cyc' = univ.image cyc := by
    dsimp only [cyc']; cases rev <;> [exact hrot_img; exact href_img.trans hrot_img]
  let φ : Fin id.n → V := fun i => if hi : i.val < id.c then cyc' ⟨i.val, by omega⟩ else x
  have hφ_inj : Function.Injective φ := by
    intro a b hEq; dsimp only [φ] at hEq
    by_cases ha : a.val < id.c <;> by_cases hb : b.val < id.c
    · rw [dite_eq_left ha, dite_eq_left hb] at hEq
      have h := congrArg Fin.val (hcyc'_inj hEq); dsimp only at h; exact Fin.ext h
    · rw [dite_eq_left ha, dite_eq_right hb] at hEq
      exact (hxOff (by rw [← hcyc'_img, ← hEq]; exact mem_image.mpr ⟨_, mem_univ _, rfl⟩)).elim
    · rw [dite_eq_right ha, dite_eq_left hb] at hEq
      exact (hxOff (by rw [← hcyc'_img, hEq]; exact mem_image.mpr ⟨_, mem_univ _, rfl⟩)).elim
    · have ha' := a.isLt; have hb' := b.isLt; simp [Skel4Id.n] at ha' hb'; exact Fin.ext (by omega)
  have hport_lt_all : ∀ p ∈ id.ports, p < id.c := by cases id <;> decide
  have hport_mem : ∀ p, memNatList p id.ports = true →
      ∃ (hp_lt : p < id.c), G.Adj x (cyc' ⟨p, by omega⟩) := by
    intro p hp
    have hp_in : p ∈ id.ports := memNatList_iff_mem.mp hp
    have hp_lt : p < id.c := hport_lt_all p hp_in
    have hidx := hports p hp_in
    refine ⟨hp_lt, ?_⟩
    have hcyc'_val : cyc' ⟨p, by omega⟩ =
        cyc ⟨if rev then (r + (c - p) % c) % c else (r + p) % c,
          by cases rev <;> exact Nat.mod_lt _ (by omega)⟩ := by
      cases rev <;> rfl
    rw [hcyc'_val]
    rcases hidx with h | h | h | h
    · convert ha0 using 2 <;> exact Fin.ext h
    · convert ha1 using 2 <;> exact Fin.ext h
    · convert ha2 using 2 <;> exact Fin.ext h
    · convert ha3 using 2 <;> exact Fin.ext h
  have hsk : IsSkel4 G B id φ := by
    refine ⟨hφ_inj, fun i => by dsimp only [φ]; split_ifs; exact hcyc'_mem _; exact hxB, ?_⟩
    intro a b hadj_b
    unfold Skel4Id.fixedAdj at hadj_b; dsimp only at hadj_b
    cases hcs : isCycleStepFast id.c a.val b.val with
    | true =>
      unfold isCycleStepFast at hcs
      cases ha' : Nat.ble (Nat.add a.val 1) id.c with
      | false => rw [ha'] at hcs; cases hcs
      | true =>
        rw [ha'] at hcs; dsimp only at hcs
        cases hb' : Nat.ble (Nat.add b.val 1) id.c with
        | false => rw [hb'] at hcs; cases hcs
        | true =>
          rw [hb'] at hcs; dsimp only at hcs
          have hal : a.val < id.c := by have := Nat.le_of_ble_eq_true ha'; rw [nat_add_eq] at this; omega
          have hbl : b.val < id.c := by have := Nat.le_of_ble_eq_true hb'; rw [nat_add_eq] at this; omega
          dsimp only [φ]; rw [dite_eq_left hal, dite_eq_left hbl]
          have hstep : (a.val + 1) % c = b.val ∨ (b.val + 1) % c = a.val := by
            cases hm1 : Nat.beq (match Nat.beq (Nat.add a.val 1) id.c with | true => 0 | false => Nat.add a.val 1) b.val with
            | true =>
              left; have h1 := Nat.eq_of_beq_eq_true hm1
              cases hc1' : Nat.beq (Nat.add a.val 1) id.c with
              | true => rw [hc1'] at h1; dsimp only at h1; have htop := Nat.eq_of_beq_eq_true hc1'; rw [nat_add_eq] at htop; rw [show a.val + 1 = c by omega, Nat.mod_self]; exact h1
              | false => rw [hc1'] at h1; dsimp only at h1; have hne := nat_ne_of_beq_false hc1'; rw [nat_add_eq] at h1 hne; rw [Nat.mod_eq_of_lt (by omega)]; exact h1
            | false =>
              rw [hm1] at hcs; dsimp only at hcs; right; have h2 := Nat.eq_of_beq_eq_true hcs
              cases hc2' : Nat.beq (Nat.add b.val 1) id.c with
              | true => rw [hc2'] at h2; dsimp only at h2; have htop := Nat.eq_of_beq_eq_true hc2'; rw [nat_add_eq] at htop; rw [show b.val + 1 = c by omega, Nat.mod_self]; exact h2
              | false => rw [hc2'] at h2; dsimp only at h2; have hne := nat_ne_of_beq_false hc2'; rw [nat_add_eq] at h2 hne; rw [Nat.mod_eq_of_lt (by omega)]; exact h2
          rcases hstep with h1 | h2
          · convert hcyc'_adj ⟨a.val, by omega⟩ using 2 <;> exact Fin.ext h1.symm
          · convert (hcyc'_adj ⟨b.val, by omega⟩).symm using 2 <;> exact Fin.ext h2.symm
    | false =>
      rw [hcs] at hadj_b; dsimp only at hadj_b
      cases hac : Nat.beq a.val id.c with
      | true =>
        rw [hac] at hadj_b; dsimp only at hadj_b
        have haEq : a.val = id.c := Nat.eq_of_beq_eq_true hac
        obtain ⟨hbl, hadj_x⟩ := hport_mem b.val hadj_b
        dsimp only [φ]; rw [dite_eq_right (by omega), dite_eq_left hbl]; exact hadj_x
      | false =>
        rw [hac] at hadj_b; dsimp only at hadj_b
        cases hbc : Nat.beq b.val id.c with
        | false => rw [hbc] at hadj_b; cases hadj_b
        | true =>
          rw [hbc] at hadj_b; dsimp only at hadj_b
          have hbEq : b.val = id.c := Nat.eq_of_beq_eq_true hbc
          obtain ⟨hal, hadj_x⟩ := hport_mem a.val hadj_b
          dsimp only [φ]; rw [dite_eq_left hal, dite_eq_right (by omega)]; exact hadj_x.symm
  have himg : univ.image φ = insert x (univ.image cyc) := by
    rw [← hcyc'_img]; ext z; simp only [mem_image, mem_univ, true_and, mem_insert]
    constructor
    · rintro ⟨i, rfl⟩; dsimp only [φ]; split_ifs with hi
      · exact Or.inr ⟨⟨i.val, by omega⟩, rfl⟩
      · exact Or.inl rfl
    · rintro (rfl | ⟨j, rfl⟩)
      · exact ⟨⟨id.c, by simp [Skel4Id.n]⟩, by dsimp only [φ]; rw [dite_eq_right (by omega)]⟩
      · exact ⟨⟨j.val, by simp [Skel4Id.n]; omega⟩, by dsimp only [φ]; rw [dite_eq_left (by omega)]⟩
  have hports_eq : (univ.filter fun i : Fin id.n => memNatList i.val id.ports = true).image φ =
      {cyc m0, cyc m1, cyc m2, cyc m3} := by
    have hsub : (univ.filter fun i : Fin id.n => memNatList i.val id.ports = true).image φ ⊆
        {cyc m0, cyc m1, cyc m2, cyc m3} := by
      intro z hz
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hz
      have hip := (mem_filter.mp hi).2
      have hi_in : i.val ∈ id.ports := memNatList_iff_mem.mp hip
      have hi_lt : i.val < id.c := hport_lt_all i.val hi_in
      have hidx := hports i.val hi_in
      dsimp only [φ]; rw [dite_eq_left hi_lt]
      have hval : cyc' ⟨i.val, by omega⟩ =
          cyc ⟨if rev then (r + (c - i.val) % c) % c else (r + i.val) % c,
            by cases rev <;> exact Nat.mod_lt _ (by omega)⟩ := by cases rev <;> rfl
      rw [hval]
      simp only [mem_insert, mem_singleton]
      rcases hidx with h | h | h | h
      · exact Or.inl (congrArg cyc (Fin.ext h))
      · exact Or.inr (Or.inl (congrArg cyc (Fin.ext h)))
      · exact Or.inr (Or.inr (Or.inl (congrArg cyc (Fin.ext h))))
      · exact Or.inr (Or.inr (Or.inr (congrArg cyc (Fin.ext h))))
    have hc1' : ((univ.filter fun i : Fin id.n => memNatList i.val id.ports = true).image φ).card = 4 := by
      rw [card_image_of_injective _ hφ_inj]
      cases id <;> decide
    have hc2' : ({cyc m0, cyc m1, cyc m2, cyc m3} : Finset V).card ≤ 4 := by
      calc ({cyc m0, cyc m1, cyc m2, cyc m3} : Finset V).card ≤ ({cyc m1, cyc m2, cyc m3} : Finset V).card + 1 := card_insert_le _ _
        _ ≤ ({cyc m2, cyc m3} : Finset V).card + 1 + 1 := by have := card_insert_le (cyc m1) {cyc m2, cyc m3}; omega
        _ ≤ ({cyc m3} : Finset V).card + 1 + 1 + 1 := by have := card_insert_le (cyc m2) {cyc m3}; omega
        _ = 4 := by simp
    exact eq_of_subset_of_card_le hsub (by omega)
  exact ⟨id, φ, hidc, hsk, himg, hports_eq, by dsimp only [φ]; rw [dite_eq_right (by omega)]⟩

/-- **Section 10.6 Three-Mark Canonicalization:**
    Any `c`-cycle (`9 ≤ c ≤ 11`) with an outside edge `G.Adj x y` whose endpoints both see 3 ports
    of gaps `≥ 3` rotates/reflects to an embedding `IsSkel3 G B id φ`. -/
theorem exists_skel3_of_three_ports [DecidableEq V] {G : SimpleGraph V} {B : Finset V}
    {c : ℕ} (hc1 : 9 ≤ c) (hc2 : c ≤ 11)
    {cyc : Fin c → V} (hcyc_inj : Function.Injective cyc) (hcyc_mem : ∀ i, cyc i ∈ B)
    (hcyc_adj : ∀ i : Fin c, G.Adj (cyc i) (cyc ⟨(i.val + 1) % c, Nat.mod_lt _ (by omega)⟩))
    {x y : V} (hxB : x ∈ B) (hyB : y ∈ B) (hxOff : x ∉ univ.image cyc) (hyOff : y ∉ univ.image cyc)
    (hxy : G.Adj x y)
    {m0 m1 m2 : Fin c}
    (h01 : m0.val < m1.val) (h12 : m1.val < m2.val)
    (hg0 : 3 ≤ m1.val - m0.val) (hg1 : 3 ≤ m2.val - m1.val) (hg2 : 3 ≤ c + m0.val - m2.val)
    (hxa0 : G.Adj x (cyc m0)) (hxa1 : G.Adj x (cyc m1)) (hxa2 : G.Adj x (cyc m2))
    (hya0 : G.Adj y (cyc m0)) (hya1 : G.Adj y (cyc m1)) (hya2 : G.Adj y (cyc m2)) :
    ∃ (id : Skel3Id) (φ : Fin id.n → V),
      id.c = c ∧ IsSkel3 G B id φ ∧
      univ.image φ = insert x (insert y (univ.image cyc)) ∧
      ((univ.filter fun i : Fin id.n => memNatList i.val id.ports = true).image φ =
        {cyc m0, cyc m1, cyc m2}) ∧
      φ ⟨id.c, by simp [Skel3Id.n]⟩ = x ∧ φ ⟨id.c + 1, by simp [Skel3Id.n]⟩ = y := by
  obtain ⟨id, r, rev, hidc, hrc, hports⟩ :=
    canonical_skel3_exists c hc1 hc2 m0.val m1.val m2.val h01 h12 m2.isLt hg0 hg1 hg2
  obtain ⟨hrot_inj, hrot_mem, hrot_adj, hrot_img⟩ := short_cycle_rotate (by omega) hcyc_inj hcyc_mem hcyc_adj r
  let cyc1 : Fin c → V := fun i => cyc ⟨(r + i.val) % c, Nat.mod_lt _ (by omega)⟩
  obtain ⟨href_inj, href_mem, href_adj, href_img⟩ := short_cycle_reflect (by omega) hrot_inj hrot_mem hrot_adj
  let cyc' : Fin c → V := if rev then fun i => cyc1 ⟨(c - i.val) % c, Nat.mod_lt _ (by omega)⟩ else cyc1
  have hcyc'_inj : Function.Injective cyc' := by dsimp only [cyc']; cases rev <;> [exact hrot_inj; exact href_inj]
  have hcyc'_mem : ∀ i, cyc' i ∈ B := by dsimp only [cyc']; cases rev <;> [exact hrot_mem; exact href_mem]
  have hcyc'_adj : ∀ i : Fin c, G.Adj (cyc' i) (cyc' ⟨(i.val + 1) % c, Nat.mod_lt _ (by omega)⟩) := by
    dsimp only [cyc']; cases rev <;> [exact hrot_adj; exact href_adj]
  have hcyc'_img : univ.image cyc' = univ.image cyc := by
    dsimp only [cyc']; cases rev <;> [exact hrot_img; exact href_img.trans hrot_img]
  let φ : Fin id.n → V := fun i =>
    if hi : i.val < id.c then cyc' ⟨i.val, by omega⟩
    else if i.val = id.c then x else y
  have hφ_inj : Function.Injective φ := by
    intro a b hEq; dsimp only [φ] at hEq
    by_cases ha : a.val < id.c <;> by_cases hb : b.val < id.c
    · rw [dite_eq_left ha, dite_eq_left hb] at hEq
      have h := congrArg Fin.val (hcyc'_inj hEq); dsimp only at h; exact Fin.ext h
    · rw [dite_eq_left ha, dite_eq_right hb] at hEq
      split_ifs at hEq
      · exact (hxOff (by rw [← hcyc'_img, ← hEq]; exact mem_image.mpr ⟨_, mem_univ _, rfl⟩)).elim
      · exact (hyOff (by rw [← hcyc'_img, ← hEq]; exact mem_image.mpr ⟨_, mem_univ _, rfl⟩)).elim
    · rw [dite_eq_right ha, dite_eq_left hb] at hEq
      split_ifs at hEq
      · exact (hxOff (by rw [← hcyc'_img, hEq]; exact mem_image.mpr ⟨_, mem_univ _, rfl⟩)).elim
      · exact (hyOff (by rw [← hcyc'_img, hEq]; exact mem_image.mpr ⟨_, mem_univ _, rfl⟩)).elim
    · rw [dite_eq_right ha, dite_eq_right hb] at hEq
      have ha' := a.isLt; have hb' := b.isLt; simp [Skel3Id.n] at ha' hb'
      split_ifs at hEq with h1 h2 h2
      · exact Fin.ext (by omega)
      · exact (hxy.ne hEq).elim
      · exact (hxy.ne hEq.symm).elim
      · exact Fin.ext (by omega)
  have hport_lt_all : ∀ p ∈ id.ports, p < id.c := by cases id <;> decide
  have hport_mem : ∀ p, memNatList p id.ports = true →
      ∃ (hp_lt : p < id.c), G.Adj x (cyc' ⟨p, by omega⟩) ∧ G.Adj y (cyc' ⟨p, by omega⟩) := by
    intro p hp
    have hp_in : p ∈ id.ports := memNatList_iff_mem.mp hp
    have hp_lt : p < id.c := hport_lt_all p hp_in
    have hidx := hports p hp_in
    refine ⟨hp_lt, ?_, ?_⟩
    · have hval : cyc' ⟨p, by omega⟩ =
          cyc ⟨if rev then (r + (c - p) % c) % c else (r + p) % c,
            by cases rev <;> exact Nat.mod_lt _ (by omega)⟩ := by cases rev <;> rfl
      rw [hval]
      rcases hidx with h | h | h
      · convert hxa0 using 2 <;> exact Fin.ext h
      · convert hxa1 using 2 <;> exact Fin.ext h
      · convert hxa2 using 2 <;> exact Fin.ext h
    · have hval : cyc' ⟨p, by omega⟩ =
          cyc ⟨if rev then (r + (c - p) % c) % c else (r + p) % c,
            by cases rev <;> exact Nat.mod_lt _ (by omega)⟩ := by cases rev <;> rfl
      rw [hval]
      rcases hidx with h | h | h
      · convert hya0 using 2 <;> exact Fin.ext h
      · convert hya1 using 2 <;> exact Fin.ext h
      · convert hya2 using 2 <;> exact Fin.ext h
  have hsk : IsSkel3 G B id φ := by
    refine ⟨hφ_inj, fun i => by dsimp only [φ]; split_ifs; exact hcyc'_mem _; exact hxB; exact hyB, ?_⟩
    intro a b hadj_b
    unfold Skel3Id.fixedAdj at hadj_b; dsimp only at hadj_b
    cases hcs : isCycleStepFast id.c a.val b.val with
    | true =>
      unfold isCycleStepFast at hcs
      cases ha' : Nat.ble (Nat.add a.val 1) id.c with
      | false => rw [ha'] at hcs; cases hcs
      | true =>
        rw [ha'] at hcs; dsimp only at hcs
        cases hb' : Nat.ble (Nat.add b.val 1) id.c with
        | false => rw [hb'] at hcs; cases hcs
        | true =>
          rw [hb'] at hcs; dsimp only at hcs
          have hal : a.val < id.c := by have := Nat.le_of_ble_eq_true ha'; rw [nat_add_eq] at this; omega
          have hbl : b.val < id.c := by have := Nat.le_of_ble_eq_true hb'; rw [nat_add_eq] at this; omega
          dsimp only [φ]; rw [dite_eq_left hal, dite_eq_left hbl]
          have hstep : (a.val + 1) % c = b.val ∨ (b.val + 1) % c = a.val := by
            cases hm1 : Nat.beq (match Nat.beq (Nat.add a.val 1) id.c with | true => 0 | false => Nat.add a.val 1) b.val with
            | true =>
              left; have h1 := Nat.eq_of_beq_eq_true hm1
              cases hc1' : Nat.beq (Nat.add a.val 1) id.c with
              | true => rw [hc1'] at h1; dsimp only at h1; have htop := Nat.eq_of_beq_eq_true hc1'; rw [nat_add_eq] at htop; rw [show a.val + 1 = c by omega, Nat.mod_self]; exact h1
              | false => rw [hc1'] at h1; dsimp only at h1; have hne := nat_ne_of_beq_false hc1'; rw [nat_add_eq] at h1 hne; rw [Nat.mod_eq_of_lt (by omega)]; exact h1
            | false =>
              rw [hm1] at hcs; dsimp only at hcs; right; have h2 := Nat.eq_of_beq_eq_true hcs
              cases hc2' : Nat.beq (Nat.add b.val 1) id.c with
              | true => rw [hc2'] at h2; dsimp only at h2; have htop := Nat.eq_of_beq_eq_true hc2'; rw [nat_add_eq] at htop; rw [show b.val + 1 = c by omega, Nat.mod_self]; exact h2
              | false => rw [hc2'] at h2; dsimp only at h2; have hne := nat_ne_of_beq_false hc2'; rw [nat_add_eq] at h2 hne; rw [Nat.mod_eq_of_lt (by omega)]; exact h2
          rcases hstep with h1 | h2
          · convert hcyc'_adj ⟨a.val, by omega⟩ using 2 <;> exact Fin.ext h1.symm
          · convert (hcyc'_adj ⟨b.val, by omega⟩).symm using 2 <;> exact Fin.ext h2.symm
    | false =>
      rw [hcs] at hadj_b; dsimp only at hadj_b
      cases hac : Nat.beq a.val id.c with
      | true =>
        rw [hac] at hadj_b; dsimp only at hadj_b
        have haEq : a.val = id.c := Nat.eq_of_beq_eq_true hac
        cases hbc1 : Nat.beq b.val (Nat.add id.c 1) with
        | true =>
          have hbEq : b.val = id.c + 1 := Nat.eq_of_beq_eq_true hbc1
          dsimp only [φ]; rw [dite_eq_right (by omega), ite_eq_left haEq, dite_eq_right (by omega), ite_eq_right (by omega)]; exact hxy
        | false =>
          rw [hbc1] at hadj_b; dsimp only at hadj_b
          obtain ⟨hbl, hadj_x, _⟩ := hport_mem b.val hadj_b
          dsimp only [φ]; rw [dite_eq_right (by omega), ite_eq_left haEq, dite_eq_left hbl]; exact hadj_x
      | false =>
        rw [hac] at hadj_b; dsimp only at hadj_b
        cases hbc : Nat.beq b.val id.c with
        | true =>
          rw [hbc] at hadj_b; dsimp only at hadj_b
          have hbEq : b.val = id.c := Nat.eq_of_beq_eq_true hbc
          cases hac1 : Nat.beq a.val (Nat.add id.c 1) with
          | true =>
            have haEq : a.val = id.c + 1 := Nat.eq_of_beq_eq_true hac1
            dsimp only [φ]; rw [dite_eq_right (by omega), ite_eq_right (by omega), dite_eq_right (by omega), ite_eq_left hbEq]; exact hxy.symm
          | false =>
            rw [hac1] at hadj_b; dsimp only at hadj_b
            obtain ⟨hal, hadj_x, _⟩ := hport_mem a.val hadj_b
            dsimp only [φ]; rw [dite_eq_left hal, dite_eq_right (by omega), ite_eq_left hbEq]; exact hadj_x.symm
        | false =>
          rw [hbc] at hadj_b; dsimp only at hadj_b
          cases hac1 : Nat.beq a.val (Nat.add id.c 1) with
          | true =>
            rw [hac1] at hadj_b; dsimp only at hadj_b
            have haEq : a.val = id.c + 1 := Nat.eq_of_beq_eq_true hac1
            obtain ⟨hbl, _, hadj_y⟩ := hport_mem b.val hadj_b
            dsimp only [φ]; rw [dite_eq_right (by omega), ite_eq_right (by omega), dite_eq_left hbl]; exact hadj_y
          | false =>
            rw [hac1] at hadj_b; dsimp only at hadj_b
            cases hbc1 : Nat.beq b.val (Nat.add id.c 1) with
            | false => rw [hbc1] at hadj_b; cases hadj_b
            | true =>
              rw [hbc1] at hadj_b; dsimp only at hadj_b
              have hbEq : b.val = id.c + 1 := Nat.eq_of_beq_eq_true hbc1
              obtain ⟨hal, _, hadj_y⟩ := hport_mem a.val hadj_b
              dsimp only [φ]; rw [dite_eq_left hal, dite_eq_right (by omega), ite_eq_right (by omega)]; exact hadj_y.symm
  have himg : univ.image φ = insert x (insert y (univ.image cyc)) := by
    rw [← hcyc'_img]; ext z; simp only [mem_image, mem_univ, true_and, mem_insert]
    constructor
    · rintro ⟨i, rfl⟩; dsimp only [φ]; split_ifs with hi hEq
      · exact Or.inr (Or.inr ⟨⟨i.val, by omega⟩, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    · rintro (rfl | rfl | ⟨j, rfl⟩)
      · exact ⟨⟨id.c, by simp [Skel3Id.n]⟩, by dsimp only [φ]; rw [dite_eq_right (by omega), ite_eq_left rfl]⟩
      · exact ⟨⟨id.c + 1, by simp [Skel3Id.n]⟩, by dsimp only [φ]; rw [dite_eq_right (by omega), ite_eq_right (by omega)]⟩
      · exact ⟨⟨j.val, by simp [Skel3Id.n]; omega⟩, by dsimp only [φ]; rw [dite_eq_left (by omega)]⟩
  have hports_eq : (univ.filter fun i : Fin id.n => memNatList i.val id.ports = true).image φ =
      {cyc m0, cyc m1, cyc m2} := by
    have hsub : (univ.filter fun i : Fin id.n => memNatList i.val id.ports = true).image φ ⊆
        {cyc m0, cyc m1, cyc m2} := by
      intro z hz
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hz
      have hip := (mem_filter.mp hi).2
      have hi_in : i.val ∈ id.ports := memNatList_iff_mem.mp hip
      have hi_lt : i.val < id.c := hport_lt_all i.val hi_in
      have hidx := hports i.val hi_in
      dsimp only [φ]; rw [dite_eq_left hi_lt]
      have hval : cyc' ⟨i.val, by omega⟩ =
          cyc ⟨if rev then (r + (c - i.val) % c) % c else (r + i.val) % c,
            by cases rev <;> exact Nat.mod_lt _ (by omega)⟩ := by cases rev <;> rfl
      rw [hval]
      simp only [mem_insert, mem_singleton]
      rcases hidx with h | h | h
      · exact Or.inl (congrArg cyc (Fin.ext h))
      · exact Or.inr (Or.inl (congrArg cyc (Fin.ext h)))
      · exact Or.inr (Or.inr (congrArg cyc (Fin.ext h)))
    have hc1' : ((univ.filter fun i : Fin id.n => memNatList i.val id.ports = true).image φ).card = 3 := by
      rw [card_image_of_injective _ hφ_inj]
      cases id <;> decide
    have hc2' : ({cyc m0, cyc m1, cyc m2} : Finset V).card ≤ 3 := by
      calc ({cyc m0, cyc m1, cyc m2} : Finset V).card ≤ ({cyc m1, cyc m2} : Finset V).card + 1 := card_insert_le _ _
        _ ≤ ({cyc m2} : Finset V).card + 1 + 1 := by have := card_insert_le (cyc m1) {cyc m2}; omega
        _ = 3 := by simp
    exact eq_of_subset_of_card_le hsub (by omega)
  exact ⟨id, φ, hidc, hsk, himg, hports_eq,
    by dsimp only [φ]; rw [dite_eq_right (by omega), ite_eq_left rfl],
    by dsimp only [φ]; rw [dite_eq_right (by omega), ite_eq_right (by omega)]⟩

/-- **Section 10.6 Master 13-Skeleton Soundness Package (`cert_t874_skeletons_13`):**
    Packages exact `L(u,v)` ear bounds, nonport chord upper bounds (for 3-mark and 4-mark no-spoke),
    and spoke-present edge & ear exclusions for all 13 canonical contact skeletons. -/
theorem cert_t874_skeletons_13 [DecidableEq V] {H G : SimpleGraph V} [DecidableRel H.Adj]
    [DecidableRel G.Adj] (hHG : H ≤ G) {B : Finset V} :
    (∀ (id : Skel4Id) (φ : Fin id.n → V), IsSkel4 G B id φ → (∀ t, id.c < t → ¬ HasCycleIn G B t) →
      (∀ i j : Fin id.n, i ≠ j → ∀ r, HasEarOff G B (univ.image φ) r (φ i) (φ j) → r ≤ skel4L id i.val j.val) ∧
      ((∀ i j : Fin id.n, id.isSpokePair i.val j.val = true → ¬ H.Adj (φ i) (φ j)) →
        (id ≠ .w2225 → edgeCountIn H (skel4Nonports id φ) ≤ id.noSpokeBound) ∧
        (id = .w2225 → ∀ i j : Fin id.n, !memNatList i.val id.ports → !memNatList j.val id.ports →
          H.Adj (φ i) (φ j) → (7 ≤ i.val ∧ i.val ≤ 10) ∧ (7 ≤ j.val ∧ j.val ≤ 10))) ∧
      (∀ mv hv : Fin id.n, memNatList mv.val id.mids = true → memNatList hv.val id.hubs = true →
        G.Adj (φ mv) (φ hv) →
        edgeCountIn G ((skel4Nonports id φ).erase (φ hv)) ≤ (if id.c = 10 then 1 else 2))) ∧
    (∀ (id : Skel3Id) (φ : Fin id.n → V), IsSkel3 G B id φ → (∀ t, id.c < t → ¬ HasCycleIn G B t) →
      (∀ i j : Fin id.n, i ≠ j → ∀ r, HasEarOff G B (univ.image φ) r (φ i) (φ j) → r ≤ skel3L id i.val j.val) ∧
      edgeCountIn G (skel3Nonports id φ) ≤ id.bound + 1) :=
  ⟨fun _ _ hsk hno =>
    ⟨cert_skel4_ear_le_L hsk hno,
     fun hns => cert_skel4_no_spoke hHG hsk hno hns,
     fun _ _ hmv hhv hsp => (cert_skel4_with_spoke hsk hno hmv hhv hsp).1⟩,
   fun _ _ hsk hno =>
    ⟨cert_skel3_ear_le_L hsk hno, cert_skel3_nonport_edges hsk hno⟩⟩

end ShortSoundness

end C1
