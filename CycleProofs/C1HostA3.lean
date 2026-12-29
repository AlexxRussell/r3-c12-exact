module

public import CycleProofs.C1EndpointLemma
public import CycleProofs.C1HostA3Base

@[expose] public section

/-!
# C1HostA3: Section 3.4, Sharp Two-Deletion Theorem `A3`, and `K(2k-2, 2k-2, 3)` Corollary

Completes Milestone L4 (`ALLK_HOSTS_COMPLETE.md` §3):
1. Section 3.4 (`a3_two_balanced_cols`): under `ValidA3Del k R B` (`k ≥ 4`), the two-balanced-column
   regime is impossible (using `C1EndpointLemma.endpoint_lemma`, bipartite closure for `k ≥ 5`,
   explicit 8-cycle trial/subcase analysis for `k = 4`, and `C1HostA3Base.a3_no_two_wings`).
2. **Theorem 2 (`A3` Sharp Two-Deletion Theorem on `K_{2k-1, 2k}`):**
   - `host_A3_col_budget`: `≤ k - 3` deletions at one column (`k ≥ 4`, covering 1 deletion for `k ≥ 4`
     and 2 deletions at one column for `k ≥ 5`).
   - `host_A3_one_del`: `≤ 1` deletion (`k ≥ 4`).
   - `host_A3_two_at_point`: `≤ 2` deletions at one point (`k ≥ 5`).
   - `host_A3_two_at_col`: `≤ 2` deletions at one column (`k ≥ 5`).
   - `host_A3_two_disjoint`: `≤ 2` vertex-disjoint deletions (`k ≥ 4`).
   Plus matching sharpness lower constructions (`a3_lower_point_star`, `a3_lower_col_star`,
   `a3_lower_k3_two_disjoint` from `C1HostA3Base`).
3. **Direct Tripartite Corollary (`ALLK_HOSTS_COMPLETE.md` §3):**
   - `tripartite_2k_sub_2_3_arrows`: `K(2k-2, 2k-2, 3) → (C_{2k}, C_{2k})` for all `k ≥ 5`
     (canonical `SimpleGraph.IsEdgeColouring` + `cycleGraph (2 * k) ⊑ c i`).
   - Sharpness converse `h3_tripartite_2k2_2k2_2_avoids` (`K(2k-2, 2k-2, 2) ↛ (C_{2k}, C_{2k})`, `k ≥ 2`).
   - Completely definition-free raw `Fin` statements (`raw_host_A3_sharp`,
     `raw_tripartite_2k_sub_2_3_arrows`, `raw_tripartite_2k_sub_2_2_avoids`) with zero `C1.*`
     constants in their types.
-/

open SimpleGraph Finset

namespace C1

noncomputable section
open scoped Classical

/-! ## Section 1: Elementary 4-Tuple Helper & Endpoint-Graph Bridge -/

section Helpers

variable {α β : Type*}

private def v4 {γ : Type*} (a b c d : γ) : Fin 4 → γ
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b
  | ⟨2, _⟩ => c
  | ⟨3, _⟩ => d

private lemma pair_cases {γ : Type*} [DecidableEq γ] {a b x : γ} {P : Prop}
    (hx : x ∈ ({a, b} : Finset γ)) (ha : x = a → P) (hb : x = b → P) : P :=
  (mem_insert.mp hx).elim ha (fun h => hb (mem_singleton.mp h))

private lemma v4_inj {γ : Type*} {a0 a1 a2 a3 : γ}
    (h01 : a0 ≠ a1) (h02 : a0 ≠ a2) (h03 : a0 ≠ a3)
    (h12 : a1 ≠ a2) (h13 : a1 ≠ a3) (h23 : a2 ≠ a3) :
    Function.Injective (v4 a0 a1 a2 a3) := by
  rintro ⟨i, hi⟩ ⟨j, hj⟩ hEq
  match i, j, hi, hj with
  | 0, 0, _, _ => rfl
  | 1, 1, _, _ => rfl
  | 2, 2, _, _ => rfl
  | 3, 3, _, _ => rfl
  | 0, 1, _, _ => exact (h01 hEq).elim
  | 0, 2, _, _ => exact (h02 hEq).elim
  | 0, 3, _, _ => exact (h03 hEq).elim
  | 1, 0, _, _ => exact (h01 hEq.symm).elim
  | 1, 2, _, _ => exact (h12 hEq).elim
  | 1, 3, _, _ => exact (h13 hEq).elim
  | 2, 0, _, _ => exact (h02 hEq.symm).elim
  | 2, 1, _, _ => exact (h12 hEq.symm).elim
  | 2, 3, _, _ => exact (h23 hEq).elim
  | 3, 0, _, _ => exact (h03 hEq.symm).elim
  | 3, 1, _, _ => exact (h13 hEq.symm).elim
  | 3, 2, _, _ => exact (h23 hEq.symm).elim

private lemma hasBipCycle_4 {R : α → β → Prop}
    (a0 a1 a2 a3 : α) (b0 b1 b2 b3 : β)
    (ha01 : a0 ≠ a1) (ha02 : a0 ≠ a2) (ha03 : a0 ≠ a3)
    (ha12 : a1 ≠ a2) (ha13 : a1 ≠ a3) (ha23 : a2 ≠ a3)
    (hb01 : b0 ≠ b1) (hb02 : b0 ≠ b2) (hb03 : b0 ≠ b3)
    (hb12 : b1 ≠ b2) (hb13 : b1 ≠ b3) (hb23 : b2 ≠ b3)
    (e0 : R a0 b0) (e1 : R a1 b0) (e2 : R a1 b1) (e3 : R a2 b1)
    (e4 : R a2 b2) (e5 : R a3 b2) (e6 : R a3 b3) (e7 : R a0 b3) :
    HasBipCycle R 4 := by
  refine ⟨v4 a0 a1 a2 a3, v4 b0 b1 b2 b3,
    v4_inj ha01 ha02 ha03 ha12 ha13 ha23,
    v4_inj hb01 hb02 hb03 hb12 hb13 hb23, ?_⟩
  rintro ⟨i, hi⟩
  match i, hi with
  | 0, _ => exact ⟨e0, e1⟩
  | 1, _ => exact ⟨e2, e3⟩
  | 2, _ => exact ⟨e4, e5⟩
  | 3, _ => exact ⟨e6, by simpa only [v4] using e7⟩

/-- If `EndAdj F u v` holds for a family `F : P → Finset α` of red subsets of `P` (`|P| = k - 1`),
    and an outside column `c ∉ P` sees BOTH `u` and `v` in red, then `HasBipCycle R k`! -/
private lemma bip_cycle_of_endAdj_outside_col [Fintype α] [Fintype β] [DecidableEq β]
    {k : ℕ} (hk : 4 ≤ k)
    {R : α → β → Prop} {P : Finset β} (hP : P.card = k - 1)
    {F : P → Finset α} (hF_red : ∀ p : P, ∀ a ∈ F p, R a p.1)
    {u v : α} (hadj : EndAdj F u v)
    {c : β} (hcP : c ∉ P) (hRu : R u c) (hRv : R v c) :
    HasBipCycle R k := by
  have hcardP : Fintype.card P = k - 1 := by rw [Fintype.card_coe, hP]
  obtain ⟨_, xs, ys, hxs, hys, hy0, hylast, hstep⟩ := hadj
  let pts : Fin k → α := fun i => ys ⟨i.val, by rw [hcardP]; have := i.isLt; omega⟩
  -- `cols' (k - 1) = c`, `cols' r = (xs r).1` (`r < k - 1`)!
  let cols' : Fin k → β := fun i =>
    if hi : i.val < k - 1 then (xs ⟨i.val, by rw [hcardP]; exact hi⟩).1 else c
  refine ⟨pts, cols', ?_, ?_, ?_⟩
  · intro i j hEq
    have hv := congrArg Fin.val (hys hEq); dsimp only at hv; exact Fin.ext hv
  · intro i j hEq
    dsimp only [cols'] at hEq
    split_ifs at hEq with hi hj hj
    · have hv := congrArg Fin.val (hxs (Subtype.ext hEq)); dsimp only at hv; exact Fin.ext hv
    · exact (hcP (hEq ▸ (xs _).2)).elim
    · exact (hcP (hEq.symm ▸ (xs _).2)).elim
    · have := i.isLt; have := j.isLt; exact Fin.ext (by omega)
  · intro i
    dsimp only [pts, cols']
    by_cases hi : i.val < k - 1
    · rw [dite_eq_left hi]
      have hst := hstep ⟨i.val, by rw [hcardP]; exact hi⟩
      have hnext : (i.val + 1) % k = i.val + 1 := Nat.mod_eq_of_lt (by omega)
      refine ⟨hF_red _ _ hst.1, ?_⟩
      have hEq : (⟨(i.val + 1) % k, by rw [hcardP]; omega⟩ : Fin (Fintype.card P + 1)) =
          ⟨(⟨i.val, by rw [hcardP]; exact hi⟩ : Fin (Fintype.card P)).val + 1, by omega⟩ :=
        Fin.ext (by dsimp only; exact hnext)
      rw [hEq]
      exact hF_red _ _ hst.2
    · rw [dite_eq_right hi]
      have hiLt := i.isLt
      have hwrap : (i.val + 1) % k = 0 := by rw [show i.val + 1 = k by omega, Nat.mod_self]
      have hEq1 : (⟨i.val, by rw [hcardP]; omega⟩ : Fin (Fintype.card P + 1)) =
          ⟨Fintype.card P, Nat.lt_succ_self _⟩ := Fin.ext (by dsimp only; omega)
      have hEq2 : (⟨(i.val + 1) % k, by rw [hcardP]; omega⟩ : Fin (Fintype.card P + 1)) =
          ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext (by dsimp only; exact hwrap)
      rw [hEq1, hEq2, hylast, hy0]
      exact ⟨hRv, hRu⟩

/-- Every vertex of a `k`-clique `K` (`k ≥ 4`) in `EndAdj F` lies in `F p` for some `p : P`! -/
private lemma clique_mem_has_red_in_P [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {k : ℕ} (hk : 4 ≤ k)
    {P : Finset β} (hP : P.card = k - 1)
    {F : P → Finset α}
    {K : Finset α} (hK : K.card = k)
    (hclq : ∀ u ∈ K, ∀ v ∈ K, u ≠ v → EndAdj F u v)
    {u : α} (hu : u ∈ K) :
    ∃ p : P, u ∈ F p := by
  have her : 0 < (K.erase u).card := by rw [card_erase_of_mem hu, hK]; omega
  obtain ⟨v, hv⟩ := card_pos.mp her
  have hcardP : Fintype.card P = k - 1 := by rw [Fintype.card_coe, hP]
  obtain ⟨_, xs, ys, _, _, hy0, _, hstep⟩ := hclq u hu v (mem_of_mem_erase hv) (mem_erase.mp hv).1.symm
  have hst := (hstep ⟨0, by omega⟩).1
  rw [hy0] at hst
  exact ⟨xs ⟨0, by omega⟩, hst⟩

end Helpers

/-! ## Section 2: `A3` Section 3.4, Clique Contradiction (`k ≥ 5` and `k = 4`) -/

section BalancedClique

variable {α β : Type*} [Fintype α] [DecidableEq α] [DecidableEq β]

omit [Fintype α] in
/-- `k = 4` Trial Cycle Lemma (`ALLK_HOSTS_COMPLETE.md` §3.4 line 114):
    Given `Q = {q1, q2, q3}` (3 distinct intact cols), `x ∈ D` blue to `q1, q2`,
    `K' = {t1, t2, t3}` (3 distinct points outside `D`), at most ONE non-blue pair in `K' × Q`,
    and ANY column `z ∉ Q` blue to both `t2` and `t3`, we MUST have `¬ B t1 q3`! -/
private lemma trial_k4_forced_defect
    {B : α → β → Prop} (hnoB : ¬ HasBipCycle B 4)
    {q1 q2 q3 z : β} (hq12 : q1 ≠ q2) (hq13 : q1 ≠ q3) (hq23 : q2 ≠ q3)
    (hz1 : z ≠ q1) (hz2 : z ≠ q2) (hz3 : z ≠ q3)
    {x t1 t2 t3 : α}
    (hxt1 : x ≠ t1) (hxt2 : x ≠ t2) (hxt3 : x ≠ t3)
    (ht12 : t1 ≠ t2) (ht13 : t1 ≠ t3) (ht23 : t2 ≠ t3)
    (hBx1 : B x q1) (hBx2 : B x q2)
    (hBz2 : B t2 z) (hBz3 : B t3 z)
    (huniq_def : ∀ u1 ∈ ({t1, t2, t3} : Finset α), ∀ c1 ∈ ({q1, q2, q3} : Finset β), ¬ B u1 c1 →
      ∀ u2 ∈ ({t1, t2, t3} : Finset α), ∀ c2 ∈ ({q1, q2, q3} : Finset β), ¬ B u2 c2 →
        u1 = u2 ∧ c1 = c2) :
    ¬ B t1 q3 := by
  have htry : ∀ (qa qb : β) (ta tb : α),
      qa ≠ qb → qa ≠ q3 → qb ≠ q3 → z ≠ qa → z ≠ qb →
      x ≠ ta → x ≠ tb → t1 ≠ ta → t1 ≠ tb → ta ≠ tb →
      B x qa → B x qb → B t1 qb → B t1 q3 → B ta q3 → B ta z → B tb z → B tb qa → False := by
    intro qa qb ta tb hqab hqa3 hqb3 hza hzb hxta hxtb ht1a ht1b htab
      h1 h2 h3 h4 h5 h6 h7 h8
    exact hnoB (hasBipCycle_4 x t1 ta tb qb q3 z qa hxt1 hxta hxtb ht1a ht1b htab
      hqb3 hzb.symm hqab.symm hz3.symm hqa3.symm hza
      h2 h3 h4 h5 h6 h7 h8 h1)
  intro hBt1q3
  -- Since `B t1 q3`, check the 4 remaining edges in `{t1, t2, t3} × {q1, q2, q3}`!
  have hm_t1 : t1 ∈ ({t1, t2, t3} : Finset α) := by simp
  have hm_t2 : t2 ∈ ({t1, t2, t3} : Finset α) := by simp
  have hm_t3 : t3 ∈ ({t1, t2, t3} : Finset α) := by simp
  have hm_q1 : q1 ∈ ({q1, q2, q3} : Finset β) := by simp
  have hm_q2 : q2 ∈ ({q1, q2, q3} : Finset β) := by simp
  have hm_q3 : q3 ∈ ({q1, q2, q3} : Finset β) := by simp
  by_cases h1 : B t1 q2 ∧ B t2 q3 ∧ B t3 q1
  · exact htry q1 q2 t2 t3 hq12 hq13 hq23 hz1 hz2 hxt2 hxt3 ht12 ht13 ht23
      hBx1 hBx2 h1.1 hBt1q3 h1.2.1 hBz2 hBz3 h1.2.2
  · -- At least one of `(t1, q2), (t2, q3), (t3, q1)` is NOT blue; since there is at most ONE defect
    -- in `{t1, t2, t3} × {q1, q2, q3}`, ALL OTHER pairs are blue!
    by_cases hn1 : ¬ B t1 q2
    · -- Defect is `(t1, q2)` -> swap `q1 ↔ q2` (uses `(t1, q1), (t2, q3), (t3, q2)`)!
      have ha : B t1 q1 := by by_contra h; exact hq12 (huniq_def t1 hm_t1 q2 hm_q2 hn1 t1 hm_t1 q1 hm_q1 h).2.symm
      have hb : B t2 q3 := by by_contra h; exact ht12 (huniq_def t1 hm_t1 q2 hm_q2 hn1 t2 hm_t2 q3 hm_q3 h).1
      have hc : B t3 q2 := by by_contra h; exact ht13 (huniq_def t1 hm_t1 q2 hm_q2 hn1 t3 hm_t3 q2 hm_q2 h).1
      exact htry q2 q1 t2 t3 hq12.symm hq23 hq13 hz2 hz1 hxt2 hxt3 ht12 ht13 ht23
        hBx2 hBx1 ha hBt1q3 hb hBz2 hBz3 hc
    · by_cases hn2 : ¬ B t2 q3
      · -- Defect is `(t2, q3)` -> swap `t2 ↔ t3` (uses `(t1, q2), (t3, q3), (t2, q1)`)!
        have ha : B t1 q2 := not_not.mp hn1
        have hb : B t3 q3 := by by_contra h; exact ht23 (huniq_def t2 hm_t2 q3 hm_q3 hn2 t3 hm_t3 q3 hm_q3 h).1
        have hc : B t2 q1 := by by_contra h; exact hq13 (huniq_def t2 hm_t2 q3 hm_q3 hn2 t2 hm_t2 q1 hm_q1 h).2.symm
        exact htry q1 q2 t3 t2 hq12 hq13 hq23 hz1 hz2 hxt3 hxt2 ht13 ht12 ht23.symm
          hBx1 hBx2 ha hBt1q3 hb hBz3 hBz2 hc
      · -- Defect is `(t3, q1)` -> swap `t2 ↔ t3` (uses `(t1, q2), (t3, q3), (t2, q1)`)!
        have hn3 : ¬ B t3 q1 := fun h => h1 ⟨not_not.mp hn1, not_not.mp hn2, h⟩
        have ha : B t1 q2 := not_not.mp hn1
        have hb : B t3 q3 := by by_contra h; exact hq13 (huniq_def t3 hm_t3 q1 hm_q1 hn3 t3 hm_t3 q3 hm_q3 h).2
        have hc : B t2 q1 := by by_contra h; exact ht23 (huniq_def t3 hm_t3 q1 hm_q1 hn3 t2 hm_t2 q1 hm_q1 h).1.symm
        exact htry q1 q2 t3 t2 hq12 hq13 hq23 hz1 hz2 hxt3 hxt2 ht13 ht12 ht23.symm
          hBx1 hBx2 ha hBt1q3 hb hBz3 hBz2 hc

/-- `k = 4` Subcase A (`ALLK_HOSTS_COMPLETE.md` line 118):
    `q3` misses `u ∈ K'`, neither `w` nor `w'` sees `u` or `b` in blue, both see `v, v'` in blue. -/
private lemma k4_clique_subcase_A
    {R B : α → β → Prop} (hdisj : ∀ a b, ¬ (R a b ∧ B a b))
    (hnoR : ¬ HasBipCycle R 4) (hnoB : ¬ HasBipCycle B 4)
    {q1 q2 q3 w w' : β}
    (hq12 : q1 ≠ q2) (hq13 : q1 ≠ q3) (hq23 : q2 ≠ q3)
    (hww' : w ≠ w')
    (hw1 : w ≠ q1) (hw2 : w ≠ q2) (hw3 : w ≠ q3)
    (hw'1 : w' ≠ q1) (hw'2 : w' ≠ q2) (hw'3 : w' ≠ q3)
    {b u v v' x : α} {D : Finset α}
    (hbu : b ≠ u) (hbv : b ≠ v) (hbv' : b ≠ v')
    (huv : u ≠ v) (huv' : u ≠ v') (hvv' : v ≠ v')
    (hxD : x ∈ D)
    (hDb : b ∉ D) (hDu : u ∉ D) (hDv : v ∉ D) (hDv' : v' ∉ D)
    (hQ_intact : ∀ a : α, ∀ q ∈ ({q1, q2, q3} : Finset β), R a q ∨ B a q)
    (hK'Q_blue : ∀ a ∈ ({u, v, v'} : Finset α), ∀ q ∈ ({q1, q2, q3} : Finset β), ¬ (a = u ∧ q = q3) → B a q)
    (hRuq3 : R u q3)
    (hBx1 : B x q1) (hBx2 : B x q2)
    (hBbw : ¬ B b w) (hBbw' : ¬ B b w') (hBuw : ¬ B u w) (hBuw' : ¬ B u w')
    (hBvw : B v w) (hBv'w : B v' w) (hBvw' : B v w') (hBv'w' : B v' w')
    (hRb_q12 : R b q1 ∨ R b q2)
    -- `w` and `w'` have disjoint holes, each `≤ 1` red in `{b, u, v, v'}`, and `deg_B = 3`:
    (hR_le1 : ∀ z ∈ ({w, w'} : Finset β), (({b, u, v, v'} : Finset α).filter fun a => R a z).card ≤ 1)
    (hmiss_disj : ∀ a, ¬ (Missing R B a w ∧ Missing R B a w'))
    (hmiss_le1 : ∀ z ∈ ({w, w'} : Finset β), (univ.filter fun a => Missing R B a z).card ≤ 1)
    (hdegB_bal : ∀ z ∈ ({w, w'} : Finset β), (univ.filter fun a => B a z).card = 3)
    (hcov : ∀ a : α, a ∈ ({b, u, v, v'} : Finset α) ∨ a ∈ D) :
    False := by
  -- 1. On `{b, u}`, each `z ∈ {w, w'}` has no blue edges, ≤ 1 red edge, and ≤ 1 missing edge -> exactly 1 red and 1 missing!
  have hbu_split : ∀ z ∈ ({w, w'} : Finset β), (R b z ∧ Missing R B u z) ∨ (R u z ∧ Missing R B b z) := by
    intro z hz
    have hnb : ¬ B b z := pair_cases hz (· ▸ hBbw) (· ▸ hBbw')
    have hnu : ¬ B u z := pair_cases hz (· ▸ hBuw) (· ▸ hBuw')
    by_cases hRb : R b z
    · left; refine ⟨hRb, ?_, hnu⟩
      intro hRu
      have h2 : 2 ≤ (({b, u, v, v'} : Finset α).filter fun a => R a z).card :=
        one_lt_card.mpr ⟨b, mem_filter.mpr ⟨by simp, hRb⟩, u, mem_filter.mpr ⟨by simp, hRu⟩, hbu⟩
      have := hR_le1 z hz; omega
    · by_cases hRu : R u z
      · exact Or.inr ⟨hRu, hRb, hnb⟩
      · exfalso
        have h2 : 2 ≤ (univ.filter fun a => Missing R B a z).card :=
          one_lt_card.mpr ⟨b, mem_filter.mpr ⟨mem_univ _, hRb, hnb⟩,
            u, mem_filter.mpr ⟨mem_univ _, hRu, hnu⟩, hbu⟩
        have := hmiss_le1 z hz; omega
  -- 2. For any `z ∈ {w, w'}`, `z` has a blue neighbour `d ∈ D`, and `d` must be RED to `{q1, q2, q3}` and `d ≠ x`, so `R x z`!
  have hD_info : ∀ z ∈ ({w, w'} : Finset β),
      (∃ d ∈ D, B d z ∧ R d q1 ∧ R d q2 ∧ R d q3) ∧ R x z := by
    intro z hz
    have hBvz : B v z := pair_cases hz (· ▸ hBvw) (· ▸ hBvw')
    have hBv'z : B v' z := pair_cases hz (· ▸ hBv'w) (· ▸ hBv'w')
    have hnb : ¬ B b z := pair_cases hz (· ▸ hBbw) (· ▸ hBbw')
    have hnu : ¬ B u z := pair_cases hz (· ▸ hBuw) (· ▸ hBuw')
    have hz1 : z ≠ q1 := pair_cases hz (· ▸ hw1) (· ▸ hw'1)
    have hz2 : z ≠ q2 := pair_cases hz (· ▸ hw2) (· ▸ hw'2)
    have hz3 : z ≠ q3 := pair_cases hz (· ▸ hw3) (· ▸ hw'3)
    -- Since `(univ.filter (B · z)).card = 3` and only `{v, v'}` of `{b, u, v, v'}` are blue to `z`, there is `d ∈ D` with `B d z`!
    have hex_d : ∃ d ∈ D, B d z := by
      by_contra hnone; push Not at hnone
      have hsub : (univ.filter fun a => B a z) ⊆ {v, v'} := by
        intro a ha
        have hBaz := (mem_filter.mp ha).2
        rcases hcov a with hK | hD
        · simp only [mem_insert, mem_singleton] at hK ⊢
          rcases hK with rfl | rfl | rfl | rfl
          · exact (hnb hBaz).elim
          · exact (hnu hBaz).elim
          · exact Or.inl rfl
          · exact Or.inr rfl
        · exact (hnone a hD hBaz).elim
      have hle := (card_le_card hsub).trans (by rw [card_pair hvv'])
      have := hdegB_bal z hz; omega
    obtain ⟨d, hdD, hBdz⟩ := hex_d
    have hdu : d ≠ u := fun h => hDu (h ▸ hdD)
    have hdv : d ≠ v := fun h => hDv (h ▸ hdD)
    have hdv' : d ≠ v' := fun h => hDv' (h ▸ hdD)
    -- `¬ B d q1` and `¬ B d q2` via `z, d, q_a, u, q_b, v, q3, v', z`!
    have hno_q12 : ∀ qa qb : β, qa ∈ ({q1, q2} : Finset β) → qb ∈ ({q1, q2} : Finset β) → qa ≠ qb → ¬ B d qa := by
      intro qa qb hqa hqb hqab hBdqa
      have hqaQ : qa ∈ ({q1, q2, q3} : Finset β) := by simp only [mem_insert, mem_singleton] at hqa ⊢; tauto
      have hqbQ : qb ∈ ({q1, q2, q3} : Finset β) := by simp only [mem_insert, mem_singleton] at hqb ⊢; tauto
      have hqa3 : qa ≠ q3 := by simp only [mem_insert, mem_singleton] at hqa; rcases hqa with rfl | rfl <;> assumption
      have hqb3 : qb ≠ q3 := by simp only [mem_insert, mem_singleton] at hqb; rcases hqb with rfl | rfl <;> assumption
      have hza : z ≠ qa := by simp only [mem_insert, mem_singleton] at hqa; rcases hqa with rfl | rfl <;> assumption
      have hzb : z ≠ qb := by simp only [mem_insert, mem_singleton] at hqb; rcases hqb with rfl | rfl <;> assumption
      exact hnoB (hasBipCycle_4 d u v v' qa qb q3 z hdu hdv hdv' huv huv' hvv'
        hqab hqa3 hza.symm hqb3 hzb.symm hz3.symm
        hBdqa (hK'Q_blue u (by simp) qa hqaQ (fun h => hqa3 h.2))
        (hK'Q_blue u (by simp) qb hqbQ (fun h => hqb3 h.2)) (hK'Q_blue v (by simp) qb hqbQ (fun h => huv h.1.symm))
        (hK'Q_blue v (by simp) q3 (by simp) (fun h => huv h.1.symm)) (hK'Q_blue v' (by simp) q3 (by simp) (fun h => huv' h.1.symm))
        hBv'z hBdz)
    have hnBd1 : ¬ B d q1 := hno_q12 q1 q2 (by simp) (by simp) hq12
    have hnBd2 : ¬ B d q2 := hno_q12 q2 q1 (by simp) (by simp) hq12.symm
    have hdx : d ≠ x := fun h => hnBd1 (h ▸ hBx1)
    have hxv : x ≠ v := fun h => hDv (h ▸ hxD)
    have hxv' : x ≠ v' := fun h => hDv' (h ▸ hxD)
    -- `¬ B d q3` via `z, d, q3, v, q1, x, q2, v', z`!
    have hnBd3 : ¬ B d q3 := fun hBd3 =>
      hnoB (hasBipCycle_4 d v x v' q3 q1 q2 z hdv hdx hdv' hxv.symm hvv' hxv'
        hq13.symm hq23.symm hz3.symm hq12 hz1.symm hz2.symm
        hBd3 (hK'Q_blue v (by simp) q3 (by simp) (fun h => huv h.1.symm))
        (hK'Q_blue v (by simp) q1 (by simp) (fun h => huv h.1.symm)) hBx1
        hBx2 (hK'Q_blue v' (by simp) q2 (by simp) (fun h => huv' h.1.symm))
        hBv'z hBdz)
    -- Since `{v, v', d}` already has size 3 = `deg_B(z)` and `x ∉ {v, v', d}`, `¬ B x z`;
    -- and `z`'s unique missing edge is in `{b, u}` (disjoint from `D`), so `R x z`!
    have hnBxz : ¬ B x z := by
      intro hBxz
      have hsub : ({v, v', d, x} : Finset α) ⊆ univ.filter fun a => B a z := by
        intro a ha; simp only [mem_insert, mem_singleton] at ha
        rcases ha with rfl | rfl | rfl | rfl <;> exact mem_filter.mpr ⟨mem_univ _, by assumption⟩
      have hcard4 : ({v, v', d, x} : Finset α).card = 4 := by
        rw [card_insert_of_notMem (by simp [hvv', hdv.symm, hxv.symm]),
            card_insert_of_notMem (by simp [hdv'.symm, hxv'.symm]),
            card_pair hdx]
      have := (card_le_card hsub).trans (by rw [hdegB_bal z hz]); omega
    have hRxz : R x z := by
      by_contra hnR
      have hm_x : Missing R B x z := ⟨hnR, hnBxz⟩
      rcases hbu_split z hz with ⟨_, hm_u⟩ | ⟨_, hm_b⟩
      · have h2 : 2 ≤ (univ.filter fun a => Missing R B a z).card :=
          one_lt_card.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, hm_x⟩, u, mem_filter.mpr ⟨mem_univ _, hm_u⟩, fun h => hDu (h ▸ hxD)⟩
        have := hmiss_le1 z hz; omega
      · have h2 : 2 ≤ (univ.filter fun a => Missing R B a z).card :=
          one_lt_card.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, hm_x⟩, b, mem_filter.mpr ⟨mem_univ _, hm_b⟩, fun h => hDb (h ▸ hxD)⟩
        have := hmiss_le1 z hz; omega
    exact ⟨⟨d, hdD, hBdz,
      (hQ_intact d q1 (by simp)).resolve_right hnBd1,
      (hQ_intact d q2 (by simp)).resolve_right hnBd2,
      (hQ_intact d q3 (by simp)).resolve_right hnBd3⟩, hRxz⟩
  obtain ⟨⟨dw, hdwD, _, hRdw1, hRdw2, hRdw3⟩, hRxw⟩ := hD_info w (by simp)
  obtain ⟨⟨dw', hdw'D, _, hRdw'1, hRdw'2, hRdw'3⟩, hRxw'⟩ := hD_info w' (by simp)
  -- Pick `q* ∈ {q1, q2}` with `R b q*`, and orient `(zw, zw')` so `R b zw` and `R u zw'`!
  obtain ⟨qs, hqs_ne3, hqs_w, hqs_w', hRbqs, hRdqs, hRd'qs⟩ :
      ∃ qs : β, qs ≠ q3 ∧ w ≠ qs ∧ w' ≠ qs ∧ R b qs ∧ R dw qs ∧ R dw' qs := by
    rcases hRb_q12 with h1 | h2
    · exact ⟨q1, hq13, hw1, hw'1, h1, hRdw1, hRdw'1⟩
    · exact ⟨q2, hq23, hw2, hw'2, h2, hRdw2, hRdw'2⟩
  have hclose_red : ∀ (zb zu : β) (d : α),
      zb ≠ zu → zb ≠ qs → zb ≠ q3 → zu ≠ qs → zu ≠ q3 →
      d ∈ D → d ≠ x → R b zb → R u zu → R x zb → R x zu → R d qs → R d q3 → False := by
    intro zb zu d hzu hzbq hzb3 hzuq hzu3 hdD hdx hRbzb hRuzu hRxzb hRxzu hRdq hRd3
    exact hnoR (hasBipCycle_4 u x b d zu zb qs q3 (fun h => hDu (h ▸ hxD)) hbu.symm (fun h => hDu (h ▸ hdD))
      (fun h => hDb (h.symm ▸ hxD)) hdx.symm (fun h => hDb (h ▸ hdD))
      hzu.symm hzuq hzu3 hzbq hzb3 hqs_ne3
      hRuzu hRxzu hRxzb hRbzb hRbqs hRdq hRd3 hRuq3)
  have hdw_ne_x : dw ≠ x := fun h => hdisj x q1 ⟨h ▸ hRdw1, hBx1⟩
  have hdw'_ne_x : dw' ≠ x := fun h => hdisj x q1 ⟨h ▸ hRdw'1, hBx1⟩
  rcases hbu_split w (by simp) with ⟨hRbw, hmuw⟩ | ⟨hRuw, hmbw⟩ <;>
    rcases hbu_split w' (by simp) with ⟨hRbw', hmuw'⟩ | ⟨hRuw', hmbw'⟩
  · exact hmiss_disj u ⟨hmuw, hmuw'⟩
  · exact hclose_red w w' dw hww' hqs_w hw3 hqs_w' hw'3 hdwD hdw_ne_x hRbw hRuw' hRxw hRxw' hRdqs hRdw3
  · exact hclose_red w' w dw' hww'.symm hqs_w' hw'3 hqs_w hw3 hdw'D hdw'_ne_x hRbw' hRuw hRxw' hRxw hRd'qs hRdw'3
  · exact hmiss_disj b ⟨hmbw, hmbw'⟩

/-- `k = 4` Subcase B (`ALLK_HOSTS_COMPLETE.md` lines 119-122):
    Both `w, w'` are blue to `b` and each has exactly one blue neighbour in `K'`, so `K' × Q` is full blue. -/
private lemma k4_clique_subcase_B
    (hcardA : Fintype.card α = 7)
    {R B : α → β → Prop} (hdisj : ∀ a b, ¬ (R a b ∧ B a b))
    (hnoR : ¬ HasBipCycle R 4) (hnoB : ¬ HasBipCycle B 4)
    {P : Finset β} (hP : P.card = 3)
    {q1 q2 q3 w w' : β}
    (hq12 : q1 ≠ q2) (hq13 : q1 ≠ q3) (hq23 : q2 ≠ q3)
    (hww' : w ≠ w')
    (hw1 : w ≠ q1) (hw2 : w ≠ q2) (hw3 : w ≠ q3)
    (hw'1 : w' ≠ q1) (hw'2 : w' ≠ q2) (hw'3 : w' ≠ q3)
    (hPq1 : q1 ∉ P) (hPq2 : q2 ∉ P) (hPq3 : q3 ∉ P) (hPw : w ∉ P) (hPw' : w' ∉ P)
    (hP_intact : ∀ a : α, ∀ p ∈ P, R a p ∨ B a p)
    (hP_degR : ∀ p ∈ P, 4 ≤ (univ.filter fun a => R a p).card)
    {b : α} {K' D : Finset α} (hK' : K'.card = 3) (hD : D.card = 3)
    (hbK' : b ∉ K') (hbD : b ∉ D) (hK'D : Disjoint K' D)
    (hxD : ∃ x ∈ D, B x q1 ∧ B x q2)
    (hQ_intact : ∀ a : α, ∀ q ∈ ({q1, q2, q3} : Finset β), R a q ∨ B a q)
    (hK'Q_full : ∀ a ∈ K', ∀ q ∈ ({q1, q2, q3} : Finset β), B a q)
    (hRbQ : ∀ q ∈ ({q1, q2, q3} : Finset β), R b q)
    (hBbw : B b w) (hBbw' : B b w')
    (hK'_bal_eq1 : ∀ z ∈ ({w, w'} : Finset β), (K'.filter fun a => B a z).card = 1)
    (hR_le1 : ∀ z ∈ ({w, w'} : Finset β), ((insert b K').filter fun a => R a z).card ≤ 1)
    (hmiss_disj : ∀ a, ¬ (Missing R B a w ∧ Missing R B a w'))
    (hmiss_le1 : ∀ z ∈ ({w, w'} : Finset β), (univ.filter fun a => Missing R B a z).card ≤ 1)
    (hdegB_bal : ∀ z ∈ ({w, w'} : Finset β), (univ.filter fun a => B a z).card = 3)
    (hcov : ∀ a : α, a = b ∨ a ∈ K' ∨ a ∈ D)
    (hK'_red_in_P : ∀ a ∈ K', ∃ p ∈ P, R a p) :
    False := by
  obtain ⟨x, hxD_mem, hBx1, hBx2⟩ := hxD
  obtain ⟨vw, hvwf⟩ := card_pos.mp (by rw [hK'_bal_eq1 w (by simp)]; decide)
  obtain ⟨vw', hvw'f⟩ := card_pos.mp (by rw [hK'_bal_eq1 w' (by simp)]; decide)
  have hvwK : vw ∈ K' := (mem_filter.mp hvwf).1
  have hBvw : B vw w := (mem_filter.mp hvwf).2
  have hvw'K : vw' ∈ K' := (mem_filter.mp hvw'f).1
  have hBvw' : B vw' w' := (mem_filter.mp hvw'f).2
  -- 1. If `vw ≠ vw'`, pick third `t ∈ K' \ {vw, vw'}` -> blue `C_8`: `w, b, w', vw', q1, t, q2, vw, w`!
  by_cases hvv : vw ≠ vw'
  · have ht_pos : 0 < ((K'.erase vw).erase vw').card := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hvv.symm, hvw'K⟩), card_erase_of_mem hvwK, hK']; decide
    obtain ⟨t, ht⟩ := card_pos.mp ht_pos
    have htv' : t ≠ vw' := (mem_erase.mp ht).1
    have htv : t ≠ vw := (mem_erase.mp (mem_of_mem_erase ht)).1
    have htK : t ∈ K' := mem_of_mem_erase (mem_of_mem_erase ht)
    exact hnoB (hasBipCycle_4 b vw' t vw w' q1 q2 w
      (fun h => hbK' (h ▸ hvw'K)) (fun h => hbK' (h ▸ htK)) (fun h => hbK' (h ▸ hvwK))
      htv'.symm hvv.symm htv
      hw'1 hw'2 hww'.symm hq12 hw1.symm hw2.symm
      hBbw' hBvw'
      (hK'Q_full vw' hvw'K q1 (by simp)) (hK'Q_full t htK q1 (by simp))
      (hK'Q_full t htK q2 (by simp)) (hK'Q_full vw hvwK q2 (by simp))
      hBvw hBbw)
  -- 2. Otherwise `vw = vw' = v`! Let `K' \ {v} = {u1, u2}` (`u1 ≠ u2`).
  push Not at hvv
  set v := vw
  rw [← hvv] at hBvw'
  have her_card : (K'.erase v).card = 2 := by rw [card_erase_of_mem hvwK, hK']
  obtain ⟨u1, hu1, u2, hu2, hu12⟩ := one_lt_card.mp (show 1 < (K'.erase v).card by omega)
  have hu1v : u1 ≠ v := (mem_erase.mp hu1).1
  have hu2v : u2 ≠ v := (mem_erase.mp hu2).1
  have hu1K : u1 ∈ K' := mem_of_mem_erase hu1
  have hu2K : u2 ∈ K' := mem_of_mem_erase hu2
  have hK'_eq : K' = {v, u1, u2} := eq_of_subset_of_card_le (by
    intro a ha
    by_cases hv' : a = v
    · simp [hv']
    · have haer : a ∈ K'.erase v := mem_erase.mpr ⟨hv', ha⟩
      have hsub2 : ({u1, u2} : Finset α) ⊆ K'.erase v := fun t ht => pair_cases ht (· ▸ hu1) (· ▸ hu2)
      have heq2 : ({u1, u2} : Finset α) = K'.erase v := eq_of_subset_of_card_le hsub2 (by rw [card_pair hu12, her_card])
      rw [← heq2] at haer; simp only [mem_insert, mem_singleton] at haer ⊢; tauto)
    (by rw [card_insert_of_notMem (by simp [hu1v.symm, hu2v.symm]), card_pair hu12, hK'])
  -- Neither `w` nor `w'` sees `u1` or `u2` in blue!
  have hnoB_u : ∀ z ∈ ({w, w'} : Finset β), ¬ B u1 z ∧ ¬ B u2 z := by
    intro z hz
    have hBvz : B v z := pair_cases hz (· ▸ hBvw) (· ▸ hBvw')
    constructor
    · intro hB1
      have h2 : 2 ≤ (K'.filter fun a => B a z).card :=
        one_lt_card.mpr ⟨u1, mem_filter.mpr ⟨hu1K, hB1⟩, v, mem_filter.mpr ⟨hvwK, hBvz⟩, hu1v⟩
      have := hK'_bal_eq1 z hz; omega
    · intro hB2
      have h2 : 2 ≤ (K'.filter fun a => B a z).card :=
        one_lt_card.mpr ⟨u2, mem_filter.mpr ⟨hu2K, hB2⟩, v, mem_filter.mpr ⟨hvwK, hBvz⟩, hu2v⟩
      have := hK'_bal_eq1 z hz; omega
  -- On `{u1, u2}`, each `z ∈ {w, w'}` has 1 red and 1 missing edge!
  have hu_split : ∀ z ∈ ({w, w'} : Finset β), (R u1 z ∧ Missing R B u2 z) ∨ (R u2 z ∧ Missing R B u1 z) := by
    intro z hz
    obtain ⟨hn1, hn2⟩ := hnoB_u z hz
    by_cases h1 : R u1 z
    · left; refine ⟨h1, ?_, hn2⟩
      intro h2
      have hge2 : 2 ≤ ((insert b K').filter fun a => R a z).card :=
        one_lt_card.mpr ⟨u1, mem_filter.mpr ⟨mem_insert_of_mem hu1K, h1⟩,
          u2, mem_filter.mpr ⟨mem_insert_of_mem hu2K, h2⟩, hu12⟩
      have := hR_le1 z hz; omega
    · by_cases h2 : R u2 z
      · exact Or.inr ⟨h2, h1, hn1⟩
      · exfalso
        have hge2 : 2 ≤ (univ.filter fun a => Missing R B a z).card :=
          one_lt_card.mpr ⟨u1, mem_filter.mpr ⟨mem_univ _, h1, hn1⟩,
            u2, mem_filter.mpr ⟨mem_univ _, h2, hn2⟩, hu12⟩
        have := hmiss_le1 z hz; omega
  -- Name `u, u'` (`{u, u'} = {u1, u2}`) so `R u w ∧ Missing u' w` AND `R u' w' ∧ Missing u w'`!
  obtain ⟨u, u', huK, hu'K, huu', huv, hu'v, hRuw, hmu'w, hRu'w', hmuw', hK'_eq'⟩ :
      ∃ u u' : α, u ∈ K' ∧ u' ∈ K' ∧ u ≠ u' ∧ u ≠ v ∧ u' ≠ v ∧
        R u w ∧ Missing R B u' w ∧ R u' w' ∧ Missing R B u w' ∧ K' = {v, u, u'} := by
    rcases hu_split w (by simp) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rcases hu_split w' (by simp) with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact (hmiss_disj u2 ⟨h2, h4⟩).elim
    · exact ⟨u1, u2, hu1K, hu2K, hu12, hu1v, hu2v, h1, h2, h3, h4, hK'_eq⟩
    · exact ⟨u2, u1, hu2K, hu1K, hu12.symm, hu2v, hu1v, h1, h2, h3, h4,
        by rw [hK'_eq]; ext a; simp only [mem_insert, mem_singleton]; tauto⟩
    · exact (hmiss_disj u1 ⟨h2, h4⟩).elim
  -- 3. Each `z ∈ {w, w'}` has a UNIQUE blue neighbour `d_z ∈ D`, red to ALL of `Q`, and all other `D \ {d_z}` are RED to `z`!
  have hD_bal : ∀ z ∈ ({w, w'} : Finset β),
      ∃ d ∈ D, B d z ∧ (∀ a ∈ D, a ≠ d → R a z) ∧ R d q1 ∧ R d q2 ∧ R d q3 := by
    intro z hz
    have hBbz : B b z := pair_cases hz (· ▸ hBbw) (· ▸ hBbw')
    have hBvz : B v z := pair_cases hz (· ▸ hBvw) (· ▸ hBvw')
    have hz1 : z ≠ q1 := pair_cases hz (· ▸ hw1) (· ▸ hw'1)
    have hz2 : z ≠ q2 := pair_cases hz (· ▸ hw2) (· ▸ hw'2)
    have hz3 : z ≠ q3 := pair_cases hz (· ▸ hw3) (· ▸ hw'3)
    have hnu : ¬ B u z ∧ ¬ B u' z := by
      have hno12 := hnoB_u z hz
      have hmem12 : u ∈ ({u1, u2} : Finset α) ∧ u' ∈ ({u1, u2} : Finset α) := by
        have h1 : u ∈ ({v, u1, u2} : Finset α) := hK'_eq ▸ huK
        have h2 : u' ∈ ({v, u1, u2} : Finset α) := hK'_eq ▸ hu'K
        simp only [mem_insert, mem_singleton] at h1 h2 ⊢
        exact ⟨h1.resolve_left huv, h2.resolve_left hu'v⟩
      rcases mem_insert.mp hmem12.1 with rfl | h1' <;> rcases mem_insert.mp hmem12.2 with rfl | h2'
      · exact (huu' rfl).elim
      · rw [mem_singleton.mp h2']; exact hno12
      · rw [mem_singleton.mp h1']; exact ⟨hno12.2, hno12.1⟩
      · rw [mem_singleton.mp h1', mem_singleton.mp h2'] at huu'; exact (huu' rfl).elim
    have hbv : b ≠ v := fun h => hbK' (h ▸ hvwK)
    have hD_card1 : (D.filter fun a => B a z).card = 1 := by
      have hpart : (univ.filter fun a => B a z) = ({b, v} : Finset α) ∪ (D.filter fun a => B a z) := by
        ext a; simp only [mem_filter, mem_univ, true_and, mem_union, mem_insert, mem_singleton]
        constructor
        · intro hBaz
          rcases hcov a with rfl | haK | haD
          · exact Or.inl (Or.inl rfl)
          · rw [hK'_eq'] at haK; simp only [mem_insert, mem_singleton] at haK
            rcases haK with rfl | rfl | rfl
            · exact Or.inl (Or.inr rfl)
            · exact (hnu.1 hBaz).elim
            · exact (hnu.2 hBaz).elim
          · exact Or.inr ⟨haD, hBaz⟩
        · rintro ((rfl | rfl) | ⟨_, hBaz⟩) <;> assumption
      have hdisj_bv : Disjoint ({b, v} : Finset α) (D.filter fun a => B a z) := by
        rw [Finset.disjoint_left]; intro a ha1 ha2
        rcases mem_insert.mp ha1 with rfl | h'
        · exact hbD (mem_filter.mp ha2).1
        · rw [mem_singleton.mp h'] at ha2; exact Finset.disjoint_left.mp hK'D hvwK (mem_filter.mp ha2).1
      have hsum := card_union_of_disjoint hdisj_bv
      rw [← hpart, hdegB_bal z hz, card_pair hbv] at hsum; omega
    obtain ⟨d, hdf⟩ := card_pos.mp (show 0 < (D.filter fun a => B a z).card by omega)
    have hdD : d ∈ D := (mem_filter.mp hdf).1
    have hBdz : B d z := (mem_filter.mp hdf).2
    have hD_other_red : ∀ a ∈ D, a ≠ d → R a z := by
      intro a haD had
      have hnB : ¬ B a z := fun hBaz => by
        have h2 : 2 ≤ (D.filter fun t => B t z).card :=
          one_lt_card.mpr ⟨a, mem_filter.mpr ⟨haD, hBaz⟩, d, hdf, had⟩
        omega
      by_contra hnR
      have hm_a : Missing R B a z := ⟨hnR, hnB⟩
      rcases mem_insert.mp hz with hzw | h'
      · rw [hzw] at hm_a
        have h2 : 2 ≤ (univ.filter fun t => Missing R B t w).card :=
          one_lt_card.mpr ⟨a, mem_filter.mpr ⟨mem_univ _, hm_a⟩, u', mem_filter.mpr ⟨mem_univ _, hmu'w⟩,
            fun h => Finset.disjoint_left.mp hK'D hu'K (h ▸ haD)⟩
        have := hmiss_le1 w (by simp); omega
      · rw [mem_singleton.mp h'] at hm_a
        have h2 : 2 ≤ (univ.filter fun t => Missing R B t w').card :=
          one_lt_card.mpr ⟨a, mem_filter.mpr ⟨mem_univ _, hm_a⟩, u, mem_filter.mpr ⟨mem_univ _, hmuw'⟩,
            fun h => Finset.disjoint_left.mp hK'D huK (h ▸ haD)⟩
        have := hmiss_le1 w' (by simp); omega
    -- `d` cannot be blue to ANY `qa ∈ {q1, q2, q3}` via `z, d, qa, u, qb, u', qc, v, z`!
    have hnoB_Q : ∀ qa qb qc : β,
        qa ∈ ({q1, q2, q3} : Finset β) → qb ∈ ({q1, q2, q3} : Finset β) → qc ∈ ({q1, q2, q3} : Finset β) →
        qa ≠ qb → qa ≠ qc → qb ≠ qc → ¬ B d qa := by
      intro qa qb qc hqa hqb hqc hab hac hbc hBdqa
      have hza : z ≠ qa := by simp only [mem_insert, mem_singleton] at hqa; rcases hqa with rfl | rfl | rfl <;> assumption
      have hzb : z ≠ qb := by simp only [mem_insert, mem_singleton] at hqb; rcases hqb with rfl | rfl | rfl <;> assumption
      have hzc : z ≠ qc := by simp only [mem_insert, mem_singleton] at hqc; rcases hqc with rfl | rfl | rfl <;> assumption
      have hdu : d ≠ u := fun h => Finset.disjoint_left.mp hK'D huK (h ▸ hdD)
      have hdu' : d ≠ u' := fun h => Finset.disjoint_left.mp hK'D hu'K (h ▸ hdD)
      have hdv : d ≠ v := fun h => Finset.disjoint_left.mp hK'D hvwK (h ▸ hdD)
      exact hnoB (hasBipCycle_4 d u u' v qa qb qc z hdu hdu' hdv huu' huv hu'v
        hab hac hza.symm hbc hzb.symm hzc.symm
        hBdqa (hK'Q_full u huK qa hqa)
        (hK'Q_full u huK qb hqb) (hK'Q_full u' hu'K qb hqb)
        (hK'Q_full u' hu'K qc hqc) (hK'Q_full v hvwK qc hqc)
        hBvz hBdz)
    exact ⟨d, hdD, hBdz, hD_other_red,
      (hQ_intact d q1 (by simp)).resolve_right (hnoB_Q q1 q2 q3 (by simp) (by simp) (by simp) hq12 hq13 hq23),
      (hQ_intact d q2 (by simp)).resolve_right (hnoB_Q q2 q1 q3 (by simp) (by simp) (by simp) hq12.symm hq23 hq13),
      (hQ_intact d q3 (by simp)).resolve_right (hnoB_Q q3 q1 q2 (by simp) (by simp) (by simp) hq13.symm hq23.symm hq12)⟩
  obtain ⟨dw, hdwD, hBdw, hDw_red, hRdw1, hRdw2, _⟩ := hD_bal w (by simp)
  obtain ⟨dw', hdw'D, _, hDw'_red, _, hRdw'2, _⟩ := hD_bal w' (by simp)
  have hxw : x ≠ dw := fun h => hdisj x q1 ⟨h ▸ hRdw1, hBx1⟩
  have hxw' : x ≠ dw' := fun h => hdisj x q2 ⟨h ▸ hRdw'2, hBx2⟩
  have hRxw : R x w := hDw_red x hxD_mem hxw
  have hRxw' : R x w' := hDw'_red x hxD_mem hxw'
  -- 4. If `dw ≠ dw'`, RED `C_8`: `w, x, w', dw, q1, b, q2, dw', w`!
  by_cases hdd : dw ≠ dw'
  · exact hnoR (hasBipCycle_4 x dw b dw' w' q1 q2 w hxw (fun h => hbD (h.symm ▸ hxD_mem)) hxw'
      (fun h => hbD (h.symm ▸ hdwD)) hdd (fun h => hbD (h ▸ hdw'D))
      hw'1 hw'2 hww'.symm hq12 hw1.symm hw2.symm
      hRxw' (hDw'_red dw hdwD hdd)
      hRdw1 (hRbQ q1 (by simp))
      (hRbQ q2 (by simp)) hRdw'2
      (hDw_red dw' hdw'D hdd.symm) hRxw)
  -- 5. Otherwise `dw = dw' = d`! Let `D = {d, x, y}` (`y` third vertex of `D`, so both `x, y` red to `w, w'`).
  push Not at hdd
  set d := dw
  have hy_pos : 0 < ((D.erase d).erase x).card := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hxw, hxD_mem⟩), card_erase_of_mem hdwD, hD]; decide
  obtain ⟨y, hy⟩ := card_pos.mp hy_pos
  have hyx : y ≠ x := (mem_erase.mp hy).1
  have hyd : y ≠ d := (mem_erase.mp (mem_of_mem_erase hy)).1
  have hyD : y ∈ D := mem_of_mem_erase (mem_of_mem_erase hy)
  have hRyw : R y w := hDw_red y hyD hyd
  have hRyw' : R y w' := hDw'_red y hyD (hdd ▸ hyd)
  -- 6. Show there is a red path `u - p1 - m0 - p2 - u'` with `p1 ≠ p2 ∈ P`, `m0 ∉ {u, u'}`!
  -- First: no `p ∈ P` can have 2 blue neighbours in `K'`, by `trial_k4_forced_defect` (since `K' × Q` is full blue)!
  have hP_K'_blue_le1 : ∀ p ∈ P, (K'.filter fun a => B a p).card ≤ 1 := by
    intro p hp
    by_contra hgt
    obtain ⟨t2, ht2f, t3, ht3f, ht23⟩ := one_lt_card.mp (show 1 < (K'.filter fun a => B a p).card by omega)
    have ht2K : t2 ∈ K' := (mem_filter.mp ht2f).1
    have ht3K : t3 ∈ K' := (mem_filter.mp ht3f).1
    have ht1_pos : 0 < ((K'.erase t2).erase t3).card := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨ht23.symm, ht3K⟩), card_erase_of_mem ht2K, hK']; decide
    obtain ⟨t1, ht1⟩ := card_pos.mp ht1_pos
    have ht13 : t1 ≠ t3 := (mem_erase.mp ht1).1
    have ht12 : t1 ≠ t2 := (mem_erase.mp (mem_of_mem_erase ht1)).1
    have ht1K : t1 ∈ K' := mem_of_mem_erase (mem_of_mem_erase ht1)
    have hK'_t : ({t1, t2, t3} : Finset α) ⊆ K' := by
      intro a ha; simp only [mem_insert, mem_singleton] at ha
      rcases ha with rfl | rfl | rfl <;> assumption
    exact trial_k4_forced_defect (x := x) (t1 := t1) (t2 := t2) (t3 := t3) hnoB hq12 hq13 hq23
      (fun h => hPq1 (h ▸ hp)) (fun h => hPq2 (h ▸ hp)) (fun h => hPq3 (h ▸ hp))
      (fun h => Finset.disjoint_left.mp hK'D ht1K (h ▸ hxD_mem))
      (fun h => Finset.disjoint_left.mp hK'D ht2K (h ▸ hxD_mem))
      (fun h => Finset.disjoint_left.mp hK'D ht3K (h ▸ hxD_mem))
      ht12 ht13 ht23 hBx1 hBx2 (mem_filter.mp ht2f).2 (mem_filter.mp ht3f).2
      (fun a1 ha1 c1 hc1 hnB => (hnB (hK'Q_full a1 (hK'_t ha1) c1 hc1)).elim)
      (hK'Q_full t1 ht1K q3 (by simp))
  -- Second: if `p ∈ P` sees `u_b ∈ {u, u'}` in blue (with `{u_r, u_b} = {u, u'}`), then `p` sees `{v, b, d, x}` in RED!
  have hP_blue_forces_4 : ∀ (p : β) (hp : p ∈ P) (ur ub : α),
      (ur = u ∧ ub = u') ∨ (ur = u' ∧ ub = u) → B ub p →
      R ur p ∧ R v p ∧ R b p ∧ R d p ∧ R x p := by
    intro p hp ur ub hor hBub
    have hurK : ur ∈ K' := hor.elim (fun h => h.1 ▸ huK) (fun h => h.1 ▸ hu'K)
    have hubK : ub ∈ K' := hor.elim (fun h => h.2 ▸ hu'K) (fun h => h.2 ▸ huK)
    have hurb : ur ≠ ub := hor.elim (fun h => by rw [h.1, h.2]; exact huu') (fun h => by rw [h.1, h.2]; exact huu'.symm)
    have hurv : ur ≠ v := hor.elim (fun h => h.1 ▸ huv) (fun h => h.1 ▸ hu'v)
    have hubv : ub ≠ v := hor.elim (fun h => h.2 ▸ hu'v) (fun h => h.2 ▸ huv)
    have hpq1 : p ≠ q1 := fun h => hPq1 (h ▸ hp)
    have hpq2 : p ≠ q2 := fun h => hPq2 (h ▸ hp)
    have hpq3 : p ≠ q3 := fun h => hPq3 (h ▸ hp)
    have hpw : p ≠ w := fun h => hPw (h ▸ hp)
    have hRur : R ur p := (hP_intact ur p hp).resolve_right fun hB => by
      have h2 : 2 ≤ (K'.filter fun a => B a p).card :=
        one_lt_card.mpr ⟨ur, mem_filter.mpr ⟨hurK, hB⟩, ub, mem_filter.mpr ⟨hubK, hBub⟩, hurb⟩
      have := hP_K'_blue_le1 p hp; omega
    have hRv : R v p := (hP_intact v p hp).resolve_right fun hB => by
      have h2 : 2 ≤ (K'.filter fun a => B a p).card :=
        one_lt_card.mpr ⟨v, mem_filter.mpr ⟨hvwK, hB⟩, ub, mem_filter.mpr ⟨hubK, hBub⟩, hubv.symm⟩
      have := hP_K'_blue_le1 p hp; omega
    have hnoB_h : ∀ h : α, h ∉ K' → B h w → ¬ B h p := fun h hhK hBhw hBhp =>
      hnoB (hasBipCycle_4 h v ur ub w q1 q2 p
        (fun e => hhK (e ▸ hvwK)) (fun e => hhK (e ▸ hurK)) (fun e => hhK (e ▸ hubK))
        hurv.symm hubv.symm hurb
        hw1 hw2 hpw.symm hq12 hpq1.symm hpq2.symm
        hBhw hBvw
        (hK'Q_full v hvwK q1 (by simp)) (hK'Q_full ur hurK q1 (by simp))
        (hK'Q_full ur hurK q2 (by simp)) (hK'Q_full ub hubK q2 (by simp))
        hBub hBhp)
    have hRb : R b p := (hP_intact b p hp).resolve_right (hnoB_h b hbK' hBbw)
    have hRd : R d p := (hP_intact d p hp).resolve_right
      (hnoB_h d (fun h => Finset.disjoint_left.mp hK'D h hdwD) hBdw)
    have hRx : R x p := (hP_intact x p hp).resolve_right fun hBxp =>
      hnoB (hasBipCycle_4 x ur v ub q1 q2 q3 p
        (fun e => Finset.disjoint_left.mp hK'D hurK (e ▸ hxD_mem))
        (fun e => Finset.disjoint_left.mp hK'D hvwK (e ▸ hxD_mem))
        (fun e => Finset.disjoint_left.mp hK'D hubK (e ▸ hxD_mem))
        hurv hurb hubv.symm
        hq12 hq13 hpq1.symm hq23 hpq2.symm hpq3.symm
        hBx1 (hK'Q_full ur hurK q1 (by simp))
        (hK'Q_full ur hurK q2 (by simp)) (hK'Q_full v hvwK q2 (by simp))
        (hK'Q_full v hvwK q3 (by simp)) (hK'Q_full ub hubK q3 (by simp))
        hBub hBxp)
    exact ⟨hRur, hRv, hRb, hRd, hRx⟩
  -- Third: construct `(p1, p2, m0)` with `p1 ≠ p2 ∈ P`, `m0 ∈ M := univ \ {u, u'}` (`|M| = 5`),
  -- `R u p1, R m0 p1, R m0 p2, R u' p2`!
  let M : Finset α := univ \ ({u, u'} : Finset α)
  have hM_card : M.card = 5 := by
    rw [card_sdiff, inter_eq_left.mpr (subset_univ _), card_univ, hcardA, card_pair huu']
  have hP_M_ge2 : ∀ p ∈ P, 2 ≤ (M.filter fun a => R a p).card := by
    intro p hp
    have hsub : (univ.filter fun a => R a p) ⊆ ({u, u'} : Finset α) ∪ (M.filter fun a => R a p) := by
      intro a ha
      by_cases hmem : a ∈ ({u, u'} : Finset α)
      · exact mem_union_left _ hmem
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hmem⟩, (mem_filter.mp ha).2⟩)
    have hle := (card_le_card hsub).trans (card_union_le _ _)
    rw [card_pair huu'] at hle
    have := hP_degR p hp; omega
  have h4_mem_M : ({v, b, d, x} : Finset α) ⊆ M ∧ ({v, b, d, x} : Finset α).card = 4 := by
    have hvb : v ≠ b := fun h => hbK' (h ▸ hvwK)
    have hvd : v ≠ d := fun h => Finset.disjoint_left.mp hK'D hvwK (h ▸ hdwD)
    have hvx : v ≠ x := fun h => Finset.disjoint_left.mp hK'D hvwK (h ▸ hxD_mem)
    have hbd : b ≠ d := fun h => hbD (h ▸ hdwD)
    have hbx : b ≠ x := fun h => hbD (h ▸ hxD_mem)
    refine ⟨fun a ha => mem_sdiff.mpr ⟨mem_univ _, ?_⟩, ?_⟩
    · simp only [mem_insert, mem_singleton] at ha ⊢
      rcases ha with rfl | rfl | rfl | rfl
      · rintro (h | h) <;> [exact huv h.symm; exact hu'v h.symm]
      · rintro (h | h) <;> [exact hbK' (h ▸ huK); exact hbK' (h ▸ hu'K)]
      · rintro (h | h) <;> [exact Finset.disjoint_left.mp hK'D huK (h ▸ hdwD); exact Finset.disjoint_left.mp hK'D hu'K (h ▸ hdwD)]
      · rintro (h | h) <;> [exact Finset.disjoint_left.mp hK'D huK (h ▸ hxD_mem); exact Finset.disjoint_left.mp hK'D hu'K (h ▸ hxD_mem)]
    · rw [card_insert_of_notMem (by simp [hvb, hvd, hvx]),
          card_insert_of_notMem (by simp [hbd, hbx]), card_pair hxw.symm]
  obtain ⟨p1, hp1P, p2, hp2P, hp12, m0, hm0M, hRup1, hRm1, hRm2, hRu'p2⟩ :
      ∃ p1 ∈ P, ∃ p2 ∈ P, p1 ≠ p2 ∧ ∃ m0 ∈ M, R u p1 ∧ R m0 p1 ∧ R m0 p2 ∧ R u' p2 := by
    obtain ⟨pa, hpaP, hRupa⟩ := hK'_red_in_P u huK
    obtain ⟨pb, hpbP, hRu'pb⟩ := hK'_red_in_P u' hu'K
    by_cases hBu' : ∃ p ∈ P, B u' p
    · obtain ⟨p1, hp1P, hBu'p1⟩ := hBu'
      obtain ⟨hRu1, hRv1, hRb1, hRd1, hRx1⟩ := hP_blue_forces_4 p1 hp1P u u' (Or.inl ⟨rfl, rfl⟩) hBu'p1
      have hp1pb : p1 ≠ pb := fun h => hdisj u' p1 ⟨h ▸ hRu'pb, hBu'p1⟩
      have hge4 : 4 ≤ (M.filter fun a => R a p1).card := by
        have hsub : ({v, b, d, x} : Finset α) ⊆ M.filter fun a => R a p1 := fun a ha =>
          mem_filter.mpr ⟨h4_mem_M.1 ha, by
            simp only [mem_insert, mem_singleton] at ha
            rcases ha with rfl | rfl | rfl | rfl <;> assumption⟩
        exact h4_mem_M.2 ▸ card_le_card hsub
      have hinter : ((M.filter fun a => R a p1) ∩ (M.filter fun a => R a pb)).Nonempty := by
        rw [← card_pos]
        have hcu := card_union_add_card_inter (M.filter fun a => R a p1) (M.filter fun a => R a pb)
        have hun : ((M.filter fun a => R a p1) ∪ (M.filter fun a => R a pb)).card ≤ 5 :=
          (card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))).trans (by omega)
        have := hP_M_ge2 pb hpbP; omega
      obtain ⟨m0, hm0⟩ := hinter
      exact ⟨p1, hp1P, pb, hpbP, hp1pb, m0, (mem_filter.mp (mem_inter.mp hm0).1).1,
        hRu1, (mem_filter.mp (mem_inter.mp hm0).1).2, (mem_filter.mp (mem_inter.mp hm0).2).2, hRu'pb⟩
    · by_cases hBu : ∃ p ∈ P, B u p
      · obtain ⟨p2, hp2P, hBup2⟩ := hBu
        obtain ⟨hRu'2, hRv2, hRb2, hRd2, hRx2⟩ := hP_blue_forces_4 p2 hp2P u' u (Or.inr ⟨rfl, rfl⟩) hBup2
        have hpap2 : pa ≠ p2 := fun h => hdisj u p2 ⟨h ▸ hRupa, hBup2⟩
        have hge4 : 4 ≤ (M.filter fun a => R a p2).card := by
          have hsub : ({v, b, d, x} : Finset α) ⊆ M.filter fun a => R a p2 := fun a ha =>
            mem_filter.mpr ⟨h4_mem_M.1 ha, by
              simp only [mem_insert, mem_singleton] at ha
              rcases ha with rfl | rfl | rfl | rfl <;> assumption⟩
          exact h4_mem_M.2 ▸ card_le_card hsub
        have hinter : ((M.filter fun a => R a pa) ∩ (M.filter fun a => R a p2)).Nonempty := by
          rw [← card_pos]
          have hcu := card_union_add_card_inter (M.filter fun a => R a pa) (M.filter fun a => R a p2)
          have hun : ((M.filter fun a => R a pa) ∪ (M.filter fun a => R a p2)).card ≤ 5 :=
            (card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))).trans (by omega)
          have := hP_M_ge2 pa hpaP; omega
        obtain ⟨m0, hm0⟩ := hinter
        exact ⟨pa, hpaP, p2, hp2P, hpap2, m0, (mem_filter.mp (mem_inter.mp hm0).1).1,
          hRupa, (mem_filter.mp (mem_inter.mp hm0).1).2, (mem_filter.mp (mem_inter.mp hm0).2).2, hRu'2⟩
      · -- All 3 columns of `P` see BOTH `u` and `u'` in RED! Pigeonhole `3 * 2 = 6 > 5 = |M|`!
        push Not at hBu' hBu
        obtain ⟨ep, hep_inj, hep_mem⟩ := finset_enum P hP
        let c0 := ep ⟨0, by decide⟩; let c1 := ep ⟨1, by decide⟩; let c2 := ep ⟨2, by decide⟩
        have hc01 : c0 ≠ c1 := fun h => by have := congrArg Fin.val (hep_inj h); simp at this
        have hc02 : c0 ≠ c2 := fun h => by have := congrArg Fin.val (hep_inj h); simp at this
        have hc12 : c1 ≠ c2 := fun h => by have := congrArg Fin.val (hep_inj h); simp at this
        let S0 := M.filter fun a => R a c0
        let S1 := M.filter fun a => R a c1
        let S2 := M.filter fun a => R a c2
        have hS0 : 2 ≤ S0.card := hP_M_ge2 c0 (hep_mem _)
        have hS1 : 2 ≤ S1.card := hP_M_ge2 c1 (hep_mem _)
        have hS2 : 2 ≤ S2.card := hP_M_ge2 c2 (hep_mem _)
        have hex_pair : (S0 ∩ S1).Nonempty ∨ (S0 ∩ S2).Nonempty ∨ (S1 ∩ S2).Nonempty := by
          by_contra hnone; push Not at hnone
          have hd01 : Disjoint S0 S1 := Finset.disjoint_iff_inter_eq_empty.mpr hnone.1
          have hd02 : Disjoint S0 S2 := Finset.disjoint_iff_inter_eq_empty.mpr hnone.2.1
          have hd12 : Disjoint S1 S2 := Finset.disjoint_iff_inter_eq_empty.mpr hnone.2.2
          have hun : (S0 ∪ (S1 ∪ S2)).card ≤ 5 :=
            (card_le_card (union_subset (filter_subset _ _) (union_subset (filter_subset _ _) (filter_subset _ _)))).trans (by omega)
          rw [card_union_of_disjoint (disjoint_union_right.mpr ⟨hd01, hd02⟩), card_union_of_disjoint hd12] at hun
          omega
        have hall_R : ∀ p ∈ P, R u p ∧ R u' p := fun p hp =>
          ⟨(hP_intact u p hp).resolve_right (hBu p hp), (hP_intact u' p hp).resolve_right (hBu' p hp)⟩
        rcases hex_pair with ⟨m0, hm0⟩ | ⟨m0, hm0⟩ | ⟨m0, hm0⟩
        · exact ⟨c0, hep_mem _, c1, hep_mem _, hc01, m0, (mem_filter.mp (mem_inter.mp hm0).1).1,
            (hall_R c0 (hep_mem _)).1, (mem_filter.mp (mem_inter.mp hm0).1).2,
            (mem_filter.mp (mem_inter.mp hm0).2).2, (hall_R c1 (hep_mem _)).2⟩
        · exact ⟨c0, hep_mem _, c2, hep_mem _, hc02, m0, (mem_filter.mp (mem_inter.mp hm0).1).1,
            (hall_R c0 (hep_mem _)).1, (mem_filter.mp (mem_inter.mp hm0).1).2,
            (mem_filter.mp (mem_inter.mp hm0).2).2, (hall_R c2 (hep_mem _)).2⟩
        · exact ⟨c1, hep_mem _, c2, hep_mem _, hc12, m0, (mem_filter.mp (mem_inter.mp hm0).1).1,
            (hall_R c1 (hep_mem _)).1, (mem_filter.mp (mem_inter.mp hm0).1).2,
            (mem_filter.mp (mem_inter.mp hm0).2).2, (hall_R c2 (hep_mem _)).2⟩
  -- 7. Pick `h ∈ {x, y}` different from `m0` and close RED `C_8`: `pts = [u, m0, u', h]`, `cols = [p1, p2, w', w]`!
  obtain ⟨h, hhD, hhm0, hRhw, hRhw'⟩ : ∃ h ∈ D, h ≠ m0 ∧ R h w ∧ R h w' := by
    by_cases hxm0 : x = m0
    · exact ⟨y, hyD, fun h => hyx (h.trans hxm0.symm), hRyw, hRyw'⟩
    · exact ⟨x, hxD_mem, hxm0, hRxw, hRxw'⟩
  have hm0_neu : m0 ≠ u ∧ m0 ≠ u' := by
    have := (mem_sdiff.mp hm0M).2; simp only [mem_insert, mem_singleton, not_or] at this; exact this
  exact hnoR (hasBipCycle_4 u m0 u' h p1 p2 w' w
    hm0_neu.1.symm huu' (fun e => Finset.disjoint_left.mp hK'D huK (e ▸ hhD))
    hm0_neu.2 hhm0.symm (fun e => Finset.disjoint_left.mp hK'D hu'K (e ▸ hhD))
    hp12 (fun e => hPw' (e ▸ hp1P)) (fun e => hPw (e ▸ hp1P))
    (fun e => hPw' (e ▸ hp2P)) (fun e => hPw (e ▸ hp2P)) hww'.symm
    hRup1 hRm1 hRm2 hRu'p2 hRu'w' hRhw' hRhw hRuw)

omit [Fintype α] in
/-- `k ≥ 5` Blue Closure (`ALLK_HOSTS_COMPLETE.md` §3.4 line 112):
    In `(insert x K') × (insert w Q)`, if `x` has ≥ 2 blue neighbours in `Q`, `K' × Q` has ≤ 1 defect,
    and `w` has ≥ `k - 3` blue neighbours in `K'`, then `B` contains a `2k`-cycle! -/
private lemma a3_balanced_clique_blue_D_k5 {k : ℕ} (hk5 : 5 ≤ k)
    {B : α → β → Prop} (hnoB : ¬ HasBipCycle B k)
    {K' : Finset α} {Q : Finset β} {x : α} {w : β}
    (hK'_card : K'.card = k - 1) (hQ : Q.card = k - 1)
    (hxK' : x ∉ K') (hwQ : w ∉ Q)
    (hK'Q_red_le1 : ((K' ×ˢ Q).filter fun p => ¬ B p.1 p.2).card ≤ 1)
    (hx_blue : 2 ≤ (Q.filter fun q => B x q).card)
    (hw_blue : k - 3 ≤ (K'.filter fun u => B u w).card) :
    False := by
  let S : Finset α := insert x K'
  let T : Finset β := insert w Q
  have hcardS : Fintype.card S = k := by rw [Fintype.card_coe, card_insert_of_notMem hxK', hK'_card]; omega
  have hcardT : Fintype.card T = k := by rw [Fintype.card_coe, card_insert_of_notMem hwQ, hQ]; omega
  have hnoB_ST : ¬ HasBipCycle (fun (a : S) (c : T) => B a.1 c.1) k := fun h => hnoB (HasBipCycle.of_subset h)
  obtain ⟨H', hsub, hnoH', hcl⟩ := exists_maximal_bip_no_cycle (by omega) hcardS hcardT _ hnoB_ST
  have hdegA_mono : ∀ a : S, (univ.filter fun c : T => B a.1 c.1).card ≤ (univ.filter (H' a)).card :=
    fun a => card_le_card fun c hc => mem_filter.mpr ⟨mem_univ _, hsub a c (mem_filter.mp hc).2⟩
  have hdegB_mono : ∀ c : T, (univ.filter fun a : S => B a.1 c.1).card ≤ (univ.filter fun a => H' a c).card :=
    fun c => card_le_card fun a ha => mem_filter.mpr ⟨mem_univ _, hsub a c (mem_filter.mp ha).2⟩
  have hfill_K'Q : ∀ a : S, a.1 ∈ K' → ∀ c : T, c.1 ∈ Q → H' a c := by
    intro a haK' c hcQ
    by_contra hnot
    have hda : k - 2 ≤ (univ.filter fun c' : T => B a.1 c'.1).card := by
      have h1 : k - 2 ≤ (Q.filter fun q => B a.1 q).card := by
        have hsum := card_filter_add_not Q (fun q => B a.1 q)
        have hnb : (Q.filter fun q => ¬ B a.1 q).card ≤ ((K' ×ˢ Q).filter fun p => ¬ B p.1 p.2).card :=
          card_le_card_of_injOn (fun q => (a.1, q))
            (fun q hq => mem_filter.mpr ⟨mem_product.mpr ⟨haK', (mem_filter.mp hq).1⟩, (mem_filter.mp hq).2⟩)
            (fun _ _ _ _ h => (Prod.mk.inj h).2)
        omega
      have h2 : (Q.filter fun q => B a.1 q).card ≤ (univ.filter fun c' : T => B a.1 c'.1).card :=
        card_le_card_of_injOn (fun q => if h : q ∈ T then (⟨q, h⟩ : T) else c)
          (fun q hq => by
            have hqT : q ∈ T := mem_insert_of_mem (mem_filter.mp hq).1
            dsimp only; rw [dite_eq_left hqT]; exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hq).2⟩)
          (fun q1 h1 q2 h2 hEq => by
            dsimp only at hEq
            rw [dite_eq_left (mem_insert_of_mem (mem_filter.mp h1).1),
                dite_eq_left (mem_insert_of_mem (mem_filter.mp h2).1)] at hEq
            exact congrArg Subtype.val hEq)
      omega
    have hdc : k - 2 ≤ (univ.filter fun a' : S => B a'.1 c.1).card := by
      have h1 : k - 2 ≤ (K'.filter fun u => B u c.1).card := by
        have hsum := card_filter_add_not K' (fun u => B u c.1)
        have hnb : (K'.filter fun u => ¬ B u c.1).card ≤ ((K' ×ˢ Q).filter fun p => ¬ B p.1 p.2).card :=
          card_le_card_of_injOn (fun u => (u, c.1))
            (fun u hu => mem_filter.mpr ⟨mem_product.mpr ⟨(mem_filter.mp hu).1, hcQ⟩, (mem_filter.mp hu).2⟩)
            (fun _ _ _ _ h => (Prod.mk.inj h).1)
        omega
      have h2 : (K'.filter fun u => B u c.1).card ≤ (univ.filter fun a' : S => B a'.1 c.1).card :=
        card_le_card_of_injOn (fun u => if h : u ∈ S then (⟨u, h⟩ : S) else a)
          (fun u hu => by
            have huS : u ∈ S := mem_insert_of_mem (mem_filter.mp hu).1
            dsimp only; rw [dite_eq_left huS]; exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hu).2⟩)
          (fun u1 h1 u2 h2 hEq => by
            dsimp only at hEq
            rw [dite_eq_left (mem_insert_of_mem (mem_filter.mp h1).1),
                dite_eq_left (mem_insert_of_mem (mem_filter.mp h2).1)] at hEq
            exact congrArg Subtype.val hEq)
      omega
    have := hdegA_mono a; have := hdegB_mono c; have := hcl a c hnot; omega
  have hfill_SQ : ∀ a : S, ∀ c : T, c.1 ∈ Q → H' a c := by
    intro a c hcQ
    rcases mem_insert.mp a.2 with hax | haK'
    · by_contra hnot
      have hdx : 2 ≤ (univ.filter fun c' : T => B a.1 c'.1).card := by
        have hle : (Q.filter fun q => B x q).card ≤ (univ.filter fun c' : T => B a.1 c'.1).card :=
          card_le_card_of_injOn (fun q => if h : q ∈ T then (⟨q, h⟩ : T) else c)
            (fun q hq => by
              have hqT : q ∈ T := mem_insert_of_mem (mem_filter.mp hq).1
              dsimp only; rw [dite_eq_left hqT]; exact mem_filter.mpr ⟨mem_univ _, hax.symm ▸ (mem_filter.mp hq).2⟩)
            (fun q1 h1 q2 h2 hEq => by
              dsimp only at hEq
              rw [dite_eq_left (mem_insert_of_mem (mem_filter.mp h1).1),
                  dite_eq_left (mem_insert_of_mem (mem_filter.mp h2).1)] at hEq
              exact congrArg Subtype.val hEq)
        omega
      have hdc : k - 1 ≤ (univ.filter fun a' : S => H' a' c).card := by
        have hsub_K' : K'.attach.image (fun u => (⟨u.1, mem_insert_of_mem u.2⟩ : S)) ⊆
            univ.filter fun a' : S => H' a' c := fun a' ha' => by
          obtain ⟨u, _, rfl⟩ := mem_image.mp ha'
          exact mem_filter.mpr ⟨mem_univ _, hfill_K'Q _ u.2 c hcQ⟩
        have hcard_im : (K'.attach.image (fun u => (⟨u.1, mem_insert_of_mem u.2⟩ : S))).card = k - 1 := by
          rw [card_image_of_injective (f := fun u : K' => (⟨u.1, mem_insert_of_mem u.2⟩ : S)) _
              (fun _ _ h => Subtype.ext (congrArg (Subtype.val : S → α) h)), card_attach, hK'_card]
        exact hcard_im ▸ card_le_card hsub_K'
      have := hdegA_mono a; have := hcl a c hnot; omega
    · exact hfill_K'Q a haK' c hcQ
  apply hnoH'
  refine bip_ham_complete (by omega) hcardS hcardT fun a c => ?_
  rcases mem_insert.mp c.2 with hcw | hcQ
  · by_contra hnot
    have hda : k - 1 ≤ (univ.filter (H' a)).card := by
      have hsub_Q : Q.attach.image (fun q => (⟨q.1, mem_insert_of_mem q.2⟩ : T)) ⊆ univ.filter (H' a) :=
        fun c' hc' => by obtain ⟨q, _, rfl⟩ := mem_image.mp hc'; exact mem_filter.mpr ⟨mem_univ _, hfill_SQ a _ q.2⟩
      have hcard_im : (Q.attach.image (fun q => (⟨q.1, mem_insert_of_mem q.2⟩ : T))).card = k - 1 := by
        rw [card_image_of_injective (f := fun q : Q => (⟨q.1, mem_insert_of_mem q.2⟩ : T)) _
            (fun _ _ h => Subtype.ext (congrArg (Subtype.val : T → β) h)), card_attach, hQ]
      exact hcard_im ▸ card_le_card hsub_Q
    have hdw : 2 ≤ (univ.filter fun a' : S => B a'.1 c.1).card := by
      have h2 : (K'.filter fun u => B u w).card ≤ (univ.filter fun a' : S => B a'.1 c.1).card :=
        card_le_card_of_injOn (fun u => if h : u ∈ S then (⟨u, h⟩ : S) else a)
          (fun u hu => by
            have huS : u ∈ S := mem_insert_of_mem (mem_filter.mp hu).1
            dsimp only; rw [dite_eq_left huS]; exact mem_filter.mpr ⟨mem_univ _, hcw.symm ▸ (mem_filter.mp hu).2⟩)
          (fun u1 h1 u2 h2 hEq => by
            dsimp only at hEq
            rw [dite_eq_left (mem_insert_of_mem (mem_filter.mp h1).1),
                dite_eq_left (mem_insert_of_mem (mem_filter.mp h2).1)] at hEq
            exact congrArg Subtype.val hEq)
      omega
    have := hdegB_mono c; have := hcl a c hnot; omega
  · exact hfill_SQ a c hcQ

/-- Final Red Closure (`ALLK_HOSTS_COMPLETE.md` §3.4 line 123):
    Once every point of `E = insert b D` has ≤ 1 blue neighbour in `Q`, `R` contains a `2k`-cycle
    inside `E × (insert z0 Q)` for both `k ≥ 5` and `k = 4`! -/
private lemma a3_balanced_clique_red_close {k : ℕ} (hk : 4 ≤ k)
    {R B : α → β → Prop} (hval : ValidA3Del k R B) (hnoR : ¬ HasBipCycle R k)
    {P Q : Finset β} {w w' : β} {K : Finset α} {b : α}
    (hQ : Q.card = k - 1) (hww' : w ≠ w')
    (hwP : w ∉ P) (hw'P : w' ∉ P) (hwQ : w ∉ Q) (hw'Q : w' ∉ Q)
    (hQ_intact : ∀ a : α, ∀ q ∈ Q, R a q ∨ B a q)
    (hQ_degB : ∀ q ∈ Q, k ≤ (univ.filter fun a => B a q).card)
    (hbal_degR : ∀ z ∈ ({w, w'} : Finset β), (univ.filter fun a => R a z).card = k - 1)
    (hK_red_le1 : ∀ c : β, c ∉ P → (K.filter fun a => R a c).card ≤ 1)
    (hbK : b ∈ K) (hK'_card : (K.erase b).card = k - 1)
    (hE_card : (insert b (univ \ K)).card = k)
    (hbal_red_D : ∀ z ∈ ({w, w'} : Finset β), k - 2 ≤ ((univ \ K).filter fun a => R a z).card)
    (hb_w : ((insert w Q).filter fun c => B b c).card ≤ 1)
    (hb_w' : ((insert w' Q).filter fun c => B b c).card ≤ 1)
    (hE_blue_Q_le1 : ∀ a ∈ insert b (univ \ K), (Q.filter fun q => B a q).card ≤ 1) :
    False := by
  let K' : Finset α := K.erase b
  let D : Finset α := univ \ K
  let E : Finset α := insert b D
  have hK'_c : K'.card = k - 1 := hK'_card
  have hE_c : E.card = k := hE_card
  have hE_red_Q : ∀ a ∈ E, k - 2 ≤ (Q.filter fun q => R a q).card := by
    intro a ha
    have hsum := card_filter_add_not Q (fun q => R a q)
    have hnr : (Q.filter fun q => ¬ R a q).card ≤ (Q.filter fun q => B a q).card :=
      card_le_card fun q hq => mem_filter.mpr ⟨(mem_filter.mp hq).1,
        (hQ_intact a q (mem_filter.mp hq).1).resolve_left (mem_filter.mp hq).2⟩
    have := hE_blue_Q_le1 a ha; omega
  have hQ_blue_E_ge1 : ∀ q ∈ Q, 1 ≤ (E.filter fun a => B a q).card := by
    intro q hq
    have hsub : (univ.filter fun a => B a q) ⊆ K' ∪ (E.filter fun a => B a q) := by
      intro a ha; by_cases haK' : a ∈ K'
      · exact mem_union_left _ haK'
      · refine mem_union_right _ (mem_filter.mpr ⟨?_, (mem_filter.mp ha).2⟩)
        by_cases hab : a = b
        · exact mem_insert.mpr (Or.inl hab)
        · exact mem_insert_of_mem (mem_sdiff.mpr ⟨mem_univ _, fun haK => haK' (mem_erase.mpr ⟨hab, haK⟩)⟩)
    have hle := (card_le_card hsub).trans (card_union_le _ _)
    have := hQ_degB q hq; omega
  have hsum_EQ : ∑ q ∈ Q, (E.filter fun a => B a q).card ≤ k := by
    have h2 : ((E ×ˢ Q).filter fun p => B p.1 p.2).card ≤ ∑ a ∈ E, (Q.filter fun q => B a q).card := by
      have hsub : (E ×ˢ Q).filter (fun p => B p.1 p.2) ⊆
          E.biUnion fun a => (Q.filter fun q => B a q).image (fun q => (a, q)) := by
        intro ⟨a, q⟩ hp; obtain ⟨hprod, hB⟩ := mem_filter.mp hp; obtain ⟨ha, hq⟩ := mem_product.mp hprod
        exact mem_biUnion.mpr ⟨a, ha, mem_image.mpr ⟨q, mem_filter.mpr ⟨hq, hB⟩, rfl⟩⟩
      calc ((E ×ˢ Q).filter fun p => B p.1 p.2).card
          ≤ (E.biUnion fun a => (Q.filter fun q => B a q).image (fun q => (a, q))).card := card_le_card hsub
        _ ≤ ∑ a ∈ E, ((Q.filter fun q => B a q).image (fun q => (a, q))).card := card_biUnion_le
        _ = ∑ a ∈ E, (Q.filter fun q => B a q).card :=
            Finset.sum_congr rfl fun _ _ => card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)
    have h1' : ∑ q ∈ Q, (E.filter fun a => B a q).card ≤ ((E ×ˢ Q).filter fun p => B p.1 p.2).card := by
      have heq : ∑ q ∈ Q, (E.filter fun a => B a q).card =
          (Q.biUnion fun q => (E.filter fun a => B a q).image (fun a => (a, q))).card := by
        rw [card_biUnion]
        · exact Finset.sum_congr rfl fun _ _ => (card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)).symm
        · intro q1 _ q2 _ hq12; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro p h1 h2
          obtain ⟨_, _, rfl⟩ := mem_image.mp h1; obtain ⟨_, _, hEq⟩ := mem_image.mp h2
          exact hq12 (Prod.mk.inj hEq).2.symm
      rw [heq]
      refine card_le_card fun p hp => ?_
      obtain ⟨q, hq, ha'⟩ := mem_biUnion.mp hp
      obtain ⟨a, ha, rfl⟩ := mem_image.mp ha'
      exact mem_filter.mpr ⟨mem_product.mpr ⟨(mem_filter.mp ha).1, hq⟩, (mem_filter.mp ha).2⟩
    calc ∑ q ∈ Q, (E.filter fun a => B a q).card ≤ ((E ×ˢ Q).filter fun p => B p.1 p.2).card := h1'
      _ ≤ ∑ a ∈ E, (Q.filter fun q => B a q).card := h2
      _ ≤ ∑ _a ∈ E, 1 := Finset.sum_le_sum fun a ha => hE_blue_Q_le1 a ha
      _ = k := by rw [sum_const, smul_eq_mul, mul_one, hE_c]
  have hQ_blue_E_le2 : ∀ q ∈ Q, (E.filter fun a => B a q).card ≤ 2 := by
    intro q hq
    have hsplit : (E.filter fun a => B a q).card + ∑ q' ∈ Q.erase q, (E.filter fun a => B a q').card =
        ∑ q' ∈ Q, (E.filter fun a => B a q').card := add_sum_erase Q (fun q' => (E.filter fun a => B a q').card) hq
    have hrest : k - 2 ≤ ∑ q' ∈ Q.erase q, (E.filter fun a => B a q').card := by
      calc k - 2 = (Q.erase q).card := by rw [card_erase_of_mem hq, hQ]; omega
        _ = ∑ _q' ∈ Q.erase q, 1 := by rw [sum_const, smul_eq_mul, mul_one]
        _ ≤ ∑ q' ∈ Q.erase q, (E.filter fun a => B a q').card :=
            Finset.sum_le_sum fun q' hq' => hQ_blue_E_ge1 q' (mem_of_mem_erase hq')
    omega
  have hQ_red_E : ∀ q ∈ Q, k - 2 ≤ (E.filter fun a => R a q).card := by
    intro q hq
    have hsum := card_filter_add_not E (fun a => R a q)
    have hnr : (E.filter fun a => ¬ R a q).card ≤ (E.filter fun a => B a q).card :=
      card_le_card fun a ha => mem_filter.mpr ⟨(mem_filter.mp ha).1,
        (hQ_intact a q hq).resolve_left (mem_filter.mp ha).2⟩
    have := hQ_blue_E_le2 q hq; omega
  by_cases hk5 : 5 ≤ k
  · let Qw : Finset β := insert w Q
    apply hnoR
    refine HasBipCycle.of_subset (S := E) (T := Qw) ?_
    have hcardE : Fintype.card E = k := by rw [Fintype.card_coe, hE_c]
    have hcardQ' : Fintype.card Qw = k := by rw [Fintype.card_coe, card_insert_of_notMem hwQ, hQ]; omega
    refine bip_ham_of_all_ge_k_sub_2 hk5 hcardE hcardQ' ?_ ?_
    · intro a
      have h1 := hE_red_Q a.1 a.2
      have h2 : (Q.filter fun q => R a.1 q).card ≤ (univ.filter fun c : Qw => R a.1 c.1).card :=
        card_le_card_of_injOn (fun q => if h : q ∈ Qw then (⟨q, h⟩ : Qw) else ⟨w, mem_insert_self _ _⟩)
          (fun q hq => by
            dsimp only; rw [dite_eq_left (mem_insert_of_mem (mem_filter.mp hq).1)]
            exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hq).2⟩)
          (fun q1 h1 q2 h2 hEq => by
            dsimp only at hEq
            rw [dite_eq_left (mem_insert_of_mem (mem_filter.mp h1).1),
                dite_eq_left (mem_insert_of_mem (mem_filter.mp h2).1)] at hEq
            exact congrArg Subtype.val hEq)
      omega
    · intro c
      have heq : (univ.filter fun a : E => R a.1 c.1).card = (E.filter fun a => R a c.1).card :=
        card_bij (fun a _ => a.1) (fun a ha => mem_filter.mpr ⟨a.2, (mem_filter.mp ha).2⟩)
          (fun _ _ _ _ h => Subtype.ext h) (fun a ha => ⟨⟨a, (mem_filter.mp ha).1⟩,
            mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ha).2⟩, rfl⟩)
      rw [heq]
      rcases mem_insert.mp c.2 with hcw | hcQ
      · rw [hcw]
        exact (hbal_red_D w (by simp)).trans (card_le_card fun a ha =>
          mem_filter.mpr ⟨mem_insert_of_mem (mem_filter.mp ha).1, (mem_filter.mp ha).2⟩)
      · exact hQ_red_E c.1 hcQ
  · have hk4 : k = 4 := by omega
    by_cases hex_q0 : ∃ q0 ∈ Q, 2 ≤ (E.filter fun a => B a q0).card
    · obtain ⟨q0, hq0Q, hq0_ge2⟩ := hex_q0
      have hq_other_1 : ∀ q ∈ Q, q ≠ q0 → (E.filter fun a => B a q).card = 1 := by
        intro q hq hne
        have h1 : (E.filter fun a => B a q0).card + (E.filter fun a => B a q).card +
            ∑ q' ∈ (Q.erase q0).erase q, (E.filter fun a => B a q').card =
            ∑ q' ∈ Q, (E.filter fun a => B a q').card := by
          rw [← add_sum_erase Q (fun q' => (E.filter fun a => B a q').card) hq0Q, add_assoc,
              add_sum_erase (Q.erase q0) (fun q' => (E.filter fun a => B a q').card) (mem_erase.mpr ⟨hne, hq⟩)]
        have hrem : 1 ≤ ∑ q' ∈ (Q.erase q0).erase q, (E.filter fun a => B a q').card := by
          calc 1 = ((Q.erase q0).erase q).card := by
                rw [card_erase_of_mem (mem_erase.mpr ⟨hne, hq⟩), card_erase_of_mem hq0Q, hQ, hk4]
            _ = ∑ _q' ∈ (Q.erase q0).erase q, 1 := by rw [sum_const, smul_eq_mul, mul_one]
            _ ≤ _ := Finset.sum_le_sum fun q' hq' => hQ_blue_E_ge1 q' (mem_of_mem_erase (mem_of_mem_erase hq'))
        have := hQ_blue_E_ge1 q hq; omega
      have hQb_eq1 : (Q.filter fun q => B b q).card = 1 := by
        have htot_ge4 : 4 ≤ ∑ a ∈ E, (Q.filter fun q => B a q).card := by
          have h1 : 4 ≤ ∑ q ∈ Q, (E.filter fun a => B a q).card := by
            rw [← add_sum_erase Q (fun q' => (E.filter fun a => B a q').card) hq0Q]
            have hrem : 2 ≤ ∑ q' ∈ Q.erase q0, (E.filter fun a => B a q').card := by
              calc 2 = (Q.erase q0).card := by rw [card_erase_of_mem hq0Q, hQ, hk4]
                _ = ∑ _q' ∈ Q.erase q0, 1 := by rw [sum_const, smul_eq_mul, mul_one]
                _ ≤ _ := Finset.sum_le_sum fun q' hq' => hQ_blue_E_ge1 q' (mem_of_mem_erase hq')
            omega
          have h2 : ∑ q ∈ Q, (E.filter fun a => B a q).card ≤ ∑ a ∈ E, (Q.filter fun q => B a q).card := by
            have hsub1 : (Q.biUnion fun q => (E.filter fun a => B a q).image (fun a => (a, q))) ⊆
                E.biUnion fun a => (Q.filter fun q => B a q).image (fun q => (a, q)) := by
              intro p hp
              obtain ⟨q, hq, ha'⟩ := mem_biUnion.mp hp
              obtain ⟨a, ha, rfl⟩ := mem_image.mp ha'
              exact mem_biUnion.mpr ⟨a, (mem_filter.mp ha).1, mem_image.mpr ⟨q, mem_filter.mpr ⟨hq, (mem_filter.mp ha).2⟩, rfl⟩⟩
            have hc1 : (Q.biUnion fun q => (E.filter fun a => B a q).image (fun a => (a, q))).card =
                ∑ q ∈ Q, (E.filter fun a => B a q).card := by
              rw [card_biUnion]
              · exact Finset.sum_congr rfl fun _ _ => card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)
              · intro q1 _ q2 _ h12; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro p h1 h2
                obtain ⟨_, _, rfl⟩ := mem_image.mp h1; obtain ⟨_, _, hEq⟩ := mem_image.mp h2
                exact h12 (Prod.mk.inj hEq).2.symm
            calc ∑ q ∈ Q, (E.filter fun a => B a q).card
                = (Q.biUnion fun q => (E.filter fun a => B a q).image (fun a => (a, q))).card := hc1.symm
              _ ≤ (E.biUnion fun a => (Q.filter fun q => B a q).image (fun q => (a, q))).card := card_le_card hsub1
              _ ≤ ∑ a ∈ E, ((Q.filter fun q => B a q).image (fun q => (a, q))).card := card_biUnion_le
              _ = ∑ a ∈ E, (Q.filter fun q => B a q).card :=
                  Finset.sum_congr rfl fun _ _ => card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)
          omega
        have hsplit : (Q.filter fun q => B b q).card + ∑ a ∈ E.erase b, (Q.filter fun q => B a q).card =
            ∑ a ∈ E, (Q.filter fun q => B a q).card :=
          add_sum_erase E (fun a => (Q.filter fun q => B a q).card) (mem_insert_self _ _)
        have hrem : ∑ a ∈ E.erase b, (Q.filter fun q => B a q).card ≤ 3 := by
          calc _ ≤ ∑ _a ∈ E.erase b, 1 := Finset.sum_le_sum fun a ha => hE_blue_Q_le1 a (mem_of_mem_erase ha)
            _ = (E.erase b).card := by rw [sum_const, smul_eq_mul, mul_one]
            _ = 3 := by rw [card_erase_of_mem (mem_insert_self _ _), hE_c, hk4]
        have := hE_blue_Q_le1 b (mem_insert_self _ _)
        omega
      have hnBbw : ¬ B b w := fun h => by
        obtain ⟨q, hq⟩ := card_pos.mp (by omega : 0 < (Q.filter fun q => B b q).card)
        have h2 : 2 ≤ ((insert w Q).filter fun c => B b c).card :=
          one_lt_card.mpr ⟨w, mem_filter.mpr ⟨mem_insert_self _ _, h⟩,
            q, mem_filter.mpr ⟨mem_insert_of_mem (mem_filter.mp hq).1, (mem_filter.mp hq).2⟩,
            fun e => hwQ (e ▸ (mem_filter.mp hq).1)⟩
        omega
      have hnBbw' : ¬ B b w' := fun h => by
        obtain ⟨q, hq⟩ := card_pos.mp (by omega : 0 < (Q.filter fun q => B b q).card)
        have h2 : 2 ≤ ((insert w' Q).filter fun c => B b c).card :=
          one_lt_card.mpr ⟨w', mem_filter.mpr ⟨mem_insert_self _ _, h⟩,
            q, mem_filter.mpr ⟨mem_insert_of_mem (mem_filter.mp hq).1, (mem_filter.mp hq).2⟩,
            fun e => hw'Q (e ▸ (mem_filter.mp hq).1)⟩
        omega
      obtain ⟨z0, hz0_mem, hz0Q, hz0P, hRbz0⟩ : ∃ z0 ∈ ({w, w'} : Finset β), z0 ∉ Q ∧ z0 ∉ P ∧ R b z0 := by
        by_cases h1 : R b w
        · exact ⟨w, by simp, hwQ, hwP, h1⟩
        · by_cases h2 : R b w'
          · exact ⟨w', by simp, hw'Q, hw'P, h2⟩
          · exfalso
            obtain ⟨a1, a2, b1, b2, _, hk4a, hmiss⟩ := hval.2
            have ha12 : a1 ≠ a2 := hk4a hk4
            rcases hmiss b w ⟨h1, hnBbw⟩ with ⟨rfl, hw_b⟩ | ⟨rfl, hw_b⟩ <;>
              rcases hmiss b w' ⟨h2, hnBbw'⟩ with ⟨ha, hw'_b⟩ | ⟨ha, hw'_b⟩
            · exact hww' (hw_b.trans hw'_b.symm)
            · exact ha12 ha
            · exact ha12 ha.symm
            · exact hww' (hw_b.trans hw'_b.symm)
      have hz0_red_E : 3 ≤ (E.filter fun a => R a z0).card := by
        have hsub : (univ.filter fun a => R a z0) ⊆ E.filter fun a => R a z0 := fun a ha => by
          refine mem_filter.mpr ⟨?_, (mem_filter.mp ha).2⟩
          by_cases hab : a = b
          · exact mem_insert.mpr (Or.inl hab)
          · by_cases haK : a ∈ K
            · exfalso
              have h2 : 2 ≤ (K.filter fun t => R t z0).card :=
                one_lt_card.mpr ⟨a, mem_filter.mpr ⟨haK, (mem_filter.mp ha).2⟩, b, mem_filter.mpr ⟨hbK, hRbz0⟩, hab⟩
              have := hK_red_le1 z0 hz0P; omega
            · exact mem_insert_of_mem (mem_sdiff.mpr ⟨mem_univ _, haK⟩)
        have := card_le_card hsub; rw [hbal_degR z0 hz0_mem, hk4] at this; omega
      let Qz : Finset β := insert z0 Q
      apply hnoR
      rw [hk4]
      refine HasBipCycle.of_subset (S := E) (T := Qz) ?_
      have hcardE : Fintype.card E = 4 := by rw [Fintype.card_coe, hE_c, hk4]
      have hcardQ' : Fintype.card Qz = 4 := by rw [Fintype.card_coe, card_insert_of_notMem hz0Q, hQ, hk4]
      refine bip_ham_k4_three_deg3 hcardE hcardQ' ?_ ?_ ⟨q0, mem_insert_of_mem hq0Q⟩ ?_
      · intro a
        have h1 := hE_red_Q a.1 a.2
        have h2 : (Q.filter fun q => R a.1 q).card ≤ (univ.filter fun c : Qz => R a.1 c.1).card :=
          card_le_card_of_injOn (fun q => if h : q ∈ Qz then (⟨q, h⟩ : Qz) else ⟨z0, mem_insert_self _ _⟩)
            (fun q hq => by
              dsimp only; rw [dite_eq_left (mem_insert_of_mem (mem_filter.mp hq).1)]
              exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hq).2⟩)
            (fun q1 h1 q2 h2 hEq => by
              dsimp only at hEq
              rw [dite_eq_left (mem_insert_of_mem (mem_filter.mp h1).1),
                  dite_eq_left (mem_insert_of_mem (mem_filter.mp h2).1)] at hEq
              exact congrArg Subtype.val hEq)
        omega
      · intro c
        have heq : (univ.filter fun a : E => R a.1 c.1).card = (E.filter fun a => R a c.1).card :=
          card_bij (fun a _ => a.1) (fun a ha => mem_filter.mpr ⟨a.2, (mem_filter.mp ha).2⟩)
            (fun _ _ _ _ h => Subtype.ext h) (fun a ha => ⟨⟨a, (mem_filter.mp ha).1⟩,
              mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ha).2⟩, rfl⟩)
        rw [heq]
        rcases mem_insert.mp c.2 with hcz | hcQ
        · rw [hcz]; omega
        · have := hQ_red_E c.1 hcQ; omega
      · intro c hne
        have heq : (univ.filter fun a : E => R a.1 c.1).card = (E.filter fun a => R a c.1).card :=
          card_bij (fun a _ => a.1) (fun a ha => mem_filter.mpr ⟨a.2, (mem_filter.mp ha).2⟩)
            (fun _ _ _ _ h => Subtype.ext h) (fun a ha => ⟨⟨a, (mem_filter.mp ha).1⟩,
              mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ha).2⟩, rfl⟩)
        rw [heq]
        rcases mem_insert.mp c.2 with hcz | hcQ
        · rw [hcz]; exact hz0_red_E
        · have hsum := card_filter_add_not E (fun a => R a c.1)
          have hnr : (E.filter fun a => ¬ R a c.1).card ≤ (E.filter fun a => B a c.1).card :=
            card_le_card fun a ha => mem_filter.mpr ⟨(mem_filter.mp ha).1,
              (hQ_intact a c.1 hcQ).resolve_left (mem_filter.mp ha).2⟩
          have h1 := hq_other_1 c.1 hcQ (fun h => hne (Subtype.ext h))
          omega
    · push Not at hex_q0
      let Qw : Finset β := insert w Q
      apply hnoR
      rw [hk4]
      refine HasBipCycle.of_subset (S := E) (T := Qw) ?_
      have hcardE : Fintype.card E = 4 := by rw [Fintype.card_coe, hE_c, hk4]
      have hcardQ' : Fintype.card Qw = 4 := by rw [Fintype.card_coe, card_insert_of_notMem hwQ, hQ, hk4]
      refine bip_ham_k4_three_deg3 hcardE hcardQ' ?_ ?_ ⟨w, mem_insert_self _ _⟩ ?_
      · intro a
        have h1 := hE_red_Q a.1 a.2
        have h2 : (Q.filter fun q => R a.1 q).card ≤ (univ.filter fun c : Qw => R a.1 c.1).card :=
          card_le_card_of_injOn (fun q => if h : q ∈ Qw then (⟨q, h⟩ : Qw) else ⟨w, mem_insert_self _ _⟩)
            (fun q hq => by
              dsimp only; rw [dite_eq_left (mem_insert_of_mem (mem_filter.mp hq).1)]
              exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hq).2⟩)
            (fun q1 h1 q2 h2 hEq => by
              dsimp only at hEq
              rw [dite_eq_left (mem_insert_of_mem (mem_filter.mp h1).1),
                  dite_eq_left (mem_insert_of_mem (mem_filter.mp h2).1)] at hEq
              exact congrArg Subtype.val hEq)
        omega
      · intro c
        have heq : (univ.filter fun a : E => R a.1 c.1).card = (E.filter fun a => R a c.1).card :=
          card_bij (fun a _ => a.1) (fun a ha => mem_filter.mpr ⟨a.2, (mem_filter.mp ha).2⟩)
            (fun _ _ _ _ h => Subtype.ext h) (fun a ha => ⟨⟨a, (mem_filter.mp ha).1⟩,
              mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ha).2⟩, rfl⟩)
        rw [heq]
        rcases mem_insert.mp c.2 with hcw | hcQ
        · rw [hcw]
          have hsub_DE : (D.filter fun a => R a w) ⊆ E.filter fun a => R a w := fun a ha =>
            mem_filter.mpr ⟨mem_insert_of_mem (mem_filter.mp ha).1, (mem_filter.mp ha).2⟩
          have h1 := (hbal_red_D w (by simp)).trans (card_le_card hsub_DE)
          omega
        · have := hQ_red_E c.1 hcQ; omega
      · intro c hne
        have hcQ : c.1 ∈ Q := (mem_insert.mp c.2).resolve_left fun h => hne (Subtype.ext h)
        have heq : (univ.filter fun a : E => R a.1 c.1).card = (E.filter fun a => R a c.1).card :=
          card_bij (fun a _ => a.1) (fun a ha => mem_filter.mpr ⟨a.2, (mem_filter.mp ha).2⟩)
            (fun _ _ _ _ h => Subtype.ext h) (fun a ha => ⟨⟨a, (mem_filter.mp ha).1⟩,
              mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ha).2⟩, rfl⟩)
        rw [heq]
        have hsum := card_filter_add_not E (fun a => R a c.1)
        have hnr : (E.filter fun a => ¬ R a c.1).card ≤ (E.filter fun a => B a c.1).card :=
          card_le_card fun a ha => mem_filter.mpr ⟨(mem_filter.mp ha).1,
            (hQ_intact a c.1 hcQ).resolve_left (mem_filter.mp ha).2⟩
        have := hex_q0 c.1 hcQ; omega

/-- `k = 4` Blue-in-`Q` Contradiction (`ALLK_HOSTS_COMPLETE.md` §3.4 lines 113-122):
    Dispatches between Subcase A (`k4_clique_subcase_A`) and Subcase B (`k4_clique_subcase_B`)! -/
private lemma a3_balanced_clique_blue_D_k4
    (hcardA : Fintype.card α = 7)
    {R B : α → β → Prop} (hval : ValidA3Del 4 R B)
    (hnoR : ¬ HasBipCycle R 4) (hnoB : ¬ HasBipCycle B 4)
    {P Q : Finset β} {w w' : β} {K : Finset α} {b x : α}
    (hP : P.card = 3) (hQ : Q.card = 3) (hPQ : Disjoint P Q)
    (hww' : w ≠ w')
    (hwP : w ∉ P) (hw'P : w' ∉ P) (hwQ : w ∉ Q) (hw'Q : w' ∉ Q)
    (hP_intact : ∀ a : α, ∀ p ∈ P, R a p ∨ B a p)
    (hQ_intact : ∀ a : α, ∀ q ∈ Q, R a q ∨ B a q)
    (hP_degR : ∀ p ∈ P, 4 ≤ (univ.filter fun a => R a p).card)
    (hbal_degB : ∀ z ∈ ({w, w'} : Finset β), (univ.filter fun a => B a z).card = 3)
    (hbal_miss : ∀ z ∈ ({w, w'} : Finset β), (univ.filter fun a => Missing R B a z).card = 1)
    (hK_red_le1 : ∀ c : β, c ∉ P → (K.filter fun a => R a c).card ≤ 1)
    (hbal_blue_K : ∀ z ∈ ({w, w'} : Finset β), 2 ≤ (K.filter fun a => B a z).card)
    (hbK : b ∈ K) (hK'_card : (K.erase b).card = 3)
    (hD_card : (univ \ K).card = 3) (hbD : b ∉ univ \ K) (hxD : x ∈ univ \ K)
    (hb_w : ((insert w Q).filter fun c => B b c).card ≤ 1)
    (hQb_le1 : (Q.filter fun q => B b q).card ≤ 1)
    (hK'Q_red_le1 : (((K.erase b) ×ˢ Q).filter fun p => ¬ B p.1 p.2).card ≤ 1)
    (hBbw_imp_full : (B b w ∨ B b w') → ∀ a ∈ K.erase b, ∀ q ∈ Q, B a q)
    (hx_blue : 2 ≤ (Q.filter fun q => B x q).card)
    (hK'_red_in_P : ∀ a ∈ K.erase b, ∃ p ∈ P, R a p) :
    False := by
  let K' : Finset α := K.erase b
  let D : Finset α := univ \ K
  change ((K' ×ˢ Q).filter fun p => ¬ B p.1 p.2).card ≤ 1 at hK'Q_red_le1
  have hQ_notP : ∀ q ∈ Q, q ∉ P := fun q hq h => Finset.disjoint_left.mp hPQ h hq
  obtain ⟨q1, hq1f, q2, hq2f, hq12⟩ := one_lt_card.mp (show 1 < (Q.filter fun q => B x q).card by omega)
  have hq1Q : q1 ∈ Q := (mem_filter.mp hq1f).1
  have hq2Q : q2 ∈ Q := (mem_filter.mp hq2f).1
  have hBx1 : B x q1 := (mem_filter.mp hq1f).2
  have hBx2 : B x q2 := (mem_filter.mp hq2f).2
  have hq3_pos : 0 < ((Q.erase q1).erase q2).card := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hq12.symm, hq2Q⟩), card_erase_of_mem hq1Q, hQ]; decide
  obtain ⟨q3, hq3⟩ := card_pos.mp hq3_pos
  have hq23 : q2 ≠ q3 := (mem_erase.mp hq3).1.symm
  have hq13 : q1 ≠ q3 := (mem_erase.mp (mem_of_mem_erase hq3)).1.symm
  have hq3Q : q3 ∈ Q := mem_of_mem_erase (mem_of_mem_erase hq3)
  have hQ_eq : Q = {q1, q2, q3} := eq_of_subset_of_card_le (by
    intro q hq
    by_cases h1 : q = q1
    · simp [h1]
    · by_cases h2 : q = q2
      · simp [h2]
      · have hqer : q ∈ (Q.erase q1).erase q2 := mem_erase.mpr ⟨h2, mem_erase.mpr ⟨h1, hq⟩⟩
        have h1c : ((Q.erase q1).erase q2).card = 1 := by
          rw [card_erase_of_mem (mem_erase.mpr ⟨hq12.symm, hq2Q⟩), card_erase_of_mem hq1Q, hQ]
        have hqeq : q = q3 := card_le_one.mp (by omega : ((Q.erase q1).erase q2).card ≤ 1) q hqer q3 hq3
        simp [hqeq])
    (by rw [card_insert_of_notMem (by simp [hq12, hq13]), card_pair hq23, hQ])
  have hmiss_disj : ∀ a, ¬ (Missing R B a w ∧ Missing R B a w') := by
    obtain ⟨a1, a2, b1, b2, _, hk4a, hmiss⟩ := hval.2
    have ha12 : a1 ≠ a2 := hk4a rfl
    intro a ⟨hmw, hmw'⟩
    rcases hmiss a w hmw with ⟨rfl, hw_b⟩ | ⟨rfl, hw_b⟩ <;>
      rcases hmiss a w' hmw' with ⟨ha, hw'_b⟩ | ⟨ha, hw'_b⟩
    · exact hww' (hw_b.trans hw'_b.symm)
    · exact ha12 ha
    · exact ha12 ha.symm
    · exact hww' (hw_b.trans hw'_b.symm)
  by_cases hex2 : ∃ z ∈ ({w, w'} : Finset β), 2 ≤ (K'.filter fun a => B a z).card
  · obtain ⟨z0, hz0, hz0_ge2⟩ := hex2
    obtain ⟨t2, ht2f, t3, ht3f, ht23⟩ := one_lt_card.mp (show 1 < (K'.filter fun a => B a z0).card by omega)
    have ht2K : t2 ∈ K' := (mem_filter.mp ht2f).1
    have ht3K : t3 ∈ K' := (mem_filter.mp ht3f).1
    have ht1_pos : 0 < ((K'.erase t2).erase t3).card := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨ht23.symm, ht3K⟩), card_erase_of_mem ht2K, hK'_card]; decide
    obtain ⟨u, hu⟩ := card_pos.mp ht1_pos
    have hut3 : u ≠ t3 := (mem_erase.mp hu).1
    have hut2 : u ≠ t2 := (mem_erase.mp (mem_of_mem_erase hu)).1
    have huK' : u ∈ K' := mem_of_mem_erase (mem_of_mem_erase hu)
    have hK'_eq : K' = {u, t2, t3} := eq_of_subset_of_card_le (by
      intro a ha
      by_cases h2 : a = t2
      · simp [h2]
      · by_cases h3 : a = t3
        · simp [h3]
        · have haer : a ∈ (K'.erase t2).erase t3 := mem_erase.mpr ⟨h3, mem_erase.mpr ⟨h2, ha⟩⟩
          have h1c : ((K'.erase t2).erase t3).card = 1 := by
            rw [card_erase_of_mem (mem_erase.mpr ⟨ht23.symm, ht3K⟩), card_erase_of_mem ht2K, hK'_card]
          have haeq : a = u := card_le_one.mp (by omega : ((K'.erase t2).erase t3).card ≤ 1) a haer u hu
          simp [haeq])
      (by rw [card_insert_of_notMem (by simp [hut2, hut3]), card_pair ht23, hK'_card])
    have huniq_def : ∀ u1 ∈ ({u, t2, t3} : Finset α), ∀ c1 ∈ ({q1, q2, q3} : Finset β), ¬ B u1 c1 →
        ∀ u2 ∈ ({u, t2, t3} : Finset α), ∀ c2 ∈ ({q1, q2, q3} : Finset β), ¬ B u2 c2 → u1 = u2 ∧ c1 = c2 := by
      intro u1 hu1 c1 hc1 hn1 u2 hu2 c2 hc2 hn2
      have hEq := card_le_one.mp hK'Q_red_le1 (u1, c1)
        (mem_filter.mpr ⟨mem_product.mpr ⟨hK'_eq.symm ▸ hu1, hQ_eq.symm ▸ hc1⟩, hn1⟩) (u2, c2)
        (mem_filter.mpr ⟨mem_product.mpr ⟨hK'_eq.symm ▸ hu2, hQ_eq.symm ▸ hc2⟩, hn2⟩)
      exact Prod.mk.inj hEq
    have hz0Q : z0 ∉ Q := pair_cases hz0 (· ▸ hwQ) (· ▸ hw'Q)
    have hnBuq3 : ¬ B u q3 := trial_k4_forced_defect (z := z0) (x := x) (t1 := u) (t2 := t2) (t3 := t3)
      hnoB hq12 hq13 hq23
      (fun h => hz0Q (h ▸ hq1Q)) (fun h => hz0Q (h ▸ hq2Q)) (fun h => hz0Q (h ▸ hq3Q))
      (fun h => (mem_sdiff.mp hxD).2 (mem_of_mem_erase (h ▸ huK')))
      (fun h => (mem_sdiff.mp hxD).2 (mem_of_mem_erase (h ▸ ht2K)))
      (fun h => (mem_sdiff.mp hxD).2 (mem_of_mem_erase (h ▸ ht3K)))
      hut2 hut3 ht23 hBx1 hBx2 (mem_filter.mp ht2f).2 (mem_filter.mp ht3f).2 huniq_def
    have hRuq3 : R u q3 := (hQ_intact u q3 hq3Q).resolve_right hnBuq3
    have hnBbw : ¬ B b w := fun h => hnBuq3 (hBbw_imp_full (Or.inl h) u huK' q3 hq3Q)
    have hnBbw' : ¬ B b w' := fun h => hnBuq3 (hBbw_imp_full (Or.inr h) u huK' q3 hq3Q)
    have hnoBu_bal : ∀ z ∈ ({w, w'} : Finset β), ¬ B u z ∧ B t2 z ∧ B t3 z := by
      intro z hz
      have hzQ : z ∉ Q := pair_cases hz (· ▸ hwQ) (· ▸ hw'Q)
      have hnb : ¬ B b z := pair_cases hz (· ▸ hnBbw) (· ▸ hnBbw')
      have hge2 : 2 ≤ (K'.filter fun a => B a z).card := by
        have hsub : (K.filter fun a => B a z) ⊆ K'.filter fun a => B a z := fun a ha =>
          mem_filter.mpr ⟨mem_erase.mpr ⟨fun h => hnb (h ▸ (mem_filter.mp ha).2), (mem_filter.mp ha).1⟩, (mem_filter.mp ha).2⟩
        have := (hbal_blue_K z hz).trans (card_le_card hsub); omega
      have hnu : ¬ B u z := by
        intro hBuz
        obtain ⟨y, hyf⟩ : ∃ y ∈ ({t2, t3} : Finset α), B y z := by
          by_contra hnone; push Not at hnone
          have hsub : (K'.filter fun a => B a z) ⊆ {u} := fun a ha => by
            have haK : a ∈ ({u, t2, t3} : Finset α) := hK'_eq ▸ (mem_filter.mp ha).1
            simp only [mem_insert, mem_singleton] at haK ⊢
            rcases haK with h1 | h2 | h3
            · exact h1
            · exact (hnone t2 (by simp) (h2 ▸ (mem_filter.mp ha).2)).elim
            · exact (hnone t3 (by simp) (h3 ▸ (mem_filter.mp ha).2)).elim
          have := (card_le_card hsub).trans (by rw [card_singleton]); omega
        rcases mem_insert.mp hyf.1 with hyt2 | h'
        · rw [hyt2] at hyf
          have hnBt3 : ¬ B t3 q3 := trial_k4_forced_defect (z := z) (x := x) (t1 := t3) (t2 := u) (t3 := t2)
            hnoB hq12 hq13 hq23
            (fun h => hzQ (h ▸ hq1Q)) (fun h => hzQ (h ▸ hq2Q)) (fun h => hzQ (h ▸ hq3Q))
            (fun h => (mem_sdiff.mp hxD).2 (mem_of_mem_erase (h ▸ ht3K)))
            (fun h => (mem_sdiff.mp hxD).2 (mem_of_mem_erase (h ▸ huK')))
            (fun h => (mem_sdiff.mp hxD).2 (mem_of_mem_erase (h ▸ ht2K)))
            hut3.symm ht23.symm hut2 hBx1 hBx2 hBuz hyf.2
            (fun a1 ha1 c1 hc1 hn1 a2 ha2 c2 hc2 hn2 =>
              huniq_def a1 (by simp only [mem_insert, mem_singleton] at ha1 ⊢; rcases ha1 with h | h | h; exact Or.inr (Or.inr h); exact Or.inl h; exact Or.inr (Or.inl h)) c1 hc1 hn1
                a2 (by simp only [mem_insert, mem_singleton] at ha2 ⊢; rcases ha2 with h | h | h; exact Or.inr (Or.inr h); exact Or.inl h; exact Or.inr (Or.inl h)) c2 hc2 hn2)
          exact hut3 (huniq_def u (by simp) q3 (by simp) hnBuq3 t3 (by simp) q3 (by simp) hnBt3).1
        · rw [mem_singleton.mp h'] at hyf
          have hnBt2 : ¬ B t2 q3 := trial_k4_forced_defect (z := z) (x := x) (t1 := t2) (t2 := u) (t3 := t3)
            hnoB hq12 hq13 hq23
            (fun h => hzQ (h ▸ hq1Q)) (fun h => hzQ (h ▸ hq2Q)) (fun h => hzQ (h ▸ hq3Q))
            (fun h => (mem_sdiff.mp hxD).2 (mem_of_mem_erase (h ▸ ht2K)))
            (fun h => (mem_sdiff.mp hxD).2 (mem_of_mem_erase (h ▸ huK')))
            (fun h => (mem_sdiff.mp hxD).2 (mem_of_mem_erase (h ▸ ht3K)))
            hut2.symm ht23 hut3 hBx1 hBx2 hBuz hyf.2
            (fun a1 ha1 c1 hc1 hn1 a2 ha2 c2 hc2 hn2 =>
              huniq_def a1 (by simp only [mem_insert, mem_singleton] at ha1 ⊢; rcases ha1 with h | h | h; exact Or.inr (Or.inl h); exact Or.inl h; exact Or.inr (Or.inr h)) c1 hc1 hn1
                a2 (by simp only [mem_insert, mem_singleton] at ha2 ⊢; rcases ha2 with h | h | h; exact Or.inr (Or.inl h); exact Or.inl h; exact Or.inr (Or.inr h)) c2 hc2 hn2)
          exact hut2 (huniq_def u (by simp) q3 (by simp) hnBuq3 t2 (by simp) q3 (by simp) hnBt2).1
      have hsub : (K'.filter fun a => B a z) ⊆ {t2, t3} := fun a ha => by
        have haK : a ∈ ({u, t2, t3} : Finset α) := hK'_eq ▸ (mem_filter.mp ha).1
        simp only [mem_insert, mem_singleton] at haK ⊢
        rcases haK with h1 | h2 | h3
        · exact (hnu (h1 ▸ (mem_filter.mp ha).2)).elim
        · exact Or.inl h2
        · exact Or.inr h3
      have heq : (K'.filter fun a => B a z) = {t2, t3} :=
        eq_of_subset_of_card_le hsub (by rw [card_pair ht23]; omega)
      have hm2 : t2 ∈ K'.filter fun a => B a z := heq.symm ▸ mem_insert_self t2 {t3}
      have hm3 : t3 ∈ K'.filter fun a => B a z := heq.symm ▸ mem_insert_of_mem (mem_singleton_self t3)
      exact ⟨hnu, (mem_filter.mp hm2).2, (mem_filter.mp hm3).2⟩
    have hK_eq : K = {b, u, t2, t3} := by
      rw [← insert_erase hbK]; change insert b K' = _; rw [hK'_eq]
    have hRb_q12 : R b q1 ∨ R b q2 := by
      by_contra hnot; push Not at hnot
      have hB1 : B b q1 := (hQ_intact b q1 hq1Q).resolve_left hnot.1
      have hB2 : B b q2 := (hQ_intact b q2 hq2Q).resolve_left hnot.2
      have h2 : 2 ≤ (Q.filter fun q => B b q).card :=
        one_lt_card.mpr ⟨q1, mem_filter.mpr ⟨hq1Q, hB1⟩, q2, mem_filter.mpr ⟨hq2Q, hB2⟩, hq12⟩
      omega
    exact k4_clique_subcase_A hval.1 hnoR hnoB hq12 hq13 hq23 hww'
      (fun h => hwQ (h ▸ hq1Q)) (fun h => hwQ (h ▸ hq2Q)) (fun h => hwQ (h ▸ hq3Q))
      (fun h => hw'Q (h ▸ hq1Q)) (fun h => hw'Q (h ▸ hq2Q)) (fun h => hw'Q (h ▸ hq3Q))
      (fun h => (mem_erase.mp huK').1 h.symm) (fun h => (mem_erase.mp ht2K).1 h.symm)
      (fun h => (mem_erase.mp ht3K).1 h.symm) hut2 hut3 ht23 hxD
      hbD (fun h => (mem_sdiff.mp h).2 (mem_of_mem_erase huK'))
      (fun h => (mem_sdiff.mp h).2 (mem_of_mem_erase ht2K))
      (fun h => (mem_sdiff.mp h).2 (mem_of_mem_erase ht3K))
      (fun a q hq => hQ_intact a q (hQ_eq.symm ▸ hq))
      (fun a ha q hq hne => by
        by_contra hnB; exact hne (huniq_def a ha q hq hnB u (by simp) q3 (by simp) hnBuq3))
      hRuq3 hBx1 hBx2 hnBbw hnBbw' (hnoBu_bal w (by simp)).1 (hnoBu_bal w' (by simp)).1
      (hnoBu_bal w (by simp)).2.1 (hnoBu_bal w (by simp)).2.2
      (hnoBu_bal w' (by simp)).2.1 (hnoBu_bal w' (by simp)).2.2
      hRb_q12
      (fun z hz => hK_eq ▸ hK_red_le1 z (pair_cases hz (· ▸ hwP) (· ▸ hw'P)))
      hmiss_disj (fun z hz => by have := hbal_miss z hz; omega)
      (fun z hz => hbal_degB z hz)
      (fun a => if haK : a ∈ K then Or.inl (hK_eq ▸ haK) else Or.inr (mem_sdiff.mpr ⟨mem_univ _, haK⟩))
  · push Not at hex2
    have hB_bal_b : ∀ z ∈ ({w, w'} : Finset β), B b z ∧ (K'.filter fun a => B a z).card = 1 := by
      intro z hz
      have hle1 : (K'.filter fun a => B a z).card ≤ 1 := by have := hex2 z hz; omega
      have hge2 : 2 ≤ (K.filter fun a => B a z).card := hbal_blue_K z hz
      have hsub : (K.filter fun a => B a z) ⊆ insert b (K'.filter fun a => B a z) := fun a ha => by
        by_cases hab : a = b
        · exact mem_insert.mpr (Or.inl hab)
        · exact mem_insert_of_mem (mem_filter.mpr ⟨mem_erase.mpr ⟨hab, (mem_filter.mp ha).1⟩, (mem_filter.mp ha).2⟩)
      have hBbz : B b z := by
        by_contra hnB
        have hsub' : (K.filter fun a => B a z) ⊆ K'.filter fun a => B a z := fun a ha =>
          mem_filter.mpr ⟨mem_erase.mpr ⟨fun h => hnB (h ▸ (mem_filter.mp ha).2), (mem_filter.mp ha).1⟩, (mem_filter.mp ha).2⟩
        have := card_le_card hsub'; omega
      have hge1 : 1 ≤ (K'.filter fun a => B a z).card := by
        have := (card_le_card hsub).trans (card_insert_le _ _); omega
      exact ⟨hBbz, by omega⟩
    have hRbQ : ∀ q ∈ ({q1, q2, q3} : Finset β), R b q := fun q hq => by
      have hqQ : q ∈ Q := hQ_eq.symm ▸ hq
      refine (hQ_intact b q hqQ).resolve_right fun hBbq => ?_
      have h2 : 2 ≤ ((insert w Q).filter fun c => B b c).card :=
        one_lt_card.mpr ⟨w, mem_filter.mpr ⟨mem_insert_self _ _, (hB_bal_b w (by simp)).1⟩,
          q, mem_filter.mpr ⟨mem_insert_of_mem hqQ, hBbq⟩, fun h => hwQ (h ▸ hqQ)⟩
      omega
    exact k4_clique_subcase_B hcardA hval.1 hnoR hnoB hP
      hq12 hq13 hq23 hww'
      (fun h => hwQ (h ▸ hq1Q)) (fun h => hwQ (h ▸ hq2Q)) (fun h => hwQ (h ▸ hq3Q))
      (fun h => hw'Q (h ▸ hq1Q)) (fun h => hw'Q (h ▸ hq2Q)) (fun h => hw'Q (h ▸ hq3Q))
      (hQ_notP q1 hq1Q) (hQ_notP q2 hq2Q) (hQ_notP q3 hq3Q) hwP hw'P
      hP_intact hP_degR hK'_card hD_card
      (notMem_erase _ _) hbD
      (Finset.disjoint_left.mpr fun a ha1 ha2 => (mem_sdiff.mp ha2).2 (mem_of_mem_erase ha1))
      ⟨x, hxD, hBx1, hBx2⟩
      (fun a q hq => hQ_intact a q (hQ_eq.symm ▸ hq))
      (fun a ha q hq => hBbw_imp_full (Or.inl (hB_bal_b w (by simp)).1) a ha q (hQ_eq.symm ▸ hq))
      hRbQ (hB_bal_b w (by simp)).1 (hB_bal_b w' (by simp)).1
      (fun z hz => (hB_bal_b z hz).2)
      (fun z hz => by
        rw [insert_erase hbK]
        exact hK_red_le1 z (pair_cases hz (· ▸ hwP) (· ▸ hw'P)))
      hmiss_disj (fun z hz => by have := hbal_miss z hz; omega)
      (fun z hz => hbal_degB z hz)
      (fun a => by
        by_cases hab : a = b
        · exact Or.inl hab
        · by_cases haK : a ∈ K
          · exact Or.inr (Or.inl (mem_erase.mpr ⟨hab, haK⟩))
          · exact Or.inr (Or.inr (mem_sdiff.mpr ⟨mem_univ _, haK⟩)))
      hK'_red_in_P

/-- **Clique Contradiction (`ALLK_HOSTS_COMPLETE.md` §3.4 lines 108-123):**
    In the two-balanced-column regime (`P, Q, w, w'`), `EndAdj F` CANNOT contain a `k`-clique! -/
private lemma a3_balanced_clique_contra [Fintype β] {k : ℕ} (hk : 4 ≤ k)
    (hcardA : Fintype.card α = 2 * k - 1)
    {R B : α → β → Prop} (hval : ValidA3Del k R B)
    (hnoR : ¬ HasBipCycle R k) (hnoB : ¬ HasBipCycle B k)
    {P Q : Finset β} {w w' : β}
    (hP : P.card = k - 1) (hQ : Q.card = k - 1) (hPQ : Disjoint P Q)
    (hww' : w ≠ w')
    (hwP : w ∉ P) (hw'P : w' ∉ P) (hwQ : w ∉ Q) (hw'Q : w' ∉ Q)
    (hP_intact : ∀ a : α, ∀ p ∈ P, R a p ∨ B a p)
    (hQ_intact : ∀ a : α, ∀ q ∈ Q, R a q ∨ B a q)
    (hP_degR : ∀ p ∈ P, k ≤ (univ.filter fun a => R a p).card)
    (hQ_degB : ∀ q ∈ Q, k ≤ (univ.filter fun a => B a q).card)
    (hbal_degR : ∀ z ∈ ({w, w'} : Finset β), (univ.filter fun a => R a z).card = k - 1)
    (hbal_degB : ∀ z ∈ ({w, w'} : Finset β), (univ.filter fun a => B a z).card = k - 1)
    (hbal_miss : ∀ z ∈ ({w, w'} : Finset β), (univ.filter fun a => Missing R B a z).card = 1)
    {F : P → Finset α} (hF_red : ∀ p : P, ∀ a ∈ F p, R a p.1)
    {K : Finset α} (hK : K.card = k)
    (hclq : ∀ u ∈ K, ∀ v ∈ K, u ≠ v → EndAdj F u v) :
    False := by
  let D : Finset α := univ \ K
  have hD_card : D.card = k - 1 := by
    rw [card_sdiff, inter_eq_left.mpr (subset_univ _), card_univ, hcardA, hK]; omega
  -- 1. Every column `c ∉ P` has at most ONE red neighbour in `K`!
  have hK_red_le1 : ∀ c : β, c ∉ P → (K.filter fun a => R a c).card ≤ 1 := fun c hcP =>
    card_le_one.mpr fun u hu v hv => by
      by_contra hne
      exact hnoR (bip_cycle_of_endAdj_outside_col hk hP hF_red
        (hclq u (mem_filter.mp hu).1 v (mem_filter.mp hv).1 hne) hcP
        (mem_filter.mp hu).2 (mem_filter.mp hv).2)
  have hQ_notP : ∀ q ∈ Q, q ∉ P := fun q hq h => Finset.disjoint_left.mp hPQ h hq
  -- 2. Every `q ∈ Q` has `≥ k - 1` blue nbrs in `K`; each `z ∈ {w, w'}` has `≥ k - 2` blue nbrs in `K`
  --    and `≥ k - 2` red nbrs in `D`!
  have hQ_blue_K : ∀ q ∈ Q, k - 1 ≤ (K.filter fun a => B a q).card := by
    intro q hq
    have hsum := card_filter_add_not K (fun a => B a q)
    have hnb : (K.filter fun a => ¬ B a q).card ≤ (K.filter fun a => R a q).card :=
      card_le_card fun a ha => mem_filter.mpr ⟨(mem_filter.mp ha).1,
        (hQ_intact a q hq).resolve_right (mem_filter.mp ha).2⟩
    have := hK_red_le1 q (hQ_notP q hq); omega
  have hbal_blue_K : ∀ z ∈ ({w, w'} : Finset β), k - 2 ≤ (K.filter fun a => B a z).card := by
    intro z hz
    have hzP : z ∉ P := pair_cases hz (· ▸ hwP) (· ▸ hw'P)
    have hsum := card_filter_add_not K (fun a => B a z)
    have hsub : (K.filter fun a => ¬ B a z) ⊆
        (K.filter fun a => R a z) ∪ (univ.filter fun a => Missing R B a z) := by
      intro a ha; by_cases hR : R a z
      · exact mem_union_left _ (mem_filter.mpr ⟨(mem_filter.mp ha).1, hR⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, hR, (mem_filter.mp ha).2⟩)
    have hle := (card_le_card hsub).trans (card_union_le _ _)
    have := hK_red_le1 z hzP; have := hbal_miss z hz; omega
  have hbal_red_D : ∀ z ∈ ({w, w'} : Finset β), k - 2 ≤ (D.filter fun a => R a z).card := by
    intro z hz
    have hzP : z ∉ P := pair_cases hz (· ▸ hwP) (· ▸ hw'P)
    have hsub : (univ.filter fun a => R a z) ⊆ (K.filter fun a => R a z) ∪ (D.filter fun a => R a z) := by
      intro a ha; by_cases haK : a ∈ K
      · exact mem_union_left _ (mem_filter.mpr ⟨haK, (mem_filter.mp ha).2⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, haK⟩, (mem_filter.mp ha).2⟩)
    have hle := (card_le_card hsub).trans (card_union_le _ _)
    have := hbal_degR z hz; have := hK_red_le1 z hzP; omega
  -- 3. For each `z ∈ {w, w'}`, some `b_z ∈ K` has `≤ 1` blue nbr in `insert z Q` (via `bip_ham_one_defect_B`)!
  have hex_bz : ∀ z ∈ ({w, w'} : Finset β), ∃ b ∈ K, ((insert z Q).filter fun c => B b c).card ≤ 1 := by
    intro z hz
    have hzQ : z ∉ Q := pair_cases hz (· ▸ hwQ) (· ▸ hw'Q)
    by_contra hall; push Not at hall
    let Qz : Finset β := insert z Q
    apply hnoB
    refine HasBipCycle.of_subset (S := K) (T := Qz) ?_
    have hcardK : Fintype.card K = k := by rw [Fintype.card_coe, hK]
    have hcardQ' : Fintype.card Qz = k := by rw [Fintype.card_coe, card_insert_of_notMem hzQ, hQ]; omega
    refine bip_ham_one_defect_B (by omega) hcardK hcardQ' ?_ ⟨z, mem_insert_self _ _⟩ ?_ ?_
    · intro a
      have heq : (univ.filter fun c : Qz => B a.1 c.1).card = (Qz.filter fun c => B a.1 c).card :=
        card_bij (fun c _ => c.1) (fun c hc => mem_filter.mpr ⟨c.2, (mem_filter.mp hc).2⟩)
          (fun _ _ _ _ h => Subtype.ext h) (fun c hc => ⟨⟨c, (mem_filter.mp hc).1⟩,
            mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hc).2⟩, rfl⟩)
      rw [heq]; exact hall a.1 a.2
    · have heq : (univ.filter fun a : K => B a.1 z).card = (K.filter fun a => B a z).card :=
        card_bij (fun a _ => a.1) (fun a ha => mem_filter.mpr ⟨a.2, (mem_filter.mp ha).2⟩)
          (fun _ _ _ _ h => Subtype.ext h) (fun a ha => ⟨⟨a, (mem_filter.mp ha).1⟩,
            mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ha).2⟩, rfl⟩)
      rw [heq]; have := hbal_blue_K z hz; omega
    · intro c hcz
      have hcQ : c.1 ∈ Q := (mem_insert.mp c.2).resolve_left fun h => hcz (Subtype.ext h)
      have heq : (univ.filter fun a : K => B a.1 c.1).card = (K.filter fun a => B a c.1).card :=
        card_bij (fun a _ => a.1) (fun a ha => mem_filter.mpr ⟨a.2, (mem_filter.mp ha).2⟩)
          (fun _ _ _ _ h => Subtype.ext h) (fun a ha => ⟨⟨a, (mem_filter.mp ha).1⟩,
            mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ha).2⟩, rfl⟩)
      rw [heq]; exact hQ_blue_K c.1 hcQ
  obtain ⟨b, hbK, hb_w⟩ := hex_bz w (by simp)
  obtain ⟨b', hb'K, hb'_w'⟩ := hex_bz w' (by simp)
  -- 4. `b = b'`! Otherwise total red edges in `K × Q` is `≥ 2(k - 2) > k - 1`!
  have hbb' : b = b' := by
    by_contra hne
    have hred_ge : ∀ a ∈ K, (Q.filter fun q => B a q).card ≤ 1 → k - 2 ≤ (Q.filter fun q => R a q).card := by
      intro a _ hle
      have hsum := card_filter_add_not Q (fun q => R a q)
      have hnr : (Q.filter fun q => ¬ R a q).card ≤ (Q.filter fun q => B a q).card :=
        card_le_card fun q hq => mem_filter.mpr ⟨(mem_filter.mp hq).1,
          (hQ_intact a q (mem_filter.mp hq).1).resolve_left (mem_filter.mp hq).2⟩
      omega
    have hQb : (Q.filter fun q => B b q).card ≤ 1 :=
      (card_le_card fun q hq => mem_filter.mpr ⟨mem_insert_of_mem (mem_filter.mp hq).1, (mem_filter.mp hq).2⟩).trans hb_w
    have hQb' : (Q.filter fun q => B b' q).card ≤ 1 :=
      (card_le_card fun q hq => mem_filter.mpr ⟨mem_insert_of_mem (mem_filter.mp hq).1, (mem_filter.mp hq).2⟩).trans hb'_w'
    have hRb := hred_ge b hbK hQb
    have hRb' := hred_ge b' hb'K hQb'
    -- Count red pairs in `K × Q`: ≥ `|Q_red(b)| + |Q_red(b')| ≥ 2(k - 2)` and ≤ `∑_{q ∈ Q} |K_red(q)| ≤ k - 1`!
    let S_KQ := (K ×ˢ Q).filter fun p => R p.1 p.2
    have hge : 2 * (k - 2) ≤ S_KQ.card := by
      let P1 := (Q.filter fun q => R b q).image (fun q => (b, q))
      let P2 := (Q.filter fun q => R b' q).image (fun q => (b', q))
      have hd : Disjoint P1 P2 := by
        rw [Finset.disjoint_left]; intro p h1 h2
        obtain ⟨_, _, rfl⟩ := mem_image.mp h1; obtain ⟨_, _, hEq⟩ := mem_image.mp h2
        exact hne (Prod.mk.inj hEq).1.symm
      have hsub : P1 ∪ P2 ⊆ S_KQ := by
        intro p hp; rcases mem_union.mp hp with h1 | h2
        · obtain ⟨q, hq, rfl⟩ := mem_image.mp h1
          exact mem_filter.mpr ⟨mem_product.mpr ⟨hbK, (mem_filter.mp hq).1⟩, (mem_filter.mp hq).2⟩
        · obtain ⟨q, hq, rfl⟩ := mem_image.mp h2
          exact mem_filter.mpr ⟨mem_product.mpr ⟨hb'K, (mem_filter.mp hq).1⟩, (mem_filter.mp hq).2⟩
      have hle := card_le_card hsub
      rw [card_union_of_disjoint hd,
          card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
          card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)] at hle
      omega
    have hle : S_KQ.card ≤ k - 1 := by
      have hsub : S_KQ ⊆ Q.biUnion fun q => (K.filter fun a => R a q).image (fun a => (a, q)) := by
        intro ⟨a, q⟩ hp
        obtain ⟨hprod, hR⟩ := mem_filter.mp hp; obtain ⟨ha, hq⟩ := mem_product.mp hprod
        exact mem_biUnion.mpr ⟨q, hq, mem_image.mpr ⟨a, mem_filter.mpr ⟨ha, hR⟩, rfl⟩⟩
      calc S_KQ.card ≤ (Q.biUnion fun q => (K.filter fun a => R a q).image (fun a => (a, q))).card := card_le_card hsub
        _ ≤ ∑ q ∈ Q, ((K.filter fun a => R a q).image (fun a => (a, q))).card := card_biUnion_le
        _ = ∑ q ∈ Q, (K.filter fun a => R a q).card :=
            Finset.sum_congr rfl fun _ _ => card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)
        _ ≤ ∑ _q ∈ Q, 1 := Finset.sum_le_sum fun q hq => hK_red_le1 q (hQ_notP q hq)
        _ = k - 1 := by rw [sum_const, smul_eq_mul, mul_one, hQ]
    omega
  subst hbb'
  let K' : Finset α := K.erase b
  let E : Finset α := insert b D
  have hK'_card : K'.card = k - 1 := by rw [card_erase_of_mem hbK, hK]
  have hbD : b ∉ D := fun h => (mem_sdiff.mp h).2 hbK
  have hE_card : E.card = k := by rw [card_insert_of_notMem hbD, hD_card]; omega
  -- 5. `K' × Q` has AT MOST ONE non-blue (i.e. red) pair! And if `B b w ∨ B b w'`, `K' × Q` is FULL BLUE!
  have hQb_le1 : (Q.filter fun q => B b q).card ≤ 1 :=
    (card_le_card fun q hq => mem_filter.mpr ⟨mem_insert_of_mem (mem_filter.mp hq).1, (mem_filter.mp hq).2⟩).trans hb_w
  have hRb_Q_ge : k - 2 ≤ (Q.filter fun q => R b q).card := by
    have hsum := card_filter_add_not Q (fun q => R b q)
    have hnr : (Q.filter fun q => ¬ R b q).card ≤ (Q.filter fun q => B b q).card :=
      card_le_card fun q hq => mem_filter.mpr ⟨(mem_filter.mp hq).1,
        (hQ_intact b q (mem_filter.mp hq).1).resolve_left (mem_filter.mp hq).2⟩
    omega
  have hK'Q_red_le1 : ((K' ×ˢ Q).filter fun p => ¬ B p.1 p.2).card ≤ 1 := by
    let P_b := (Q.filter fun q => R b q).image (fun q => (b, q))
    let P_K' := (K' ×ˢ Q).filter fun p => ¬ B p.1 p.2
    have hdisj_P : Disjoint P_b P_K' := by
      rw [Finset.disjoint_left]; intro p h1 h2
      obtain ⟨_, _, rfl⟩ := mem_image.mp h1
      exact (mem_erase.mp (mem_product.mp (mem_filter.mp h2).1).1).1 rfl
    have hsub : P_b ∪ P_K' ⊆ Q.biUnion fun q => (K.filter fun a => R a q).image (fun a => (a, q)) := by
      intro p hp; rcases mem_union.mp hp with h1 | h2
      · obtain ⟨q, hq, rfl⟩ := mem_image.mp h1
        exact mem_biUnion.mpr ⟨q, (mem_filter.mp hq).1, mem_image.mpr ⟨b, mem_filter.mpr ⟨hbK, (mem_filter.mp hq).2⟩, rfl⟩⟩
      · obtain ⟨hprod, hnB⟩ := mem_filter.mp h2; obtain ⟨ha, hq⟩ := mem_product.mp hprod
        exact mem_biUnion.mpr ⟨p.2, hq, mem_image.mpr ⟨p.1,
          mem_filter.mpr ⟨mem_of_mem_erase ha, (hQ_intact p.1 p.2 hq).resolve_right hnB⟩, rfl⟩⟩
    have hle : (P_b ∪ P_K').card ≤ k - 1 := by
      calc (P_b ∪ P_K').card ≤ _ := card_le_card hsub
        _ ≤ ∑ q ∈ Q, ((K.filter fun a => R a q).image (fun a => (a, q))).card := card_biUnion_le
        _ = ∑ q ∈ Q, (K.filter fun a => R a q).card :=
            Finset.sum_congr rfl fun _ _ => card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)
        _ ≤ ∑ _q ∈ Q, 1 := Finset.sum_le_sum fun q hq => hK_red_le1 q (hQ_notP q hq)
        _ = k - 1 := by rw [sum_const, smul_eq_mul, mul_one, hQ]
    rw [card_union_of_disjoint hdisj_P, card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)] at hle
    change P_K'.card ≤ 1; omega
  have hBbw_imp_full : (B b w ∨ B b w') → ∀ a ∈ K', ∀ q ∈ Q, B a q := by
    intro hBbz a haK' q hqQ
    have hQb0 : (Q.filter fun c => B b c).card = 0 := by
      rcases hBbz with h1 | h2
      · by_contra hpos
        obtain ⟨q0, hq0⟩ := card_pos.mp (by omega : 0 < (Q.filter fun c => B b c).card)
        have h2 : 2 ≤ ((insert w Q).filter fun c => B b c).card :=
          one_lt_card.mpr ⟨w, mem_filter.mpr ⟨mem_insert_self _ _, h1⟩,
            q0, mem_filter.mpr ⟨mem_insert_of_mem (mem_filter.mp hq0).1, (mem_filter.mp hq0).2⟩,
            fun h => hwQ (h ▸ (mem_filter.mp hq0).1)⟩
        omega
      · by_contra hpos
        obtain ⟨q0, hq0⟩ := card_pos.mp (by omega : 0 < (Q.filter fun c => B b c).card)
        have h2 : 2 ≤ ((insert w' Q).filter fun c => B b c).card :=
          one_lt_card.mpr ⟨w', mem_filter.mpr ⟨mem_insert_self _ _, h2⟩,
            q0, mem_filter.mpr ⟨mem_insert_of_mem (mem_filter.mp hq0).1, (mem_filter.mp hq0).2⟩,
            fun h => hw'Q (h ▸ (mem_filter.mp hq0).1)⟩
        omega
    have hRbq : R b q := (hQ_intact b q hqQ).resolve_right fun hB => by
      have : 0 < (Q.filter fun c => B b c).card := card_pos.mpr ⟨q, mem_filter.mpr ⟨hqQ, hB⟩⟩
      omega
    refine (hQ_intact a q hqQ).resolve_left fun hRaq => ?_
    have h2 : 2 ≤ (K.filter fun t => R t q).card :=
      one_lt_card.mpr ⟨a, mem_filter.mpr ⟨mem_of_mem_erase haK', hRaq⟩,
        b, mem_filter.mpr ⟨hbK, hRbq⟩, (mem_erase.mp haK').1⟩
    have := hK_red_le1 q (hQ_notP q hqQ); omega
  -- 6. KEY CLAIM: Every `x ∈ D` has AT MOST ONE blue neighbour in `Q`!
  have hD_blue_Q_le1 : ∀ x ∈ D, (Q.filter fun q => B x q).card ≤ 1 := by
    intro x hxD
    by_contra hgt
    have hxK' : x ∉ K' := fun h => (mem_sdiff.mp hxD).2 (mem_of_mem_erase h)
    by_cases hk5 : 5 ≤ k
    · have hw_blue : k - 3 ≤ (K'.filter fun u => B u w).card := by
        have hsub_b : (K.filter fun u => B u w) ⊆ insert b (K'.filter fun u => B u w) := by
          intro u hu; by_cases hub : u = b
          · exact mem_insert.mpr (Or.inl hub)
          · exact mem_insert_of_mem (mem_filter.mpr ⟨mem_erase.mpr ⟨hub, (mem_filter.mp hu).1⟩, (mem_filter.mp hu).2⟩)
        have hle := (card_le_card hsub_b).trans (card_insert_le _ _)
        have := hbal_blue_K w (by simp); omega
      exact a3_balanced_clique_blue_D_k5 hk5 hnoB hK'_card hQ hxK' hwQ hK'Q_red_le1 (by omega) hw_blue
    · have hk4 : k = 4 := by omega
      subst hk4
      exact a3_balanced_clique_blue_D_k4 hcardA hval hnoR hnoB hP hQ hPQ hww'
        hwP hw'P hwQ hw'Q hP_intact hQ_intact hP_degR hbal_degB hbal_miss
        hK_red_le1 hbal_blue_K hbK hK'_card hD_card hbD hxD hb_w hQb_le1
        hK'Q_red_le1 hBbw_imp_full (by omega)
        (fun a ha => by
          obtain ⟨p, hp⟩ := clique_mem_has_red_in_P hk hP hK hclq (mem_of_mem_erase ha)
          exact ⟨p.1, p.2, hF_red p a hp⟩)
  -- 7. FINAL RED CLOSURE on `E × (insert z0 Q)` (`|E| = k`, `|insert z0 Q| = k`)!
  have hE_blue_Q_le1 : ∀ a ∈ E, (Q.filter fun q => B a q).card ≤ 1 := by
    intro a ha; rcases mem_insert.mp ha with rfl | haD
    · exact hQb_le1
    · exact hD_blue_Q_le1 a haD
  exact a3_balanced_clique_red_close hk hval hnoR hQ hww' hwP hw'P hwQ hw'Q
    hQ_intact hQ_degB hbal_degR hK_red_le1 hbK hK'_card hE_card hbal_red_D hb_w hb'_w' hE_blue_Q_le1

end BalancedClique

/-! ## Section 3: Section 3.4 Closure & Theorem 2 (`A3` Sharp Two-Deletion Theorem) -/

section HostA3Theorem

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- **Master `A3` Theorem under `ValidA3Del` (`ALLK_HOSTS_COMPLETE.md` §§3.2-3.4):**
    For all `k ≥ 4`, `|α| = 2k - 1`, `|β| = 2k`, every `ValidA3Del k R B` 2-colouring
    forces `HasBipCycle R k ∨ HasBipCycle B k`! -/
theorem host_A3_valid {k : ℕ} (hk : 4 ≤ k)
    (hcardA : Fintype.card α = 2 * k - 1) (hcardB : Fintype.card β = 2 * k)
    {R B : α → β → Prop} (hval : ValidA3Del k R B) :
    HasBipCycle R k ∨ HasBipCycle B k := by
  by_contra hno
  push Not at hno
  obtain ⟨hnoR, hnoB⟩ := hno
  -- Step 1: By §3.3 (`a3_no_common_majority`) in both colours, at most `k - 1` cols have red deg `≥ k`
  --         and at most `k - 1` cols have blue deg `≥ k`!
  let P : Finset β := univ.filter fun u => k ≤ (univ.filter fun a => R a u).card
  let Q : Finset β := univ.filter fun u => k ≤ (univ.filter fun a => B a u).card
  have hP_le : P.card ≤ k - 1 := by
    by_contra hgt
    obtain ⟨Ps, hPs_sub, hPs_card⟩ := exists_subset_card_eq (show k ≤ P.card by omega)
    exact a3_no_common_majority hk hcardA hcardB hval hnoR hnoB hPs_card
      (fun u hu => (mem_filter.mp (hPs_sub hu)).2)
  have hQ_le : Q.card ≤ k - 1 := by
    by_contra hgt
    obtain ⟨Qs, hQs_sub, hQs_card⟩ := exists_subset_card_eq (show k ≤ Q.card by omega)
    exact a3_no_common_majority hk hcardA hcardB hval.swap hnoB hnoR hQs_card
      (fun u hu => (mem_filter.mp (hQs_sub hu)).2)
  -- Step 2: Every column `u` has `deg_R(u) + deg_B(u) + deg_M(u) = 2k - 1` and `deg_M(u) ≤ 1`.
  obtain ⟨a1, a2, b1, b2, hb12, _, hmiss⟩ := hval.2
  have hcol_sum : ∀ u : β, (univ.filter fun a => R a u).card + (univ.filter fun a => B a u).card +
      (univ.filter fun a => Missing R B a u).card = 2 * k - 1 := by
    intro u
    have hdRB : Disjoint (univ.filter fun a => R a u) (univ.filter fun a => B a u) :=
      Finset.disjoint_left.mpr fun a h1 h2 => hval.1 a u ⟨(mem_filter.mp h1).2, (mem_filter.mp h2).2⟩
    have hdM : Disjoint ((univ.filter fun a => R a u) ∪ (univ.filter fun a => B a u))
        (univ.filter fun a => Missing R B a u) := by
      rw [Finset.disjoint_left]; intro a h1 h2
      rcases mem_union.mp h1 with hR | hB
      · exact (mem_filter.mp h2).2.1 (mem_filter.mp hR).2
      · exact (mem_filter.mp h2).2.2 (mem_filter.mp hB).2
    have hun : ((univ.filter fun a => R a u) ∪ (univ.filter fun a => B a u)) ∪
        (univ.filter fun a => Missing R B a u) = univ := by
      ext a
      simp only [mem_union, mem_filter, mem_univ, true_and, iff_true]
      by_cases hR : R a u
      · exact Or.inl (Or.inl hR)
      · by_cases hB : B a u
        · exact Or.inl (Or.inr hB)
        · exact Or.inr ⟨hR, hB⟩
    rw [← card_union_of_disjoint hdRB, ← card_union_of_disjoint hdM, hun, card_univ, hcardA]
  have hPQ_disj : Disjoint P Q := Finset.disjoint_left.mpr fun u h1 h2 => by
    have := hcol_sum u; have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
  have hcol_miss_le1 : ∀ u : β, (univ.filter fun a => Missing R B a u).card ≤ 1 := fun u =>
    card_le_one.mpr fun x hx y' hy' => by
      rcases hmiss x u (mem_filter.mp hx).2 with ⟨hx1, hu1⟩ | ⟨hx2, hu2⟩ <;>
        rcases hmiss y' u (mem_filter.mp hy').2 with ⟨hy1, hu3⟩ | ⟨hy2, hu4⟩
      · exact hx1.trans hy1.symm
      · exact (hb12 (hu1.symm.trans hu4)).elim
      · exact (hb12 (hu3.symm.trans hu2)).elim
      · exact hx2.trans hy2.symm
  have houtside_sub : univ \ (P ∪ Q) ⊆ ({b1, b2} : Finset β) := by
    intro u hu
    have hnotPQ := (mem_sdiff.mp hu).2
    have hltR : (univ.filter fun a => R a u).card < k := by
      by_contra hge; exact hnotPQ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _, by omega⟩))
    have hltB : (univ.filter fun a => B a u).card < k := by
      by_contra hge; exact hnotPQ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, by omega⟩))
    have hm_pos : 0 < (univ.filter fun a => Missing R B a u).card := by have := hcol_sum u; omega
    obtain ⟨a, ha⟩ := card_pos.mp hm_pos
    rcases hmiss a u (mem_filter.mp ha).2 with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp
  have hPQ_card : (P ∪ Q).card = 2 * k - 2 := by
    have hsdiff := card_sdiff_add_card_inter (univ : Finset β) (P ∪ Q)
    rw [inter_eq_right.mpr (subset_univ _), card_univ, hcardB] at hsdiff
    have hout_le : (univ \ (P ∪ Q)).card ≤ 2 := (card_le_card houtside_sub).trans (by rw [card_pair hb12])
    have hun_le : (P ∪ Q).card ≤ 2 * k - 2 := by rw [card_union_of_disjoint hPQ_disj]; omega
    omega
  have hP_card : P.card = k - 1 := by rw [card_union_of_disjoint hPQ_disj] at hPQ_card; omega
  have hQ_card : Q.card = k - 1 := by rw [card_union_of_disjoint hPQ_disj] at hPQ_card; omega
  have houtside_eq : univ \ (P ∪ Q) = {b1, b2} := eq_of_subset_of_card_le houtside_sub (by
    have hsdiff := card_sdiff_add_card_inter (univ : Finset β) (P ∪ Q)
    rw [inter_eq_right.mpr (subset_univ _), card_univ, hcardB, hPQ_card] at hsdiff
    rw [card_pair hb12]; omega)
  have hb1_notPQ : b1 ∉ P ∪ Q := (mem_sdiff.mp (houtside_eq.symm ▸ mem_insert_self _ _)).2
  have hb2_notPQ : b2 ∉ P ∪ Q := (mem_sdiff.mp (houtside_eq.symm ▸ mem_insert_of_mem (mem_singleton_self _))).2
  have hb1P : b1 ∉ P := fun h => hb1_notPQ (mem_union_left _ h)
  have hb2P : b2 ∉ P := fun h => hb2_notPQ (mem_union_left _ h)
  have hb1Q : b1 ∉ Q := fun h => hb1_notPQ (mem_union_right _ h)
  have hb2Q : b2 ∉ Q := fun h => hb2_notPQ (mem_union_right _ h)
  have hbal_info : ∀ z ∈ ({b1, b2} : Finset β),
      (univ.filter fun a => R a z).card = k - 1 ∧
      (univ.filter fun a => B a z).card = k - 1 ∧
      (univ.filter fun a => Missing R B a z).card = 1 := by
    intro z hz
    have hz_out : z ∉ P ∪ Q := (mem_sdiff.mp (houtside_eq.symm ▸ hz)).2
    have hltR : (univ.filter fun a => R a z).card ≤ k - 1 := by
      by_contra hge; exact hz_out (mem_union_left _ (mem_filter.mpr ⟨mem_univ _, by omega⟩))
    have hltB : (univ.filter fun a => B a z).card ≤ k - 1 := by
      by_contra hge; exact hz_out (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, by omega⟩))
    have h1 := hcol_miss_le1 z; have h2 := hcol_sum z; omega
  have hPQ_intact : ∀ a : α, ∀ u ∈ P ∪ Q, R a u ∨ B a u := fun a u hu => by
    by_contra hnot; push Not at hnot
    rcases hmiss a u hnot with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact hb1_notPQ hu
    · exact hb2_notPQ hu
  -- Step 3: Every choice `F : P → Finset α` (`(F p).card = k`, `F p ⊆ N_R(p)`) MUST be a two-wing family!
  have hF_two_wings : ∀ F : P → Finset α,
      (∀ p : P, (F p).card = k) → (∀ p : P, ∀ a ∈ F p, R a p.1) →
      ∃ (Y1 Y2 : Finset α) (w : α) (X1 X2 : Finset P),
        Y1.card = k - 1 ∧ Y2.card = k - 1 ∧ Disjoint Y1 Y2 ∧ w ∉ Y1 ∧ w ∉ Y2 ∧
        Disjoint X1 X2 ∧ X1 ∪ X2 = univ ∧ X1.Nonempty ∧ X2.Nonempty ∧
        (∀ p ∈ X1, F p = insert w Y1) ∧ (∀ p ∈ X2, F p = insert w Y2) := by
    intro F hF_card hF_red
    have hcardP : Fintype.card P = k - 1 := by rw [Fintype.card_coe, hP_card]
    let S : Finset α := univ.filter fun a => R a b1
    have hS_card : S.card = k - 1 := (hbal_info b1 (by simp)).1
    have hS_ind : ∀ u ∈ S, ∀ v ∈ S, ¬ EndAdj F u v := fun u hu v hv hadj =>
      hnoR (bip_cycle_of_endAdj_outside_col hk hP_card hF_red hadj hb1P (mem_filter.mp hu).2 (mem_filter.mp hv).2)
    rcases endpoint_lemma hk hcardP hcardA F hF_card S hS_card hS_ind with ⟨K, hK_card, hclq⟩ | hwings
    · exact (a3_balanced_clique_contra hk hcardA hval hnoR hnoB hP_card hQ_card hPQ_disj hb12
        hb1P hb2P hb1Q hb2Q
        (fun a p hp => hPQ_intact a p (mem_union_left _ hp))
        (fun a q hq => hPQ_intact a q (mem_union_right _ hq))
        (fun p hp => (mem_filter.mp hp).2) (fun q hq => (mem_filter.mp hq).2)
        (fun z hz => (hbal_info z hz).1) (fun z hz => (hbal_info z hz).2.1)
        (fun z hz => (hbal_info z hz).2.2) hF_red hK_card hclq).elim
    · exact hwings
  -- Step 4: Pick ONE valid choice `F0`, get two wings `(Y1, Y2, w, X1', X2')`, and show NO `p ∈ P` has an extra red edge!
  have hex_F0 : ∀ p : P, ∃ s : Finset α, s.card = k ∧ ∀ a ∈ s, R a p.1 := fun p => by
    obtain ⟨s, hsub, hcard⟩ := exists_subset_card_eq (mem_filter.mp p.2).2
    exact ⟨s, hcard, fun a ha => (mem_filter.mp (hsub ha)).2⟩
  choose F0 hF0_card hF0_red using hex_F0
  obtain ⟨Y1, Y2, w, X1', X2', hY1, hY2, hYd, hw1, hw2, hXd', hXcov', hX1ne', hX2ne', hF1', hF2'⟩ :=
    hF_two_wings F0 hF0_card hF0_red
  -- Helper: no `p0 ∈ P` can have a red neighbour outside `F0 p0`!
  have hP_exact : ∀ p : P, ∀ a : α, R a p.1 → a ∈ F0 p := by
    intro p0 a hRap0
    by_contra hnot
    -- Swap one non-`w` vertex `y0 ∈ (F0 p0).erase w` for `a` -> `F1` has `F1 p0 ∩ F1 p2` of size `≥ 2` and `F1 p0 ≠ F1 p2`!
    have hcase : ∀ (Ya Yb : Finset α) (Xa Xb : Finset P),
        Ya.card = k - 1 → Yb.card = k - 1 → Disjoint Ya Yb → w ∉ Ya → w ∉ Yb →
        p0 ∈ Xa → Xb.Nonempty → Disjoint Xa Xb →
        (∀ p ∈ Xa, F0 p = insert w Ya) → (∀ p ∈ Xb, F0 p = insert w Yb) → False := by
      intro Ya Yb Xa Xb hYa hYb hYab hwa hwb hp0a ⟨p2, hp2b⟩ hXab hFa hFb
      have hcovA : insert w (Ya ∪ Yb) = univ := eq_of_subset_of_card_le (subset_univ _) (by
        have hwU : w ∉ Ya ∪ Yb := fun h => by rcases mem_union.mp h with h1 | h2 <;> [exact hwa h1; exact hwb h2]
        rw [card_insert_of_notMem hwU, card_union_of_disjoint hYab, hYa, hYb, card_univ, hcardA]; omega)
      have haYb : a ∈ Yb := by
        have hm : a ∈ insert w (Ya ∪ Yb) := by rw [hcovA]; exact mem_univ _
        rcases mem_insert.mp hm with rfl | h12
        · exact (hnot (by rw [hFa p0 hp0a]; exact mem_insert_self _ _)).elim
        · exact (mem_union.mp h12).resolve_left fun ha1 => hnot (by rw [hFa p0 hp0a]; exact mem_insert_of_mem ha1)
      have haw : a ≠ w := fun h => hwb (h ▸ haYb)
      obtain ⟨y0, hy0, y1, hy1, hy01⟩ := one_lt_card.mp (show 1 < Ya.card by omega)
      have hy0_F : y0 ∈ F0 p0 := by rw [hFa p0 hp0a]; exact mem_insert_of_mem hy0
      have ha_not_er : a ∉ (F0 p0).erase y0 := fun h => hnot (mem_of_mem_erase h)
      let F1 : P → Finset α := fun p => if p = p0 then insert a ((F0 p0).erase y0) else F0 p
      have hF1_card : ∀ p : P, (F1 p).card = k := fun p => by
        dsimp only [F1]; split_ifs with h
        · rw [card_insert_of_notMem ha_not_er, card_erase_of_mem hy0_F, hF0_card p0]; omega
        · exact hF0_card p
      have hF1_red : ∀ p : P, ∀ x ∈ F1 p, R x p.1 := fun p x hx => by
        dsimp only [F1] at hx; split_ifs at hx with h
        · subst h; rcases mem_insert.mp hx with rfl | h'
          · exact hRap0
          · exact hF0_red p x (mem_of_mem_erase h')
        · exact hF0_red p x hx
      obtain ⟨Z1, Z2, z, W1, W2, _, _, hZd, hz1, hz2, _, hWcov, _, _, hZ1, hZ2⟩ :=
        hF_two_wings F1 hF1_card hF1_red
      have hp02 : p0 ≠ p2 := fun h => Finset.disjoint_left.mp hXab hp0a (h ▸ hp2b)
      have hF1_p0 : F1 p0 = insert a ((F0 p0).erase y0) := by dsimp only [F1]; rw [ite_eq_left rfl]
      have hF1_p2 : F1 p2 = insert w Yb := by dsimp only [F1]; rw [ite_eq_right hp02.symm, hFb p2 hp2b]
      -- `y1 ∈ F1 p0` and `y1 ∉ F1 p2`, so `F1 p0 ≠ F1 p2`!
      have hy1_in : y1 ∈ F1 p0 := by
        rw [hF1_p0]; exact mem_insert_of_mem (mem_erase.mpr ⟨hy01.symm, by rw [hFa p0 hp0a]; exact mem_insert_of_mem hy1⟩)
      have hy1_out : y1 ∉ F1 p2 := by
        rw [hF1_p2]; rintro h; rcases mem_insert.mp h with rfl | h'
        · exact hwa hy1
        · exact Finset.disjoint_left.mp hYab hy1 h'
      have hF1_ne : F1 p0 ≠ F1 p2 := fun h => hy1_out (h ▸ hy1_in)
      -- Both `w` and `a` (`a ≠ w`) belong to `F1 p0 ∩ F1 p2`!
      have hw_in0 : w ∈ F1 p0 := by
        rw [hF1_p0]; exact mem_insert_of_mem (mem_erase.mpr ⟨fun h => hwa (h ▸ hy0), by rw [hFa p0 hp0a]; exact mem_insert_self _ _⟩)
      have hw_in2 : w ∈ F1 p2 := by rw [hF1_p2]; exact mem_insert_self _ _
      have ha_in0 : a ∈ F1 p0 := by rw [hF1_p0]; exact mem_insert_self _ _
      have ha_in2 : a ∈ F1 p2 := by rw [hF1_p2]; exact mem_insert_of_mem haYb
      -- Yet `F1 p0` and `F1 p2` must be `{insert z Z1, insert z Z2}`, whose intersection is `{z}`!
      have hmem_pair : ∀ p : P, F1 p = insert z Z1 ∨ F1 p = insert z Z2 := fun p => by
        have : p ∈ W1 ∪ W2 := by rw [hWcov]; exact mem_univ _
        rcases mem_union.mp this with h1 | h2
        · exact Or.inl (hZ1 p h1)
        · exact Or.inr (hZ2 p h2)
      have hinter_eq : ∀ x ∈ insert z Z1, x ∈ insert z Z2 → x = z := fun x h1 h2 => by
        rcases mem_insert.mp h1 with rfl | hx1
        · rfl
        · rcases mem_insert.mp h2 with rfl | hx2
          · rfl
          · exact (Finset.disjoint_left.mp hZd hx1 hx2).elim
      rcases hmem_pair p0 with h0 | h0 <;> rcases hmem_pair p2 with h2 | h2
      · exact hF1_ne (h0.trans h2.symm)
      · exact haw ((hinter_eq a (h0 ▸ ha_in0) (h2 ▸ ha_in2)).trans (hinter_eq w (h0 ▸ hw_in0) (h2 ▸ hw_in2)).symm)
      · exact haw ((hinter_eq a (h2 ▸ ha_in2) (h0 ▸ ha_in0)).trans (hinter_eq w (h2 ▸ hw_in2) (h0 ▸ hw_in0)).symm)
      · exact hF1_ne (h0.trans h2.symm)
    have hp0_mem : p0 ∈ X1' ∪ X2' := by rw [hXcov']; exact mem_univ _
    rcases mem_union.mp hp0_mem with h1 | h2
    · exact hcase Y1 Y2 X1' X2' hY1 hY2 hYd hw1 hw2 h1 hX2ne' hXd' hF1' hF2'
    · exact hcase Y2 Y1 X2' X1' hY2 hY1 hYd.symm hw2 hw1 h2 hX1ne' hXd'.symm hF2' hF1'
  -- Step 5: Every outside column `u ∉ P` sees at most one wing (by `wing_outside_col_one_side`),
  --         contradicting `a3_no_two_wings`!
  let X1 : Finset β := X1'.image Subtype.val
  let X2 : Finset β := X2'.image Subtype.val
  have hXd : Disjoint X1 X2 := by
    rw [Finset.disjoint_left]; intro u h1 h2
    obtain ⟨p1, hp1, rfl⟩ := mem_image.mp h1; obtain ⟨p2, hp2, hEq⟩ := mem_image.mp h2
    exact Finset.disjoint_left.mp hXd' hp1 ((Subtype.ext hEq) ▸ hp2)
  have hX_un : X1 ∪ X2 = P := by
    ext u; simp only [X1, X2, mem_union, mem_image]
    constructor
    · rintro (⟨p, _, rfl⟩ | ⟨p, _, rfl⟩) <;> exact p.2
    · intro hu
      have : (⟨u, hu⟩ : P) ∈ X1' ∪ X2' := by rw [hXcov']; exact mem_univ _
      rcases mem_union.mp this with h1 | h2
      · exact Or.inl ⟨⟨u, hu⟩, h1, rfl⟩
      · exact Or.inr ⟨⟨u, hu⟩, h2, rfl⟩
  have hX_sum : X1.card + X2.card = k - 1 := by rw [← card_union_of_disjoint hXd, hX_un, hP_card]
  have hout_one : ∀ u ∉ P, (∀ a, R a u → a ∈ insert w Y1) ∨ (∀ a, R a u → a ∈ insert w Y2) := by
    intro u huP
    by_contra hboth; push Not at hboth
    obtain ⟨⟨p2, hRp2, hp2_not1⟩, ⟨p1, hRp1, hp1_not2⟩⟩ := hboth
    have hcovA : insert w (Y1 ∪ Y2) = univ := eq_of_subset_of_card_le (subset_univ _) (by
      have hwU : w ∉ Y1 ∪ Y2 := fun h => by rcases mem_union.mp h with h1 | h2 <;> [exact hw1 h1; exact hw2 h2]
      rw [card_insert_of_notMem hwU, card_union_of_disjoint hYd, hY1, hY2, card_univ, hcardA]; omega)
    have hp1_Y1 : p1 ∈ Y1 := by
      have hm : p1 ∈ insert w (Y1 ∪ Y2) := by rw [hcovA]; exact mem_univ _
      rcases mem_insert.mp hm with rfl | h12
      · exact (hp1_not2 (mem_insert_self _ _)).elim
      · exact (mem_union.mp h12).resolve_right fun h2 => hp1_not2 (mem_insert_of_mem h2)
    have hp2_Y2 : p2 ∈ Y2 := by
      have hm : p2 ∈ insert w (Y1 ∪ Y2) := by rw [hcovA]; exact mem_univ _
      rcases mem_insert.mp hm with rfl | h12
      · exact (hp2_not1 (mem_insert_self _ _)).elim
      · exact (mem_union.mp h12).resolve_left fun h1 => hp2_not1 (mem_insert_of_mem h1)
    exact wing_outside_col_one_side (by omega) hnoR hY1 hY2 hYd hw1 hw2 hXd (hX1ne'.image _) (hX2ne'.image _) hX_sum
      (fun a ha v hv => by obtain ⟨p, hp, rfl⟩ := mem_image.mp hv; exact hF0_red p a (by rw [hF1' p hp]; exact ha))
      (fun a ha v hv => by obtain ⟨p, hp, rfl⟩ := mem_image.mp hv; exact hF0_red p a (by rw [hF2' p hp]; exact ha))
      (fun h => huP (hX_un ▸ mem_union_left _ h)) (fun h => huP (hX_un ▸ mem_union_right _ h))
      hp1_Y1 hp2_Y2 hRp1 hRp2
  let U1 : Finset β := X1 ∪ ((univ \ P).filter fun u => ∀ a, R a u → a ∈ insert w Y1)
  let U2 : Finset β := univ \ U1
  refine a3_no_two_wings hk hcardB hval hnoR hnoB hY1 hY2 hYd hw1 hw2
    (U1 := U1) (U2 := U2) disjoint_sdiff_self_right (union_sdiff_of_subset (subset_univ U1)) ?_ ?_
  · intro u hu a hRa
    rcases mem_union.mp hu with hu1 | huout
    · obtain ⟨p, hp, rfl⟩ := mem_image.mp hu1
      exact hF1' p hp ▸ hP_exact p a hRa
    · exact (mem_filter.mp huout).2 a hRa
  · intro u hu a hRa
    have hu_not1 : u ∉ U1 := (mem_sdiff.mp hu).2
    by_cases huP : u ∈ P
    · have hu2 : u ∈ X2 := (mem_union.mp (hX_un.symm ▸ huP)).resolve_left fun h1 => hu_not1 (mem_union_left _ h1)
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hu2
      exact hF2' p hp ▸ hP_exact p a hRa
    · rcases hout_one u huP with h1 | h2
      · exact (hu_not1 (mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, huP⟩, h1⟩))).elim
      · exact h2 a hRa

/-- **Theorem 2a (Single-Column Budget `k - 3`, `k ≥ 4`):**
    At most `k - 3` missing edges all incident to a single column `z` force `C_{2k}`! -/
theorem host_A3_col_budget {k : ℕ} (hk : 4 ≤ k)
    (hcardA : Fintype.card α = 2 * k - 1) (hcardB : Fintype.card β = 2 * k)
    {R B : α → β → Prop} (hdisj : ∀ a b, ¬ (R a b ∧ B a b))
    (z : β) (hrest : ∀ a b, b ≠ z → R a b ∨ B a b)
    (hbudget : (univ.filter fun a => Missing R B a z).card ≤ k - 3) :
    HasBipCycle R k ∨ HasBipCycle B k :=
  a3_single_col_del hk hcardA hcardB hdisj z hrest hbudget

/-- **Theorem 2b (One Deletion, `k ≥ 4`):**
    At most one deleted edge `(a0, b0)` in `K_{2k-1, 2k}` forces `C_{2k}`! -/
theorem host_A3_one_del {k : ℕ} (hk : 4 ≤ k)
    (hcardA : Fintype.card α = 2 * k - 1) (hcardB : Fintype.card β = 2 * k)
    {R B : α → β → Prop} (hdisj : ∀ a b, ¬ (R a b ∧ B a b))
    (a0 : α) (b0 : β) (hmiss : ∀ a b, Missing R B a b → a = a0 ∧ b = b0) :
    HasBipCycle R k ∨ HasBipCycle B k := by
  refine host_A3_col_budget hk hcardA hcardB hdisj b0 ?_ ?_
  · intro a b hne; by_contra h; push Not at h; exact hne (hmiss a b h).2
  · have hsub : (univ.filter fun a => Missing R B a b0) ⊆ {a0} := fun a ha =>
      mem_singleton.mpr (hmiss a b0 (mem_filter.mp ha).2).1
    exact (card_le_card hsub).trans (by simp; omega)

/-- **Theorem 2c (Two Deletions at One Column, `k ≥ 5`):**
    At most two deleted edges incident to one column `b0` in `K_{2k-1, 2k}` force `C_{2k}`! -/
theorem host_A3_two_at_col {k : ℕ} (hk : 5 ≤ k)
    (hcardA : Fintype.card α = 2 * k - 1) (hcardB : Fintype.card β = 2 * k)
    {R B : α → β → Prop} (hdisj : ∀ a b, ¬ (R a b ∧ B a b))
    (a1 a2 : α) (b0 : β)
    (hmiss : ∀ a b, Missing R B a b → (a = a1 ∧ b = b0) ∨ (a = a2 ∧ b = b0)) :
    HasBipCycle R k ∨ HasBipCycle B k := by
  refine host_A3_col_budget (by omega) hcardA hcardB hdisj b0 ?_ ?_
  · intro a b hne; by_contra h; push Not at h
    rcases hmiss a b h with ⟨_, hb⟩ | ⟨_, hb⟩ <;> exact hne hb
  · have hsub : (univ.filter fun a => Missing R B a b0) ⊆ {a1, a2} := fun a ha => by
      rcases hmiss a b0 (mem_filter.mp ha).2 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
    have hle := card_insert_le a1 ({a2} : Finset α); simp at hle
    exact (card_le_card hsub).trans (by omega)

/-- **Theorem 2d (Two Deletions at One Point, `k ≥ 5`):**
    At most two deleted edges incident to one point `a0` in `K_{2k-1, 2k}` force `C_{2k}`! -/
theorem host_A3_two_at_point {k : ℕ} (hk : 5 ≤ k)
    (hcardA : Fintype.card α = 2 * k - 1) (hcardB : Fintype.card β = 2 * k)
    {R B : α → β → Prop} (hdisj : ∀ a b, ¬ (R a b ∧ B a b))
    (a0 : α) (b1 b2 : β) (hb12 : b1 ≠ b2)
    (hmiss : ∀ a b, Missing R B a b → (a = a0 ∧ b = b1) ∨ (a = a0 ∧ b = b2)) :
    HasBipCycle R k ∨ HasBipCycle B k :=
  host_A3_valid (by omega) hcardA hcardB ⟨hdisj, a0, a0, b1, b2, hb12, fun h => by omega, hmiss⟩

/-- **Theorem 2e (Two Disjoint Deletions `2K_2`, `k ≥ 4`):**
    At most two vertex-disjoint deleted edges in `K_{2k-1, 2k}` force `C_{2k}`! -/
theorem host_A3_two_disjoint {k : ℕ} (hk : 4 ≤ k)
    (hcardA : Fintype.card α = 2 * k - 1) (hcardB : Fintype.card β = 2 * k)
    {R B : α → β → Prop} (hdisj : ∀ a b, ¬ (R a b ∧ B a b))
    (a1 a2 : α) (b1 b2 : β) (ha12 : a1 ≠ a2) (hb12 : b1 ≠ b2)
    (hmiss : ∀ a b, Missing R B a b → (a = a1 ∧ b = b1) ∨ (a = a2 ∧ b = b2)) :
    HasBipCycle R k ∨ HasBipCycle B k :=
  host_A3_valid hk hcardA hcardB ⟨hdisj, a1, a2, b1, b2, hb12, fun _ => ha12, hmiss⟩

end HostA3Theorem

/-! ## Section 4: Direct Tripartite Corollary & Zero-Definition Raw `Fin` Statements -/

section TripartiteAndRaw

/-- **Direct Tripartite Corollary (`ALLK_HOSTS_COMPLETE.md` §3, Canonical `SimpleGraph`):**
    For every `k ≥ 5`, `K(2k - 2, 2k - 2, 3) → (C_{2k}, C_{2k})`!
    (Sharp: `h3_tripartite_2k2_2k2_2_avoids` proves `K(2k - 2, 2k - 2, 2) ↛ (C_{2k}, C_{2k})` for all `k ≥ 2`.) -/
theorem tripartite_2k_sub_2_3_arrows (k : ℕ) (hk : 5 ≤ k)
    (c : Fin 2 → SimpleGraph (Fin (2 * k - 2) ⊕ Fin (2 * k - 2) ⊕ Fin 3))
    (hcol : (completeTripartite (2 * k - 2) (2 * k - 2) 3).IsEdgeColouring c) :
    ∃ i : Fin 2, cycleGraph (2 * k) ⊑ c i := by
  -- Embed points `α = Fin (2k - 2) ⊕ Fin 1` (size `2k - 1`) and cols `β = Fin (2k - 2) ⊕ Fin 2` (size `2k`)
  -- into `Fin (2k - 2) ⊕ Fin (2k - 2) ⊕ Fin 3` via `c0 = (0 : Fin 3)` on the point side and `c1, c2 = 1, 2` on the col side!
  let embA : Fin (2 * k - 2) ⊕ Fin 1 → Fin (2 * k - 2) ⊕ Fin (2 * k - 2) ⊕ Fin 3 := fun x =>
    match x with
    | Sum.inl a => Sum.inl a
    | Sum.inr _ => Sum.inr (Sum.inr ⟨0, by decide⟩)
  let embB : Fin (2 * k - 2) ⊕ Fin 2 → Fin (2 * k - 2) ⊕ Fin (2 * k - 2) ⊕ Fin 3 := fun y =>
    match y with
    | Sum.inl b => Sum.inr (Sum.inl b)
    | Sum.inr z => Sum.inr (Sum.inr ⟨z.val + 1, by have := z.isLt; omega⟩)
  have hembA_inj : Function.Injective embA := by
    rintro (a1 | z1) (a2 | z2) h <;> dsimp only [embA] at h
    · injection h with h'; exact congrArg Sum.inl h'
    · cases h
    · cases h
    · exact congrArg Sum.inr (Subsingleton.elim z1 z2)
  have hembB_inj : Function.Injective embB := by
    rintro (b1 | z1) (b2 | z2) h <;> dsimp only [embB] at h
    · injection h with h1; injection h1 with h2; exact congrArg Sum.inl h2
    · injection h with h1; cases h1
    · injection h with h1; cases h1
    · injection h with h1; injection h1 with h2
      have hv := congrArg Fin.val h2; dsimp only at hv; exact congrArg Sum.inr (Fin.ext (by omega))
  have hdisj_AB : ∀ a b, embA a ≠ embB b := by
    rintro (a | _) (b | z) h <;> dsimp only [embA, embB] at h
    · cases h
    · cases h
    · injection h with h1; cases h1
    · injection h with h1; injection h1 with h2
      have hv := congrArg Fin.val h2; dsimp only at hv; omega
  let R : (Fin (2 * k - 2) ⊕ Fin 1) → (Fin (2 * k - 2) ⊕ Fin 2) → Prop := fun a b =>
    (c 0).Adj (embA a) (embB b)
  let B : (Fin (2 * k - 2) ⊕ Fin 1) → (Fin (2 * k - 2) ⊕ Fin 2) → Prop := fun a b =>
    (c 1).Adj (embA a) (embB b)
  have hdisj_RB : ∀ a b, ¬ (R a b ∧ B a b) := fun a b ⟨h0, h1⟩ =>
    SimpleGraph.disjoint_left.mp (hcol.2 0 1 (by decide)) _ _ h0 h1
  have hmiss : ∀ a b, Missing R B a b →
      (a = Sum.inr ⟨0, by decide⟩ ∧ b = Sum.inr ⟨0, by decide⟩) ∨
      (a = Sum.inr ⟨0, by decide⟩ ∧ b = Sum.inr ⟨1, by decide⟩) := by
    rintro (a | z1) (b | z2) ⟨hn0, hn1⟩
    · exfalso
      have htop : (completeTripartite (2 * k - 2) (2 * k - 2) 3).Adj (embA (Sum.inl a)) (embB (Sum.inl b)) := trivial
      rw [hcol.1, iSup_adj] at htop; obtain ⟨j, hj⟩ := htop; fin_cases j <;> [exact hn0 hj; exact hn1 hj]
    · exfalso
      have htop : (completeTripartite (2 * k - 2) (2 * k - 2) 3).Adj (embA (Sum.inl a)) (embB (Sum.inr z2)) := trivial
      rw [hcol.1, iSup_adj] at htop; obtain ⟨j, hj⟩ := htop; fin_cases j <;> [exact hn0 hj; exact hn1 hj]
    · exfalso
      have htop : (completeTripartite (2 * k - 2) (2 * k - 2) 3).Adj (embA (Sum.inr z1)) (embB (Sum.inl b)) := trivial
      rw [hcol.1, iSup_adj] at htop; obtain ⟨j, hj⟩ := htop; fin_cases j <;> [exact hn0 hj; exact hn1 hj]
    · fin_cases z1; fin_cases z2
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
  have hcardA : Fintype.card (Fin (2 * k - 2) ⊕ Fin 1) = 2 * k - 1 := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; omega
  have hcardB : Fintype.card (Fin (2 * k - 2) ⊕ Fin 2) = 2 * k := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; omega
  rcases host_A3_two_at_point hk hcardA hcardB hdisj_RB
      (Sum.inr ⟨0, by decide⟩) (Sum.inr ⟨0, by decide⟩) (Sum.inr ⟨1, by decide⟩)
      (by intro h; injection h with h'; exact absurd (congrArg Fin.val h') (by decide)) hmiss with hR | hB
  · exact ⟨0, hR.to_cycleGraph (by omega) embA embB hembA_inj hembB_inj hdisj_AB (fun _ _ h => h)⟩
  · exact ⟨1, hB.to_cycleGraph (by omega) embA embB hembA_inj hembB_inj hdisj_AB (fun _ _ h => h)⟩

/-- **100% Definition-Free Raw `Fin` Statement of `K(2k-2, 2k-2, 3) → (C_{2k}, C_{2k})` (`k ≥ 5`):**
    Zero custom definitions in the theorem type! Every symmetric 2-colouring of the cross-part
    edges of `Fin (2k - 2) ⊕ Fin (2k - 2) ⊕ Fin 3` contains a monochromatic simple `2k`-cycle! -/
theorem raw_tripartite_2k_sub_2_3_arrows (k : ℕ) (hk : 5 ≤ k)
    (f : (Fin (2 * k - 2) ⊕ Fin (2 * k - 2) ⊕ Fin 3) →
         (Fin (2 * k - 2) ⊕ Fin (2 * k - 2) ⊕ Fin 3) → Fin 2)
    (hsym : ∀ u v, f u v = f v u) :
    ∃ (col : Fin 2) (v : Fin (2 * k) → Fin (2 * k - 2) ⊕ Fin (2 * k - 2) ⊕ Fin 3),
      Function.Injective v ∧
      ∀ i : Fin (2 * k),
        (match v i, v ⟨(i.val + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩ with
          | Sum.inl _, Sum.inl _ => False
          | Sum.inr (Sum.inl _), Sum.inr (Sum.inl _) => False
          | Sum.inr (Sum.inr _), Sum.inr (Sum.inr _) => False
          | _, _ => True) ∧
        f (v i) (v ⟨(i.val + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩) = col := by
  let G := completeTripartite (2 * k - 2) (2 * k - 2) 3
  let c : Fin 2 → SimpleGraph (Fin (2 * k - 2) ⊕ Fin (2 * k - 2) ⊕ Fin 3) := fun col =>
    { Adj := fun u v => G.Adj u v ∧ f u v = col
      symm := ⟨fun u v ⟨hadj, hcol⟩ => ⟨hadj.symm, (hsym u v).symm.trans hcol⟩⟩
      loopless := ⟨fun u ⟨hadj, _⟩ => hadj.ne rfl⟩ }
  have hcol : G.IsEdgeColouring c := by
    constructor
    · ext u v; simp only [iSup_adj, c]
      exact ⟨fun h => ⟨f u v, h, rfl⟩, fun ⟨_, h, _⟩ => h⟩
    · intro i j hij; rw [SimpleGraph.disjoint_left]
      intro u v ⟨_, h1⟩ ⟨_, h2⟩; exact hij (h1.symm.trans h2)
  obtain ⟨col, hcopy⟩ := tripartite_2k_sub_2_3_arrows k hk c hcol
  obtain ⟨v, hv_inj, hv_adj⟩ := (cycle_copy_iff_mod (by omega) (c col)).mp hcopy
  refine ⟨col, v, hv_inj, fun i => ⟨?_, (hv_adj i).2⟩⟩
  have hadj := (hv_adj i).1
  cases hu : v i with
  | inl _ => cases hv : v ⟨(i.val + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩ with
    | inl _ => rw [hu, hv] at hadj; exact hadj
    | inr _ => trivial
  | inr u' => cases u' with
    | inl _ => cases hv : v ⟨(i.val + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩ with
      | inl _ => trivial
      | inr v' => cases v' with
        | inl _ => rw [hu, hv] at hadj; exact hadj
        | inr _ => trivial
    | inr _ => cases hv : v ⟨(i.val + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩ with
      | inl _ => trivial
      | inr v' => cases v' with
        | inl _ => trivial
        | inr _ => rw [hu, hv] at hadj; exact hadj

/-- **100% Definition-Free Raw `Fin` Sharpness of `K(2k-2, 2k-2, 2) ↛ (C_{2k}, C_{2k})` (`k ≥ 2`):**
    Zero custom definitions in the theorem type! -/
theorem raw_tripartite_2k_sub_2_2_avoids (k : ℕ) (hk : 2 ≤ k) :
    ∃ f : (Fin (2 * k - 2) ⊕ Fin (2 * k - 2) ⊕ Fin 2) →
          (Fin (2 * k - 2) ⊕ Fin (2 * k - 2) ⊕ Fin 2) → Fin 2,
      (∀ u v, f u v = f v u) ∧
      ∀ (col : Fin 2) (v : Fin (2 * k) → Fin (2 * k - 2) ⊕ Fin (2 * k - 2) ⊕ Fin 2),
        Function.Injective v →
        ¬ ∀ i : Fin (2 * k),
          (match v i, v ⟨(i.val + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩ with
            | Sum.inl _, Sum.inl _ => False
            | Sum.inr (Sum.inl _), Sum.inr (Sum.inl _) => False
            | Sum.inr (Sum.inr _), Sum.inr (Sum.inr _) => False
            | _, _ => True) ∧
          f (v i) (v ⟨(i.val + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩) = col := by
  obtain ⟨c, hcol, hno⟩ := h3_tripartite_2k2_2k2_2_avoids k hk
  let f : (Fin (2 * k - 2) ⊕ Fin (2 * k - 2) ⊕ Fin 2) →
      (Fin (2 * k - 2) ⊕ Fin (2 * k - 2) ⊕ Fin 2) → Fin 2 :=
    fun u v => if (c 0).Adj u v then 0 else 1
  refine ⟨f, fun u v => by dsimp only [f]; by_cases h : (c 0).Adj u v <;> [rw [ite_eq_left h, ite_eq_left h.symm]; rw [ite_eq_right h, ite_eq_right (fun h' => h h'.symm)]], ?_⟩
  intro col v hv_inj hadj
  apply hno col
  refine (cycle_copy_iff_mod (by omega) (c col)).mpr ⟨v, hv_inj, fun i => ?_⟩
  have h1 := hadj i
  have htop : (completeTripartite (2 * k - 2) (2 * k - 2) 2).Adj (v i) (v ⟨(i.val + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩) := by
    have hraw := h1.1
    cases hu : v i with
    | inl _ => cases hv : v ⟨(i.val + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩ with
      | inl _ => rw [hu, hv] at hraw; exact hraw
      | inr _ => trivial
    | inr u' => cases u' with
      | inl _ => cases hv : v ⟨(i.val + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩ with
        | inl _ => trivial
        | inr v' => cases v' with
          | inl _ => rw [hu, hv] at hraw; exact hraw
          | inr _ => trivial
      | inr _ => cases hv : v ⟨(i.val + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩ with
        | inl _ => trivial
        | inr v' => cases v' with
          | inl _ => trivial
          | inr _ => rw [hu, hv] at hraw; exact hraw
  have hEq : f (v i) (v ⟨(i.val + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩) = col := h1.2
  dsimp only [f] at hEq
  fin_cases col
  · by_cases h0 : (c 0).Adj (v i) (v ⟨(i.val + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩)
    · exact h0
    · rw [ite_eq_right h0] at hEq; exact absurd hEq (by decide)
  · by_cases h0 : (c 0).Adj (v i) (v ⟨(i.val + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩)
    · rw [ite_eq_left h0] at hEq; exact absurd hEq (by decide)
    · rw [hcol.1, iSup_adj] at htop; obtain ⟨j, hj⟩ := htop
      fin_cases j
      · exact (h0 hj).elim
      · exact hj

/-- **100% Definition-Free Raw `Fin` Statement of Theorem 2 (`A3` Sharp Two-Deletion Theorem):**
    Zero custom definitions in the theorem type! Covers all 4 forcing ranges on `Fin (2k - 1) × Fin (2k)`:
    1. `≤ k - 3` deletions at one column (`k ≥ 4`, covering 1 deletion for `k ≥ 4` and 2 at one column for `k ≥ 5`),
    2. `≤ 2` deletions at one point (`k ≥ 5`),
    3. `≤ 2` vertex-disjoint deletions (`k ≥ 4`). -/
theorem raw_host_A3_forcing (k : ℕ) (hk : 4 ≤ k)
    (R B : Fin (2 * k - 1) → Fin (2 * k) → Prop)
    (hdisj : ∀ a b, ¬ (R a b ∧ B a b))
    (hdel :
      (∃ b0 : Fin (2 * k), (∀ a b, b ≠ b0 → R a b ∨ B a b) ∧
        (univ.filter fun a : Fin (2 * k - 1) => ¬ R a b0 ∧ ¬ B a b0).card ≤ k - 3) ∨
      (5 ≤ k ∧ ∃ (a0 : Fin (2 * k - 1)) (b1 b2 : Fin (2 * k)), b1 ≠ b2 ∧
        ∀ a b, ¬ R a b → ¬ B a b → (a = a0 ∧ b = b1) ∨ (a = a0 ∧ b = b2)) ∨
      (∃ (a1 a2 : Fin (2 * k - 1)) (b1 b2 : Fin (2 * k)), a1 ≠ a2 ∧ b1 ≠ b2 ∧
        ∀ a b, ¬ R a b → ¬ B a b → (a = a1 ∧ b = b1) ∨ (a = a2 ∧ b = b2))) :
    (∃ (xs : Fin k → Fin (2 * k - 1)) (ys : Fin k → Fin (2 * k)),
      Function.Injective xs ∧ Function.Injective ys ∧
      ∀ i : Fin k, R (xs i) (ys i) ∧
        R (xs ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩) (ys i)) ∨
    (∃ (xs : Fin k → Fin (2 * k - 1)) (ys : Fin k → Fin (2 * k)),
      Function.Injective xs ∧ Function.Injective ys ∧
      ∀ i : Fin k, B (xs i) (ys i) ∧
        B (xs ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩) (ys i)) := by
  have hcardA : Fintype.card (Fin (2 * k - 1)) = 2 * k - 1 := Fintype.card_fin _
  have hcardB : Fintype.card (Fin (2 * k)) = 2 * k := Fintype.card_fin _
  rcases hdel with ⟨b0, hrest, hbud⟩ | ⟨hk5, a0, b1, b2, hb12, hmiss⟩ | ⟨a1, a2, b1, b2, ha12, hb12, hmiss⟩
  · refine host_A3_col_budget hk hcardA hcardB hdisj b0 hrest ?_
    have heq : (univ.filter fun a => Missing R B a b0) = univ.filter fun a => ¬ R a b0 ∧ ¬ B a b0 := by
      ext a; rw [mem_filter, mem_filter]; rfl
    rw [heq]; exact hbud
  · exact host_A3_two_at_point hk5 hcardA hcardB hdisj a0 b1 b2 hb12 (fun a b ⟨h1, h2⟩ => hmiss a b h1 h2)
  · exact host_A3_two_disjoint hk hcardA hcardB hdisj a1 a2 b1 b2 ha12 hb12 (fun a b ⟨h1, h2⟩ => hmiss a b h1 h2)

end TripartiteAndRaw

end
end C1
