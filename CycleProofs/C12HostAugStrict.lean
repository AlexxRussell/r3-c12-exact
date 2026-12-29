module

public import CycleProofs.C12Common
public import CycleProofs.C12HostR10Base
public import CycleProofs.C12CertTies

@[expose] public section

/-!
# C12HostAugStrict: Strict-Majority Exclusion for `Aug-C12` (Paper Sections 11.1 to 11.3)

Formalizes the unconditional Strict-Majority Exclusion Theorem `C1.aug_strict_le_four`:
in any red-blue coloring of the augmented host (`8` labels, `15` rows, an intact `9`-clique `K`
inside the rows) avoiding monochromatic `C_{12}`, at most `4` rows have red degree `>= 5`.
-/

open SimpleGraph Finset

namespace C1

section AugStrictInternal

noncomputable section
open scoped Classical

/-! ## Section 1: Context, Color-Complement Helpers, and Elementary Tools (Paper §11.1) -/

private structure AugCtx {V : Type*} [Fintype V] [DecidableEq V]
    (R B : SimpleGraph V) (Labs Rows K : Finset V) : Prop where
  hRB : Disjoint R B
  hLabs : Labs.card = 8
  hRows : Rows.card = 15
  hdisj : Disjoint Labs Rows
  hKRows : K ⊆ Rows
  hKcard : K.card = 9
  hcross : ∀ a ∈ Labs, ∀ r ∈ Rows, R.Adj a r ∨ B.Adj a r
  hK : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → R.Adj x y ∨ B.Adj x y
  hnoR : ¬ (cycleGraph 12 ⊑ R)
  hnoB : ¬ (cycleGraph 12 ⊑ B)

private lemma AugCtx.swap {V : Type*} [Fintype V] [DecidableEq V]
    {R B : SimpleGraph V} {Labs Rows K : Finset V}
    (ctx : AugCtx R B Labs Rows K) : AugCtx B R Labs Rows K where
  hRB := ctx.hRB.symm
  hLabs := ctx.hLabs
  hRows := ctx.hRows
  hdisj := ctx.hdisj
  hKRows := ctx.hKRows
  hKcard := ctx.hKcard
  hcross := fun a ha r hr => (ctx.hcross a ha r hr).symm
  hK := fun x hx y hy hxy => (ctx.hK x hx y hy hxy).symm
  hnoR := ctx.hnoB
  hnoB := ctx.hnoR

private lemma AugCtx.not_both {V : Type*} [Fintype V] [DecidableEq V]
    {R B : SimpleGraph V} {Labs Rows K : Finset V}
    (ctx : AugCtx R B Labs Rows K) {u v : V} (hR : R.Adj u v) (hB : B.Adj u v) : False :=
  SimpleGraph.disjoint_left.mp ctx.hRB u v hR hB

private lemma AugCtx.cross_B_iff_not_R {V : Type*} [Fintype V] [DecidableEq V]
    {R B : SimpleGraph V} {Labs Rows K : Finset V}
    (ctx : AugCtx R B Labs Rows K) {a r : V} (ha : a ∈ Labs) (hr : r ∈ Rows) :
    B.Adj r a ↔ ¬ R.Adj r a :=
  ⟨fun hB hR => ctx.not_both hR hB,
   fun hnR => (ctx.hcross a ha r hr).elim (fun hR => (hnR hR.symm).elim) (fun hB => hB.symm)⟩

private lemma AugCtx.cross_R_iff_not_B {V : Type*} [Fintype V] [DecidableEq V]
    {R B : SimpleGraph V} {Labs Rows K : Finset V}
    (ctx : AugCtx R B Labs Rows K) {a r : V} (ha : a ∈ Labs) (hr : r ∈ Rows) :
    R.Adj r a ↔ ¬ B.Adj r a :=
  ctx.swap.cross_B_iff_not_R ha hr

private lemma AugCtx.K_B_iff_not_R {V : Type*} [Fintype V] [DecidableEq V]
    {R B : SimpleGraph V} {Labs Rows K : Finset V}
    (ctx : AugCtx R B Labs Rows K) {x y : V} (hx : x ∈ K) (hy : y ∈ K) (hxy : x ≠ y) :
    B.Adj x y ↔ ¬ R.Adj x y :=
  ⟨fun hB hR => ctx.not_both hR hB,
   fun hnR => (ctx.hK x hx y hy hxy).resolve_left hnR⟩

private lemma AugCtx.K_R_iff_not_B {V : Type*} [Fintype V] [DecidableEq V]
    {R B : SimpleGraph V} {Labs Rows K : Finset V}
    (ctx : AugCtx R B Labs Rows K) {x y : V} (hx : x ∈ K) (hy : y ∈ K) (hxy : x ≠ y) :
    R.Adj x y ↔ ¬ B.Adj x y :=
  ctx.swap.K_B_iff_not_R hx hy hxy

private lemma card_filter_add_neg' {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter fun x => ¬ p x).card = s.card := by
  have hd : Disjoint (s.filter p) (s.filter fun x => ¬ p x) :=
    Finset.disjoint_left.mpr fun x h1 h2 => (mem_filter.mp h2).2 (mem_filter.mp h1).2
  rw [← card_union_of_disjoint hd]
  congr 1; ext x; simp only [mem_union, mem_filter]
  by_cases h : p x <;> simp [h]

private lemma card_le_of_inj' {α β : Type*} {s : Finset α} {t : Finset β} (f : α → β)
    (hmaps : ∀ x ∈ s, f x ∈ t) (hinj : ∀ x ∈ s, ∀ y ∈ s, f x = f y → x = y) :
    s.card ≤ t.card :=
  Finset.card_le_card_of_injOn f (fun x hx => mem_coe.mpr (hmaps x hx))
    (fun x hx y hy h => hinj x hx y hy h)

private lemma AugCtx.deg_R_add_B_labs {V : Type*} [Fintype V] [DecidableEq V]
    {R B : SimpleGraph V} {Labs Rows K : Finset V}
    (ctx : AugCtx R B Labs Rows K) {U : Finset V} (hU : U ⊆ Labs) {r : V} (hr : r ∈ Rows) :
    (U.filter (R.Adj r)).card + (U.filter (B.Adj r)).card = U.card := by
  have hEq : U.filter (B.Adj r) = U.filter (fun a => ¬ R.Adj r a) := by
    ext a; simp only [mem_filter]
    exact ⟨fun ⟨ha, hB⟩ => ⟨ha, (ctx.cross_B_iff_not_R (hU ha) hr).mp hB⟩,
      fun ⟨ha, hnR⟩ => ⟨ha, (ctx.cross_B_iff_not_R (hU ha) hr).mpr hnR⟩⟩
  rw [hEq]
  exact card_filter_add_neg' U (R.Adj r)

private lemma AugCtx.deg_R_add_B_rows {V : Type*} [Fintype V] [DecidableEq V]
    {R B : SimpleGraph V} {Labs Rows K : Finset V}
    (ctx : AugCtx R B Labs Rows K) {S : Finset V} (hS : S ⊆ Rows) {a : V} (ha : a ∈ Labs) :
    (S.filter (R.Adj a)).card + (S.filter (B.Adj a)).card = S.card := by
  have hEq : S.filter (B.Adj a) = S.filter (fun r => ¬ R.Adj a r) := by
    ext r; simp only [mem_filter]
    exact ⟨fun ⟨hr, hB⟩ => ⟨hr, fun hR => ctx.not_both hR hB⟩,
      fun ⟨hr, hnR⟩ => ⟨hr, (ctx.hcross a ha r (hS hr)).resolve_left hnR⟩⟩
  rw [hEq]
  exact card_filter_add_neg' S (R.Adj a)

private lemma AugCtx.deg_R_add_B_K_disj {V : Type*} [Fintype V] [DecidableEq V]
    {R B : SimpleGraph V} {Labs Rows K : Finset V}
    (ctx : AugCtx R B Labs Rows K) {S : Finset V} (hS : S ⊆ K) {x : V} (hx : x ∈ K) (hxS : x ∉ S) :
    (S.filter (R.Adj x)).card + (S.filter (B.Adj x)).card = S.card := by
  have hEq : S.filter (B.Adj x) = S.filter (fun y => ¬ R.Adj x y) := by
    ext y; simp only [mem_filter]
    exact ⟨fun ⟨hy, hB⟩ => ⟨hy, fun hR => ctx.not_both hR hB⟩,
      fun ⟨hy, hnR⟩ => ⟨hy, (ctx.K_B_iff_not_R hx (hS hy) (fun h => hxS (h ▸ hy))).mpr hnR⟩⟩
  rw [hEq]
  exact card_filter_add_neg' S (R.Adj x)

private lemma AugCtx.deg_R_add_B_K_mem {V : Type*} [Fintype V] [DecidableEq V]
    {R B : SimpleGraph V} {Labs Rows K : Finset V}
    (ctx : AugCtx R B Labs Rows K) {S : Finset V} (hS : S ⊆ K) {x : V} (hx : x ∈ S) :
    (S.filter (R.Adj x)).card + (S.filter (B.Adj x)).card = S.card - 1 := by
  have hR : S.filter (R.Adj x) = (S.erase x).filter (R.Adj x) := by
    ext y; simp only [mem_filter, mem_erase]
    exact ⟨fun ⟨hy, h⟩ => ⟨⟨h.ne.symm, hy⟩, h⟩, fun ⟨⟨_, hy⟩, h⟩ => ⟨hy, h⟩⟩
  have hB : S.filter (B.Adj x) = (S.erase x).filter (B.Adj x) := by
    ext y; simp only [mem_filter, mem_erase]
    exact ⟨fun ⟨hy, h⟩ => ⟨⟨h.ne.symm, hy⟩, h⟩, fun ⟨⟨_, hy⟩, h⟩ => ⟨hy, h⟩⟩
  rw [hR, hB, ctx.deg_R_add_B_K_disj ((erase_subset x S).trans hS) (hS hx) (notMem_erase x S),
    card_erase_of_mem hx]

private lemma AugCtx.edgeCount_R_add_B_K {V : Type*} [Fintype V] [DecidableEq V]
    {R B : SimpleGraph V} {Labs Rows K : Finset V}
    (ctx : AugCtx R B Labs Rows K) {S : Finset V} (hS : S ⊆ K) :
    2 * (edgeCountIn R S + edgeCountIn B S) = S.card * (S.card - 1) := by
  rw [mul_add, two_mul_edgeCountIn_eq_sum_degIn, two_mul_edgeCountIn_eq_sum_degIn,
    ← Finset.sum_add_distrib]
  have hsum : ∑ u ∈ S, (degIn R S u + degIn B S u) = ∑ _u ∈ S, (S.card - 1) :=
    Finset.sum_congr rfl fun u hu => ctx.deg_R_add_B_K_mem hS hu
  rw [hsum, Finset.sum_const, smul_eq_mul]

/-- Local copy of fixed-column bipartite closure on `k x k` (`k >= 2`). -/
private theorem bip_closure_fixed_cols' {A B : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] {k : ℕ} (hk : 2 ≤ k)
    (hA : Fintype.card A = k) (hB : Fintype.card B = k)
    (Fixed : Finset B) (H : A → B → Prop) (hno : ¬ HasBipCycle H k) :
    ∃ H' : A → B → Prop,
      (∀ a b, H a b → H' a b) ∧
      (∀ a b, b ∈ Fixed → (H' a b ↔ H a b)) ∧
      ¬ HasBipCycle H' k ∧
      ∀ a b, b ∉ Fixed → ¬ H' a b →
        (univ.filter (H' a)).card + (univ.filter fun x => H' x b).card ≤ k := by
  let miss (K : A → B → Prop) : Finset (A × B) :=
    (univ ×ˢ (univ \ Fixed)).filter fun p => ¬ K p.1 p.2
  have mem_miss : ∀ (K : A → B → Prop) (p : A × B), p ∈ miss K ↔ p.2 ∉ Fixed ∧ ¬ K p.1 p.2 := fun K p => by
    simp [miss]
  suffices ∀ m : ℕ, ∀ K : A → B → Prop, (miss K).card ≤ m → ¬ HasBipCycle K k →
      ∃ H' : A → B → Prop,
        (∀ a b, K a b → H' a b) ∧
        (∀ a b, b ∈ Fixed → (H' a b ↔ K a b)) ∧
        ¬ HasBipCycle H' k ∧
        ∀ a b, b ∉ Fixed → ¬ H' a b →
          (univ.filter (H' a)).card + (univ.filter fun x => H' x b).card ≤ k from
    this (miss H).card H (le_refl _) hno
  intro m
  induction m with
  | zero =>
    intro K hm hnoK
    refine ⟨K, fun _ _ h => h, fun _ _ _ => Iff.rfl, hnoK, fun a b hb hnot => ?_⟩
    exfalso
    have hmem : (a, b) ∈ miss K := (mem_miss K (a, b)).mpr ⟨hb, hnot⟩
    have h0 : miss K = ∅ := card_eq_zero.mp (by omega)
    rw [h0] at hmem; exact notMem_empty _ hmem
  | succ m ih =>
    intro K hm hnoK
    by_cases hdone : ∀ a b, b ∉ Fixed → ¬ K a b →
        (univ.filter (K a)).card + (univ.filter fun x => K x b).card ≤ k
    · exact ⟨K, fun _ _ h => h, fun _ _ _ => Iff.rfl, hnoK, hdone⟩
    · push Not at hdone
      obtain ⟨a0, b0, hb0, hnot, hgt⟩ := hdone
      let K1 : A → B → Prop := fun a b => K a b ∨ (a = a0 ∧ b = b0)
      have hnoK1 : ¬ HasBipCycle K1 k :=
        bip_add_edge_no_cycle hk hA hB hnoK a0 b0 hnot (by omega)
      have hsub : miss K1 ⊂ miss K := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun p hp => ?_, fun hEq => ?_⟩
        · obtain ⟨hbf, hn⟩ := (mem_miss K1 p).mp hp
          exact (mem_miss K p).mpr ⟨hbf, fun hK => hn (Or.inl hK)⟩
        · have hm0 : (a0, b0) ∈ miss K := (mem_miss K (a0, b0)).mpr ⟨hb0, hnot⟩
          rw [← hEq] at hm0
          exact ((mem_miss K1 (a0, b0)).mp hm0).2 (Or.inr ⟨rfl, rfl⟩)
      have hcard_lt : (miss K1).card < (miss K).card := card_lt_card hsub
      obtain ⟨H', hK1H', hfix', hnoH', hcl⟩ := ih K1 (by omega) hnoK1
      refine ⟨H', fun a b h => hK1H' a b (Or.inl h), fun a b hb => ?_, hnoH', hcl⟩
      rw [hfix' a b hb]
      refine ⟨fun h => ?_, fun h => Or.inl h⟩
      rcases h with h | ⟨_, rfl⟩
      · exact h
      · exact (hb0 hb).elim

/-- Opening a spanning `C_{2(m+1)}` at a dummy column `none : Option P` connected only to `{u, v}`
    produces a `2m`-edge alternating path from `u` to `v` via `P`. -/
private lemma bip_cycle_dummy_col_to_path' {S P : Type*} [Fintype S] [DecidableEq S]
    [Fintype P] [DecidableEq P] {m : ℕ} (hm : 1 ≤ m)
    (hS : Fintype.card S = m + 1) (hP : Fintype.card P = m)
    {H : S → Option P → Prop} {u v : S}
    (hnone : ∀ x : S, H x none ↔ (x = u ∨ x = v))
    (hcyc : HasBipCycle H (m + 1)) :
    HasBipPath (fun (y : P) (x : S) => H x (some y)) m u v := by
  obtain ⟨xs, ys, hxs, hys, hadj⟩ := hcyc
  have hbijY : Function.Bijective ys := (Fintype.bijective_iff_injective_and_card ys).mpr
    ⟨hys, by rw [Fintype.card_fin, Fintype.card_option, hP]⟩
  obtain ⟨r0, hr0⟩ := hbijY.2 none
  have hstep0 := hadj r0; rw [hr0] at hstep0
  let nxt0 : Fin (m + 1) := ⟨(r0.val + 1) % (m + 1), Nat.mod_lt _ (by omega)⟩
  have hne_idx : r0 ≠ nxt0 := by
    intro h; have hv := congrArg Fin.val h; dsimp only [nxt0] at hv
    have hr := r0.isLt
    by_cases c : r0.val + 1 < m + 1
    · rw [Nat.mod_eq_of_lt c] at hv; omega
    · rw [show r0.val + 1 = m + 1 by omega, Nat.mod_self] at hv; omega
  have hx0_uv : xs r0 = u ∨ xs r0 = v := (hnone _).mp hstep0.1
  have hxn_uv : xs nxt0 = u ∨ xs nxt0 = v := (hnone _).mp hstep0.2
  have hxs_ne : xs r0 ≠ xs nxt0 := fun h => hne_idx (hxs h)
  let xs' : Fin (m + 1) → S := fun i => xs ⟨(r0.val + 1 + i.val) % (m + 1), Nat.mod_lt _ (by omega)⟩
  have hshift_inj : ∀ a b : Fin (m + 1),
      (r0.val + 1 + a.val) % (m + 1) = (r0.val + 1 + b.val) % (m + 1) → a = b := by
    intro a b hEq
    have ha := a.isLt; have hb := b.isLt; have hr := r0.isLt
    apply Fin.ext
    by_cases c1 : r0.val + 1 + a.val < m + 1 <;> by_cases c2 : r0.val + 1 + b.val < m + 1
    · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_of_lt c2] at hEq; omega
    · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hEq; omega
    · rw [Nat.mod_eq_of_lt c2, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hEq; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hEq; omega
  have hxs'_inj : Function.Injective xs' := fun a b h => hshift_inj a b (congrArg Fin.val (hxs h))
  have hy_some : ∀ i : Fin m, ∃ y : P, ys ⟨(r0.val + 1 + i.val) % (m + 1), Nat.mod_lt _ (by omega)⟩ = some y := by
    intro i
    cases hEq : ys ⟨(r0.val + 1 + i.val) % (m + 1), Nat.mod_lt _ (by omega)⟩ with
    | some y => exact ⟨y, rfl⟩
    | none =>
      exfalso
      have h1 := congrArg Fin.val (hys (hEq.trans hr0.symm)); dsimp only at h1
      have hi := i.isLt; have hr := r0.isLt
      by_cases c : r0.val + 1 + i.val < m + 1
      · rw [Nat.mod_eq_of_lt c] at h1; omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h1; omega
  choose ys' hys' using hy_some
  have hys'_inj : Function.Injective ys' := by
    intro a b hEq
    have h1 := hys ((hys' a).trans ((congrArg some hEq).trans (hys' b).symm))
    have hfin := hshift_inj ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ (congrArg Fin.val h1)
    exact Fin.ext (congrArg (Fin.val : Fin (m + 1) → ℕ) hfin)
  have hpath_raw : HasBipPath (fun (y : P) (x : S) => H x (some y)) m (xs' ⟨0, by omega⟩) (xs' ⟨m, by omega⟩) := by
    refine ⟨ys', xs', hys'_inj, hxs'_inj, rfl, rfl, fun i => ?_⟩
    let idx : Fin (m + 1) := ⟨(r0.val + 1 + i.val) % (m + 1), Nat.mod_lt _ (by omega)⟩
    have hst := hadj idx
    have hnext : (⟨(idx.val + 1) % (m + 1), Nat.mod_lt _ (by omega)⟩ : Fin (m + 1)) =
        ⟨(r0.val + 1 + (i.val + 1)) % (m + 1), Nat.mod_lt _ (by omega)⟩ := by
      apply Fin.ext; dsimp only [idx]; rw [Nat.mod_add_mod, Nat.add_assoc]
    have h1 : H (xs idx) (some (ys' i)) := (hys' i) ▸ hst.1
    have h2 : H (xs ⟨(r0.val + 1 + (i.val + 1)) % (m + 1), Nat.mod_lt _ (by omega)⟩) (some (ys' i)) := by
      rw [← hnext, ← hys' i]; exact hst.2
    exact ⟨h1, h2⟩
  have h0_eq : xs' ⟨0, by omega⟩ = xs nxt0 := rfl
  have hm_eq : xs' ⟨m, by omega⟩ = xs r0 := by
    dsimp only [xs']; congr 1; apply Fin.ext; dsimp only
    have hr := r0.isLt
    rw [show r0.val + 1 + m = r0.val + (m + 1) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hr]
  rw [h0_eq, hm_eq] at hpath_raw
  rcases hxn_uv with h1 | h1 <;> rcases hx0_uv with h2 | h2
  · exact (hxs_ne (h2.trans h1.symm)).elim
  · rw [h1, h2] at hpath_raw; exact hpath_raw
  · rw [h1, h2] at hpath_raw; exact hpath_raw.symm
  · exact (hxs_ne (h2.trans h1.symm)).elim

/-- Traversing a linear forest of `m` pairs inside `Sel` (`|Sel| = k`) using `m` prescribed
    columns and `k - m` complete columns yields a spanning `HasBipCycle H' k`. -/
private lemma linear_forest_spanning_cycle' {α C : Type*} [DecidableEq α]
    [Fintype C] [DecidableEq C] {k m : ℕ} (hk : 2 ≤ k)
    {Sel : Finset α} (hSel : Sel.card = k) (hC : Fintype.card C = k)
    {pair : Fin m → α × α} (hf : IsLinearForestPairs Sel pair)
    {H' : Sel → C → Prop}
    (col : Fin m → C) (hcol_inj : Function.Injective col)
    (hcol_adj : ∀ r : Fin m,
      ∀ (h1 : (pair r).1 ∈ Sel) (h2 : (pair r).2 ∈ Sel),
        H' ⟨(pair r).1, h1⟩ (col r) ∧ H' ⟨(pair r).2, h2⟩ (col r))
    (hfull : ∀ (x : Sel) (c : C), (∀ r : Fin m, c ≠ col r) → H' x c) :
    HasBipCycle H' k := by
  obtain ⟨hsupp, _, v, ord, hord_inj, hord_img, pos, hpos_inj, hpos_pair⟩ := hf
  have hv_eq : v = (pairSupp pair).card := by
    rw [← hord_img, Finset.card_image_of_injective _ hord_inj, card_univ, Fintype.card_fin]
  have hv_le : v ≤ k := by rw [hv_eq, ← hSel]; exact card_le_card hsupp
  have hrem_card : (Sel \ pairSupp pair).card = k - v := by
    rw [card_sdiff_of_subset hsupp, hSel, hv_eq]
  let eRem : Fin (k - v) ≃ ↥(Sel \ pairSupp pair) := ((Sel \ pairSupp pair).equivFinOfCardEq hrem_card).symm
  let xs : Fin k → Sel := fun i =>
    if hi : i.val < v then
      ⟨ord ⟨i.val, hi⟩, hsupp (hord_img ▸ mem_image_of_mem ord (mem_univ _))⟩
    else
      ⟨(eRem ⟨i.val - v, by have := i.isLt; omega⟩).1, (mem_sdiff.mp (eRem _).2).1⟩
  have hxs_inj : Function.Injective xs := by
    intro i j hEq
    have hval := congrArg Subtype.val hEq
    dsimp only [xs] at hval
    split_ifs at hval with hi hj hj
    · dsimp only at hval; have := congrArg Fin.val (hord_inj hval); dsimp only at this; exact Fin.ext this
    · exfalso
      dsimp only at hval
      have hmem : ord ⟨i.val, hi⟩ ∈ pairSupp pair := hord_img ▸ mem_image_of_mem ord (mem_univ _)
      exact (mem_sdiff.mp (eRem ⟨j.val - v, by have := j.isLt; omega⟩).2).2 (hval ▸ hmem)
    · exfalso
      dsimp only at hval
      have hmem : ord ⟨j.val, hj⟩ ∈ pairSupp pair := hord_img ▸ mem_image_of_mem ord (mem_univ _)
      exact (mem_sdiff.mp (eRem ⟨i.val - v, by have := i.isLt; omega⟩).2).2 (hval.symm ▸ hmem)
    · dsimp only at hval; have := congrArg Fin.val (eRem.injective (Subtype.ext hval)); dsimp only at this
      exact Fin.ext (by omega)
  let gapIdx : Fin m → Fin k := fun r => ⟨(pos r).val, by have := (pos r).isLt; omega⟩
  have hgap_inj : Function.Injective gapIdx := fun r1 r2 hEq =>
    hpos_inj (Fin.ext (congrArg (Fin.val : Fin k → ℕ) hEq))
  let Occ : Finset (Fin k) := univ.image gapIdx
  let FreeGaps : Finset (Fin k) := univ \ Occ
  let UsedCols : Finset C := univ.image col
  let FreeCols : Finset C := univ \ UsedCols
  have hOcc_card : Occ.card = m := by
    rw [Finset.card_image_of_injective _ hgap_inj, card_univ, Fintype.card_fin]
  have hUsed_card : UsedCols.card = m := by
    rw [Finset.card_image_of_injective _ hcol_inj, card_univ, Fintype.card_fin]
  have hFG_card : FreeGaps.card = k - m := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hOcc_card]
  have hFC_card : FreeCols.card = k - m := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, hC, hUsed_card]
  let eFree : FreeGaps ≃ FreeCols :=
    (FreeGaps.equivFinOfCardEq hFG_card).trans (FreeCols.equivFinOfCardEq hFC_card).symm
  let ys : Fin k → C := fun i =>
    if hi : i ∈ Occ then
      col (Classical.choose (mem_image.mp hi))
    else
      (eFree ⟨i, mem_sdiff.mpr ⟨mem_univ i, hi⟩⟩).1
  have hys_inj : Function.Injective ys := by
    intro i j hEq
    dsimp only [ys] at hEq
    split_ifs at hEq with hi hj hj
    · have hr := hcol_inj hEq
      have h1 := (Classical.choose_spec (mem_image.mp hi)).2
      have h2 := (Classical.choose_spec (mem_image.mp hj)).2
      rw [← h1, hr, h2]
    · exfalso
      have hmem : col (Classical.choose (mem_image.mp hi)) ∈ UsedCols := mem_image_of_mem col (mem_univ _)
      exact (mem_sdiff.mp (eFree _).2).2 (hEq ▸ hmem)
    · exfalso
      have hmem : col (Classical.choose (mem_image.mp hj)) ∈ UsedCols := mem_image_of_mem col (mem_univ _)
      exact (mem_sdiff.mp (eFree _).2).2 (hEq.symm ▸ hmem)
    · exact congrArg Subtype.val (eFree.injective (Subtype.ext hEq))
  refine ⟨xs, ys, hxs_inj, hys_inj, fun i => ?_⟩
  by_cases hi : i ∈ Occ
  · let r := Classical.choose (mem_image.mp hi)
    have hr : gapIdx r = i := (Classical.choose_spec (mem_image.mp hi)).2
    have hys_i : ys i = col r := by simp only [ys, hi, ↓reduceDIte, r]
    obtain ⟨hstep, hset⟩ := hpos_pair r
    have hi_val : i.val = (pos r).val := congrArg Fin.val hr.symm
    have hi_lt : i.val < v := by omega
    have hnxt_mod : (i.val + 1) % k = (pos r).val + 1 := by
      rw [hi_val, Nat.mod_eq_of_lt (by omega)]
    have hnxt_lt : (i.val + 1) % k < v := by omega
    have hxs_i : (xs i).1 = ord (pos r) := by
      dsimp only [xs]; rw [dite_eq_left hi_lt]; exact congrArg ord (Fin.ext hi_val)
    have hxs_nxt : (xs ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩).1 = ord ⟨(pos r).val + 1, hstep⟩ := by
      dsimp only [xs]; rw [dite_eq_left hnxt_lt]; exact congrArg ord (Fin.ext hnxt_mod)
    have hp1 : (pair r).1 ∈ Sel := hsupp (mem_biUnion.mpr ⟨r, mem_univ r, by simp⟩)
    have hp2 : (pair r).2 ∈ Sel := hsupp (mem_biUnion.mpr ⟨r, mem_univ r, by simp⟩)
    have hadj_r := hcol_adj r hp1 hp2
    have hmem_pair : ∀ w : Sel, w.1 ∈ ({(pair r).1, (pair r).2} : Finset α) → H' w (col r) := by
      intro w hw
      simp only [mem_insert, mem_singleton] at hw
      rcases hw with hw1 | hw2
      · have : w = ⟨(pair r).1, hp1⟩ := Subtype.ext hw1; rw [this]; exact hadj_r.1
      · have : w = ⟨(pair r).2, hp2⟩ := Subtype.ext hw2; rw [this]; exact hadj_r.2
    rw [hys_i]
    refine ⟨hmem_pair (xs i) ?_, hmem_pair (xs ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩) ?_⟩
    · rw [hxs_i, ← hset]; exact mem_insert_self _ _
    · rw [hxs_nxt, ← hset]; exact mem_insert_of_mem (mem_singleton_self _)
  · have hys_free : ∀ r : Fin m, ys i ≠ col r := by
      intro r hEq
      have hmem : ys i ∈ FreeCols := by
        dsimp only [ys]; rw [dite_eq_right hi]; exact (eFree _).2
      exact (mem_sdiff.mp hmem).2 (hEq ▸ mem_image_of_mem col (mem_univ r))
    exact ⟨hfull _ _ hys_free, hfull _ _ hys_free⟩

/-- Closing a `10`-edge bipartite path between `u, v ∈ Sel` through `P` (`|P| = 5`, disjoint from `Sel`)
    via an outside vertex `z ∉ P ∪ Sel` adjacent to both `u` and `v` produces `cycleGraph 12 ⊑ G`. -/
private lemma bipPath5_close_outside_vertex {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {Sel P : Finset V} (hdisj : Disjoint Sel P)
    {u v : Sel}
    (hp : HasBipPath (fun (y : P) (x : Sel) => G.Adj x.1 y.1) 5 u v)
    {z : V} (hzS : z ∉ Sel) (hzP : z ∉ P)
    (hzu : G.Adj z u.1) (hzv : G.Adj z v.1) :
    cycleGraph 12 ⊑ G := by
  obtain ⟨ys, xs, hys, hxs, hx0, hx5, hadj⟩ := hp
  let cyc : Fin 12 → V := fun i =>
    if h11 : i.val = 11 then z
    else if heven : i.val % 2 = 0 then (xs ⟨i.val / 2, by omega⟩).1
    else (ys ⟨i.val / 2, by omega⟩).1
  refine (cycle_copy_iff_mod (L := 12) (by decide) G).mpr ⟨cyc, ?_, ?_⟩
  · intro i j hEq
    dsimp only [cyc] at hEq
    split_ifs at hEq with h1 h2 h3 h4 h5 h6 h7 h8
    · exact Fin.ext (by omega)
    · exact (hzS (hEq ▸ (xs _).2)).elim
    · exact (hzP (hEq ▸ (ys _).2)).elim
    · exact (hzS (hEq.symm ▸ (xs _).2)).elim
    · have := congrArg Fin.val (hxs (Subtype.ext hEq)); dsimp only at this; exact Fin.ext (by omega)
    · exact (Finset.disjoint_left.mp hdisj (xs _).2 (hEq ▸ (ys _).2)).elim
    · exact (hzP (hEq.symm ▸ (ys _).2)).elim
    · exact (Finset.disjoint_left.mp hdisj (xs _).2 (hEq.symm ▸ (ys _).2)).elim
    · have := congrArg Fin.val (hys (Subtype.ext hEq)); dsimp only at this; exact Fin.ext (by omega)
  · intro i
    fin_cases i
    · simpa [cyc] using (hadj ⟨0, by decide⟩).1
    · simpa [cyc] using (hadj ⟨0, by decide⟩).2.symm
    · simpa [cyc] using (hadj ⟨1, by decide⟩).1
    · simpa [cyc] using (hadj ⟨1, by decide⟩).2.symm
    · simpa [cyc] using (hadj ⟨2, by decide⟩).1
    · simpa [cyc] using (hadj ⟨2, by decide⟩).2.symm
    · simpa [cyc] using (hadj ⟨3, by decide⟩).1
    · simpa [cyc] using (hadj ⟨3, by decide⟩).2.symm
    · simpa [cyc] using (hadj ⟨4, by decide⟩).1
    · simpa [cyc] using (hadj ⟨4, by decide⟩).2.symm
    · have h5 : (xs 5).1 = v.1 := congrArg Subtype.val hx5
      simpa [cyc, h5] using hzv.symm
    · have h0 : (xs 0).1 = u.1 := congrArg Subtype.val hx0
      simpa [cyc, h0] using hzu

/-- Constructing `cycleGraph 12 ⊑ G` directly from 12 explicit vertices. -/
private lemma cycle12_of_12 {V : Type*} {G : SimpleGraph V}
    (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 : V)
    (hnd : ([v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11] : List V).Nodup)
    (e0 : G.Adj v0 v1) (e1 : G.Adj v1 v2) (e2 : G.Adj v2 v3) (e3 : G.Adj v3 v4)
    (e4 : G.Adj v4 v5) (e5 : G.Adj v5 v6) (e6 : G.Adj v6 v7) (e7 : G.Adj v7 v8)
    (e8 : G.Adj v8 v9) (e9 : G.Adj v9 v10) (e10 : G.Adj v10 v11) (e11 : G.Adj v11 v0) :
    cycleGraph 12 ⊑ G := by
  let L : List V := [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]
  have hlen : L.length = 12 := rfl
  refine (cycle_copy_iff_mod (L := 12) (by decide) G).mpr
    ⟨fun i : Fin 12 => L[i.val]'(by omega), ?_, ?_⟩
  · intro i j hEq
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hEq)
  · intro i; fin_cases i
    · exact e0
    · exact e1
    · exact e2
    · exact e3
    · exact e4
    · exact e5
    · exact e6
    · exact e7
    · exact e8
    · exact e9
    · exact e10
    · exact e11

/-- Quartet square closure: row degree `>= 3` on `U` (`|U| = 4`) and every label of `U` misses `<= 2` rows. -/
private theorem quartet_cycle_row3_colmiss2 {α β : Type*} [DecidableEq α] [DecidableEq β]
    {M : Finset α} {U : Finset β} {R : α → β → Prop}
    {j : ℕ} (hj : 1 ≤ j ∧ j ≤ 4) (hM : 4 + j ≤ M.card) (hU : U.card = 4)
    {pair : Fin j → α × α} (hlin : IsLinearForestPairs M pair)
    (hrow3 : ∀ x ∈ M, 3 ≤ (U.filter (R x)).card)
    (hcol2 : ∀ y ∈ U, (M.filter fun x => ¬ R x y).card ≤ 2) :
    ∃ Sel ⊆ M, Sel.card = 4 + j ∧ pairSupp pair ⊆ Sel ∧
      HasBipCycle (fun (x : Sel) (c : U ⊕ Fin j) =>
        match c with
        | Sum.inl y => R x.1 y.1
        | Sum.inr r => x.1 = (pair r).1 ∨ x.1 = (pair r).2) (4 + j) := by
  let Supp := pairSupp pair
  have hSupp_le : Supp.card ≤ 4 + j := (pairSupp_card_le pair).trans (by omega)
  have hrem : 4 + j - Supp.card ≤ (M \ Supp).card := by
    rw [card_sdiff_of_subset hlin.1]; dsimp only [Supp] at hSupp_le ⊢; omega
  obtain ⟨F, hFsub, hFcard⟩ := exists_subset_card_eq hrem
  let Sel := Supp ∪ F
  have hSel_sub : Sel ⊆ M := union_subset hlin.1 (hFsub.trans sdiff_subset)
  have hSel_card : Sel.card = 4 + j := by
    rw [card_union_of_disjoint (Finset.disjoint_left.mpr fun x hxS hxF => (mem_sdiff.mp (hFsub hxF)).2 hxS),
      hFcard]; omega
  refine ⟨Sel, hSel_sub, hSel_card, subset_union_left, ?_⟩
  let H : Sel → (U ⊕ Fin j) → Prop := fun x c =>
    match c with
    | Sum.inl y => R x.1 y.1
    | Sum.inr r => x.1 = (pair r).1 ∨ x.1 = (pair r).2
  by_contra hno
  let Fixed : Finset (U ⊕ Fin j) := (univ : Finset (Fin j)).image Sum.inr
  obtain ⟨H', hle, _, hno', hcl⟩ := bip_closure_fixed_cols' (k := 4 + j) (by omega)
    (by rw [Fintype.card_coe, hSel_card])
    (by rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_fin, hU])
    Fixed H hno
  have hfull : ∀ (x : Sel) (y : U), H' x (Sum.inl y) := by
    intro x y
    by_contra hnot
    have hdx3 : 3 ≤ (univ.filter (H' x)).card :=
      (hrow3 x.1 (hSel_sub x.2)).trans (card_le_of_inj'
        (fun z => if hz : z ∈ U then Sum.inl ⟨z, hz⟩ else Sum.inl y)
        (fun z hz => by
          have hzU := (mem_filter.mp hz).1
          simp only [hzU, ↓reduceDIte, mem_filter, mem_univ, true_and]
          exact hle x (Sum.inl ⟨z, hzU⟩) (mem_filter.mp hz).2)
        (fun z1 hz1 z2 hz2 hEq => by
          have h1 := (mem_filter.mp hz1).1; have h2 := (mem_filter.mp hz2).1
          simp only [h1, h2, ↓reduceDIte, Sum.inl.injEq, Subtype.mk.injEq] at hEq; exact hEq))
    have hmiss : (univ.filter fun z : Sel => ¬ H' z (Sum.inl y)).card ≤ 2 :=
      (card_le_of_inj' (s := univ.filter fun z : Sel => ¬ H' z (Sum.inl y)) (Subtype.val : Sel → α)
        (fun z hz => mem_filter.mpr ⟨hSel_sub z.2, fun hR => (mem_filter.mp hz).2 (hle z (Sum.inl y) hR)⟩)
        (fun _ _ _ _ h => Subtype.ext h)).trans (hcol2 y.1 y.2)
    have htot := card_filter_add_neg' (univ : Finset Sel) (fun z : Sel => H' z (Sum.inl y))
    rw [card_univ, Fintype.card_coe, hSel_card] at htot
    have hnotFix : Sum.inl y ∉ Fixed := fun hm => by obtain ⟨r, _, hEq⟩ := mem_image.mp hm; cases hEq
    have := hcl x (Sum.inl y) hnotFix hnot
    omega
  exact hno' (linear_forest_spanning_cycle' (by omega) hSel_card
    (by rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_fin, hU])
    (hlin.mono subset_union_left) Sum.inr Sum.inr_injective
    (fun r h1 h2 => ⟨hle ⟨(pair r).1, h1⟩ (Sum.inr r) (Or.inl rfl),
      hle ⟨(pair r).2, h2⟩ (Sum.inr r) (Or.inr rfl)⟩)
    (fun x c hne => by
      cases c with
      | inl y => exact hfull x y
      | inr r => exact (hne r rfl).elim))

/-- Quartet square closure: row degree `>= 2` on `U` (`|U| = 4`), one label `p0` misses `<= 2`,
    and all other labels of `U` miss `<= 1` row of `M`. -/
private theorem quartet_cycle_one_colmiss2 {α β : Type*} [DecidableEq α] [DecidableEq β]
    {M : Finset α} {U : Finset β} {R : α → β → Prop}
    {j : ℕ} (hj : 1 ≤ j ∧ j ≤ 4) (hM : 4 + j ≤ M.card) (hU : U.card = 4)
    {pair : Fin j → α × α} (hlin : IsLinearForestPairs M pair)
    (hrow2 : ∀ x ∈ M, 2 ≤ (U.filter (R x)).card)
    {p0 : β} (hp0 : p0 ∈ U) (hp0_miss : (M.filter fun x => ¬ R x p0).card ≤ 2)
    (hoth_miss : ∀ y ∈ U, y ≠ p0 → (M.filter fun x => ¬ R x y).card ≤ 1) :
    ∃ Sel ⊆ M, Sel.card = 4 + j ∧ pairSupp pair ⊆ Sel ∧
      HasBipCycle (fun (x : Sel) (c : U ⊕ Fin j) =>
        match c with
        | Sum.inl y => R x.1 y.1
        | Sum.inr r => x.1 = (pair r).1 ∨ x.1 = (pair r).2) (4 + j) := by
  let Supp := pairSupp pair
  have hSupp_le : Supp.card ≤ 4 + j := (pairSupp_card_le pair).trans (by omega)
  have hrem : 4 + j - Supp.card ≤ (M \ Supp).card := by
    rw [card_sdiff_of_subset hlin.1]; dsimp only [Supp] at hSupp_le ⊢; omega
  obtain ⟨F, hFsub, hFcard⟩ := exists_subset_card_eq hrem
  let Sel := Supp ∪ F
  have hSel_sub : Sel ⊆ M := union_subset hlin.1 (hFsub.trans sdiff_subset)
  have hSel_card : Sel.card = 4 + j := by
    rw [card_union_of_disjoint (Finset.disjoint_left.mpr fun x hxS hxF => (mem_sdiff.mp (hFsub hxF)).2 hxS),
      hFcard]; omega
  refine ⟨Sel, hSel_sub, hSel_card, subset_union_left, ?_⟩
  let H : Sel → (U ⊕ Fin j) → Prop := fun x c =>
    match c with
    | Sum.inl y => R x.1 y.1
    | Sum.inr r => x.1 = (pair r).1 ∨ x.1 = (pair r).2
  by_contra hno
  let Fixed : Finset (U ⊕ Fin j) := (univ : Finset (Fin j)).image Sum.inr
  obtain ⟨H', hle, _, hno', hcl⟩ := bip_closure_fixed_cols' (k := 4 + j) (by omega)
    (by rw [Fintype.card_coe, hSel_card])
    (by rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_fin, hU])
    Fixed H hno
  have hnotFix : ∀ y : U, Sum.inl y ∉ Fixed := fun y hm => by
    obtain ⟨r, _, hEq⟩ := mem_image.mp hm; cases hEq
  have hstep1 : ∀ (x : Sel) (y : U), y.1 ≠ p0 → H' x (Sum.inl y) := by
    intro x y hyne
    by_contra hnot
    have hdx2 : 2 ≤ (univ.filter (H' x)).card :=
      (hrow2 x.1 (hSel_sub x.2)).trans (card_le_of_inj'
        (fun z => if hz : z ∈ U then Sum.inl ⟨z, hz⟩ else Sum.inl y)
        (fun z hz => by
          have hzU := (mem_filter.mp hz).1
          simp only [hzU, ↓reduceDIte, mem_filter, mem_univ, true_and]
          exact hle x (Sum.inl ⟨z, hzU⟩) (mem_filter.mp hz).2)
        (fun z1 hz1 z2 hz2 hEq => by
          have h1 := (mem_filter.mp hz1).1; have h2 := (mem_filter.mp hz2).1
          simp only [h1, h2, ↓reduceDIte, Sum.inl.injEq, Subtype.mk.injEq] at hEq; exact hEq))
    have hmiss : (univ.filter fun z : Sel => ¬ H' z (Sum.inl y)).card ≤ 1 :=
      (card_le_of_inj' (s := univ.filter fun z : Sel => ¬ H' z (Sum.inl y)) (Subtype.val : Sel → α)
        (fun z hz => mem_filter.mpr ⟨hSel_sub z.2, fun hR => (mem_filter.mp hz).2 (hle z (Sum.inl y) hR)⟩)
        (fun _ _ _ _ h => Subtype.ext h)).trans (hoth_miss y.1 y.2 hyne)
    have htot := card_filter_add_neg' (univ : Finset Sel) (fun z : Sel => H' z (Sum.inl y))
    rw [card_univ, Fintype.card_coe, hSel_card] at htot
    have := hcl x (Sum.inl y) (hnotFix y) hnot
    omega
  have hfull : ∀ (x : Sel) (y : U), H' x (Sum.inl y) := by
    intro x y
    by_cases hy : y.1 = p0
    · by_contra hnot
      have h3 : (U.erase p0).card = 3 := by rw [card_erase_of_mem hp0, hU]
      have hdx3 : 3 ≤ (univ.filter (H' x)).card := by
        rw [← h3]
        exact card_le_of_inj' (fun z => if hz : z ∈ U then Sum.inl ⟨z, hz⟩ else Sum.inl y)
          (fun z hz => by
            obtain ⟨hzne, hzU⟩ := mem_erase.mp hz
            simp only [hzU, ↓reduceDIte, mem_filter, mem_univ, true_and]
            exact hstep1 x ⟨z, hzU⟩ hzne)
          (fun z1 hz1 z2 hz2 hEq => by
            have h1 := (mem_erase.mp hz1).2; have h2 := (mem_erase.mp hz2).2
            simp only [h1, h2, ↓reduceDIte, Sum.inl.injEq, Subtype.mk.injEq] at hEq; exact hEq)
      have hmiss : (univ.filter fun z : Sel => ¬ H' z (Sum.inl y)).card ≤ 2 :=
        (card_le_of_inj' (s := univ.filter fun z : Sel => ¬ H' z (Sum.inl y)) (Subtype.val : Sel → α)
          (fun z hz => mem_filter.mpr ⟨hSel_sub z.2, fun hR =>
            (mem_filter.mp hz).2 (hle z (Sum.inl y) (by dsimp only [H]; rw [hy]; exact hR))⟩)
          (fun _ _ _ _ h => Subtype.ext h)).trans hp0_miss
      have htot := card_filter_add_neg' (univ : Finset Sel) (fun z : Sel => H' z (Sum.inl y))
      rw [card_univ, Fintype.card_coe, hSel_card] at htot
      have := hcl x (Sum.inl y) (hnotFix y) hnot
      omega
    · exact hstep1 x y hy
  exact hno' (linear_forest_spanning_cycle' (by omega) hSel_card
    (by rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_fin, hU])
    (hlin.mono subset_union_left) Sum.inr Sum.inr_injective
    (fun r h1 h2 => ⟨hle ⟨(pair r).1, h1⟩ (Sum.inr r) (Or.inl rfl),
      hle ⟨(pair r).2, h2⟩ (Sum.inr r) (Or.inr rfl)⟩)
    (fun x c hne => by
      cases c with
      | inl y => exact hfull x y
      | inr r => exact (hne r rfl).elim))

/-- `7 x 7` dummy square with `5` real columns `Z` missing `<= 1` incidence in total and `2` link dummies. -/
private theorem five_col_cycle_total_miss1 {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {D7 Z : Finset V} (hD7 : D7.card = 7) (hZ : Z.card = 5)
    (hdisj : Disjoint D7 Z)
    (hmiss : ((D7 ×ˢ Z).filter fun p => ¬ G.Adj p.1 p.2).card ≤ 1)
    {pair : Fin 2 → V × V} (hlin : IsLinearForestPairs D7 pair)
    (hlink : ∀ r : Fin 2, G.Adj (pair r).1 (pair r).2) :
    cycleGraph 12 ⊑ G := by
  let H : D7 → (Z ⊕ Fin 2) → Prop := fun x c =>
    match c with
    | Sum.inl y => G.Adj x.1 y.1
    | Sum.inr r => x.1 = (pair r).1 ∨ x.1 = (pair r).2
  have hcyc : HasBipCycle H 7 := by
    by_contra hno
    let Fixed : Finset (Z ⊕ Fin 2) := (univ : Finset (Fin 2)).image Sum.inr
    obtain ⟨H', hle, _, hno', hcl⟩ := bip_closure_fixed_cols' (k := 7) (by decide)
      (by rw [Fintype.card_coe, hD7])
      (by rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_fin, hZ])
      Fixed H hno
    have hfull : ∀ (x : D7) (y : Z), H' x (Sum.inl y) := by
      intro x y
      by_contra hnot
      have hmx : (Z.filter fun z => ¬ G.Adj x.1 z).card ≤ 1 :=
        (card_le_of_inj' (fun z => (x.1, z))
          (fun z hz => mem_filter.mpr ⟨mem_product.mpr ⟨x.2, (mem_filter.mp hz).1⟩, (mem_filter.mp hz).2⟩)
          (fun _ _ _ _ h => (Prod.mk.inj h).2)).trans hmiss
      have htx := card_filter_add_neg' Z (G.Adj x.1)
      have hdx4 : 4 ≤ (univ.filter (H' x)).card :=
        (by omega : 4 ≤ (Z.filter (G.Adj x.1)).card).trans (card_le_of_inj'
          (fun z => if hz : z ∈ Z then Sum.inl ⟨z, hz⟩ else Sum.inl y)
          (fun z hz => by
            have hzZ := (mem_filter.mp hz).1
            simp only [hzZ, ↓reduceDIte, mem_filter, mem_univ, true_and]
            exact hle x (Sum.inl ⟨z, hzZ⟩) (mem_filter.mp hz).2)
          (fun z1 hz1 z2 hz2 hEq => by
            have h1 := (mem_filter.mp hz1).1; have h2 := (mem_filter.mp hz2).1
            simp only [h1, h2, ↓reduceDIte, Sum.inl.injEq, Subtype.mk.injEq] at hEq; exact hEq))
      have hmy : (univ.filter fun w : D7 => ¬ H' w (Sum.inl y)).card ≤ 1 :=
        (card_le_of_inj' (s := univ.filter fun w : D7 => ¬ H' w (Sum.inl y)) (fun w : D7 => (w.1, y.1))
          (fun w hw => mem_filter.mpr ⟨mem_product.mpr ⟨w.2, y.2⟩,
            fun hR => (mem_filter.mp hw).2 (hle w (Sum.inl y) hR)⟩)
          (fun _ _ _ _ h => Subtype.ext (Prod.mk.inj h).1)).trans hmiss
      have hty := card_filter_add_neg' (univ : Finset D7) (fun w : D7 => H' w (Sum.inl y))
      rw [card_univ, Fintype.card_coe, hD7] at hty
      have hnotFix : Sum.inl y ∉ Fixed := fun hm => by obtain ⟨r, _, hEq⟩ := mem_image.mp hm; cases hEq
      have := hcl x (Sum.inl y) hnotFix hnot
      omega
    exact hno' (linear_forest_spanning_cycle' (by decide) hD7
      (by rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_fin, hZ])
      hlin Sum.inr Sum.inr_injective
      (fun r h1 h2 => ⟨hle ⟨(pair r).1, h1⟩ (Sum.inr r) (Or.inl rfl),
        hle ⟨(pair r).2, h2⟩ (Sum.inr r) (Or.inr rfl)⟩)
      (fun x c hne => by
        cases c with
        | inl y => exact hfull x y
        | inr r => exact (hne r rfl).elim))
  have hcyc' : HasBipCycle (fun (x : D7) (c : Z ⊕ Fin 2) =>
      match c with
      | Sum.inl y => G.Adj x.1 y.1
      | Sum.inr r => x.1 = (pair r).1 ∨ x.1 = (pair r).2) D7.card := by
    rw [hD7]; exact hcyc
  refine (quartet_dummy_cycle_to_c12 (G := G) (Sel := D7) (U := Z) (j := 2)
    (by omega) hdisj (pair := pair) (fun _ => none)
    (fun r _ => hlink r) (fun _ _ h => by cases h) (fun _ _ _ h => by cases h)
    (by simp [hD7, hZ]) ?_).2
  convert hcyc' using 1
  funext x c; cases c <;> rfl

/-! ### Linear Forest Builders and 8-Vertex Bound (Paper §11.1) -/

/-- Any single non-degenerate pair in `M` forms a `1`-pair linear forest. -/
private lemma isLinearForestPairs_one {α : Type*} [DecidableEq α] {M : Finset α}
    {a b : α} (ha : a ∈ M) (hb : b ∈ M) (hab : a ≠ b) :
    IsLinearForestPairs M (fun _ : Fin 1 => (a, b)) := by
  have hsupp : pairSupp (fun _ : Fin 1 => (a, b)) = {a, b} := by
    ext x; simp [pairSupp]
  refine ⟨by rw [hsupp]; intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption,
    fun _ => hab, 2, fun i => if i.val = 0 then a else b, ?_, ?_,
    fun _ => ⟨0, by decide⟩, fun i j _ => Subsingleton.elim i j, fun _ => ⟨by simp, by simp⟩⟩
  · intro i j hEq; fin_cases i <;> fin_cases j <;> simp at hEq ⊢
    · exact (hab hEq).elim
    · exact (hab hEq.symm).elim
  · rw [hsupp]; ext x; simp only [mem_image, mem_univ, true_and, mem_insert, mem_singleton]
    constructor
    · rintro ⟨i, rfl⟩; fin_cases i <;> simp
    · rintro (rfl | rfl); exact ⟨0, rfl⟩; exact ⟨1, rfl⟩

/-- Any two distinct unordered non-degenerate pairs in `M` form a `2`-pair linear forest. -/
private lemma isLinearForestPairs_two {α : Type*} [DecidableEq α] {M : Finset α}
    {a b c d : α} (ha : a ∈ M) (hb : b ∈ M) (hc : c ∈ M) (hd : d ∈ M)
    (hab : a ≠ b) (hcd : c ≠ d) (hne : ({a, b} : Finset α) ≠ {c, d}) :
    IsLinearForestPairs M (fun r : Fin 2 => if r.val = 0 then (a, b) else (c, d)) := by
  let pair : Fin 2 → α × α := fun r => if r.val = 0 then (a, b) else (c, d)
  have hsupp : pairSupp pair = {a, b, c, d} := by
    ext x; simp only [pairSupp, pair, mem_biUnion, mem_univ, true_and, mem_insert, mem_singleton]
    constructor
    · rintro ⟨r, hr⟩; fin_cases r <;> simp at hr <;> tauto
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨0, by simp⟩
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
      · exact ⟨1, by simp⟩
  have hsub : pairSupp pair ⊆ M := by
    rw [hsupp]; intro x hx; simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have hne_pair : ∀ r : Fin 2, (pair r).1 ≠ (pair r).2 := fun r => by fin_cases r <;> simpa [pair]
  -- Helper for 3-vertex path `x - y - z` covering `{x, y}` and `{y, z}`
  have mk3 : ∀ x y z : α, x ≠ y → x ≠ z → y ≠ z →
      ({a, b, c, d} : Finset α) = {x, y, z} →
      (({x, y} : Finset α) = {a, b} ∧ ({y, z} : Finset α) = {c, d}) →
      IsLinearForestPairs M pair := by
    intro x y z hxy hxz hyz hset ⟨hp0, hp1⟩
    refine ⟨hsub, hne_pair, 3, fun i => if i.val = 0 then x else if i.val = 1 then y else z, ?_, ?_,
      fun r => if r.val = 0 then ⟨0, by decide⟩ else ⟨1, by decide⟩, ?_, ?_⟩
    · intro i j hEq; fin_cases i <;> fin_cases j <;> simp at hEq ⊢
      · exact (hxy hEq).elim
      · exact (hxz hEq).elim
      · exact (hxy hEq.symm).elim
      · exact (hyz hEq).elim
      · exact (hxz hEq.symm).elim
      · exact (hyz hEq.symm).elim
    · rw [hsupp, hset]; ext w; simp only [mem_image, mem_univ, true_and, mem_insert, mem_singleton]
      constructor
      · rintro ⟨i, rfl⟩; fin_cases i <;> simp
      · rintro (rfl | rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
    · intro i j hEq; fin_cases i <;> fin_cases j <;> simp at hEq ⊢
    · intro r; fin_cases r
      · exact ⟨by simp, by simpa [pair] using hp0⟩
      · exact ⟨by simp, by simpa [pair] using hp1⟩
  by_cases hac : a = c
  · subst hac
    have hbd : b ≠ d := fun h => hne (by subst h; rfl)
    exact mk3 b a d hab.symm hbd hcd (by ext x; simp only [mem_insert, mem_singleton]; tauto)
      ⟨by rw [Finset.pair_comm], rfl⟩
  · by_cases had : a = d
    · subst had
      have hbc : b ≠ c := fun h => hne (by subst h; exact Finset.pair_comm _ _)
      exact mk3 b a c hab.symm hbc hcd.symm (by ext x; simp only [mem_insert, mem_singleton]; tauto)
        ⟨by rw [Finset.pair_comm], by rw [Finset.pair_comm]⟩
    · by_cases hbc : b = c
      · subst hbc
        exact mk3 a b d hab had hcd (by ext x; simp only [mem_insert, mem_singleton]; tauto) ⟨rfl, rfl⟩
      · by_cases hbd : b = d
        · subst hbd
          exact mk3 a b c hab hac hcd.symm (by ext x; simp only [mem_insert, mem_singleton]; tauto) ⟨rfl, by rw [Finset.pair_comm]⟩
        · -- All 4 vertices `a, b, c, d` distinct!
          refine ⟨hsub, hne_pair, 4,
            fun i => match i.val with | 0 => a | 1 => b | 2 => c | _ => d, ?_, ?_,
            fun r => if r.val = 0 then ⟨0, by decide⟩ else ⟨2, by decide⟩, ?_, ?_⟩
          · intro i j hEq; fin_cases i <;> fin_cases j <;> simp at hEq ⊢
            · exact (hab hEq).elim
            · exact (hac hEq).elim
            · exact (had hEq).elim
            · exact (hab hEq.symm).elim
            · exact (hbc hEq).elim
            · exact (hbd hEq).elim
            · exact (hac hEq.symm).elim
            · exact (hbc hEq.symm).elim
            · exact (hcd hEq).elim
            · exact (had hEq.symm).elim
            · exact (hbd hEq.symm).elim
            · exact (hcd hEq.symm).elim
          · rw [hsupp]; ext w; simp only [mem_image, mem_univ, true_and, mem_insert, mem_singleton]
            constructor
            · rintro ⟨i, rfl⟩; fin_cases i <;> simp
            · rintro (rfl | rfl | rfl | rfl)
              · exact ⟨0, rfl⟩
              · exact ⟨1, rfl⟩
              · exact ⟨2, rfl⟩
              · exact ⟨3, rfl⟩
          · intro i j hEq; fin_cases i <;> fin_cases j <;> simp at hEq ⊢
          · intro r; fin_cases r
            · exact ⟨by simp, by simp⟩
            · exact ⟨by simp, by simp⟩

/-- Direct builder for a `k`-pair linear forest from an explicit nodup list `ord : List α`
    and injective positions `pos : Fin j → Fin ord.length` matching each pair. -/
private lemma isLinearForestPairs_of_list {α : Type*} [DecidableEq α] {M : Finset α} {j : ℕ}
    {pair : Fin j → α × α}
    (L : List α) (hnd : L.Nodup) (hsubM : ∀ x ∈ L, x ∈ M)
    (hsupp_sub : pairSupp pair ⊆ L.toFinset)
    (hL_sub : L.toFinset ⊆ pairSupp pair)
    (pos : Fin j → Fin L.length) (hpos_inj : Function.Injective pos)
    (hpos_ok : ∀ r : Fin j, ∃ h : (pos r).val + 1 < L.length,
      ({L[(pos r).val], L[(pos r).val + 1]} : Finset α) = {(pair r).1, (pair r).2}) :
    IsLinearForestPairs M pair := by
  have hImg : (univ.image fun i : Fin L.length => L[i.val]) = pairSupp pair := by
    have h1 : (univ.image fun i : Fin L.length => L[i.val]) = L.toFinset := by
      ext x; simp only [mem_image, mem_univ, true_and, List.mem_toFinset]
      constructor
      · rintro ⟨i, rfl⟩; exact List.getElem_mem _
      · intro hx; obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx; exact ⟨⟨k, hk⟩, rfl⟩
    rw [h1]; exact Subset.antisymm hL_sub hsupp_sub
  refine ⟨fun x hx => hsubM x (List.mem_toFinset.mp (hsupp_sub hx)), fun r hEq => ?_,
    L.length, fun i => L[i.val], fun i j h => Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp h),
    hImg, pos, hpos_inj, hpos_ok⟩
  obtain ⟨hlt, hpair⟩ := hpos_ok r
  have hc1 : ({L[(pos r).val], L[(pos r).val + 1]} : Finset α).card = 2 :=
    card_pair fun h => by
      have := (List.Nodup.getElem_inj_iff hnd).mp h; omega
  rw [hpair, hEq, pair_eq_singleton, card_singleton] at hc1
  omega

/-- Helper: 3-edge path `a - b - c - d` (4 distinct vertices in `M`) is a `3`-pair linear forest. -/
private lemma isLinearForestPairs_P4 {α : Type*} [DecidableEq α] {M : Finset α}
    {a b c d : α} (ha : a ∈ M) (hb : b ∈ M) (hc : c ∈ M) (hd : d ∈ M)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    IsLinearForestPairs M (fun r : Fin 3 =>
      match r.val with | 0 => (a, b) | 1 => (b, c) | _ => (c, d)) := by
  refine isLinearForestPairs_of_list [a, b, c, d]
    (by simp [hab, hac, had, hbc, hbd, hcd])
    (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> assumption)
    (by intro x hx; obtain ⟨r, _, hr⟩ := mem_biUnion.mp hx; fin_cases r <;> simp at hr ⊢ <;> tauto)
    (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl
        · exact mem_biUnion.mpr ⟨0, mem_univ _, by simp⟩
        · exact mem_biUnion.mpr ⟨0, mem_univ _, by simp⟩
        · exact mem_biUnion.mpr ⟨1, mem_univ _, by simp⟩
        · exact mem_biUnion.mpr ⟨2, mem_univ _, by simp⟩)
    (fun r => ⟨r.val, by have := r.isLt; simp; omega⟩)
    (fun i j h => Fin.ext (by have hv := congrArg Fin.val h; exact hv))
    (fun r => by fin_cases r <;> exact ⟨by simp, by simp⟩)

/-- Helper: 2-edge path `a - b - c` plus disjoint edge `d - e` (5 distinct vertices in `M`) is a `3`-pair linear forest. -/
private lemma isLinearForestPairs_P3_P2 {α : Type*} [DecidableEq α] {M : Finset α}
    {a b c d e : α} (ha : a ∈ M) (hb : b ∈ M) (hc : c ∈ M) (hd : d ∈ M) (he : e ∈ M)
    (hnd : ([a, b, c, d, e] : List α).Nodup) :
    IsLinearForestPairs M (fun r : Fin 3 =>
      match r.val with | 0 => (a, b) | 1 => (b, c) | _ => (d, e)) := by
  refine isLinearForestPairs_of_list [a, b, c, d, e] hnd
    (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption)
    (by intro x hx; obtain ⟨r, _, hr⟩ := mem_biUnion.mp hx; fin_cases r <;> simp at hr ⊢ <;> tauto)
    (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl
        · exact mem_biUnion.mpr ⟨0, mem_univ _, by simp⟩
        · exact mem_biUnion.mpr ⟨0, mem_univ _, by simp⟩
        · exact mem_biUnion.mpr ⟨1, mem_univ _, by simp⟩
        · exact mem_biUnion.mpr ⟨2, mem_univ _, by simp⟩
        · exact mem_biUnion.mpr ⟨2, mem_univ _, by simp⟩)
    (fun r => match r.val with | 0 => ⟨0, by simp⟩ | 1 => ⟨1, by simp⟩ | _ => ⟨3, by simp⟩)
    (fun i j h => by fin_cases i <;> fin_cases j <;> simp at h ⊢)
    (fun r => by fin_cases r <;> exact ⟨by simp, by simp⟩)

/-- Helper: 3 disjoint edges `a - b`, `c - d`, `e - f` (6 distinct vertices in `M`) form a `3`-pair linear forest. -/
private lemma isLinearForestPairs_3P2 {α : Type*} [DecidableEq α] {M : Finset α}
    {a b c d e f : α} (ha : a ∈ M) (hb : b ∈ M) (hc : c ∈ M) (hd : d ∈ M) (he : e ∈ M) (hf : f ∈ M)
    (hnd : ([a, b, c, d, e, f] : List α).Nodup) :
    IsLinearForestPairs M (fun r : Fin 3 =>
      match r.val with | 0 => (a, b) | 1 => (c, d) | _ => (e, f)) := by
  refine isLinearForestPairs_of_list [a, b, c, d, e, f] hnd
    (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
    (by intro x hx; obtain ⟨r, _, hr⟩ := mem_biUnion.mp hx; fin_cases r <;> simp at hr ⊢ <;> tauto)
    (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
        · exact mem_biUnion.mpr ⟨0, mem_univ _, by simp⟩
        · exact mem_biUnion.mpr ⟨0, mem_univ _, by simp⟩
        · exact mem_biUnion.mpr ⟨1, mem_univ _, by simp⟩
        · exact mem_biUnion.mpr ⟨1, mem_univ _, by simp⟩
        · exact mem_biUnion.mpr ⟨2, mem_univ _, by simp⟩
        · exact mem_biUnion.mpr ⟨2, mem_univ _, by simp⟩)
    (fun r => match r.val with | 0 => ⟨0, by simp⟩ | 1 => ⟨2, by simp⟩ | _ => ⟨4, by simp⟩)
    (fun i j h => by fin_cases i <;> fin_cases j <;> simp at h ⊢)
    (fun r => by fin_cases r <;> exact ⟨by simp, by simp⟩)

/-- Permuting/swapping endpoints of a `Fin j → α × α` linear forest preserves `IsLinearForestPairs`. -/
private lemma isLinearForestPairs_equiv_sets {α : Type*} [DecidableEq α] {M : Finset α} {j : ℕ}
    {p1 p2 : Fin j → α × α} (h : IsLinearForestPairs M p1)
    (heq : ∀ r : Fin j, ({(p1 r).1, (p1 r).2} : Finset α) = {(p2 r).1, (p2 r).2}) :
    IsLinearForestPairs M p2 := by
  have hsupp : pairSupp p1 = pairSupp p2 := by
    ext x; simp only [pairSupp, mem_biUnion, mem_univ, true_and]
    exact ⟨fun ⟨r, hr⟩ => ⟨r, heq r ▸ hr⟩, fun ⟨r, hr⟩ => ⟨r, (heq r).symm ▸ hr⟩⟩
  obtain ⟨hsub, hne, v, ord, hord, himg, pos, hpos, hok⟩ := h
  refine ⟨hsupp ▸ hsub, fun r hEq => ?_, v, ord, hord, hsupp ▸ himg, pos, hpos, fun r => ?_⟩
  · have hc := card_pair (hne r)
    rw [heq r, hEq, pair_eq_singleton, card_singleton] at hc; omega
  · obtain ⟨hlt, hset⟩ := hok r
    exact ⟨hlt, hset.trans (heq r)⟩

/-- Helper: permuting a `Fin 3` family preserves `IsLinearForestPairs`. -/
private lemma isLinearForestPairs_reindex {α : Type*} [DecidableEq α] {M : Finset α} {j : ℕ}
    {p : Fin j → α × α} (σ : Equiv.Perm (Fin j)) (h : IsLinearForestPairs M p) :
    IsLinearForestPairs M (p ∘ σ) := by
  have hsupp : pairSupp (p ∘ σ) = pairSupp p := by
    ext x; simp only [pairSupp, Function.comp, mem_biUnion, mem_univ, true_and]
    exact ⟨fun ⟨r, hr⟩ => ⟨σ r, hr⟩, fun ⟨r, hr⟩ => ⟨σ.symm r, by simpa using hr⟩⟩
  obtain ⟨hsub, hne, v, ord, hord, himg, pos, hpos, hok⟩ := h
  exact ⟨hsupp.symm ▸ hsub, fun r => hne (σ r), v, ord, hord, hsupp.symm ▸ himg,
    pos ∘ σ, hpos.comp σ.injective, fun r => hok (σ r)⟩

/-- Any 3 distinct unordered edges `(e0, e1, e2)` in `M` whose first two are DISJOINT (`e0 ∩ e1 = ∅`)
    and none equals another ALWAYS form a `3`-pair linear forest! -/
private lemma isLinearForestPairs_of_two_disj_and_pair {α : Type*} [DecidableEq α] {M : Finset α}
    {u1 v1 u2 v2 a b : α}
    (hu1 : u1 ∈ M) (hv1 : v1 ∈ M) (hu2 : u2 ∈ M) (hv2 : v2 ∈ M) (ha : a ∈ M) (hb : b ∈ M)
    (h1 : u1 ≠ v1) (h2 : u2 ≠ v2) (hab : a ≠ b)
    (hdisj : Disjoint ({u1, v1} : Finset α) {u2, v2})
    (hne1 : ({a, b} : Finset α) ≠ {u1, v1})
    (hne2 : ({a, b} : Finset α) ≠ {u2, v2}) :
    IsLinearForestPairs M (fun r : Fin 3 =>
      match r.val with | 0 => (u1, v1) | 1 => (u2, v2) | _ => (a, b)) := by
  have h12 : u1 ≠ u2 ∧ u1 ≠ v2 ∧ v1 ≠ u2 ∧ v1 ≠ v2 := by
    refine ⟨fun h => Finset.disjoint_left.mp hdisj (mem_insert_self u1 {v1}) (by rw [h]; exact mem_insert_self u2 {v2}),
      fun h => Finset.disjoint_left.mp hdisj (mem_insert_self u1 {v1}) (by rw [h]; exact mem_insert_of_mem (mem_singleton_self v2)),
      fun h => Finset.disjoint_left.mp hdisj (mem_insert_of_mem (mem_singleton_self v1)) (by rw [h]; exact mem_insert_self u2 {v2}),
      fun h => Finset.disjoint_left.mp hdisj (mem_insert_of_mem (mem_singleton_self v1)) (by rw [h]; exact mem_insert_of_mem (mem_singleton_self v2))⟩
  let sw12 : Equiv.Perm (Fin 3) :=
    ⟨fun i => match i.val with | 0 => 0 | 1 => 2 | _ => 1,
     fun i => match i.val with | 0 => 0 | 1 => 2 | _ => 1,
     fun i => by fin_cases i <;> rfl, fun i => by fin_cases i <;> rfl⟩
  -- Helper: given a permutation of `{u1, v1}` and `{u2, v2}` and `{a, b}` forming a `P4`, `P3+P2`, or `3P2`
  by_cases ha1 : a ∈ ({u1, v1} : Finset α)
  · -- `a ∈ {u1, v1}`, so `b ∉ {u1, v1}` (else `{a, b} = {u1, v1}`)
    have hb1 : b ∉ ({u1, v1} : Finset α) := by
      intro hm; apply hne1; ext x; simp only [mem_insert, mem_singleton] at ha1 hm ⊢
      rcases ha1 with rfl | rfl <;> rcases hm with rfl | rfl <;> tauto
    -- Let `w1` be the other vertex of `{u1, v1}` besides `a`
    have hw1 : ∃ w1 ∈ M, w1 ≠ a ∧ ({w1, a} : Finset α) = {u1, v1} ∧ w1 ≠ u2 ∧ w1 ≠ v2 := by
      simp only [mem_insert, mem_singleton] at ha1
      rcases ha1 with rfl | rfl
      · exact ⟨v1, hv1, h1.symm, Finset.pair_comm _ _, h12.2.2.1, h12.2.2.2⟩
      · exact ⟨u1, hu1, h1, rfl, h12.1, h12.2.1⟩
    obtain ⟨w1, hw1M, hw1a, hw1set, hw1u2, hw1v2⟩ := hw1
    have hw1b : w1 ≠ b := fun h => hb1 (h ▸ hw1set ▸ mem_insert_self _ _)
    have hau2 : a ≠ u2 := fun h => Finset.disjoint_left.mp hdisj ha1 (h ▸ by simp)
    have hav2 : a ≠ v2 := fun h => Finset.disjoint_left.mp hdisj ha1 (h ▸ by simp)
    by_cases hb2 : b ∈ ({u2, v2} : Finset α)
    · -- `w1 - a - b - w2` is a `P4`!
      have hw2 : ∃ w2 ∈ M, w2 ≠ b ∧ ({b, w2} : Finset α) = {u2, v2} ∧ w2 ≠ w1 ∧ w2 ≠ a := by
        simp only [mem_insert, mem_singleton] at hb2
        rcases hb2 with rfl | rfl
        · exact ⟨v2, hv2, h2.symm, rfl, hw1v2.symm, hav2.symm⟩
        · exact ⟨u2, hu2, h2, Finset.pair_comm _ _, hw1u2.symm, hau2.symm⟩
      obtain ⟨w2, hw2M, hw2b, hw2set, hw2w1, hw2a⟩ := hw2
      have hP4 := isLinearForestPairs_P4 hw1M ha hb hw2M hw1a hw1b hw2w1.symm hab hw2a.symm hw2b.symm
      exact isLinearForestPairs_equiv_sets (isLinearForestPairs_reindex sw12 hP4)
        (fun r => by fin_cases r <;> simp [sw12, hw1set, hw2set])
    · -- `b ∉ {u1, v1, u2, v2}`: `w1 - a - b` plus `u2 - v2` is `P3 + P2`!
      have hbu2 : b ≠ u2 := fun h => hb2 (h ▸ by simp)
      have hbv2 : b ≠ v2 := fun h => hb2 (h ▸ by simp)
      have hP := isLinearForestPairs_P3_P2 hw1M ha hb hu2 hv2
        (by simp [hw1a, hw1b, hw1u2, hw1v2, hab, hau2, hav2, hbu2, hbv2, h2])
      exact isLinearForestPairs_equiv_sets (isLinearForestPairs_reindex sw12 hP)
        (fun r => by fin_cases r <;> simp [sw12, hw1set])
  · by_cases hb1 : b ∈ ({u1, v1} : Finset α)
    · -- Symmetric: swap `a, b`!
      have hw1 : ∃ w1 ∈ M, w1 ≠ b ∧ ({w1, b} : Finset α) = {u1, v1} ∧ w1 ≠ u2 ∧ w1 ≠ v2 := by
        simp only [mem_insert, mem_singleton] at hb1
        rcases hb1 with rfl | rfl
        · exact ⟨v1, hv1, h1.symm, Finset.pair_comm _ _, h12.2.2.1, h12.2.2.2⟩
        · exact ⟨u1, hu1, h1, rfl, h12.1, h12.2.1⟩
      obtain ⟨w1, hw1M, hw1b, hw1set, hw1u2, hw1v2⟩ := hw1
      have hw1a : w1 ≠ a := fun h => ha1 (h ▸ hw1set ▸ mem_insert_self _ _)
      have hbu2 : b ≠ u2 := fun h => Finset.disjoint_left.mp hdisj hb1 (h ▸ by simp)
      have hbv2 : b ≠ v2 := fun h => Finset.disjoint_left.mp hdisj hb1 (h ▸ by simp)
      by_cases ha2 : a ∈ ({u2, v2} : Finset α)
      · have hw2 : ∃ w2 ∈ M, w2 ≠ a ∧ ({a, w2} : Finset α) = {u2, v2} ∧ w2 ≠ w1 ∧ w2 ≠ b := by
          simp only [mem_insert, mem_singleton] at ha2
          rcases ha2 with rfl | rfl
          · exact ⟨v2, hv2, h2.symm, rfl, hw1v2.symm, hbv2.symm⟩
          · exact ⟨u2, hu2, h2, Finset.pair_comm _ _, hw1u2.symm, hbu2.symm⟩
        obtain ⟨w2, hw2M, hw2a, hw2set, hw2w1, hw2b⟩ := hw2
        have hP4 := isLinearForestPairs_P4 hw1M hb ha hw2M hw1b hw1a hw2w1.symm hab.symm hw2b.symm hw2a.symm
        exact isLinearForestPairs_equiv_sets (isLinearForestPairs_reindex sw12 hP4)
          (fun r => by fin_cases r <;> simp [sw12, hw1set, hw2set, Finset.pair_comm])
      · have hau2 : a ≠ u2 := fun h => ha2 (h ▸ by simp)
        have hav2 : a ≠ v2 := fun h => ha2 (h ▸ by simp)
        have hP := isLinearForestPairs_P3_P2 hw1M hb ha hu2 hv2
          (by simp [hw1b, hw1a, hw1u2, hw1v2, hab.symm, hbu2, hbv2, hau2, hav2, h2])
        exact isLinearForestPairs_equiv_sets (isLinearForestPairs_reindex sw12 hP)
          (fun r => by fin_cases r <;> simp [sw12, hw1set, Finset.pair_comm])
    · -- Neither `a` nor `b` is in `{u1, v1}`!
      have hau1 : a ≠ u1 := fun h => ha1 (h ▸ by simp)
      have hav1 : a ≠ v1 := fun h => ha1 (h ▸ by simp)
      have hbu1 : b ≠ u1 := fun h => hb1 (h ▸ by simp)
      have hbv1 : b ≠ v1 := fun h => hb1 (h ▸ by simp)
      by_cases ha2 : a ∈ ({u2, v2} : Finset α)
      · have hb2 : b ∉ ({u2, v2} : Finset α) := by
          intro hm; apply hne2; ext x; simp only [mem_insert, mem_singleton] at ha2 hm ⊢
          rcases ha2 with rfl | rfl <;> rcases hm with rfl | rfl <;> tauto
        have hw2 : ∃ w2 ∈ M, w2 ≠ a ∧ ({w2, a} : Finset α) = {u2, v2} ∧ w2 ≠ u1 ∧ w2 ≠ v1 := by
          simp only [mem_insert, mem_singleton] at ha2
          rcases ha2 with rfl | rfl
          · exact ⟨v2, hv2, h2.symm, Finset.pair_comm _ _, h12.2.1.symm, h12.2.2.2.symm⟩
          · exact ⟨u2, hu2, h2, rfl, h12.1.symm, h12.2.2.1.symm⟩
        obtain ⟨w2, hw2M, hw2a, hw2set, hw2u1, hw2v1⟩ := hw2
        have hw2b : w2 ≠ b := fun h => hb2 (h ▸ hw2set ▸ mem_insert_self _ _)
        have hP := isLinearForestPairs_P3_P2 hw2M ha hb hu1 hv1
          (by simp [hw2a, hw2b, hw2u1, hw2v1, hab, hau1, hav1, hbu1, hbv1, h1])
        let σ : Equiv.Perm (Fin 3) := (Equiv.swap 0 2).trans (Equiv.swap 1 2)
        -- `σ`: `0 -> 2`, `1 -> 0`, `2 -> 1`? Check:
        -- Actually define explicitly via `Equiv.swap`:
        -- `P` has `0: (w2, a) = (u2, v2)`, `1: (a, b)`, `2: (u1, v1)`.
        -- We want `0: (u1, v1)`, `1: (u2, v2)`, `2: (a, b)` -> map `0 -> 2, 1 -> 0, 2 -> 1`!
        let τ : Equiv.Perm (Fin 3) :=
          ⟨fun i => match i.val with | 0 => 2 | 1 => 0 | _ => 1,
           fun i => match i.val with | 0 => 1 | 1 => 2 | _ => 0,
           fun i => by fin_cases i <;> rfl, fun i => by fin_cases i <;> rfl⟩
        exact isLinearForestPairs_equiv_sets (isLinearForestPairs_reindex τ hP)
          (fun r => by fin_cases r <;> simp [τ, hw2set])
      · by_cases hb2 : b ∈ ({u2, v2} : Finset α)
        · have hw2 : ∃ w2 ∈ M, w2 ≠ b ∧ ({w2, b} : Finset α) = {u2, v2} ∧ w2 ≠ u1 ∧ w2 ≠ v1 := by
            simp only [mem_insert, mem_singleton] at hb2
            rcases hb2 with rfl | rfl
            · exact ⟨v2, hv2, h2.symm, Finset.pair_comm _ _, h12.2.1.symm, h12.2.2.2.symm⟩
            · exact ⟨u2, hu2, h2, rfl, h12.1.symm, h12.2.2.1.symm⟩
          obtain ⟨w2, hw2M, hw2b, hw2set, hw2u1, hw2v1⟩ := hw2
          have hw2a : w2 ≠ a := fun h => ha2 (h ▸ hw2set ▸ mem_insert_self _ _)
          have hP := isLinearForestPairs_P3_P2 hw2M hb ha hu1 hv1
            (by simp [hw2b, hw2a, hw2u1, hw2v1, hab.symm, hbu1, hbv1, hau1, hav1, h1])
          let τ : Equiv.Perm (Fin 3) :=
            ⟨fun i => match i.val with | 0 => 2 | 1 => 0 | _ => 1,
             fun i => match i.val with | 0 => 1 | 1 => 2 | _ => 0,
             fun i => by fin_cases i <;> rfl, fun i => by fin_cases i <;> rfl⟩
          exact isLinearForestPairs_equiv_sets (isLinearForestPairs_reindex τ hP)
            (fun r => by fin_cases r <;> simp [τ, hw2set, Finset.pair_comm])
        · -- All 6 vertices distinct: `3P2`!
          have hau2 : a ≠ u2 := fun h => ha2 (h ▸ by simp)
          have hav2 : a ≠ v2 := fun h => ha2 (h ▸ by simp)
          have hbu2 : b ≠ u2 := fun h => hb2 (h ▸ by simp)
          have hbv2 : b ≠ v2 := fun h => hb2 (h ▸ by simp)
          exact isLinearForestPairs_3P2 hu1 hv1 hu2 hv2 ha hb
            (by simp [h1, h12.1, h12.2.1, hau1.symm, hbu1.symm, h12.2.2.1, h12.2.2.2,
              hav1.symm, hbv1.symm, h2, hau2.symm, hbu2.symm, hav2.symm, hbv2.symm, hab])

/-- Extending two distinct edges `e1, e2` of `G` in `D` by a pair from `N ⊆ D` (`|N| >= 3`):
    either some distinct `u, v ∈ N` extends `(e1, e2)` to a `3`-pair linear forest in `D`,
    OR `N.card = 3` and both edges lie inside `N`. -/
private lemma extend_two_edges_by_pair {V : Type*} [DecidableEq V] {D N : Finset V}
    (hND : N ⊆ D) (hN3 : 3 ≤ N.card)
    {u1 v1 u2 v2 : V} (hu1 : u1 ∈ D) (hv1 : v1 ∈ D) (hu2 : u2 ∈ D) (hv2 : v2 ∈ D)
    (h1 : u1 ≠ v1) (h2 : u2 ≠ v2) (hne : ({u1, v1} : Finset V) ≠ {u2, v2}) :
    (∃ a ∈ N, ∃ b ∈ N, a ≠ b ∧
      IsLinearForestPairs D (fun r : Fin 3 =>
        match r.val with | 0 => (u1, v1) | 1 => (u2, v2) | _ => (a, b))) ∨
    (N.card = 3 ∧ u1 ∈ N ∧ v1 ∈ N ∧ u2 ∈ N ∧ v2 ∈ N) := by
  by_cases hdisj : Disjoint ({u1, v1} : Finset V) {u2, v2}
  · -- Disjoint edges: pick 3 distinct vertices `x, y, z ∈ N`; at least one pair differs from `{u1, v1}` and `{u2, v2}`!
    obtain ⟨S3, hS3N, hS3c⟩ := exists_subset_card_eq hN3
    obtain ⟨x, y, z, hxy, hxz, hyz, hS3eq⟩ := Finset.card_eq_three.mp hS3c
    have hxN : x ∈ N := hS3N (hS3eq ▸ by simp)
    have hyN : y ∈ N := hS3N (hS3eq ▸ by simp)
    have hzN : z ∈ N := hS3N (hS3eq ▸ by simp)
    -- Among `{x, y}, {x, z}, {y, z}` (3 distinct pairs), at most 2 can equal `{u1, v1}` or `{u2, v2}`!
    have hex : ∃ a ∈ ({x, y, z} : Finset V), ∃ b ∈ ({x, y, z} : Finset V), a ≠ b ∧
        ({a, b} : Finset V) ≠ {u1, v1} ∧ ({a, b} : Finset V) ≠ {u2, v2} := by
      by_cases c1 : ({x, y} : Finset V) ≠ {u1, v1} ∧ ({x, y} : Finset V) ≠ {u2, v2}
      · exact ⟨x, by simp, y, by simp, hxy, c1.1, c1.2⟩
      by_cases c2 : ({x, z} : Finset V) ≠ {u1, v1} ∧ ({x, z} : Finset V) ≠ {u2, v2}
      · exact ⟨x, by simp, z, by simp, hxz, c2.1, c2.2⟩
      by_cases c3 : ({y, z} : Finset V) ≠ {u1, v1} ∧ ({y, z} : Finset V) ≠ {u2, v2}
      · exact ⟨y, by simp, z, by simp, hyz, c3.1, c3.2⟩
      exfalso
      -- Any two of `{x,y}, {x,z}, {y,z}` are distinct, yet each must be `{u1,v1}` or `{u2,v2}`, impossible since `{u1,v1} ∩ {u2,v2} = ∅`!
      have hxy_xz : ({x, y} : Finset V) ≠ {x, z} := fun h => by
        have hm : y ∈ ({x, z} : Finset V) := h ▸ by simp
        simp only [mem_insert, mem_singleton] at hm; rcases hm with rfl | rfl <;> contradiction
      have hxy_yz : ({x, y} : Finset V) ≠ {y, z} := fun h => by
        have hm : x ∈ ({y, z} : Finset V) := h ▸ by simp
        simp only [mem_insert, mem_singleton] at hm; rcases hm with rfl | rfl <;> contradiction
      have hxz_yz : ({x, z} : Finset V) ≠ {y, z} := fun h => by
        have hm : x ∈ ({y, z} : Finset V) := h ▸ by simp
        simp only [mem_insert, mem_singleton] at hm; rcases hm with rfl | rfl <;> contradiction
      push Not at c1 c2 c3
      by_cases h11 : ({x, y} : Finset V) = {u1, v1}
      · have h22 : ({x, z} : Finset V) = {u2, v2} := c2 (fun h => hxy_xz (h11.trans h.symm))
        exact Finset.disjoint_left.mp hdisj (h11 ▸ by simp : x ∈ {u1, v1}) (h22 ▸ by simp : x ∈ {u2, v2})
      · have h12 : ({x, y} : Finset V) = {u2, v2} := c1 h11
        have h21 : ({x, z} : Finset V) = {u1, v1} := by
          by_contra h; exact hxy_xz (h12.trans (c2 h).symm)
        exact Finset.disjoint_left.mp hdisj (h21 ▸ by simp : x ∈ {u1, v1}) (h12 ▸ by simp : x ∈ {u2, v2})
    obtain ⟨a, ha3, b, hb3, hab, hne1, hne2⟩ := hex
    have haN : a ∈ N := hS3N (hS3eq ▸ ha3)
    have hbN : b ∈ N := hS3N (hS3eq ▸ hb3)
    exact Or.inl ⟨a, haN, b, hbN, hab,
      isLinearForestPairs_of_two_disj_and_pair hu1 hv1 hu2 hv2 (hND haN) (hND hbN) h1 h2 hab hdisj hne1 hne2⟩
  · -- Intersecting distinct edges form a `2`-edge path `x - w - y`!
    rw [Finset.not_disjoint_iff] at hdisj
    obtain ⟨w, hw1, hw2⟩ := hdisj
    have hpath : ∃ x y : V, x ∈ D ∧ w ∈ D ∧ y ∈ D ∧ x ≠ w ∧ x ≠ y ∧ w ≠ y ∧
        ({x, w} : Finset V) = {u1, v1} ∧ ({w, y} : Finset V) = {u2, v2} := by
      simp only [mem_insert, mem_singleton] at hw1 hw2
      rcases hw1 with rfl | rfl <;> rcases hw2 with h | h
      · subst h; exact ⟨v1, v2, hv1, hu1, hv2, h1.symm, fun e => hne (by subst e; rfl), h2, Finset.pair_comm _ _, rfl⟩
      · subst h; exact ⟨v1, u2, hv1, hu1, hu2, h1.symm, fun e => hne (by subst e; exact Finset.pair_comm _ _), h2.symm, Finset.pair_comm _ _, Finset.pair_comm _ _⟩
      · subst h; exact ⟨u1, v2, hu1, hv1, hv2, h1, fun e => hne (by subst e; exact Finset.pair_comm _ _), h2, rfl, rfl⟩
      · subst h; exact ⟨u1, u2, hu1, hv1, hu2, h1, fun e => hne (by subst e; rfl), h2.symm, rfl, Finset.pair_comm _ _⟩
    obtain ⟨x, y, hxD, hwD, hyD, hxw, hxy, hwy, hs1, hs2⟩ := hpath
    by_cases hsub : N ⊆ ({x, w, y} : Finset V)
    · right
      have hcard3 : ({x, w, y} : Finset V).card = 3 := by
        rw [card_insert_of_notMem (by simp [hxw, hxy]), card_pair hwy]
      have hEq : N = {x, w, y} := Finset.eq_of_subset_of_card_le hsub (by omega)
      have hmem1 : ∀ t ∈ ({u1, v1} : Finset V), t ∈ N := fun t ht => by
        rw [← hs1] at ht; rw [hEq]; simp at ht ⊢; tauto
      have hmem2 : ∀ t ∈ ({u2, v2} : Finset V), t ∈ N := fun t ht => by
        rw [← hs2] at ht; rw [hEq]; simp at ht ⊢; tauto
      exact ⟨by rw [hEq, hcard3], hmem1 u1 (by simp), hmem1 v1 (by simp), hmem2 u2 (by simp), hmem2 v2 (by simp)⟩
    · -- Some `a ∈ N \ {x, w, y}` exists! Since `|N \ {w}| >= 2`, pick `b ∈ (N.erase w).erase a`!
      left
      rw [Finset.not_subset] at hsub
      obtain ⟨a, haN, ha3⟩ := hsub
      simp only [mem_insert, mem_singleton, not_or] at ha3
      obtain ⟨hax, haw, hay⟩ := ha3
      have hcard_er : 0 < ((N.erase w).erase a).card := by
        have h1' : N.card - 1 ≤ (N.erase w).card := Finset.pred_card_le_card_erase
        have ha_in : a ∈ N.erase w := mem_erase.mpr ⟨haw, haN⟩
        rw [card_erase_of_mem ha_in]; omega
      obtain ⟨b, hb_mem⟩ := Finset.card_pos.mp hcard_er
      have hba : b ≠ a := (mem_erase.mp hb_mem).1
      have hbw : b ≠ w := (mem_erase.mp (mem_erase.mp hb_mem).2).1
      have hbN : b ∈ N := (mem_erase.mp (mem_erase.mp hb_mem).2).2
      refine ⟨a, haN, b, hbN, hba.symm, ?_⟩
      by_cases hbx : b = x
      · subst hbx -- `a - b - w - y` is `P4`!
        have hP4 := isLinearForestPairs_P4 (hND haN) hxD hwD hyD hax haw hay hxw hxy hwy
        let τ : Equiv.Perm (Fin 3) :=
          ⟨fun i => match i.val with | 0 => 1 | 1 => 2 | _ => 0,
           fun i => match i.val with | 0 => 2 | 1 => 0 | _ => 1,
           fun i => by fin_cases i <;> rfl, fun i => by fin_cases i <;> rfl⟩
        exact isLinearForestPairs_equiv_sets (isLinearForestPairs_reindex τ hP4)
          (fun r => by fin_cases r <;> simp [τ, hs1, hs2])
      · by_cases hby : b = y
        · subst hby -- `x - w - b - a` is `P4`!
          have hP4 := isLinearForestPairs_P4 hxD hwD hyD (hND haN) hxw hxy (Ne.symm hax) hwy (Ne.symm haw) (Ne.symm hay)
          exact isLinearForestPairs_equiv_sets hP4
            (fun r => by fin_cases r <;> simp [hs1, hs2, Finset.pair_comm])
        · -- `x - w - y` + `a - b` is `P3 + P2`!
          have hP := isLinearForestPairs_P3_P2 hxD hwD hyD (hND haN) (hND hbN)
            (by simp [hxw, hxy, Ne.symm hax, Ne.symm hbx, hwy, Ne.symm haw, hbw.symm, Ne.symm hay, Ne.symm hby, hba.symm])
          exact isLinearForestPairs_equiv_sets hP
            (fun r => by fin_cases r <;> simp [hs1, hs2])

/-- Pair-deletion lemma (Paper §11.2 line 3718, reused in §11.3 lines 3796 & 3798):
    If no two distinct edges of `G` in `D` form a `3`-pair linear forest with `(a, b)` (`a, b ∈ D, a ≠ b`),
    then deleting one of `a` or `b` leaves at most `1` edge of `G`. -/
private lemma delete_one_of_pair_leaves_le_one {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {D : Finset V} {a b : V}
    (ha : a ∈ D) (hb : b ∈ D) (hab : a ≠ b)
    (hno : ∀ u1 v1 u2 v2 : V, u1 ∈ D → v1 ∈ D → u2 ∈ D → v2 ∈ D →
      G.Adj u1 v1 → G.Adj u2 v2 → ({u1, v1} : Finset V) ≠ {u2, v2} →
      ¬ IsLinearForestPairs D (fun r : Fin 3 =>
        match r.val with | 0 => (u1, v1) | 1 => (u2, v2) | _ => (a, b))) :
    edgeCountIn G (D.erase a) ≤ 1 ∨ edgeCountIn G (D.erase b) ≤ 1 := by
  -- Helper: extracting 2 distinct edges from `edgeCountIn G S ≥ 2`
  have two_edges : ∀ S : Finset V, 2 ≤ edgeCountIn G S →
      ∃ u1 v1 u2 v2 : V, u1 ∈ S ∧ v1 ∈ S ∧ u2 ∈ S ∧ v2 ∈ S ∧
        G.Adj u1 v1 ∧ G.Adj u2 v2 ∧ ({u1, v1} : Finset V) ≠ {u2, v2} := by
    intro S hge2
    have h4 : 4 ≤ orderedEdgesIn G S := by have := two_mul_edgeCountIn G S; omega
    obtain ⟨p1, hp1⟩ := Finset.card_pos.mp (by omega : 0 < orderedEdgesIn G S)
    have hp1_1 : p1.1 ∈ S := (mem_product.mp (mem_filter.mp hp1).1).1
    have hp1_2 : p1.2 ∈ S := (mem_product.mp (mem_filter.mp hp1).1).2
    have hadj1 : G.Adj p1.1 p1.2 := (mem_filter.mp hp1).2
    have hrem : 0 < (((S ×ˢ S).filter fun p => G.Adj p.1 p.2) \ {(p1.1, p1.2), (p1.2, p1.1)}).card := by
      have hle2 : ({(p1.1, p1.2), (p1.2, p1.1)} : Finset (V × V)).card ≤ 2 := by
        have := card_insert_le (p1.1, p1.2) {(p1.2, p1.1)}; simp at this; omega
      have hs := Finset.le_card_sdiff {(p1.1, p1.2), (p1.2, p1.1)} ((S ×ˢ S).filter fun p => G.Adj p.1 p.2)
      change 4 ≤ ((S ×ˢ S).filter fun p => G.Adj p.1 p.2).card at h4
      omega
    obtain ⟨p2, hp2⟩ := Finset.card_pos.mp hrem
    obtain ⟨hp2f, hp2not⟩ := mem_sdiff.mp hp2
    have hp2_1 : p2.1 ∈ S := (mem_product.mp (mem_filter.mp hp2f).1).1
    have hp2_2 : p2.2 ∈ S := (mem_product.mp (mem_filter.mp hp2f).1).2
    have hadj2 : G.Adj p2.1 p2.2 := (mem_filter.mp hp2f).2
    refine ⟨p1.1, p1.2, p2.1, p2.2, hp1_1, hp1_2, hp2_1, hp2_2, hadj1, hadj2, fun hEq => ?_⟩
    have hm1 : p2.1 ∈ ({p1.1, p1.2} : Finset V) := hEq ▸ by simp
    have hm2 : p2.2 ∈ ({p1.1, p1.2} : Finset V) := hEq ▸ by simp
    simp only [mem_insert, mem_singleton] at hm1 hm2
    rcases hm1 with h1 | h1 <;> rcases hm2 with h2 | h2
    · exact hadj2.ne (h1.trans h2.symm)
    · exact hp2not (by rw [show p2 = (p1.1, p1.2) from Prod.ext h1 h2]; exact mem_insert_self _ _)
    · exact hp2not (by rw [show p2 = (p1.2, p1.1) from Prod.ext h1 h2]; exact mem_insert_of_mem (mem_singleton_self _))
    · exact hadj2.ne (h1.trans h2.symm)
  -- Helper: any edge `{u, v}` disjoint from `{a, b}` cannot coexist with any other edge `{x, y} ≠ {a, b}`!
  have no_disj_edge_with_other : ∀ u v x y : V,
      u ∈ D → v ∈ D → x ∈ D → y ∈ D → G.Adj u v → G.Adj x y →
      u ≠ a → u ≠ b → v ≠ a → v ≠ b →
      ({x, y} : Finset V) ≠ {u, v} → ({x, y} : Finset V) ≠ {a, b} → False := by
    intro u v x y hu hv hx hy huv hxy hua hub hva hvb hne1 hne2
    have hne_ab_uv : ({a, b} : Finset V) ≠ {u, v} := fun h => by
      have hm : a ∈ ({u, v} : Finset V) := h ▸ by simp
      simp only [mem_insert, mem_singleton] at hm; rcases hm with rfl | rfl <;> contradiction
    by_cases hdj : Disjoint ({u, v} : Finset V) {x, y}
    · exact hno u v x y hu hv hx hy huv hxy (Ne.symm hne1)
        (isLinearForestPairs_of_two_disj_and_pair hu hv hx hy ha hb huv.ne hxy.ne hab hdj hne_ab_uv (Ne.symm hne2))
    · rw [Finset.not_disjoint_iff] at hdj
      obtain ⟨w, hw1, hw2⟩ := hdj
      -- Form 2-path `p - w - q` with `{p, w} = {u, v}`, `{w, q} = {x, y}`, `p, w ∉ {a, b}`!
      have h2p : ∃ p q : V, p ∈ D ∧ w ∈ D ∧ q ∈ D ∧ p ≠ w ∧ p ≠ q ∧ w ≠ q ∧
          p ≠ a ∧ p ≠ b ∧ w ≠ a ∧ w ≠ b ∧
          ({p, w} : Finset V) = {u, v} ∧ ({w, q} : Finset V) = {x, y} := by
        simp only [mem_insert, mem_singleton] at hw1 hw2
        rcases hw1 with rfl | rfl <;> rcases hw2 with h | h
        · subst h; exact ⟨v, y, hv, hu, hy, huv.ne.symm, fun e => hne1 (by subst e; rfl), hxy.ne,
            hva, hvb, hua, hub, Finset.pair_comm _ _, rfl⟩
        · subst h; exact ⟨v, x, hv, hu, hx, huv.ne.symm, fun e => hne1 (by subst e; exact Finset.pair_comm _ _), hxy.ne.symm,
            hva, hvb, hua, hub, Finset.pair_comm _ _, Finset.pair_comm _ _⟩
        · subst h; exact ⟨u, y, hu, hv, hy, huv.ne, fun e => hne1 (by subst e; exact Finset.pair_comm _ _), hxy.ne,
            hua, hub, hva, hvb, rfl, rfl⟩
        · subst h; exact ⟨u, x, hu, hv, hx, huv.ne, fun e => hne1 (by subst e; rfl), hxy.ne.symm,
            hua, hub, hva, hvb, rfl, Finset.pair_comm _ _⟩
      obtain ⟨p, q, hpD, hwD, hqD, hpw, hpq, hwq, hpa, hpb, hwa, hwb, hs1, hs2⟩ := h2p
      by_cases hqa : q = a
      · subst hqa -- `p - w - a - b` is `P4`!
        exact hno u v x y hu hv hx hy huv hxy (Ne.symm hne1)
          (isLinearForestPairs_equiv_sets (isLinearForestPairs_P4 hpD hwD ha hb hpw hpa hpb hwa hwb hab)
            (fun r => by fin_cases r <;> simp [hs1, hs2]))
      · by_cases hqb : q = b
        · subst hqb -- `p - w - b - a` is `P4`!
          exact hno u v x y hu hv hx hy huv hxy (Ne.symm hne1)
            (isLinearForestPairs_equiv_sets (isLinearForestPairs_P4 hpD hwD hb ha hpw hpb hpa hwb hwa hab.symm)
              (fun r => by fin_cases r <;> simp [hs1, hs2, Finset.pair_comm]))
        · -- `p - w - q` + `a - b` is `P3 + P2`!
          exact hno u v x y hu hv hx hy huv hxy (Ne.symm hne1)
            (isLinearForestPairs_equiv_sets
              (isLinearForestPairs_P3_P2 hpD hwD hqD ha hb
                (by simp [hpw, hpq, hpa, hpb, hwq, hwa, hwb, hqa, hqb, hab]))
              (fun r => by fin_cases r <;> simp [hs1, hs2]))
  -- Now prove the dichotomy!
  by_contra hboth
  push Not at hboth
  obtain ⟨ha2, hb2⟩ := hboth
  obtain ⟨u1, v1, u2, v2, hu1, hv1, hu2, hv2, hadj1, hadj2, hne_a⟩ := two_edges (D.erase a) (by omega)
  -- Neither `{u1, v1}` nor `{u2, v2}` contains `a`! So neither equals `{a, b}`!
  have h1_na : u1 ≠ a ∧ v1 ≠ a := ⟨(mem_erase.mp hu1).1, (mem_erase.mp hv1).1⟩
  have h2_na : u2 ≠ a ∧ v2 ≠ a := ⟨(mem_erase.mp hu2).1, (mem_erase.mp hv2).1⟩
  have h1_ne_ab : ({u1, v1} : Finset V) ≠ {a, b} := fun h => by
    have hm : a ∈ ({u1, v1} : Finset V) := h ▸ by simp
    simp only [mem_insert, mem_singleton] at hm; rcases hm with rfl | rfl <;> [exact h1_na.1 rfl; exact h1_na.2 rfl]
  have h2_ne_ab : ({u2, v2} : Finset V) ≠ {a, b} := fun h => by
    have hm : a ∈ ({u2, v2} : Finset V) := h ▸ by simp
    simp only [mem_insert, mem_singleton] at hm; rcases hm with rfl | rfl <;> [exact h2_na.1 rfl; exact h2_na.2 rfl]
  -- Both `{u1, v1}` and `{u2, v2}` MUST contain `b` (else `no_disj_edge_with_other`)!
  have h1_has_b : u1 = b ∨ v1 = b := by
    by_contra h; push Not at h
    exact no_disj_edge_with_other u1 v1 u2 v2 (erase_subset _ _ hu1) (erase_subset _ _ hv1)
      (erase_subset _ _ hu2) (erase_subset _ _ hv2) hadj1 hadj2 h1_na.1 h.1 h1_na.2 h.2 hne_a.symm h2_ne_ab
  have h2_has_b : u2 = b ∨ v2 = b := by
    by_contra h; push Not at h
    exact no_disj_edge_with_other u2 v2 u1 v1 (erase_subset _ _ hu2) (erase_subset _ _ hv2)
      (erase_subset _ _ hu1) (erase_subset _ _ hv1) hadj2 hadj1 h2_na.1 h.1 h2_na.2 h.2 hne_a h1_ne_ab
  -- Thus `b` has TWO distinct neighbors `y1, y2 ∈ D \ {a, b}`!
  have hb_two : ∃ y1 y2 : V, y1 ∈ D ∧ y2 ∈ D ∧ y1 ≠ y2 ∧ y1 ≠ a ∧ y1 ≠ b ∧ y2 ≠ a ∧ y2 ≠ b ∧
      G.Adj b y1 ∧ G.Adj b y2 := by
    rcases h1_has_b with rfl | rfl <;> rcases h2_has_b with rfl | rfl
    · exact ⟨v1, v2, erase_subset _ _ hv1, erase_subset _ _ hv2, fun h => hne_a (by subst h; rfl),
        h1_na.2, hadj1.ne.symm, h2_na.2, hadj2.ne.symm, hadj1, hadj2⟩
    · exact ⟨v1, u2, erase_subset _ _ hv1, erase_subset _ _ hu2, fun h => hne_a (by subst h; exact Finset.pair_comm _ _),
        h1_na.2, hadj1.ne.symm, h2_na.1, hadj2.ne, hadj1, hadj2.symm⟩
    · exact ⟨u1, v2, erase_subset _ _ hu1, erase_subset _ _ hv2, fun h => hne_a (by subst h; exact Finset.pair_comm _ _),
        h1_na.1, hadj1.ne, h2_na.2, hadj2.ne.symm, hadj1.symm, hadj2⟩
    · exact ⟨u1, u2, erase_subset _ _ hu1, erase_subset _ _ hu2, fun h => hne_a (by subst h; rfl),
        h1_na.1, hadj1.ne, h2_na.1, hadj2.ne, hadj1.symm, hadj2.symm⟩
  obtain ⟨y1, y2, hy1D, hy2D, hy12, hy1a, hy1b, hy2a, hy2b, hby1, hby2⟩ := hb_two
  -- Symmetrically, from `D.erase b` having `≥ 2` edges, `a` has TWO distinct neighbors `x1, x2 ∈ D \ {a, b}`!
  obtain ⟨p1, q1, p2, q2, hp1, hq1, hp2, hq2, hpa1, hpa2, hne_b⟩ := two_edges (D.erase b) (by omega)
  have hp1_nb : p1 ≠ b ∧ q1 ≠ b := ⟨(mem_erase.mp hp1).1, (mem_erase.mp hq1).1⟩
  have hp2_nb : p2 ≠ b ∧ q2 ≠ b := ⟨(mem_erase.mp hp2).1, (mem_erase.mp hq2).1⟩
  have hp1_ne_ab : ({p1, q1} : Finset V) ≠ {a, b} := fun h => by
    have hm : b ∈ ({p1, q1} : Finset V) := h ▸ by simp
    simp only [mem_insert, mem_singleton] at hm; rcases hm with rfl | rfl <;> [exact hp1_nb.1 rfl; exact hp1_nb.2 rfl]
  have hp2_ne_ab : ({p2, q2} : Finset V) ≠ {a, b} := fun h => by
    have hm : b ∈ ({p2, q2} : Finset V) := h ▸ by simp
    simp only [mem_insert, mem_singleton] at hm; rcases hm with rfl | rfl <;> [exact hp2_nb.1 rfl; exact hp2_nb.2 rfl]
  have hp1_has_a : p1 = a ∨ q1 = a := by
    by_contra h; push Not at h
    exact no_disj_edge_with_other p1 q1 p2 q2 (erase_subset _ _ hp1) (erase_subset _ _ hq1)
      (erase_subset _ _ hp2) (erase_subset _ _ hq2) hpa1 hpa2 h.1 hp1_nb.1 h.2 hp1_nb.2 hne_b.symm hp2_ne_ab
  have hp2_has_a : p2 = a ∨ q2 = a := by
    by_contra h; push Not at h
    exact no_disj_edge_with_other p2 q2 p1 q1 (erase_subset _ _ hp2) (erase_subset _ _ hq2)
      (erase_subset _ _ hp1) (erase_subset _ _ hq1) hpa2 hpa1 h.1 hp2_nb.1 h.2 hp2_nb.2 hne_b hp1_ne_ab
  have ha_two : ∃ x1 x2 : V, x1 ∈ D ∧ x2 ∈ D ∧ x1 ≠ x2 ∧ x1 ≠ a ∧ x1 ≠ b ∧ x2 ≠ a ∧ x2 ≠ b ∧
      G.Adj a x1 ∧ G.Adj a x2 := by
    rcases hp1_has_a with rfl | rfl <;> rcases hp2_has_a with rfl | rfl
    · exact ⟨q1, q2, erase_subset _ _ hq1, erase_subset _ _ hq2, fun h => hne_b (by subst h; rfl),
        hpa1.ne.symm, hp1_nb.2, hpa2.ne.symm, hp2_nb.2, hpa1, hpa2⟩
    · exact ⟨q1, p2, erase_subset _ _ hq1, erase_subset _ _ hp2, fun h => hne_b (by subst h; exact Finset.pair_comm _ _),
        hpa1.ne.symm, hp1_nb.2, hpa2.ne, hp2_nb.1, hpa1, hpa2.symm⟩
    · exact ⟨p1, q2, erase_subset _ _ hp1, erase_subset _ _ hq2, fun h => hne_b (by subst h; exact Finset.pair_comm _ _),
        hpa1.ne, hp1_nb.1, hpa2.ne.symm, hp2_nb.2, hpa1.symm, hpa2⟩
    · exact ⟨p1, p2, erase_subset _ _ hp1, erase_subset _ _ hp2, fun h => hne_b (by subst h; rfl),
        hpa1.ne, hp1_nb.1, hpa2.ne, hp2_nb.1, hpa1.symm, hpa2.symm⟩
  obtain ⟨x1, x2, hx1D, hx2D, hx12, hx1a, hx1b, hx2a, hx2b, hax1, hax2⟩ := ha_two
  -- Pick `x ∈ {x1, x2}` with `x ≠ y1`: then `x - a - b - y1` is a `P4`!
  have hpick : ∃ x ∈ D, x ≠ y1 ∧ x ≠ a ∧ x ≠ b ∧ G.Adj a x := by
    by_cases h : x1 = y1
    · exact ⟨x2, hx2D, fun e => hx12 (h.trans e.symm), hx2a, hx2b, hax2⟩
    · exact ⟨x1, hx1D, h, hx1a, hx1b, hax1⟩
  obtain ⟨x, hxD, hxy1, hxa, hxb, hax⟩ := hpick
  have hP4 := isLinearForestPairs_P4 hxD ha hb hy1D hxa hxb hxy1 hab hy1a.symm hy1b.symm
  let τ : Equiv.Perm (Fin 3) :=
    ⟨fun i => match i.val with | 0 => 0 | 1 => 2 | _ => 1,
     fun i => match i.val with | 0 => 0 | 1 => 2 | _ => 1,
     fun i => by fin_cases i <;> rfl, fun i => by fin_cases i <;> rfl⟩
  exact hno a x b y1 ha hxD hb hy1D hax hby1
    (fun h => by
      have hm : a ∈ ({b, y1} : Finset V) := h ▸ mem_insert_self a {x}
      simp only [mem_insert, mem_singleton] at hm
      rcases hm with rfl | rfl
      · exact hab rfl
      · exact hy1a rfl)
    (isLinearForestPairs_equiv_sets (isLinearForestPairs_reindex τ hP4)
      (fun r => by fin_cases r <;> simp [τ, Finset.pair_comm]))

/-- Helper: on `4` vertices missing two distinct unordered edges, `edgeCountIn G P4 ≤ 4`. -/
private lemma edgeCountIn_card4_miss2 {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {P4 : Finset V} (hP4 : P4.card = 4)
    {p1 q1 p2 q2 : V} (hp1 : p1 ∈ P4) (hq1 : q1 ∈ P4) (hp2 : p2 ∈ P4) (hq2 : q2 ∈ P4)
    (h1 : p1 ≠ q1) (h2 : p2 ≠ q2) (hdiff : ({p1, q1} : Finset V) ≠ {p2, q2})
    (hn1 : ¬ G.Adj p1 q1) (hn2 : ¬ G.Adj p2 q2) :
    edgeCountIn G P4 ≤ 4 := by
  let B1 : Finset (V × V) := {(p1, q1), (q1, p1)}
  let B2 : Finset (V × V) := {(p2, q2), (q2, p2)}
  have h1s : (p1, q1) ≠ (q1, p1) := fun h => h1 (Prod.mk.inj h).1
  have h2s : (p2, q2) ≠ (q2, p2) := fun h => h2 (Prod.mk.inj h).1
  have hdj : Disjoint B1 B2 := Finset.disjoint_left.mpr fun x hx hy => by
    simp only [B1, B2, mem_insert, mem_singleton] at hx hy
    apply hdiff
    rcases hx with rfl | rfl <;> rcases hy with h | h <;> rw [Prod.mk.injEq] at h
    · rw [h.1, h.2]
    · rw [h.1, h.2, Finset.pair_comm]
    · rw [h.1, h.2, Finset.pair_comm]
    · rw [h.1, h.2]
  have hBcard : (B1 ∪ B2).card = 4 := by
    rw [card_union_of_disjoint hdj, card_pair h1s, card_pair h2s]
  have hBsub : B1 ∪ B2 ⊆ P4.offDiag := union_subset
    (fun x hx => by
      simp only [B1, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact mem_offDiag.mpr ⟨hp1, hq1, h1⟩
      · exact mem_offDiag.mpr ⟨hq1, hp1, h1.symm⟩)
    (fun x hx => by
      simp only [B2, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact mem_offDiag.mpr ⟨hp2, hq2, h2⟩
      · exact mem_offDiag.mpr ⟨hq2, hp2, h2.symm⟩)
  have hOE_sub : ((P4 ×ˢ P4).filter fun p => G.Adj p.1 p.2) ⊆ P4.offDiag \ (B1 ∪ B2) := by
    intro p hp
    obtain ⟨hpm, hadj⟩ := mem_filter.mp hp
    obtain ⟨h1m, h2m⟩ := mem_product.mp hpm
    refine mem_sdiff.mpr ⟨mem_offDiag.mpr ⟨h1m, h2m, hadj.ne⟩, fun hb' => ?_⟩
    rcases mem_union.mp hb' with h1' | h2'
    · simp only [B1, mem_insert, mem_singleton] at h1'
      rcases h1' with rfl | rfl
      · exact hn1 hadj
      · exact hn1 hadj.symm
    · simp only [B2, mem_insert, mem_singleton] at h2'
      rcases h2' with rfl | rfl
      · exact hn2 hadj
      · exact hn2 hadj.symm
  have hc := card_le_card hOE_sub
  rw [card_sdiff_of_subset hBsub, offDiag_card, hP4, hBcard] at hc
  have h2e := two_mul_edgeCountIn G P4
  unfold orderedEdgesIn at h2e
  omega

/-- **Eight-Vertex Linear Forest Bound (Paper §11.1 line 3692):**
    A graph on `8` vertices with no `4`-edge linear forest has at most `8` edges. -/
private theorem eight_vert_no_four_linear_forest_edges_le_eight {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {S : Finset V} (hS : S.card = 8)
    (hno : ∀ pair : Fin 4 → V × V,
      (∀ r : Fin 4, G.Adj (pair r).1 (pair r).2) →
      ¬ IsLinearForestPairs S pair) :
    edgeCountIn G S ≤ 8 := by
  -- Helper: forbidding `P_5` (`a-b-c-d-e`)
  have hnoP5 : ∀ a b c d e : V, a ∈ S → b ∈ S → c ∈ S → d ∈ S → e ∈ S →
      ([a, b, c, d, e] : List V).Nodup →
      G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d e → False := by
    intro a b c d e ha hb hc hd he hnd e1 e2 e3 e4
    let pair : Fin 4 → V × V := fun r =>
      match r.val with | 0 => (a, b) | 1 => (b, c) | 2 => (c, d) | _ => (d, e)
    refine hno pair (fun r => by fin_cases r <;> assumption) ?_
    refine isLinearForestPairs_of_list [a, b, c, d, e] hnd
      (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption)
      (by intro x hx; obtain ⟨r, _, hr⟩ := mem_biUnion.mp hx; fin_cases r <;> simp [pair] at hr ⊢ <;> tauto)
      (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl
          · exact mem_biUnion.mpr ⟨0, mem_univ _, by simp [pair]⟩
          · exact mem_biUnion.mpr ⟨0, mem_univ _, by simp [pair]⟩
          · exact mem_biUnion.mpr ⟨1, mem_univ _, by simp [pair]⟩
          · exact mem_biUnion.mpr ⟨2, mem_univ _, by simp [pair]⟩
          · exact mem_biUnion.mpr ⟨3, mem_univ _, by simp [pair]⟩)
      (fun r => ⟨r.val, by have := r.isLt; simp; omega⟩)
      (fun i j h => Fin.ext (by have hv := congrArg Fin.val h; exact hv))
      (fun r => by fin_cases r <;> exact ⟨by simp, by simp [pair]⟩)
  -- Helper: forbidding `P_4 + P_2`
  have hnoP4P2 : ∀ a b c d e f : V, a ∈ S → b ∈ S → c ∈ S → d ∈ S → e ∈ S → f ∈ S →
      ([a, b, c, d, e, f] : List V).Nodup →
      G.Adj a b → G.Adj b c → G.Adj c d → G.Adj e f → False := by
    intro a b c d e f ha hb hc hd he hf hnd e1 e2 e3 e4
    let pair : Fin 4 → V × V := fun r =>
      match r.val with | 0 => (a, b) | 1 => (b, c) | 2 => (c, d) | _ => (e, f)
    refine hno pair (fun r => by fin_cases r <;> assumption) ?_
    refine isLinearForestPairs_of_list [a, b, c, d, e, f] hnd
      (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
      (by intro x hx; obtain ⟨r, _, hr⟩ := mem_biUnion.mp hx; fin_cases r <;> simp [pair] at hr ⊢ <;> tauto)
      (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
          · exact mem_biUnion.mpr ⟨0, mem_univ _, by simp [pair]⟩
          · exact mem_biUnion.mpr ⟨0, mem_univ _, by simp [pair]⟩
          · exact mem_biUnion.mpr ⟨1, mem_univ _, by simp [pair]⟩
          · exact mem_biUnion.mpr ⟨2, mem_univ _, by simp [pair]⟩
          · exact mem_biUnion.mpr ⟨3, mem_univ _, by simp [pair]⟩
          · exact mem_biUnion.mpr ⟨3, mem_univ _, by simp [pair]⟩)
      (fun r => match r.val with | 0 => ⟨0, by simp⟩ | 1 => ⟨1, by simp⟩ | 2 => ⟨2, by simp⟩ | _ => ⟨4, by simp⟩)
      (fun i j h => by fin_cases i <;> fin_cases j <;> simp at h ⊢)
      (fun r => by fin_cases r <;> exact ⟨by simp, by simp [pair]⟩)
  -- Helper: forbidding `P_3 + P_3`
  have hnoP3P3 : ∀ a b c d e f : V, a ∈ S → b ∈ S → c ∈ S → d ∈ S → e ∈ S → f ∈ S →
      ([a, b, c, d, e, f] : List V).Nodup →
      G.Adj a b → G.Adj b c → G.Adj d e → G.Adj e f → False := by
    intro a b c d e f ha hb hc hd he hf hnd e1 e2 e3 e4
    let pair : Fin 4 → V × V := fun r =>
      match r.val with | 0 => (a, b) | 1 => (b, c) | 2 => (d, e) | _ => (e, f)
    refine hno pair (fun r => by fin_cases r <;> assumption) ?_
    refine isLinearForestPairs_of_list [a, b, c, d, e, f] hnd
      (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
      (by intro x hx; obtain ⟨r, _, hr⟩ := mem_biUnion.mp hx; fin_cases r <;> simp [pair] at hr ⊢ <;> tauto)
      (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
          · exact mem_biUnion.mpr ⟨0, mem_univ _, by simp [pair]⟩
          · exact mem_biUnion.mpr ⟨0, mem_univ _, by simp [pair]⟩
          · exact mem_biUnion.mpr ⟨1, mem_univ _, by simp [pair]⟩
          · exact mem_biUnion.mpr ⟨2, mem_univ _, by simp [pair]⟩
          · exact mem_biUnion.mpr ⟨2, mem_univ _, by simp [pair]⟩
          · exact mem_biUnion.mpr ⟨3, mem_univ _, by simp [pair]⟩)
      (fun r => match r.val with | 0 => ⟨0, by simp⟩ | 1 => ⟨1, by simp⟩ | 2 => ⟨3, by simp⟩ | _ => ⟨4, by simp⟩)
      (fun i j h => by fin_cases i <;> fin_cases j <;> simp at h ⊢)
      (fun r => by fin_cases r <;> exact ⟨by simp, by simp [pair]⟩)
  -- Helper: forbidding `P_3 + 2 P_2`
  have hnoP32P2 : ∀ a b c d e f g : V, a ∈ S → b ∈ S → c ∈ S → d ∈ S → e ∈ S → f ∈ S → g ∈ S →
      ([a, b, c, d, e, f, g] : List V).Nodup →
      G.Adj a b → G.Adj b c → G.Adj d e → G.Adj f g → False := by
    intro a b c d e f g ha hb hc hd he hf hg hnd e1 e2 e3 e4
    let pair : Fin 4 → V × V := fun r =>
      match r.val with | 0 => (a, b) | 1 => (b, c) | 2 => (d, e) | _ => (f, g)
    refine hno pair (fun r => by fin_cases r <;> assumption) ?_
    refine isLinearForestPairs_of_list [a, b, c, d, e, f, g] hnd
      (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
      (by intro x hx; obtain ⟨r, _, hr⟩ := mem_biUnion.mp hx; fin_cases r <;> simp [pair] at hr ⊢ <;> tauto)
      (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact mem_biUnion.mpr ⟨0, mem_univ _, by simp [pair]⟩
          · exact mem_biUnion.mpr ⟨0, mem_univ _, by simp [pair]⟩
          · exact mem_biUnion.mpr ⟨1, mem_univ _, by simp [pair]⟩
          · exact mem_biUnion.mpr ⟨2, mem_univ _, by simp [pair]⟩
          · exact mem_biUnion.mpr ⟨2, mem_univ _, by simp [pair]⟩
          · exact mem_biUnion.mpr ⟨3, mem_univ _, by simp [pair]⟩
          · exact mem_biUnion.mpr ⟨3, mem_univ _, by simp [pair]⟩)
      (fun r => match r.val with | 0 => ⟨0, by simp⟩ | 1 => ⟨1, by simp⟩ | 2 => ⟨3, by simp⟩ | _ => ⟨5, by simp⟩)
      (fun i j h => by fin_cases i <;> fin_cases j <;> simp at h ⊢)
      (fun r => by fin_cases r <;> exact ⟨by simp, by simp [pair]⟩)
  -- Case 1: `G` has a 3-edge path `a - b - c - d` in `S`.
  by_cases hP4 : ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, ∃ d ∈ S,
      ([a, b, c, d] : List V).Nodup ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d
  · obtain ⟨a, ha, b, hb, c, hc, d, hd, hnd4, hab, hbc, hcd⟩ := hP4
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true] at hnd4
    have hne_ab : a ≠ b := hnd4.1.1
    have hne_ac : a ≠ c := hnd4.1.2.1
    have hne_ad : a ≠ d := hnd4.1.2.2
    have hne_bc : b ≠ c := hnd4.2.1.1
    have hne_bd : b ≠ d := hnd4.2.1.2
    have hne_cd : c ≠ d := hnd4.2.2.1
    let P4 : Finset V := {a, b, c, d}
    let U : Finset V := S \ P4
    have hP4_sub : P4 ⊆ S := by
      intro x hx; simp only [P4, mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl | rfl | rfl <;> assumption
    have hP4_card : P4.card = 4 := by
      simp [P4, hne_ab, hne_ac, hne_ad, hne_bc, hne_bd, hne_cd]
    have hU_card : U.card = 4 := by rw [card_sdiff_of_subset hP4_sub, hS, hP4_card]
    have hdisj : Disjoint P4 U := disjoint_sdiff
    have hunion : P4 ∪ U = S := union_sdiff_of_subset hP4_sub
    have hsplit := edgeCountIn_union_disjoint G hdisj
    rw [hunion] at hsplit
    -- No edge inside `U` (else `P_4 + P_2`)!
    have hU0 : edgeCountIn G U = 0 := by
      by_contra hpos
      have h2 : 0 < orderedEdgesIn G U := by have := two_mul_edgeCountIn G U; omega
      obtain ⟨⟨e, f⟩, hef⟩ := Finset.card_pos.mp h2
      have heU : e ∈ U := (mem_product.mp (mem_filter.mp hef).1).1
      have hfU : f ∈ U := (mem_product.mp (mem_filter.mp hef).1).2
      have hadjef : G.Adj e f := (mem_filter.mp hef).2
      have hnot4 : ∀ x ∈ U, x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ x ≠ d := fun x hx => by
        have := (mem_sdiff.mp hx).2; simp [P4] at this; exact this
      obtain ⟨hea, heb, hec, hed⟩ := hnot4 e heU
      obtain ⟨hfa, hfb, hfc, hfd⟩ := hnot4 f hfU
      exact hnoP4P2 a b c d e f ha hb hc hd (mem_sdiff.mp heU).1 (mem_sdiff.mp hfU).1
        (by simp [hne_ab, hne_ac, hne_ad, hne_bc, hne_bd, hne_cd,
          hea.symm, heb.symm, hec.symm, hed.symm, hfa.symm, hfb.symm, hfc.symm, hfd.symm, hadjef.ne])
        hab hbc hcd hadjef
    -- Every `u ∈ U` has `degIn G P4 u ≤ 1` (cannot see `a`, `d`, or both `b, c`)!
    have hu_not_a : ∀ u ∈ U, ¬ G.Adj u a := fun u hu hua => by
      have hnot := (mem_sdiff.mp hu).2; simp [P4] at hnot
      exact hnoP5 u a b c d (mem_sdiff.mp hu).1 ha hb hc hd
        (by simp [hnot.1, hnot.2.1, hnot.2.2.1, hnot.2.2.2, hne_ab, hne_ac, hne_ad, hne_bc, hne_bd, hne_cd])
        hua hab hbc hcd
    have hu_not_d : ∀ u ∈ U, ¬ G.Adj u d := fun u hu hud => by
      have hnot := (mem_sdiff.mp hu).2; simp [P4] at hnot
      exact hnoP5 a b c d u ha hb hc hd (mem_sdiff.mp hu).1
        (by simp [hne_ab, hne_ac, hne_ad, hne_bc, hne_bd, hne_cd,
          Ne.symm hnot.1, Ne.symm hnot.2.1, Ne.symm hnot.2.2.1, Ne.symm hnot.2.2.2])
        hab hbc hcd hud.symm
    have hu_not_bc : ∀ u ∈ U, ¬ (G.Adj u b ∧ G.Adj u c) := fun u hu ⟨hub, huc⟩ => by
      have hnot := (mem_sdiff.mp hu).2; simp [P4] at hnot
      exact hnoP5 a b u c d ha hb (mem_sdiff.mp hu).1 hc hd
        (by simp [hne_ab, hne_ac, hne_ad, hne_bc, hne_bd, hne_cd,
          Ne.symm hnot.1, Ne.symm hnot.2.1, hnot.2.2.1, hnot.2.2.2])
        hab hub.symm huc hcd
    have hcross_le4 : crossEdges G P4 U ≤ 4 := by
      rw [crossEdges_comm, crossEdges_eq_sum_degIn]
      calc ∑ u ∈ U, degIn G P4 u
          ≤ ∑ _u ∈ U, 1 := Finset.sum_le_sum fun u hu => by
            unfold degIn
            by_cases hub : G.Adj u b
            · have hsub1 : P4.filter (G.Adj u) ⊆ {b} := fun x hx => by
                obtain ⟨hx4, hux⟩ := mem_filter.mp hx
                simp only [P4, mem_insert, mem_singleton] at hx4
                rcases hx4 with h | h | h | h
                · rw [h] at hux; exact (hu_not_a u hu hux).elim
                · rw [h]; exact mem_singleton_self b
                · rw [h] at hux; exact (hu_not_bc u hu ⟨hub, hux⟩).elim
                · rw [h] at hux; exact (hu_not_d u hu hux).elim
              exact (card_le_card hsub1).trans (by simp)
            · have hsub1 : P4.filter (G.Adj u) ⊆ {c} := fun x hx => by
                obtain ⟨hx4, hux⟩ := mem_filter.mp hx
                simp only [P4, mem_insert, mem_singleton] at hx4
                rcases hx4 with h | h | h | h
                · rw [h] at hux; exact (hu_not_a u hu hux).elim
                · rw [h] at hux; exact (hub hux).elim
                · rw [h]; exact mem_singleton_self c
                · rw [h] at hux; exact (hu_not_d u hu hux).elim
              exact (card_le_card hsub1).trans (by simp)
        _ = 4 := by rw [Finset.sum_const, hU_card, smul_eq_mul, mul_one]
    by_cases hcr0 : crossEdges G P4 U = 0
    · have hle6 := edgeCountIn_le_choose_two G P4
      rw [hP4_card] at hle6; omega
    · -- Some `u ∈ U` is adjacent to `b` or `c` -> eliminates at least 2 unordered edges (4 ordered pairs) in `P4`!
      rw [crossEdges_comm, crossEdges_eq_sum_degIn] at hcr0
      have hex_u : ∃ u ∈ U, 0 < degIn G P4 u := by
        by_contra hall; push Not at hall
        apply hcr0
        exact Finset.sum_eq_zero fun u hu => Nat.le_zero.mp (hall u hu)
      obtain ⟨u, huU, hudeg⟩ := hex_u
      obtain ⟨v, hv⟩ := Finset.card_pos.mp hudeg
      obtain ⟨hv4, huv⟩ := mem_filter.mp hv
      have hnot := (mem_sdiff.mp huU).2; simp [P4] at hnot
      have hP4_le4 : edgeCountIn G P4 ≤ 4 := by
        -- Show at least 4 ordered non-edges inside `P4.offDiag` (size 12), leaving `orderedEdgesIn G P4 ≤ 8`!
        have hmiss4 : ∃ p1 q1 p2 q2 : V, p1 ∈ P4 ∧ q1 ∈ P4 ∧ p2 ∈ P4 ∧ q2 ∈ P4 ∧
            p1 ≠ q1 ∧ p2 ≠ q2 ∧ ({p1, q1} : Finset V) ≠ {p2, q2} ∧ ¬ G.Adj p1 q1 ∧ ¬ G.Adj p2 q2 := by
          simp only [P4, mem_insert, mem_singleton] at hv4
          rcases hv4 with h | h | h | h
          · rw [h] at huv; exact (hu_not_a u huU huv).elim
          · rw [h] at huv
            -- `G.Adj u b`: forbids `G.Adj a c` (`u-b-a-c-d`) and `G.Adj a d` (`u-b-c-d-a`)!
            refine ⟨a, c, a, d, by simp [P4], by simp [P4], by simp [P4], by simp [P4],
              hne_ac, hne_ad, fun hEq => by
                have hm : c ∈ ({a, d} : Finset V) := hEq ▸ mem_insert_of_mem (mem_singleton_self c)
                simp only [mem_insert, mem_singleton] at hm
                rcases hm with h1 | h1
                · exact hne_ac h1.symm
                · exact hne_cd h1,
              fun hac => hnoP5 u b a c d (mem_sdiff.mp huU).1 hb ha hc hd
                (by simp [hnot.1, hnot.2.1, hnot.2.2.1, hnot.2.2.2, hne_ab.symm, hne_bc, hne_bd, hne_ac, hne_ad, hne_cd])
                huv hab.symm hac hcd,
              fun had => hnoP5 u b c d a (mem_sdiff.mp huU).1 hb hc hd ha
                (by simp [hnot.1, hnot.2.1, hnot.2.2.1, hnot.2.2.2, hne_bc, hne_bd, hne_ab.symm, hne_cd, hne_ac.symm, hne_ad.symm])
                huv hbc hcd had.symm⟩
          · rw [h] at huv
            -- `G.Adj u c`: forbids `G.Adj b d` (`a-b-d-c-u`) and `G.Adj a d` (`d-a-b-c-u`)!
            refine ⟨b, d, a, d, by simp [P4], by simp [P4], by simp [P4], by simp [P4],
              hne_bd, hne_ad, fun hEq => by
                have hm : b ∈ ({a, d} : Finset V) := hEq ▸ mem_insert_self b {d}
                simp only [mem_insert, mem_singleton] at hm
                rcases hm with h1 | h1
                · exact hne_ab h1.symm
                · exact hne_bd h1,
              fun hbd => hnoP5 a b d c u ha hb hd hc (mem_sdiff.mp huU).1
                (by simp [hne_ab, hne_ad, hne_ac, hne_bd, hne_bc, hne_cd.symm,
                  Ne.symm hnot.1, Ne.symm hnot.2.1, Ne.symm hnot.2.2.2, Ne.symm hnot.2.2.1])
                hab hbd hcd.symm huv.symm,
              fun had => hnoP5 d a b c u hd ha hb hc (mem_sdiff.mp huU).1
                (by simp [hne_ad.symm, hne_bd.symm, hne_cd.symm, hne_ab, hne_ac, hne_bc,
                  Ne.symm hnot.2.2.2, Ne.symm hnot.1, Ne.symm hnot.2.1, Ne.symm hnot.2.2.1])
                had.symm hab hbc huv.symm⟩
          · rw [h] at huv; exact (hu_not_d u huU huv).elim
        obtain ⟨p1, q1, p2, q2, hp1, hq1, hp2, hq2, h1, h2, hdiff, hn1, hn2⟩ := hmiss4
        exact edgeCountIn_card4_miss2 hP4_card hp1 hq1 hp2 hq2 h1 h2 hdiff hn1 hn2
      omega
  · -- Case 2: NO 3-edge path `P_4` in `S`!
    by_cases hP3 : ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S,
        a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ G.Adj a b ∧ G.Adj b c
    · obtain ⟨a, ha, b, hb, c, hc, hne_ab, hne_ac, hne_bc, hab, hbc⟩ := hP3
      set P3 : Finset V := {a, b, c}
      set U : Finset V := S \ P3
      have hP3_sub : P3 ⊆ S := by
        intro x hx; simp only [P3, mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl | rfl <;> assumption
      have hP3_card : P3.card = 3 := by simp [P3, hne_ab, hne_ac, hne_bc]
      have hU_card : U.card = 5 := by rw [card_sdiff_of_subset hP3_sub, hS, hP3_card]
      have hsplit : edgeCountIn G S = edgeCountIn G P3 + edgeCountIn G U + crossEdges G P3 U := by
        have h := edgeCountIn_union_disjoint G (disjoint_sdiff (s := P3) (t := S))
        rw [union_sdiff_of_subset hP3_sub] at h
        exact h
      -- `U` has at most 1 edge (2 distinct edges in `U` give `P_3 + P_3` or `P_3 + 2 P_2`)!
      have hU_le1 : edgeCountIn G U ≤ 1 := by
        by_contra hgt
        have h4 : 4 ≤ orderedEdgesIn G U := by have := two_mul_edgeCountIn G U; omega
        obtain ⟨p1, hp1⟩ := Finset.card_pos.mp (by omega : 0 < orderedEdgesIn G U)
        have h1u : p1.1 ∈ U := (mem_product.mp (mem_filter.mp hp1).1).1
        have h1v : p1.2 ∈ U := (mem_product.mp (mem_filter.mp hp1).1).2
        have he1 : G.Adj p1.1 p1.2 := (mem_filter.mp hp1).2
        have hrem : 0 < (((U ×ˢ U).filter fun p => G.Adj p.1 p.2) \ {(p1.1, p1.2), (p1.2, p1.1)}).card := by
          have hle2 : ({(p1.1, p1.2), (p1.2, p1.1)} : Finset (V × V)).card ≤ 2 := by
            have := card_insert_le (p1.1, p1.2) {(p1.2, p1.1)}; simp at this; omega
          have hs := Finset.le_card_sdiff {(p1.1, p1.2), (p1.2, p1.1)} ((U ×ˢ U).filter fun p => G.Adj p.1 p.2)
          change 4 ≤ ((U ×ˢ U).filter fun p => G.Adj p.1 p.2).card at h4; omega
        obtain ⟨p2, hp2⟩ := Finset.card_pos.mp hrem
        obtain ⟨hp2f, hp2not⟩ := mem_sdiff.mp hp2
        have h2u : p2.1 ∈ U := (mem_product.mp (mem_filter.mp hp2f).1).1
        have h2v : p2.2 ∈ U := (mem_product.mp (mem_filter.mp hp2f).1).2
        have he2 : G.Adj p2.1 p2.2 := (mem_filter.mp hp2f).2
        have hnot3 : ∀ x ∈ U, x ≠ a ∧ x ≠ b ∧ x ≠ c := fun x hx => by
          have := (mem_sdiff.mp hx).2; simp [P3] at this; exact this
        obtain ⟨h1ua, h1ub, h1uc⟩ := hnot3 p1.1 h1u
        obtain ⟨h1va, h1vb, h1vc⟩ := hnot3 p1.2 h1v
        obtain ⟨h2ua, h2ub, h2uc⟩ := hnot3 p2.1 h2u
        obtain ⟨h2va, h2vb, h2vc⟩ := hnot3 p2.2 h2v
        by_cases h11 : p1.1 = p2.1
        · have hne : p1.2 ≠ p2.2 := fun h => hp2not (by rw [show p2 = (p1.1, p1.2) from Prod.ext h11.symm h.symm]; exact mem_insert_self _ _)
          exact hnoP3P3 a b c p1.2 p1.1 p2.2 ha hb hc (mem_sdiff.mp h1v).1 (mem_sdiff.mp h1u).1 (mem_sdiff.mp h2v).1
            (by simp [hne_ab, hne_ac, hne_bc, h1va.symm, h1vb.symm, h1vc.symm, h1ua.symm, h1ub.symm, h1uc.symm,
              h2va.symm, h2vb.symm, h2vc.symm, he1.ne.symm, hne, h11 ▸ he2.ne])
            hab hbc he1.symm (h11 ▸ he2)
        · by_cases h12 : p1.1 = p2.2
          · have hne : p1.2 ≠ p2.1 := fun h => hp2not (by rw [show p2 = (p1.2, p1.1) from Prod.ext h.symm h12.symm]; exact mem_insert_of_mem (mem_singleton_self _))
            exact hnoP3P3 a b c p1.2 p1.1 p2.1 ha hb hc (mem_sdiff.mp h1v).1 (mem_sdiff.mp h1u).1 (mem_sdiff.mp h2u).1
              (by simp [hne_ab, hne_ac, hne_bc, h1va.symm, h1vb.symm, h1vc.symm, h1ua.symm, h1ub.symm, h1uc.symm,
                h2ua.symm, h2ub.symm, h2uc.symm, he1.ne.symm, hne, h12 ▸ he2.ne.symm])
              hab hbc he1.symm (h12 ▸ he2.symm)
          · by_cases h21 : p1.2 = p2.1
            · have hne : p1.1 ≠ p2.2 := fun h => hp2not (by rw [show p2 = (p1.2, p1.1) from Prod.ext h21.symm h.symm]; exact mem_insert_of_mem (mem_singleton_self _))
              exact hnoP3P3 a b c p1.1 p1.2 p2.2 ha hb hc (mem_sdiff.mp h1u).1 (mem_sdiff.mp h1v).1 (mem_sdiff.mp h2v).1
                (by simp [hne_ab, hne_ac, hne_bc, h1ua.symm, h1ub.symm, h1uc.symm, h1va.symm, h1vb.symm, h1vc.symm,
                  h2va.symm, h2vb.symm, h2vc.symm, he1.ne, hne, h21 ▸ he2.ne])
                hab hbc he1 (h21 ▸ he2)
            · by_cases h22 : p1.2 = p2.2
              · have hne : p1.1 ≠ p2.1 := fun h => hp2not (by rw [show p2 = (p1.1, p1.2) from Prod.ext h.symm h22.symm]; exact mem_insert_self _ _)
                exact hnoP3P3 a b c p1.1 p1.2 p2.1 ha hb hc (mem_sdiff.mp h1u).1 (mem_sdiff.mp h1v).1 (mem_sdiff.mp h2u).1
                  (by simp [hne_ab, hne_ac, hne_bc, h1ua.symm, h1ub.symm, h1uc.symm, h1va.symm, h1vb.symm, h1vc.symm,
                    h2ua.symm, h2ub.symm, h2uc.symm, he1.ne, hne, h22 ▸ he2.ne.symm])
                  hab hbc he1 (h22 ▸ he2.symm)
              · exact hnoP32P2 a b c p1.1 p1.2 p2.1 p2.2 ha hb hc
                  (mem_sdiff.mp h1u).1 (mem_sdiff.mp h1v).1 (mem_sdiff.mp h2u).1 (mem_sdiff.mp h2v).1
                  (by simp [hne_ab, hne_ac, hne_bc, h1ua.symm, h1ub.symm, h1uc.symm, h1va.symm, h1vb.symm, h1vc.symm,
                    h2ua.symm, h2ub.symm, h2uc.symm, h2va.symm, h2vb.symm, h2vc.symm, he1.ne, h11, h12, h21, h22, he2.ne])
                  hab hbc he1 he2
      -- Any `u ∈ U` adjacent to `a` or `c` creates a `P_4`, impossible!
      have hu_not_a : ∀ u ∈ U, ¬ G.Adj u a := fun u hu hua => by
        have hnot := (mem_sdiff.mp hu).2; simp [P3] at hnot
        exact hP4 ⟨u, (mem_sdiff.mp hu).1, a, ha, b, hb, c, hc,
          by simp [hnot.1, hnot.2.1, hnot.2.2, hne_ab, hne_ac, hne_bc], hua, hab, hbc⟩
      have hu_not_c : ∀ u ∈ U, ¬ G.Adj u c := fun u hu huc => by
        have hnot := (mem_sdiff.mp hu).2; simp [P3] at hnot
        exact hP4 ⟨a, ha, b, hb, c, hc, u, (mem_sdiff.mp hu).1,
          by simp [hne_ab, hne_ac, hne_bc, Ne.symm hnot.1, Ne.symm hnot.2.1, Ne.symm hnot.2.2], hab, hbc, huc.symm⟩
      by_cases hac : G.Adj a c
      · -- Triangle `{a, b, c}`: no `u ∈ U` can hit `b` either (`u-b-a-c` is `P_4`)!
        have hcr0 : crossEdges G P3 U = 0 := by
          rw [crossEdges_comm, crossEdges_eq_sum_degIn]
          refine Finset.sum_eq_zero fun u hu => ?_
          rw [degIn, card_eq_zero, filter_eq_empty_iff]
          intro x hx hux
          have hnot := (mem_sdiff.mp hu).2; simp [P3] at hnot
          simp only [P3, mem_insert, mem_singleton] at hx
          rcases hx with h | h | h
          · rw [h] at hux; exact hu_not_a u hu hux
          · rw [h] at hux; exact hP4 ⟨u, (mem_sdiff.mp hu).1, b, hb, a, ha, c, hc,
              by simp [hnot.1, hnot.2.1, hnot.2.2, hne_ab.symm, hne_bc, hne_ac], hux, hab.symm, hac⟩
          · rw [h] at hux; exact hu_not_c u hu hux
        have hle3 := edgeCountIn_le_choose_two G P3; rw [hP3_card] at hle3; omega
      · -- Non-triangle: `edgeCountIn G P3 ≤ 2`, and `crossEdges G P3 U ≤ 5` -> `≤ 2 + 1 + 5 = 8`!
        have hP3_le2 : edgeCountIn G P3 ≤ 2 := by
          have hsub : ((P3 ×ˢ P3).filter fun p => G.Adj p.1 p.2) ⊆ P3.offDiag \ {(a, c), (c, a)} := by
            intro p hp
            obtain ⟨hpm, hadj⟩ := mem_filter.mp hp
            obtain ⟨h1, h2⟩ := mem_product.mp hpm
            refine mem_sdiff.mpr ⟨mem_offDiag.mpr ⟨h1, h2, hadj.ne⟩, fun hb' => ?_⟩
            simp only [mem_insert, mem_singleton] at hb'
            rcases hb' with rfl | rfl
            · exact hac hadj
            · exact hac hadj.symm
          have hpair_sub : ({(a, c), (c, a)} : Finset (V × V)) ⊆ P3.offDiag := by
            intro p hp; simp only [mem_insert, mem_singleton] at hp
            rcases hp with rfl | rfl
            · exact mem_offDiag.mpr ⟨by simp [P3], by simp [P3], hne_ac⟩
            · exact mem_offDiag.mpr ⟨by simp [P3], by simp [P3], hne_ac.symm⟩
          have hc := card_le_card hsub
          rw [card_sdiff_of_subset hpair_sub, offDiag_card, hP3_card,
            card_pair (fun h => hne_ac (Prod.mk.inj h).1)] at hc
          have h2e := two_mul_edgeCountIn G P3
          change orderedEdgesIn G P3 ≤ 3 * 3 - 3 - 2 at hc; omega
        have hcr5 : crossEdges G P3 U ≤ 5 := by
          rw [crossEdges_comm, crossEdges_eq_sum_degIn]
          calc ∑ u ∈ U, degIn G P3 u
              ≤ ∑ _u ∈ U, 1 := Finset.sum_le_sum fun u hu => by
                have hsub1 : P3.filter (G.Adj u) ⊆ {b} := fun x hx => by
                  obtain ⟨hx3, hux⟩ := mem_filter.mp hx
                  simp only [P3, mem_insert, mem_singleton] at hx3
                  rcases hx3 with h | h | h
                  · rw [h] at hux; exact (hu_not_a u hu hux).elim
                  · rw [h]; exact mem_singleton_self b
                  · rw [h] at hux; exact (hu_not_c u hu hux).elim
                exact (card_le_card hsub1).trans (by simp)
            _ = 5 := by rw [Finset.sum_const, hU_card, smul_eq_mul, mul_one]
        omega
    · -- Case 3: NO `P_3` -> every vertex in `S` has degree `≤ 1` -> `edgeCountIn G S ≤ 4 ≤ 8`!
      have hdeg1 : ∀ v ∈ S, degIn G S v ≤ 1 := by
        intro v hv
        by_contra hgt
        unfold degIn at hgt
        obtain ⟨u, huf, w, hwf, huw⟩ := Finset.one_lt_card.mp (by omega : 1 < (S.filter (G.Adj v)).card)
        obtain ⟨huS, hvu⟩ := mem_filter.mp huf
        obtain ⟨hwS, hvw⟩ := mem_filter.mp hwf
        exact hP3 ⟨u, huS, v, hv, w, hwS, hvu.ne.symm, huw, hvw.ne, hvu.symm, hvw⟩
      have h2e := two_mul_edgeCountIn_eq_sum_degIn G S
      have hsum : ∑ u ∈ S, degIn G S u ≤ 8 :=
        (Finset.sum_le_sum hdeg1).trans (by rw [Finset.sum_const, hS, smul_eq_mul, mul_one])
      omega

/-! ### Ordinary Closure Observations (Paper §11.2 lines 3704 & 3714) -/

/-- Ordinary closure on `12` vertices with at most one vertex of degree `< 6` (and that one `>= 4`). -/
private theorem ordinary_closure_one_low_deg4 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {S : Finset V} (hS : S.card = 12)
    (hlow : ∃ x0 ∈ S, 4 ≤ degIn G S x0 ∧ ∀ u ∈ S, u ≠ x0 → 6 ≤ degIn G S u) :
    cycleGraph 12 ⊑ G := by
  obtain ⟨x0, hx0S, hx0deg, hoth⟩ := hlow
  let GS : SimpleGraph S := G.induce (S : Set V)
  suffices h : cycleGraph 12 ⊑ GS by
    obtain ⟨f, hfinj, hfadj⟩ := (cycle_copy_iff_mod (L := 12) (by decide) GS).mp h
    exact (cycle_copy_iff_mod (L := 12) (by decide) G).mpr
      ⟨fun i => (f i).1, Subtype.val_injective.comp hfinj, hfadj⟩
  by_contra hno
  obtain ⟨H, hle, hnoH, hcl⟩ := exists_maximal_no_ham_cycle (n := 12) (by decide)
    (by rw [Fintype.card_coe, hS]) GS hno
  have hdeg_ge : ∀ u : S, degIn G S u.1 ≤ degIn H univ u := fun u =>
    card_le_of_inj' (fun v => if hv : v ∈ S then ⟨v, hv⟩ else u)
      (fun v hv => by
        have hvS := (mem_filter.mp hv).1
        simp only [hvS, ↓reduceDIte, mem_filter, mem_univ, true_and]
        exact hle (mem_filter.mp hv).2)
      (fun v1 hv1 v2 hv2 hEq => by
        have h1 := (mem_filter.mp hv1).1; have h2 := (mem_filter.mp hv2).1
        simp only [h1, h2, ↓reduceDIte, Subtype.mk.injEq] at hEq; exact hEq)
  let x0' : S := ⟨x0, hx0S⟩
  have hstep1 : ∀ u v : S, u ≠ v → u ≠ x0' → v ≠ x0' → H.Adj u v := by
    intro u v huv hu0 hv0
    by_contra hnot
    have h1 := (hoth u.1 u.2 (fun h => hu0 (Subtype.ext h))).trans (hdeg_ge u)
    have h2 := (hoth v.1 v.2 (fun h => hv0 (Subtype.ext h))).trans (hdeg_ge v)
    have := hcl u v huv hnot; omega
  have hdeg10 : ∀ u : S, u ≠ x0' → 10 ≤ degIn H univ u := by
    intro u hu0
    have hsub : (univ.erase x0').erase u ⊆ univ.filter (H.Adj u) := fun v hv => by
      have hvu := (mem_erase.mp hv).1
      have hv0 := (mem_erase.mp (mem_erase.mp hv).2).1
      exact mem_filter.mpr ⟨mem_univ _, hstep1 u v hvu.symm hu0 hv0⟩
    have hc := card_le_card hsub
    rw [card_erase_of_mem (mem_erase.mpr ⟨hu0, mem_univ u⟩), card_erase_of_mem (mem_univ x0'),
      card_univ, Fintype.card_coe, hS] at hc
    exact hc
  apply hnoH
  refine ordinary_ham_complete (n := 12) (by decide) (by rw [Fintype.card_coe, hS]) fun u v huv => ?_
  by_cases hu0 : u = x0'
  · subst hu0; by_contra hnot
    have h1 := hx0deg.trans (hdeg_ge x0')
    have h2 := hdeg10 v huv.symm
    have := hcl x0' v huv hnot; omega
  · by_cases hv0 : v = x0'
    · subst hv0; by_contra hnot
      have h1 := hdeg10 u hu0
      have h2 := hx0deg.trans (hdeg_ge x0')
      have := hcl u x0' huv hnot; omega
    · exact hstep1 u v huv hu0 hv0

/-- Elementary closing observation (Paper §11.2 line 3714):
    On `m ∈ {7, 8, 9}` clique vertices `D` with `<= 1` (at `m = 7`) or `<= 3` (at `m = 8, 9`)
    missing edges of `G`, and `12 - m` disjoint vertices `W` each missing `<= 1` edge of `G` into `D`,
    ordinary closure gives `cycleGraph 12 ⊑ G`. -/
private theorem ordinary_closing_obs {V : Type*} [Fintype V] [DecidableEq V]
    {G B : SimpleGraph V}
    {D W : Finset V} {m : ℕ} (hdisj : Disjoint D W)
    (hD : D.card = m) (hW : W.card = 12 - m)
    (hcov : ∀ x ∈ D, ∀ y ∈ D, x ≠ y → G.Adj x y ∨ B.Adj x y)
    (hBdisj : Disjoint G B)
    (hm_bound : (m = 7 ∧ edgeCountIn B D ≤ 1) ∨ ((m = 8 ∨ m = 9) ∧ edgeCountIn B D ≤ 3))
    (hWmiss : ∀ w ∈ W, (D.filter fun x => ¬ G.Adj w x).card ≤ 1) :
    cycleGraph 12 ⊑ G := by
  let S := D ∪ W
  have hS : S.card = 12 := by
    rw [card_union_of_disjoint hdisj, hD, hW]; rcases hm_bound with ⟨rfl, _⟩ | ⟨rfl | rfl, _⟩ <;> omega
  let GS : SimpleGraph S := G.induce (S : Set V)
  suffices h : cycleGraph 12 ⊑ GS by
    obtain ⟨f, hfinj, hfadj⟩ := (cycle_copy_iff_mod (L := 12) (by decide) GS).mp h
    exact (cycle_copy_iff_mod (L := 12) (by decide) G).mpr
      ⟨fun i => (f i).1, Subtype.val_injective.comp hfinj, hfadj⟩
  by_contra hno
  obtain ⟨H, hle, hnoH, hcl⟩ := exists_maximal_no_ham_cycle (n := 12) (by decide)
    (by rw [Fintype.card_coe, hS]) GS hno
  have hdeg_ge : ∀ u : S, degIn G S u.1 ≤ degIn H univ u := fun u =>
    card_le_of_inj' (fun v => if hv : v ∈ S then ⟨v, hv⟩ else u)
      (fun v hv => by
        have hvS := (mem_filter.mp hv).1
        simp only [hvS, ↓reduceDIte, mem_filter, mem_univ, true_and]
        exact hle (mem_filter.mp hv).2)
      (fun v1 hv1 v2 hv2 hEq => by
        have h1 := (mem_filter.mp hv1).1; have h2 := (mem_filter.mp hv2).1
        simp only [h1, h2, ↓reduceDIte, Subtype.mk.injEq] at hEq; exact hEq)
  -- Step 1: every missing edge `(u, v)` inside `D` fills!
  have hD_clique : ∀ u v : S, u.1 ∈ D → v.1 ∈ D → u ≠ v → H.Adj u v := by
    intro u v huD hvD huv
    by_contra hnot
    have huv' : u.1 ≠ v.1 := fun h => huv (Subtype.ext h)
    have hnG : ¬ G.Adj u.1 v.1 := fun hG => hnot (hle hG)
    have hBuv : B.Adj u.1 v.1 := (hcov u.1 huD v.1 hvD huv').resolve_left hnG
    -- `deg_B(u, D) + deg_B(v, D) ≤ edgeCountIn B D + 1` (since edge `{u, v}` is counted in both)!
    have hB_sum : degIn B D u.1 + degIn B D v.1 ≤ edgeCountIn B D + 1 := by
      -- Map each `x ∈ N_B(u) ∩ D` to `{u, x}` and each `y ∈ (N_B(v) ∩ D).erase u` to `{v, y}`:
      -- disjoint subsets of unordered B-edges in `D` (counted by `orderedEdgesIn B D / 2`), total `deg_B(u) + deg_B(v) - 1 ≤ edgeCountIn B D`!
      have h2B := two_mul_edgeCountIn B D
      let E1 := (D.filter (B.Adj u.1)).image fun x => (u.1, x)
      let E1' := (D.filter (B.Adj u.1)).image fun x => (x, u.1)
      let E2 := ((D.filter (B.Adj v.1)).erase u.1).image fun y => (v.1, y)
      let E2' := ((D.filter (B.Adj v.1)).erase u.1).image fun y => (y, v.1)
      have hE1_c : E1.card = degIn B D u.1 := card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)
      have hE1'_c : E1'.card = degIn B D u.1 := card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)
      have hE2_c : E2.card = ((D.filter (B.Adj v.1)).erase u.1).card := card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)
      have hE2'_c : E2'.card = ((D.filter (B.Adj v.1)).erase u.1).card := card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)
      have hu_in : u.1 ∈ D.filter (B.Adj v.1) := mem_filter.mpr ⟨huD, hBuv.symm⟩
      rw [card_erase_of_mem hu_in] at hE2_c hE2'_c
      -- All 4 sets are pairwise disjoint subsets of `((D ×ˢ D).filter fun p => B.Adj p.1 p.2)`!
      have hdj1 : Disjoint E1 E1' := Finset.disjoint_left.mpr fun p h1 h2 => by
        obtain ⟨x, hx, rfl⟩ := mem_image.mp h1; obtain ⟨y, _, hEq⟩ := mem_image.mp h2
        exact (mem_filter.mp hx).2.ne (Prod.mk.inj hEq).2
      have hdj2 : Disjoint E2 E2' := Finset.disjoint_left.mpr fun p h1 h2 => by
        obtain ⟨x, hx, rfl⟩ := mem_image.mp h1; obtain ⟨y, _, hEq⟩ := mem_image.mp h2
        exact (mem_filter.mp (mem_erase.mp hx).2).2.ne (Prod.mk.inj hEq).2
      have hdj12 : Disjoint (E1 ∪ E1') (E2 ∪ E2') := Finset.disjoint_left.mpr fun p h1 h2 => by
        rcases mem_union.mp h1 with h1 | h1 <;> rcases mem_union.mp h2 with h2 | h2
        · obtain ⟨_, _, rfl⟩ := mem_image.mp h1; obtain ⟨_, _, hEq⟩ := mem_image.mp h2
          exact huv' (Prod.mk.inj hEq).1.symm
        · obtain ⟨_, _, rfl⟩ := mem_image.mp h1; obtain ⟨y, hy, hEq⟩ := mem_image.mp h2
          exact (mem_erase.mp hy).1 (Prod.mk.inj hEq).1
        · obtain ⟨_, _, rfl⟩ := mem_image.mp h1; obtain ⟨y, hy, hEq⟩ := mem_image.mp h2
          exact (mem_erase.mp hy).1 (Prod.mk.inj hEq).2
        · obtain ⟨_, _, rfl⟩ := mem_image.mp h1; obtain ⟨_, _, hEq⟩ := mem_image.mp h2
          exact huv' (Prod.mk.inj hEq).2.symm
      have hsubO : (E1 ∪ E1') ∪ (E2 ∪ E2') ⊆ (D ×ˢ D).filter fun p => B.Adj p.1 p.2 := by
        intro p hp
        rcases mem_union.mp hp with hp | hp <;> rcases mem_union.mp hp with hp | hp
        · obtain ⟨x, hx, rfl⟩ := mem_image.mp hp; exact mem_filter.mpr ⟨mem_product.mpr ⟨huD, (mem_filter.mp hx).1⟩, (mem_filter.mp hx).2⟩
        · obtain ⟨x, hx, rfl⟩ := mem_image.mp hp; exact mem_filter.mpr ⟨mem_product.mpr ⟨(mem_filter.mp hx).1, huD⟩, (mem_filter.mp hx).2.symm⟩
        · obtain ⟨y, hy, rfl⟩ := mem_image.mp hp; exact mem_filter.mpr ⟨mem_product.mpr ⟨hvD, (mem_filter.mp (mem_erase.mp hy).2).1⟩, (mem_filter.mp (mem_erase.mp hy).2).2⟩
        · obtain ⟨y, hy, rfl⟩ := mem_image.mp hp; exact mem_filter.mpr ⟨mem_product.mpr ⟨(mem_filter.mp (mem_erase.mp hy).2).1, hvD⟩, (mem_filter.mp (mem_erase.mp hy).2).2.symm⟩
      have hc := card_le_card hsubO
      rw [card_union_of_disjoint hdj12, card_union_of_disjoint hdj1, card_union_of_disjoint hdj2,
        hE1_c, hE1'_c, hE2_c, hE2'_c] at hc
      have hpos_v : 1 ≤ degIn B D v.1 := Finset.card_pos.mpr ⟨u.1, hu_in⟩
      unfold orderedEdgesIn at h2B
      unfold degIn at hc hpos_v ⊢
      omega
    -- `deg_G(x, D) + deg_B(x, D) = m - 1` for `x ∈ D`
    have hdeg_D : ∀ x ∈ D, degIn G D x + degIn B D x = m - 1 := fun x hx => by
      have hG : D.filter (G.Adj x) = (D.erase x).filter (G.Adj x) := by
        ext y; simp only [mem_filter, mem_erase]
        exact ⟨fun ⟨hy, h⟩ => ⟨⟨h.ne.symm, hy⟩, h⟩, fun ⟨⟨_, hy⟩, h⟩ => ⟨hy, h⟩⟩
      have hB : D.filter (B.Adj x) = (D.erase x).filter (fun y => ¬ G.Adj x y) := by
        ext y; simp only [mem_filter, mem_erase]
        exact ⟨fun ⟨hy, h⟩ => ⟨⟨h.ne.symm, hy⟩, fun hG' => SimpleGraph.disjoint_left.mp hBdisj x y hG' h⟩,
          fun ⟨⟨hyx, hy⟩, hnG'⟩ => ⟨hy, (hcov x hx y hy hyx.symm).resolve_left hnG'⟩⟩
      unfold degIn; rw [hG, hB, card_filter_add_neg', card_erase_of_mem hx, hD]
    -- `deg_G(u, W) + deg_G(v, W) ≥ 12 - m` (each `w ∈ W` misses at most one of `u, v`)
    have hW_sum : 12 - m ≤ degIn G W u.1 + degIn G W v.1 := by
      have h1 : degIn G W u.1 = ∑ w ∈ W, if G.Adj u.1 w then (1 : ℕ) else 0 := by
        unfold degIn; rw [Finset.sum_boole, Nat.cast_id]
      have h2 : degIn G W v.1 = ∑ w ∈ W, if G.Adj v.1 w then (1 : ℕ) else 0 := by
        unfold degIn; rw [Finset.sum_boole, Nat.cast_id]
      rw [h1, h2, ← Finset.sum_add_distrib, ← hW]
      calc W.card = ∑ _w ∈ W, (1 : ℕ) := by rw [Finset.sum_const, smul_eq_mul, mul_one]
        _ ≤ ∑ w ∈ W, ((if G.Adj u.1 w then 1 else 0) + (if G.Adj v.1 w then 1 else 0)) := by
            refine Finset.sum_le_sum fun w hw => ?_
            by_cases huw : G.Adj u.1 w
            · simp [huw]
            · have hvw : G.Adj v.1 w := by
                by_contra hnvw
                have h2m : 1 < (D.filter fun x => ¬ G.Adj w x).card := Finset.one_lt_card.mpr
                  ⟨u.1, mem_filter.mpr ⟨huD, fun h => huw h.symm⟩,
                   v.1, mem_filter.mpr ⟨hvD, fun h => hnvw h.symm⟩, huv'⟩
                have := hWmiss w hw; omega
              simp [hvw]
    have hsplit_u : degIn G S u.1 = degIn G D u.1 + degIn G W u.1 := by
      unfold degIn; rw [filter_union, card_union_of_disjoint (Finset.disjoint_left.mpr fun x h1 h2 =>
        Finset.disjoint_left.mp hdisj (mem_filter.mp h1).1 (mem_filter.mp h2).1)]
    have hsplit_v : degIn G S v.1 = degIn G D v.1 + degIn G W v.1 := by
      unfold degIn; rw [filter_union, card_union_of_disjoint (Finset.disjoint_left.mpr fun x h1 h2 =>
        Finset.disjoint_left.mp hdisj (mem_filter.mp h1).1 (mem_filter.mp h2).1)]
    have hdu := hdeg_D u.1 huD; have hdv := hdeg_D v.1 hvD
    have hge_u := hdeg_ge u; have hge_v := hdeg_ge v
    have hcl_uv := hcl u v huv hnot
    rcases hm_bound with ⟨rfl, hB1⟩ | ⟨rfl | rfl, hB3⟩ <;> omega
  -- Step 2: every vertex of `S` now has `deg_H ≥ m - 1 ≥ 6`, so `H` is complete!
  have hdeg6 : ∀ u : S, m - 1 ≤ degIn H univ u := fun u => by
    rcases mem_union.mp u.2 with huD | huW
    · have hsub : (D.erase u.1).attach.image (fun x => (⟨x.1, mem_union_left W (erase_subset _ _ x.2)⟩ : S)) ⊆
          univ.filter (H.Adj u) := by
        intro v hv; obtain ⟨x, _, rfl⟩ := mem_image.mp hv
        exact mem_filter.mpr ⟨mem_univ _, hD_clique u _ huD (erase_subset _ _ x.2)
          (fun h => (mem_erase.mp x.2).1 (congrArg Subtype.val h).symm)⟩
      have hc := card_le_card hsub
      rw [card_image_of_injective (f := fun x : (D.erase u.1) => (⟨x.1, mem_union_left W (erase_subset _ _ x.2)⟩ : S)) _
          (fun _ _ h => Subtype.ext (congrArg (Subtype.val : S → V) h)),
        card_attach, card_erase_of_mem huD, hD] at hc
      exact hc
    · have htot := card_filter_add_neg' D (G.Adj u.1)
      have hm1 := hWmiss u.1 huW
      have hD_le : (D.filter (G.Adj u.1)).card ≤ degIn G S u.1 :=
        card_le_card (filter_subset_filter _ subset_union_left)
      have := hdeg_ge u; omega
  apply hnoH
  refine ordinary_ham_complete (n := 12) (by decide) (by rw [Fintype.card_coe, hS]) fun u v huv => ?_
  by_contra hnot
  have h1 := hdeg6 u; have h2 := hdeg6 v; have := hcl u v huv hnot
  rcases hm_bound with ⟨rfl, _⟩ | ⟨rfl | rfl, _⟩ <;> omega

/-! ## Section 2: Unified Quartet Interface, Reusable Core Lemmas, and Five-Label Test (Paper §11.2) -/

/-- Unified quartet-rule predicate on row pool `M` and `4`-set `U` in graph `G`:
    every `j`-pair linear forest (`1 <= j <= 4`, `4 + j <= |M|`) lifts to a spanning bipartite cycle
    in `Sel x (U + Fin j)`. -/
private def QuartetOK {V : Type*} [DecidableEq V] (G : SimpleGraph V) (M U : Finset V) : Prop :=
  ∀ (j : ℕ), 1 ≤ j ∧ j ≤ 4 → 4 + j ≤ M.card →
    ∀ (pair : Fin j → V × V), IsLinearForestPairs M pair →
      ∃ Sel ⊆ M, Sel.card = 4 + j ∧ pairSupp pair ⊆ Sel ∧
        HasBipCycle (fun (x : Sel) (c : U ⊕ Fin j) =>
          match c with
          | Sum.inl y => G.Adj x.1 y.1
          | Sum.inr r => x.1 = (pair r).1 ∨ x.1 = (pair r).2) (4 + j)

private lemma quartetOK_of_total_miss2 {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {M U : Finset V} (hU : U.card = 4)
    (hmiss : ((M ×ˢ U).filter fun p => ¬ G.Adj p.1 p.2).card ≤ 2) :
    QuartetOK G M U := fun _ hj hM _ hlin =>
  cert_aug_elementary_quartet hj hM hU hlin (Or.inl hmiss)

private lemma quartetOK_of_colmiss1_row2 {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {M U : Finset V} (hU : U.card = 4)
    (hcol1 : ∀ y ∈ U, (M.filter fun x => ¬ G.Adj x y).card ≤ 1)
    (hrow2 : ∀ x ∈ M, 2 ≤ (U.filter (G.Adj x)).card) :
    QuartetOK G M U := fun _ hj hM _ hlin =>
  cert_aug_elementary_quartet hj hM hU hlin (Or.inr ⟨hcol1, hrow2⟩)

private lemma quartetOK_of_row3_colmiss2 {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {M U : Finset V} (hU : U.card = 4)
    (hrow3 : ∀ x ∈ M, 3 ≤ (U.filter (G.Adj x)).card)
    (hcol2 : ∀ y ∈ U, (M.filter fun x => ¬ G.Adj x y).card ≤ 2) :
    QuartetOK G M U := fun _ hj hM _ hlin =>
  quartet_cycle_row3_colmiss2 hj hM hU hlin hrow3 hcol2

private lemma quartetOK_of_one_colmiss2 {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {M U : Finset V} (hU : U.card = 4)
    (hrow2 : ∀ x ∈ M, 2 ≤ (U.filter (G.Adj x)).card)
    {p0 : V} (hp0 : p0 ∈ U) (hp0_miss : (M.filter fun x => ¬ G.Adj x p0).card ≤ 2)
    (hoth : ∀ y ∈ U, y ≠ p0 → (M.filter fun x => ¬ G.Adj x y).card ≤ 1) :
    QuartetOK G M U := fun _ hj hM _ hlin =>
  quartet_cycle_one_colmiss2 hj hM hU hlin hrow2 hp0 hp0_miss hoth

/-- Helper invoking `quartet_dummy_cycle_to_c12` directly from `QuartetOK`. -/
private lemma QuartetOK.to_c12 {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {M U : Finset V}
    (hq : QuartetOK G M U) (hU : U.card = 4) (hdisj : Disjoint M U)
    {j : ℕ} (hj : 1 ≤ j ∧ j ≤ 4) (hM : 4 + j ≤ M.card)
    {pair : Fin j → V × V} (hlin : IsLinearForestPairs M pair)
    (realize : Fin j → Option V)
    (hlink : ∀ r : Fin j, realize r = none → G.Adj (pair r).1 (pair r).2)
    (hsup : ∀ (r : Fin j) (w : V), realize r = some w →
      w ∉ M ∧ w ∉ U ∧ G.Adj (pair r).1 w ∧ G.Adj (pair r).2 w)
    (hinj : ∀ (r1 r2 : Fin j) (w : V), realize r1 = some w → realize r2 = some w → r1 = r2)
    (hwt : j + (univ.filter fun r : Fin j => (realize r).isSome).card = 4) :
    cycleGraph 12 ⊑ G := by
  obtain ⟨Sel, hSelM, hSelCard, _, hcyc⟩ := hq j hj hM pair hlin
  refine (quartet_dummy_cycle_to_c12 (G := G) (Sel := Sel) (U := U) (j := j)
    (by omega) (hdisj.mono_left hSelM) (pair := pair) realize hlink
    (fun r w hr => let h := hsup r w hr; ⟨fun hm => h.1 (hSelM hm), h.2.1, h.2.2.1, h.2.2.2⟩)
    hinj (by omega) ?_).2
  convert hcyc using 1
  · funext x c; cases c <;> rfl

/-- Distinct-pair rule (`j = 2`, `|M| >= 6`): two distinct outside vertices cannot send distinct pairs into `M`. -/
private lemma QuartetOK.no_two_distinct_pairs {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {M U : Finset V}
    (hq : QuartetOK G M U) (hU : U.card = 4) (hdisj : Disjoint M U) (hM6 : 6 ≤ M.card)
    (hno : ¬ (cycleGraph 12 ⊑ G))
    {z1 z2 : V} (hz1M : z1 ∉ M) (hz1U : z1 ∉ U) (hz2M : z2 ∉ M) (hz2U : z2 ∉ U) (hz12 : z1 ≠ z2)
    {a1 b1 a2 b2 : V} (ha1 : a1 ∈ M) (hb1 : b1 ∈ M) (ha2 : a2 ∈ M) (hb2 : b2 ∈ M)
    (h1 : a1 ≠ b1) (h2 : a2 ≠ b2)
    (hza1 : G.Adj z1 a1) (hzb1 : G.Adj z1 b1) (hza2 : G.Adj z2 a2) (hzb2 : G.Adj z2 b2) :
    ({a1, b1} : Finset V) = {a2, b2} := by
  by_contra hne
  apply hno
  let pair : Fin 2 → V × V := fun r => if r.val = 0 then (a1, b1) else (a2, b2)
  let real : Fin 2 → Option V := fun r => if r.val = 0 then some z1 else some z2
  refine hq.to_c12 hU hdisj (j := 2) (by omega) (by omega)
    (isLinearForestPairs_two ha1 hb1 ha2 hb2 h1 h2 hne) real
    (fun r h => by fin_cases r <;> simp [real] at h)
    (fun r w h => by
      fin_cases r <;> simp [real] at h <;> subst h
      · exact ⟨hz1M, hz1U, hza1.symm, hzb1.symm⟩
      · exact ⟨hz2M, hz2U, hza2.symm, hzb2.symm⟩)
    (fun r1 r2 w h1' h2' => by
      fin_cases r1 <;> fin_cases r2 <;> simp [real] at h1' h2' ⊢
      · exact (hz12 (h1'.trans h2'.symm)).elim
      · exact (hz12 (h2'.trans h1'.symm)).elim) ?_
  have hall : (univ.filter fun r : Fin 2 => (real r).isSome) = univ :=
    Finset.eq_univ_iff_forall.mpr fun r => mem_filter.mpr ⟨mem_univ r, by fin_cases r <;> simp [real]⟩
  rw [hall, card_univ, Fintype.card_fin]

/-- Degree `>= 3` rule (`j = 2`, `|M| >= 6`): if `z1` has `>= 3` contacts in `M`, any other `z2` has `<= 1`. -/
private lemma QuartetOK.deg3_forces_other_le1 {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {M U : Finset V}
    (hq : QuartetOK G M U) (hU : U.card = 4) (hdisj : Disjoint M U) (hM6 : 6 ≤ M.card)
    (hno : ¬ (cycleGraph 12 ⊑ G))
    {z1 z2 : V} (hz1M : z1 ∉ M) (hz1U : z1 ∉ U) (hz2M : z2 ∉ M) (hz2U : z2 ∉ U) (hz12 : z1 ≠ z2)
    (hd1 : 3 ≤ (M.filter (G.Adj z1)).card) :
    (M.filter (G.Adj z2)).card ≤ 1 := by
  by_contra hgt
  obtain ⟨a2, ha2f, b2, hb2f, h2⟩ := Finset.one_lt_card.mp (by omega : 1 < (M.filter (G.Adj z2)).card)
  obtain ⟨S3, hS3sub, hS3card⟩ := exists_subset_card_eq hd1
  obtain ⟨x, y, z, hxy, hxz, hyz, hS3eq⟩ := Finset.card_eq_three.mp hS3card
  have hx : x ∈ M.filter (G.Adj z1) := hS3sub (hS3eq ▸ by simp)
  have hy : y ∈ M.filter (G.Adj z1) := hS3sub (hS3eq ▸ by simp)
  have hz : z ∈ M.filter (G.Adj z1) := hS3sub (hS3eq ▸ by simp)
  have hEq1 := hq.no_two_distinct_pairs hU hdisj hM6 hno hz1M hz1U hz2M hz2U hz12
    (mem_filter.mp hx).1 (mem_filter.mp hy).1 (mem_filter.mp ha2f).1 (mem_filter.mp hb2f).1
    hxy h2 (mem_filter.mp hx).2 (mem_filter.mp hy).2 (mem_filter.mp ha2f).2 (mem_filter.mp hb2f).2
  have hEq2 := hq.no_two_distinct_pairs hU hdisj hM6 hno hz1M hz1U hz2M hz2U hz12
    (mem_filter.mp hx).1 (mem_filter.mp hz).1 (mem_filter.mp ha2f).1 (mem_filter.mp hb2f).1
    hxz h2 (mem_filter.mp hx).2 (mem_filter.mp hz).2 (mem_filter.mp ha2f).2 (mem_filter.mp hb2f).2
  have hmem : y ∈ ({x, z} : Finset V) := (hEq1.trans hEq2.symm) ▸ mem_insert_of_mem (mem_singleton_self y)
  simp only [mem_insert, mem_singleton] at hmem
  rcases hmem with h | h
  · exact hxy h.symm
  · exact hyz h

/-- Weight-4 `j = 3` rule (`|M| >= 7`): if `z` has `>= 3` contacts in `M`, then `edgeCountIn G M <= 3`,
    and if `z` has `>= 4` contacts in `M`, then `edgeCountIn G M <= 1`. -/
private lemma QuartetOK.deg3_internal_bounds {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {M U : Finset V}
    (hq : QuartetOK G M U) (hU : U.card = 4) (hdisj : Disjoint M U) (hM7 : 7 ≤ M.card)
    (hno : ¬ (cycleGraph 12 ⊑ G))
    {z : V} (hzM : z ∉ M) (hzU : z ∉ U)
    (hd : 3 ≤ (M.filter (G.Adj z)).card) :
    edgeCountIn G M ≤ 3 ∧ (4 ≤ (M.filter (G.Adj z)).card → edgeCountIn G M ≤ 1) := by
  set N := M.filter (G.Adj z)
  have hND : N ⊆ M := filter_subset _ _
  have hno3 : ∀ u1 v1 u2 v2 a b : V, u1 ∈ M → v1 ∈ M → u2 ∈ M → v2 ∈ M → a ∈ N → b ∈ N →
      G.Adj u1 v1 → G.Adj u2 v2 →
      ¬ IsLinearForestPairs M (fun r : Fin 3 =>
        match r.val with | 0 => (u1, v1) | 1 => (u2, v2) | _ => (a, b)) := by
    intro u1 v1 u2 v2 a b _ _ _ _ haN hbN h1 h2 hlin
    apply hno
    let real : Fin 3 → Option V := fun r => if r.val < 2 then none else some z
    refine hq.to_c12 hU hdisj (j := 3) (by omega) (by omega) hlin real
      (fun r h => by fin_cases r <;> simp [real] at h <;> assumption)
      (fun r w h => by
        fin_cases r <;> simp [real] at h
        subst h; exact ⟨hzM, hzU, (mem_filter.mp haN).2.symm, (mem_filter.mp hbN).2.symm⟩)
      (fun r1 r2 w h1' h2' => by fin_cases r1 <;> fin_cases r2 <;> simp [real] at h1' h2' ⊢) ?_
    have hEq : (univ.filter fun r : Fin 3 => (real r).isSome) = {2} := by
      ext r; simp only [mem_filter, mem_univ, true_and, mem_singleton]
      fin_cases r <;> simp [real]
    rw [hEq, card_singleton]
  -- If `edgeCountIn G M >= 2`, then EVERY edge of `G` in `M` must lie inside `N`, AND `N.card = 3`!
  have hge2_forces : 2 ≤ edgeCountIn G M → N.card = 3 ∧ edgeCountIn G M ≤ edgeCountIn G N := by
    intro hge2
    have h4 : 4 ≤ orderedEdgesIn G M := by have := two_mul_edgeCountIn G M; omega
    -- First show ANY two distinct edges lie inside `N` and `N.card = 3`!
    have hpair_in_N : ∀ u1 v1 u2 v2 : V, u1 ∈ M → v1 ∈ M → u2 ∈ M → v2 ∈ M →
        G.Adj u1 v1 → G.Adj u2 v2 → ({u1, v1} : Finset V) ≠ {u2, v2} →
        N.card = 3 ∧ u1 ∈ N ∧ v1 ∈ N ∧ u2 ∈ N ∧ v2 ∈ N := by
      intro u1 v1 u2 v2 hu1 hv1 hu2 hv2 h1 h2 hne
      rcases extend_two_edges_by_pair hND hd hu1 hv1 hu2 hv2 h1.ne h2.ne hne with
        ⟨a, haN, b, hbN, _, hlin⟩ | hok
      · exact (hno3 u1 v1 u2 v2 a b hu1 hv1 hu2 hv2 haN hbN h1 h2 hlin).elim
      · exact hok
    -- Extract one edge `p0` to prove `N.card = 3` and every edge lies in `N`!
    obtain ⟨p0, hp0⟩ := Finset.card_pos.mp (by omega : 0 < orderedEdgesIn G M)
    have hp0_1 : p0.1 ∈ M := (mem_product.mp (mem_filter.mp hp0).1).1
    have hp0_2 : p0.2 ∈ M := (mem_product.mp (mem_filter.mp hp0).1).2
    have h0 : G.Adj p0.1 p0.2 := (mem_filter.mp hp0).2
    have hrem : 0 < (((M ×ˢ M).filter fun p => G.Adj p.1 p.2) \ {(p0.1, p0.2), (p0.2, p0.1)}).card := by
      have hle2 : ({(p0.1, p0.2), (p0.2, p0.1)} : Finset (V × V)).card ≤ 2 := by
        have := card_insert_le (p0.1, p0.2) {(p0.2, p0.1)}; simp at this; omega
      have hs := Finset.le_card_sdiff {(p0.1, p0.2), (p0.2, p0.1)} ((M ×ˢ M).filter fun p => G.Adj p.1 p.2)
      unfold orderedEdgesIn at h4; omega
    obtain ⟨p1, hp1⟩ := Finset.card_pos.mp hrem
    obtain ⟨hp1f, hp1not⟩ := mem_sdiff.mp hp1
    have hp1_1 : p1.1 ∈ M := (mem_product.mp (mem_filter.mp hp1f).1).1
    have hp1_2 : p1.2 ∈ M := (mem_product.mp (mem_filter.mp hp1f).1).2
    have h1 : G.Adj p1.1 p1.2 := (mem_filter.mp hp1f).2
    have hne01 : ({p0.1, p0.2} : Finset V) ≠ {p1.1, p1.2} := fun hEq => by
      have hm1 : p1.1 ∈ ({p0.1, p0.2} : Finset V) := hEq ▸ mem_insert_self _ _
      have hm2 : p1.2 ∈ ({p0.1, p0.2} : Finset V) := hEq ▸ mem_insert_of_mem (mem_singleton_self _)
      simp only [mem_insert, mem_singleton] at hm1 hm2
      rcases hm1 with ha | ha <;> rcases hm2 with hb | hb
      · exact h1.ne (ha.trans hb.symm)
      · exact hp1not (by rw [show p1 = (p0.1, p0.2) from Prod.ext ha hb]; exact mem_insert_self _ _)
      · exact hp1not (by rw [show p1 = (p0.2, p0.1) from Prod.ext ha hb]; exact mem_insert_of_mem (mem_singleton_self _))
      · exact h1.ne (ha.trans hb.symm)
    obtain ⟨hN3, hp01N, hp02N, hp11N, hp12N⟩ := hpair_in_N p0.1 p0.2 p1.1 p1.2 hp0_1 hp0_2 hp1_1 hp1_2 h0 h1 hne01
    refine ⟨hN3, ?_⟩
    have hsubO : ((M ×ˢ M).filter fun p => G.Adj p.1 p.2) ⊆ (N ×ˢ N).filter fun p => G.Adj p.1 p.2 := by
      intro p hp
      obtain ⟨hpm, hadj⟩ := mem_filter.mp hp
      obtain ⟨hu, hv⟩ := mem_product.mp hpm
      by_cases hEq0 : ({p.1, p.2} : Finset V) = {p0.1, p0.2}
      · have h1m : p.1 ∈ ({p0.1, p0.2} : Finset V) := hEq0 ▸ mem_insert_self _ _
        have h2m : p.2 ∈ ({p0.1, p0.2} : Finset V) := hEq0 ▸ mem_insert_of_mem (mem_singleton_self _)
        simp only [mem_insert, mem_singleton] at h1m h2m
        exact mem_filter.mpr ⟨mem_product.mpr ⟨by rcases h1m with h | h <;> rw [h] <;> assumption,
          by rcases h2m with h | h <;> rw [h] <;> assumption⟩, hadj⟩
      · obtain ⟨_, huN, hvN, _, _⟩ := hpair_in_N p.1 p.2 p0.1 p0.2 hu hv hp0_1 hp0_2 hadj h0 hEq0
        exact mem_filter.mpr ⟨mem_product.mpr ⟨huN, hvN⟩, hadj⟩
    have h2M := two_mul_edgeCountIn G M
    have h2N := two_mul_edgeCountIn G N
    have hc := card_le_card hsubO
    unfold orderedEdgesIn at h2M h2N; omega
  constructor
  · by_cases hge2 : 2 ≤ edgeCountIn G M
    · obtain ⟨hN3, hle⟩ := hge2_forces hge2
      have hch := edgeCountIn_le_choose_two G N; rw [hN3] at hch; omega
    · omega
  · intro hd4
    by_contra hgt
    obtain ⟨hN3, _⟩ := hge2_forces (by omega)
    omega

/-- Pair-deletion corollary of `QuartetOK` (`|M| >= 7`, `j = 3`). -/
private lemma QuartetOK.pair_delete_leaves_le1 {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {M U : Finset V}
    (hq : QuartetOK G M U) (hU : U.card = 4) (hdisj : Disjoint M U) (hM7 : 7 ≤ M.card)
    (hno : ¬ (cycleGraph 12 ⊑ G))
    {z a b : V} (hzM : z ∉ M) (hzU : z ∉ U) (ha : a ∈ M) (hb : b ∈ M) (hab : a ≠ b)
    (hza : G.Adj z a) (hzb : G.Adj z b) :
    edgeCountIn G (M.erase a) ≤ 1 ∨ edgeCountIn G (M.erase b) ≤ 1 := by
  refine delete_one_of_pair_leaves_le_one ha hb hab fun u1 v1 u2 v2 _ _ _ _ h1 h2 _ hlin => ?_
  apply hno
  let real : Fin 3 → Option V := fun r => if r.val < 2 then none else some z
  refine hq.to_c12 hU hdisj (j := 3) (by omega) (by omega) hlin real
    (fun r h => by fin_cases r <;> simp [real] at h <;> assumption)
    (fun r w h => by
      fin_cases r <;> simp [real] at h
      subst h; exact ⟨hzM, hzU, hza.symm, hzb.symm⟩)
    (fun r1 r2 w h1' h2' => by fin_cases r1 <;> fin_cases r2 <;> simp [real] at h1' h2' ⊢) ?_
  have hEq : (univ.filter fun r : Fin 3 => (real r).isSome) = {2} := by
    ext r; simp only [mem_filter, mem_univ, true_and, mem_singleton]
    fin_cases r <;> simp [real]
  rw [hEq, card_singleton]

/-- Eight-vertex edge bound corollary of `QuartetOK` (`|M| = 8`, `j = 4`). -/
private lemma QuartetOK.eight_edges_le8 {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {M U : Finset V}
    (hq : QuartetOK G M U) (hU : U.card = 4) (hdisj : Disjoint M U) (hM8 : M.card = 8)
    (hno : ¬ (cycleGraph 12 ⊑ G)) :
    edgeCountIn G M ≤ 8 := by
  refine eight_vert_no_four_linear_forest_edges_le_eight hM8 fun pair hlink hlin => ?_
  apply hno
  refine hq.to_c12 hU hdisj (j := 4) (by omega) (by omega) hlin (fun _ => none)
    (fun r _ => hlink r) (fun _ _ h => by cases h) (fun _ _ _ h => by cases h) (by simp)

/-- **Reusable Core Lemma A (Paper §11.2 lines 3704-3708, reused in §11.3):**
    Given `5`-set `P ⊆ Labs`, `H ⊆ Rows` (`|H| >= 6`), `Y = Rows \ H` with `Y` having `>= 4`
    blue contacts in `P`, red `Q`-to-`H` degree `<= 1`, red `K ∩ Y`-to-`H` degree `<= 1`, and
    (when `|K ∩ H| >= 7`) red `K ∩ H`-internal degree `<= 2`, deduce `|K ∩ H| <= 3`. -/
private theorem aug_core_KH_le_three {V : Type*} [Fintype V] [DecidableEq V]
    {R B : SimpleGraph V} {Labs Rows K : Finset V}
    (ctx : AugCtx R B Labs Rows K)
    {P H : Finset V} (hPLabs : P ⊆ Labs) (hP : P.card = 5)
    (hHRows : H ⊆ Rows) (hH6 : 6 ≤ H.card)
    (hY_B : ∀ y ∈ Rows \ H, 4 ≤ (P.filter (B.Adj y)).card)
    (hQ_R : ∀ q ∈ Labs \ P, (H.filter (R.Adj q)).card ≤ 1)
    (hKY_R : ∀ y ∈ K \ H, (H.filter (R.Adj y)).card ≤ 1)
    (hKH_R : 7 ≤ (K ∩ H).card → ∀ x ∈ K ∩ H, ((K ∩ H).filter (R.Adj x)).card ≤ 2) :
    (K ∩ H).card ≤ 3 := by
  let Q := Labs \ P
  have hQcard : Q.card = 3 := by rw [card_sdiff_of_subset hPLabs, ctx.hLabs, hP]
  have hQLabs : Q ⊆ Labs := sdiff_subset
  have hdisj_PQ : Disjoint P Q := disjoint_sdiff
  have hdisj_KQ : Disjoint K Q := (ctx.hdisj.mono hQLabs ctx.hKRows).symm
  -- Total red edges between `Q` and `H` is `<= 3`, so at most ONE row in `K ∩ H` sees `< 2` blue labels in `Q`!
  have hlowQ_le1 : ((K ∩ H).filter fun x => (Q.filter (B.Adj x)).card < 2).card ≤ 1 := by
    by_contra hgt
    obtain ⟨x1, hx1f, x2, hx2f, hx12⟩ := Finset.one_lt_card.mp
      (by omega : 1 < ((K ∩ H).filter fun x => (Q.filter (B.Adj x)).card < 2).card)
    have hx1H : x1 ∈ H := (mem_inter.mp (mem_filter.mp hx1f).1).2
    have hx2H : x2 ∈ H := (mem_inter.mp (mem_filter.mp hx2f).1).2
    have hr1 : 2 ≤ (Q.filter (R.Adj x1)).card := by
      have := ctx.deg_R_add_B_labs hQLabs (hHRows hx1H); have := (mem_filter.mp hx1f).2; omega
    have hr2 : 2 ≤ (Q.filter (R.Adj x2)).card := by
      have := ctx.deg_R_add_B_labs hQLabs (hHRows hx2H); have := (mem_filter.mp hx2f).2; omega
    have hsum_le3 : ∑ q ∈ Q, (H.filter (R.Adj q)).card ≤ 3 :=
      (Finset.sum_le_sum fun q hq => hQ_R q hq).trans (by rw [Finset.sum_const, hQcard, smul_eq_mul, mul_one])
    have hsum_ge4 : 4 ≤ ∑ q ∈ Q, (H.filter (R.Adj q)).card := by
      have hcomm : ∑ q ∈ Q, (({x1, x2} : Finset V).filter (R.Adj q)).card =
          ∑ x ∈ ({x1, x2} : Finset V), (Q.filter (R.Adj x)).card := by
        simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun q _ => by rw [R.adj_comm]
      calc 4 ≤ (Q.filter (R.Adj x1)).card + (Q.filter (R.Adj x2)).card := by omega
        _ = ∑ x ∈ ({x1, x2} : Finset V), (Q.filter (R.Adj x)).card := by rw [sum_pair hx12]
        _ = ∑ q ∈ Q, (({x1, x2} : Finset V).filter (R.Adj q)).card := hcomm.symm
        _ ≤ ∑ q ∈ Q, (H.filter (R.Adj q)).card := Finset.sum_le_sum fun q _ =>
            card_le_card (filter_subset_filter _ (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption))
    omega
  by_contra hgt3
  by_cases hs7 : 7 ≤ (K ∩ H).card
  · -- Case `s >= 7`: ordinary blue closure on `K ∪ Q` (`|K ∪ Q| = 12`)!
    apply ctx.hnoB
    have hKQ12 : (K ∪ Q).card = 12 := by rw [card_union_of_disjoint hdisj_KQ, ctx.hKcard, hQcard]
    have hQ_deg6 : ∀ q ∈ Q, 6 ≤ degIn B (K ∪ Q) q := fun q hq => by
      have hsub : (K ∩ H).filter (B.Adj q) ⊆ (K ∪ Q).filter (B.Adj q) :=
        filter_subset_filter _ (inter_subset_left.trans subset_union_left)
      have hR1 : ((K ∩ H).filter (R.Adj q)).card ≤ 1 :=
        (card_le_card (filter_subset_filter _ inter_subset_right)).trans (hQ_R q hq)
      have htot := ctx.deg_R_add_B_rows (S := K ∩ H) (inter_subset_right.trans hHRows) (hQLabs hq)
      have := card_le_card hsub; unfold degIn; omega
    have hKY_deg6 : ∀ y ∈ K \ H, 6 ≤ degIn B (K ∪ Q) y := fun y hy => by
      have hsub : (K ∩ H).filter (B.Adj y) ⊆ (K ∪ Q).filter (B.Adj y) :=
        filter_subset_filter _ (inter_subset_left.trans subset_union_left)
      have hR1 : ((K ∩ H).filter (R.Adj y)).card ≤ 1 :=
        (card_le_card (filter_subset_filter _ inter_subset_right)).trans (hKY_R y hy)
      have htot := ctx.deg_R_add_B_K_disj inter_subset_left (mem_sdiff.mp hy).1
        (fun hm => (mem_sdiff.mp hy).2 (mem_inter.mp hm).2)
      have := card_le_card hsub; unfold degIn; omega
    have hKH_deg4 : ∀ x ∈ K ∩ H, 4 ≤ degIn B (K ∩ H) x := fun x hx => by
      have htot := ctx.deg_R_add_B_K_mem inter_subset_left hx
      have hR2 := hKH_R hs7 x hx
      unfold degIn; omega
    have hKH_split : ∀ x ∈ K ∩ H, degIn B (K ∩ H) x + (Q.filter (B.Adj x)).card ≤ degIn B (K ∪ Q) x := fun x _ => by
      have hdj : Disjoint ((K ∩ H).filter (B.Adj x)) (Q.filter (B.Adj x)) :=
        Finset.disjoint_left.mpr fun v h1 h2 =>
          Finset.disjoint_left.mp hdisj_KQ (mem_inter.mp (mem_filter.mp h1).1).1 (mem_filter.mp h2).1
      rw [degIn, degIn, ← card_union_of_disjoint hdj]
      exact card_le_card (union_subset (filter_subset_filter _ (inter_subset_left.trans subset_union_left))
        (filter_subset_filter _ subset_union_right))
    -- Pick the unique possible low vertex `x0 ∈ K ∪ Q`
    have hex0 : ∃ x0 ∈ K ∪ Q, 4 ≤ degIn B (K ∪ Q) x0 ∧ ∀ u ∈ K ∪ Q, u ≠ x0 → 6 ≤ degIn B (K ∪ Q) u := by
      by_cases hne : ((K ∩ H).filter fun x => (Q.filter (B.Adj x)).card < 2).Nonempty
      · obtain ⟨x0, hx0f⟩ := hne
        have hx0KH := (mem_filter.mp hx0f).1
        refine ⟨x0, mem_union_left Q (mem_inter.mp hx0KH).1, ?_, fun u hu hu0 => ?_⟩
        · have := hKH_deg4 x0 hx0KH; have := hKH_split x0 hx0KH; omega
        · rcases mem_union.mp hu with huK | huQ
          · by_cases huH : u ∈ H
            · have huKH : u ∈ K ∩ H := mem_inter.mpr ⟨huK, huH⟩
              have hQ2 : 2 ≤ (Q.filter (B.Adj u)).card := by
                by_contra hlt
                have h2 := Finset.one_lt_card.mpr ⟨u, mem_filter.mpr ⟨huKH, by omega⟩, x0, hx0f, hu0⟩
                omega
              have := hKH_deg4 u huKH; have := hKH_split u huKH; omega
            · exact hKY_deg6 u (mem_sdiff.mpr ⟨huK, huH⟩)
          · exact hQ_deg6 u huQ
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        obtain ⟨x0, hx0⟩ := Finset.card_pos.mp (by omega : 0 < (K ∪ Q).card)
        have hall6 : ∀ u ∈ K ∪ Q, 6 ≤ degIn B (K ∪ Q) u := fun u hu => by
          rcases mem_union.mp hu with huK | huQ
          · by_cases huH : u ∈ H
            · have huKH : u ∈ K ∩ H := mem_inter.mpr ⟨huK, huH⟩
              have hQ2 : 2 ≤ (Q.filter (B.Adj u)).card := by
                by_contra hlt
                have hm : u ∈ (K ∩ H).filter fun x => (Q.filter (B.Adj x)).card < 2 := mem_filter.mpr ⟨huKH, by omega⟩
                rw [hne] at hm; exact notMem_empty _ hm
              have := hKH_deg4 u huKH; have := hKH_split u huKH; omega
            · exact hKY_deg6 u (mem_sdiff.mpr ⟨huK, huH⟩)
          · exact hQ_deg6 u huQ
        exact ⟨x0, hx0, (by omega : 4 ≤ 6).trans (hall6 x0 hx0), fun u hu _ => hall6 u hu⟩
    exact ordinary_closure_one_low_deg4 hKQ12 hex0
  · -- Case `4 <= s <= 6`: explicit 12-cycle in `B`!
    apply ctx.hnoB
    have hKY_card : 3 ≤ (K \ H).card := by
      have hsp := card_sdiff_add_card_inter K H; rw [ctx.hKcard] at hsp; omega
    obtain ⟨S3, hS3sub, hS3c⟩ := exists_subset_card_eq hKY_card
    obtain ⟨y1, y2, y3, hy12, hy13, hy23, hS3eq⟩ := Finset.card_eq_three.mp hS3c
    have hy1 : y1 ∈ K \ H := hS3sub (hS3eq ▸ by simp)
    have hy2 : y2 ∈ K \ H := hS3sub (hS3eq ▸ by simp)
    have hy3 : y3 ∈ K \ H := hS3sub (hS3eq ▸ by simp)
    -- `Hgood = {h ∈ K ∩ H : 2 <= deg_B(h, Q)}` has size `>= 3`!
    set Hgood := (K ∩ H).filter fun x => 2 ≤ (Q.filter (B.Adj x)).card
    have hHgood3 : 3 ≤ Hgood.card := by
      have htot := card_filter_add_neg' (K ∩ H) (fun x => 2 ≤ (Q.filter (B.Adj x)).card)
      have hneg : ((K ∩ H).filter fun x => ¬ 2 ≤ (Q.filter (B.Adj x)).card) =
          (K ∩ H).filter fun x => (Q.filter (B.Adj x)).card < 2 := by
        ext x; simp only [mem_filter, not_le]
      rw [hneg] at htot; change Hgood.card + _ = _ at htot; omega
    -- Choose disjoint blue links `(y1, h1)` and `(y2, h2)` into `Hgood`!
    have hy1_deg : 2 ≤ (Hgood.filter (B.Adj y1)).card := by
      have hR1 : (Hgood.filter (R.Adj y1)).card ≤ 1 :=
        (card_le_card (filter_subset_filter _ ((filter_subset _ _).trans inter_subset_right))).trans (hKY_R y1 hy1)
      have htot := ctx.deg_R_add_B_K_disj (S := Hgood) ((filter_subset _ _).trans inter_subset_left) (mem_sdiff.mp hy1).1
        (fun hm => (mem_sdiff.mp hy1).2 (mem_inter.mp (mem_filter.mp hm).1).2)
      omega
    obtain ⟨h1, hh1f⟩ := Finset.card_pos.mp (by omega : 0 < (Hgood.filter (B.Adj y1)).card)
    have hh1G := (mem_filter.mp hh1f).1; have hBy1h1 := (mem_filter.mp hh1f).2
    have hy2_deg : 2 ≤ (Hgood.filter (B.Adj y2)).card := by
      have hR1 : (Hgood.filter (R.Adj y2)).card ≤ 1 :=
        (card_le_card (filter_subset_filter _ ((filter_subset _ _).trans inter_subset_right))).trans (hKY_R y2 hy2)
      have htot := ctx.deg_R_add_B_K_disj (S := Hgood) ((filter_subset _ _).trans inter_subset_left) (mem_sdiff.mp hy2).1
        (fun hm => (mem_sdiff.mp hy2).2 (mem_inter.mp (mem_filter.mp hm).1).2)
      omega
    have hh2_pos : 0 < ((Hgood.filter (B.Adj y2)).erase h1).card := by
      have := Finset.pred_card_le_card_erase (s := Hgood.filter (B.Adj y2)) (a := h1); omega
    obtain ⟨h2, hh2e⟩ := Finset.card_pos.mp hh2_pos
    have hh21 : h2 ≠ h1 := (mem_erase.mp hh2e).1
    have hh2G := (mem_filter.mp (mem_erase.mp hh2e).2).1
    have hBy2h2 := (mem_filter.mp (mem_erase.mp hh2e).2).2
    have hh1H : h1 ∈ H := (mem_inter.mp (mem_filter.mp hh1G).1).2
    have hh2H : h2 ∈ H := (mem_inter.mp (mem_filter.mp hh2G).1).2
    -- Pick distinct blue `q1, q3 ∈ Q` for `h1, h2` and let `q2` be the remaining label of `Q`!
    have hq1_pos : 0 < (Q.filter (B.Adj h1)).card := by have := (mem_filter.mp hh1G).2; omega
    obtain ⟨q1, hq1f⟩ := Finset.card_pos.mp hq1_pos
    have hq1Q := (mem_filter.mp hq1f).1; have hBh1q1 := (mem_filter.mp hq1f).2
    have hq3_pos : 0 < ((Q.filter (B.Adj h2)).erase q1).card := by
      have := Finset.pred_card_le_card_erase (s := Q.filter (B.Adj h2)) (a := q1)
      have := (mem_filter.mp hh2G).2; omega
    obtain ⟨q3, hq3e⟩ := Finset.card_pos.mp hq3_pos
    have hq31 : q3 ≠ q1 := (mem_erase.mp hq3e).1
    have hq3Q := (mem_filter.mp (mem_erase.mp hq3e).2).1
    have hBh2q3 := (mem_filter.mp (mem_erase.mp hq3e).2).2
    have hq2_card : ((Q.erase q1).erase q3).card = 1 := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hq31, hq3Q⟩), card_erase_of_mem hq1Q, hQcard]
    obtain ⟨q2, hq2eq⟩ := Finset.card_eq_one.mp hq2_card
    have hq2m : q2 ∈ (Q.erase q1).erase q3 := hq2eq ▸ mem_singleton_self q2
    have hq23 : q2 ≠ q3 := (mem_erase.mp hq2m).1
    have hq21 : q2 ≠ q1 := (mem_erase.mp (mem_erase.mp hq2m).2).1
    have hq2Q : q2 ∈ Q := (mem_erase.mp (mem_erase.mp hq2m).2).2
    -- Pick fresh `u1, u2 ∈ (H.erase h1).erase h2` filling `(q1, q2)` and `(q2, q3)` in blue!
    let Hrem := (H.erase h1).erase h2
    have hHrem4 : 4 ≤ Hrem.card := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hh21, hh2H⟩), card_erase_of_mem hh1H]; omega
    have hu1_pos : 0 < (Hrem.filter fun u => B.Adj u q1 ∧ B.Adj u q2).card := by
      have hbad : (Hrem.filter fun u => ¬ (B.Adj u q1 ∧ B.Adj u q2)).card ≤ 2 := by
        have hsub : (Hrem.filter fun u => ¬ (B.Adj u q1 ∧ B.Adj u q2)) ⊆
            (H.filter (R.Adj q1)) ∪ (H.filter (R.Adj q2)) := fun u hu => by
          obtain ⟨huR, hnot⟩ := mem_filter.mp hu
          have huH : u ∈ H := erase_subset _ _ (erase_subset _ _ huR)
          by_cases hb1 : B.Adj u q1
          · have hnb2 : ¬ B.Adj u q2 := fun hb2 => hnot ⟨hb1, hb2⟩
            exact mem_union_right _ (mem_filter.mpr ⟨huH, ((ctx.cross_B_iff_not_R (hQLabs hq2Q) (hHRows huH)).not.mp hnb2 |> not_not.mp).symm⟩)
          · exact mem_union_left _ (mem_filter.mpr ⟨huH, ((ctx.cross_B_iff_not_R (hQLabs hq1Q) (hHRows huH)).not.mp hb1 |> not_not.mp).symm⟩)
        exact (card_le_card hsub).trans ((card_union_le _ _).trans (by have := hQ_R q1 hq1Q; have := hQ_R q2 hq2Q; omega))
      have htot := card_filter_add_neg' Hrem (fun u => B.Adj u q1 ∧ B.Adj u q2)
      omega
    obtain ⟨u1, hu1f⟩ := Finset.card_pos.mp hu1_pos
    have hu1R := (mem_filter.mp hu1f).1
    have ⟨hBu1q1, hBu1q2⟩ := (mem_filter.mp hu1f).2
    have hu2_pos : 0 < ((Hrem.erase u1).filter fun u => B.Adj u q2 ∧ B.Adj u q3).card := by
      have hbad : ((Hrem.erase u1).filter fun u => ¬ (B.Adj u q2 ∧ B.Adj u q3)).card ≤ 2 := by
        have hsub : ((Hrem.erase u1).filter fun u => ¬ (B.Adj u q2 ∧ B.Adj u q3)) ⊆
            (H.filter (R.Adj q2)) ∪ (H.filter (R.Adj q3)) := fun u hu => by
          obtain ⟨huR, hnot⟩ := mem_filter.mp hu
          have huH : u ∈ H := erase_subset _ _ (erase_subset _ _ (erase_subset _ _ huR))
          by_cases hb2 : B.Adj u q2
          · have hnb3 : ¬ B.Adj u q3 := fun hb3 => hnot ⟨hb2, hb3⟩
            exact mem_union_right _ (mem_filter.mpr ⟨huH, ((ctx.cross_B_iff_not_R (hQLabs hq3Q) (hHRows huH)).not.mp hnb3 |> not_not.mp).symm⟩)
          · exact mem_union_left _ (mem_filter.mpr ⟨huH, ((ctx.cross_B_iff_not_R (hQLabs hq2Q) (hHRows huH)).not.mp hb2 |> not_not.mp).symm⟩)
        exact (card_le_card hsub).trans ((card_union_le _ _).trans (by have := hQ_R q2 hq2Q; have := hQ_R q3 hq3Q; omega))
      have htot := card_filter_add_neg' (Hrem.erase u1) (fun u => B.Adj u q2 ∧ B.Adj u q3)
      rw [card_erase_of_mem hu1R] at htot; omega
    obtain ⟨u2, hu2f⟩ := Finset.card_pos.mp hu2_pos
    have hu2R := (mem_filter.mp hu2f).1
    have ⟨hBu2q2, hBu2q3⟩ := (mem_filter.mp hu2f).2
    -- Pick distinct `p1, p2 ∈ P` with `y1 - p1 - y3 - p2 - y2` in blue!
    have hy_in_Y : ∀ y ∈ K \ H, y ∈ Rows \ H := fun y hy => mem_sdiff.mpr ⟨ctx.hKRows (mem_sdiff.mp hy).1, (mem_sdiff.mp hy).2⟩
    have hp1_pos : 0 < (P.filter fun p => B.Adj y1 p ∧ B.Adj y3 p).card := by
      have hbad : (P.filter fun p => ¬ (B.Adj y1 p ∧ B.Adj y3 p)).card ≤ 2 := by
        have hsub : (P.filter fun p => ¬ (B.Adj y1 p ∧ B.Adj y3 p)) ⊆
            (P.filter fun p => ¬ B.Adj y1 p) ∪ (P.filter fun p => ¬ B.Adj y3 p) := fun p hp => by
          obtain ⟨hpP, hnot⟩ := mem_filter.mp hp
          by_cases h : B.Adj y1 p
          · exact mem_union_right _ (mem_filter.mpr ⟨hpP, fun h3 => hnot ⟨h, h3⟩⟩)
          · exact mem_union_left _ (mem_filter.mpr ⟨hpP, h⟩)
        have h1m : (P.filter fun p => ¬ B.Adj y1 p).card ≤ 1 := by
          have := card_filter_add_neg' P (B.Adj y1); have := hY_B y1 (hy_in_Y y1 hy1); omega
        have h3m : (P.filter fun p => ¬ B.Adj y3 p).card ≤ 1 := by
          have := card_filter_add_neg' P (B.Adj y3); have := hY_B y3 (hy_in_Y y3 hy3); omega
        exact (card_le_card hsub).trans ((card_union_le _ _).trans (by omega))
      have htot := card_filter_add_neg' P (fun p => B.Adj y1 p ∧ B.Adj y3 p); omega
    obtain ⟨p1, hp1f⟩ := Finset.card_pos.mp hp1_pos
    have hp1P := (mem_filter.mp hp1f).1; have ⟨hBy1p1, hBy3p1⟩ := (mem_filter.mp hp1f).2
    have hp2_pos : 0 < ((P.erase p1).filter fun p => B.Adj y3 p ∧ B.Adj y2 p).card := by
      have hbad : ((P.erase p1).filter fun p => ¬ (B.Adj y3 p ∧ B.Adj y2 p)).card ≤ 2 := by
        have hsub : ((P.erase p1).filter fun p => ¬ (B.Adj y3 p ∧ B.Adj y2 p)) ⊆
            (P.filter fun p => ¬ B.Adj y3 p) ∪ (P.filter fun p => ¬ B.Adj y2 p) := fun p hp => by
          obtain ⟨hpP, hnot⟩ := mem_filter.mp hp
          by_cases h : B.Adj y3 p
          · exact mem_union_right _ (mem_filter.mpr ⟨erase_subset _ _ hpP, fun h2 => hnot ⟨h, h2⟩⟩)
          · exact mem_union_left _ (mem_filter.mpr ⟨erase_subset _ _ hpP, h⟩)
        have h3m : (P.filter fun p => ¬ B.Adj y3 p).card ≤ 1 := by
          have := card_filter_add_neg' P (B.Adj y3); have := hY_B y3 (hy_in_Y y3 hy3); omega
        have h2m : (P.filter fun p => ¬ B.Adj y2 p).card ≤ 1 := by
          have := card_filter_add_neg' P (B.Adj y2); have := hY_B y2 (hy_in_Y y2 hy2); omega
        exact (card_le_card hsub).trans ((card_union_le _ _).trans (by omega))
      have htot := card_filter_add_neg' (P.erase p1) (fun p => B.Adj y3 p ∧ B.Adj y2 p)
      rw [card_erase_of_mem hp1P] at htot; omega
    obtain ⟨p2, hp2f⟩ := Finset.card_pos.mp hp2_pos
    have hp21 : p2 ≠ p1 := (mem_erase.mp (mem_filter.mp hp2f).1).1
    have hp2P : p2 ∈ P := (mem_erase.mp (mem_filter.mp hp2f).1).2
    have ⟨hBy3p2, hBy2p2⟩ := (mem_filter.mp hp2f).2
    -- Assemble the 12-cycle `y1 - h1 - q1 - u1 - q2 - u2 - q3 - h2 - y2 - p2 - y3 - p1 - y1`!
    have hu1H : u1 ∈ H := erase_subset _ _ (erase_subset _ _ hu1R)
    have hu2H : u2 ∈ H := erase_subset _ _ (erase_subset _ _ (erase_subset _ _ hu2R))
    have hne_HY : ∀ x ∈ H, ∀ y ∈ K \ H, x ≠ y := fun x hx y hy h => (mem_sdiff.mp hy).2 (h ▸ hx)
    have hne_LR : ∀ a ∈ Labs, ∀ r ∈ Rows, a ≠ r := fun a ha r hr h => Finset.disjoint_left.mp ctx.hdisj ha (h ▸ hr)
    have hne_PQ : ∀ a ∈ P, ∀ b ∈ Q, a ≠ b := fun a ha b hb h => Finset.disjoint_left.mp hdisj_PQ ha (h ▸ hb)
    have hu1h2 : u1 ≠ h2 := (mem_erase.mp hu1R).1
    have hu1h1 : u1 ≠ h1 := (mem_erase.mp (mem_erase.mp hu1R).2).1
    have hu2u1 : u2 ≠ u1 := (mem_erase.mp hu2R).1
    have hu2h2 : u2 ≠ h2 := (mem_erase.mp (mem_erase.mp hu2R).2).1
    have hu2h1 : u2 ≠ h1 := (mem_erase.mp (mem_erase.mp (mem_erase.mp hu2R).2).2).1
    refine cycle12_of_12 y1 h1 q1 u1 q2 u2 q3 h2 y2 p2 y3 p1 ?_
      hBy1h1 hBh1q1 hBu1q1.symm hBu1q2 hBu2q2.symm hBu2q3 hBh2q3.symm hBy2h2.symm hBy2p2 hBy3p2.symm hBy3p1 hBy1p1.symm
    have hRow_ne : ∀ r ∈ Rows, ∀ l ∈ Labs, r ≠ l := fun r hr l hl => (hne_LR l hl r hr).symm
    have hY_ne_H : ∀ y ∈ K \ H, ∀ x ∈ H, y ≠ x := fun y hy x hx => (hne_HY x hx y hy).symm
    have hy1R : y1 ∈ Rows := ctx.hKRows (mem_sdiff.mp hy1).1
    have hy2R : y2 ∈ Rows := ctx.hKRows (mem_sdiff.mp hy2).1
    have hy3R : y3 ∈ Rows := ctx.hKRows (mem_sdiff.mp hy3).1
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
    refine ⟨⟨hY_ne_H y1 hy1 h1 hh1H, hRow_ne y1 hy1R q1 (hQLabs hq1Q), hY_ne_H y1 hy1 u1 hu1H,
      hRow_ne y1 hy1R q2 (hQLabs hq2Q), hY_ne_H y1 hy1 u2 hu2H, hRow_ne y1 hy1R q3 (hQLabs hq3Q),
      hY_ne_H y1 hy1 h2 hh2H, hy12, hRow_ne y1 hy1R p2 (hPLabs hp2P), hy13, hRow_ne y1 hy1R p1 (hPLabs hp1P)⟩,
      ⟨hRow_ne h1 (hHRows hh1H) q1 (hQLabs hq1Q), hu1h1.symm, hRow_ne h1 (hHRows hh1H) q2 (hQLabs hq2Q),
      hu2h1.symm, hRow_ne h1 (hHRows hh1H) q3 (hQLabs hq3Q), hh21.symm, hne_HY h1 hh1H y2 hy2,
      hRow_ne h1 (hHRows hh1H) p2 (hPLabs hp2P), hne_HY h1 hh1H y3 hy3, hRow_ne h1 (hHRows hh1H) p1 (hPLabs hp1P)⟩,
      ⟨hne_LR q1 (hQLabs hq1Q) u1 (hHRows hu1H), hq21.symm, hne_LR q1 (hQLabs hq1Q) u2 (hHRows hu2H),
      hq31.symm, hne_LR q1 (hQLabs hq1Q) h2 (hHRows hh2H), hne_LR q1 (hQLabs hq1Q) y2 hy2R,
      (hne_PQ p2 hp2P q1 hq1Q).symm, hne_LR q1 (hQLabs hq1Q) y3 hy3R, (hne_PQ p1 hp1P q1 hq1Q).symm⟩,
      ⟨hRow_ne u1 (hHRows hu1H) q2 (hQLabs hq2Q), hu2u1.symm, hRow_ne u1 (hHRows hu1H) q3 (hQLabs hq3Q),
      hu1h2, hne_HY u1 hu1H y2 hy2, hRow_ne u1 (hHRows hu1H) p2 (hPLabs hp2P), hne_HY u1 hu1H y3 hy3,
      hRow_ne u1 (hHRows hu1H) p1 (hPLabs hp1P)⟩,
      ⟨hne_LR q2 (hQLabs hq2Q) u2 (hHRows hu2H), hq23, hne_LR q2 (hQLabs hq2Q) h2 (hHRows hh2H),
      hne_LR q2 (hQLabs hq2Q) y2 hy2R, (hne_PQ p2 hp2P q2 hq2Q).symm, hne_LR q2 (hQLabs hq2Q) y3 hy3R,
      (hne_PQ p1 hp1P q2 hq2Q).symm⟩,
      ⟨hRow_ne u2 (hHRows hu2H) q3 (hQLabs hq3Q), hu2h2, hne_HY u2 hu2H y2 hy2,
      hRow_ne u2 (hHRows hu2H) p2 (hPLabs hp2P), hne_HY u2 hu2H y3 hy3, hRow_ne u2 (hHRows hu2H) p1 (hPLabs hp1P)⟩,
      ⟨hne_LR q3 (hQLabs hq3Q) h2 (hHRows hh2H), hne_LR q3 (hQLabs hq3Q) y2 hy2R,
      (hne_PQ p2 hp2P q3 hq3Q).symm, hne_LR q3 (hQLabs hq3Q) y3 hy3R, (hne_PQ p1 hp1P q3 hq3Q).symm⟩,
      ⟨hne_HY h2 hh2H y2 hy2, hRow_ne h2 (hHRows hh2H) p2 (hPLabs hp2P), hne_HY h2 hh2H y3 hy3,
      hRow_ne h2 (hHRows hh2H) p1 (hPLabs hp1P)⟩,
      ⟨hRow_ne y2 hy2R p2 (hPLabs hp2P), hy23, hRow_ne y2 hy2R p1 (hPLabs hp1P)⟩,
      ⟨hne_LR p2 (hPLabs hp2P) y3 hy3R, hp21⟩,
      ⟨hRow_ne y3 hy3R p1 (hPLabs hp1P), by simp⟩⟩

/-- **Reusable Core Lemma B (Paper §11.2 lines 3710-3721, reused in §11.3):**
    Given `5`-set `P ⊆ Labs`, `H ⊆ Rows` with `|K ∩ H| <= 3` (`D = K \ H`, `n = |D| >= 6`),
    every row of `D` seeing `>= 4` of `P` in blue and having `<= 1` red link to `K ∩ H`,
    and some `p ∈ P` seeing `<= 2` of `D` in blue, derive `False`. -/
private theorem aug_core_low_label_false {V : Type*} [Fintype V] [DecidableEq V]
    {R B : SimpleGraph V} {Labs Rows K : Finset V}
    (ctx : AugCtx R B Labs Rows K)
    {P H : Finset V} (hPLabs : P ⊆ Labs) (hP : P.card = 5)
    (hKH3 : (K ∩ H).card ≤ 3)
    (hD_B : ∀ y ∈ K \ H, 4 ≤ (P.filter (B.Adj y)).card)
    (hD_R : ∀ y ∈ K \ H, ((K ∩ H).filter (R.Adj y)).card ≤ 1)
    {p : V} (hpP : p ∈ P) (hp_low : ((K \ H).filter (B.Adj p)).card ≤ 2) :
    False := by
  set D := K \ H
  let n := D.card
  have hsp : n + (K ∩ H).card = 9 := by
    have := card_sdiff_add_card_inter K H; rw [ctx.hKcard] at this; exact this
  have hn6 : 6 ≤ n := by omega
  have hn9 : n ≤ 9 := by omega
  have hDK : D ⊆ K := sdiff_subset
  let U := P.erase p
  have hU4 : U.card = 4 := by rw [card_erase_of_mem hpP, hP]
  have hULabs : U ⊆ Labs := (erase_subset p P).trans hPLabs
  have hdisj_DU : Disjoint D U := (ctx.hdisj.mono hULabs (hDK.trans ctx.hKRows)).symm
  -- Blue quartet `U = P.erase p` misses at most `2` incidences in total on `D`!
  have hU_miss2 : ((D ×ˢ U).filter fun q => ¬ B.Adj q.1 q.2).card ≤ 2 := by
    have hsum_eq : ((D ×ˢ U).filter fun q => ¬ B.Adj q.1 q.2).card =
        ∑ y ∈ D, (U.filter fun a => ¬ B.Adj y a).card := by
      rw [Finset.card_filter, Finset.sum_product]
      exact Finset.sum_congr rfl fun y _ => by rw [Finset.card_filter]
    rw [hsum_eq]
    calc ∑ y ∈ D, (U.filter fun a => ¬ B.Adj y a).card
        ≤ ∑ y ∈ D, if B.Adj p y then (1 : ℕ) else 0 := Finset.sum_le_sum fun y hy => by
          have htot := card_filter_add_neg' P (B.Adj y)
          have h4 := hD_B y hy
          by_cases hpy : B.Adj p y
          · rw [ite_eq_left hpy]
            have hle : (U.filter fun a => ¬ B.Adj y a).card ≤ (P.filter fun a => ¬ B.Adj y a).card :=
              card_le_card (filter_subset_filter _ (erase_subset p P))
            omega
          · rw [ite_eq_right hpy]
            have hpin : p ∈ P.filter fun a => ¬ B.Adj y a := mem_filter.mpr ⟨hpP, fun h => hpy h.symm⟩
            have hsub : U.filter (fun a => ¬ B.Adj y a) ⊆ (P.filter fun a => ¬ B.Adj y a).erase p := fun a ha =>
              mem_erase.mpr ⟨(mem_erase.mp (mem_filter.mp ha).1).1,
                mem_filter.mpr ⟨(mem_erase.mp (mem_filter.mp ha).1).2, (mem_filter.mp ha).2⟩⟩
            have hc := card_le_card hsub; rw [card_erase_of_mem hpin] at hc; omega
      _ = (D.filter (B.Adj p)).card := by rw [Finset.sum_boole, Nat.cast_id]
      _ ≤ 2 := hp_low
  have hqB : QuartetOK B D U := quartetOK_of_total_miss2 hU4 hU_miss2
  let Q := Labs \ P
  have hQcard : Q.card = 3 := by rw [card_sdiff_of_subset hPLabs, ctx.hLabs, hP]
  let Z := (K ∩ H) ∪ insert p Q
  have hpQ : p ∉ Q := fun hm => (mem_sdiff.mp hm).2 hpP
  have hdisj_KH_pQ : Disjoint (K ∩ H) (insert p Q) :=
    (ctx.hdisj.mono (insert_subset (hPLabs hpP) sdiff_subset) (inter_subset_left.trans ctx.hKRows)).symm
  have hZcard : Z.card = 13 - n := by
    rw [card_union_of_disjoint hdisj_KH_pQ, card_insert_of_notMem hpQ, hQcard]; omega
  have hdisj_ZD : Disjoint Z D := Finset.disjoint_left.mpr fun z hzZ hzD => by
    rcases mem_union.mp hzZ with hzKH | hzpQ
    · exact (mem_sdiff.mp hzD).2 (mem_inter.mp hzKH).2
    · exact Finset.disjoint_left.mp ctx.hdisj
        (insert_subset (hPLabs hpP) sdiff_subset hzpQ) (ctx.hKRows (mem_sdiff.mp hzD).1)
  have hdisj_ZU : Disjoint Z U := Finset.disjoint_left.mpr fun z hzZ hzU => by
    rcases mem_union.mp hzZ with hzKH | hzpQ
    · exact Finset.disjoint_left.mp ctx.hdisj (hULabs hzU) (ctx.hKRows (mem_inter.mp hzKH).1)
    · rcases mem_insert.mp hzpQ with rfl | hzQ
      · exact (mem_erase.mp hzU).1 rfl
      · exact (mem_sdiff.mp hzQ).2 (erase_subset p P hzU)
  -- Every pair `(z, y) ∈ Z x D` is covered by `R ∪ B`, so `deg_R(z, D) + deg_B(z, D) = n`!
  have hZD_cov : ∀ z ∈ Z, ∀ y ∈ D, R.Adj z y ∨ B.Adj z y := fun z hz y hy => by
    rcases mem_union.mp hz with hzKH | hzpQ
    · exact ctx.hK z (mem_inter.mp hzKH).1 y (hDK hy) (fun h => (mem_sdiff.mp hy).2 (h ▸ (mem_inter.mp hzKH).2))
    · exact ctx.hcross z (insert_subset (hPLabs hpP) sdiff_subset hzpQ) y (ctx.hKRows (hDK hy))
  have hZD_notR_iff_B : ∀ z ∈ Z, ∀ y ∈ D, ¬ R.Adj z y ↔ B.Adj z y := fun z hz y hy =>
    ⟨fun hnR => (hZD_cov z hz y hy).resolve_left hnR, fun hB hR => ctx.not_both hR hB⟩
  -- Blue crossing count from `K ∩ H` to `D` is `>= n * (8 - n)`!
  have hcross_ge : n * (8 - n) ≤ ∑ z ∈ K ∩ H, (D.filter (B.Adj z)).card := by
    have hcomm : ∑ z ∈ K ∩ H, (D.filter (B.Adj z)).card = ∑ y ∈ D, ((K ∩ H).filter (B.Adj y)).card := by
      simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => by rw [B.adj_comm]
    rw [hcomm]
    calc n * (8 - n) = ∑ _y ∈ D, (8 - n) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ y ∈ D, ((K ∩ H).filter (B.Adj y)).card := Finset.sum_le_sum fun y hy => by
          have htot := ctx.deg_R_add_B_K_disj inter_subset_left (hDK hy)
            (fun hm => (mem_sdiff.mp hy).2 (mem_inter.mp hm).2)
          have hR1 := hD_R y hy; omega
  -- Case 1: some `z0 ∈ Z` has blue degree `>= 3` into `D`!
  by_cases hdeg3 : ∃ z0 ∈ Z, 3 ≤ (D.filter (B.Adj z0)).card
  · obtain ⟨z0, hz0Z, hz0d3⟩ := hdeg3
    have hz0D : z0 ∉ D := Finset.disjoint_left.mp hdisj_ZD hz0Z
    have hz0U : z0 ∉ U := Finset.disjoint_left.mp hdisj_ZU hz0Z
    have hoth_le1 : ∀ z ∈ Z.erase z0, (D.filter (B.Adj z)).card ≤ 1 := fun z hz =>
      hqB.deg3_forces_other_le1 hU4 hdisj_DU hn6 ctx.hnoB hz0D hz0U
        (Finset.disjoint_left.mp hdisj_ZD (erase_subset _ _ hz))
        (Finset.disjoint_left.mp hdisj_ZU (erase_subset _ _ hz))
        (mem_erase.mp hz).1.symm hz0d3
    have hW_miss1 : ∀ w ∈ Z.erase z0, (D.filter fun x => ¬ R.Adj w x).card ≤ 1 := fun w hw => by
      have hEq : D.filter (fun x => ¬ R.Adj w x) = D.filter (B.Adj w) := by
        ext x; simp only [mem_filter]
        exact ⟨fun ⟨hx, hnR⟩ => ⟨hx, (hZD_notR_iff_B w (erase_subset _ _ hw) x hx).mp hnR⟩,
          fun ⟨hx, hB⟩ => ⟨hx, (hZD_notR_iff_B w (erase_subset _ _ hw) x hx).mpr hB⟩⟩
      rw [hEq]; exact hoth_le1 w hw
    by_cases hn6eq : n = 6
    · -- At `n = 6`, crossing count is `>= 12`, but `<= 6 + 1 + 1 = 8`!
      rw [hn6eq] at hcross_ge
      have hsum_le8 : ∑ z ∈ K ∩ H, (D.filter (B.Adj z)).card ≤ 8 := by
        by_cases hz0KH : z0 ∈ K ∩ H
        · rw [← Finset.add_sum_erase _ _ hz0KH]
          have h1 : (D.filter (B.Adj z0)).card ≤ 6 := (card_le_card (filter_subset _ _)).trans (by omega)
          have h2 : ∑ z ∈ (K ∩ H).erase z0, (D.filter (B.Adj z)).card ≤ ((K ∩ H).erase z0).card :=
            (Finset.sum_le_sum fun z hz => hoth_le1 z (mem_erase.mpr ⟨(mem_erase.mp hz).1,
              mem_union_left _ (mem_erase.mp hz).2⟩)).trans (by rw [Finset.sum_const, smul_eq_mul, mul_one])
          rw [card_erase_of_mem hz0KH] at h2; omega
        · have h2 : ∑ z ∈ K ∩ H, (D.filter (B.Adj z)).card ≤ (K ∩ H).card :=
            (Finset.sum_le_sum fun z hz => hoth_le1 z (mem_erase.mpr ⟨fun h => hz0KH (h ▸ hz),
              mem_union_left _ hz⟩)).trans (by rw [Finset.sum_const, smul_eq_mul, mul_one])
          omega
      omega
    · -- `n ∈ {7, 8, 9}`: apply `deg3_internal_bounds` and `ordinary_closing_obs`!
      have hn7 : 7 ≤ n := by omega
      obtain ⟨hB3, hB1_of4⟩ := hqB.deg3_internal_bounds hU4 hdisj_DU hn7 ctx.hnoB hz0D hz0U hz0d3
      apply ctx.hnoR
      refine ordinary_closing_obs (G := R) (B := B) (D := D) (W := Z.erase z0) (m := n)
        (hdisj_ZD.symm.mono_right (erase_subset _ _)) rfl
        (by rw [card_erase_of_mem hz0Z, hZcard]; omega)
        (fun x hx y hy hxy => ctx.hK x (hDK hx) y (hDK hy) hxy) ctx.hRB ?_ hW_miss1
      by_cases hn7eq : n = 7
      · left; refine ⟨hn7eq, hB1_of4 ?_⟩
        -- At `n = 7`, crossing count `>= 7` forces `z0 ∈ K ∩ H` and `deg_B(z0, D) >= 6 >= 4`!
        rw [hn7eq] at hcross_ge
        by_cases hz0KH : z0 ∈ K ∩ H
        · rw [← Finset.add_sum_erase _ _ hz0KH] at hcross_ge
          have h2 : ∑ z ∈ (K ∩ H).erase z0, (D.filter (B.Adj z)).card ≤ ((K ∩ H).erase z0).card :=
            (Finset.sum_le_sum fun z hz => hoth_le1 z (mem_erase.mpr ⟨(mem_erase.mp hz).1,
              mem_union_left _ (mem_erase.mp hz).2⟩)).trans (by rw [Finset.sum_const, smul_eq_mul, mul_one])
          rw [card_erase_of_mem hz0KH] at h2; omega
        · have h2 : ∑ z ∈ K ∩ H, (D.filter (B.Adj z)).card ≤ (K ∩ H).card :=
            (Finset.sum_le_sum fun z hz => hoth_le1 z (mem_erase.mpr ⟨fun h => hz0KH (h ▸ hz),
              mem_union_left _ hz⟩)).trans (by rw [Finset.sum_const, smul_eq_mul, mul_one])
          omega
      · exact Or.inr ⟨by omega, hB3⟩
  · -- Case 2: EVERY `z ∈ Z` has blue degree `<= 2` into `D`!
    push Not at hdeg3
    have hsum_le : ∑ z ∈ K ∩ H, (D.filter (B.Adj z)).card ≤ 2 * (K ∩ H).card :=
      (Finset.sum_le_sum (g := fun _ => 2) fun z hz => by have := hdeg3 z (mem_union_left _ hz); omega).trans
        (by rw [Finset.sum_const, smul_eq_mul, mul_comm])
    -- `n * (8 - n) <= 2 * (9 - n)` forces `n >= 8`!
    have hn8 : 8 ≤ n := by
      by_contra hlt
      have : n = 6 ∨ n = 7 := by omega
      rcases this with h | h <;> rw [h] at hcross_ge hsp <;> omega
    -- Subcase 2a: some `z0 ∈ Z` has blue degree `= 2` into `D`!
    by_cases hex2 : ∃ z0 ∈ Z, (D.filter (B.Adj z0)).card = 2
    · obtain ⟨z0, hz0Z, hz0d2⟩ := hex2
      obtain ⟨a, b, hab, hEqab⟩ := Finset.card_eq_two.mp hz0d2
      have haD : a ∈ D := (mem_filter.mp (hEqab ▸ mem_insert_self a {b})).1
      have hbD : b ∈ D := (mem_filter.mp (hEqab ▸ mem_insert_of_mem (mem_singleton_self b))).1
      have hBza : B.Adj z0 a := (mem_filter.mp (hEqab ▸ mem_insert_self a {b})).2
      have hBzb : B.Adj z0 b := (mem_filter.mp (hEqab ▸ mem_insert_of_mem (mem_singleton_self b))).2
      have hdel := hqB.pair_delete_leaves_le1 hU4 hdisj_DU (by omega) ctx.hnoB
        (Finset.disjoint_left.mp hdisj_ZD hz0Z) (Finset.disjoint_left.mp hdisj_ZU hz0Z)
        haD hbD hab hBza hBzb
      have hfin : ∀ u ∈ ({a, b} : Finset V), u ∈ D → edgeCountIn B (D.erase u) ≤ 1 → False := by
        intro u huab huD hB1
        apply ctx.hnoR
        refine ordinary_closing_obs (G := R) (B := B) (D := D.erase u) (W := Z) (m := n - 1)
          (hdisj_ZD.symm.mono_left (erase_subset _ _))
          (by rw [card_erase_of_mem huD]) (by omega)
          (fun x hx y hy hxy => ctx.hK x (hDK (erase_subset _ _ hx)) y (hDK (erase_subset _ _ hy)) hxy)
          ctx.hRB (by
            by_cases hn8eq : n = 8
            · exact Or.inl ⟨by omega, hB1⟩
            · exact Or.inr ⟨by omega, by omega⟩) ?_
        intro w hwZ
        have hEq : (D.erase u).filter (fun x => ¬ R.Adj w x) = (D.erase u).filter (B.Adj w) := by
          ext x; simp only [mem_filter]
          exact ⟨fun ⟨hx, hnR⟩ => ⟨hx, (hZD_notR_iff_B w hwZ x (erase_subset _ _ hx)).mp hnR⟩,
            fun ⟨hx, hB⟩ => ⟨hx, (hZD_notR_iff_B w hwZ x (erase_subset _ _ hx)).mpr hB⟩⟩
        rw [hEq]
        by_cases hw2 : (D.filter (B.Adj w)).card = 2
        · -- Every `w` of blue degree `2` has the EXACT same blue pair `{a, b}`, so erasing `u ∈ {a, b}` leaves `1`!
          have hw_eq : D.filter (B.Adj w) = {a, b} := by
            by_cases hw0 : w = z0
            · subst hw0; exact hEqab
            · obtain ⟨c, d, hcd, hEqcd⟩ := Finset.card_eq_two.mp hw2
              have hc := hEqcd ▸ mem_insert_self c {d}
              have hd' := hEqcd ▸ mem_insert_of_mem (mem_singleton_self d)
              rw [hEqcd]
              exact (hqB.no_two_distinct_pairs hU4 hdisj_DU hn6 ctx.hnoB
                (Finset.disjoint_left.mp hdisj_ZD hz0Z) (Finset.disjoint_left.mp hdisj_ZU hz0Z)
                (Finset.disjoint_left.mp hdisj_ZD hwZ) (Finset.disjoint_left.mp hdisj_ZU hwZ)
                (Ne.symm hw0) haD hbD (mem_filter.mp hc).1 (mem_filter.mp hd').1 hab hcd
                hBza hBzb (mem_filter.mp hc).2 (mem_filter.mp hd').2).symm
          have hEqEr : (D.erase u).filter (B.Adj w) = ({a, b} : Finset V).erase u := by
            rw [← hw_eq]; ext x; simp only [mem_filter, mem_erase]; tauto
          rw [hEqEr, card_erase_of_mem huab, card_pair hab]
        · have hw1 : (D.filter (B.Adj w)).card ≤ 1 := by have := hdeg3 w hwZ; omega
          exact (card_le_card (filter_subset_filter _ (erase_subset u D))).trans hw1
      rcases hdel with h1 | h2
      · exact hfin a (by simp) haD h1
      · exact hfin b (by simp) hbD h2
    · -- Subcase 2b: EVERY `z ∈ Z` has blue degree `<= 1` into `D` (misses `<= 1` red contact in `D`)!
      push Not at hex2
      have hZ_miss1 : ∀ z ∈ Z, (D.filter fun y => ¬ R.Adj y z).card ≤ 1 := fun z hz => by
        have hEq : D.filter (fun y => ¬ R.Adj y z) = D.filter (B.Adj z) := by
          ext y; simp only [mem_filter]
          exact ⟨fun ⟨hy, hnR⟩ => ⟨hy, (hZD_notR_iff_B z hz y hy).mp (fun h => hnR h.symm)⟩,
            fun ⟨hy, hB⟩ => ⟨hy, fun hR => ctx.not_both hR.symm hB⟩⟩
        rw [hEq]; have := hdeg3 z hz; have := hex2 z hz; omega
      by_cases hn9eq : n = 9
      · -- `n = 9`, `|Z| = 4`: discard the at most one row missing `>= 3` of `Z` in red!
        have hZ4 : Z.card = 4 := by omega
        have hsum_miss : ∑ y ∈ D, (Z.filter fun z => ¬ R.Adj y z).card ≤ 4 := by
          have hcomm : ∑ y ∈ D, (Z.filter fun z => ¬ R.Adj y z).card =
              ∑ z ∈ Z, (D.filter fun y => ¬ R.Adj y z).card := by
            simp_rw [Finset.card_filter]; exact Finset.sum_comm
          rw [hcomm]
          exact (Finset.sum_le_sum hZ_miss1).trans (by rw [Finset.sum_const, hZ4, smul_eq_mul, mul_one])
        have hbad_le1 : (D.filter fun y => 3 ≤ (Z.filter fun z => ¬ R.Adj y z).card).card ≤ 1 := by
          by_contra hgt
          obtain ⟨y1, hy1, y2, hy2, hy12⟩ := Finset.one_lt_card.mp
            (by omega : 1 < (D.filter fun y => 3 ≤ (Z.filter fun z => ¬ R.Adj y z).card).card)
          have hsub : ({y1, y2} : Finset V) ⊆ D := by
            intro y hy; simp at hy; rcases hy with rfl | rfl; exact (mem_filter.mp hy1).1; exact (mem_filter.mp hy2).1
          have hge6 : 6 ≤ ∑ y ∈ D, (Z.filter fun z => ¬ R.Adj y z).card := by
            calc 6 ≤ (Z.filter fun z => ¬ R.Adj y1 z).card + (Z.filter fun z => ¬ R.Adj y2 z).card := by
                  have := (mem_filter.mp hy1).2; have := (mem_filter.mp hy2).2; omega
              _ = ∑ y ∈ ({y1, y2} : Finset V), (Z.filter fun z => ¬ R.Adj y z).card :=
                  (sum_pair (f := fun y => (Z.filter fun z => ¬ R.Adj y z).card) hy12).symm
              _ ≤ ∑ y ∈ D, (Z.filter fun z => ¬ R.Adj y z).card := sum_le_sum_of_subset hsub
          omega
        have hex_drop : ∃ y0 ∈ D, ∀ y ∈ D.erase y0, 2 ≤ (Z.filter (R.Adj y)).card := by
          by_cases hne : (D.filter fun y => 3 ≤ (Z.filter fun z => ¬ R.Adj y z).card).Nonempty
          · obtain ⟨y0, hy0f⟩ := hne
            refine ⟨y0, (mem_filter.mp hy0f).1, fun y hy => ?_⟩
            have hm2 : (Z.filter fun z => ¬ R.Adj y z).card ≤ 2 := by
              by_contra h3
              have := Finset.one_lt_card.mpr ⟨y, mem_filter.mpr ⟨(mem_erase.mp hy).2, by omega⟩, y0, hy0f, (mem_erase.mp hy).1⟩
              omega
            have := card_filter_add_neg' Z (R.Adj y); omega
          · rw [Finset.not_nonempty_iff_eq_empty] at hne
            obtain ⟨y0, hy0D⟩ := Finset.card_pos.mp (by omega : 0 < D.card)
            refine ⟨y0, hy0D, fun y hy => ?_⟩
            have hm2 : (Z.filter fun z => ¬ R.Adj y z).card ≤ 2 := by
              by_contra h3
              have hm : y ∈ D.filter fun y => 3 ≤ (Z.filter fun z => ¬ R.Adj y z).card :=
                mem_filter.mpr ⟨(mem_erase.mp hy).2, by omega⟩
              rw [hne] at hm; exact notMem_empty _ hm
            have := card_filter_add_neg' Z (R.Adj y); omega
        obtain ⟨y0, hy0D, hrow2⟩ := hex_drop
        set D8 := D.erase y0
        have hD8 : D8.card = 8 := by rw [card_erase_of_mem hy0D]; omega
        have hqR : QuartetOK R D8 Z := quartetOK_of_colmiss1_row2 hZ4
          (fun z hz => (card_le_card (filter_subset_filter _ (erase_subset y0 D))).trans (hZ_miss1 z hz))
          hrow2
        have hqB8 : QuartetOK B D8 U := quartetOK_of_total_miss2 hU4
          ((card_le_card (filter_subset_filter _ (product_subset_product_left (erase_subset y0 D)))).trans hU_miss2)
        have hR8 := hqR.eight_edges_le8 hZ4 (hdisj_ZD.symm.mono_left (erase_subset _ _)) hD8 ctx.hnoR
        have hB8 := hqB8.eight_edges_le8 hU4 (hdisj_DU.mono_left (erase_subset _ _)) hD8 ctx.hnoB
        have htot := ctx.edgeCount_R_add_B_K (S := D8) ((erase_subset y0 D).trans hDK)
        rw [hD8] at htot; omega
      · -- `n = 8`, `|Z| = 5`!
        have hn8eq : n = 8 := by omega
        have hZ5 : Z.card = 5 := by omega
        have hsum_miss : ∑ y ∈ D, (Z.filter fun z => ¬ R.Adj y z).card ≤ 5 := by
          have hcomm : ∑ y ∈ D, (Z.filter fun z => ¬ R.Adj y z).card =
              ∑ z ∈ Z, (D.filter fun y => ¬ R.Adj y z).card := by
            simp_rw [Finset.card_filter]; exact Finset.sum_comm
          rw [hcomm]
          exact (Finset.sum_le_sum hZ_miss1).trans (by rw [Finset.sum_const, hZ5, smul_eq_mul, mul_one])
        -- If some `z ∈ Z` yields `Z.erase z` with every `y ∈ D` seeing `>= 2` in red, then `28 <= 8 + 8`!
        by_cases hgood4 : ∃ z ∈ Z, ∀ y ∈ D, 2 ≤ ((Z.erase z).filter (R.Adj y)).card
        · obtain ⟨z, hzZ, hrow2⟩ := hgood4
          have hZ4 : (Z.erase z).card = 4 := by rw [card_erase_of_mem hzZ, hZ5]
          have hqR : QuartetOK R D (Z.erase z) := quartetOK_of_colmiss1_row2 hZ4
            (fun w hw => hZ_miss1 w (erase_subset _ _ hw)) hrow2
          have hR8 := hqR.eight_edges_le8 hZ4 (hdisj_ZD.symm.mono_right (erase_subset _ _)) hn8eq ctx.hnoR
          have hB8 := hqB.eight_edges_le8 hU4 hdisj_DU hn8eq ctx.hnoB
          have htot := ctx.edgeCount_R_add_B_K hDK
          rw [show D.card = 8 from hn8eq] at htot; omega
        · -- Otherwise some `y0 ∈ D` misses `>= 4` of `Z` in red!
          push Not at hgood4
          have hex4 : ∃ y0 ∈ D, 4 ≤ (Z.filter fun z => ¬ R.Adj y0 z).card := by
            by_contra hall; push Not at hall
            by_cases hex3 : ∃ y0 ∈ D, 3 ≤ (Z.filter fun z => ¬ R.Adj y0 z).card
            · obtain ⟨y0, hy0D, h3⟩ := hex3
              obtain ⟨z0, hz0f⟩ := Finset.card_pos.mp (by omega : 0 < (Z.filter fun z => ¬ R.Adj y0 z).card)
              have hz0Z := (mem_filter.mp hz0f).1; have hnotR := (mem_filter.mp hz0f).2
              obtain ⟨y1, hy1D, hy1lt⟩ := hgood4 z0 hz0Z
              have hmiss_y1 : 3 ≤ ((Z.erase z0).filter fun z => ¬ R.Adj y1 z).card := by
                have := card_filter_add_neg' (Z.erase z0) (R.Adj y1)
                rw [card_erase_of_mem hz0Z, hZ5] at this; omega
              by_cases h10 : y1 = y0
              · subst h10
                have hEq : (Z.erase z0).filter (fun z => ¬ R.Adj y1 z) = (Z.filter fun z => ¬ R.Adj y1 z).erase z0 := by
                  ext z; simp only [mem_filter, mem_erase]; tauto
                rw [hEq, card_erase_of_mem hz0f] at hmiss_y1
                have := hall y1 hy1D; omega
              · have hsub : ({y0, y1} : Finset V) ⊆ D := by
                  intro y hy; simp at hy; rcases hy with rfl | rfl <;> assumption
                have hm1 : 3 ≤ (Z.filter fun z => ¬ R.Adj y1 z).card :=
                  hmiss_y1.trans (card_le_card (filter_subset_filter _ (erase_subset _ _)))
                have hge6 : 6 ≤ ∑ y ∈ D, (Z.filter fun z => ¬ R.Adj y z).card := by
                  calc 6 ≤ (Z.filter fun z => ¬ R.Adj y0 z).card + (Z.filter fun z => ¬ R.Adj y1 z).card := by omega
                    _ = ∑ y ∈ ({y0, y1} : Finset V), (Z.filter fun z => ¬ R.Adj y z).card :=
                        (sum_pair (f := fun y => (Z.filter fun z => ¬ R.Adj y z).card) (Ne.symm h10)).symm
                    _ ≤ ∑ y ∈ D, (Z.filter fun z => ¬ R.Adj y z).card := sum_le_sum_of_subset hsub
                omega
            · push Not at hex3
              obtain ⟨z0, hz0Z⟩ := Finset.card_pos.mp (by omega : 0 < Z.card)
              obtain ⟨y1, hy1D, hy1lt⟩ := hgood4 z0 hz0Z
              have hmiss_y1 : 3 ≤ ((Z.erase z0).filter fun z => ¬ R.Adj y1 z).card := by
                have := card_filter_add_neg' (Z.erase z0) (R.Adj y1)
                rw [card_erase_of_mem hz0Z, hZ5] at this; omega
              have := hmiss_y1.trans (card_le_card (filter_subset_filter _ (erase_subset _ _)))
              have := hex3 y1 hy1D; omega
          obtain ⟨y0, hy0D, hy0m4⟩ := hex4
          let D7 := D.erase y0
          have hD7 : D7.card = 7 := by rw [card_erase_of_mem hy0D]; omega
          have hD7_miss1 : ((D7 ×ˢ Z).filter fun q => ¬ R.Adj q.1 q.2).card ≤ 1 := by
            have hsum_eq : ((D7 ×ˢ Z).filter fun q => ¬ R.Adj q.1 q.2).card =
                ∑ y ∈ D7, (Z.filter fun z => ¬ R.Adj y z).card := by
              rw [Finset.card_filter, Finset.sum_product]
              exact Finset.sum_congr rfl fun y _ => by rw [Finset.card_filter]
            rw [hsum_eq]
            rw [← Finset.add_sum_erase _ _ hy0D] at hsum_miss
            change (Z.filter fun z => ¬ R.Adj y0 z).card + ∑ y ∈ D7, (Z.filter fun z => ¬ R.Adj y z).card ≤ 5 at hsum_miss
            omega
          by_cases hR2 : 2 ≤ edgeCountIn R D7
          · -- 2 internal red links in `D7` -> `7 x 7` dummy square with `Z` (`|Z| = 5`)!
            have h4 : 4 ≤ orderedEdgesIn R D7 := by have := two_mul_edgeCountIn R D7; omega
            obtain ⟨p1, hp1⟩ := Finset.card_pos.mp (by omega : 0 < orderedEdgesIn R D7)
            have h1u : p1.1 ∈ D7 := (mem_product.mp (mem_filter.mp hp1).1).1
            have h1v : p1.2 ∈ D7 := (mem_product.mp (mem_filter.mp hp1).1).2
            have he1 : R.Adj p1.1 p1.2 := (mem_filter.mp hp1).2
            have hrem : 0 < (((D7 ×ˢ D7).filter fun q => R.Adj q.1 q.2) \ {(p1.1, p1.2), (p1.2, p1.1)}).card := by
              have hle2 : ({(p1.1, p1.2), (p1.2, p1.1)} : Finset (V × V)).card ≤ 2 := by
                have := card_insert_le (p1.1, p1.2) {(p1.2, p1.1)}; simp at this; omega
              have hs := Finset.le_card_sdiff {(p1.1, p1.2), (p1.2, p1.1)} ((D7 ×ˢ D7).filter fun q => R.Adj q.1 q.2)
              unfold orderedEdgesIn at h4; omega
            obtain ⟨p2, hp2⟩ := Finset.card_pos.mp hrem
            obtain ⟨hp2f, hp2not⟩ := mem_sdiff.mp hp2
            have h2u : p2.1 ∈ D7 := (mem_product.mp (mem_filter.mp hp2f).1).1
            have h2v : p2.2 ∈ D7 := (mem_product.mp (mem_filter.mp hp2f).1).2
            have he2 : R.Adj p2.1 p2.2 := (mem_filter.mp hp2f).2
            have hne12 : ({p1.1, p1.2} : Finset V) ≠ {p2.1, p2.2} := fun hEq => by
              have hm1 : p2.1 ∈ ({p1.1, p1.2} : Finset V) := hEq ▸ mem_insert_self _ _
              have hm2 : p2.2 ∈ ({p1.1, p1.2} : Finset V) := hEq ▸ mem_insert_of_mem (mem_singleton_self _)
              simp only [mem_insert, mem_singleton] at hm1 hm2
              rcases hm1 with ha | ha <;> rcases hm2 with hb | hb
              · exact he2.ne (ha.trans hb.symm)
              · exact hp2not (by rw [show p2 = (p1.1, p1.2) from Prod.ext ha hb]; exact mem_insert_self _ _)
              · exact hp2not (by rw [show p2 = (p1.2, p1.1) from Prod.ext ha hb]; exact mem_insert_of_mem (mem_singleton_self _))
              · exact he2.ne (ha.trans hb.symm)
            exact ctx.hnoR (five_col_cycle_total_miss1 hD7 hZ5
              (hdisj_ZD.symm.mono_left (erase_subset _ _)) hD7_miss1
              (isLinearForestPairs_two h1u h1v h2u h2v he1.ne he2.ne hne12)
              (fun r => by fin_cases r <;> simpa))
          · -- At most 1 red link in `D7` -> deleting at most 1 vertex leaves a blue `K_6`, giving a blue `P_5` in `D`!
            have hR_le1 : edgeCountIn R D7 ≤ 1 := by omega
            have hK5_blue : ∃ S5 ⊆ D, S5.card = 5 ∧ ∀ x ∈ S5, ∀ y ∈ S5, x ≠ y → B.Adj x y := by
              by_cases hR0 : edgeCountIn R D7 = 0
              · obtain ⟨S5, hS5sub, hS5c⟩ := exists_subset_card_eq (by omega : 5 ≤ D7.card)
                refine ⟨S5, hS5sub.trans (erase_subset _ _), hS5c, fun x hx y hy hxy => ?_⟩
                refine (ctx.hK x (hDK (erase_subset _ _ (hS5sub hx))) y (hDK (erase_subset _ _ (hS5sub hy))) hxy).resolve_left ?_
                intro hR
                have hpos : 0 < orderedEdgesIn R D7 := Finset.card_pos.mpr
                  ⟨(x, y), mem_filter.mpr ⟨mem_product.mpr ⟨hS5sub hx, hS5sub hy⟩, hR⟩⟩
                have := two_mul_edgeCountIn R D7; omega
              · have hpos : 0 < orderedEdgesIn R D7 := by have := two_mul_edgeCountIn R D7; omega
                obtain ⟨⟨u, v⟩, huv⟩ := Finset.card_pos.mp hpos
                have hu7 : u ∈ D7 := (mem_product.mp (mem_filter.mp huv).1).1
                have hv7 : v ∈ D7 := (mem_product.mp (mem_filter.mp huv).1).2
                have hRuv : R.Adj u v := (mem_filter.mp huv).2
                have hEr0 : edgeCountIn R (D7.erase u) = 0 := by
                  have hsp_e := edgeCountIn_erase R hu7
                  have hdu : 1 ≤ degIn R D7 u := Finset.card_pos.mpr ⟨v, mem_filter.mpr ⟨hv7, hRuv⟩⟩
                  omega
                obtain ⟨S5, hS5sub, hS5c⟩ := exists_subset_card_eq
                  (by rw [card_erase_of_mem hu7, hD7]; omega : 5 ≤ (D7.erase u).card)
                refine ⟨S5, hS5sub.trans ((erase_subset _ _).trans (erase_subset _ _)), hS5c, fun x hx y hy hxy => ?_⟩
                refine (ctx.hK x (hDK (erase_subset _ _ (erase_subset _ _ (hS5sub hx))))
                  y (hDK (erase_subset _ _ (erase_subset _ _ (hS5sub hy)))) hxy).resolve_left ?_
                intro hR
                have hpos' : 0 < orderedEdgesIn R (D7.erase u) := Finset.card_pos.mpr
                  ⟨(x, y), mem_filter.mpr ⟨mem_product.mpr ⟨hS5sub hx, hS5sub hy⟩, hR⟩⟩
                have := two_mul_edgeCountIn R (D7.erase u); omega
            obtain ⟨S5, hS5D, hS5c, hB5⟩ := hK5_blue
            let e : Fin 5 ≃ S5 := (S5.equivFinOfCardEq hS5c).symm
            let pair : Fin 4 → V × V := fun r => ((e ⟨r.val, by omega⟩).1, (e ⟨r.val + 1, by omega⟩).1)
            have hlin : IsLinearForestPairs D pair := by
              have hnd : ([(e 0).1, (e 1).1, (e 2).1, (e 3).1, (e 4).1] : List V).Nodup := by
                have hinj : ∀ i j : Fin 5, i ≠ j → (e i).1 ≠ (e j).1 := fun i j hij h =>
                  hij (e.injective (Subtype.ext h))
                simp [hinj 0 1 (by decide), hinj 0 2 (by decide), hinj 0 3 (by decide), hinj 0 4 (by decide),
                  hinj 1 2 (by decide), hinj 1 3 (by decide), hinj 1 4 (by decide),
                  hinj 2 3 (by decide), hinj 2 4 (by decide), hinj 3 4 (by decide)]
              refine isLinearForestPairs_of_list [(e 0).1, (e 1).1, (e 2).1, (e 3).1, (e 4).1] hnd
                (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> exact hS5D (e _).2)
                (by intro x hx; obtain ⟨r, _, hr⟩ := mem_biUnion.mp hx; fin_cases r <;> simp [pair] at hr ⊢ <;> tauto)
                (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl
                    · exact mem_biUnion.mpr ⟨0, mem_univ _, by simp [pair]⟩
                    · exact mem_biUnion.mpr ⟨0, mem_univ _, by simp [pair]⟩
                    · exact mem_biUnion.mpr ⟨1, mem_univ _, by simp [pair]⟩
                    · exact mem_biUnion.mpr ⟨2, mem_univ _, by simp [pair]⟩
                    · exact mem_biUnion.mpr ⟨3, mem_univ _, by simp [pair]⟩)
                (fun r => ⟨r.val, by have := r.isLt; simp; omega⟩)
                (fun i j h => Fin.ext (by have := congrArg Fin.val h; exact this))
                (fun r => by fin_cases r <;> exact ⟨by simp, by simp [pair]⟩)
            exact ctx.hnoB (hqB.to_c12 hU4 hdisj_DU (j := 4) (by omega) (by omega) hlin (fun _ => none)
              (fun r _ => hB5 _ (e _).2 _ (e _).2 (fun h => by
                have := congrArg Fin.val (e.injective (Subtype.ext h)); dsimp only at this; omega))
              (fun _ _ h => by cases h) (fun _ _ _ h => by cases h) (by simp))

/-- Extract a `6`-row five-label subsystem from any `D` (`|D| >= 6`) with row degrees `>= 4`
    and label degrees `>= 3` on a `5`-set `P` (Paper §11.2 line 3708). -/
private lemma extract_five_label_six {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {D P : Finset V} (hP : P.card = 5) (hD6 : 6 ≤ D.card)
    (hrow : ∀ x ∈ D, 4 ≤ (P.filter (G.Adj x)).card)
    (hcol : ∀ y ∈ P, 3 ≤ (D.filter fun x => G.Adj x y).card) :
    ∃ D6 ⊆ D, IsFiveLabelSystem D6 P G.Adj := by
  suffices ∀ d : ℕ, ∀ A : Finset V, A.card = 6 + d →
      (∀ x ∈ A, 4 ≤ (P.filter (G.Adj x)).card) →
      (∀ y ∈ P, 3 ≤ (A.filter fun x => G.Adj x y).card) →
      ∃ D6 ⊆ A, IsFiveLabelSystem D6 P G.Adj from
    this (D.card - 6) D (by omega) hrow hcol
  intro d
  induction d with
  | zero =>
    intro A hA hr hc
    exact ⟨A, Subset.refl A, by omega, hP, hr, hc⟩
  | succ d ih =>
    intro A hA hr hc
    -- At `|A| >= 7`, at most ONE label `y0 ∈ P` has `deg_A(y0) = 3` (disjoint miss sets of size `>= 4`)!
    have htight_le1 : (P.filter fun y => (A.filter fun x => G.Adj x y).card = 3).card ≤ 1 := by
      by_contra hgt
      obtain ⟨y1, hy1f, y2, hy2f, hy12⟩ := Finset.one_lt_card.mp
        (by omega : 1 < (P.filter fun y => (A.filter fun x => G.Adj x y).card = 3).card)
      have hy1P := (mem_filter.mp hy1f).1; have hd1 := (mem_filter.mp hy1f).2
      have hy2P := (mem_filter.mp hy2f).1; have hd2 := (mem_filter.mp hy2f).2
      have hdj : Disjoint (A.filter fun x => ¬ G.Adj x y1) (A.filter fun x => ¬ G.Adj x y2) :=
        Finset.disjoint_left.mpr fun x h1 h2 => by
          have h2m : 1 < (P.filter fun y => ¬ G.Adj x y).card := Finset.one_lt_card.mpr
            ⟨y1, mem_filter.mpr ⟨hy1P, (mem_filter.mp h1).2⟩,
             y2, mem_filter.mpr ⟨hy2P, (mem_filter.mp h2).2⟩, hy12⟩
          have := card_filter_add_neg' P (G.Adj x); have := hr x (mem_filter.mp h1).1; omega
      have h1m : (A.filter fun x => ¬ G.Adj x y1).card = A.card - 3 := by
        have := card_filter_add_neg' A (fun x => G.Adj x y1); omega
      have h2m : (A.filter fun x => ¬ G.Adj x y2).card = A.card - 3 := by
        have := card_filter_add_neg' A (fun x => G.Adj x y2); omega
      have hun := (card_union_of_disjoint hdj).symm.le.trans
        (card_le_card (union_subset (filter_subset _ _) (filter_subset _ _)))
      omega
    have hex_drop : ∃ x0 ∈ A, ∀ y ∈ P, 3 ≤ ((A.erase x0).filter fun x => G.Adj x y).card := by
      by_cases hne : (P.filter fun y => (A.filter fun x => G.Adj x y).card = 3).Nonempty
      · obtain ⟨y0, hy0f⟩ := hne
        have hy0P := (mem_filter.mp hy0f).1; have hd0 := (mem_filter.mp hy0f).2
        have hmiss_pos : 0 < (A.filter fun x => ¬ G.Adj x y0).card := by
          have := card_filter_add_neg' A (fun x => G.Adj x y0); omega
        obtain ⟨x0, hx0f⟩ := Finset.card_pos.mp hmiss_pos
        have hx0A := (mem_filter.mp hx0f).1; have hnR := (mem_filter.mp hx0f).2
        refine ⟨x0, hx0A, fun y hy => ?_⟩
        by_cases hy0 : y = y0
        · subst hy0
          have hEq : (A.erase x0).filter (fun x => G.Adj x y) = A.filter fun x => G.Adj x y := by
            ext x; simp only [mem_filter, mem_erase]
            exact ⟨fun ⟨⟨_, hx⟩, h⟩ => ⟨hx, h⟩, fun ⟨hx, h⟩ => ⟨⟨fun e => hnR (e ▸ h), hx⟩, h⟩⟩
          rw [hEq]; omega
        · have hge4 : 4 ≤ (A.filter fun x => G.Adj x y).card := by
            have := hc y hy
            by_contra hlt
            have := Finset.one_lt_card.mpr ⟨y, mem_filter.mpr ⟨hy, by omega⟩, y0, hy0f, hy0⟩
            omega
          have hsub : (A.filter fun x => G.Adj x y).erase x0 ⊆ (A.erase x0).filter fun x => G.Adj x y := fun x hx =>
            mem_filter.mpr ⟨mem_erase.mpr ⟨(mem_erase.mp hx).1, (mem_filter.mp (mem_erase.mp hx).2).1⟩,
              (mem_filter.mp (mem_erase.mp hx).2).2⟩
          have h1 := Finset.pred_card_le_card_erase (s := A.filter fun x => G.Adj x y) (a := x0)
          have h2 := card_le_card hsub; omega
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        obtain ⟨x0, hx0A⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
        refine ⟨x0, hx0A, fun y hy => ?_⟩
        have hge4 : 4 ≤ (A.filter fun x => G.Adj x y).card := by
          have := hc y hy
          by_contra hlt
          have hm : y ∈ P.filter fun z => (A.filter fun x => G.Adj x z).card = 3 := mem_filter.mpr ⟨hy, by omega⟩
          rw [hne] at hm; exact notMem_empty _ hm
        have hsub : (A.filter fun x => G.Adj x y).erase x0 ⊆ (A.erase x0).filter fun x => G.Adj x y := fun x hx =>
          mem_filter.mpr ⟨mem_erase.mpr ⟨(mem_erase.mp hx).1, (mem_filter.mp (mem_erase.mp hx).2).1⟩,
            (mem_filter.mp (mem_erase.mp hx).2).2⟩
        have h1 := Finset.pred_card_le_card_erase (s := A.filter fun x => G.Adj x y) (a := x0)
        have h2 := card_le_card hsub; omega
    obtain ⟨x0, hx0A, hc'⟩ := hex_drop
    obtain ⟨D6, hD6sub, hsys⟩ := ih (A.erase x0) (by rw [card_erase_of_mem hx0A, hA]; omega)
      (fun x hx => hr x (erase_subset _ _ hx)) hc'
    exact ⟨D6, hD6sub.trans (erase_subset _ _), hsys⟩

/-- First half of §11.2: any five-label system forces `|K ∩ H| <= 3`. -/
private theorem aug_five_label_KH_le_three {V : Type*} [Fintype V] [DecidableEq V]
    {R B : SimpleGraph V} {Labs Rows K : Finset V}
    (ctx : AugCtx R B Labs Rows K)
    {S P : Finset V} (hSRows : S ⊆ Rows) (hPLabs : P ⊆ Labs)
    (hsys : IsFiveLabelSystem S P R.Adj) :
    (K ∩ (Rows.filter fun x => 2 ≤ (P.filter (R.Adj x)).card)).card ≤ 3 := by
  set H := Rows.filter fun x => 2 ≤ (P.filter (R.Adj x)).card
  have hHRows : H ⊆ Rows := filter_subset _ _
  have hSH : S ⊆ H := fun x hx => mem_filter.mpr ⟨hSRows hx, by have := hsys.2.2.1 x hx; omega⟩
  have hH6 : 6 ≤ H.card := by have := hsys.1; have := card_le_card hSH; omega
  have hdisj_HP : Disjoint H P := (ctx.hdisj.mono hPLabs hHRows).symm
  -- Any two distinct `u, v ∈ H` have a red 10-edge path via `P` inside `H` (using `S ∪ {u, v}`)!
  have hpath10 : ∀ u ∈ H, ∀ v ∈ H, u ≠ v →
      ∃ Sel ⊆ S ∪ {u, v}, ∃ (hu : u ∈ Sel) (hv : v ∈ Sel),
        HasBipPath (fun (y : P) (x : Sel) => R.Adj x.1 y.1) 5 ⟨u, hu⟩ ⟨v, hv⟩ := by
    intro u hu v hv huv
    by_cases huS : u ∈ S <;> by_cases hvS : v ∈ S
    · exact ⟨S, subset_union_left, huS, hvS, cert_aug_five_label_internal hsys huS hvS huv⟩
    · obtain ⟨w, hw⟩ := Finset.card_pos.mp (by rw [card_erase_of_mem huS, hsys.1]; omega : 0 < (S.erase u).card)
      refine ⟨insert v (S.erase w), ?_, mem_insert_of_mem (mem_erase.mpr ⟨(mem_erase.mp hw).1.symm, huS⟩),
        mem_insert_self _ _,
        cert_aug_five_label_ext1 hsys huS (mem_erase.mp hw).2 (mem_erase.mp hw).1 hvS (mem_filter.mp hv).2⟩
      intro x hx; rcases mem_insert.mp hx with rfl | hx'
      · exact mem_union_right _ (by simp)
      · exact mem_union_left _ (erase_subset _ _ hx')
    · obtain ⟨w, hw⟩ := Finset.card_pos.mp (by rw [card_erase_of_mem hvS, hsys.1]; omega : 0 < (S.erase v).card)
      refine ⟨insert u (S.erase w), ?_, mem_insert_self _ _,
        mem_insert_of_mem (mem_erase.mpr ⟨(mem_erase.mp hw).1.symm, hvS⟩),
        (cert_aug_five_label_ext1 hsys hvS (mem_erase.mp hw).2 (mem_erase.mp hw).1 huS (mem_filter.mp hu).2).symm⟩
      intro x hx; rcases mem_insert.mp hx with rfl | hx'
      · exact mem_union_right _ (by simp)
      · exact mem_union_left _ (erase_subset _ _ hx')
    · obtain ⟨w, hwS⟩ := Finset.card_pos.mp (by rw [hsys.1]; omega : 0 < S.card)
      obtain ⟨S4, hS4sub, _, hp⟩ := cert_aug_five_label_ext2 hsys hwS huS hvS huv
        (mem_filter.mp hu).2 (mem_filter.mp hv).2
      refine ⟨insert u (insert v S4), ?_, mem_insert_self _ _, mem_insert_of_mem (mem_insert_self _ _), hp⟩
      intro x hx; rcases mem_insert.mp hx with rfl | hx1
      · exact mem_union_right _ (by simp)
      · rcases mem_insert.mp hx1 with rfl | hx2
        · exact mem_union_right _ (by simp)
        · exact mem_union_left _ (erase_subset _ _ (hS4sub hx2))
  refine aug_core_KH_le_three ctx hPLabs hsys.2.1 hHRows hH6 ?_ ?_ ?_ ?_
  · intro y hy
    have hlt : (P.filter (R.Adj y)).card < 2 := by
      by_contra h2; exact (mem_sdiff.mp hy).2 (mem_filter.mpr ⟨(mem_sdiff.mp hy).1, by omega⟩)
    have htot := ctx.deg_R_add_B_labs hPLabs (mem_sdiff.mp hy).1
    rw [hsys.2.1] at htot; omega
  · intro q hq
    by_contra hgt
    obtain ⟨u, huf, v, hvf, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < (H.filter (R.Adj q)).card)
    obtain ⟨Sel, hSel, huS, hvS, hp⟩ := hpath10 u (mem_filter.mp huf).1 v (mem_filter.mp hvf).1 huv
    have hSelH : Sel ⊆ H := hSel.trans (union_subset hSH (by
      intro x hx; simp at hx; rcases hx with rfl | rfl; exact (mem_filter.mp huf).1; exact (mem_filter.mp hvf).1))
    exact ctx.hnoR (bipPath5_close_outside_vertex (hdisj_HP.mono_left hSelH) hp
      (fun hm => Finset.disjoint_left.mp ctx.hdisj (mem_sdiff.mp hq).1 (hHRows (hSelH hm)))
      (mem_sdiff.mp hq).2 (mem_filter.mp huf).2 (mem_filter.mp hvf).2)
  · intro y hy
    by_contra hgt
    obtain ⟨u, huf, v, hvf, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < (H.filter (R.Adj y)).card)
    obtain ⟨Sel, hSel, huS, hvS, hp⟩ := hpath10 u (mem_filter.mp huf).1 v (mem_filter.mp hvf).1 huv
    have hSelH : Sel ⊆ H := hSel.trans (union_subset hSH (by
      intro x hx; simp at hx; rcases hx with rfl | rfl; exact (mem_filter.mp huf).1; exact (mem_filter.mp hvf).1))
    exact ctx.hnoR (bipPath5_close_outside_vertex (hdisj_HP.mono_left hSelH) hp
      (fun hm => (mem_sdiff.mp hy).2 (hSelH hm))
      (fun hm => Finset.disjoint_left.mp ctx.hdisj (hPLabs hm) (ctx.hKRows (mem_sdiff.mp hy).1))
      (mem_filter.mp huf).2 (mem_filter.mp hvf).2)
  · intro hKH7 w hwKH
    by_contra hgt
    obtain ⟨T3, hT3sub, hT3c⟩ := exists_subset_card_eq (by omega : 3 ≤ ((K ∩ H).filter (R.Adj w)).card)
    obtain ⟨u1, u2, u3, h12, h13, h23, hT3eq⟩ := Finset.card_eq_three.mp hT3c
    have hu1f : u1 ∈ (K ∩ H).filter (R.Adj w) := hT3sub (hT3eq ▸ by simp)
    have hu2f : u2 ∈ (K ∩ H).filter (R.Adj w) := hT3sub (hT3eq ▸ by simp)
    have hu3f : u3 ∈ (K ∩ H).filter (R.Adj w) := hT3sub (hT3eq ▸ by simp)
    have hu1H : u1 ∈ H := (mem_inter.mp (mem_filter.mp hu1f).1).2
    have hu2H : u2 ∈ H := (mem_inter.mp (mem_filter.mp hu2f).1).2
    have hu3H : u3 ∈ H := (mem_inter.mp (mem_filter.mp hu3f).1).2
    have hw1 : R.Adj w u1 := (mem_filter.mp hu1f).2
    have hw2 : R.Adj w u2 := (mem_filter.mp hu2f).2
    have hw3 : R.Adj w u3 := (mem_filter.mp hu3f).2
    have hwP : w ∉ P := fun hm => Finset.disjoint_left.mp ctx.hdisj (hPLabs hm) (hHRows (mem_inter.mp hwKH).2)
    by_cases hwS : w ∈ S
    · -- `w ∈ S`: case split on whether any of `u1, u2, u3` lie outside `S`!
      by_cases h1S : u1 ∈ S <;> by_cases h2S : u2 ∈ S <;> by_cases h3S : u3 ∈ S
      · -- All 3 in `S.erase w`: pick `e ∈ H \ S` (`|H| >= 7`) and apply `cert_aug_five_label_avoid3`!
        have hHS_pos : 0 < (H \ S).card := by
          have hH7 : 7 ≤ H.card := hKH7.trans (card_le_card inter_subset_right)
          rw [card_sdiff_of_subset hSH, hsys.1]; omega
        obtain ⟨e, he⟩ := Finset.card_pos.mp hHS_pos
        have heH := (mem_sdiff.mp he).1; have heS := (mem_sdiff.mp he).2
        have hSelH : insert e (S.erase w) ⊆ H := insert_subset heH ((erase_subset _ _).trans hSH)
        have hwnot : w ∉ insert e (S.erase w) := fun hm => by
          rcases mem_insert.mp hm with rfl | hm'
          · exact heS hwS
          · exact (mem_erase.mp hm').1 rfl
        rcases cert_aug_five_label_avoid3 hsys hwS
            (mem_erase.mpr ⟨hw1.ne.symm, h1S⟩) (mem_erase.mpr ⟨hw2.ne.symm, h2S⟩) (mem_erase.mpr ⟨hw3.ne.symm, h3S⟩)
            h12 h13 h23 heS (mem_filter.mp heH).2 with hp | hp | hp
        · exact ctx.hnoR (bipPath5_close_outside_vertex (hdisj_HP.mono_left hSelH) hp hwnot hwP hw1 hw2)
        · exact ctx.hnoR (bipPath5_close_outside_vertex (hdisj_HP.mono_left hSelH) hp hwnot hwP hw1 hw3)
        · exact ctx.hnoR (bipPath5_close_outside_vertex (hdisj_HP.mono_left hSelH) hp hwnot hwP hw2 hw3)
      · -- `u1 ∈ S, u3 ∉ S`: `ext1` avoiding `w`!
        have hSelH : insert u3 (S.erase w) ⊆ H := insert_subset hu3H ((erase_subset _ _).trans hSH)
        have hwnot : w ∉ insert u3 (S.erase w) := fun hm => by
          rcases mem_insert.mp hm with rfl | hm'; exact h3S hwS; exact (mem_erase.mp hm').1 rfl
        exact ctx.hnoR (bipPath5_close_outside_vertex (hdisj_HP.mono_left hSelH)
          (cert_aug_five_label_ext1 hsys h1S hwS hw1.ne h3S (mem_filter.mp hu3H).2) hwnot hwP hw1 hw3)
      · -- `u1 ∈ S, u2 ∉ S`: `ext1` avoiding `w`!
        have hSelH : insert u2 (S.erase w) ⊆ H := insert_subset hu2H ((erase_subset _ _).trans hSH)
        have hwnot : w ∉ insert u2 (S.erase w) := fun hm => by
          rcases mem_insert.mp hm with rfl | hm'; exact h2S hwS; exact (mem_erase.mp hm').1 rfl
        exact ctx.hnoR (bipPath5_close_outside_vertex (hdisj_HP.mono_left hSelH)
          (cert_aug_five_label_ext1 hsys h1S hwS hw1.ne h2S (mem_filter.mp hu2H).2) hwnot hwP hw1 hw2)
      · -- `u2, u3 ∉ S`: `ext2` avoiding `w`!
        obtain ⟨S4, hS4sub, _, hp⟩ := cert_aug_five_label_ext2 hsys hwS h2S h3S h23
          (mem_filter.mp hu2H).2 (mem_filter.mp hu3H).2
        have hSelH : insert u2 (insert u3 S4) ⊆ H :=
          insert_subset hu2H (insert_subset hu3H ((hS4sub.trans (erase_subset _ _)).trans hSH))
        have hwnot : w ∉ insert u2 (insert u3 S4) := fun hm => by
          rcases mem_insert.mp hm with rfl | hm1
          · exact h2S hwS
          · rcases mem_insert.mp hm1 with rfl | hm2
            · exact h3S hwS
            · exact (mem_erase.mp (hS4sub hm2)).1 rfl
        exact ctx.hnoR (bipPath5_close_outside_vertex (hdisj_HP.mono_left hSelH) hp hwnot hwP hw2 hw3)
      · -- `u1 ∉ S, u2 ∈ S`: `ext1` avoiding `w`!
        have hSelH : insert u1 (S.erase w) ⊆ H := insert_subset hu1H ((erase_subset _ _).trans hSH)
        have hwnot : w ∉ insert u1 (S.erase w) := fun hm => by
          rcases mem_insert.mp hm with rfl | hm'; exact h1S hwS; exact (mem_erase.mp hm').1 rfl
        exact ctx.hnoR (bipPath5_close_outside_vertex (hdisj_HP.mono_left hSelH)
          (cert_aug_five_label_ext1 hsys h2S hwS hw2.ne h1S (mem_filter.mp hu1H).2) hwnot hwP hw2 hw1)
      · -- `u1, u3 ∉ S`: `ext2` avoiding `w`!
        obtain ⟨S4, hS4sub, _, hp⟩ := cert_aug_five_label_ext2 hsys hwS h1S h3S h13
          (mem_filter.mp hu1H).2 (mem_filter.mp hu3H).2
        have hSelH : insert u1 (insert u3 S4) ⊆ H :=
          insert_subset hu1H (insert_subset hu3H ((hS4sub.trans (erase_subset _ _)).trans hSH))
        have hwnot : w ∉ insert u1 (insert u3 S4) := fun hm => by
          rcases mem_insert.mp hm with rfl | hm1
          · exact h1S hwS
          · rcases mem_insert.mp hm1 with rfl | hm2
            · exact h3S hwS
            · exact (mem_erase.mp (hS4sub hm2)).1 rfl
        exact ctx.hnoR (bipPath5_close_outside_vertex (hdisj_HP.mono_left hSelH) hp hwnot hwP hw1 hw3)
      · -- `u1, u2 ∉ S`: `ext2` avoiding `w`!
        obtain ⟨S4, hS4sub, _, hp⟩ := cert_aug_five_label_ext2 hsys hwS h1S h2S h12
          (mem_filter.mp hu1H).2 (mem_filter.mp hu2H).2
        have hSelH : insert u1 (insert u2 S4) ⊆ H :=
          insert_subset hu1H (insert_subset hu2H ((hS4sub.trans (erase_subset _ _)).trans hSH))
        have hwnot : w ∉ insert u1 (insert u2 S4) := fun hm => by
          rcases mem_insert.mp hm with rfl | hm1
          · exact h1S hwS
          · rcases mem_insert.mp hm1 with rfl | hm2
            · exact h2S hwS
            · exact (mem_erase.mp (hS4sub hm2)).1 rfl
        exact ctx.hnoR (bipPath5_close_outside_vertex (hdisj_HP.mono_left hSelH) hp hwnot hwP hw1 hw2)
      · -- `u1, u2, u3 ∉ S`: `ext2` on `u1, u2` avoiding `w`!
        obtain ⟨S4, hS4sub, _, hp⟩ := cert_aug_five_label_ext2 hsys hwS h1S h2S h12
          (mem_filter.mp hu1H).2 (mem_filter.mp hu2H).2
        have hSelH : insert u1 (insert u2 S4) ⊆ H :=
          insert_subset hu1H (insert_subset hu2H ((hS4sub.trans (erase_subset _ _)).trans hSH))
        have hwnot : w ∉ insert u1 (insert u2 S4) := fun hm => by
          rcases mem_insert.mp hm with rfl | hm1
          · exact h1S hwS
          · rcases mem_insert.mp hm1 with rfl | hm2
            · exact h2S hwS
            · exact (mem_erase.mp (hS4sub hm2)).1 rfl
        exact ctx.hnoR (bipPath5_close_outside_vertex (hdisj_HP.mono_left hSelH) hp hwnot hwP hw1 hw2)
    · -- `w ∉ S`: `hpath10 u1 u2` uses `Sel ⊆ S ∪ {u1, u2}`, which automatically avoids `w`!
      obtain ⟨Sel, hSel, _, _, hp⟩ := hpath10 u1 hu1H u2 hu2H h12
      have hSelH : Sel ⊆ H := hSel.trans (union_subset hSH (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption))
      have hwnot : w ∉ Sel := fun hm => by
        rcases mem_union.mp (hSel hm) with hS' | h12'
        · exact hwS hS'
        · simp only [mem_insert, mem_singleton] at h12'
          rcases h12' with h | h
          · exact hw1.ne h
          · exact hw2.ne h
      exact ctx.hnoR (bipPath5_close_outside_vertex (hdisj_HP.mono_left hSelH) hp hwnot hwP hw1 hw2)

/-- **Five-Label Exclusion Theorem (Paper §11.2 line 3722):**
    Six rows seeing `>= 4` of five labels with each label used `>= 3` times are impossible. -/
private theorem aug_five_label_impossible {V : Type*} [Fintype V] [DecidableEq V]
    {R B : SimpleGraph V} {Labs Rows K : Finset V}
    (ctx : AugCtx R B Labs Rows K)
    {S P : Finset V} (hSRows : S ⊆ Rows) (hPLabs : P ⊆ Labs)
    (hsys : IsFiveLabelSystem S P R.Adj) : False := by
  set H := Rows.filter fun x => 2 ≤ (P.filter (R.Adj x)).card
  have hKH3 : (K ∩ H).card ≤ 3 := aug_five_label_KH_le_three ctx hSRows hPLabs hsys
  have hHRows : H ⊆ Rows := filter_subset _ _
  have hSH : S ⊆ H := fun x hx => mem_filter.mpr ⟨hSRows hx, by have := hsys.2.2.1 x hx; omega⟩
  have hdisj_HP : Disjoint H P := (ctx.hdisj.mono hPLabs hHRows).symm
  set D := K \ H
  have hD6 : 6 ≤ D.card := by have := card_sdiff_add_card_inter K H; rw [ctx.hKcard] at this; change D.card + _ = 9 at this; omega
  have hD_B : ∀ y ∈ D, 4 ≤ (P.filter (B.Adj y)).card := fun y hy => by
    have hyR : y ∈ Rows := ctx.hKRows (mem_sdiff.mp hy).1
    have hlt : (P.filter (R.Adj y)).card < 2 := by
      by_contra h2; exact (mem_sdiff.mp hy).2 (mem_filter.mpr ⟨hyR, by omega⟩)
    have := ctx.deg_R_add_B_labs hPLabs hyR; rw [hsys.2.1] at this; omega
  -- If every `p ∈ P` has `>= 3` blue contacts in `D`, extract a blue five-label system and contradict `KH_B <= 3`!
  by_cases hall3 : ∀ p ∈ P, 3 ≤ (D.filter fun x => B.Adj x p).card
  · obtain ⟨D6, hD6sub, hBsys⟩ := extract_five_label_six hsys.2.1 hD6 hD_B hall3
    have hBKH3 := aug_five_label_KH_le_three ctx.swap (hD6sub.trans (sdiff_subset.trans ctx.hKRows)) hPLabs hBsys
    have hD_sub_B : D ⊆ K ∩ (Rows.filter fun x => 2 ≤ (P.filter (B.Adj x)).card) := fun y hy =>
      mem_inter.mpr ⟨(mem_sdiff.mp hy).1, mem_filter.mpr ⟨ctx.hKRows (mem_sdiff.mp hy).1, by have := hD_B y hy; omega⟩⟩
    have := card_le_card hD_sub_B; omega
  · -- Otherwise some `p ∈ P` sees `<= 2` of `D` in blue -> Reusable Core Lemma B!
    push Not at hall3
    obtain ⟨p, hpP, hplow⟩ := hall3
    have hplow' : (D.filter (B.Adj p)).card ≤ 2 := by
      have hEq : D.filter (B.Adj p) = D.filter fun x => B.Adj x p := by
        ext x; simp only [mem_filter, B.adj_comm]
      rw [hEq]; omega
    -- Each `y ∈ D` has `<= 1` red link to `K ∩ H` (by closing a 10-path via `y`)!
    have hD_R : ∀ y ∈ D, ((K ∩ H).filter (R.Adj y)).card ≤ 1 := fun y hy => by
      by_contra hgt
      obtain ⟨u, huf, v, hvf, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < ((K ∩ H).filter (R.Adj y)).card)
      have huH := (mem_inter.mp (mem_filter.mp huf).1).2
      have hvH := (mem_inter.mp (mem_filter.mp hvf).1).2
      have hyH : y ∉ H := (mem_sdiff.mp hy).2
      have hyP : y ∉ P := fun hm => Finset.disjoint_left.mp ctx.hdisj (hPLabs hm) (ctx.hKRows (mem_sdiff.mp hy).1)
      have hclose : ∀ (Sel : Finset V) (hSelH : Sel ⊆ H) (hu : u ∈ Sel) (hv : v ∈ Sel),
          HasBipPath (fun (z : P) (x : Sel) => R.Adj x.1 z.1) 5 ⟨u, hu⟩ ⟨v, hv⟩ → False :=
        fun Sel hSelH _ _ hp => ctx.hnoR (bipPath5_close_outside_vertex (hdisj_HP.mono_left hSelH) hp
          (fun hm => hyH (hSelH hm)) hyP (mem_filter.mp huf).2 (mem_filter.mp hvf).2)
      by_cases huS : u ∈ S <;> by_cases hvS : v ∈ S
      · exact hclose S hSH huS hvS (cert_aug_five_label_internal hsys huS hvS huv)
      · obtain ⟨w, hw⟩ := Finset.card_pos.mp (by rw [card_erase_of_mem huS, hsys.1]; omega : 0 < (S.erase u).card)
        exact hclose (insert v (S.erase w)) (insert_subset hvH ((erase_subset _ _).trans hSH))
          (mem_insert_of_mem (mem_erase.mpr ⟨(mem_erase.mp hw).1.symm, huS⟩)) (mem_insert_self _ _)
          (cert_aug_five_label_ext1 hsys huS (mem_erase.mp hw).2 (mem_erase.mp hw).1 hvS (mem_filter.mp hvH).2)
      · obtain ⟨w, hw⟩ := Finset.card_pos.mp (by rw [card_erase_of_mem hvS, hsys.1]; omega : 0 < (S.erase v).card)
        exact hclose (insert u (S.erase w)) (insert_subset huH ((erase_subset _ _).trans hSH))
          (mem_insert_self _ _) (mem_insert_of_mem (mem_erase.mpr ⟨(mem_erase.mp hw).1.symm, hvS⟩))
          (cert_aug_five_label_ext1 hsys hvS (mem_erase.mp hw).2 (mem_erase.mp hw).1 huS (mem_filter.mp huH).2).symm
      · obtain ⟨w, hwS⟩ := Finset.card_pos.mp (by rw [hsys.1]; omega : 0 < S.card)
        obtain ⟨S4, hS4sub, _, hp⟩ := cert_aug_five_label_ext2 hsys hwS huS hvS huv
          (mem_filter.mp huH).2 (mem_filter.mp hvH).2
        exact hclose (insert u (insert v S4))
          (insert_subset huH (insert_subset hvH ((hS4sub.trans (erase_subset _ _)).trans hSH)))
          (mem_insert_self _ _) (mem_insert_of_mem (mem_insert_self _ _)) hp
    exact aug_core_low_label_false ctx hPLabs hsys.2.1 hKH3 hD_B hD_R hpP hplow'

/-! ## Section 3: Six Rows with Three Omissions (Paper §11.3 lines 3726-3739) -/

/-- **Three-Omissions Exclusion Theorem (Paper §11.3 lines 3726-3739):**
    Six rows `S` missing at most `3` red incidences in total to a `5`-set `P ⊆ Labs`,
    with any row missing `3` seeing all `3` of `Labs \ P` in red, are impossible. -/
private theorem aug_three_omissions_impossible {V : Type*} [Fintype V] [DecidableEq V]
    {R B : SimpleGraph V} {Labs Rows K : Finset V}
    (ctx : AugCtx R B Labs Rows K)
    {S P : Finset V} (hSRows : S ⊆ Rows) (hPLabs : P ⊆ Labs)
    (hS : S.card = 6) (hP : P.card = 5)
    (hmiss : ((S ×ˢ P).filter fun p => ¬ R.Adj p.1 p.2).card ≤ 3)
    (hmiss3Q : ∀ x ∈ S, (P.filter fun y => ¬ R.Adj x y).card = 3 → ∀ q ∈ Labs \ P, R.Adj x q) :
    False := by
  set Q := Labs \ P
  have hQcard : Q.card = 3 := by rw [card_sdiff_of_subset hPLabs, ctx.hLabs, hP]
  have hQLabs : Q ⊆ Labs := sdiff_subset
  set H := Rows.filter fun x => 2 ≤ (P.filter (R.Adj x)).card
  have hHRows : H ⊆ Rows := filter_subset _ _
  have hSH : S ⊆ H := fun x hx => by
    have hm3 : (P.filter fun y => ¬ R.Adj x y).card ≤ 3 :=
      (card_le_of_inj' (s := P.filter fun y => ¬ R.Adj x y) (fun y => (x, y))
        (fun y hy => mem_filter.mpr ⟨mem_product.mpr ⟨hx, (mem_filter.mp hy).1⟩, (mem_filter.mp hy).2⟩)
        (fun _ _ _ _ h => (Prod.mk.inj h).2)).trans hmiss
    have htot := card_filter_add_neg' P (R.Adj x)
    exact mem_filter.mpr ⟨hSRows hx, by omega⟩
  have hH6 : 6 ≤ H.card := by have := card_le_card hSH; omega
  have hdisj_HP : Disjoint H P := (ctx.hdisj.mono hPLabs hHRows).symm
  -- Non-avoidance 10-edge red paths inside `S ∪ {u, v}` for any distinct `u, v ∈ H`!
  have hpath10 : ∀ u ∈ H, ∀ v ∈ H, u ≠ v →
      ∃ Sel ⊆ S ∪ {u, v}, ∃ (hu : u ∈ Sel) (hv : v ∈ Sel),
        HasBipPath (fun (y : P) (x : Sel) => R.Adj x.1 y.1) 5 ⟨u, hu⟩ ⟨v, hv⟩ := by
    intro u hu v hv huv
    by_cases huS : u ∈ S <;> by_cases hvS : v ∈ S
    · exact ⟨S, subset_union_left, huS, hvS, cert_aug_dummy_square_21 hS hP hmiss huS hvS huv⟩
    · obtain ⟨S4, hS4sub, _, hp⟩ := cert_aug_three_omissions_ext1_any hS hP hmiss huS hvS (mem_filter.mp hv).2
      refine ⟨insert u (insert v S4), ?_, mem_insert_self _ _, mem_insert_of_mem (mem_insert_self _ _), hp⟩
      intro x hx; rcases mem_insert.mp hx with rfl | hx1
      · exact mem_union_right _ (by simp)
      · rcases mem_insert.mp hx1 with rfl | hx2
        · exact mem_union_right _ (by simp)
        · exact mem_union_left _ (erase_subset _ _ (hS4sub hx2))
    · obtain ⟨S4, hS4sub, _, hp⟩ := cert_aug_three_omissions_ext1_any hS hP hmiss hvS huS (mem_filter.mp hu).2
      refine ⟨insert v (insert u S4), ?_, mem_insert_of_mem (mem_insert_self _ _), mem_insert_self _ _, hp.symm⟩
      intro x hx; rcases mem_insert.mp hx with rfl | hx1
      · exact mem_union_right _ (by simp)
      · rcases mem_insert.mp hx1 with rfl | hx2
        · exact mem_union_right _ (by simp)
        · exact mem_union_left _ (erase_subset _ _ (hS4sub hx2))
    · obtain ⟨w, hwS⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
      obtain ⟨S4, hS4sub, _, hp⟩ := cert_aug_three_omissions_ext2 hS hP hmiss hwS huS hvS huv
        (mem_filter.mp hu).2 (mem_filter.mp hv).2
      refine ⟨insert u (insert v S4), ?_, mem_insert_self _ _, mem_insert_of_mem (mem_insert_self _ _), hp⟩
      intro x hx; rcases mem_insert.mp hx with rfl | hx1
      · exact mem_union_right _ (by simp)
      · rcases mem_insert.mp hx1 with rfl | hx2
        · exact mem_union_right _ (by simp)
        · exact mem_union_left _ (erase_subset _ _ (hS4sub hx2))
  -- Red bounds on `Q` and `K \ H` hold unconditionally from `hpath10`!
  have hQ_R : ∀ q ∈ Q, (H.filter (R.Adj q)).card ≤ 1 := fun q hq => by
    by_contra hgt
    obtain ⟨u, huf, v, hvf, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < (H.filter (R.Adj q)).card)
    obtain ⟨Sel, hSel, _, _, hp⟩ := hpath10 u (mem_filter.mp huf).1 v (mem_filter.mp hvf).1 huv
    have hSelH : Sel ⊆ H := hSel.trans (union_subset hSH (by
      intro x hx; simp at hx; rcases hx with rfl | rfl; exact (mem_filter.mp huf).1; exact (mem_filter.mp hvf).1))
    exact ctx.hnoR (bipPath5_close_outside_vertex (hdisj_HP.mono_left hSelH) hp
      (fun hm => Finset.disjoint_left.mp ctx.hdisj (mem_sdiff.mp hq).1 (hHRows (hSelH hm)))
      (mem_sdiff.mp hq).2 (mem_filter.mp huf).2 (mem_filter.mp hvf).2)
  have hKY_R : ∀ y ∈ K \ H, (H.filter (R.Adj y)).card ≤ 1 := fun y hy => by
    by_contra hgt
    obtain ⟨u, huf, v, hvf, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < (H.filter (R.Adj y)).card)
    obtain ⟨Sel, hSel, _, _, hp⟩ := hpath10 u (mem_filter.mp huf).1 v (mem_filter.mp hvf).1 huv
    have hSelH : Sel ⊆ H := hSel.trans (union_subset hSH (by
      intro x hx; simp at hx; rcases hx with rfl | rfl; exact (mem_filter.mp huf).1; exact (mem_filter.mp hvf).1))
    exact ctx.hnoR (bipPath5_close_outside_vertex (hdisj_HP.mono_left hSelH) hp
      (fun hm => (mem_sdiff.mp hy).2 (hSelH hm))
      (fun hm => Finset.disjoint_left.mp ctx.hdisj (hPLabs hm) (ctx.hKRows (mem_sdiff.mp hy).1))
      (mem_filter.mp huf).2 (mem_filter.mp hvf).2)
  -- Establish `|K ∩ H| <= 3` via Reusable Core Lemma A (handling the row-star obstruction at `|K ∩ H| >= 7`)!
  have hKH3 : (K ∩ H).card ≤ 3 := by
    refine aug_core_KH_le_three ctx hPLabs hP hHRows hH6 ?_ hQ_R hKY_R ?_
    · intro y hy
      have hlt : (P.filter (R.Adj y)).card < 2 := by
        by_contra h2; exact (mem_sdiff.mp hy).2 (mem_filter.mpr ⟨(mem_sdiff.mp hy).1, by omega⟩)
      have htot := ctx.deg_R_add_B_labs hPLabs (mem_sdiff.mp hy).1
      rw [hP] at htot; omega
    · intro hKH7 w hwKH
      by_contra hgt
      obtain ⟨T3, hT3sub, hT3c⟩ := exists_subset_card_eq (by omega : 3 ≤ ((K ∩ H).filter (R.Adj w)).card)
      obtain ⟨u1, u2, u3, h12, h13, h23, hT3eq⟩ := Finset.card_eq_three.mp hT3c
      have hu1f : u1 ∈ (K ∩ H).filter (R.Adj w) := hT3sub (hT3eq ▸ by simp)
      have hu2f : u2 ∈ (K ∩ H).filter (R.Adj w) := hT3sub (hT3eq ▸ by simp)
      have hu3f : u3 ∈ (K ∩ H).filter (R.Adj w) := hT3sub (hT3eq ▸ by simp)
      have hu1H : u1 ∈ H := (mem_inter.mp (mem_filter.mp hu1f).1).2
      have hu2H : u2 ∈ H := (mem_inter.mp (mem_filter.mp hu2f).1).2
      have hu3H : u3 ∈ H := (mem_inter.mp (mem_filter.mp hu3f).1).2
      have hw1 : R.Adj w u1 := (mem_filter.mp hu1f).2
      have hw2 : R.Adj w u2 := (mem_filter.mp hu2f).2
      have hw3 : R.Adj w u3 := (mem_filter.mp hu3f).2
      have hwP : w ∉ P := fun hm => Finset.disjoint_left.mp ctx.hdisj (hPLabs hm) (hHRows (mem_inter.mp hwKH).2)
      by_cases hwS : w ∈ S
      · -- Helper for `ext1` / `ext2` avoiding `w ∈ S`!
        have hclose_ext1 : ∀ u e, u ∈ S.erase w → e ∈ H → e ∉ S → R.Adj w u → R.Adj w e → False := by
          intro u e huSw heH heS hwu hwe
          have hSelH : insert e (S.erase w) ⊆ H := insert_subset heH ((erase_subset _ _).trans hSH)
          have hwnot : w ∉ insert e (S.erase w) := fun hm => by
            rcases mem_insert.mp hm with rfl | hm'; exact heS hwS; exact (mem_erase.mp hm').1 rfl
          exact ctx.hnoR (bipPath5_close_outside_vertex (hdisj_HP.mono_left hSelH)
            (cert_aug_three_omissions_ext1 hS hP hmiss hwS huSw heS (mem_filter.mp heH).2) hwnot hwP hwu hwe)
        have hclose_ext2 : ∀ e1 e2, e1 ∈ H → e2 ∈ H → e1 ∉ S → e2 ∉ S → e1 ≠ e2 →
            R.Adj w e1 → R.Adj w e2 → False := by
          intro e1 e2 he1H he2H he1S he2S he12 hwe1 hwe2
          obtain ⟨S4, hS4sub, _, hp⟩ := cert_aug_three_omissions_ext2 hS hP hmiss hwS he1S he2S he12
            (mem_filter.mp he1H).2 (mem_filter.mp he2H).2
          have hSelH : insert e1 (insert e2 S4) ⊆ H :=
            insert_subset he1H (insert_subset he2H ((hS4sub.trans (erase_subset _ _)).trans hSH))
          have hwnot : w ∉ insert e1 (insert e2 S4) := fun hm => by
            rcases mem_insert.mp hm with rfl | hm1
            · exact he1S hwS
            · rcases mem_insert.mp hm1 with rfl | hm2
              · exact he2S hwS
              · exact (mem_erase.mp (hS4sub hm2)).1 rfl
          exact ctx.hnoR (bipPath5_close_outside_vertex (hdisj_HP.mono_left hSelH) hp hwnot hwP hwe1 hwe2)
        by_cases h1S : u1 ∈ S <;> by_cases h2S : u2 ∈ S <;> by_cases h3S : u3 ∈ S
        · -- All 3 in `S.erase w`: run `cert_aug_three_omissions_avoid3` for EVERY `e ∈ E = H \ S`!
          set E := H \ S
          have hE_pos : 0 < E.card := by
            have hH7 : 7 ≤ H.card := hKH7.trans (card_le_card inter_subset_right)
            rw [card_sdiff_of_subset hSH, hS]; omega
          have he_obst : ∀ e ∈ E, ∃ d ∈ S.erase w, (∀ x ∈ S.erase d, ∀ y ∈ P, R.Adj x y) ∧
              (P.filter (R.Adj d)).card = 2 ∧ P.filter (R.Adj e) = P.filter (R.Adj d) := by
            intro e he
            have heH := (mem_sdiff.mp he).1; have heS := (mem_sdiff.mp he).2
            have hSelH : insert e (S.erase w) ⊆ H := insert_subset heH ((erase_subset _ _).trans hSH)
            have hwnot : w ∉ insert e (S.erase w) := fun hm => by
              rcases mem_insert.mp hm with rfl | hm'; exact heS hwS; exact (mem_erase.mp hm').1 rfl
            rcases cert_aug_three_omissions_avoid3 hS hP hmiss hwS
                (mem_erase.mpr ⟨hw1.ne.symm, h1S⟩) (mem_erase.mpr ⟨hw2.ne.symm, h2S⟩) (mem_erase.mpr ⟨hw3.ne.symm, h3S⟩)
                h12 h13 h23 heS (mem_filter.mp heH).2 with hp | hp | hp | hrow
            · exact (ctx.hnoR (bipPath5_close_outside_vertex (hdisj_HP.mono_left hSelH) hp hwnot hwP hw1 hw2)).elim
            · exact (ctx.hnoR (bipPath5_close_outside_vertex (hdisj_HP.mono_left hSelH) hp hwnot hwP hw1 hw3)).elim
            · exact (ctx.hnoR (bipPath5_close_outside_vertex (hdisj_HP.mono_left hSelH) hp hwnot hwP hw2 hw3)).elim
            · exact hrow
          obtain ⟨e0, he0⟩ := Finset.card_pos.mp hE_pos
          obtain ⟨d, hdSw, hF_full, hd2, _⟩ := he_obst e0 he0
          have hdS : d ∈ S := erase_subset _ _ hdSw
          set F := S.erase d
          have hFcard : F.card = 5 := by rw [card_erase_of_mem hdS, hS]
          have hd_miss3 : (P.filter fun y => ¬ R.Adj d y).card = 3 := by
            have := card_filter_add_neg' P (R.Adj d); omega
          have hd_Qred : ∀ q ∈ Q, R.Adj d q := hmiss3Q d hdS hd_miss3
          -- Every `q ∈ Q` is full BLUE to `H.erase d`!
          have hQ_blue : ∀ x ∈ H.erase d, ∀ q ∈ Q, B.Adj x q := fun x hx q hq => by
            refine (ctx.cross_B_iff_not_R (hQLabs hq) (hHRows (erase_subset _ _ hx))).mpr fun hRxq => ?_
            have h2 := Finset.one_lt_card.mpr
              ⟨x, mem_filter.mpr ⟨erase_subset _ _ hx, hRxq.symm⟩,
               d, mem_filter.mpr ⟨hSH hdS, (hd_Qred q hq).symm⟩, (mem_erase.mp hx).1⟩
            have := hQ_R q hq; omega
          -- Every `e ∈ E` has the EXACT same red `P`-neighborhood as `d`!
          have hE_eq_d : ∀ e ∈ E, P.filter (R.Adj e) = P.filter (R.Adj d) := fun e he => by
            obtain ⟨d', hd'Sw, _, hd'2, heq⟩ := he_obst e he
            have hd'd : d' = d := by
              by_contra hne
              have hall5 : P.filter (R.Adj d') = P :=
                Finset.filter_true_of_mem fun y hy => hF_full d' (mem_erase.mpr ⟨hne, erase_subset _ _ hd'Sw⟩) y hy
              rw [hall5, hP] at hd'2; omega
            rw [heq, hd'd]
          set P3 := P.filter fun y => ¬ R.Adj d y
          have hP3_card : P3.card = 3 := hd_miss3
          have hP3_sub : P3 ⊆ P := filter_subset _ _
          have hP3_blue_d : ∀ p ∈ P3, B.Adj d p := fun p hp =>
            (ctx.cross_B_iff_not_R (hPLabs (hP3_sub hp)) (hSRows hdS)).mpr (mem_filter.mp hp).2
          have hP3_blue_E : ∀ e ∈ E, ∀ p ∈ P3, B.Adj e p := fun e he p hp =>
            (ctx.cross_B_iff_not_R (hPLabs (hP3_sub hp)) (hHRows (mem_sdiff.mp he).1)).mpr fun hRep => by
              have hm : p ∈ P.filter (R.Adj d) := hE_eq_d e he ▸ mem_filter.mpr ⟨hP3_sub hp, hRep⟩
              exact (mem_filter.mp hp).2 (mem_filter.mp hm).2
          obtain ⟨q1, q2, q3, hq12, hq13, hq23, hQeq⟩ := Finset.card_eq_three.mp hQcard
          have hq1Q : q1 ∈ Q := hQeq ▸ by simp
          have hq2Q : q2 ∈ Q := hQeq ▸ by simp
          have hq3Q : q3 ∈ Q := hQeq ▸ by simp
          have hne_LR : ∀ a ∈ Labs, ∀ r ∈ Rows, a ≠ r := fun a ha r hr h => Finset.disjoint_left.mp ctx.hdisj ha (h ▸ hr)
          have hne_RL : ∀ r ∈ Rows, ∀ a ∈ Labs, r ≠ a := fun r hr a ha => (hne_LR a ha r hr).symm
          have hne_PQ : ∀ a ∈ P, ∀ b ∈ Q, a ≠ b := fun a ha b hb h => (mem_sdiff.mp hb).2 (h ▸ ha)
          by_cases hE3 : 3 ≤ E.card
          · -- `|E| >= 3`: explicit blue `C_{12}` via `Q`, 2 of `F`, 3 of `E`, `d`, and `P3`!
            obtain ⟨E3, hE3sub, hE3c⟩ := exists_subset_card_eq hE3
            obtain ⟨e1, e2, e3, he12, he13, he23, hE3eq⟩ := Finset.card_eq_three.mp hE3c
            have he1 : e1 ∈ E := hE3sub (hE3eq ▸ by simp)
            have he2 : e2 ∈ E := hE3sub (hE3eq ▸ by simp)
            have he3 : e3 ∈ E := hE3sub (hE3eq ▸ by simp)
            obtain ⟨F2, hF2sub, hF2c⟩ := exists_subset_card_eq (by omega : 2 ≤ F.card)
            obtain ⟨f1, f2, hf12, hF2eq⟩ := Finset.card_eq_two.mp hF2c
            have hf1F : f1 ∈ F := hF2sub (hF2eq ▸ by simp)
            have hf2F : f2 ∈ F := hF2sub (hF2eq ▸ by simp)
            obtain ⟨p1, p2, p3, hp12, hp13, hp23, hP3eq⟩ := Finset.card_eq_three.mp hP3_card
            have hp1 : p1 ∈ P3 := hP3eq ▸ by simp
            have hp2 : p2 ∈ P3 := hP3eq ▸ by simp
            have hp3 : p3 ∈ P3 := hP3eq ▸ by simp
            have hE_Hd : ∀ e ∈ E, e ∈ H.erase d := fun e he => mem_erase.mpr ⟨fun h => (mem_sdiff.mp he).2 (h ▸ hdS), (mem_sdiff.mp he).1⟩
            have hF_Hd : ∀ f ∈ F, f ∈ H.erase d := fun f hf => mem_erase.mpr ⟨(mem_erase.mp hf).1, hSH (erase_subset _ _ hf)⟩
            have hne_ES : ∀ e ∈ E, ∀ x ∈ S, e ≠ x := fun e he x hx h => (mem_sdiff.mp he).2 (h ▸ hx)
            apply ctx.hnoB
            refine cycle12_of_12 e1 q1 f1 q2 f2 q3 e2 p1 d p2 e3 p3 ?_
              (hQ_blue e1 (hE_Hd e1 he1) q1 hq1Q) (hQ_blue f1 (hF_Hd f1 hf1F) q1 hq1Q).symm
              (hQ_blue f1 (hF_Hd f1 hf1F) q2 hq2Q) (hQ_blue f2 (hF_Hd f2 hf2F) q2 hq2Q).symm
              (hQ_blue f2 (hF_Hd f2 hf2F) q3 hq3Q) (hQ_blue e2 (hE_Hd e2 he2) q3 hq3Q).symm
              (hP3_blue_E e2 he2 p1 hp1) (hP3_blue_d p1 hp1).symm
              (hP3_blue_d p2 hp2) (hP3_blue_E e3 he3 p2 hp2).symm
              (hP3_blue_E e3 he3 p3 hp3) (hP3_blue_E e1 he1 p3 hp3).symm
            have he1R := hHRows (mem_sdiff.mp he1).1
            have he2R := hHRows (mem_sdiff.mp he2).1
            have he3R := hHRows (mem_sdiff.mp he3).1
            have hf1R := hSRows (erase_subset _ _ hf1F)
            have hf2R := hSRows (erase_subset _ _ hf2F)
            have hdR := hSRows hdS
            simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
            refine ⟨⟨hne_RL e1 he1R q1 (hQLabs hq1Q), hne_ES e1 he1 f1 (erase_subset _ _ hf1F), hne_RL e1 he1R q2 (hQLabs hq2Q),
              hne_ES e1 he1 f2 (erase_subset _ _ hf2F), hne_RL e1 he1R q3 (hQLabs hq3Q), he12,
              hne_RL e1 he1R p1 (hPLabs (hP3_sub hp1)), hne_ES e1 he1 d hdS, hne_RL e1 he1R p2 (hPLabs (hP3_sub hp2)),
              he13, hne_RL e1 he1R p3 (hPLabs (hP3_sub hp3))⟩,
              ⟨hne_LR q1 (hQLabs hq1Q) f1 hf1R, hq12, hne_LR q1 (hQLabs hq1Q) f2 hf2R, hq13,
              hne_LR q1 (hQLabs hq1Q) e2 he2R, (hne_PQ p1 (hP3_sub hp1) q1 hq1Q).symm,
              hne_LR q1 (hQLabs hq1Q) d hdR, (hne_PQ p2 (hP3_sub hp2) q1 hq1Q).symm,
              hne_LR q1 (hQLabs hq1Q) e3 he3R, (hne_PQ p3 (hP3_sub hp3) q1 hq1Q).symm⟩,
              ⟨hne_RL f1 hf1R q2 (hQLabs hq2Q), hf12, hne_RL f1 hf1R q3 (hQLabs hq3Q),
              (hne_ES e2 he2 f1 (erase_subset _ _ hf1F)).symm, hne_RL f1 hf1R p1 (hPLabs (hP3_sub hp1)),
              (mem_erase.mp hf1F).1, hne_RL f1 hf1R p2 (hPLabs (hP3_sub hp2)),
              (hne_ES e3 he3 f1 (erase_subset _ _ hf1F)).symm, hne_RL f1 hf1R p3 (hPLabs (hP3_sub hp3))⟩,
              ⟨hne_LR q2 (hQLabs hq2Q) f2 hf2R, hq23, hne_LR q2 (hQLabs hq2Q) e2 he2R,
              (hne_PQ p1 (hP3_sub hp1) q2 hq2Q).symm, hne_LR q2 (hQLabs hq2Q) d hdR,
              (hne_PQ p2 (hP3_sub hp2) q2 hq2Q).symm, hne_LR q2 (hQLabs hq2Q) e3 he3R,
              (hne_PQ p3 (hP3_sub hp3) q2 hq2Q).symm⟩,
              ⟨hne_RL f2 hf2R q3 (hQLabs hq3Q), (hne_ES e2 he2 f2 (erase_subset _ _ hf2F)).symm,
              hne_RL f2 hf2R p1 (hPLabs (hP3_sub hp1)), (mem_erase.mp hf2F).1,
              hne_RL f2 hf2R p2 (hPLabs (hP3_sub hp2)), (hne_ES e3 he3 f2 (erase_subset _ _ hf2F)).symm,
              hne_RL f2 hf2R p3 (hPLabs (hP3_sub hp3))⟩,
              ⟨hne_LR q3 (hQLabs hq3Q) e2 he2R, (hne_PQ p1 (hP3_sub hp1) q3 hq3Q).symm,
              hne_LR q3 (hQLabs hq3Q) d hdR, (hne_PQ p2 (hP3_sub hp2) q3 hq3Q).symm,
              hne_LR q3 (hQLabs hq3Q) e3 he3R, (hne_PQ p3 (hP3_sub hp3) q3 hq3Q).symm⟩,
              ⟨hne_RL e2 he2R p1 (hPLabs (hP3_sub hp1)), hne_ES e2 he2 d hdS,
              hne_RL e2 he2R p2 (hPLabs (hP3_sub hp2)), he23, hne_RL e2 he2R p3 (hPLabs (hP3_sub hp3))⟩,
              ⟨hne_LR p1 (hPLabs (hP3_sub hp1)) d hdR, hp12, hne_LR p1 (hPLabs (hP3_sub hp1)) e3 he3R, hp13⟩,
              ⟨hne_RL d hdR p2 (hPLabs (hP3_sub hp2)), (hne_ES e3 he3 d hdS).symm, hne_RL d hdR p3 (hPLabs (hP3_sub hp3))⟩,
              ⟨hne_LR p2 (hPLabs (hP3_sub hp2)) e3 he3R, hp23⟩,
              ⟨hne_RL e3 he3R p3 (hPLabs (hP3_sub hp3)), by simp⟩⟩
          · -- `|E| <= 2`: `|K ∩ F| >= 4`, `|K \ S| >= 3`; build blue `C_{12}` via `Q`, 4 of `F`, 2 of `K \ S`, `d`, and 2 of `P3`!
            have hKS_ge3 : 3 ≤ (K \ S).card := by
              have hsp := card_sdiff_add_card_inter K S
              have hle6 : (K ∩ S).card ≤ 6 := (card_le_card inter_subset_right).trans (by omega)
              rw [ctx.hKcard] at hsp; omega
            have hKF_ge4 : 4 ≤ (K ∩ F).card := by
              have hsub : K ∩ H ⊆ (K ∩ F) ∪ insert d E := fun x hx => by
                obtain ⟨hxK, hxH⟩ := mem_inter.mp hx
                by_cases hxS : x ∈ S
                · by_cases hxd : x = d
                  · exact mem_union_right _ (hxd ▸ mem_insert_self _ _)
                  · exact mem_union_left _ (mem_inter.mpr ⟨hxK, mem_erase.mpr ⟨hxd, hxS⟩⟩)
                · exact mem_union_right _ (mem_insert_of_mem (mem_sdiff.mpr ⟨hxH, hxS⟩))
              have hc := (card_le_card hsub).trans (card_union_le _ _)
              have hc2 := card_insert_le d E
              omega
            -- Every `z ∈ K \ S` has `<= 1` red link into `F` (else close red 10-path inside `S × P` through `z`)!
            have hz_R1 : ∀ z ∈ K \ S, ((K ∩ F).filter (R.Adj z)).card ≤ 1 := fun z hz => by
              by_contra hgt'
              obtain ⟨a, haf, b, hbf, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < ((K ∩ F).filter (R.Adj z)).card)
              have haS : a ∈ S := erase_subset _ _ (mem_inter.mp (mem_filter.mp haf).1).2
              have hbS : b ∈ S := erase_subset _ _ (mem_inter.mp (mem_filter.mp hbf).1).2
              exact ctx.hnoR (bipPath5_close_outside_vertex (hdisj_HP.mono_left hSH)
                (cert_aug_dummy_square_21 hS hP hmiss haS hbS hab) (mem_sdiff.mp hz).2
                (fun hm => Finset.disjoint_left.mp ctx.hdisj (hPLabs hm) (ctx.hKRows (mem_sdiff.mp hz).1))
                (mem_filter.mp haf).2 (mem_filter.mp hbf).2)
            -- Every `z ∈ K \ S` has `>= 2` blue contacts in `P3`!
            have hz_P3 : ∀ z ∈ K \ S, 2 ≤ (P3.filter (B.Adj z)).card := fun z hz => by
              have hzR : z ∈ Rows := ctx.hKRows (mem_sdiff.mp hz).1
              by_cases hzH : z ∈ H
              · have hzE : z ∈ E := mem_sdiff.mpr ⟨hzH, (mem_sdiff.mp hz).2⟩
                have hall : P3.filter (B.Adj z) = P3 := Finset.filter_true_of_mem fun p hp => hP3_blue_E z hzE p hp
                rw [hall, hP3_card]; omega
              · have hlt : (P.filter (R.Adj z)).card < 2 := by
                  by_contra h2; exact hzH (mem_filter.mpr ⟨hzR, by omega⟩)
                have hR1 : (P3.filter (R.Adj z)).card ≤ 1 :=
                  (card_le_card (filter_subset_filter _ hP3_sub)).trans (by omega)
                have htot := ctx.deg_R_add_B_labs (hP3_sub.trans hPLabs) hzR
                rw [hP3_card] at htot; omega
            obtain ⟨z1, hz1, z2, hz2, hz12⟩ := Finset.one_lt_card.mp (by omega : 1 < (K \ S).card)
            have hz1_B : 3 ≤ ((K ∩ F).filter (B.Adj z1)).card := by
              have htot := ctx.deg_R_add_B_K_disj (S := K ∩ F) inter_subset_left (mem_sdiff.mp hz1).1
                (fun hm => (mem_sdiff.mp hz1).2 (erase_subset d S (mem_inter.mp hm).2))
              have := hz_R1 z1 hz1; omega
            have hz2_B : 3 ≤ ((K ∩ F).filter (B.Adj z2)).card := by
              have htot := ctx.deg_R_add_B_K_disj (S := K ∩ F) inter_subset_left (mem_sdiff.mp hz2).1
                (fun hm => (mem_sdiff.mp hz2).2 (erase_subset d S (mem_inter.mp hm).2))
              have := hz_R1 z2 hz2; omega
            obtain ⟨f1, hf1f⟩ := Finset.card_pos.mp (by omega : 0 < ((K ∩ F).filter (B.Adj z1)).card)
            have hf1F : f1 ∈ F := (mem_inter.mp (mem_filter.mp hf1f).1).2
            have hBz1f1 : B.Adj z1 f1 := (mem_filter.mp hf1f).2
            have hf2_pos : 0 < (((K ∩ F).filter (B.Adj z2)).erase f1).card := by
              have := Finset.pred_card_le_card_erase (s := (K ∩ F).filter (B.Adj z2)) (a := f1); omega
            obtain ⟨f2, hf2e⟩ := Finset.card_pos.mp hf2_pos
            have hf21 : f2 ≠ f1 := (mem_erase.mp hf2e).1
            have hf2F : f2 ∈ F := (mem_inter.mp (mem_filter.mp (mem_erase.mp hf2e).2).1).2
            have hBz2f2 : B.Adj z2 f2 := (mem_filter.mp (mem_erase.mp hf2e).2).2
            have hFrem : 2 ≤ ((F.erase f1).erase f2).card := by
              rw [card_erase_of_mem (mem_erase.mpr ⟨hf21, hf2F⟩), card_erase_of_mem hf1F, hFcard]; omega
            obtain ⟨f3, hf3e, f4, hf4e, hf34⟩ := Finset.one_lt_card.mp (by omega : 1 < ((F.erase f1).erase f2).card)
            have hf32 : f3 ≠ f2 := (mem_erase.mp hf3e).1
            have hf31 : f3 ≠ f1 := (mem_erase.mp (mem_erase.mp hf3e).2).1
            have hf3F : f3 ∈ F := (mem_erase.mp (mem_erase.mp hf3e).2).2
            have hf42 : f4 ≠ f2 := (mem_erase.mp hf4e).1
            have hf41 : f4 ≠ f1 := (mem_erase.mp (mem_erase.mp hf4e).2).1
            have hf4F : f4 ∈ F := (mem_erase.mp (mem_erase.mp hf4e).2).2
            obtain ⟨p1, hp1f⟩ := Finset.card_pos.mp (by have := hz_P3 z1 hz1; omega : 0 < (P3.filter (B.Adj z1)).card)
            have hp1 : p1 ∈ P3 := (mem_filter.mp hp1f).1; have hBz1p1 : B.Adj z1 p1 := (mem_filter.mp hp1f).2
            have hp2_pos : 0 < ((P3.filter (B.Adj z2)).erase p1).card := by
              have := Finset.pred_card_le_card_erase (s := P3.filter (B.Adj z2)) (a := p1)
              have := hz_P3 z2 hz2; omega
            obtain ⟨p2, hp2e⟩ := Finset.card_pos.mp hp2_pos
            have hp21 : p2 ≠ p1 := (mem_erase.mp hp2e).1
            have hp2 : p2 ∈ P3 := (mem_filter.mp (mem_erase.mp hp2e).2).1
            have hBz2p2 : B.Adj z2 p2 := (mem_filter.mp (mem_erase.mp hp2e).2).2
            have hF_Hd : ∀ f ∈ F, f ∈ H.erase d := fun f hf => mem_erase.mpr ⟨(mem_erase.mp hf).1, hSH (erase_subset _ _ hf)⟩
            have hne_zS : ∀ z ∈ K \ S, ∀ x ∈ S, z ≠ x := fun z hz x hx h => (mem_sdiff.mp hz).2 (h ▸ hx)
            apply ctx.hnoB
            refine cycle12_of_12 z1 f1 q1 f3 q2 f4 q3 f2 z2 p2 d p1 ?_
              hBz1f1 (hQ_blue f1 (hF_Hd f1 hf1F) q1 hq1Q) (hQ_blue f3 (hF_Hd f3 hf3F) q1 hq1Q).symm
              (hQ_blue f3 (hF_Hd f3 hf3F) q2 hq2Q) (hQ_blue f4 (hF_Hd f4 hf4F) q2 hq2Q).symm
              (hQ_blue f4 (hF_Hd f4 hf4F) q3 hq3Q) (hQ_blue f2 (hF_Hd f2 hf2F) q3 hq3Q).symm
              hBz2f2.symm hBz2p2 (hP3_blue_d p2 hp2).symm (hP3_blue_d p1 hp1) hBz1p1.symm
            have hz1R := ctx.hKRows (mem_sdiff.mp hz1).1
            have hz2R := ctx.hKRows (mem_sdiff.mp hz2).1
            have hf1R := hSRows (erase_subset _ _ hf1F)
            have hf2R := hSRows (erase_subset _ _ hf2F)
            have hf3R := hSRows (erase_subset _ _ hf3F)
            have hf4R := hSRows (erase_subset _ _ hf4F)
            have hdR := hSRows hdS
            simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
            refine ⟨⟨hne_zS z1 hz1 f1 (erase_subset _ _ hf1F), hne_RL z1 hz1R q1 (hQLabs hq1Q),
              hne_zS z1 hz1 f3 (erase_subset _ _ hf3F), hne_RL z1 hz1R q2 (hQLabs hq2Q),
              hne_zS z1 hz1 f4 (erase_subset _ _ hf4F), hne_RL z1 hz1R q3 (hQLabs hq3Q),
              hne_zS z1 hz1 f2 (erase_subset _ _ hf2F), hz12, hne_RL z1 hz1R p2 (hPLabs (hP3_sub hp2)),
              hne_zS z1 hz1 d hdS, hne_RL z1 hz1R p1 (hPLabs (hP3_sub hp1))⟩,
              ⟨hne_RL f1 hf1R q1 (hQLabs hq1Q), hf31.symm, hne_RL f1 hf1R q2 (hQLabs hq2Q),
              hf41.symm, hne_RL f1 hf1R q3 (hQLabs hq3Q), hf21.symm, (hne_zS z2 hz2 f1 (erase_subset _ _ hf1F)).symm,
              hne_RL f1 hf1R p2 (hPLabs (hP3_sub hp2)), (mem_erase.mp hf1F).1, hne_RL f1 hf1R p1 (hPLabs (hP3_sub hp1))⟩,
              ⟨hne_LR q1 (hQLabs hq1Q) f3 hf3R, hq12, hne_LR q1 (hQLabs hq1Q) f4 hf4R, hq13,
              hne_LR q1 (hQLabs hq1Q) f2 hf2R, hne_LR q1 (hQLabs hq1Q) z2 hz2R,
              (hne_PQ p2 (hP3_sub hp2) q1 hq1Q).symm, hne_LR q1 (hQLabs hq1Q) d hdR,
              (hne_PQ p1 (hP3_sub hp1) q1 hq1Q).symm⟩,
              ⟨hne_RL f3 hf3R q2 (hQLabs hq2Q), hf34, hne_RL f3 hf3R q3 (hQLabs hq3Q), hf32,
              (hne_zS z2 hz2 f3 (erase_subset _ _ hf3F)).symm, hne_RL f3 hf3R p2 (hPLabs (hP3_sub hp2)),
              (mem_erase.mp hf3F).1, hne_RL f3 hf3R p1 (hPLabs (hP3_sub hp1))⟩,
              ⟨hne_LR q2 (hQLabs hq2Q) f4 hf4R, hq23, hne_LR q2 (hQLabs hq2Q) f2 hf2R,
              hne_LR q2 (hQLabs hq2Q) z2 hz2R, (hne_PQ p2 (hP3_sub hp2) q2 hq2Q).symm,
              hne_LR q2 (hQLabs hq2Q) d hdR, (hne_PQ p1 (hP3_sub hp1) q2 hq2Q).symm⟩,
              ⟨hne_RL f4 hf4R q3 (hQLabs hq3Q), hf42, (hne_zS z2 hz2 f4 (erase_subset _ _ hf4F)).symm,
              hne_RL f4 hf4R p2 (hPLabs (hP3_sub hp2)), (mem_erase.mp hf4F).1, hne_RL f4 hf4R p1 (hPLabs (hP3_sub hp1))⟩,
              ⟨hne_LR q3 (hQLabs hq3Q) f2 hf2R, hne_LR q3 (hQLabs hq3Q) z2 hz2R,
              (hne_PQ p2 (hP3_sub hp2) q3 hq3Q).symm, hne_LR q3 (hQLabs hq3Q) d hdR,
              (hne_PQ p1 (hP3_sub hp1) q3 hq3Q).symm⟩,
              ⟨(hne_zS z2 hz2 f2 (erase_subset _ _ hf2F)).symm, hne_RL f2 hf2R p2 (hPLabs (hP3_sub hp2)),
              (mem_erase.mp hf2F).1, hne_RL f2 hf2R p1 (hPLabs (hP3_sub hp1))⟩,
              ⟨hne_RL z2 hz2R p2 (hPLabs (hP3_sub hp2)), hne_zS z2 hz2 d hdS, hne_RL z2 hz2R p1 (hPLabs (hP3_sub hp1))⟩,
              ⟨hne_LR p2 (hPLabs (hP3_sub hp2)) d hdR, hp21⟩,
              ⟨hne_RL d hdR p1 (hPLabs (hP3_sub hp1)), by simp⟩⟩
        · exact hclose_ext1 u1 u3 (mem_erase.mpr ⟨hw1.ne.symm, h1S⟩) hu3H h3S hw1 hw3
        · exact hclose_ext1 u1 u2 (mem_erase.mpr ⟨hw1.ne.symm, h1S⟩) hu2H h2S hw1 hw2
        · exact hclose_ext2 u2 u3 hu2H hu3H h2S h3S h23 hw2 hw3
        · exact hclose_ext1 u2 u1 (mem_erase.mpr ⟨hw2.ne.symm, h2S⟩) hu1H h1S hw2 hw1
        · exact hclose_ext2 u1 u3 hu1H hu3H h1S h3S h13 hw1 hw3
        · exact hclose_ext2 u1 u2 hu1H hu2H h1S h2S h12 hw1 hw2
        · exact hclose_ext2 u1 u2 hu1H hu2H h1S h2S h12 hw1 hw2
      · -- `w ∉ S`: `hpath10 u1 u2` stays inside `S ∪ {u1, u2}`, avoiding `w`!
        obtain ⟨Sel, hSel, _, _, hp⟩ := hpath10 u1 hu1H u2 hu2H h12
        have hSelH : Sel ⊆ H := hSel.trans (union_subset hSH (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption))
        have hwnot : w ∉ Sel := fun hm => by
          rcases mem_union.mp (hSel hm) with hS' | h12'
          · exact hwS hS'
          · simp only [mem_insert, mem_singleton] at h12'
            rcases h12' with h | h; exact hw1.ne h; exact hw2.ne h
        exact ctx.hnoR (bipPath5_close_outside_vertex (hdisj_HP.mono_left hSelH) hp hwnot hwP hw1 hw2)
  -- Now finish via `aug_five_label_impossible` (blue) or Reusable Core Lemma B!
  set D := K \ H
  have hD6 : 6 ≤ D.card := by have := card_sdiff_add_card_inter K H; rw [ctx.hKcard] at this; change D.card + _ = 9 at this; omega
  have hD_B : ∀ y ∈ D, 4 ≤ (P.filter (B.Adj y)).card := fun y hy => by
    have hyR := ctx.hKRows (mem_sdiff.mp hy).1
    have hlt : (P.filter (R.Adj y)).card < 2 := by
      by_contra h2; exact (mem_sdiff.mp hy).2 (mem_filter.mpr ⟨hyR, by omega⟩)
    have := ctx.deg_R_add_B_labs hPLabs hyR; rw [hP] at this; omega
  by_cases hall3 : ∀ p ∈ P, 3 ≤ (D.filter fun x => B.Adj x p).card
  · obtain ⟨D6, hD6sub, hBsys⟩ := extract_five_label_six hP hD6 hD_B hall3
    exact aug_five_label_impossible ctx.swap (hD6sub.trans (sdiff_subset.trans ctx.hKRows)) hPLabs hBsys
  · push Not at hall3
    obtain ⟨p, hpP, hplow⟩ := hall3
    have hplow' : (D.filter (B.Adj p)).card ≤ 2 := by
      have hEq : D.filter (B.Adj p) = D.filter fun x => B.Adj x p := by ext x; simp only [mem_filter, B.adj_comm]
      rw [hEq]; omega
    exact aug_core_low_label_false ctx hPLabs hP hKH3 hD_B
      (fun y hy => (card_le_card (filter_subset_filter _ inter_subset_right)).trans (hKY_R y hy))
      hpP hplow'

/-! ## Section 4: Rotations and Five-Strict-Row Classification (Paper §11.3 lines 3740-3766) -/

/-- `8`-label version of `ap_sum_ext_le` from `C12HostR10Base`. -/
private lemma ap_sum_ext_le8 {α β : Type*} [Fintype β] [DecidableEq α] [DecidableEq β]
    (hB8 : Fintype.card β = 8) {R : α → β → Prop} {s : ℕ} (hs1 : 1 ≤ s)
    (P : AltPath6 R s)
    (hdisj : ∀ i ∈ apD R P, ∀ j ∈ apE R P, i.val < j.val →
      Disjoint (apExt R P (P.x i)) (apExt R P (P.x j))) :
    (apExt R P (P.x ⟨0, Nat.zero_lt_succ s⟩)).card +
    (apExt R P (P.x ⟨s, Nat.lt_succ_self s⟩)).card +
    ∑ i ∈ apD R P ∩ apE R P, (apExt R P (P.x i)).card ≤ 8 - s := by
  let A := apExt R P (P.x ⟨0, Nat.zero_lt_succ s⟩)
  let B := apExt R P (P.x ⟨s, Nat.lt_succ_self s⟩)
  let M := apD R P ∩ apE R P
  have h0D : (⟨0, Nat.zero_lt_succ s⟩ : Fin (s + 1)) ∈ apD R P :=
    mem_filter.mpr ⟨mem_univ _, by dsimp only; omega, P.hL ⟨0, by omega⟩⟩
  have hsE : (⟨s, Nat.lt_succ_self s⟩ : Fin (s + 1)) ∈ apE R P :=
    mem_filter.mpr ⟨mem_univ _, by dsimp only; omega, by
      have h := P.hR ⟨s - 1, by omega⟩
      have h1 : (⟨s - 1 + 1, by omega⟩ : Fin (s + 1)) = ⟨s, Nat.lt_succ_self s⟩ := Fin.ext (by dsimp only; omega)
      rw [h1] at h; exact h⟩
  have hM_in : ∀ i ∈ M, 0 < i.val ∧ i.val < s := fun i hi =>
    ⟨(mem_filter.mp (mem_inter.mp hi).2).2.1, (mem_filter.mp (mem_inter.mp hi).1).2.1⟩
  have hAB : Disjoint A B := hdisj _ h0D _ hsE (by dsimp only; omega)
  have hAM : Disjoint A (M.biUnion fun i => apExt R P (P.x i)) := by
    rw [Finset.disjoint_biUnion_right]; intro i hi
    exact hdisj _ h0D _ (mem_inter.mp hi).2 (hM_in i hi).1
  have hBM : Disjoint B (M.biUnion fun i => apExt R P (P.x i)) := by
    rw [Finset.disjoint_biUnion_right]; intro i hi
    exact (hdisj _ (mem_inter.mp hi).1 _ hsE (hM_in i hi).2).symm
  have hMpair : (M : Set (Fin (s + 1))).PairwiseDisjoint (fun i => apExt R P (P.x i)) := by
    intro i hi j hj hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact hdisj i (mem_inter.mp hi).1 j (mem_inter.mp hj).2 hlt
    · exact (hdisj j (mem_inter.mp hj).1 i (mem_inter.mp hi).2 hgt).symm
  have hsub : A ∪ B ∪ M.biUnion (fun i => apExt R P (P.x i)) ⊆ univ \ apI P :=
    union_subset (union_subset (filter_subset _ _) (filter_subset _ _))
      (biUnion_subset.mpr fun _ _ => filter_subset _ _)
  have hc := card_le_card hsub
  rw [card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hAM, hBM⟩),
      card_union_of_disjoint hAB, card_biUnion hMpair,
      card_sdiff_of_subset (subset_univ _), card_univ, hB8, apI_card] at hc
  exact hc

/-- Extending a bipartite `(s + 1)`-cycle (`s >= 1`) by a fresh row `r` sharing a label `w` with `cx 0`
    produces an `AltPath6 R (s + 1)`. -/
private lemma extend_bip_cycle_with_fresh {α β : Type*} [DecidableEq α] [DecidableEq β]
    {R : α → β → Prop} {s : ℕ} (hs : 1 ≤ s)
    (cx : Fin (s + 1) → α) (cy : Fin (s + 1) → β)
    (hcx : Function.Injective cx) (hcy : Function.Injective cy)
    (hcyc : ∀ i : Fin (s + 1), R (cx i) (cy i) ∧ R (cx ⟨(i.val + 1) % (s + 1), Nat.mod_lt _ (by omega)⟩) (cy i))
    {r : α} (hr : ∀ i, cx i ≠ r) {w : β} (hRw : R r w) (hCw : R (cx ⟨0, by omega⟩) w) :
    Nonempty (AltPath6 R (s + 1)) := by
  have hadd_inj : ∀ (m : ℕ) (a b : Fin (s + 1)), (m + a.val) % (s + 1) = (m + b.val) % (s + 1) → a = b := by
    intro m a b hEq
    set c := m % (s + 1)
    have hc : c < s + 1 := Nat.mod_lt _ (by omega)
    have h1 : (c + a.val) % (s + 1) = (c + b.val) % (s + 1) := by
      change (m % (s + 1) + a.val) % (s + 1) = (m % (s + 1) + b.val) % (s + 1)
      rw [Nat.mod_add_mod, hEq, ← Nat.mod_add_mod]
    have ha := a.isLt; have hb := b.isLt
    apply Fin.ext
    by_cases c1 : c + a.val < s + 1 <;> by_cases c2 : c + b.val < s + 1
    · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_of_lt c2] at h1; omega
    · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h1; omega
    · rw [Nat.mod_eq_of_lt c2, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h1; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h1; omega
  by_cases hon : ∃ m : Fin (s + 1), cy m = w
  · obtain ⟨m, rfl⟩ := hon
    let qx : Fin (s + 2) → α := fun i =>
      if h0 : i.val = 0 then r else cx ⟨(m.val + i.val) % (s + 1), Nat.mod_lt _ (by omega)⟩
    let qy : Fin (s + 1) → β := fun i => cy ⟨(m.val + i.val) % (s + 1), Nat.mod_lt _ (by omega)⟩
    refine ⟨⟨qx, qy, ?_, ?_, ?_, ?_⟩⟩
    · intro a b hab; dsimp only [qx] at hab; split_ifs at hab with ha0 hb0 hb0
      · exact Fin.ext (by omega)
      · exact (hr _ hab.symm).elim
      · exact (hr _ hab).elim
      · have h1 := hadd_inj (m.val + 1) ⟨a.val - 1, by have := a.isLt; omega⟩ ⟨b.val - 1, by have := b.isLt; omega⟩ (by
          have hv := congrArg Fin.val (hcx hab); dsimp only at hv ⊢
          rwa [show m.val + 1 + (a.val - 1) = m.val + a.val by omega,
               show m.val + 1 + (b.val - 1) = m.val + b.val by omega])
        have hv := congrArg Fin.val h1; dsimp only at hv; exact Fin.ext (by omega)
    · intro a b hab; exact hadd_inj m.val a b (congrArg Fin.val (hcy hab))
    · intro i; dsimp only [qx, qy]
      by_cases h0 : i.val = 0
      · rw [dite_eq_left h0]
        have h1 : (⟨(m.val + i.val) % (s + 1), Nat.mod_lt _ (by omega)⟩ : Fin (s + 1)) = m := by
          apply Fin.ext; dsimp only; rw [h0, Nat.add_zero, Nat.mod_eq_of_lt m.isLt]
        rw [h1]; exact hRw
      · rw [dite_eq_right h0]; exact (hcyc ⟨(m.val + i.val) % (s + 1), Nat.mod_lt _ (by omega)⟩).1
    · intro i; dsimp only [qx, qy]; rw [dite_eq_right (by omega)]
      have hst := (hcyc ⟨(m.val + i.val) % (s + 1), Nat.mod_lt _ (by omega)⟩).2
      have hidx : (⟨((m.val + i.val) % (s + 1) + 1) % (s + 1), Nat.mod_lt _ (by omega)⟩ : Fin (s + 1)) =
          ⟨(m.val + (i.val + 1)) % (s + 1), Nat.mod_lt _ (by omega)⟩ := by
        apply Fin.ext; dsimp only; rw [Nat.mod_add_mod, Nat.add_assoc]
      rw [hidx] at hst; exact hst
  · push Not at hon
    let qx : Fin (s + 2) → α := fun i => if h0 : i.val = 0 then r else cx ⟨i.val - 1, by have := i.isLt; omega⟩
    let qy : Fin (s + 1) → β := fun i => if h0 : i.val = 0 then w else cy ⟨i.val - 1, by have := i.isLt; omega⟩
    refine ⟨⟨qx, qy, ?_, ?_, ?_, ?_⟩⟩
    · intro a b hab; dsimp only [qx] at hab; split_ifs at hab with ha0 hb0 hb0
      · exact Fin.ext (by omega)
      · exact (hr _ hab.symm).elim
      · exact (hr _ hab).elim
      · have hv := congrArg Fin.val (hcx hab); dsimp only at hv; exact Fin.ext (by omega)
    · intro a b hab; dsimp only [qy] at hab; split_ifs at hab with ha0 hb0 hb0
      · exact Fin.ext (by omega)
      · exact (hon _ hab.symm).elim
      · exact (hon _ hab).elim
      · have hv := congrArg Fin.val (hcy hab); dsimp only at hv; exact Fin.ext (by omega)
    · intro i; dsimp only [qx, qy]
      by_cases h0 : i.val = 0
      · rw [dite_eq_left h0, dite_eq_left h0]; exact hRw
      · rw [dite_eq_right h0, dite_eq_right h0]; exact (hcyc ⟨i.val - 1, by have := i.isLt; omega⟩).1
    · intro i; dsimp only [qx, qy]
      by_cases h0 : i.val = 0
      · rw [dite_eq_right (by omega), dite_eq_left h0]
        convert hCw using 2 <;> exact Fin.ext (by dsimp only; omega)
      · rw [dite_eq_right (by omega), dite_eq_right h0]
        have hst := (hcyc ⟨i.val - 1, by have := i.isLt; omega⟩).2
        have hidx : (⟨(i.val - 1 + 1) % (s + 1), Nat.mod_lt _ (by omega)⟩ : Fin (s + 1)) = ⟨i.val, i.isLt⟩ := by
          apply Fin.ext; dsimp only; rw [show i.val - 1 + 1 = i.val by omega, Nat.mod_eq_of_lt i.isLt]
        rw [hidx] at hst; exact hst

/-- Core rotation dichotomy on `S` (`|S| ∈ {5, 6}`, all rows red-degree `>= 5` in `Labs` of size `8`):
    if `S` has no bipartite `C_{2|S|}` in `R`, then `|S| = 6` and there is an `AltPath6` of length `5`
    whose first row has exterior degree `0`! -/
private lemma strict_rows_rotation_core {V : Type*} [Fintype V] [DecidableEq V]
    {R B : SimpleGraph V} {Labs Rows K : Finset V}
    (ctx : AugCtx R B Labs Rows K)
    {S : Finset V} (hS_range : S.card = 5 ∨ S.card = 6)
    (hdeg5 : ∀ x ∈ S, 5 ≤ (Labs.filter (R.Adj x)).card)
    (hnoSpan : ¬ HasBipCycle (fun (x : S) (y : Labs) => R.Adj x.1 y.1) S.card) :
    S.card = 6 ∧ ∃ P : AltPath6 (fun (x : S) (y : Labs) => R.Adj x.1 y.1) 5,
      (apExt (fun (x : S) (y : Labs) => R.Adj x.1 y.1) P (P.x ⟨0, by decide⟩)).card = 0 := by
  let Rrel : S → Labs → Prop := fun x y => R.Adj x.1 y.1
  have hdeg5' : ∀ x : S, 5 ≤ (univ.filter (Rrel x)).card := fun x =>
    (hdeg5 x.1 x.2).trans (card_le_of_inj' (s := Labs.filter (R.Adj x.1))
      (fun a => if ha : a ∈ Labs then ⟨a, ha⟩ else ⟨(Labs.equivFinOfCardEq ctx.hLabs).symm 0 |>.1,
        ((Labs.equivFinOfCardEq ctx.hLabs).symm 0).2⟩)
      (fun a ha => by
        have haL := (mem_filter.mp ha).1
        simp only [haL, ↓reduceDIte, mem_filter, mem_univ, true_and]; exact (mem_filter.mp ha).2)
      (fun a1 ha1 a2 ha2 hEq => by
        have h1 := (mem_filter.mp ha1).1; have h2 := (mem_filter.mp ha2).1
        simp only [h1, h2, ↓reduceDIte, Subtype.mk.injEq] at hEq; exact hEq))
  -- Any two distinct rows in `S` share a red label (`5 + 5 > 8`), so `AltPath6 Rrel 1` exists!
  have hshare : ∀ x1 x2 : S, ∃ w : Labs, Rrel x1 w ∧ Rrel x2 w := fun x1 x2 => by
    have h1 := hdeg5' x1; have h2 := hdeg5' x2
    have hun : ((univ.filter (Rrel x1)) ∪ (univ.filter (Rrel x2))).card ≤ 8 :=
      (card_le_univ _).trans (by rw [Fintype.card_coe, ctx.hLabs])
    have hcu := card_union_add_card_inter (univ.filter (Rrel x1)) (univ.filter (Rrel x2))
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < ((univ.filter (Rrel x1)) ∩ (univ.filter (Rrel x2))).card)
    exact ⟨w, (mem_filter.mp (mem_inter.mp hw).1).2, (mem_filter.mp (mem_inter.mp hw).2).2⟩
  have hex1 : Nonempty (AltPath6 Rrel 1) := by
    obtain ⟨x1, hx1, x2, hx2, hx12⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
    obtain ⟨w, hw1, hw2⟩ := hshare ⟨x1, hx1⟩ ⟨x2, hx2⟩
    refine ⟨⟨fun i => if i.val = 0 then ⟨x1, hx1⟩ else ⟨x2, hx2⟩, fun _ => w, ?_, fun i j _ => Subsingleton.elim i j,
      fun r => by fin_cases r; exact hw1, fun r => by fin_cases r; exact hw2⟩⟩
    intro i j hEq; fin_cases i <;> fin_cases j <;> simp at hEq ⊢
    · exact (hx12 hEq).elim
    · exact (hx12 hEq.symm).elim
  -- Choose maximum `s < S.card` with `Nonempty (AltPath6 Rrel s)`!
  let Sset := (Finset.range S.card).filter fun s => 1 ≤ s ∧ Nonempty (AltPath6 Rrel s)
  have h1S : 1 ∈ Sset := mem_filter.mpr ⟨mem_range.mpr (by omega), le_refl _, hex1⟩
  obtain ⟨s, hs_eq, hs_mem⟩ : ∃ s, s = Sset.max' ⟨1, h1S⟩ ∧ s ∈ Sset := ⟨_, rfl, max'_mem Sset ⟨1, h1S⟩⟩
  obtain ⟨hs_lt, hs1, ⟨P⟩⟩ := mem_filter.mp hs_mem
  have hs_le : s ≤ S.card - 1 := by have := mem_range.mp hs_lt; omega
  have hmax : ¬ Nonempty (AltPath6 Rrel (s + 1)) := by
    intro hnext
    by_cases hlt : s + 1 < S.card
    · have := le_max' Sset (s + 1) (mem_filter.mpr ⟨mem_range.mpr hlt, by omega, hnext⟩); omega
    · obtain ⟨Q⟩ := hnext
      have hc := Fintype.card_le_of_injective Q.x Q.hx
      rw [Fintype.card_fin, Fintype.card_coe] at hc; omega
  -- No permutation of `P`'s rows can close via an exterior label `w ∉ apI Q`!
  have hnoClose : ∀ Q : AltPath6 Rrel s, (∀ i, ∃ k, Q.x i = P.x k) →
      ∀ w ∉ apI Q, Rrel (Q.x ⟨0, Nat.zero_lt_succ s⟩) w → Rrel (Q.x ⟨s, Nat.lt_succ_self s⟩) w → False := by
    intro Q _ w hwI h0 hs'
    by_cases hspan : s + 1 = S.card
    · have hcyc := apClose Q hwI h0 hs'
      rw [hspan] at hcyc; exact hnoSpan hcyc
    · -- `s + 1 < S.card`: extend `(s + 1)`-cycle using a fresh row `r ∈ S \ Im(Q.x)`!
      obtain ⟨cx, cy, hcx, hcy, hcyc⟩ := apClose Q hwI h0 hs'
      have hlt : (univ.image cx).card < (univ : Finset S).card := by
        rw [card_image_of_injective _ hcx, card_univ, Fintype.card_fin, card_univ, Fintype.card_coe]; omega
      obtain ⟨r, _, hrNot⟩ := exists_mem_notMem_of_card_lt_card hlt
      obtain ⟨w0, hRw0, hCw0⟩ := hshare r (cx ⟨0, by omega⟩)
      exact hmax (extend_bip_cycle_with_fresh hs1 cx cy hcx hcy hcyc
        (fun i h => hrNot (mem_image.mpr ⟨i, mem_univ _, h⟩)) hRw0 hCw0)
  have hsum := ap_sum_ext_le8 (by rw [Fintype.card_coe, ctx.hLabs]) hs1 P
    (fun i hi j hj hij => apDisjoint_ext P hnoClose hi hj hij)
  have hD := apD_card_add_ext Rrel P
  have hE := apE_card_add_ext Rrel P
  have h0d := hdeg5' (P.x ⟨0, Nat.zero_lt_succ s⟩)
  have hsd := hdeg5' (P.x ⟨s, Nat.lt_succ_self s⟩)
  have hDE_union : (apD Rrel P ∪ apE Rrel P).card ≤ s + 1 :=
    (card_le_univ _).trans (by rw [Fintype.card_fin])
  have hDE_inter := card_union_add_card_inter (apD Rrel P) (apE Rrel P)
  -- `∑ i ∈ D ∩ E, extDeg(P.x i) < |D ∩ E|`, so some `i0 ∈ D ∩ E` has `extDeg = 0`!
  have hex0 : ∃ i0 ∈ apD Rrel P ∩ apE Rrel P, (apExt Rrel P (P.x i0)).card = 0 := by
    by_contra hall; push Not at hall
    have hge : (apD Rrel P ∩ apE Rrel P).card ≤ ∑ i ∈ apD Rrel P ∩ apE Rrel P, (apExt Rrel P (P.x i)).card :=
      (by rw [Finset.sum_const, smul_eq_mul, mul_one] : _ = ∑ _i ∈ apD Rrel P ∩ apE Rrel P, 1).trans_le
        (Finset.sum_le_sum fun i hi => Nat.pos_of_ne_zero (hall i hi))
    omega
  obtain ⟨i0, hi0DE, hi0_ext0⟩ := hex0
  -- `P.x i0` has degree `>= 5` and `extDeg = 0`, so `5 <= |apI P| = s`!
  have hs5 : 5 ≤ s := by
    have hsplit : ((apI P).filter (Rrel (P.x i0))).card + (apExt Rrel P (P.x i0)).card =
        (univ.filter (Rrel (P.x i0))).card := by
      have hd : Disjoint ((apI P).filter (Rrel (P.x i0))) (apExt Rrel P (P.x i0)) :=
        Finset.disjoint_left.mpr fun b h1 h2 => (mem_sdiff.mp (mem_filter.mp h2).1).2 (mem_filter.mp h1).1
      rw [← card_union_of_disjoint hd]; congr 1; ext b
      simp only [mem_union, mem_filter, apExt, mem_sdiff, mem_univ, true_and]
      by_cases hI : b ∈ apI P <;> simp [hI]
    have hle_s : ((apI P).filter (Rrel (P.x i0))).card ≤ s :=
      (card_le_card (filter_subset _ _)).trans (le_of_eq (apI_card P))
    have h5 := hdeg5' (P.x i0); omega
  have hS6 : S.card = 6 := by omega
  have hs5eq : s = 5 := by omega
  subst hs5eq
  obtain ⟨hi0Lt, hR0⟩ := (mem_filter.mp (mem_inter.mp hi0DE).1).2
  let P' := apRevPrefix P i0 hi0Lt hR0
  have hP'0 : P'.x ⟨0, by decide⟩ = P.x i0 := by
    dsimp only [P', apRevPrefix]; rw [dite_eq_left (Nat.zero_le _)]; exact congrArg P.x (Fin.ext (by simp))
  have hP'ext : apExt Rrel P' (P'.x ⟨0, by decide⟩) = apExt Rrel P (P.x i0) := by
    rw [hP'0]; unfold apExt; rw [apI_revPrefix]
  exact ⟨hS6, P', by rw [hP'ext, hi0_ext0]⟩

/-- **Five strict rows always have a red `C_{10}` (Paper §11.3 line 3751).** -/
private theorem five_strict_has_c10 {V : Type*} [Fintype V] [DecidableEq V]
    {R B : SimpleGraph V} {Labs Rows K : Finset V}
    (ctx : AugCtx R B Labs Rows K)
    {S : Finset V} (hS5 : S.card = 5)
    (hdeg5 : ∀ x ∈ S, 5 ≤ (Labs.filter (R.Adj x)).card) :
    HasBipCycle (fun (x : S) (y : Labs) => R.Adj x.1 y.1) 5 := by
  by_contra hno
  have h6 := (strict_rows_rotation_core ctx (Or.inl hS5) hdeg5 (by rw [hS5]; exact hno)).1
  omega

/-- **At most five strict rows in either color (Paper §11.3 lines 3742-3750).** -/
private theorem aug_strict_le_five {V : Type*} [Fintype V] [DecidableEq V]
    {R B : SimpleGraph V} {Labs Rows K : Finset V}
    (ctx : AugCtx R B Labs Rows K) :
    (Rows.filter fun r => 5 ≤ (Labs.filter (R.Adj r)).card).card ≤ 5 := by
  by_contra hgt
  obtain ⟨S, hSsub, hS6⟩ := exists_subset_card_eq (by omega : 6 ≤ (Rows.filter fun r => 5 ≤ (Labs.filter (R.Adj r)).card).card)
  have hSRows : S ⊆ Rows := hSsub.trans (filter_subset _ _)
  have hdeg5 : ∀ x ∈ S, 5 ≤ (Labs.filter (R.Adj x)).card := fun x hx => (mem_filter.mp (hSsub hx)).2
  let Rrel : S → Labs → Prop := fun x y => R.Adj x.1 y.1
  have hnoC12 : ¬ HasBipCycle Rrel 6 := fun hc =>
    ctx.hnoR (bip_cycle_to_cycleGraph (by decide) (ctx.hdisj.mono_right hSRows).symm hc)
  obtain ⟨_, P0, hP0_ext0⟩ := strict_rows_rotation_core ctx (Or.inr hS6) hdeg5 (by rw [hS6]; exact hnoC12)
  have hdeg5' : ∀ x : S, 5 ≤ (univ.filter (Rrel x)).card := fun x =>
    (hdeg5 x.1 x.2).trans (card_le_of_inj' (s := Labs.filter (R.Adj x.1))
      (fun a => if ha : a ∈ Labs then ⟨a, ha⟩ else ⟨((Labs.equivFinOfCardEq ctx.hLabs).symm 0).1,
        ((Labs.equivFinOfCardEq ctx.hLabs).symm 0).2⟩)
      (fun a ha => by
        have haL := (mem_filter.mp ha).1
        simp only [haL, ↓reduceDIte, mem_filter, mem_univ, true_and]; exact (mem_filter.mp ha).2)
      (fun a1 ha1 a2 ha2 hEq => by
        have h1 := (mem_filter.mp ha1).1; have h2 := (mem_filter.mp ha2).1
        simp only [h1, h2, ↓reduceDIte, Subtype.mk.injEq] at hEq; exact hEq))
  -- Minimize `b = extDeg(Q.x 5)` keeping `Q.x 0 = P0.x 0` and `apI Q = apI P0`!
  let Bset := (Finset.range 4).filter fun b =>
    ∃ Q : AltPath6 Rrel 5, Q.x ⟨0, by decide⟩ = P0.x ⟨0, by decide⟩ ∧ apI Q = apI P0 ∧
      (apExt Rrel Q (Q.x ⟨5, by decide⟩)).card = b
  have hP0_b_le3 : (apExt Rrel P0 (P0.x ⟨5, by decide⟩)).card ≤ 3 := by
    have hsub : apExt Rrel P0 (P0.x ⟨5, by decide⟩) ⊆ univ \ apI P0 := filter_subset _ _
    have hc := card_le_card hsub
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_coe, ctx.hLabs, apI_card] at hc; exact hc
  have hBne : Bset.Nonempty := ⟨_, mem_filter.mpr ⟨mem_range.mpr (by omega), P0, rfl, rfl, rfl⟩⟩
  obtain ⟨b, hb_eq, hb_mem⟩ : ∃ b, b = Bset.min' hBne ∧ b ∈ Bset := ⟨_, rfl, min'_mem Bset hBne⟩
  obtain ⟨hb_lt, Q, hQ0, hQI, hQb⟩ := mem_filter.mp hb_mem
  have hb3 : b ≤ 3 := by have := mem_range.mp hb_lt; omega
  have hnoCloseQ : ∀ Q' : AltPath6 Rrel 5, (∀ i, ∃ k, Q'.x i = Q.x k) →
      ∀ w ∉ apI Q', Rrel (Q'.x ⟨0, by decide⟩) w → Rrel (Q'.x ⟨5, by decide⟩) w → False :=
    fun Q' _ w hwI h0 h5 => hnoC12 (apClose Q' hwI h0 h5)
  -- `Q.x 0` has `extDeg = 0` and `deg >= 5`, so `apD Rrel Q` contains ALL `i < 5`!
  have hQ0_ext0 : (apExt Rrel Q (Q.x ⟨0, by decide⟩)).card = 0 := by
    rw [hQ0]; unfold apExt; rw [hQI]; exact hP0_ext0
  have hQ0_D : ∀ i : Fin 6, i.val < 5 → i ∈ apD Rrel Q := by
    intro i hi
    have hD5 : (apD Rrel Q).card = 5 := by
      have hd := apD_card_add_ext Rrel Q
      have h5 := hdeg5' (Q.x ⟨0, by decide⟩)
      have hsub : apD Rrel Q ⊆ (univ : Finset (Fin 6)).erase ⟨5, by decide⟩ := fun j hj =>
        mem_erase.mpr ⟨fun h => by have := (mem_filter.mp hj).2.1; rw [h] at this; exact Nat.lt_irrefl 5 this, mem_univ j⟩
      have hle5 := card_le_card hsub; rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at hle5; omega
    have hsub : apD Rrel Q ⊆ (univ : Finset (Fin 6)).erase ⟨5, by decide⟩ := fun j hj =>
      mem_erase.mpr ⟨fun h => by have := (mem_filter.mp hj).2.1; rw [h] at this; exact Nat.lt_irrefl 5 this, mem_univ j⟩
    have hEq := Finset.eq_of_subset_of_card_le hsub (by rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]; omega)
    rw [hEq]; exact mem_erase.mpr ⟨fun h => by rw [h] at hi; exact Nat.lt_irrefl 5 hi, mem_univ i⟩
  -- Every `j ∈ apE Rrel Q` can be made last via `apRevSuffix`, so `extDeg(Q.x j) >= b`, and all `E`-rows have pairwise disjoint `apExt`!
  have hE_ge_b : ∀ j ∈ apE Rrel Q, b ≤ (apExt Rrel Q (Q.x j)).card := fun j hj => by
    obtain ⟨hjPos, hRs⟩ := (mem_filter.mp hj).2
    let Q' := apRevSuffix Q j hjPos hRs
    have hQ'0 : Q'.x ⟨0, by decide⟩ = P0.x ⟨0, by decide⟩ := by
      rw [← hQ0]; dsimp only [Q', apRevSuffix, apRev, apRevPrefix]
      rw [dite_eq_right (by omega)]
    have hQ'5 : Q'.x ⟨5, by decide⟩ = Q.x j := by
      dsimp only [Q', apRevSuffix, apRev, apRevPrefix]
      rw [dite_eq_left (by omega)]; exact congrArg Q.x (Fin.ext (by dsimp only; have := j.isLt; omega))
    have hQ'I : apI Q' = apI P0 := by rw [apI_revSuffix, hQI]
    have hQ'ext : apExt Rrel Q' (Q'.x ⟨5, by decide⟩) = apExt Rrel Q (Q.x j) := by
      rw [hQ'5]; unfold apExt; rw [apI_revSuffix]
    have hle3 : (apExt Rrel Q' (Q'.x ⟨5, by decide⟩)).card ≤ 3 := by
      have hc := card_le_card (filter_subset _ _ : apExt Rrel Q' (Q'.x ⟨5, by decide⟩) ⊆ univ \ apI Q')
      rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_coe, ctx.hLabs, apI_card] at hc; exact hc
    have hmem : (apExt Rrel Q (Q.x j)).card ∈ Bset :=
      mem_filter.mpr ⟨mem_range.mpr (by rw [← hQ'ext]; omega), Q', hQ'0, hQ'I, congrArg Finset.card hQ'ext⟩
    have := min'_le Bset _ hmem; omega
  have hE_pair : (apE Rrel Q : Set (Fin 6)).PairwiseDisjoint (fun j => apExt Rrel Q (Q.x j)) := by
    intro j1 hj1 j2 hj2 hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact apDisjoint_ext Q hnoCloseQ (hQ0_D j1 (by have := j2.isLt; omega)) hj2 hlt
    · exact (apDisjoint_ext Q hnoCloseQ (hQ0_D j2 (by have := j1.isLt; omega)) hj1 hgt).symm
  have hE_sum_le3 : ∑ j ∈ apE Rrel Q, (apExt Rrel Q (Q.x j)).card ≤ 3 := by
    rw [← card_biUnion hE_pair]
    have hsub : (apE Rrel Q).biUnion (fun j => apExt Rrel Q (Q.x j)) ⊆ univ \ apI Q :=
      biUnion_subset.mpr fun _ _ => filter_subset _ _
    have hc := card_le_card hsub
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_coe, ctx.hLabs, apI_card] at hc; exact hc
  have hE_card : 5 - b ≤ (apE Rrel Q).card := by
    have := apE_card_add_ext Rrel Q; have := hdeg5' (Q.x ⟨5, by decide⟩); omega
  have hb0 : b = 0 := by
    have hprod : b * (5 - b) ≤ 3 := calc b * (5 - b)
        ≤ b * (apE Rrel Q).card := Nat.mul_le_mul_left b hE_card
      _ = ∑ _j ∈ apE Rrel Q, b := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ j ∈ apE Rrel Q, (apExt Rrel Q (Q.x j)).card := Finset.sum_le_sum hE_ge_b
      _ ≤ 3 := hE_sum_le3
    by_contra hne0
    have : b = 1 ∨ b = 2 ∨ b = 3 := by omega
    rcases this with rfl | rfl | rfl <;> omega
  -- With `b = 0`, `apE Rrel Q` contains ALL `j > 0`, so ALL 6 rows of `S` have pairwise disjoint exterior sets in `Labs \ P`!
  have hE_all : ∀ j : Fin 6, 0 < j.val → j ∈ apE Rrel Q := by
    intro j hj
    have hE5 : (apE Rrel Q).card = 5 := by
      have hsub : apE Rrel Q ⊆ (univ : Finset (Fin 6)).erase ⟨0, by decide⟩ := fun i hi =>
        mem_erase.mpr ⟨fun h => by have := (mem_filter.mp hi).2.1; rw [h] at this; exact Nat.lt_irrefl 0 this, mem_univ i⟩
      have hle5 := card_le_card hsub; rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at hle5; omega
    have hsub : apE Rrel Q ⊆ (univ : Finset (Fin 6)).erase ⟨0, by decide⟩ := fun i hi =>
      mem_erase.mpr ⟨fun h => by have := (mem_filter.mp hi).2.1; rw [h] at this; exact Nat.lt_irrefl 0 this, mem_univ i⟩
    have hEq := Finset.eq_of_subset_of_card_le hsub (by rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]; omega)
    rw [hEq]; exact mem_erase.mpr ⟨fun h => by rw [h] at hj; exact Nat.lt_irrefl 0 hj, mem_univ j⟩
  -- Pull `P = (apI Q).image Subtype.val ⊆ Labs` and invoke `aug_three_omissions_impossible`!
  set P : Finset V := (apI Q).image Subtype.val
  have hPLabs : P ⊆ Labs := fun y hy => by obtain ⟨a, _, rfl⟩ := mem_image.mp hy; exact a.2
  have hP5 : P.card = 5 := by rw [card_image_of_injective _ Subtype.val_injective, apI_card]
  have hQ_ext_sum : ∑ x ∈ S, ((Labs \ P).filter (R.Adj x)).card ≤ 3 := by
    have hbij : Function.Bijective Q.x :=
      (Fintype.bijective_iff_injective_and_card Q.x).mpr ⟨Q.hx, by rw [Fintype.card_fin, Fintype.card_coe, hS6]⟩
    let eS : Fin 6 ≃ S := Equiv.ofBijective Q.x hbij
    have hsum_eq : ∑ x ∈ S, ((Labs \ P).filter (R.Adj x)).card =
        ∑ i : Fin 6, (apExt Rrel Q (Q.x i)).card := by
      have h1 : ∑ x ∈ S, ((Labs \ P).filter (R.Adj x)).card =
          ∑ x : S, ((Labs \ P).filter (R.Adj x.1)).card := (Finset.sum_attach S _).symm
      rw [h1, ← Equiv.sum_comp eS]
      refine Finset.sum_congr rfl fun i _ => ?_
      refine card_bij (fun a _ => ⟨a, (mem_sdiff.mp (mem_filter.mp ‹_›).1).1⟩) ?_ ?_ ?_
      · intro a ha
        obtain ⟨haLP, hRa⟩ := mem_filter.mp ha
        obtain ⟨haL, haP⟩ := mem_sdiff.mp haLP
        exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, fun hm => haP (mem_image.mpr ⟨⟨a, haL⟩, hm, rfl⟩)⟩, hRa⟩
      · intro _ _ _ _ h; exact congrArg Subtype.val h
      · intro y hy
        obtain ⟨hyS, hRy⟩ := mem_filter.mp hy
        refine ⟨y.1, mem_filter.mpr ⟨mem_sdiff.mpr ⟨y.2, fun hm => ?_⟩, hRy⟩, rfl⟩
        obtain ⟨z, hz, hzEq⟩ := mem_image.mp hm
        exact (mem_sdiff.mp hyS).2 (Subtype.ext hzEq ▸ hz)
    rw [hsum_eq, ← Finset.add_sum_erase _ _ (mem_univ (⟨0, by decide⟩ : Fin 6)), hQ0_ext0, zero_add]
    have hsubE : (univ : Finset (Fin 6)).erase ⟨0, by decide⟩ ⊆ apE Rrel Q := fun j hj =>
      hE_all j (Nat.pos_of_ne_zero fun h0 => (mem_erase.mp hj).1 (Fin.ext h0))
    exact (Finset.sum_le_sum_of_subset hsubE).trans hE_sum_le3
  have hmiss3 : ((S ×ˢ P).filter fun p => ¬ R.Adj p.1 p.2).card ≤ 3 := by
    have hsum_eq : ((S ×ˢ P).filter fun p => ¬ R.Adj p.1 p.2).card =
        ∑ x ∈ S, (P.filter fun y => ¬ R.Adj x y).card := by
      rw [Finset.card_filter, Finset.sum_product]
      exact Finset.sum_congr rfl fun x _ => by rw [Finset.card_filter]
    rw [hsum_eq]
    calc ∑ x ∈ S, (P.filter fun y => ¬ R.Adj x y).card
        ≤ ∑ x ∈ S, ((Labs \ P).filter (R.Adj x)).card := Finset.sum_le_sum fun x hx => by
          have hsplit : (P.filter (R.Adj x)).card + ((Labs \ P).filter (R.Adj x)).card = (Labs.filter (R.Adj x)).card := by
            rw [← card_union_of_disjoint (Finset.disjoint_left.mpr fun a h1 h2 =>
              (mem_sdiff.mp (mem_filter.mp h2).1).2 (mem_filter.mp h1).1), ← filter_union, union_sdiff_of_subset hPLabs]
          have hPtot := card_filter_add_neg' P (R.Adj x)
          have h5 := hdeg5 x hx; omega
      _ ≤ 3 := hQ_ext_sum
  refine aug_three_omissions_impossible ctx hSRows hPLabs hS6 hP5 hmiss3 fun x hx hmx3 q hq => ?_
  -- If `x` misses `3` of `P`, then `deg_{Labs \ P}(x) >= 3 = |Labs \ P|`, so `x` sees ALL of `Labs \ P`!
  have hsplit : (P.filter (R.Adj x)).card + ((Labs \ P).filter (R.Adj x)).card = (Labs.filter (R.Adj x)).card := by
    rw [← card_union_of_disjoint (Finset.disjoint_left.mpr fun a h1 h2 =>
      (mem_sdiff.mp (mem_filter.mp h2).1).2 (mem_filter.mp h1).1), ← filter_union, union_sdiff_of_subset hPLabs]
  have hPtot := card_filter_add_neg' P (R.Adj x)
  have h5 := hdeg5 x hx
  have hQcard : (Labs \ P).card = 3 := by rw [card_sdiff_of_subset hPLabs, ctx.hLabs, hP5]
  have hfull : (Labs \ P).filter (R.Adj x) = Labs \ P :=
    Finset.eq_of_subset_of_card_le (filter_subset _ _) (by omega)
  rw [← hfull] at hq
  exact (mem_filter.mp hq).2

/-- Helper for §11.3: given a red `C_{10}` `(cx, cy)` on `S0 × P` (`|S0| = 5`, `|P| = 5`) and a tie `s ∉ S0`
    seeing two distinct cycle labels `cy i, cy j` (`i ≠ j`), prefix reversal yields an `AltPath6` on `insert s S0`
    of length `5` with `apI = P`, start `cx j`, and end `cx i`! -/
private lemma c10_tie_two_P_to_altPath {V : Type*} [DecidableEq V]
    {R : SimpleGraph V} {Labs S0 : Finset V}
    (cx : Fin 5 → S0) (cy : Fin 5 → Labs)
    (hcx : Function.Injective cx) (hcy : Function.Injective cy)
    (hcyc : ∀ k : Fin 5, R.Adj (cx k).1 (cy k).1 ∧
      R.Adj (cx ⟨(k.val + 1) % 5, Nat.mod_lt _ (by decide)⟩).1 (cy k).1)
    {s : V} (hs : s ∉ S0) {i j : Fin 5} (hij : i ≠ j)
    (hsi : R.Adj s (cy i).1) (hsj : R.Adj s (cy j).1) :
    ∃ Q : AltPath6 (fun (x : ↥(insert s S0)) (y : Labs) => R.Adj x.1 y.1) 5,
      (Q.x ⟨0, by decide⟩).1 = (cx j).1 ∧ (Q.x ⟨5, by decide⟩).1 = (cx i).1 ∧
      apI Q = univ.image cy := by
  let Rrel : ↥(insert s S0) → Labs → Prop := fun x y => R.Adj x.1 y.1
  -- Shift cycle so `i` is at index `0`, and `j` sits at `d = (j + 5 - i) % 5 ∈ {1, 2, 3, 4}`!
  let sh (k : Fin 5) : Fin 5 := ⟨(i.val + k.val) % 5, Nat.mod_lt _ (by decide)⟩
  have hsh_inj : Function.Injective sh := fun a b hEq => by
    have hv := congrArg Fin.val hEq; dsimp only [sh] at hv
    fin_cases i <;> fin_cases a <;> fin_cases b <;> simp_all
  let cx' : Fin 5 → S0 := fun k => cx (sh k)
  let cy' : Fin 5 → Labs := fun k => cy (sh k)
  have hsh0 : sh 0 = i := Fin.ext (by dsimp only [sh]; fin_cases i <;> decide)
  let d : Fin 5 := ⟨(j.val + 5 - i.val) % 5, Nat.mod_lt _ (by decide)⟩
  have hshd : sh d = j := Fin.ext (by dsimp only [sh, d]; fin_cases i <;> fin_cases j <;> decide)
  have hd_pos : 0 < d.val := by
    by_contra h0
    have hd0 : d = 0 := Fin.ext (by omega)
    exact hij (hsh0.symm.trans ((congrArg sh hd0.symm).trans hshd))
  -- Build initial `AltPath6 Rrel 5`: `s - cy' 0 - cx' 1 - cy' 1 - cx' 2 - ... - cy' 4 - cx' 0`!
  let px : Fin 6 → ↥(insert s S0) := fun t =>
    if h0 : t.val = 0 then ⟨s, mem_insert_self _ _⟩
    else if h5 : t.val = 5 then ⟨(cx' 0).1, mem_insert_of_mem (cx' 0).2⟩
    else ⟨(cx' ⟨t.val, by omega⟩).1, mem_insert_of_mem (cx' _).2⟩
  let P0 : AltPath6 Rrel 5 :=
    { x := px
      y := cy'
      hx := fun a b hEq => by
        have hv := congrArg Subtype.val hEq; dsimp only [px] at hv
        split_ifs at hv with h1 h2 h3 h4 h5 h6 h7 h8 <;> dsimp only at hv
        · exact Fin.ext (by omega)
        · exact (hs (hv ▸ (cx' 0).2)).elim
        · exact (hs (hv ▸ (cx' _).2)).elim
        · exact (hs (hv.symm ▸ (cx' 0).2)).elim
        · exact Fin.ext (by omega)
        · have := congrArg Fin.val (hsh_inj (hcx (Subtype.ext hv))); dsimp only at this; omega
        · exact (hs (hv.symm ▸ (cx' _).2)).elim
        · have := congrArg Fin.val (hsh_inj (hcx (Subtype.ext hv))); dsimp only at this; omega
        · have := congrArg Fin.val (hsh_inj (hcx (Subtype.ext hv))); dsimp only at this; exact Fin.ext this
      hy := hcy.comp hsh_inj
      hL := fun r => by
        dsimp only [Rrel, px, cy']
        by_cases h0 : r.val = 0
        · rw [dite_eq_left h0]
          have hr0 : r = 0 := Fin.ext h0; rw [hr0, hsh0]; exact hsi
        · rw [dite_eq_right h0, dite_eq_right (by have := r.isLt; omega)]
          exact (hcyc (sh r)).1
      hR := fun r => by
        dsimp only [Rrel, px, cy']
        have hst := (hcyc (sh r)).2
        by_cases h4 : r.val = 4
        · rw [dite_eq_right (by omega), dite_eq_left (by omega)]
          have hnxt : (⟨((sh r).val + 1) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) = sh 0 := by
            apply Fin.ext; dsimp only [sh]; fin_cases i <;> fin_cases r <;> simp_all
          rw [hnxt] at hst; exact hst
        · rw [dite_eq_right (by omega), dite_eq_right (by have := r.isLt; omega)]
          have hnxt : (⟨((sh r).val + 1) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) = sh ⟨r.val + 1, by have := r.isLt; omega⟩ := by
            apply Fin.ext; dsimp only [sh]; rw [Nat.mod_add_mod, Nat.add_assoc]
          rw [hnxt] at hst; exact hst }
  have hP0_d : Rrel (P0.x ⟨0, by decide⟩) (P0.y d) := by
    dsimp only [Rrel, P0, px, cy']; rw [hshd]; exact hsj
  let Q := apRevPrefix P0 ⟨d.val, by have := d.isLt; omega⟩ d.isLt hP0_d
  have hQ0 : (Q.x ⟨0, by decide⟩).1 = (cx j).1 := by
    dsimp only [Q, apRevPrefix, P0, px]
    rw [dite_eq_left (Nat.zero_le _), dite_eq_right (by omega), dite_eq_right (by have := d.isLt; omega)]
    exact congrArg (fun k => (cx k).1) hshd
  have hQ5 : (Q.x ⟨5, by decide⟩).1 = (cx i).1 := by
    dsimp only [Q, apRevPrefix, P0, px]
    rw [dite_eq_right (by have := d.isLt; omega), dite_eq_right (by decide), dite_eq_left rfl]
    exact congrArg (fun k => (cx k).1) hsh0
  have hQI : apI Q = univ.image cy := by
    rw [apI_revPrefix]; unfold apI
    ext y; simp only [P0, cy', mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨k, rfl⟩; exact ⟨sh k, rfl⟩
    · rintro ⟨k, rfl⟩
      have hsurj : Function.Surjective sh :=
        (Fintype.bijective_iff_injective_and_card sh).mpr ⟨hsh_inj, rfl⟩ |>.2
      obtain ⟨k', hk'⟩ := hsurj k; exact ⟨k', congrArg cy hk'⟩
  exact ⟨Q, hQ0, hQ5, hQI⟩

/-- Helper for Case 1 (`M ⊆ P`): confining any repeated exterior label to the two endpoints of `cy m0`. -/
private lemma five_strict_tie_ext_case1_confine {V : Type*} [DecidableEq V]
    {R : SimpleGraph V} {Labs S0 : Finset V}
    {s : V} (hsS0 : s ∉ S0)
    (hnoC12 : ¬ HasBipCycle (fun (x : ↥(insert s S0)) (y : Labs) => R.Adj x.1 y.1) 6)
    (gx : Fin 5 → S0) (gy : Fin 5 → Labs)
    (hgx : Function.Injective gx) (hgy : Function.Injective gy)
    (hgcyc : ∀ k : Fin 5, R.Adj (gx k).1 (gy k).1 ∧ R.Adj (gx ⟨(k.val + 1) % 5, Nat.mod_lt _ (by decide)⟩).1 (gy k).1)
    (m0 : Fin 5) (hsm0 : ∀ k : Fin 5, k ≠ m0 → R.Adj s (gy k).1)
    (z : Labs) (hzP : z ∉ univ.image gy)
    (i j : Fin 5) (hij : i ≠ j) (hzi : R.Adj (gx i).1 z.1) (hzj : R.Adj (gx j).1 z.1) :
    ({i, j} : Finset (Fin 5)) = {m0, ⟨(m0.val + 1) % 5, Nat.mod_lt _ (by decide)⟩} := by
  have hfwd : i = m0 ∨ j = m0 := by
    by_contra h; push Not at h
    obtain ⟨Q, hQ0, hQ5, hQI⟩ := c10_tie_two_P_to_altPath gx gy hgx hgy hgcyc hsS0 hij (hsm0 i h.1) (hsm0 j h.2)
    exact hnoC12 (apClose Q (hQI.symm ▸ hzP) (by rw [hQ0]; exact hzj)
      (by rw [hQ5]; exact hzi))
  let rx : Fin 5 → S0 := fun k => gx ⟨(5 - k.val) % 5, Nat.mod_lt _ (by decide)⟩
  let ry : Fin 5 → Labs := fun k => gy ⟨(4 - k.val) % 5, Nat.mod_lt _ (by decide)⟩
  have hrx : Function.Injective rx := fun a b h => by
    have hv := congrArg Fin.val (hgx h); dsimp only at hv
    have := a.isLt; have := b.isLt; exact Fin.ext (by omega)
  have hry : Function.Injective ry := fun a b h => by
    have hv := congrArg Fin.val (hgy h); dsimp only at hv
    have := a.isLt; have := b.isLt; exact Fin.ext (by omega)
  have hrcyc : ∀ k : Fin 5, R.Adj (rx k).1 (ry k).1 ∧
      R.Adj (rx ⟨(k.val + 1) % 5, Nat.mod_lt _ (by decide)⟩).1 (ry k).1 := fun k => by
    have hst := hgcyc ⟨(4 - k.val) % 5, Nat.mod_lt _ (by decide)⟩
    have h1 : (⟨((4 - k.val) % 5 + 1) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) = ⟨(5 - k.val) % 5, Nat.mod_lt _ (by decide)⟩ :=
      Fin.ext (by dsimp only; have := k.isLt; omega)
    have h2 : (⟨(5 - (k.val + 1) % 5) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) = ⟨(4 - k.val) % 5, Nat.mod_lt _ (by decide)⟩ :=
      Fin.ext (by dsimp only; have := k.isLt; omega)
    refine ⟨by dsimp only [rx, ry]; rw [← h1]; exact hst.2, by dsimp only [rx, ry]; rw [h2]; exact hst.1⟩
  let ri : Fin 5 := ⟨(5 - i.val) % 5, Nat.mod_lt _ (by decide)⟩
  let rj : Fin 5 := ⟨(5 - j.val) % 5, Nat.mod_lt _ (by decide)⟩
  have hrij : ri ≠ rj := fun h => hij (by
    have hv := congrArg Fin.val h; dsimp only [ri, rj] at hv
    have := i.isLt; have := j.isLt; exact Fin.ext (by omega))
  have hrxi : rx ri = gx i := congrArg gx (Fin.ext (by dsimp only [ri]; have := i.isLt; omega))
  have hrxj : rx rj = gx j := congrArg gx (Fin.ext (by dsimp only [rj]; have := j.isLt; omega))
  have hbwd : (⟨(4 - ri.val) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) = m0 ∨
      (⟨(4 - rj.val) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) = m0 := by
    by_contra h; push Not at h
    obtain ⟨Q, hQ0, hQ5, hQI⟩ := c10_tie_two_P_to_altPath rx ry hrx hry hrcyc hsS0 hrij (hsm0 _ h.1) (hsm0 _ h.2)
    have hzIm : z ∉ univ.image ry := fun hm => by
      obtain ⟨k, _, hk⟩ := mem_image.mp hm; exact hzP (mem_image.mpr ⟨_, mem_univ _, hk⟩)
    exact hnoC12 (apClose Q (hQI.symm ▸ hzIm) (by rw [hQ0, hrxj]; exact hzj)
      (by rw [hQ5, hrxi]; exact hzi))
  have hrev_eq : ∀ x : Fin 5, (⟨(4 - (5 - x.val) % 5) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) = m0 →
      x = ⟨(m0.val + 1) % 5, Nat.mod_lt _ (by decide)⟩ := fun x hx => by
    have hv := congrArg Fin.val hx; dsimp only at hv
    have hxlt := x.isLt; have hmlt := m0.isLt
    apply Fin.ext; dsimp only
    by_cases hx0 : x.val = 0
    · rw [hx0] at hv ⊢; simp at hv; omega
    · have h5 : (5 - x.val) % 5 = 5 - x.val := Nat.mod_eq_of_lt (by omega)
      rw [h5] at hv; omega
  have hne_succ : m0 ≠ ⟨(m0.val + 1) % 5, Nat.mod_lt _ (by decide)⟩ := fun h => by
    have hv := congrArg Fin.val h; dsimp only at hv; have := m0.isLt; omega
  rcases hfwd with rfl | rfl <;> rcases hbwd with h | h
  · exact (hne_succ (hrev_eq i h)).elim
  · rw [hrev_eq j h]
  · rw [hrev_eq i h, Finset.pair_comm]
  · exact (hne_succ (hrev_eq j h)).elim

/-- Case 1 (`M ⊆ P`) of `five_strict_tie_ext_disjoint` (Paper §11.3 lines 3755-3757). -/
private lemma five_strict_tie_ext_case1 {V : Type*} [Fintype V] [DecidableEq V]
    {R B : SimpleGraph V} {Labs Rows K : Finset V}
    (ctx : AugCtx R B Labs Rows K)
    {S0 : Finset V} (hSRows : S0 ⊆ Rows) (hS5 : S0.card = 5)
    (hdeg5 : ∀ x ∈ S0, 5 ≤ (Labs.filter (R.Adj x)).card)
    (cx : Fin 5 → S0) (cy : Fin 5 → Labs)
    (hcx : Function.Injective cx) (hcy : Function.Injective cy)
    (hcyc : ∀ k : Fin 5, R.Adj (cx k).1 (cy k).1 ∧
      R.Adj (cx ⟨(k.val + 1) % 5, Nat.mod_lt _ (by decide)⟩).1 (cy k).1)
    {s : V} (hsRows : s ∈ Rows) (hsS0 : s ∉ S0) (hs4 : (Labs.filter (R.Adj s)).card = 4)
    (hMP : Labs.filter (R.Adj s) ⊆ (univ.image cy).image Subtype.val) :
    ∀ z ∈ Labs \ (univ.image cy).image Subtype.val, ((insert s S0).filter (R.Adj z)).card ≤ 1 := by
  set P : Finset V := (univ.image cy).image Subtype.val
  have hPLabs : P ⊆ Labs := fun y hy => by obtain ⟨a, _, rfl⟩ := mem_image.mp hy; exact a.2
  have hP5 : P.card = 5 := by
    rw [card_image_of_injective _ Subtype.val_injective, card_image_of_injective _ hcy, card_univ, Fintype.card_fin]
  have hcx_bij : Function.Bijective cx :=
    (Fintype.bijective_iff_injective_and_card cx).mpr ⟨hcx, by rw [Fintype.card_fin, Fintype.card_coe, hS5]⟩
  set S6 := insert s S0
  have hS6Rows : S6 ⊆ Rows := insert_subset hsRows hSRows
  have hnoC12 : ¬ HasBipCycle (fun (x : ↥(insert s S0)) (y : Labs) => R.Adj x.1 y.1) 6 := fun hc =>
    ctx.hnoR (bip_cycle_to_cycleGraph (by decide) (ctx.hdisj.mono_right hS6Rows).symm hc)
  have hcase1_confine := five_strict_tie_ext_case1_confine hsS0 hnoC12
  have hPdiff1 : (P \ Labs.filter (R.Adj s)).card = 1 := by
    rw [card_sdiff_of_subset hMP, hP5, hs4]
  obtain ⟨u, huEq⟩ := Finset.card_eq_one.mp hPdiff1
  have huP : u ∈ P := (mem_sdiff.mp (huEq ▸ mem_singleton_self u)).1
  obtain ⟨uL, huIm, rfl⟩ := mem_image.mp huP
  obtain ⟨m0, _, hm0⟩ := mem_image.mp huIm
  subst hm0
  have hsm0 : ∀ k : Fin 5, k ≠ m0 → R.Adj s (cy k).1 := fun k hk => by
    by_contra hnr
    have hm : (cy k).1 ∈ P \ Labs.filter (R.Adj s) :=
      mem_sdiff.mpr ⟨mem_image.mpr ⟨cy k, mem_image.mpr ⟨k, mem_univ k, rfl⟩, rfl⟩,
        fun hf => hnr (mem_filter.mp hf).2⟩
    rw [huEq, mem_singleton] at hm
    exact hk (hcy (Subtype.ext hm))
  intro z hzLP
  have hzL : z ∈ Labs := (mem_sdiff.mp hzLP).1
  have hzP : z ∉ P := (mem_sdiff.mp hzLP).2
  have hnsz : ¬ R.Adj s z := fun h => hzP (hMP (mem_filter.mpr ⟨hzL, h⟩))
  by_contra hgt
  obtain ⟨x1, hx1f, x2, hx2f, hx12⟩ := Finset.one_lt_card.mp (by omega : 1 < (S6.filter (R.Adj z)).card)
  have hx1S0 : x1 ∈ S0 := (mem_insert.mp (mem_filter.mp hx1f).1).resolve_left (fun h => hnsz (h ▸ (mem_filter.mp hx1f).2.symm))
  have hx2S0 : x2 ∈ S0 := (mem_insert.mp (mem_filter.mp hx2f).1).resolve_left (fun h => hnsz (h ▸ (mem_filter.mp hx2f).2.symm))
  obtain ⟨i, hi⟩ := hcx_bij.2 ⟨x1, hx1S0⟩
  obtain ⟨j, hj⟩ := hcx_bij.2 ⟨x2, hx2S0⟩
  have hij : i ≠ j := fun h => hx12 (congrArg Subtype.val (hi.symm.trans ((congrArg cx h).trans hj)))
  have hzIm : (⟨z, hzL⟩ : Labs) ∉ univ.image cy := fun hm => hzP (mem_image.mpr ⟨⟨z, hzL⟩, hm, rfl⟩)
  have hzi : R.Adj (cx i).1 z := by rw [hi]; exact (mem_filter.mp hx1f).2.symm
  have hzj : R.Adj (cx j).1 z := by rw [hj]; exact (mem_filter.mp hx2f).2.symm
  have hij_eq := hcase1_confine cx cy hcx hcy hcyc m0 hsm0 ⟨z, hzL⟩ hzIm i j hij hzi hzj
  set m1 : Fin 5 := ⟨(m0.val + 1) % 5, Nat.mod_lt _ (by decide)⟩
  have hm01 : m0 ≠ m1 := fun h => by have hv := congrArg Fin.val h; dsimp only [m1] at hv; have := m0.isLt; omega
  have hzm0 : R.Adj (cx m0).1 z := by
    have hm : m0 ∈ ({i, j} : Finset (Fin 5)) := by rw [hij_eq]; exact mem_insert_self m0 {m1}
    simp only [mem_insert, mem_singleton] at hm; rcases hm with rfl | rfl <;> assumption
  have hzm1 : R.Adj (cx m1).1 z := by
    have hm : m1 ∈ ({i, j} : Finset (Fin 5)) := by rw [hij_eq]; exact mem_insert_of_mem (mem_singleton_self m1)
    simp only [mem_insert, mem_singleton] at hm; rcases hm with rfl | rfl <;> assumption
  let cy' : Fin 5 → Labs := fun k => if k = m0 then ⟨z, hzL⟩ else cy k
  have hcy' : Function.Injective cy' := fun a b hEq => by
    dsimp only [cy'] at hEq; split_ifs at hEq with ha hb hb
    · exact ha.trans hb.symm
    · exact (hzIm (mem_image.mpr ⟨b, mem_univ b, hEq.symm⟩)).elim
    · exact (hzIm (mem_image.mpr ⟨a, mem_univ a, hEq⟩)).elim
    · exact hcy hEq
  have hcyc' : ∀ k : Fin 5, R.Adj (cx k).1 (cy' k).1 ∧
      R.Adj (cx ⟨(k.val + 1) % 5, Nat.mod_lt _ (by decide)⟩).1 (cy' k).1 := fun k => by
    dsimp only [cy']; split_ifs with hk
    · subst hk; exact ⟨hzm0, hzm1⟩
    · exact hcyc k
  have hsm0' : ∀ k : Fin 5, k ≠ m0 → R.Adj s (cy' k).1 := fun k hk => by
    dsimp only [cy']; rw [ite_eq_right hk]; exact hsm0 k hk
  set Rest : Finset (Fin 5) := (univ : Finset (Fin 5)) \ {m0, m1}
  have hRest3 : Rest.card = 3 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, card_pair hm01]
  have hQ2 : ((Labs \ P).erase z).card = 2 := by
    rw [card_erase_of_mem hzLP, card_sdiff_of_subset hPLabs, ctx.hLabs, hP5]
  have hRest_not_z : ∀ k ∈ Rest, ¬ R.Adj (cx k).1 z := fun k hk hRk => by
    have hk0 : k ≠ m0 := fun h => (mem_sdiff.mp hk).2 (h ▸ mem_insert_self m0 {m1})
    have hEq := hcase1_confine cx cy hcx hcy hcyc m0 hsm0 ⟨z, hzL⟩ hzIm k m0 hk0 hRk hzm0
    have hm : k ∈ ({m0, m1} : Finset (Fin 5)) := by rw [← hEq]; exact mem_insert_self k {m0}
    exact (mem_sdiff.mp hk).2 hm
  have hRest_not_u : ∀ k ∈ Rest, ¬ R.Adj (cx k).1 (cy m0).1 := fun k hk hRk => by
    have hk0 : k ≠ m0 := fun h => (mem_sdiff.mp hk).2 (h ▸ mem_insert_self m0 {m1})
    have huIm' : cy m0 ∉ univ.image cy' := fun hm => by
      obtain ⟨a, _, ha⟩ := mem_image.mp hm; dsimp only [cy'] at ha; split_ifs at ha with ha0
      · exact hzIm (mem_image.mpr ⟨m0, mem_univ m0, ha.symm⟩)
      · exact ha0 (hcy ha)
    have hEq := hcase1_confine cx cy' hcx hcy' hcyc' m0 hsm0' (cy m0) huIm' k m0 hk0 hRk (hcyc m0).1
    have hm : k ∈ ({m0, m1} : Finset (Fin 5)) := by rw [← hEq]; exact mem_insert_self k {m0}
    exact (mem_sdiff.mp hk).2 hm
  have hRest_hits : ∀ k ∈ Rest, ∃ q ∈ (Labs \ P).erase z, R.Adj (cx k).1 q := fun k hk => by
    by_contra hall; push Not at hall
    have hsub : Labs.filter (R.Adj (cx k).1) ⊆ P.erase (cy m0).1 := fun a ha => by
      obtain ⟨haL, hRa⟩ := mem_filter.mp ha
      have hne_u : a ≠ (cy m0).1 := fun h => hRest_not_u k hk (h ▸ hRa)
      refine mem_erase.mpr ⟨hne_u, ?_⟩
      by_contra haP
      have haz : a ≠ z := fun h => hRest_not_z k hk (h ▸ hRa)
      exact hall a (mem_erase.mpr ⟨haz, mem_sdiff.mpr ⟨haL, haP⟩⟩) hRa
    have hc := (hdeg5 (cx k).1 (cx k).2).trans (card_le_card hsub)
    rw [card_erase_of_mem (mem_image.mpr ⟨cy m0, mem_image.mpr ⟨m0, mem_univ m0, rfl⟩, rfl⟩), hP5] at hc
    exact Nat.not_succ_le_self 4 hc
  choose f hf_mem hf_adj using hRest_hits
  have hcard_le : Rest.card ≤ ((Labs \ P).erase z).card :=
    card_le_of_inj' (fun k => if hk : k ∈ Rest then f k hk else z)
      (fun k hk => by rw [dite_eq_left hk]; exact hf_mem k hk)
      (fun k1 hk1 k2 hk2 hEq => by
        rw [dite_eq_left hk1, dite_eq_left hk2] at hEq
        by_contra hne
        have hqM := hf_mem k1 hk1
        have hqL : f k1 hk1 ∈ Labs := (mem_sdiff.mp (mem_erase.mp hqM).2).1
        have hqP : f k1 hk1 ∉ P := (mem_sdiff.mp (mem_erase.mp hqM).2).2
        have hqIm : (⟨f k1 hk1, hqL⟩ : Labs) ∉ univ.image cy := fun hm => hqP (mem_image.mpr ⟨⟨f k1 hk1, hqL⟩, hm, rfl⟩)
        have hEq12 := hcase1_confine cx cy hcx hcy hcyc m0 hsm0 ⟨f k1 hk1, hqL⟩ hqIm k1 k2 hne
          (hf_adj k1 hk1) (by dsimp only; rw [hEq]; exact hf_adj k2 hk2)
        have hm : k1 ∈ ({m0, m1} : Finset (Fin 5)) := by rw [← hEq12]; exact mem_insert_self k1 {k2}
        exact (mem_sdiff.mp hk1).2 hm)
  rw [hRest3, hQ2] at hcard_le
  exact Nat.not_succ_le_self 2 hcard_le

/-- Case 2 (`¬ M ⊆ P`) of `five_strict_tie_ext_disjoint` (Paper §11.3 lines 3758-3761). -/
private lemma five_strict_tie_ext_case2 {V : Type*} [Fintype V] [DecidableEq V]
    {R B : SimpleGraph V} {Labs Rows K : Finset V}
    (ctx : AugCtx R B Labs Rows K)
    {S0 : Finset V} (hSRows : S0 ⊆ Rows) (hS5 : S0.card = 5)
    (hdeg5 : ∀ x ∈ S0, 5 ≤ (Labs.filter (R.Adj x)).card)
    (cx : Fin 5 → S0) (cy : Fin 5 → Labs)
    (hcx : Function.Injective cx) (hcy : Function.Injective cy)
    (hcyc : ∀ k : Fin 5, R.Adj (cx k).1 (cy k).1 ∧
      R.Adj (cx ⟨(k.val + 1) % 5, Nat.mod_lt _ (by decide)⟩).1 (cy k).1)
    {s : V} (hsRows : s ∈ Rows) (hsS0 : s ∉ S0) (hs4 : (Labs.filter (R.Adj s)).card = 4)
    (hMP : ¬ Labs.filter (R.Adj s) ⊆ (univ.image cy).image Subtype.val) :
    ∀ z ∈ Labs \ (univ.image cy).image Subtype.val, ((insert s S0).filter (R.Adj z)).card ≤ 1 := by
  set P : Finset V := (univ.image cy).image Subtype.val
  have hPLabs : P ⊆ Labs := fun y hy => by obtain ⟨a, _, rfl⟩ := mem_image.mp hy; exact a.2
  have hP5 : P.card = 5 := by
    rw [card_image_of_injective _ Subtype.val_injective, card_image_of_injective _ hcy, card_univ, Fintype.card_fin]
  set S6 := insert s S0
  have hS6Rows : S6 ⊆ Rows := insert_subset hsRows hSRows
  have hS6card : S6.card = 6 := by rw [card_insert_of_notMem hsS0, hS5]
  let Rrel : S6 → Labs → Prop := fun x y => R.Adj x.1 y.1
  have hnoC12 : ¬ HasBipCycle Rrel 6 := fun hc =>
    ctx.hnoR (bip_cycle_to_cycleGraph (by decide) (ctx.hdisj.mono_right hS6Rows).symm hc)
  have hs_ext_pos : 1 ≤ ((Labs \ P).filter (R.Adj s)).card := by
    rw [Finset.not_subset] at hMP
    obtain ⟨q, hqf, hqP⟩ := hMP
    exact Finset.card_pos.mpr ⟨q, mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_filter.mp hqf).1, hqP⟩, (mem_filter.mp hqf).2⟩⟩
  have hMP_split : (P.filter (R.Adj s)).card + ((Labs \ P).filter (R.Adj s)).card = 4 := by
    rw [← card_union_of_disjoint (Finset.disjoint_left.mpr fun a h1 h2 =>
      (mem_sdiff.mp (mem_filter.mp h2).1).2 (mem_filter.mp h1).1), ← filter_union, union_sdiff_of_subset hPLabs, hs4]
  have hQ3 : (Labs \ P).card = 3 := by rw [card_sdiff_of_subset hPLabs, ctx.hLabs, hP5]
  have hs_P_pos : 1 ≤ (P.filter (R.Adj s)).card := by
    have : ((Labs \ P).filter (R.Adj s)).card ≤ 3 := (card_le_card (filter_subset _ _)).trans (le_of_eq hQ3)
    omega
  have hdeg_S6 : ∀ x : S6, x.1 ≠ s → 5 ≤ (univ.filter (Rrel x)).card := fun x hxs => by
    have hxS0 : x.1 ∈ S0 := (mem_insert.mp x.2).resolve_left hxs
    exact (hdeg5 x.1 hxS0).trans (card_le_of_inj' (s := Labs.filter (R.Adj x.1))
      (fun a => if ha : a ∈ Labs then ⟨a, ha⟩ else cy 0)
      (fun a ha => by have haL := (mem_filter.mp ha).1; simp only [haL, ↓reduceDIte, mem_filter, mem_univ, true_and]; exact (mem_filter.mp ha).2)
      (fun a1 ha1 a2 ha2 hEq => by have h1 := (mem_filter.mp ha1).1; have h2 := (mem_filter.mp ha2).1; simp only [h1, h2, ↓reduceDIte, Subtype.mk.injEq] at hEq; exact hEq))
  have hdeg_s : (univ.filter (Rrel ⟨s, mem_insert_self _ _⟩)).card = 4 := by
    have h1 : (univ.filter (Rrel ⟨s, mem_insert_self _ _⟩)).card = (Labs.filter (R.Adj s)).card :=
      card_bij (fun a _ => a.1)
        (fun a ha => mem_filter.mpr ⟨a.2, (mem_filter.mp ha).2⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun a ha => ⟨⟨a, (mem_filter.mp ha).1⟩, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ha).2⟩, rfl⟩)
    rw [h1, hs4]
  have hex_P0 : ∃ P0 : AltPath6 Rrel 5, (P0.x ⟨0, by decide⟩).1 ≠ s ∧
      apI P0 = univ.image cy ∧ (apExt Rrel P0 (P0.x ⟨0, by decide⟩)).card = 0 := by
    by_cases hsP1 : (P.filter (R.Adj s)).card = 1
    · obtain ⟨y0, hy0Eq⟩ := Finset.card_eq_one.mp hsP1
      have hy0f : y0 ∈ P.filter (R.Adj s) := hy0Eq ▸ mem_singleton_self y0
      obtain ⟨y0L, hy0Im, rfl⟩ := mem_image.mp (mem_filter.mp hy0f).1
      obtain ⟨m0, _, hm0⟩ := mem_image.mp hy0Im; subst hm0
      have hRsm0 : R.Adj s (cy m0).1 := (mem_filter.mp hy0f).2
      have hsQ_full : ∀ q ∈ Labs \ P, R.Adj s q := fun q hq => by
        have hEq : (Labs \ P).filter (R.Adj s) = Labs \ P :=
          Finset.eq_of_subset_of_card_le (filter_subset _ _) (by omega)
        rw [← hEq] at hq; exact (mem_filter.mp hq).2
      let px : Fin 6 → S6 := fun t =>
        if h5 : t.val = 5 then ⟨s, mem_insert_self _ _⟩
        else ⟨(cx ⟨(m0.val + 5 - t.val) % 5, Nat.mod_lt _ (by decide)⟩).1, mem_insert_of_mem (cx _).2⟩
      let py : Fin 5 → Labs := fun r => cy ⟨(m0.val + 4 - r.val) % 5, Nat.mod_lt _ (by decide)⟩
      have hpx : Function.Injective px := fun a b hEq => by
        have hv := congrArg Subtype.val hEq; dsimp only [px] at hv
        split_ifs at hv with ha hb hb <;> dsimp only at hv
        · exact Fin.ext (by omega)
        · exact (hsS0 (hv ▸ (cx _).2)).elim
        · exact (hsS0 (hv.symm ▸ (cx _).2)).elim
        · have hv' := congrArg Fin.val (hcx (Subtype.ext hv)); dsimp only at hv'
          have := m0.isLt; have := a.isLt; have := b.isLt; exact Fin.ext (by omega)
      have hpy : Function.Injective py := fun a b hEq => by
        have hv' := congrArg Fin.val (hcy hEq); dsimp only at hv'
        have := m0.isLt; have := a.isLt; have := b.isLt; exact Fin.ext (by omega)
      have hL : ∀ r : Fin 5, Rrel (px ⟨r.val, by omega⟩) (py r) := fun r => by
        dsimp only [Rrel, px, py]; rw [dite_eq_right (by have := r.isLt; omega)]
        have hst := (hcyc ⟨(m0.val + 4 - r.val) % 5, Nat.mod_lt _ (by decide)⟩).2
        have hidx : (⟨((m0.val + 4 - r.val) % 5 + 1) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) =
            ⟨(m0.val + 5 - r.val) % 5, Nat.mod_lt _ (by decide)⟩ :=
          Fin.ext (by dsimp only; have := m0.isLt; have := r.isLt; omega)
        rw [hidx] at hst; exact hst
      have hR : ∀ r : Fin 5, Rrel (px ⟨r.val + 1, by omega⟩) (py r) := fun r => by
        dsimp only [Rrel, px, py]
        by_cases h4 : r.val = 4
        · rw [dite_eq_left (by omega)]
          have hidx : (⟨(m0.val + 4 - r.val) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) = m0 :=
            Fin.ext (by dsimp only; have := m0.isLt; omega)
          rw [hidx]; exact hRsm0
        · rw [dite_eq_right (by have := r.isLt; omega)]
          have hidx : (⟨(m0.val + 5 - (r.val + 1)) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) =
              ⟨(m0.val + 4 - r.val) % 5, Nat.mod_lt _ (by decide)⟩ :=
            Fin.ext (by dsimp only; have := m0.isLt; have := r.isLt; omega)
          rw [hidx]; exact (hcyc _).1
      let Q0 : AltPath6 Rrel 5 := ⟨px, py, hpx, hpy, hL, hR⟩
      have hQI : apI Q0 = univ.image cy := by
        ext y; simp only [apI, Q0, py, mem_image, mem_univ, true_and]
        constructor
        · rintro ⟨r, rfl⟩; exact ⟨_, rfl⟩
        · rintro ⟨k, rfl⟩
          refine ⟨⟨(m0.val + 4 - k.val) % 5, Nat.mod_lt _ (by decide)⟩, congrArg cy ?_⟩
          exact Fin.ext (by dsimp only; have := m0.isLt; have := k.isLt; omega)
      have h0 : (Q0.x ⟨0, by decide⟩).1 = (cx m0).1 := by
        dsimp only [Q0, px]; rw [dite_eq_right (by decide)]
        exact congrArg (fun k => (cx k).1) (Fin.ext (by dsimp only; have := m0.isLt; omega))
      have hxm0_ext0 : ∀ z : Labs, z ∉ univ.image cy → ¬ R.Adj (cx m0).1 z.1 := by
        intro z hzIm hRzm0
        have hzLP : z.1 ∈ Labs \ P := mem_sdiff.mpr ⟨z.2, fun hm => by
          obtain ⟨a, ha, haEq⟩ := mem_image.mp hm; exact hzIm (Subtype.ext haEq ▸ ha)⟩
        exact hnoC12 (apClose Q0 (hQI.symm ▸ hzIm) (by dsimp only [Rrel]; rw [h0]; exact hRzm0) (hsQ_full z.1 hzLP))
      refine ⟨Q0, fun h => hsS0 (h ▸ h0 ▸ (cx m0).2), hQI, ?_⟩
      unfold apExt; rw [card_eq_zero, filter_eq_empty_iff]
      intro z hz; dsimp only [Rrel]; rw [h0]; exact hxm0_ext0 z (hQI ▸ (mem_sdiff.mp hz).2)
    · obtain ⟨y1, hy1f, y2, hy2f, hy12⟩ := Finset.one_lt_card.mp (by omega : 1 < (P.filter (R.Adj s)).card)
      obtain ⟨y1L, hy1Im, rfl⟩ := mem_image.mp (mem_filter.mp hy1f).1
      obtain ⟨y2L, hy2Im, rfl⟩ := mem_image.mp (mem_filter.mp hy2f).1
      obtain ⟨i, _, rfl⟩ := mem_image.mp hy1Im
      obtain ⟨j, _, rfl⟩ := mem_image.mp hy2Im
      have hij : i ≠ j := fun h => hy12 (by subst h; rfl)
      obtain ⟨Q0, hQ0_0, hQ0_5, hQ0I⟩ := c10_tie_two_P_to_altPath cx cy hcx hcy hcyc hsS0 hij
        (mem_filter.mp hy1f).2 (mem_filter.mp hy2f).2
      have hnoClose0 : ∀ Q' : AltPath6 Rrel 5, (∀ t, ∃ k, Q'.x t = Q0.x k) →
          ∀ w ∉ apI Q', Rrel (Q'.x ⟨0, by decide⟩) w → Rrel (Q'.x ⟨5, by decide⟩) w → False :=
        fun Q' _ w hwI h0 h5 => hnoC12 (apClose Q' hwI h0 h5)
      have hsum := ap_sum_ext_le8 (by rw [Fintype.card_coe, ctx.hLabs]) (by decide) Q0
        (fun a ha b hb hab => apDisjoint_ext Q0 hnoClose0 ha hb hab)
      change (apExt Rrel Q0 (Q0.x ⟨0, by decide⟩)).card + (apExt Rrel Q0 (Q0.x ⟨5, by decide⟩)).card +
        ∑ i ∈ apD Rrel Q0 ∩ apE Rrel Q0, (apExt Rrel Q0 (Q0.x i)).card ≤ 8 - 5 at hsum
      have h0d := hdeg_S6 (Q0.x ⟨0, by decide⟩) (fun h => hsS0 (h ▸ hQ0_0 ▸ (cx j).2))
      have h5d := hdeg_S6 (Q0.x ⟨5, by decide⟩) (fun h => hsS0 (h ▸ hQ0_5 ▸ (cx i).2))
      have hD := apD_card_add_ext Rrel Q0
      have hE := apE_card_add_ext Rrel Q0
      have hDE_u : (apD Rrel Q0 ∪ apE Rrel Q0).card ≤ 6 := (card_le_univ _).trans (by simp)
      have hDE_i := card_union_add_card_inter (apD Rrel Q0) (apE Rrel Q0)
      have hex0 : ∃ i0 ∈ apD Rrel Q0 ∩ apE Rrel Q0, (apExt Rrel Q0 (Q0.x i0)).card = 0 := by
        by_contra hall; push Not at hall
        have hge : (apD Rrel Q0 ∩ apE Rrel Q0).card ≤ ∑ t ∈ apD Rrel Q0 ∩ apE Rrel Q0, (apExt Rrel Q0 (Q0.x t)).card :=
          (by rw [Finset.sum_const, smul_eq_mul, mul_one] : _ = ∑ _t ∈ apD Rrel Q0 ∩ apE Rrel Q0, 1).trans_le
            (Finset.sum_le_sum fun t ht => Nat.pos_of_ne_zero (hall t ht))
        omega
      obtain ⟨i0, hi0DE, hi0_ext0⟩ := hex0
      have hi0_nes : (Q0.x i0).1 ≠ s := by
        intro hEq
        have hs_ext_eq : (apExt Rrel Q0 (Q0.x i0)).card = ((Labs \ P).filter (R.Adj s)).card := by
          refine card_bij (fun a _ => a.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
          · intro a ha
            obtain ⟨haS, hRa⟩ := mem_filter.mp ha
            refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨a.2, fun hm => ?_⟩, hEq ▸ hRa⟩
            obtain ⟨b, hb, hbEq⟩ := mem_image.mp hm
            exact (mem_sdiff.mp haS).2 (hQ0I.symm ▸ (Subtype.ext hbEq ▸ hb))
          · intro a ha
            obtain ⟨haLP, hRa⟩ := mem_filter.mp ha
            obtain ⟨haL, haP⟩ := mem_sdiff.mp haLP
            refine ⟨⟨a, haL⟩, mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, fun hm => ?_⟩,
              by dsimp only [Rrel]; rw [hEq]; exact hRa⟩, rfl⟩
            exact haP (mem_image.mpr ⟨⟨a, haL⟩, hQ0I ▸ hm, rfl⟩)
        omega
      obtain ⟨hi0Lt, hR0⟩ := (mem_filter.mp (mem_inter.mp hi0DE).1).2
      let P0 := apRevPrefix Q0 i0 hi0Lt hR0
      have hP0_0 : P0.x ⟨0, by decide⟩ = Q0.x i0 := by
        dsimp only [P0, apRevPrefix]; rw [dite_eq_left (Nat.zero_le _)]; exact congrArg Q0.x (Fin.ext (by simp))
      have hP0_I : apI P0 = univ.image cy := by rw [apI_revPrefix, hQ0I]
      have hP0_ext0 : (apExt Rrel P0 (P0.x ⟨0, by decide⟩)).card = 0 := by
        rw [hP0_0]; unfold apExt; rw [apI_revPrefix]; exact hi0_ext0
      exact ⟨P0, fun h => hi0_nes (by rw [← hP0_0]; exact h), hP0_I, hP0_ext0⟩
  obtain ⟨P0, hP0_nes, hP0I, hP0_ext0⟩ := hex_P0
  let Bset := (Finset.range 4).filter fun b =>
    ∃ Q : AltPath6 Rrel 5, Q.x ⟨0, by decide⟩ = P0.x ⟨0, by decide⟩ ∧ apI Q = univ.image cy ∧
      (apExt Rrel Q (Q.x ⟨5, by decide⟩)).card = b
  have hP0_b_le3 : (apExt Rrel P0 (P0.x ⟨5, by decide⟩)).card ≤ 3 := by
    have hc := card_le_card (filter_subset _ _ : apExt Rrel P0 (P0.x ⟨5, by decide⟩) ⊆ univ \ apI P0)
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_coe, ctx.hLabs, apI_card] at hc; exact hc
  have hBne : Bset.Nonempty := ⟨_, mem_filter.mpr ⟨mem_range.mpr (by omega), P0, rfl, hP0I, rfl⟩⟩
  obtain ⟨b', hb'_eq, hb'_mem⟩ : ∃ b, b = Bset.min' hBne ∧ b ∈ Bset := ⟨_, rfl, min'_mem Bset hBne⟩
  obtain ⟨hb'_lt, Q, hQ0, hQI, hQb'⟩ := mem_filter.mp hb'_mem
  have hb'3 : b' ≤ 3 := by have := mem_range.mp hb'_lt; omega
  have hnoCloseQ : ∀ Q' : AltPath6 Rrel 5, (∀ t, ∃ k, Q'.x t = Q.x k) →
      ∀ w ∉ apI Q', Rrel (Q'.x ⟨0, by decide⟩) w → Rrel (Q'.x ⟨5, by decide⟩) w → False :=
    fun Q' _ w hwI h0 h5 => hnoC12 (apClose Q' hwI h0 h5)
  have hprops : ∀ Q' : AltPath6 Rrel 5, Q'.x ⟨0, by decide⟩ = P0.x ⟨0, by decide⟩ → apI Q' = univ.image cy →
      (∀ i : Fin 6, i.val < 5 → i ∈ apD Rrel Q') ∧
      (∀ j ∈ apE Rrel Q', b' ≤ (apExt Rrel Q' (Q'.x j)).card) ∧
      (apE Rrel Q' : Set (Fin 6)).PairwiseDisjoint (fun j => apExt Rrel Q' (Q'.x j)) ∧
      (∑ j ∈ apE Rrel Q', (apExt Rrel Q' (Q'.x j)).card ≤ 3) := by
    intro Q' hQ'0 hQ'I
    have hQ'0_ext0 : (apExt Rrel Q' (Q'.x ⟨0, by decide⟩)).card = 0 := by
      rw [hQ'0]; unfold apExt; rw [hQ'I, ← hP0I]; exact hP0_ext0
    have hD_all : ∀ i : Fin 6, i.val < 5 → i ∈ apD Rrel Q' := fun i hi => by
      have hD5 : (apD Rrel Q').card = 5 := by
        have hd := apD_card_add_ext Rrel Q'
        have h5 := hdeg_S6 (Q'.x ⟨0, by decide⟩) (hQ'0.symm ▸ hP0_nes)
        have hsub : apD Rrel Q' ⊆ (univ : Finset (Fin 6)).erase ⟨5, by decide⟩ := fun j hj =>
          mem_erase.mpr ⟨fun h => by have := (mem_filter.mp hj).2.1; rw [h] at this; exact Nat.lt_irrefl 5 this, mem_univ j⟩
        have hle5 := card_le_card hsub; rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at hle5; omega
      have hsub : apD Rrel Q' ⊆ (univ : Finset (Fin 6)).erase ⟨5, by decide⟩ := fun j hj =>
        mem_erase.mpr ⟨fun h => by have := (mem_filter.mp hj).2.1; rw [h] at this; exact Nat.lt_irrefl 5 this, mem_univ j⟩
      have hEq := Finset.eq_of_subset_of_card_le hsub (by rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]; omega)
      rw [hEq]; exact mem_erase.mpr ⟨fun h => by rw [h] at hi; exact Nat.lt_irrefl 5 hi, mem_univ i⟩
    have hge_b' : ∀ j ∈ apE Rrel Q', b' ≤ (apExt Rrel Q' (Q'.x j)).card := fun j hj => by
      obtain ⟨hjPos, hRs⟩ := (mem_filter.mp hj).2
      let Q'' := apRevSuffix Q' j hjPos hRs
      have hQ''0 : Q''.x ⟨0, by decide⟩ = P0.x ⟨0, by decide⟩ := by
        rw [← hQ'0]; dsimp only [Q'', apRevSuffix, apRev, apRevPrefix]; rw [dite_eq_right (by omega)]
      have hQ''5 : Q''.x ⟨5, by decide⟩ = Q'.x j := by
        dsimp only [Q'', apRevSuffix, apRev, apRevPrefix]
        rw [dite_eq_left (by omega)]; exact congrArg Q'.x (Fin.ext (by dsimp only; have := j.isLt; omega))
      have hQ''I : apI Q'' = univ.image cy := by rw [apI_revSuffix, hQ'I]
      have hQ''ext : apExt Rrel Q'' (Q''.x ⟨5, by decide⟩) = apExt Rrel Q' (Q'.x j) := by
        rw [hQ''5]; unfold apExt; rw [apI_revSuffix]
      have hle3 : (apExt Rrel Q'' (Q''.x ⟨5, by decide⟩)).card ≤ 3 := by
        have hc := card_le_card (filter_subset _ _ : apExt Rrel Q'' (Q''.x ⟨5, by decide⟩) ⊆ univ \ apI Q'')
        rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_coe, ctx.hLabs, apI_card] at hc; exact hc
      have hmem : (apExt Rrel Q' (Q'.x j)).card ∈ Bset :=
        mem_filter.mpr ⟨mem_range.mpr (by rw [← hQ''ext]; omega), Q'', hQ''0, hQ''I, congrArg Finset.card hQ''ext⟩
      have := min'_le Bset _ hmem; omega
    have hpair : (apE Rrel Q' : Set (Fin 6)).PairwiseDisjoint (fun j => apExt Rrel Q' (Q'.x j)) := by
      intro j1 hj1 j2 hj2 hne
      have hnoC' : ∀ Q'' : AltPath6 Rrel 5, (∀ t, ∃ k, Q''.x t = Q'.x k) →
          ∀ w ∉ apI Q'', Rrel (Q''.x ⟨0, by decide⟩) w → Rrel (Q''.x ⟨5, by decide⟩) w → False :=
        fun Q'' _ w hwI h0 h5 => hnoC12 (apClose Q'' hwI h0 h5)
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · exact apDisjoint_ext Q' hnoC' (hD_all j1 (by have := j2.isLt; omega)) hj2 hlt
      · exact (apDisjoint_ext Q' hnoC' (hD_all j2 (by have := j1.isLt; omega)) hj1 hgt).symm
    have hsum3 : ∑ j ∈ apE Rrel Q', (apExt Rrel Q' (Q'.x j)).card ≤ 3 := by
      rw [← card_biUnion hpair]
      have hc := card_le_card (biUnion_subset.mpr fun _ _ => filter_subset _ _ :
        (apE Rrel Q').biUnion (fun j => apExt Rrel Q' (Q'.x j)) ⊆ univ \ apI Q')
      rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_coe, ctx.hLabs, apI_card] at hc; exact hc
    exact ⟨hD_all, hge_b', hpair, hsum3⟩
  obtain ⟨hD_all, hge_b', hpair, hsum3⟩ := hprops Q hQ0 hQI
  have hfinish_disj : (∀ i j : Fin 6, i ≠ j → Disjoint (apExt Rrel Q (Q.x i)) (apExt Rrel Q (Q.x j))) →
      ∀ z ∈ Labs \ P, (S6.filter (R.Adj z)).card ≤ 1 := by
    intro hall_disj z hzLP
    have hzL := (mem_sdiff.mp hzLP).1; have hzP := (mem_sdiff.mp hzLP).2
    have hbij : Function.Bijective Q.x :=
      (Fintype.bijective_iff_injective_and_card Q.x).mpr ⟨Q.hx, by rw [Fintype.card_fin, Fintype.card_coe, hS6card]⟩
    by_contra hgt
    obtain ⟨x1, hx1f, x2, hx2f, hx12⟩ := Finset.one_lt_card.mp (by omega : 1 < (S6.filter (R.Adj z)).card)
    obtain ⟨i, hi⟩ := hbij.2 ⟨x1, (mem_filter.mp hx1f).1⟩
    obtain ⟨j, hj⟩ := hbij.2 ⟨x2, (mem_filter.mp hx2f).1⟩
    have hij : i ≠ j := fun h => hx12 (congrArg Subtype.val (hi.symm.trans ((congrArg Q.x h).trans hj)))
    have hzNotI : (⟨z, hzL⟩ : Labs) ∉ apI Q := fun hm => hzP (mem_image.mpr ⟨⟨z, hzL⟩, hQI ▸ hm, rfl⟩)
    exact Finset.disjoint_left.mp (hall_disj i j hij)
      (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hzNotI⟩, by dsimp only [Rrel]; rw [hi]; exact (mem_filter.mp hx1f).2.symm⟩)
      (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hzNotI⟩, by dsimp only [Rrel]; rw [hj]; exact (mem_filter.mp hx2f).2.symm⟩)
  rcases (by omega : b' = 0 ∨ b' = 1 ∨ b' = 2 ∨ b' = 3) with rfl | rfl | rfl | rfl
  · have hQ5_nes : (Q.x ⟨5, by decide⟩).1 ≠ s := fun hEq => by
      have h1 : (apExt Rrel Q (Q.x ⟨5, by decide⟩)).card = ((Labs \ P).filter (R.Adj s)).card :=
        card_bij (fun a _ => a.1)
          (fun a ha => mem_filter.mpr ⟨mem_sdiff.mpr ⟨a.2, fun hm => by
            obtain ⟨b, hb, hbEq⟩ := mem_image.mp hm
            exact (mem_sdiff.mp (mem_filter.mp ha).1).2 (hQI.symm ▸ (Subtype.ext hbEq ▸ hb))⟩,
            by have hR := (mem_filter.mp ha).2; dsimp only [Rrel] at hR; rw [hEq] at hR; exact hR⟩)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun a ha => ⟨⟨a, (mem_sdiff.mp (mem_filter.mp ha).1).1⟩,
            mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, fun hm => (mem_sdiff.mp (mem_filter.mp ha).1).2
              (mem_image.mpr ⟨⟨a, (mem_sdiff.mp (mem_filter.mp ha).1).1⟩, hQI ▸ hm, rfl⟩)⟩,
              by dsimp only [Rrel]; rw [hEq]; exact (mem_filter.mp ha).2⟩, rfl⟩)
      omega
    have hE_all : ∀ j : Fin 6, 0 < j.val → j ∈ apE Rrel Q := fun j hj => by
      have hE5 : (apE Rrel Q).card = 5 := by
        have := apE_card_add_ext Rrel Q; have := hdeg_S6 (Q.x ⟨5, by decide⟩) hQ5_nes
        have hsub : apE Rrel Q ⊆ (univ : Finset (Fin 6)).erase ⟨0, by decide⟩ := fun i hi =>
          mem_erase.mpr ⟨fun h => by have := (mem_filter.mp hi).2.1; rw [h] at this; exact Nat.lt_irrefl 0 this, mem_univ i⟩
        have hle5 := card_le_card hsub; rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at hle5; omega
      have hsub : apE Rrel Q ⊆ (univ : Finset (Fin 6)).erase ⟨0, by decide⟩ := fun i hi =>
        mem_erase.mpr ⟨fun h => by have := (mem_filter.mp hi).2.1; rw [h] at this; exact Nat.lt_irrefl 0 this, mem_univ i⟩
      have hEq := Finset.eq_of_subset_of_card_le hsub (by rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]; omega)
      rw [hEq]; exact mem_erase.mpr ⟨fun h => by rw [h] at hj; exact Nat.lt_irrefl 0 hj, mem_univ j⟩
    have hQ0_ext0' : apExt Rrel Q (Q.x ⟨0, by decide⟩) = ∅ := card_eq_zero.mp (by
      rw [hQ0]; unfold apExt; rw [hQI, ← hP0I]; exact hP0_ext0)
    refine hfinish_disj fun i j hij => ?_
    by_cases hi0 : i.val = 0
    · have : i = ⟨0, by decide⟩ := Fin.ext hi0; rw [this, hQ0_ext0']; exact disjoint_empty_left _
    · by_cases hj0 : j.val = 0
      · have : j = ⟨0, by decide⟩ := Fin.ext hj0; rw [this, hQ0_ext0']; exact disjoint_empty_right _
      · exact hpair (hE_all i (by omega)) (hE_all j (by omega)) hij
  · exfalso
    have hQ5_deg : (apE Rrel Q).card ≤ 3 := by
      calc (apE Rrel Q).card = ∑ _j ∈ apE Rrel Q, 1 := by simp
        _ ≤ ∑ j ∈ apE Rrel Q, (apExt Rrel Q (Q.x j)).card := Finset.sum_le_sum hge_b'
        _ ≤ 3 := hsum3
    have hQ5_is_s : (Q.x ⟨5, by decide⟩).1 = s := by
      by_contra hne
      have := apE_card_add_ext Rrel Q; have := hdeg_S6 (Q.x ⟨5, by decide⟩) hne; omega
    have hE3 : (apE Rrel Q).card = 3 := by
      have := apE_card_add_ext Rrel Q
      have h4 : (univ.filter (Rrel (Q.x ⟨5, by decide⟩))).card = 4 := by
        have hEq : Q.x ⟨5, by decide⟩ = ⟨s, mem_insert_self _ _⟩ := Subtype.ext hQ5_is_s
        rw [hEq]; exact hdeg_s
      omega
    have h5E : (5 : Fin 6) ∈ apE Rrel Q :=
      mem_filter.mpr ⟨mem_univ _, by decide, Q.hR ⟨4, by decide⟩⟩
    obtain ⟨j1, hj1e⟩ := Finset.card_pos.mp (by rw [card_erase_of_mem h5E, hE3]; omega : 0 < ((apE Rrel Q).erase (5 : Fin 6)).card)
    have hj1ne5 : j1 ≠ (5 : Fin 6) := (mem_erase.mp hj1e).1
    have hj1E : j1 ∈ apE Rrel Q := (mem_erase.mp hj1e).2
    have hj1_ext1 : (apExt Rrel Q (Q.x j1)).card = 1 := by
      have h1 := hge_b' j1 hj1E
      rw [← Finset.add_sum_erase _ _ hj1E] at hsum3
      have h2 : 2 ≤ ∑ j ∈ (apE Rrel Q).erase j1, (apExt Rrel Q (Q.x j)).card :=
        (by rw [Finset.sum_const, card_erase_of_mem hj1E, hE3]; rfl : 2 = ∑ _j ∈ (apE Rrel Q).erase j1, 1).trans_le
          (Finset.sum_le_sum fun j hj => hge_b' j (erase_subset _ _ hj))
      omega
    obtain ⟨hj1Pos, hRs⟩ := (mem_filter.mp hj1E).2
    let Q' := apRevSuffix Q j1 hj1Pos hRs
    have hQ'0 : Q'.x ⟨0, by decide⟩ = P0.x ⟨0, by decide⟩ := by
      rw [← hQ0]; dsimp only [Q', apRevSuffix, apRev, apRevPrefix]; rw [dite_eq_right (by omega)]
    have hQ'5 : Q'.x ⟨5, by decide⟩ = Q.x j1 := by
      dsimp only [Q', apRevSuffix, apRev, apRevPrefix]
      rw [dite_eq_left (by omega)]; exact congrArg Q.x (Fin.ext (by dsimp only; have := j1.isLt; omega))
    have hQ'I : apI Q' = univ.image cy := by rw [apI_revSuffix, hQI]
    obtain ⟨_, hge1', _, hsum3'⟩ := hprops Q' hQ'0 hQ'I
    have hQ'5_ext1 : (apExt Rrel Q' (Q'.x ⟨5, by decide⟩)).card = 1 := by
      rw [hQ'5]; unfold apExt; rw [apI_revSuffix]; exact hj1_ext1
    have hQ'5_nes : (Q'.x ⟨5, by decide⟩).1 ≠ s := fun h => hj1ne5 (Q.hx (Subtype.ext (by rw [← hQ'5, h, ← hQ5_is_s]; rfl)))
    have hE4' : 4 ≤ (apE Rrel Q').card := by
      have := apE_card_add_ext Rrel Q'; have := hdeg_S6 (Q'.x ⟨5, by decide⟩) hQ'5_nes; omega
    have hsum_ge4 : 4 ≤ ∑ j ∈ apE Rrel Q', (apExt Rrel Q' (Q'.x j)).card :=
      hE4'.trans ((by simp : (apE Rrel Q').card = ∑ _j ∈ apE Rrel Q', 1).trans_le (Finset.sum_le_sum hge1'))
    omega
  · exfalso
    have hdeg4 : 4 ≤ (univ.filter (Rrel (Q.x ⟨5, by decide⟩))).card := by
      by_cases hs5 : (Q.x ⟨5, by decide⟩).1 = s
      · have : Q.x ⟨5, by decide⟩ = ⟨s, mem_insert_self _ _⟩ := Subtype.ext hs5; rw [this, hdeg_s]
      · have := hdeg_S6 (Q.x ⟨5, by decide⟩) hs5; omega
    have hE2 : 2 ≤ (apE Rrel Q).card := by have := apE_card_add_ext Rrel Q; omega
    have h4 : 4 ≤ ∑ j ∈ apE Rrel Q, (apExt Rrel Q (Q.x j)).card :=
      (by omega : 4 ≤ 2 * (apE Rrel Q).card).trans
        ((by rw [Finset.sum_const, smul_eq_mul, mul_comm] : 2 * (apE Rrel Q).card = ∑ _j ∈ apE Rrel Q, 2).trans_le
          (Finset.sum_le_sum hge_b'))
    omega
  · have h5E : (⟨5, by decide⟩ : Fin 6) ∈ apE Rrel Q :=
      mem_filter.mpr ⟨mem_univ _, by decide, Q.hR ⟨4, by decide⟩⟩
    have h5full : apExt Rrel Q (Q.x ⟨5, by decide⟩) = univ \ apI Q :=
      Finset.eq_of_subset_of_card_le (filter_subset _ _)
        (by rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_coe, ctx.hLabs, apI_card]; omega)
    have hlt5_empty : ∀ i : Fin 6, i.val < 5 → apExt Rrel Q (Q.x i) = ∅ := fun i hi => by
      have hdj := apDisjoint_ext Q hnoCloseQ (hD_all i hi) h5E hi
      rw [h5full] at hdj
      exact Finset.disjoint_iff_inter_eq_empty.mp hdj |> fun h =>
        (Finset.inter_eq_left.mpr (filter_subset _ _)).symm.trans h
    refine hfinish_disj fun i j hij => ?_
    by_cases hi5 : i.val < 5
    · rw [hlt5_empty i hi5]; exact disjoint_empty_left _
    · have hj5 : j.val < 5 := by
        have := i.isLt; have := j.isLt
        by_contra h; exact hij (Fin.ext (by omega))
      rw [hlt5_empty j hj5]; exact disjoint_empty_right _

/-- **Five-Strict-Row Exterior Disjointness (Paper §11.3 lines 3755-3761):**
    Given `5` strict red rows `S0` with a red `C_{10}` `(cx, cy)` on `S0 × P` (`P = Im(cy)`),
    for EVERY tie `s ∈ Rows \ S0` (`deg_R(s) = 4`), every exterior label `z ∈ Labs \ P`
    occurs in red at most ONCE on `insert s S0`. -/
private theorem five_strict_tie_ext_disjoint {V : Type*} [Fintype V] [DecidableEq V]
    {R B : SimpleGraph V} {Labs Rows K : Finset V}
    (ctx : AugCtx R B Labs Rows K)
    {S0 : Finset V} (hSRows : S0 ⊆ Rows) (hS5 : S0.card = 5)
    (hdeg5 : ∀ x ∈ S0, 5 ≤ (Labs.filter (R.Adj x)).card)
    (cx : Fin 5 → S0) (cy : Fin 5 → Labs)
    (hcx : Function.Injective cx) (hcy : Function.Injective cy)
    (hcyc : ∀ k : Fin 5, R.Adj (cx k).1 (cy k).1 ∧
      R.Adj (cx ⟨(k.val + 1) % 5, Nat.mod_lt _ (by decide)⟩).1 (cy k).1)
    {s : V} (hsRows : s ∈ Rows) (hsS0 : s ∉ S0) (hs4 : (Labs.filter (R.Adj s)).card = 4) :
    let P : Finset V := (univ.image cy).image Subtype.val
    ∀ z ∈ Labs \ P, ((insert s S0).filter (R.Adj z)).card ≤ 1 := by
  by_cases hMP : Labs.filter (R.Adj s) ⊆ (univ.image cy).image Subtype.val
  · exact five_strict_tie_ext_case1 ctx hSRows hS5 hdeg5 cx cy hcx hcy hcyc hsRows hsS0 hs4 hMP
  · exact five_strict_tie_ext_case2 ctx hSRows hS5 hdeg5 cx cy hcx hcy hcyc hsRows hsS0 hs4 hMP

/-- Four-gap prohibition for two ties sharing an exterior red contact (Paper §11.3 lines 3763 & 3765). -/
private lemma two_ties_shared_Q_same_P_rep {V : Type*} [Fintype V] [DecidableEq V]
    {R B : SimpleGraph V} {Labs Rows K : Finset V}
    (ctx : AugCtx R B Labs Rows K)
    {S0 P : Finset V} (hSRows : S0 ⊆ Rows) (hPLabs : P ⊆ Labs)
    (hS5 : S0.card = 5) (hP5 : P.card = 5)
    (hmiss3 : ((S0 ×ˢ P).filter fun p => ¬ R.Adj p.1 p.2).card ≤ 3)
    {s1 s2 : V} (hs1 : s1 ∈ Rows) (hs2 : s2 ∈ Rows) (hs1S0 : s1 ∉ S0) (hs2S0 : s2 ∉ S0) (hs12 : s1 ≠ s2)
    {z : V} (hzLP : z ∈ Labs \ P) (hRz1 : R.Adj s1 z) (hRz2 : R.Adj s2 z)
    {p1 p2 : V} (hp1 : p1 ∈ P) (hp2 : p2 ∈ P) (hp12 : p1 ≠ p2)
    (hRp1 : R.Adj s1 p1) (hRp2 : R.Adj s2 p2) : False := by
  obtain ⟨xs, ys, hxs, hys, hy0, hy4, hadj⟩ := cert_aug_four_gaps_path8 hS5 hP5 hmiss3 hp1 hp2 hp12
  have hdisj_LR : ∀ a ∈ Labs, ∀ r ∈ Rows, a ≠ r := fun a ha r hr h => Finset.disjoint_left.mp ctx.hdisj ha (h ▸ hr)
  have hne_RL : ∀ r ∈ Rows, ∀ a ∈ Labs, r ≠ a := fun r hr a ha => (hdisj_LR a ha r hr).symm
  have hx_inj : ∀ i j : Fin 4, i ≠ j → (xs i).1 ≠ (xs j).1 := fun i j hij h => hij (hxs (Subtype.ext h))
  have hy_inj : ∀ i j : Fin 5, i ≠ j → (ys i).1 ≠ (ys j).1 := fun i j hij h => hij (hys (Subtype.ext h))
  have hzL : z ∈ Labs := (mem_sdiff.mp hzLP).1
  have hzP : z ∉ P := (mem_sdiff.mp hzLP).2
  have hy0_eq : (ys 0).1 = p1 := congrArg Subtype.val hy0
  have hy4_eq : (ys 4).1 = p2 := congrArg Subtype.val hy4
  apply ctx.hnoR
  refine cycle12_of_12 s1 (ys 0).1 (xs 0).1 (ys 1).1 (xs 1).1 (ys 2).1 (xs 2).1 (ys 3).1 (xs 3).1 (ys 4).1 s2 z ?_
    (hy0_eq.symm ▸ hRp1) (hadj 0).1.symm (hadj 0).2 (hadj 1).1.symm (hadj 1).2
    (hadj 2).1.symm (hadj 2).2 (hadj 3).1.symm (hadj 3).2 (hy4_eq.symm ▸ hRp2.symm) hRz2 hRz1.symm
  have hns1 : ∀ i : Fin 4, s1 ≠ (xs i).1 := fun i h => hs1S0 (h ▸ (xs i).2)
  have hns2 : ∀ i : Fin 4, s2 ≠ (xs i).1 := fun i h => hs2S0 (h ▸ (xs i).2)
  have hnzP : ∀ i : Fin 5, (ys i).1 ≠ z := fun i h => hzP (h ▸ (ys i).2)
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
  refine ⟨⟨hne_RL s1 hs1 _ (hPLabs (ys 0).2), hns1 0, hne_RL s1 hs1 _ (hPLabs (ys 1).2), hns1 1,
    hne_RL s1 hs1 _ (hPLabs (ys 2).2), hns1 2, hne_RL s1 hs1 _ (hPLabs (ys 3).2), hns1 3,
    hne_RL s1 hs1 _ (hPLabs (ys 4).2), hs12, hne_RL s1 hs1 z hzL⟩,
    ⟨hdisj_LR _ (hPLabs (ys 0).2) _ (hSRows (xs 0).2), hy_inj 0 1 (by decide),
    hdisj_LR _ (hPLabs (ys 0).2) _ (hSRows (xs 1).2), hy_inj 0 2 (by decide),
    hdisj_LR _ (hPLabs (ys 0).2) _ (hSRows (xs 2).2), hy_inj 0 3 (by decide),
    hdisj_LR _ (hPLabs (ys 0).2) _ (hSRows (xs 3).2), hy_inj 0 4 (by decide),
    hdisj_LR _ (hPLabs (ys 0).2) s2 hs2, hnzP 0⟩,
    ⟨hne_RL _ (hSRows (xs 0).2) _ (hPLabs (ys 1).2), hx_inj 0 1 (by decide),
    hne_RL _ (hSRows (xs 0).2) _ (hPLabs (ys 2).2), hx_inj 0 2 (by decide),
    hne_RL _ (hSRows (xs 0).2) _ (hPLabs (ys 3).2), hx_inj 0 3 (by decide),
    hne_RL _ (hSRows (xs 0).2) _ (hPLabs (ys 4).2), (hns2 0).symm, hne_RL _ (hSRows (xs 0).2) z hzL⟩,
    ⟨hdisj_LR _ (hPLabs (ys 1).2) _ (hSRows (xs 1).2), hy_inj 1 2 (by decide),
    hdisj_LR _ (hPLabs (ys 1).2) _ (hSRows (xs 2).2), hy_inj 1 3 (by decide),
    hdisj_LR _ (hPLabs (ys 1).2) _ (hSRows (xs 3).2), hy_inj 1 4 (by decide),
    hdisj_LR _ (hPLabs (ys 1).2) s2 hs2, hnzP 1⟩,
    ⟨hne_RL _ (hSRows (xs 1).2) _ (hPLabs (ys 2).2), hx_inj 1 2 (by decide),
    hne_RL _ (hSRows (xs 1).2) _ (hPLabs (ys 3).2), hx_inj 1 3 (by decide),
    hne_RL _ (hSRows (xs 1).2) _ (hPLabs (ys 4).2), (hns2 1).symm, hne_RL _ (hSRows (xs 1).2) z hzL⟩,
    ⟨hdisj_LR _ (hPLabs (ys 2).2) _ (hSRows (xs 2).2), hy_inj 2 3 (by decide),
    hdisj_LR _ (hPLabs (ys 2).2) _ (hSRows (xs 3).2), hy_inj 2 4 (by decide),
    hdisj_LR _ (hPLabs (ys 2).2) s2 hs2, hnzP 2⟩,
    ⟨hne_RL _ (hSRows (xs 2).2) _ (hPLabs (ys 3).2), hx_inj 2 3 (by decide),
    hne_RL _ (hSRows (xs 2).2) _ (hPLabs (ys 4).2), (hns2 2).symm, hne_RL _ (hSRows (xs 2).2) z hzL⟩,
    ⟨hdisj_LR _ (hPLabs (ys 3).2) _ (hSRows (xs 3).2), hy_inj 3 4 (by decide),
    hdisj_LR _ (hPLabs (ys 3).2) s2 hs2, hnzP 3⟩,
    ⟨hne_RL _ (hSRows (xs 3).2) _ (hPLabs (ys 4).2), (hns2 3).symm, hne_RL _ (hSRows (xs 3).2) z hzL⟩,
    ⟨hdisj_LR _ (hPLabs (ys 4).2) s2 hs2, hnzP 4⟩,
    ⟨hne_RL s2 hs2 z hzL, by simp⟩⟩

/-- Swap-induction helper for §11.3 line 3763: if `M` (`|M| >= 6`) has row degrees `>= 4` on `P` (`|P| = 5`)
    and every label of `P` sees `>= 3` rows of `M`, then `M` contains a `6`-row five-label system. -/
private lemma exists_five_label_of_pool {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {M P : Finset V} (hM6 : 6 ≤ M.card) (hP5 : P.card = 5)
    (hrow : ∀ x ∈ M, 4 ≤ (P.filter (G.Adj x)).card)
    (hcol : ∀ y ∈ P, 3 ≤ (M.filter fun x => G.Adj x y).card) :
    ∃ S6 ⊆ M, IsFiveLabelSystem S6 P G.Adj := by
  suffices ∀ defic : ℕ, ∀ A ⊆ M, A.card = 6 →
      ∑ y ∈ P, (3 - (A.filter fun x => G.Adj x y).card) ≤ defic →
      ∃ S6 ⊆ M, IsFiveLabelSystem S6 P G.Adj by
    obtain ⟨A0, hA0M, hA0c⟩ := exists_subset_card_eq hM6
    exact this _ A0 hA0M hA0c (le_refl _)
  intro defic
  induction defic with
  | zero =>
    intro A hAM hA6 h0
    refine ⟨A, hAM, hA6, hP5, fun x hx => hrow x (hAM hx), fun y hy => ?_⟩
    have hle := (Finset.single_le_sum (f := fun z => 3 - (A.filter fun x => G.Adj x z).card)
      (fun _ _ => Nat.zero_le _) hy).trans h0
    omega
  | succ d ih =>
    intro A hAM hA6 hle
    by_cases hall3 : ∀ y ∈ P, 3 ≤ (A.filter fun x => G.Adj x y).card
    · exact ⟨A, hAM, hA6, hP5, fun x hx => hrow x (hAM hx), hall3⟩
    · push Not at hall3
      obtain ⟨y0, hy0P, hy0lt⟩ := hall3
      -- `y0` misses `>= 4` rows of `A`, so every OTHER label `y ∈ P.erase y0` misses `<= 2`, i.e., sees `>= 4` rows of `A`!
      have hoth4 : ∀ y ∈ P.erase y0, 4 ≤ (A.filter fun x => G.Adj x y).card := fun y hy => by
        have hdj : Disjoint (A.filter fun x => ¬ G.Adj x y0) (A.filter fun x => ¬ G.Adj x y) :=
          Finset.disjoint_left.mpr fun x h1 h2 => by
            have h2m : 1 < (P.filter fun a => ¬ G.Adj x a).card := Finset.one_lt_card.mpr
              ⟨y0, mem_filter.mpr ⟨hy0P, (mem_filter.mp h1).2⟩,
               y, mem_filter.mpr ⟨(mem_erase.mp hy).2, (mem_filter.mp h2).2⟩, (mem_erase.mp hy).1.symm⟩
            have := card_filter_add_neg' P (G.Adj x); have := hrow x (hAM (mem_filter.mp h1).1); omega
        have h1m : 4 ≤ (A.filter fun x => ¬ G.Adj x y0).card := by
          have := card_filter_add_neg' A (fun x => G.Adj x y0); omega
        have hun := (card_union_of_disjoint hdj).symm.le.trans
          (card_le_card (union_subset (filter_subset _ _) (filter_subset _ _)))
        have h2t := card_filter_add_neg' A (fun x => G.Adj x y); omega
      -- Swap out `x_out ∈ A` missing `y0` for `x_in ∈ M \ A` seeing `y0`!
      have hex_out : 0 < (A.filter fun x => ¬ G.Adj x y0).card := by
        have := card_filter_add_neg' A (fun x => G.Adj x y0); omega
      obtain ⟨x_out, hx_out_f⟩ := Finset.card_pos.mp hex_out
      have hx_out_A := (mem_filter.mp hx_out_f).1; have hx_out_nr := (mem_filter.mp hx_out_f).2
      have hex_in : 0 < ((M \ A).filter fun x => G.Adj x y0).card := by
        have hsub : M.filter (fun x => G.Adj x y0) ⊆ (A.filter fun x => G.Adj x y0) ∪ ((M \ A).filter fun x => G.Adj x y0) :=
          fun x hx => by
            by_cases hxA : x ∈ A
            · exact mem_union_left _ (mem_filter.mpr ⟨hxA, (mem_filter.mp hx).2⟩)
            · exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_filter.mp hx).1, hxA⟩, (mem_filter.mp hx).2⟩)
        have hc := (hcol y0 hy0P).trans ((card_le_card hsub).trans (card_union_le _ _)); omega
      obtain ⟨x_in, hx_in_f⟩ := Finset.card_pos.mp hex_in
      have hx_in_M := (mem_sdiff.mp (mem_filter.mp hx_in_f).1).1
      have hx_in_nA := (mem_sdiff.mp (mem_filter.mp hx_in_f).1).2
      have hx_in_r := (mem_filter.mp hx_in_f).2
      let A' := insert x_in (A.erase x_out)
      have hA'M : A' ⊆ M := insert_subset hx_in_M ((erase_subset _ _).trans hAM)
      have hA'6 : A'.card = 6 := by
        rw [card_insert_of_notMem (fun hm => hx_in_nA (erase_subset _ _ hm)), card_erase_of_mem hx_out_A, hA6]
      have hy0_inc : (A'.filter fun x => G.Adj x y0).card = (A.filter fun x => G.Adj x y0).card + 1 := by
        have hEq : A'.filter (fun x => G.Adj x y0) = insert x_in (A.filter fun x => G.Adj x y0) := by
          ext x; simp only [A', mem_filter, mem_insert, mem_erase]
          constructor
          · rintro ⟨rfl | ⟨_, hxA⟩, hr⟩; exact Or.inl rfl; exact Or.inr ⟨hxA, hr⟩
          · rintro (rfl | ⟨hxA, hr⟩)
            · exact ⟨Or.inl rfl, hx_in_r⟩
            · exact ⟨Or.inr ⟨fun h => hx_out_nr (h ▸ hr), hxA⟩, hr⟩
        rw [hEq, card_insert_of_notMem (fun hm => hx_in_nA (mem_filter.mp hm).1)]
      have hoth3 : ∀ y ∈ P.erase y0, 3 ≤ (A'.filter fun x => G.Adj x y).card := fun y hy => by
        have hsub : (A.filter fun x => G.Adj x y).erase x_out ⊆ A'.filter fun x => G.Adj x y := fun x hx =>
          mem_filter.mpr ⟨mem_insert_of_mem (mem_erase.mpr ⟨(mem_erase.mp hx).1, (mem_filter.mp (mem_erase.mp hx).2).1⟩),
            (mem_filter.mp (mem_erase.mp hx).2).2⟩
        have h1 := Finset.pred_card_le_card_erase (s := A.filter fun x => G.Adj x y) (a := x_out)
        have h2 := card_le_card hsub; have := hoth4 y hy; omega
      have hdef_lt : ∑ y ∈ P, (3 - (A'.filter fun x => G.Adj x y).card) ≤ d := by
        rw [← Finset.add_sum_erase _ _ hy0P] at hle ⊢
        have hz_oth : ∑ y ∈ P.erase y0, (3 - (A'.filter fun x => G.Adj x y).card) = 0 :=
          Finset.sum_eq_zero fun y hy => by have := hoth3 y hy; omega
        rw [hz_oth, hy0_inc]; omega
      exact ih A' hA'M hA'6 hdef_lt

/-- Positive-`k` branch of `five_strict_classification` (Paper §11.3 line 3763), extracted to keep elaboration fast. -/
private lemma five_strict_classification_k_pos {V : Type*} [Fintype V] [DecidableEq V]
    {R B : SimpleGraph V} {Labs Rows K : Finset V}
    (ctx : AugCtx R B Labs Rows K)
    {S0 Ties P Q Qused : Finset V}
    (hSRows : S0 ⊆ Rows) (h5 : S0.card = 5)
    (hdeg5 : ∀ x ∈ S0, 5 ≤ (Labs.filter (R.Adj x)).card)
    (hTiesDef : Ties = Rows.filter fun r => (Labs.filter (R.Adj r)).card = 4)
    (hTies5 : 5 ≤ Ties.card)
    (hdisj_S0T : Disjoint S0 Ties)
    (hPLabs : P ⊆ Labs) (hP5 : P.card = 5)
    (hQDef : Q = Labs \ P) (hQ3 : Q.card = 3)
    (hTie_ext : ∀ s ∈ Ties, ∀ z ∈ Q, ((insert s S0).filter (R.Adj z)).card ≤ 1)
    (hQusedDef : Qused = Q.filter fun z => (S0.filter (R.Adj z)).card = 1)
    (hQused_sum : ∑ x ∈ S0, (Q.filter (R.Adj x)).card = Qused.card)
    (hS0_miss_le : ((S0 ×ˢ P).filter fun p => ¬ R.Adj p.1 p.2).card ≤ Qused.card)
    (hQused_le3 : Qused.card ≤ 3) (hS0_miss3 : ((S0 ×ˢ P).filter fun p => ¬ R.Adj p.1 p.2).card ≤ 3)
    (hk1 : 1 ≤ Qused.card) :
    ∃ p ∈ P,
      (∀ x ∈ S0 ∪ Ties, ∀ y ∈ P.erase p, R.Adj x y) ∧
      (∀ s ∈ Ties, Labs.filter (R.Adj s) = P.erase p) ∧
      (∀ q ∈ Labs \ P, (S0.filter (R.Adj q)).card = 1) ∧
      (S0.filter (R.Adj p)).card = 2 ∧
      (∀ x ∈ S0, ((Labs \ P.erase p).filter (B.Adj x)).card = 3) := by
  have hTies_mem : ∀ s ∈ Ties, s ∈ Rows ∧ (Labs.filter (R.Adj s)).card = 4 := fun s hs => by
    rw [hTiesDef] at hs; exact mem_filter.mp hs
  have hTiesRows : Ties ⊆ Rows := fun s hs => (hTies_mem s hs).1
  set Qfree := Q \ Qused
  have hQused_sub : Qused ⊆ Q := by rw [hQusedDef]; exact filter_subset _ _
  have hQf_card : Qfree.card = 3 - Qused.card := by
    rw [card_sdiff_of_subset hQused_sub, hQ3]
  have hTie_miss_Qused : ∀ s ∈ Ties, ∀ z ∈ Qused, ¬ R.Adj s z := fun s hs z hz hRsz => by
    rw [hQusedDef] at hz
    have hzQ := (mem_filter.mp hz).1
    obtain ⟨x, hxf⟩ := Finset.card_pos.mp (by rw [(mem_filter.mp hz).2]; omega : 0 < (S0.filter (R.Adj z)).card)
    have h2 : 1 < ((insert s S0).filter (R.Adj z)).card := Finset.one_lt_card.mpr
      ⟨s, mem_filter.mpr ⟨mem_insert_self s S0, hRsz.symm⟩,
       x, mem_filter.mpr ⟨mem_insert_of_mem (mem_filter.mp hxf).1, (mem_filter.mp hxf).2⟩,
       fun h => Finset.disjoint_left.mp hdisj_S0T (h ▸ (mem_filter.mp hxf).1) hs⟩
    have := hTie_ext s hs z hzQ; omega
  have hTie_split : ∀ s ∈ Ties, (P.filter (R.Adj s)).card + (Q.filter (R.Adj s)).card = 4 := fun s hs => by
    rw [hQDef, ← card_union_of_disjoint (Finset.disjoint_left.mpr fun a h1 h2 =>
      (mem_sdiff.mp (mem_filter.mp h2).1).2 (mem_filter.mp h1).1), ← filter_union, union_sdiff_of_subset hPLabs,
      (hTies_mem s hs).2]
  have hTie_P2 : ∀ s ∈ Ties, 2 ≤ (P.filter (R.Adj s)).card := fun s hs => by
    have hQsub : Q.filter (R.Adj s) ⊆ Qfree := fun z hz =>
      mem_sdiff.mpr ⟨(mem_filter.mp hz).1, fun hm => hTie_miss_Qused s hs z hm (mem_filter.mp hz).2⟩
    have hQle : (Q.filter (R.Adj s)).card ≤ 3 - Qused.card := (card_le_card hQsub).trans (le_of_eq hQf_card)
    have := hTie_split s hs; omega
  have hQfree_tie1 : ∀ z ∈ Qfree, (Ties.filter (R.Adj z)).card ≤ 1 := fun z hz => by
    by_contra hgt
    obtain ⟨s1, hs1f, s2, hs2f, hs12⟩ := Finset.one_lt_card.mp (by omega : 1 < (Ties.filter (R.Adj z)).card)
    have hs1 := (mem_filter.mp hs1f).1; have hs2 := (mem_filter.mp hs2f).1
    obtain ⟨p1, hp1f⟩ := Finset.card_pos.mp (by have := hTie_P2 s1 hs1; omega : 0 < (P.filter (R.Adj s1)).card)
    have hp2_pos : 0 < ((P.filter (R.Adj s2)).erase p1).card := by
      have := Finset.pred_card_le_card_erase (s := P.filter (R.Adj s2)) (a := p1)
      have := hTie_P2 s2 hs2; omega
    obtain ⟨p2, hp2e⟩ := Finset.card_pos.mp hp2_pos
    exact two_ties_shared_Q_same_P_rep ctx hSRows hPLabs h5 hP5 hS0_miss3
      (hTies_mem s1 hs1).1 (hTies_mem s2 hs2).1
      (fun hm => Finset.disjoint_left.mp hdisj_S0T hm hs1)
      (fun hm => Finset.disjoint_left.mp hdisj_S0T hm hs2) hs12
      (hQDef ▸ (mem_sdiff.mp hz).1) (mem_filter.mp hs1f).2.symm (mem_filter.mp hs2f).2.symm
      (mem_filter.mp hp1f).1 (mem_filter.mp (mem_erase.mp hp2e).2).1 (mem_erase.mp hp2e).1.symm
      (mem_filter.mp hp1f).2 (mem_filter.mp (mem_erase.mp hp2e).2).2
  set Ties4 := Ties.filter fun s => (P.filter (R.Adj s)).card = 4
  have hTies4_ge3 : 3 ≤ Ties4.card := by
    have hbad_le : (Ties.filter fun s => (P.filter (R.Adj s)).card ≠ 4).card ≤ Qfree.card := by
      have hsub : (Ties.filter fun s => (P.filter (R.Adj s)).card ≠ 4) ⊆ Qfree.biUnion fun z => Ties.filter (R.Adj z) := by
        intro s hs
        have hsT := (mem_filter.mp hs).1; have hne4 := (mem_filter.mp hs).2
        have hsp := hTie_split s hsT
        obtain ⟨z, hzf⟩ := Finset.card_pos.mp (by omega : 0 < (Q.filter (R.Adj s)).card)
        have hzQ := (mem_filter.mp hzf).1; have hRsz := (mem_filter.mp hzf).2
        have hzQf : z ∈ Qfree := mem_sdiff.mpr ⟨hzQ, fun hm => hTie_miss_Qused s hsT z hm hRsz⟩
        exact mem_biUnion.mpr ⟨z, hzQf, mem_filter.mpr ⟨hsT, hRsz.symm⟩⟩
      exact (card_le_card hsub).trans (card_biUnion_le.trans ((Finset.sum_le_sum hQfree_tie1).trans
        (by rw [Finset.sum_const, smul_eq_mul, mul_one])))
    have htot := card_filter_add_neg' Ties (fun s => (P.filter (R.Adj s)).card = 4)
    change Ties4.card + (Ties.filter fun s => (P.filter (R.Adj s)).card ≠ 4).card = Ties.card at htot
    omega
  -- Step A: `m = ((S0 ×ˢ P).filter ¬R).card = 3`, so `Qused = Q` and all ties see `4` of `P`!
  have hm3 : ((S0 ×ˢ P).filter fun p => ¬ R.Adj p.1 p.2).card = 3 := by
    by_contra hne3
    have hm2 : ((S0 ×ˢ P).filter fun p => ¬ R.Adj p.1 p.2).card ≤ 2 := by omega
    obtain ⟨s0, hs0f⟩ := Finset.card_pos.mp (by omega : 0 < Ties4.card)
    have hs0T := (mem_filter.mp hs0f).1; have hs0_4 := (mem_filter.mp hs0f).2
    have hs0S0 : s0 ∉ S0 := fun hm => Finset.disjoint_left.mp hdisj_S0T hm hs0T
    have hmiss_s0 : (P.filter fun y => ¬ R.Adj s0 y).card = 1 := by
      have := card_filter_add_neg' P (R.Adj s0); omega
    have hmiss3' : (((insert s0 S0) ×ˢ P).filter fun p => ¬ R.Adj p.1 p.2).card ≤ 3 := by
      rw [Finset.card_filter, Finset.sum_product, Finset.sum_insert hs0S0]
      dsimp only
      have h1 : ∑ y ∈ P, (if ¬ R.Adj s0 y then (1 : ℕ) else 0) = (P.filter fun y => ¬ R.Adj s0 y).card :=
        (Finset.card_filter _ _).symm
      have h2 : ∑ x ∈ S0, ∑ y ∈ P, (if ¬ R.Adj x y then (1 : ℕ) else 0) = ((S0 ×ˢ P).filter fun p => ¬ R.Adj p.1 p.2).card := by
        rw [Finset.card_filter, Finset.sum_product]
      omega
    refine aug_three_omissions_impossible ctx (insert_subset (hTies_mem s0 hs0T).1 hSRows) hPLabs
      (by rw [card_insert_of_notMem hs0S0, h5]) hP5 hmiss3' fun x hx hmx3 => ?_
    exfalso
    rcases mem_insert.mp hx with rfl | hxS0
    · omega
    · have hle2 : (P.filter fun y => ¬ R.Adj x y).card ≤ 2 :=
        (card_le_of_inj' (s := P.filter fun y => ¬ R.Adj x y) (fun y => (x, y))
          (fun y hy => mem_filter.mpr ⟨mem_product.mpr ⟨hxS0, (mem_filter.mp hy).1⟩, (mem_filter.mp hy).2⟩)
          (fun _ _ _ _ h => (Prod.mk.inj h).2)).trans hm2
      omega
  have hk3 : Qused.card = 3 := by omega
  have hQused_eq : Qused = Q := Finset.eq_of_subset_of_card_le hQused_sub (by omega)
  have hQ_all1 : ∀ q ∈ Labs \ P, (S0.filter (R.Adj q)).card = 1 := fun q hq => by
    have hq' : q ∈ Qused := hQused_eq.symm ▸ (hQDef.symm ▸ hq)
    rw [hQusedDef] at hq'; exact (mem_filter.mp hq').2
  have hTies_all4 : ∀ s ∈ Ties, (P.filter (R.Adj s)).card = 4 := fun s hs => by
    have hQ0 : Q.filter (R.Adj s) = ∅ := filter_eq_empty_iff.mpr fun q hq =>
      hTie_miss_Qused s hs q (hQused_eq.symm ▸ hq)
    have hsplit := hTie_split s hs
    rw [hQ0, card_empty] at hsplit; omega
  -- Step B: every `x ∈ S0` misses `<= 1` label of `P`!
  have hS0_miss1 : ∀ x ∈ S0, (P.filter fun y => ¬ R.Adj x y).card ≤ 1 := fun x hx => by
    by_contra hge2
    obtain ⟨s1, hs1T, s2, hs2T, hs12⟩ := Finset.one_lt_card.mp (by omega : 1 < Ties.card)
    have hs1S0 : s1 ∉ S0 := fun hm => Finset.disjoint_left.mp hdisj_S0T hm hs1T
    have hs2S0 : s2 ∉ S0 := fun hm => Finset.disjoint_left.mp hdisj_S0T hm hs2T
    let S6 := insert s1 (insert s2 (S0.erase x))
    have hs1_not : s1 ∉ insert s2 (S0.erase x) := fun hm => by
      rcases mem_insert.mp hm with rfl | h'; exact hs12 rfl; exact hs1S0 (erase_subset _ _ h')
    have hs2_not : s2 ∉ S0.erase x := fun hm => hs2S0 (erase_subset _ _ hm)
    have hS6c : S6.card = 6 := by
      rw [card_insert_of_notMem hs1_not, card_insert_of_notMem hs2_not, card_erase_of_mem hx, h5]
    have hms1 : (P.filter fun y => ¬ R.Adj s1 y).card = 1 := by
      have := card_filter_add_neg' P (R.Adj s1); have := hTies_all4 s1 hs1T; omega
    have hms2 : (P.filter fun y => ¬ R.Adj s2 y).card = 1 := by
      have := card_filter_add_neg' P (R.Adj s2); have := hTies_all4 s2 hs2T; omega
    have hsum_er : ∑ w ∈ S0.erase x, (P.filter fun y => ¬ R.Adj w y).card ≤ 1 := by
      have hsum_all : ∑ w ∈ S0, (P.filter fun y => ¬ R.Adj w y).card = 3 := by
        rw [← hm3, Finset.card_filter, Finset.sum_product]
        exact Finset.sum_congr rfl fun w _ => by rw [Finset.card_filter]
      rw [← Finset.add_sum_erase _ _ hx] at hsum_all; omega
    have hS6_miss3 : ((S6 ×ˢ P).filter fun p => ¬ R.Adj p.1 p.2).card ≤ 3 := by
      rw [Finset.card_filter, Finset.sum_product]
      have h1 : ∑ w ∈ S6, ∑ y ∈ P, (if ¬ R.Adj w y then (1 : ℕ) else 0) =
          ∑ w ∈ S6, (P.filter fun y => ¬ R.Adj w y).card :=
        Finset.sum_congr rfl fun w _ => by rw [Finset.card_filter]
      rw [h1, Finset.sum_insert hs1_not, Finset.sum_insert hs2_not]; omega
    refine aug_three_omissions_impossible ctx
      (insert_subset (hTies_mem s1 hs1T).1 (insert_subset (hTies_mem s2 hs2T).1 ((erase_subset _ _).trans hSRows)))
      hPLabs hS6c hP5 hS6_miss3 fun w hw hmw3 => ?_
    exfalso
    rcases mem_insert.mp hw with rfl | hw1
    · omega
    · rcases mem_insert.mp hw1 with rfl | hw2
      · omega
      · have := (Finset.single_le_sum (f := fun z => (P.filter fun y => ¬ R.Adj z y).card)
          (fun _ _ => Nat.zero_le _) hw2).trans hsum_er; omega
  -- Step C: find `p ∈ P` with `deg_M(p) <= 2` via `exists_five_label_of_pool`!
  set M := S0 ∪ Ties
  have hM6 : 6 ≤ M.card := by rw [card_union_of_disjoint hdisj_S0T, h5]; omega
  have hM_row4 : ∀ x ∈ M, 4 ≤ (P.filter (R.Adj x)).card := fun x hx => by
    rcases mem_union.mp hx with hxS0 | hxT
    · have := card_filter_add_neg' P (R.Adj x); have := hS0_miss1 x hxS0; omega
    · have := hTies_all4 x hxT; omega
  have hex_p : ∃ p ∈ P, (M.filter fun x => R.Adj x p).card ≤ 2 := by
    by_contra hall; push Not at hall
    obtain ⟨S6, hS6M, hsys⟩ := exists_five_label_of_pool hM6 hP5 hM_row4 (fun y hy => by have := hall y hy; omega)
    exact aug_five_label_impossible ctx (hS6M.trans (union_subset hSRows hTiesRows)) hPLabs hsys
  obtain ⟨p, hpP, hMp2⟩ := hex_p
  have hS0_p_ge2 : 2 ≤ (S0.filter (R.Adj p)).card := by
    have hm_p : (S0.filter fun x => ¬ R.Adj x p).card ≤ 3 :=
      (card_le_of_inj' (s := S0.filter fun x => ¬ R.Adj x p) (fun x => (x, p))
        (fun x hx => mem_filter.mpr ⟨mem_product.mpr ⟨(mem_filter.mp hx).1, hpP⟩, (mem_filter.mp hx).2⟩)
        (fun _ _ _ _ h => (Prod.mk.inj h).1)).trans hS0_miss3
    have htot := card_filter_add_neg' S0 (fun x => R.Adj x p)
    have hEq : S0.filter (R.Adj p) = S0.filter fun x => R.Adj x p := by ext x; simp only [mem_filter, R.adj_comm]
    rw [hEq]; omega
  have hS0_p_eq2 : (S0.filter (R.Adj p)).card = 2 := by
    have hle : (S0.filter (R.Adj p)).card ≤ (M.filter fun x => R.Adj x p).card := by
      have hEq : S0.filter (R.Adj p) = S0.filter fun x => R.Adj x p := by ext x; simp only [mem_filter, R.adj_comm]
      rw [hEq]; exact card_le_card (filter_subset_filter _ subset_union_left)
    omega
  have hS0_miss_p3 : (S0.filter fun x => ¬ R.Adj x p).card = 3 := by
    have htot := card_filter_add_neg' S0 (fun x => R.Adj x p)
    have hEq : S0.filter (R.Adj p) = S0.filter fun x => R.Adj x p := by ext x; simp only [mem_filter, R.adj_comm]
    rw [← hEq, hS0_p_eq2, h5] at htot; omega
  have hS0_T_full : ∀ x ∈ S0, ∀ y ∈ P.erase p, R.Adj x y := fun x hx y hy => by
    by_contra hnr
    have hsub : insert (x, y) ((S0.filter fun z => ¬ R.Adj z p).image fun z => (z, p)) ⊆
        (S0 ×ˢ P).filter fun q => ¬ R.Adj q.1 q.2 := insert_subset
      (mem_filter.mpr ⟨mem_product.mpr ⟨hx, erase_subset _ _ hy⟩, hnr⟩)
      (fun q hq => by obtain ⟨z, hz, rfl⟩ := mem_image.mp hq; exact mem_filter.mpr ⟨mem_product.mpr ⟨(mem_filter.mp hz).1, hpP⟩, (mem_filter.mp hz).2⟩)
    have hnot : (x, y) ∉ (S0.filter fun z => ¬ R.Adj z p).image fun z => (z, p) := fun hm => by
      obtain ⟨_, _, hEq⟩ := mem_image.mp hm; exact (mem_erase.mp hy).1 (Prod.mk.inj hEq).2.symm
    have hc := (card_insert_of_notMem hnot).symm.le.trans (card_le_card hsub)
    rw [card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1), hS0_miss_p3, hm3] at hc; omega
  have hTies_miss_p : ∀ s ∈ Ties, ¬ R.Adj s p := fun s hs hRsp => by
    have hsub : insert s (S0.filter fun x => R.Adj x p) ⊆ M.filter fun x => R.Adj x p := insert_subset
      (mem_filter.mpr ⟨mem_union_right _ hs, hRsp⟩) (filter_subset_filter _ subset_union_left)
    have hsnot : s ∉ S0.filter fun x => R.Adj x p := fun hm => Finset.disjoint_left.mp hdisj_S0T (mem_filter.mp hm).1 hs
    have hc := (card_insert_of_notMem hsnot).symm.le.trans (card_le_card hsub)
    have hEq : S0.filter (R.Adj p) = S0.filter fun x => R.Adj x p := by ext x; simp only [mem_filter, R.adj_comm]
    rw [← hEq, hS0_p_eq2] at hc; omega
  have hTies_eq : ∀ s ∈ Ties, Labs.filter (R.Adj s) = P.erase p := fun s hs => by
    have hsub : P.filter (R.Adj s) ⊆ P.erase p := fun y hy =>
      mem_erase.mpr ⟨fun h => hTies_miss_p s hs (h ▸ (mem_filter.mp hy).2), (mem_filter.mp hy).1⟩
    have hEqP : P.filter (R.Adj s) = P.erase p :=
      Finset.eq_of_subset_of_card_le hsub (by rw [card_erase_of_mem hpP, hP5, hTies_all4 s hs])
    have hsubL : P.filter (R.Adj s) ⊆ Labs.filter (R.Adj s) := filter_subset_filter _ hPLabs
    exact (Finset.eq_of_subset_of_card_le hsubL (by rw [(hTies_mem s hs).2, hTies_all4 s hs])).symm.trans hEqP
  have hS0_Vblue3 : ∀ x ∈ S0, ((Labs \ P.erase p).filter (B.Adj x)).card = 3 := by
    have hS0_eq : ∀ x ∈ S0, (Q.filter (R.Adj x)).card = (P.filter fun y => ¬ R.Adj x y).card := by
      have hle_each : ∀ x ∈ S0, (P.filter fun y => ¬ R.Adj x y).card ≤ (Q.filter (R.Adj x)).card := fun x hx => by
        have hsplit : (P.filter (R.Adj x)).card + (Q.filter (R.Adj x)).card = (Labs.filter (R.Adj x)).card := by
          rw [hQDef, ← card_union_of_disjoint (Finset.disjoint_left.mpr fun a h1 h2 =>
            (mem_sdiff.mp (mem_filter.mp h2).1).2 (mem_filter.mp h1).1), ← filter_union, union_sdiff_of_subset hPLabs]
        have hPtot := card_filter_add_neg' P (R.Adj x); have := hdeg5 x hx; omega
      have hsum_eq : ∑ x ∈ S0, (P.filter fun y => ¬ R.Adj x y).card = ∑ x ∈ S0, (Q.filter (R.Adj x)).card := by
        rw [hQused_sum, hk3, ← hm3, Finset.card_filter, Finset.sum_product]
        exact Finset.sum_congr rfl fun x _ => by rw [Finset.card_filter]
      intro x hx
      by_contra hne
      have hlt : (P.filter fun y => ¬ R.Adj x y).card < (Q.filter (R.Adj x)).card := by have := hle_each x hx; omega
      have hsum_lt : ∑ w ∈ S0, (P.filter fun y => ¬ R.Adj w y).card < ∑ w ∈ S0, (Q.filter (R.Adj w)).card :=
        Finset.sum_lt_sum hle_each ⟨x, hx, hlt⟩
      omega
    intro x hx
    have hV_eq : Labs \ P.erase p = insert p Q := by
      ext a; rw [hQDef]; simp only [mem_sdiff, mem_insert, mem_erase]
      constructor
      · rintro ⟨haL, hnot⟩
        by_cases hap : a = p
        · exact Or.inl hap
        · exact Or.inr ⟨haL, fun haP => hnot ⟨hap, haP⟩⟩
      · rintro (rfl | ⟨haL, haP⟩)
        · exact ⟨hPLabs hpP, fun h => h.1 rfl⟩
        · exact ⟨haL, fun h => haP h.2⟩
    have hpQ : p ∉ Q := fun hm => by rw [hQDef] at hm; exact (mem_sdiff.mp hm).2 hpP
    have hV4 : (Labs \ P.erase p).card = 4 := by
      rw [hV_eq, card_insert_of_notMem hpQ, hQ3]
    have htot := ctx.deg_R_add_B_labs (U := Labs \ P.erase p) sdiff_subset (hSRows hx)
    rw [hV4] at htot
    have hV_R1 : ((Labs \ P.erase p).filter (R.Adj x)).card = 1 := by
      rw [hV_eq, filter_insert]
      have hmiss_eq : (P.filter fun y => ¬ R.Adj x y).card = if R.Adj x p then 0 else 1 := by
        by_cases hRxp : R.Adj x p
        · rw [ite_eq_left hRxp, card_eq_zero, filter_eq_empty_iff]
          intro y hy; push Not
          by_cases hyp : y = p
          · exact hyp ▸ hRxp
          · exact hS0_T_full x hx y (mem_erase.mpr ⟨hyp, hy⟩)
        · rw [ite_eq_right hRxp]
          have hEq1 : P.filter (fun y => ¬ R.Adj x y) = {p} := by
            ext y; simp only [mem_filter, mem_singleton]
            constructor
            · rintro ⟨hyP, hnr⟩; by_contra hyp; exact hnr (hS0_T_full x hx y (mem_erase.mpr ⟨hyp, hyP⟩))
            · rintro rfl; exact ⟨hpP, hRxp⟩
          rw [hEq1, card_singleton]
      have hQx := hS0_eq x hx
      rw [hmiss_eq] at hQx
      split_ifs with hRxp
      · rw [card_insert_of_notMem (fun hm => hpQ (mem_filter.mp hm).1)]; rw [ite_eq_left hRxp] at hQx; omega
      · rw [ite_eq_right hRxp] at hQx; omega
    omega
  refine ⟨p, hpP, ?_, hTies_eq, hQ_all1, hS0_p_eq2, hS0_Vblue3⟩
  intro x hx y hy
  rcases mem_union.mp hx with hxS0 | hxT
  · exact hS0_T_full x hxS0 y hy
  · have hm : y ∈ Labs.filter (R.Adj x) := (hTies_eq x hxT).symm ▸ hy
    exact (mem_filter.mp hm).2

/-- **Five-Strict-Row Classification Theorem (Paper §11.3 lines 3753-3766):**
    Applies cleanly to EITHER color (used in both `(R, B)` and `(B, R)` during the finishing argument!). -/
private theorem five_strict_classification {V : Type*} [Fintype V] [DecidableEq V]
    {R B : SimpleGraph V} {Labs Rows K : Finset V}
    (ctx : AugCtx R B Labs Rows K)
    (h5 : (Rows.filter fun r => 5 ≤ (Labs.filter (R.Adj r)).card).card = 5) :
    let S0 := Rows.filter fun r => 5 ≤ (Labs.filter (R.Adj r)).card
    let Ties := Rows.filter fun r => (Labs.filter (R.Adj r)).card = 4
    (∃ P ⊆ Labs, P.card = 5 ∧ ∃ p ∈ P,
      (∀ x ∈ S0 ∪ Ties, ∀ y ∈ P.erase p, R.Adj x y) ∧
      (∀ s ∈ Ties, Labs.filter (R.Adj s) = P.erase p) ∧
      (∀ q ∈ Labs \ P, (S0.filter (R.Adj q)).card = 1) ∧
      (S0.filter (R.Adj p)).card = 2 ∧
      (∀ x ∈ S0, ((Labs \ P.erase p).filter (B.Adj x)).card = 3)) ∨
    (∃ P ⊆ Labs, P.card = 5 ∧ ∃ p ∈ P,
      (∀ x ∈ S0, ∀ y ∈ P, R.Adj x y) ∧
      (∀ x ∈ S0, ∀ q ∈ Labs \ P, B.Adj x q) ∧
      (∀ s ∈ Ties, Labs.filter (R.Adj s) = insert p (Labs \ P))) := by
  set S0 := Rows.filter fun r => 5 ≤ (Labs.filter (R.Adj r)).card
  set Ties := Rows.filter fun r => (Labs.filter (R.Adj r)).card = 4
  set Z := Rows.filter fun r => 5 ≤ (Labs.filter (B.Adj r)).card
  have hZ5 : Z.card ≤ 5 := aug_strict_le_five ctx.swap
  have hTies5 : 5 ≤ Ties.card := by
    have hsub : Rows ⊆ S0 ∪ Ties ∪ Z := fun r hr => by
      have htot := ctx.deg_R_add_B_labs Subset.rfl hr; rw [ctx.hLabs] at htot
      by_cases hR5 : 5 ≤ (Labs.filter (R.Adj r)).card
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hr, hR5⟩))
      · by_cases hR4 : (Labs.filter (R.Adj r)).card = 4
        · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hr, hR4⟩))
        · exact mem_union_right _ (mem_filter.mpr ⟨hr, by omega⟩)
    have hc := (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
    rw [ctx.hRows] at hc; omega
  have hSRows : S0 ⊆ Rows := filter_subset _ _
  have hdeg5 : ∀ x ∈ S0, 5 ≤ (Labs.filter (R.Adj x)).card := fun x hx => (mem_filter.mp hx).2
  obtain ⟨cx, cy, hcx, hcy, hcyc⟩ := five_strict_has_c10 ctx h5 hdeg5
  set P : Finset V := (univ.image cy).image Subtype.val
  set Q : Finset V := Labs \ P
  have hPLabs : P ⊆ Labs := fun y hy => by obtain ⟨a, _, rfl⟩ := mem_image.mp hy; exact a.2
  have hP5 : P.card = 5 := by
    rw [card_image_of_injective _ Subtype.val_injective, card_image_of_injective _ hcy, card_univ, Fintype.card_fin]
  have hQ3 : Q.card = 3 := by rw [card_sdiff_of_subset hPLabs, ctx.hLabs, hP5]
  have hdisj_S0T : Disjoint S0 Ties := Finset.disjoint_left.mpr fun x h1 h2 => by
    have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
  have hTie_ext : ∀ s ∈ Ties, ∀ z ∈ Q, ((insert s S0).filter (R.Adj z)).card ≤ 1 := fun s hs z hz =>
    five_strict_tie_ext_disjoint ctx hSRows h5 hdeg5 cx cy hcx hcy hcyc
      (mem_filter.mp hs).1 (fun hm => Finset.disjoint_left.mp hdisj_S0T hm hs) (mem_filter.mp hs).2 z hz
  -- Pick one tie to get `∀ z ∈ Q, (S0.filter (R.Adj z)).card <= 1`!
  obtain ⟨s_any, hs_any⟩ := Finset.card_pos.mp (by omega : 0 < Ties.card)
  have hS0_Q1 : ∀ z ∈ Q, (S0.filter (R.Adj z)).card ≤ 1 := fun z hz =>
    (card_le_card (filter_subset_filter _ (subset_insert s_any S0))).trans (hTie_ext s_any hs_any z hz)
  set Qused := Q.filter fun z => (S0.filter (R.Adj z)).card = 1
  have hQused_sum : ∑ x ∈ S0, (Q.filter (R.Adj x)).card = Qused.card := by
    have hcomm : ∑ x ∈ S0, (Q.filter (R.Adj x)).card = ∑ z ∈ Q, (S0.filter (R.Adj z)).card := by
      simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun x _ => by rw [R.adj_comm]
    rw [hcomm, Finset.card_filter]
    refine Finset.sum_congr rfl fun z hz => ?_
    have h1 := hS0_Q1 z hz
    split_ifs with h
    · exact h
    · omega
  have hS0_miss_le : ((S0 ×ˢ P).filter fun p => ¬ R.Adj p.1 p.2).card ≤ Qused.card := by
    have hsum_eq : ((S0 ×ˢ P).filter fun p => ¬ R.Adj p.1 p.2).card =
        ∑ x ∈ S0, (P.filter fun y => ¬ R.Adj x y).card := by
      rw [Finset.card_filter, Finset.sum_product]
      exact Finset.sum_congr rfl fun x _ => by rw [Finset.card_filter]
    rw [hsum_eq, ← hQused_sum]
    refine Finset.sum_le_sum fun x hx => ?_
    have hsplit : (P.filter (R.Adj x)).card + (Q.filter (R.Adj x)).card = (Labs.filter (R.Adj x)).card := by
      rw [← card_union_of_disjoint (Finset.disjoint_left.mpr fun a h1 h2 =>
        (mem_sdiff.mp (mem_filter.mp h2).1).2 (mem_filter.mp h1).1), ← filter_union, union_sdiff_of_subset hPLabs]
    have hPtot := card_filter_add_neg' P (R.Adj x)
    have h5d := hdeg5 x hx; omega
  have hQused_le3 : Qused.card ≤ 3 := (card_le_card (filter_subset _ _)).trans (le_of_eq hQ3)
  have hS0_miss3 : ((S0 ×ˢ P).filter fun p => ¬ R.Adj p.1 p.2).card ≤ 3 := hS0_miss_le.trans hQused_le3
  -- Split on `Qused.card = 0` vs `1 <= Qused.card`!
  by_cases hk0 : Qused.card = 0
  · -- **`k = 0` alternative:** `S0` is full red on `P` and full blue on `Q`!
    right
    have hS0_Pfull : ∀ x ∈ S0, ∀ y ∈ P, R.Adj x y := fun x hx y hy => by
      by_contra hnr
      have hpos : 0 < ((S0 ×ˢ P).filter fun p => ¬ R.Adj p.1 p.2).card :=
        Finset.card_pos.mpr ⟨(x, y), mem_filter.mpr ⟨mem_product.mpr ⟨hx, hy⟩, hnr⟩⟩
      omega
    have hS0_Qblue : ∀ x ∈ S0, ∀ q ∈ Q, B.Adj x q := fun x hx q hq => by
      refine (ctx.cross_B_iff_not_R (mem_sdiff.mp hq).1 (hSRows hx)).mpr fun hRxq => ?_
      have hpos : 0 < (S0.filter (R.Adj q)).card := Finset.card_pos.mpr ⟨x, mem_filter.mpr ⟨hx, hRxq.symm⟩⟩
      have h1 := hS0_Q1 q hq
      have hm : q ∈ Qused := mem_filter.mpr ⟨hq, by omega⟩
      rw [card_eq_zero.mp hk0] at hm; exact notMem_empty _ hm
    -- Every tie sees `<= 2` of `P` in red (else `insert s S0` contradicts `aug_three_omissions_impossible`)!
    have hTie_P_le2 : ∀ s ∈ Ties, (P.filter (R.Adj s)).card ≤ 2 := fun s hs => by
      by_contra hge3
      have hsS0 : s ∉ S0 := fun hm => Finset.disjoint_left.mp hdisj_S0T hm hs
      have hS6 : (insert s S0).card = 6 := by rw [card_insert_of_notMem hsS0, h5]
      have hmiss_s : (P.filter fun y => ¬ R.Adj s y).card ≤ 2 := by
        have := card_filter_add_neg' P (R.Adj s); omega
      have hmiss2 : (((insert s S0) ×ˢ P).filter fun p => ¬ R.Adj p.1 p.2).card ≤ 3 := by
        have hsub : ((insert s S0) ×ˢ P).filter (fun p => ¬ R.Adj p.1 p.2) ⊆
            (P.filter fun y => ¬ R.Adj s y).image (fun y => (s, y)) := fun p hp => by
          obtain ⟨hpm, hnr⟩ := mem_filter.mp hp
          obtain ⟨hx, hy⟩ := mem_product.mp hpm
          rcases mem_insert.mp hx with rfl | hxS0
          · exact mem_image.mpr ⟨p.2, mem_filter.mpr ⟨hy, hnr⟩, rfl⟩
          · exact (hnr (hS0_Pfull p.1 hxS0 p.2 hy)).elim
        exact (card_le_card hsub).trans ((card_image_le).trans (by omega))
      refine aug_three_omissions_impossible ctx (insert_subset (mem_filter.mp hs).1 hSRows) hPLabs hS6 hP5 hmiss2 ?_
      intro x hx hmx3
      rcases mem_insert.mp hx with rfl | hxS0
      · omega
      · exfalso
        have h0 : P.filter (fun y => ¬ R.Adj x y) = ∅ :=
          filter_eq_empty_iff.mpr fun y hy => not_not.mpr (hS0_Pfull x hxS0 y hy)
        rw [h0, card_empty] at hmx3; omega
    -- Hence every tie sees `>= 2` of `Q` and `>= 1` of `P`; any two share a `Q`-label -> SAME singleton `p ∈ P`!
    have hTie_split : ∀ s ∈ Ties, (P.filter (R.Adj s)).card + (Q.filter (R.Adj s)).card = 4 := fun s hs => by
      rw [← card_union_of_disjoint (Finset.disjoint_left.mpr fun a h1 h2 =>
        (mem_sdiff.mp (mem_filter.mp h2).1).2 (mem_filter.mp h1).1), ← filter_union, union_sdiff_of_subset hPLabs,
        (mem_filter.mp hs).2]
    have hTie_P1 : ∀ s ∈ Ties, 1 ≤ (P.filter (R.Adj s)).card := fun s hs => by
      have := hTie_split s hs; have : (Q.filter (R.Adj s)).card ≤ 3 := (card_le_card (filter_subset _ _)).trans (le_of_eq hQ3); omega
    obtain ⟨p, hpf⟩ := Finset.card_pos.mp (by have := hTie_P1 s_any hs_any; omega : 0 < (P.filter (R.Adj s_any)).card)
    have hpP : p ∈ P := (mem_filter.mp hpf).1; have hRsp : R.Adj s_any p := (mem_filter.mp hpf).2
    -- Any `s ∈ Ties` (`s ≠ s_any`) shares a red `Q`-label with `s_any`, so `P.filter (R.Adj s) = {p}`!
    have hTie_same : ∀ s ∈ Ties, ∀ p' ∈ P, R.Adj s p' → p' = p := by
      intro s hs p' hp' hRsp'
      by_contra hne
      have hshareQ : ∀ s1 ∈ Ties, ∀ s2 ∈ Ties, ∃ q ∈ Q, R.Adj s1 q ∧ R.Adj s2 q := fun s1 hs1 s2 hs2 => by
        have h1 : 2 ≤ (Q.filter (R.Adj s1)).card := by have := hTie_split s1 hs1; have := hTie_P_le2 s1 hs1; omega
        have h2 : 2 ≤ (Q.filter (R.Adj s2)).card := by have := hTie_split s2 hs2; have := hTie_P_le2 s2 hs2; omega
        have hun : ((Q.filter (R.Adj s1)) ∪ (Q.filter (R.Adj s2))).card ≤ 3 :=
          (card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))).trans (le_of_eq hQ3)
        have hcu := card_union_add_card_inter (Q.filter (R.Adj s1)) (Q.filter (R.Adj s2))
        obtain ⟨q, hq⟩ := Finset.card_pos.mp (by omega : 0 < ((Q.filter (R.Adj s1)) ∩ (Q.filter (R.Adj s2))).card)
        exact ⟨q, (mem_filter.mp (mem_inter.mp hq).1).1, (mem_filter.mp (mem_inter.mp hq).1).2, (mem_filter.mp (mem_inter.mp hq).2).2⟩
      by_cases hss : s = s_any
      · subst hss
        obtain ⟨s2, hs2e⟩ := Finset.card_pos.mp (by rw [card_erase_of_mem hs_any]; omega : 0 < (Ties.erase s).card)
        have hs2T := (mem_erase.mp hs2e).2; have hs2ne := (mem_erase.mp hs2e).1
        obtain ⟨p2, hp2f⟩ := Finset.card_pos.mp (by have := hTie_P1 s2 hs2T; omega : 0 < (P.filter (R.Adj s2)).card)
        have hp2P := (mem_filter.mp hp2f).1; have hRs2p2 := (mem_filter.mp hp2f).2
        obtain ⟨q, hqQ, hq1, hq2⟩ := hshareQ s hs_any s2 hs2T
        by_cases h2p : p2 = p
        · subst h2p
          exact two_ties_shared_Q_same_P_rep ctx hSRows hPLabs h5 hP5 hS0_miss3
            (mem_filter.mp hs_any).1 (mem_filter.mp hs2T).1
            (fun hm => Finset.disjoint_left.mp hdisj_S0T hm hs_any)
            (fun hm => Finset.disjoint_left.mp hdisj_S0T hm hs2T) hs2ne.symm
            hqQ hq1 hq2 hp' hpP hne hRsp' hRs2p2
        · exact two_ties_shared_Q_same_P_rep ctx hSRows hPLabs h5 hP5 hS0_miss3
            (mem_filter.mp hs_any).1 (mem_filter.mp hs2T).1
            (fun hm => Finset.disjoint_left.mp hdisj_S0T hm hs_any)
            (fun hm => Finset.disjoint_left.mp hdisj_S0T hm hs2T) hs2ne.symm
            hqQ hq1 hq2 hpP hp2P (Ne.symm h2p) hRsp hRs2p2
      · obtain ⟨q, hqQ, hq1, hq2⟩ := hshareQ s hs s_any hs_any
        exact two_ties_shared_Q_same_P_rep ctx hSRows hPLabs h5 hP5 hS0_miss3
          (mem_filter.mp hs).1 (mem_filter.mp hs_any).1
          (fun hm => Finset.disjoint_left.mp hdisj_S0T hm hs)
          (fun hm => Finset.disjoint_left.mp hdisj_S0T hm hs_any) hss
          hqQ hq1 hq2 hp' hpP hne hRsp' hRsp
    refine ⟨P, hPLabs, hP5, p, hpP, hS0_Pfull, hS0_Qblue, fun s hs => ?_⟩
    have hsub : Labs.filter (R.Adj s) ⊆ insert p Q := fun a ha => by
      obtain ⟨haL, hRa⟩ := mem_filter.mp ha
      by_cases haP : a ∈ P
      · rw [hTie_same s hs a haP hRa]; exact mem_insert_self p Q
      · exact mem_insert_of_mem (mem_sdiff.mpr ⟨haL, haP⟩)
    have hpQ : p ∉ Q := fun hm => (mem_sdiff.mp hm).2 hpP
    exact Finset.eq_of_subset_of_card_le hsub (by rw [card_insert_of_notMem hpQ, hQ3, (mem_filter.mp hs).2])
  · -- **`k >= 1` alternative (Paper §11.3 line 3763):**
    left
    obtain ⟨p, hpP, hfull, hTeq, hQ1, hp2, hV3⟩ := five_strict_classification_k_pos ctx
      hSRows h5 hdeg5 rfl hTies5 hdisj_S0T hPLabs hP5 rfl hQ3 hTie_ext rfl hQused_sum
      hS0_miss_le hQused_le3 hS0_miss3 (by change 1 ≤ Qused.card; omega)
    exact ⟨P, hPLabs, hP5, p, hpP, hfull, hTeq, hQ1, hp2, hV3⟩

/-! ## Section 5: Finishing the Five-Row Boundary (Paper §11.3 lines 3767-3801) -/

/-- **Two-Color Full Quartet Clique Bound (Paper §11.3 line 3769):**
    Any clique subset `D ⊆ K` with a common full red quartet and a common full blue quartet has `|D| <= 5`. -/
private lemma common_full_quartet_both_colors_le_five {V : Type*} [Fintype V] [DecidableEq V]
    {R B : SimpleGraph V} {Labs Rows K : Finset V}
    (ctx : AugCtx R B Labs Rows K)
    {D UR UB : Finset V} (hDK : D ⊆ K)
    (hURL : UR ⊆ Labs) (hUR4 : UR.card = 4)
    (hUBL : UB ⊆ Labs) (hUB4 : UB.card = 4)
    (hRfull : ∀ x ∈ D, ∀ a ∈ UR, R.Adj x a)
    (hBfull : ∀ x ∈ D, ∀ b ∈ UB, B.Adj x b) :
    D.card ≤ 5 := by
  by_contra hgt
  have hD6 : 6 ≤ D.card := by omega
  have hD9 : D.card ≤ 9 := (card_le_card hDK).trans (le_of_eq ctx.hKcard)
  have hdisj_DR : Disjoint D UR := (ctx.hdisj.mono hURL (hDK.trans ctx.hKRows)).symm
  have hdisj_DB : Disjoint D UB := (ctx.hdisj.mono hUBL (hDK.trans ctx.hKRows)).symm
  have hqR_sub : ∀ S ⊆ D, QuartetOK R S UR := fun S hSD =>
    quartetOK_of_total_miss2 hUR4 (by
      have hem : (S ×ˢ UR).filter (fun p => ¬ R.Adj p.1 p.2) = ∅ :=
        filter_eq_empty_iff.mpr fun p hp => not_not.mpr (hRfull p.1 (hSD (mem_product.mp hp).1) p.2 (mem_product.mp hp).2)
      rw [hem, card_empty]; omega)
  have hqB_sub : ∀ S ⊆ D, QuartetOK B S UB := fun S hSD =>
    quartetOK_of_total_miss2 hUB4 (by
      have hem : (S ×ˢ UB).filter (fun p => ¬ B.Adj p.1 p.2) = ∅ :=
        filter_eq_empty_iff.mpr fun p hp => not_not.mpr (hBfull p.1 (hSD (mem_product.mp hp).1) p.2 (mem_product.mp hp).2)
      rw [hem, card_empty]; omega)
  by_cases hD8 : 8 ≤ D.card
  · obtain ⟨D8, hD8D, hD8c⟩ := exists_subset_card_eq hD8
    have hR8 := (hqR_sub D8 hD8D).eight_edges_le8 hUR4 (hdisj_DR.mono_left hD8D) hD8c ctx.hnoR
    have hB8 := (hqB_sub D8 hD8D).eight_edges_le8 hUB4 (hdisj_DB.mono_left hD8D) hD8c ctx.hnoB
    have htot := ctx.edgeCount_R_add_B_K (hD8D.trans hDK)
    rw [hD8c] at htot; norm_num at htot; omega
  · have hqR := hqR_sub D Subset.rfl
    have hqB := hqB_sub D Subset.rfl
    have hKD_card : (K \ D).card = 9 - D.card := by rw [card_sdiff_of_subset hDK, ctx.hKcard]
    have hnotUR : ∀ z ∈ K \ D, z ∉ UR := fun z hz h => Finset.disjoint_left.mp ctx.hdisj (hURL h) (ctx.hKRows (mem_sdiff.mp hz).1)
    have hnotUB : ∀ z ∈ K \ D, z ∉ UB := fun z hz h => Finset.disjoint_left.mp ctx.hdisj (hUBL h) (ctx.hKRows (mem_sdiff.mp hz).1)
    by_cases hD6eq : D.card = 6
    · -- `|K \ D| = 3`: two rows share a majority color (`>= 3` links into `D`), contradicting `deg3_forces_other_le1`!
      set KR := (K \ D).filter fun z => 3 ≤ (D.filter (R.Adj z)).card
      set KB := (K \ D).filter fun z => 3 ≤ (D.filter (B.Adj z)).card
      have hcov : K \ D ⊆ KR ∪ KB := fun z hz => by
        have htot := ctx.deg_R_add_B_K_disj hDK (mem_sdiff.mp hz).1 (mem_sdiff.mp hz).2
        by_cases hR3 : 3 ≤ (D.filter (R.Adj z)).card
        · exact mem_union_left _ (mem_filter.mpr ⟨hz, hR3⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨hz, by omega⟩)
      have hc := (card_le_card hcov).trans (card_union_le KR KB)
      by_cases hKR2 : 2 ≤ KR.card
      · obtain ⟨z1, hz1f, z2, hz2f, hz12⟩ := Finset.one_lt_card.mp (by omega : 1 < KR.card)
        have hz1 := (mem_filter.mp hz1f).1; have hz2 := (mem_filter.mp hz2f).1
        have hle1 := hqR.deg3_forces_other_le1 hUR4 hdisj_DR hD6 ctx.hnoR
          (mem_sdiff.mp hz1).2 (hnotUR z1 hz1) (mem_sdiff.mp hz2).2 (hnotUR z2 hz2) hz12 (mem_filter.mp hz1f).2
        have := (mem_filter.mp hz2f).2; omega
      · obtain ⟨z1, hz1f, z2, hz2f, hz12⟩ := Finset.one_lt_card.mp (by omega : 1 < KB.card)
        have hz1 := (mem_filter.mp hz1f).1; have hz2 := (mem_filter.mp hz2f).1
        have hle1 := hqB.deg3_forces_other_le1 hUB4 hdisj_DB hD6 ctx.hnoB
          (mem_sdiff.mp hz1).2 (hnotUB z1 hz1) (mem_sdiff.mp hz2).2 (hnotUB z2 hz2) hz12 (mem_filter.mp hz1f).2
        have := (mem_filter.mp hz2f).2; omega
    · -- `|D| = 7`, `|K \ D| = 2`: two senders must take opposite majorities (`>= 4`), bounding both internal colors `<= 1`!
      have hD7 : D.card = 7 := by omega
      obtain ⟨z1, z2, hz12, hKDeq⟩ := Finset.card_eq_two.mp (by omega : (K \ D).card = 2)
      have hz1 : z1 ∈ K \ D := hKDeq ▸ mem_insert_self z1 {z2}
      have hz2 : z2 ∈ K \ D := hKDeq ▸ mem_insert_of_mem (mem_singleton_self z2)
      have htot1 := ctx.deg_R_add_B_K_disj hDK (mem_sdiff.mp hz1).1 (mem_sdiff.mp hz1).2
      have htot2 := ctx.deg_R_add_B_K_disj hDK (mem_sdiff.mp hz2).1 (mem_sdiff.mp hz2).2
      have hR1_and_B1 : (4 ≤ (D.filter (R.Adj z1)).card ∧ 4 ≤ (D.filter (B.Adj z2)).card) ∨
          (4 ≤ (D.filter (B.Adj z1)).card ∧ 4 ≤ (D.filter (R.Adj z2)).card) := by
        by_cases h1R : 4 ≤ (D.filter (R.Adj z1)).card
        · left; refine ⟨h1R, ?_⟩
          have hle1 := hqR.deg3_forces_other_le1 hUR4 hdisj_DR hD6 ctx.hnoR
            (mem_sdiff.mp hz1).2 (hnotUR z1 hz1) (mem_sdiff.mp hz2).2 (hnotUR z2 hz2) hz12 (by omega)
          omega
        · right; refine ⟨by omega, ?_⟩
          have hle1 := hqB.deg3_forces_other_le1 hUB4 hdisj_DB hD6 ctx.hnoB
            (mem_sdiff.mp hz1).2 (hnotUB z1 hz1) (mem_sdiff.mp hz2).2 (hnotUB z2 hz2) hz12 (by omega)
          omega
      have hE21 := ctx.edgeCount_R_add_B_K hDK
      rw [hD7] at hE21; norm_num at hE21
      rcases hR1_and_B1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hRe := (hqR.deg3_internal_bounds hUR4 hdisj_DR (by omega) ctx.hnoR (mem_sdiff.mp hz1).2 (hnotUR z1 hz1) (by omega)).2 h1
        have hBe := (hqB.deg3_internal_bounds hUB4 hdisj_DB (by omega) ctx.hnoB (mem_sdiff.mp hz2).2 (hnotUB z2 hz2) (by omega)).2 h2
        omega
      · have hBe := (hqB.deg3_internal_bounds hUB4 hdisj_DB (by omega) ctx.hnoB (mem_sdiff.mp hz1).2 (hnotUB z1 hz1) (by omega)).2 h1
        have hRe := (hqR.deg3_internal_bounds hUR4 hdisj_DR (by omega) ctx.hnoR (mem_sdiff.mp hz2).2 (hnotUR z2 hz2) (by omega)).2 h2
        omega

/-- Eight-edge bipartite path via a `4`-set `U` on `5` rows (`row deg >= 3`, `col miss <= 2`, Paper §11.3 line 3773). -/
private lemma quartet_path8_of_row3_colmiss2 {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {Sel U : Finset V}
    (hSel5 : Sel.card = 5) (hU4 : U.card = 4)
    {u v : V} (hu : u ∈ Sel) (hv : v ∈ Sel) (huv : u ≠ v)
    (hrow3 : ∀ x ∈ Sel, 3 ≤ (U.filter (G.Adj x)).card)
    (hcol2 : ∀ y ∈ U, (Sel.filter fun x => ¬ G.Adj x y).card ≤ 2) :
    HasBipPath (fun (y : U) (x : Sel) => G.Adj x.1 y.1) 4 ⟨u, hu⟩ ⟨v, hv⟩ := by
  let pair : Fin 1 → V × V := fun _ => (u, v)
  obtain ⟨Sel', hSel'sub, hSel'c, _, hcyc'⟩ := quartet_cycle_row3_colmiss2 (R := G.Adj)
    (j := 1) ⟨le_refl 1, by decide⟩ (by omega) hU4 (isLinearForestPairs_one hu hv huv) hrow3 hcol2
  have hSelEq : Sel = Sel' := (Finset.eq_of_subset_of_card_le hSel'sub (by omega)).symm
  subst Sel'
  let H : Sel → Option U → Prop := fun x c =>
    match c with
    | some y => G.Adj x.1 y.1
    | none => x.1 = u ∨ x.1 = v
  have hcyc : HasBipCycle H 5 := by
    obtain ⟨xs, ys, hxs, hys, hadj⟩ := hcyc'
    let mapC : U ⊕ Fin 1 → Option U := fun c => match c with | Sum.inl y => some y | Sum.inr _ => none
    have hmap_inj : Function.Injective mapC := fun a b h => by
      cases a <;> cases b <;> simp [mapC] at h ⊢
      · exact h
      · exact Subsingleton.elim _ _
    refine ⟨xs, fun i => mapC (ys i), hxs, hmap_inj.comp hys, fun i => ?_⟩
    have hst := hadj i
    cases hc : ys i with
    | inl y => dsimp only [H, mapC]; rw [hc] at hst ⊢; exact hst
    | inr r => dsimp only [H, mapC]; rw [hc] at hst ⊢; exact hst
  exact bip_cycle_dummy_col_to_path' (m := 4) (by decide) (by rw [Fintype.card_coe, hSel5])
    (by rw [Fintype.card_coe, hU4])
    (fun x => by simp only [H, Subtype.ext_iff]) hcyc

/-- **Finishing the `k >= 1` Five-Row Boundary (Paper §11.3 lines 3771-3774):**
    Uses `QuartetOK` on `M = S0 ∪ Ties` in both colors and applies `five_strict_classification ctx.swap` at `m = 4`. -/
private theorem five_strict_finish_k_pos {V : Type*} [Fintype V] [DecidableEq V]
    {R B : SimpleGraph V} {Labs Rows K : Finset V}
    (ctx : AugCtx R B Labs Rows K)
    (h5 : (Rows.filter fun r => 5 ≤ (Labs.filter (R.Adj r)).card).card = 5)
    {P : Finset V} (hPLabs : P ⊆ Labs) (hP5 : P.card = 5) {p : V} (hpP : p ∈ P)
    (hMT_red : ∀ x ∈ (Rows.filter fun r => 5 ≤ (Labs.filter (R.Adj r)).card) ∪
        (Rows.filter fun r => (Labs.filter (R.Adj r)).card = 4), ∀ y ∈ P.erase p, R.Adj x y)
    (hTies_eq : ∀ s ∈ Rows.filter fun r => (Labs.filter (R.Adj r)).card = 4, Labs.filter (R.Adj s) = P.erase p)
    (hQ_all1 : ∀ q ∈ Labs \ P, ((Rows.filter fun r => 5 ≤ (Labs.filter (R.Adj r)).card).filter (R.Adj q)).card = 1)
    (hS0_p_eq2 : ((Rows.filter fun r => 5 ≤ (Labs.filter (R.Adj r)).card).filter (R.Adj p)).card = 2)
    (hS0_Vblue3 : ∀ x ∈ Rows.filter fun r => 5 ≤ (Labs.filter (R.Adj r)).card,
      ((Labs \ P.erase p).filter (B.Adj x)).card = 3) :
    False := by
  set S0 := Rows.filter fun r => 5 ≤ (Labs.filter (R.Adj r)).card
  set Ties := Rows.filter fun r => (Labs.filter (R.Adj r)).card = 4
  set Z := Rows.filter fun r => 5 ≤ (Labs.filter (B.Adj r)).card
  set M := S0 ∪ Ties
  set T := P.erase p
  set Vlab := Labs \ T
  have hZ5 : Z.card ≤ 5 := aug_strict_le_five ctx.swap
  have hdisj_S0T : Disjoint S0 Ties := Finset.disjoint_left.mpr fun x h1 h2 => by
    have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
  have hRows_cov : Rows ⊆ M ∪ Z := fun r hr => by
    have htot := ctx.deg_R_add_B_labs Subset.rfl hr; rw [ctx.hLabs] at htot
    by_cases hR5 : 5 ≤ (Labs.filter (R.Adj r)).card
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hr, hR5⟩))
    · by_cases hR4 : (Labs.filter (R.Adj r)).card = 4
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hr, hR4⟩))
      · exact mem_union_right _ (mem_filter.mpr ⟨hr, by omega⟩)
  have hTies5 : 5 ≤ Ties.card := by
    have hc := (card_le_card hRows_cov).trans ((card_union_le M Z).trans (by rw [card_union_of_disjoint hdisj_S0T, h5]))
    rw [ctx.hRows] at hc; omega
  have hM10 : 10 ≤ M.card := by rw [card_union_of_disjoint hdisj_S0T, h5]; omega
  have hMRows : M ⊆ Rows := union_subset (filter_subset _ _) (filter_subset _ _)
  have hTLabs : T ⊆ Labs := (erase_subset p P).trans hPLabs
  have hT4 : T.card = 4 := by rw [card_erase_of_mem hpP, hP5]
  have hV4 : Vlab.card = 4 := by rw [card_sdiff_of_subset hTLabs, ctx.hLabs, hT4]
  have hVLabs : Vlab ⊆ Labs := sdiff_subset
  have hdisj_MT : Disjoint M T := (ctx.hdisj.mono hTLabs hMRows).symm
  have hdisj_MV : Disjoint M Vlab := (ctx.hdisj.mono hVLabs hMRows).symm
  have hKM_sub_Z : K \ M ⊆ Z := fun z hz => by
    have hzR := ctx.hKRows (mem_sdiff.mp hz).1
    exact (mem_union.mp (hRows_cov hzR)).resolve_left (mem_sdiff.mp hz).2
  -- Blue properties on `M × Vlab`: every `x ∈ M` sees `>= 3` blue in `Vlab`; every `y ∈ Vlab` misses `<= 2` in `M`!
  have hM_Vblue3 : ∀ x ∈ M, 3 ≤ (Vlab.filter (B.Adj x)).card := fun x hx => by
    rcases mem_union.mp hx with hxS0 | hxT
    · exact (hS0_Vblue3 x hxS0).symm.le
    · have hall : Vlab.filter (B.Adj x) = Vlab := filter_true_of_mem fun y hy =>
        (ctx.cross_B_iff_not_R (hVLabs hy) (hMRows hx)).mpr fun hRxy =>
          (mem_sdiff.mp hy).2 ((hTies_eq x hxT) ▸ mem_filter.mpr ⟨hVLabs hy, hRxy⟩)
      rw [hall, hV4]; omega
  have hM_Vmiss2 : ∀ y ∈ Vlab, (M.filter fun x => ¬ B.Adj x y).card ≤ 2 := fun y hy => by
    have hsub : M.filter (fun x => ¬ B.Adj x y) ⊆ S0.filter (R.Adj y) := fun x hx => by
      obtain ⟨hxM, hnb⟩ := mem_filter.mp hx
      have hRxy : R.Adj x y := (ctx.cross_R_iff_not_B (hVLabs hy) (hMRows hxM)).mpr hnb
      rcases mem_union.mp hxM with hxS0 | hxT
      · exact mem_filter.mpr ⟨hxS0, hRxy.symm⟩
      · exact ((mem_sdiff.mp hy).2 ((hTies_eq x hxT) ▸ mem_filter.mpr ⟨hVLabs hy, hRxy⟩)).elim
    refine (card_le_card hsub).trans ?_
    by_cases hyp : y = p
    · rw [hyp, hS0_p_eq2]
    · have hyQ : y ∈ Labs \ P := mem_sdiff.mpr ⟨hVLabs hy, fun hyP => (mem_sdiff.mp hy).2 (mem_erase.mpr ⟨hyp, hyP⟩)⟩
      rw [hQ_all1 y hyQ]; omega
  -- `QuartetOK` for `R` on `(M, T)` and `B` on `(M, Vlab)`, and on any subset of `M`!
  have hqR_M : QuartetOK R M T := quartetOK_of_total_miss2 hT4 (by
    have hem : (M ×ˢ T).filter (fun q => ¬ R.Adj q.1 q.2) = ∅ :=
      filter_eq_empty_iff.mpr fun q hq => not_not.mpr (hMT_red q.1 (mem_product.mp hq).1 q.2 (mem_product.mp hq).2)
    rw [hem, card_empty]; omega)
  have hqB_M : QuartetOK B M Vlab := quartetOK_of_row3_colmiss2 hV4 hM_Vblue3 hM_Vmiss2
  have hm_split : (K ∩ M).card + (K \ M).card = 9 := by
    rw [add_comm, card_sdiff_add_card_inter, ctx.hKcard]
  have hm_ge4 : 4 ≤ (K ∩ M).card := by
    have : (K \ M).card ≤ 5 := (card_le_card hKM_sub_Z).trans hZ5
    omega
  have hm_le7 : (K ∩ M).card ≤ 7 := by
    by_contra hgt
    obtain ⟨D8, hD8, hD8c⟩ := exists_subset_card_eq (by omega : 8 ≤ (K ∩ M).card)
    have hD8M : D8 ⊆ M := hD8.trans inter_subset_right
    have hD8K : D8 ⊆ K := hD8.trans inter_subset_left
    have hqR8 : QuartetOK R D8 T := quartetOK_of_total_miss2 hT4 (by
      have hem : (D8 ×ˢ T).filter (fun q => ¬ R.Adj q.1 q.2) = ∅ :=
        filter_eq_empty_iff.mpr fun q hq => not_not.mpr (hMT_red q.1 (hD8M (mem_product.mp hq).1) q.2 (mem_product.mp hq).2)
      rw [hem, card_empty]; omega)
    have hqB8 : QuartetOK B D8 Vlab := quartetOK_of_row3_colmiss2 hV4 (fun x hx => hM_Vblue3 x (hD8M hx))
      (fun y hy => (card_le_card (filter_subset_filter _ hD8M)).trans (hM_Vmiss2 y hy))
    have hR8 := hqR8.eight_edges_le8 hT4 (hdisj_MT.mono_left hD8M) hD8c ctx.hnoR
    have hB8 := hqB8.eight_edges_le8 hV4 (hdisj_MV.mono_left hD8M) hD8c ctx.hnoB
    have htot := ctx.edgeCount_R_add_B_K hD8K; rw [hD8c] at htot; norm_num at htot; omega
  -- Every `z ∈ K \ M` has `<= 2` red links to `K ∩ M` (since `p` sends `2` red links into `S0 ⊆ M`)!
  have hKM_Rle2 : ∀ z ∈ K \ M, ((K ∩ M).filter (R.Adj z)).card ≤ 2 := fun z hz => by
    by_contra hge3
    have hM3 : 3 ≤ (M.filter (R.Adj z)).card :=
      (by omega : 3 ≤ ((K ∩ M).filter (R.Adj z)).card).trans (card_le_card (filter_subset_filter _ inter_subset_right))
    have hpM : p ∉ M := fun hm => Finset.disjoint_left.mp ctx.hdisj (hPLabs hpP) (hMRows hm)
    have hpT : p ∉ T := fun hm => (mem_erase.mp hm).1 rfl
    have hzT : z ∉ T := fun hm => Finset.disjoint_left.mp ctx.hdisj (hTLabs hm) (ctx.hKRows (mem_sdiff.mp hz).1)
    have hzp : z ≠ p := fun h => Finset.disjoint_left.mp ctx.hdisj (hPLabs hpP) (h ▸ ctx.hKRows (mem_sdiff.mp hz).1)
    have hp_le1 := hqR_M.deg3_forces_other_le1 hT4 hdisj_MT (by omega) ctx.hnoR (mem_sdiff.mp hz).2 hzT hpM hpT hzp hM3
    have hp_ge2 : 2 ≤ (M.filter (R.Adj p)).card := hS0_p_eq2.symm.le.trans (card_le_card (filter_subset_filter _ subset_union_left))
    omega
  have hKM_Bge : ∀ z ∈ K \ M, (K ∩ M).card - 2 ≤ ((K ∩ M).filter (B.Adj z)).card := fun z hz => by
    have htot := ctx.deg_R_add_B_K_disj (S := K ∩ M) inter_subset_left (mem_sdiff.mp hz).1
      (fun hm => (mem_sdiff.mp hz).2 (mem_inter.mp hm).2)
    have := hKM_Rle2 z hz; omega
  -- If `m >= 5`, two distinct rows of `K \ M` each send `>= 3` blue links into `K ∩ M ⊆ M`, contradicting `hqB_M`!
  have hm4 : (K ∩ M).card = 4 := by
    by_contra hne4
    have hm5 : 5 ≤ (K ∩ M).card := by omega
    obtain ⟨z1, hz1, z2, hz2, hz12⟩ := Finset.one_lt_card.mp (by omega : 1 < (K \ M).card)
    have hz1V : z1 ∉ Vlab := fun hm => Finset.disjoint_left.mp ctx.hdisj (hVLabs hm) (ctx.hKRows (mem_sdiff.mp hz1).1)
    have hz2V : z2 ∉ Vlab := fun hm => Finset.disjoint_left.mp ctx.hdisj (hVLabs hm) (ctx.hKRows (mem_sdiff.mp hz2).1)
    have h1 : 3 ≤ (M.filter (B.Adj z1)).card :=
      (by have := hKM_Bge z1 hz1; omega : 3 ≤ ((K ∩ M).filter (B.Adj z1)).card).trans
        (card_le_card (filter_subset_filter _ inter_subset_right))
    have h2 : 3 ≤ (M.filter (B.Adj z2)).card :=
      (by have := hKM_Bge z2 hz2; omega : 3 ≤ ((K ∩ M).filter (B.Adj z2)).card).trans
        (card_le_card (filter_subset_filter _ inter_subset_right))
    have hle1 := hqB_M.deg3_forces_other_le1 hV4 hdisj_MV (by omega) ctx.hnoB
      (mem_sdiff.mp hz1).2 hz1V (mem_sdiff.mp hz2).2 hz2V hz12 h1
    omega
  -- Now `m = 4`, so `|K \ M| = 5`, `K \ M = Z`, and EVERY `z ∈ Z` shares the EXACT same blue pair `{u, v} ⊆ K ∩ M`!
  have hZ_eq : K \ M = Z := Finset.eq_of_subset_of_card_le hKM_sub_Z (by omega)
  have hZ5eq : Z.card = 5 := by rw [← hZ_eq]; omega
  obtain ⟨z0, hz0⟩ := Finset.card_pos.mp (by omega : 0 < (K \ M).card)
  obtain ⟨u, huf, v, hvf, huv⟩ := Finset.one_lt_card.mp (by have := hKM_Bge z0 hz0; omega : 1 < ((K ∩ M).filter (B.Adj z0)).card)
  have huM : u ∈ M := (mem_inter.mp (mem_filter.mp huf).1).2
  have hvM : v ∈ M := (mem_inter.mp (mem_filter.mp hvf).1).2
  have hBz0u : B.Adj z0 u := (mem_filter.mp huf).2
  have hBz0v : B.Adj z0 v := (mem_filter.mp hvf).2
  have hZ_uv : ∀ z ∈ Z, B.Adj z u ∧ B.Adj z v := fun z hz => by
    have hzKM : z ∈ K \ M := hZ_eq.symm ▸ hz
    by_cases hzz0 : z = z0
    · subst hzz0; exact ⟨hBz0u, hBz0v⟩
    · obtain ⟨a, haf, b, hbf, hab⟩ := Finset.one_lt_card.mp (by have := hKM_Bge z hzKM; omega : 1 < ((K ∩ M).filter (B.Adj z)).card)
      have hz0V : z0 ∉ Vlab := fun hm => Finset.disjoint_left.mp ctx.hdisj (hVLabs hm) (ctx.hKRows (mem_sdiff.mp hz0).1)
      have hzV : z ∉ Vlab := fun hm => Finset.disjoint_left.mp ctx.hdisj (hVLabs hm) (ctx.hKRows (mem_sdiff.mp hzKM).1)
      have hEq := hqB_M.no_two_distinct_pairs hV4 hdisj_MV (by omega) ctx.hnoB
        (mem_sdiff.mp hz0).2 hz0V (mem_sdiff.mp hzKM).2 hzV (Ne.symm hzz0)
        huM hvM (mem_inter.mp (mem_filter.mp haf).1).2 (mem_inter.mp (mem_filter.mp hbf).1).2 huv hab
        hBz0u hBz0v (mem_filter.mp haf).2 (mem_filter.mp hbf).2
      have hu_in : u ∈ ({a, b} : Finset V) := by rw [← hEq]; exact mem_insert_self u {v}
      have hv_in : v ∈ ({a, b} : Finset V) := by rw [← hEq]; exact mem_insert_of_mem (mem_singleton_self v)
      simp only [mem_insert, mem_singleton] at hu_in hv_in
      exact ⟨by rcases hu_in with rfl | rfl; exact (mem_filter.mp haf).2; exact (mem_filter.mp hbf).2,
        by rcases hv_in with rfl | rfl; exact (mem_filter.mp haf).2; exact (mem_filter.mp hbf).2⟩
  -- Apply `five_strict_classification ctx.swap` to `Z` to obtain `t ∈ T` and distinct `z1, z2 ∈ Z` both blue to `t`!
  have hTies_swap : Rows.filter (fun r => (Labs.filter (B.Adj r)).card = 4) = Ties := by
    ext r; simp only [Ties, mem_filter]
    constructor
    · rintro ⟨hr, h4⟩; have := ctx.deg_R_add_B_labs Subset.rfl hr; rw [ctx.hLabs] at this; exact ⟨hr, by omega⟩
    · rintro ⟨hr, h4⟩; have := ctx.deg_R_add_B_labs Subset.rfl hr; rw [ctx.hLabs] at this; exact ⟨hr, by omega⟩
  obtain ⟨s0, hs0T⟩ := Finset.card_pos.mp (by omega : 0 < Ties.card)
  have hs0_B : Labs.filter (B.Adj s0) = Vlab := by
    ext a; simp only [Vlab, mem_filter, mem_sdiff]
    constructor
    · rintro ⟨haL, hBa⟩; exact ⟨haL, fun haT => ctx.not_both (mem_filter.mp ((hTies_eq s0 hs0T).symm ▸ haT)).2 hBa⟩
    · rintro ⟨haL, haT⟩
      exact ⟨haL, (ctx.cross_B_iff_not_R haL (mem_filter.mp hs0T).1).mpr fun hRa =>
        haT ((hTies_eq s0 hs0T) ▸ mem_filter.mpr ⟨haL, hRa⟩)⟩
  have hex_t : ∃ t ∈ T, ∃ z1 ∈ Z, ∃ z2 ∈ Z, z1 ≠ z2 ∧ B.Adj z1 t ∧ B.Adj z2 t := by
    rcases five_strict_classification ctx.swap hZ5eq with
      ⟨P', hP'L, _, p', hp'P', _, hTiesB, _, hZp'2, _⟩ |
      ⟨P', hP'L, _, p', hp'P', hZ_P'full, _, hTiesB⟩
    · have hVeq : Vlab = P'.erase p' := hs0_B.symm.trans (hTiesB s0 (hTies_swap.symm ▸ hs0T))
      have hp'T : p' ∈ T := by
        by_contra hnot
        have hm : p' ∈ P'.erase p' := hVeq ▸ mem_sdiff.mpr ⟨hP'L hp'P', hnot⟩
        exact (mem_erase.mp hm).1 rfl
      obtain ⟨z1, hz1f, z2, hz2f, hz12⟩ := Finset.one_lt_card.mp (by rw [hZp'2]; decide : 1 < (Z.filter (B.Adj p')).card)
      exact ⟨p', hp'T, z1, (mem_filter.mp hz1f).1, z2, (mem_filter.mp hz2f).1, hz12,
        (mem_filter.mp hz1f).2.symm, (mem_filter.mp hz2f).2.symm⟩
    · have hVeq : Vlab = insert p' (Labs \ P') := hs0_B.symm.trans (hTiesB s0 (hTies_swap.symm ▸ hs0T))
      have hTP' : T ⊆ P' := fun t ht => by
        by_contra hnot
        have hm : t ∈ Vlab := hVeq ▸ mem_insert_of_mem (mem_sdiff.mpr ⟨hTLabs ht, hnot⟩)
        exact (mem_sdiff.mp hm).2 ht
      obtain ⟨t, htT⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
      obtain ⟨z1, hz1, z2, hz2, hz12⟩ := Finset.one_lt_card.mp (by omega : 1 < Z.card)
      exact ⟨t, htT, z1, hz1, z2, hz2, hz12, hZ_P'full z1 hz1 t (hTP' htT), hZ_P'full z2 hz2 t (hTP' htT)⟩
  obtain ⟨t, htT, z1, hz1Z, z2, hz2Z, hz12, hBz1t, hBz2t⟩ := hex_t
  -- Pick `5`-subset `Sel ⊆ M` containing `{u, v}`, get blue 8-path `u..v` via `Vlab`, and close via `v - z2 - t - z1 - u`!
  have hMrem3 : 3 ≤ ((M.erase u).erase v).card := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨huv.symm, hvM⟩), card_erase_of_mem huM]; omega
  obtain ⟨W3, hW3sub, hW3c⟩ := exists_subset_card_eq hMrem3
  set Sel := insert u (insert v W3)
  have huW3 : u ∉ insert v W3 := fun hm => by
    rcases mem_insert.mp hm with rfl | h'; exact huv rfl; exact (mem_erase.mp (erase_subset _ _ (hW3sub h'))).1 rfl
  have hvW3 : v ∉ W3 := fun hm => (mem_erase.mp (hW3sub hm)).1 rfl
  have hSelM : Sel ⊆ M := insert_subset huM (insert_subset hvM (hW3sub.trans ((erase_subset _ _).trans (erase_subset _ _))))
  have hSel5 : Sel.card = 5 := by rw [card_insert_of_notMem huW3, card_insert_of_notMem hvW3, hW3c]
  have huSel : u ∈ Sel := mem_insert_self _ _
  have hvSel : v ∈ Sel := mem_insert_of_mem (mem_insert_self _ _)
  obtain ⟨ys, xs, hys, hxs, hx0, hx4, hadj⟩ := quartet_path8_of_row3_colmiss2 hSel5 hV4 huSel hvSel huv
    (fun x hx => hM_Vblue3 x (hSelM hx)) (fun y hy => (card_le_card (filter_subset_filter _ hSelM)).trans (hM_Vmiss2 y hy))
  have hx0_eq : (xs 0).1 = u := congrArg Subtype.val hx0
  have hx4_eq : (xs 4).1 = v := congrArg Subtype.val hx4
  have hne_LR : ∀ a ∈ Labs, ∀ r ∈ Rows, a ≠ r := fun a ha r hr h => Finset.disjoint_left.mp ctx.hdisj ha (h ▸ hr)
  have hne_RL : ∀ r ∈ Rows, ∀ a ∈ Labs, r ≠ a := fun r hr a ha => (hne_LR a ha r hr).symm
  have hne_SelZ : ∀ x : Sel, ∀ z ∈ Z, x.1 ≠ z := fun x z hz h => (mem_sdiff.mp (hZ_eq.symm ▸ hz)).2 (h ▸ hSelM x.2)
  have hne_Vt : ∀ y : Vlab, y.1 ≠ t := fun y h => (mem_sdiff.mp y.2).2 (h ▸ htT)
  have hx_inj : ∀ i j : Fin 5, i ≠ j → (xs i).1 ≠ (xs j).1 := fun i j hij h => hij (hxs (Subtype.ext h))
  have hy_inj : ∀ i j : Fin 4, i ≠ j → (ys i).1 ≠ (ys j).1 := fun i j hij h => hij (hys (Subtype.ext h))
  have hz1R : z1 ∈ Rows := (mem_filter.mp hz1Z).1
  have hz2R : z2 ∈ Rows := (mem_filter.mp hz2Z).1
  apply ctx.hnoB
  refine cycle12_of_12 (xs 0).1 (ys 0).1 (xs 1).1 (ys 1).1 (xs 2).1 (ys 2).1 (xs 3).1 (ys 3).1 (xs 4).1 z2 t z1 ?_
    (hadj 0).1 (hadj 0).2.symm (hadj 1).1 (hadj 1).2.symm (hadj 2).1 (hadj 2).2.symm
    (hadj 3).1 (hadj 3).2.symm (hx4_eq.symm ▸ (hZ_uv z2 hz2Z).2.symm) hBz2t hBz1t.symm (hx0_eq.symm ▸ (hZ_uv z1 hz1Z).1)
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
  refine ⟨⟨hne_RL _ (hMRows (hSelM (xs 0).2)) _ (hVLabs (ys 0).2), hx_inj 0 1 (by decide),
    hne_RL _ (hMRows (hSelM (xs 0).2)) _ (hVLabs (ys 1).2), hx_inj 0 2 (by decide),
    hne_RL _ (hMRows (hSelM (xs 0).2)) _ (hVLabs (ys 2).2), hx_inj 0 3 (by decide),
    hne_RL _ (hMRows (hSelM (xs 0).2)) _ (hVLabs (ys 3).2), hx_inj 0 4 (by decide),
    hne_SelZ (xs 0) z2 hz2Z, hne_RL _ (hMRows (hSelM (xs 0).2)) t (hTLabs htT), hne_SelZ (xs 0) z1 hz1Z⟩,
    ⟨hne_LR _ (hVLabs (ys 0).2) _ (hMRows (hSelM (xs 1).2)), hy_inj 0 1 (by decide),
    hne_LR _ (hVLabs (ys 0).2) _ (hMRows (hSelM (xs 2).2)), hy_inj 0 2 (by decide),
    hne_LR _ (hVLabs (ys 0).2) _ (hMRows (hSelM (xs 3).2)), hy_inj 0 3 (by decide),
    hne_LR _ (hVLabs (ys 0).2) _ (hMRows (hSelM (xs 4).2)), hne_LR _ (hVLabs (ys 0).2) z2 hz2R,
    hne_Vt (ys 0), hne_LR _ (hVLabs (ys 0).2) z1 hz1R⟩,
    ⟨hne_RL _ (hMRows (hSelM (xs 1).2)) _ (hVLabs (ys 1).2), hx_inj 1 2 (by decide),
    hne_RL _ (hMRows (hSelM (xs 1).2)) _ (hVLabs (ys 2).2), hx_inj 1 3 (by decide),
    hne_RL _ (hMRows (hSelM (xs 1).2)) _ (hVLabs (ys 3).2), hx_inj 1 4 (by decide),
    hne_SelZ (xs 1) z2 hz2Z, hne_RL _ (hMRows (hSelM (xs 1).2)) t (hTLabs htT), hne_SelZ (xs 1) z1 hz1Z⟩,
    ⟨hne_LR _ (hVLabs (ys 1).2) _ (hMRows (hSelM (xs 2).2)), hy_inj 1 2 (by decide),
    hne_LR _ (hVLabs (ys 1).2) _ (hMRows (hSelM (xs 3).2)), hy_inj 1 3 (by decide),
    hne_LR _ (hVLabs (ys 1).2) _ (hMRows (hSelM (xs 4).2)), hne_LR _ (hVLabs (ys 1).2) z2 hz2R,
    hne_Vt (ys 1), hne_LR _ (hVLabs (ys 1).2) z1 hz1R⟩,
    ⟨hne_RL _ (hMRows (hSelM (xs 2).2)) _ (hVLabs (ys 2).2), hx_inj 2 3 (by decide),
    hne_RL _ (hMRows (hSelM (xs 2).2)) _ (hVLabs (ys 3).2), hx_inj 2 4 (by decide),
    hne_SelZ (xs 2) z2 hz2Z, hne_RL _ (hMRows (hSelM (xs 2).2)) t (hTLabs htT), hne_SelZ (xs 2) z1 hz1Z⟩,
    ⟨hne_LR _ (hVLabs (ys 2).2) _ (hMRows (hSelM (xs 3).2)), hy_inj 2 3 (by decide),
    hne_LR _ (hVLabs (ys 2).2) _ (hMRows (hSelM (xs 4).2)), hne_LR _ (hVLabs (ys 2).2) z2 hz2R,
    hne_Vt (ys 2), hne_LR _ (hVLabs (ys 2).2) z1 hz1R⟩,
    ⟨hne_RL _ (hMRows (hSelM (xs 3).2)) _ (hVLabs (ys 3).2), hx_inj 3 4 (by decide),
    hne_SelZ (xs 3) z2 hz2Z, hne_RL _ (hMRows (hSelM (xs 3).2)) t (hTLabs htT), hne_SelZ (xs 3) z1 hz1Z⟩,
    ⟨hne_LR _ (hVLabs (ys 3).2) _ (hMRows (hSelM (xs 4).2)), hne_LR _ (hVLabs (ys 3).2) z2 hz2R,
    hne_Vt (ys 3), hne_LR _ (hVLabs (ys 3).2) z1 hz1R⟩,
    ⟨hne_SelZ (xs 4) z2 hz2Z, hne_RL _ (hMRows (hSelM (xs 4).2)) t (hTLabs htT), hne_SelZ (xs 4) z1 hz1Z⟩,
    ⟨hne_RL z2 hz2R t (hTLabs htT), hz12.symm⟩,
    ⟨hne_LR t (hTLabs htT) z1 hz1R, by simp⟩⟩

/-- Lightweight adjacency chain predicate on lists (avoids deprecated `List.Chain'`). -/
private def AdjChain {V : Type*} (G : SimpleGraph V) : List V → Prop
  | [] => True
  | [_] => True
  | a :: b :: t => G.Adj a b ∧ AdjChain G (b :: t)

private lemma adjChain_append_join {V : Type*} {G : SimpleGraph V} {l1 l2 : List V} {a : V}
    (h1 : AdjChain G (l1 ++ [a])) (h2 : AdjChain G (a :: l2)) :
    AdjChain G (l1 ++ a :: l2) := by
  induction l1 with
  | nil => exact h2
  | cons x xs ih =>
    cases xs with
    | nil => exact ⟨h1.1, h2⟩
    | cons y ys => exact ⟨h1.1, ih h1.2⟩

private lemma adjChain_getElem {V : Type*} {G : SimpleGraph V} :
    ∀ (l : List V), AdjChain G l → ∀ (i : ℕ) (hi : i + 1 < l.length),
      G.Adj (l[i]'(by omega)) (l[i + 1]'hi)
  | [], _, i, hi => by simp at hi
  | [_], _, i, hi => by simp at hi
  | a :: b :: t, hch, 0, _ => hch.1
  | _ :: b :: t, hch, i + 1, hi => adjChain_getElem (b :: t) hch.2 i (by simpa using hi)

/-- Expanding a 7-vertex cycle `v : Fin 7 → V` by inserting 5 vertices across gaps (`ins : Fin 7 → List V`)
    yields `cycleGraph 12 ⊑ G`. -/
private lemma cycle12_of_7cycle_expand {V : Type*} {G : SimpleGraph V}
    (v : Fin 7 → V) (ins : Fin 7 → List V)
    (hlen : ((v 0 :: ins 0) ++ (v 1 :: ins 1) ++ (v 2 :: ins 2) ++ (v 3 :: ins 3) ++
      (v 4 :: ins 4) ++ (v 5 :: ins 5) ++ (v 6 :: ins 6)).length = 12)
    (hnodup : ((v 0 :: ins 0) ++ (v 1 :: ins 1) ++ (v 2 :: ins 2) ++ (v 3 :: ins 3) ++
      (v 4 :: ins 4) ++ (v 5 :: ins 5) ++ (v 6 :: ins 6)).Nodup)
    (hgap : ∀ k : Fin 7, AdjChain G ((v k :: ins k) ++ [v ⟨(k.val + 1) % 7, Nat.mod_lt _ (by decide)⟩])) :
    cycleGraph 12 ⊑ G := by
  let b0 := v 0 :: ins 0
  let b1 := v 1 :: ins 1
  let b2 := v 2 :: ins 2
  let b3 := v 3 :: ins 3
  let b4 := v 4 :: ins 4
  let b5 := v 5 :: ins 5
  let b6 := v 6 :: ins 6
  set L := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6
  have hLlen : L.length = 12 := hlen
  have hchain : AdjChain G (L ++ [v 0]) := by
    have c6 : AdjChain G (b6 ++ [v 0]) := hgap 6
    have c5 : AdjChain G (b5 ++ b6 ++ [v 0]) := by
      rw [List.append_assoc]; exact adjChain_append_join (hgap 5) c6
    have c4 : AdjChain G (b4 ++ b5 ++ b6 ++ [v 0]) := by
      have h : b4 ++ b5 ++ b6 ++ [v 0] = b4 ++ (b5 ++ b6 ++ [v 0]) := by simp [List.append_assoc]
      rw [h]; exact adjChain_append_join (hgap 4) (by simpa [b5, List.cons_append] using c5)
    have c3 : AdjChain G (b3 ++ b4 ++ b5 ++ b6 ++ [v 0]) := by
      have h : b3 ++ b4 ++ b5 ++ b6 ++ [v 0] = b3 ++ (b4 ++ b5 ++ b6 ++ [v 0]) := by simp [List.append_assoc]
      rw [h]; exact adjChain_append_join (hgap 3) (by simpa [b4, List.cons_append] using c4)
    have c2 : AdjChain G (b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ [v 0]) := by
      have h : b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ [v 0] = b2 ++ (b3 ++ b4 ++ b5 ++ b6 ++ [v 0]) := by simp [List.append_assoc]
      rw [h]; exact adjChain_append_join (hgap 2) (by simpa [b3, List.cons_append] using c3)
    have c1 : AdjChain G (b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ [v 0]) := by
      have h : b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ [v 0] = b1 ++ (b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ [v 0]) := by simp [List.append_assoc]
      rw [h]; exact adjChain_append_join (hgap 1) (by simpa [b2, List.cons_append] using c2)
    have h : L ++ [v 0] = b0 ++ (b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ [v 0]) := by simp [L, List.append_assoc]
    rw [h]; exact adjChain_append_join (hgap 0) (by simpa [b1, List.cons_append] using c1)
  have hL0 : L[0]'(by omega) = v 0 := by simp [L, b0]
  refine (cycle_copy_iff_mod (L := 12) (by decide) G).mpr ⟨fun i : Fin 12 => L[i.val]'(by omega), ?_, ?_⟩
  · intro i j hEq; exact Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp hEq)
  · intro i
    have hch := adjChain_getElem (L ++ [v 0]) hchain i.val (by simp [hLlen]; omega)
    by_cases hi11 : i.val < 11
    · have hmod : (i.val + 1) % 12 = i.val + 1 := Nat.mod_eq_of_lt (by omega)
      simp only [hmod]
      simpa [List.getElem_append_left (by omega : i.val < L.length),
        List.getElem_append_left (by omega : i.val + 1 < L.length)] using hch
    · have hi : i.val = 11 := by have := i.isLt; omega
      have hmod : (i.val + 1) % 12 = 0 := by rw [hi]
      simp only [hmod, hL0]
      have hl : (L ++ [v 0])[i.val]'(by simp [hLlen]; omega) = L[i.val]'(by omega) :=
        List.getElem_append_left (by omega)
      have hr : (L ++ [v 0])[i.val + 1]'(by simp [hLlen]; omega) = v 0 := by
        rw [List.getElem_append_right (by omega)]; simp [hi, hLlen]
      rw [hl, hr] at hch; exact hch

/-- **Common Surviving Seven-Row Finish (Paper §11.3 line 3800):**
    Given `D7 ⊆ K` (`|D7| = 7`, `edgeCountIn B D7 <= 1`, `2 <= |D7 ∩ J|`), ties `J` (`5 <= |J|`),
    distinct labels `p, h, q1, q2 ∈ Labs` with `D7` full red to `{q1, q2}` and `J` full red to `{p, h, q1, q2}`,
    and either a fresh red center `x_red` (Mode `x = 2`) or a deleted row `u_del` red to `{q1, q2}` (Mode `x <= 1`),
    derive `False` (red `C_{12}`). -/
private lemma surviving_seven_row_finish {V : Type*} [Fintype V] [DecidableEq V]
    {R B : SimpleGraph V} {Labs Rows K : Finset V}
    (ctx : AugCtx R B Labs Rows K)
    {D7 J : Finset V} (hD7K : D7 ⊆ K) (hD7c : D7.card = 7) (hB1 : edgeCountIn B D7 ≤ 1)
    (hJRows : J ⊆ Rows) (hJ5 : 5 ≤ J.card) (hD7J2 : 2 ≤ (D7 ∩ J).card)
    {p h q1 q2 : V} (hpL : p ∈ Labs) (hhL : h ∈ Labs) (hq1L : q1 ∈ Labs) (hq2L : q2 ∈ Labs)
    (hph : p ≠ h) (hpq1 : p ≠ q1) (hpq2 : p ≠ q2) (hhq1 : h ≠ q1) (hhq2 : h ≠ q2) (hq12 : q1 ≠ q2)
    (hD7_q1 : ∀ x ∈ D7, R.Adj x q1) (hD7_q2 : ∀ x ∈ D7, R.Adj x q2)
    (hJ_p : ∀ j ∈ J, R.Adj j p) (hJ_h : ∀ j ∈ J, R.Adj j h)
    (hmode : (∃ x_red ∈ Rows \ D7, ∀ y ∈ D7, R.Adj x_red y) ∨
      (∃ u_del ∈ Rows \ D7, R.Adj u_del q1 ∧ R.Adj u_del q2)) :
    False := by
  -- At most one unordered pair of distinct vertices in `D7` can fail `R.Adj`!
  have huniq_bad : ∀ a1 b1 a2 b2 : V, a1 ∈ D7 → b1 ∈ D7 → a2 ∈ D7 → b2 ∈ D7 →
      a1 ≠ b1 → a2 ≠ b2 → ¬ R.Adj a1 b1 → ¬ R.Adj a2 b2 → ({a1, b1} : Finset V) = {a2, b2} := by
    intro a1 b1 a2 b2 ha1 hb1 ha2 hb2 h1 h2 hnr1 hnr2
    by_contra hne
    have hB1' : B.Adj a1 b1 := (ctx.hK a1 (hD7K ha1) b1 (hD7K hb1) h1).resolve_left hnr1
    have hB2' : B.Adj a2 b2 := (ctx.hK a2 (hD7K ha2) b2 (hD7K hb2) h2).resolve_left hnr2
    have h4 : 4 ≤ orderedEdgesIn B D7 := by
      let S4 : Finset (V × V) := {(a1, b1), (b1, a1), (a2, b2), (b2, a2)}
      have hsub : S4 ⊆ (D7 ×ˢ D7).filter fun e => B.Adj e.1 e.2 := by
        intro e he; simp only [S4, mem_insert, mem_singleton] at he
        rcases he with rfl | rfl | rfl | rfl
        · exact mem_filter.mpr ⟨mem_product.mpr ⟨ha1, hb1⟩, hB1'⟩
        · exact mem_filter.mpr ⟨mem_product.mpr ⟨hb1, ha1⟩, hB1'.symm⟩
        · exact mem_filter.mpr ⟨mem_product.mpr ⟨ha2, hb2⟩, hB2'⟩
        · exact mem_filter.mpr ⟨mem_product.mpr ⟨hb2, ha2⟩, hB2'.symm⟩
      have hne_pair : ∀ x y z w : V, ({x, y} : Finset V) ≠ {z, w} → (x, y) ≠ (z, w) ∧ (x, y) ≠ (w, z) := fun x y z w h =>
        ⟨fun he => by cases he; exact h rfl, fun he => by cases he; exact h (Finset.pair_comm _ _)⟩
      have hn1 := hne_pair a1 b1 a2 b2 hne
      have hn2 := hne_pair b1 a1 a2 b2 (by rw [Finset.pair_comm]; exact hne)
      have hc4 : S4.card = 4 := by
        rw [card_insert_of_notMem (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨fun he => h1 (Prod.mk.inj he).1, hn1.1, hn1.2⟩),
          card_insert_of_notMem (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨hn2.1, hn2.2⟩),
          card_pair (fun he => h2 (Prod.mk.inj he).1)]
      exact hc4 ▸ card_le_card hsub
    have h2e := two_mul_edgeCountIn B D7; omega
  -- Helper: given an injection `v : Fin 7 → V` into `D7`, at most ONE gap `k : Fin 7` fails `R.Adj (v k) (v ((k+1)%7))`!
  have hgap_uniq : ∀ (v : Fin 7 → V), Function.Injective v → (∀ k, v k ∈ D7) →
      ∀ k1 k2 : Fin 7, ¬ R.Adj (v k1) (v ⟨(k1.val + 1) % 7, Nat.mod_lt _ (by decide)⟩) →
      ¬ R.Adj (v k2) (v ⟨(k2.val + 1) % 7, Nat.mod_lt _ (by decide)⟩) → k1 = k2 := by
    intro v hv hvD k1 k2 h1 h2
    let n1 : Fin 7 := ⟨(k1.val + 1) % 7, Nat.mod_lt _ (by decide)⟩
    let n2 : Fin 7 := ⟨(k2.val + 1) % 7, Nat.mod_lt _ (by decide)⟩
    have hkn1 : v k1 ≠ v n1 := fun h => by have := congrArg Fin.val (hv h); dsimp only [n1] at this; have := k1.isLt; omega
    have hkn2 : v k2 ≠ v n2 := fun h => by have := congrArg Fin.val (hv h); dsimp only [n2] at this; have := k2.isLt; omega
    have hEq := huniq_bad (v k1) (v n1) (v k2) (v n2) (hvD k1) (hvD n1) (hvD k2) (hvD n2) hkn1 hkn2 h1 h2
    have hm1 : v k1 ∈ ({v k2, v n2} : Finset V) := by rw [← hEq]; exact mem_insert_self _ _
    have hm2 : v n1 ∈ ({v k2, v n2} : Finset V) := by rw [← hEq]; exact mem_insert_of_mem (mem_singleton_self _)
    simp only [mem_insert, mem_singleton] at hm1 hm2
    rcases hm1 with ha | ha <;> rcases hm2 with hb | hb
    · exact hv ha
    · exact hv ha
    · exfalso
      have e1 := congrArg Fin.val (hv ha); have e2 := congrArg Fin.val (hv hb)
      dsimp only [n1, n2] at e1 e2; have := k1.isLt; have := k2.isLt; omega
    · exfalso
      have e1 := congrArg Fin.val (hv ha); have e2 := congrArg Fin.val (hv hb)
      dsimp only [n1, n2] at e1 e2; have := k1.isLt; have := k2.isLt; omega
  have hne_LR : ∀ a ∈ Labs, ∀ r ∈ Rows, a ≠ r := fun a ha r hr h => Finset.disjoint_left.mp ctx.hdisj ha (h ▸ hr)
  have hne_RL : ∀ r ∈ Rows, ∀ a ∈ Labs, r ≠ a := fun r hr a ha => (hne_LR a ha r hr).symm
  -- Helper: prove `Nodup` of `b0 ++ ... ++ b6` when `v : Fin 7 → V` is injective into `D7` and `ins` holds 5 distinct vertices outside `D7`!
  have hnodup_of_blocks : ∀ (v : Fin 7 → V) (ins : Fin 7 → List V),
      Function.Injective v → (∀ k, v k ∈ D7) →
      (ins 0 ++ ins 1 ++ ins 2 ++ ins 3 ++ ins 4 ++ ins 5 ++ ins 6).Nodup →
      (∀ k, ∀ w ∈ ins k, w ∉ D7) →
      ((v 0 :: ins 0) ++ (v 1 :: ins 1) ++ (v 2 :: ins 2) ++ (v 3 :: ins 3) ++
        (v 4 :: ins 4) ++ (v 5 :: ins 5) ++ (v 6 :: ins 6)).Nodup := by
    intro v ins hv hvD hndI hout
    let L := (v 0 :: ins 0) ++ (v 1 :: ins 1) ++ (v 2 :: ins 2) ++ (v 3 :: ins 3) ++
      (v 4 :: ins 4) ++ (v 5 :: ins 5) ++ (v 6 :: ins 6)
    have hperm : L.Perm ([v 0, v 1, v 2, v 3, v 4, v 5, v 6] ++
        (ins 0 ++ ins 1 ++ ins 2 ++ ins 3 ++ ins 4 ++ ins 5 ++ ins 6)) := by
      rw [List.perm_iff_count]
      intro x
      simp only [L, List.count_append, List.count_cons, List.count_nil]
      ring
    rw [hperm.nodup_iff, List.nodup_append]
    refine ⟨?_, hndI, fun x hxV y hyI hxy => by
      subst hxy
      have hxD : x ∈ D7 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hxV
        rcases hxV with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact hvD _
      simp only [List.mem_append] at hyI
      rcases hyI with (((((h | h) | h) | h) | h) | h) | h <;> exact hout _ x h hxD⟩
    change ((List.finRange 7).map v).Nodup
    exact (List.nodup_map_iff hv).mpr (List.nodup_finRange 7)
  apply ctx.hnoR
  by_cases hfresh : (J \ D7).Nonempty
  · -- **Case F1: fresh tie `j_fresh ∈ J \ D7` exists!**
    obtain ⟨jf, hjf⟩ := hfresh
    have hjfJ : jf ∈ J := (mem_sdiff.mp hjf).1
    have hjfD : jf ∉ D7 := (mem_sdiff.mp hjf).2
    obtain ⟨a0, ha0, a1, ha1, ha01⟩ := Finset.one_lt_card.mp (by omega : 1 < (D7 ∩ J).card)
    have hrem5 : (D7 \ {a0, a1}).card = 5 := by
      rw [card_sdiff_of_subset (insert_subset (mem_inter.mp ha0).1 (singleton_subset_iff.mpr (mem_inter.mp ha1).1)),
        hD7c, card_pair ha01]
    let eRem : Fin 5 ≃ ↥(D7 \ {a0, a1}) := ((D7 \ {a0, a1}).equivFinOfCardEq hrem5).symm
    let v : Fin 7 → V := fun k =>
      if h0 : k.val = 0 then a0 else if h1 : k.val = 1 then a1 else (eRem ⟨k.val - 2, by have := k.isLt; omega⟩).1
    have hv_inj : Function.Injective v := fun i j hEq => by
      dsimp only [v] at hEq; split_ifs at hEq with i0 j0 j1 j0' i1 j1'
      · exact Fin.ext (by omega)
      · exact (ha01 hEq).elim
      · exact ((mem_sdiff.mp (eRem _).2).2 (by rw [← hEq]; exact mem_insert_self a0 {a1})).elim
      · exact (ha01 hEq.symm).elim
      · exact Fin.ext (by omega)
      · exact ((mem_sdiff.mp (eRem _).2).2 (by rw [← hEq]; exact mem_insert_of_mem (mem_singleton_self a1))).elim
      · exact ((mem_sdiff.mp (eRem _).2).2 (by rw [hEq]; exact mem_insert_self a0 {a1})).elim
      · exact ((mem_sdiff.mp (eRem _).2).2 (by rw [hEq]; exact mem_insert_of_mem (mem_singleton_self a1))).elim
      · have := congrArg Fin.val (eRem.injective (Subtype.ext hEq)); dsimp only at this; exact Fin.ext (by omega)
    have hvD : ∀ k : Fin 7, v k ∈ D7 := fun k => by
      dsimp only [v]; split_ifs
      · exact (mem_inter.mp ha0).1
      · exact (mem_inter.mp ha1).1
      · exact (mem_sdiff.mp (eRem _).2).1
    -- Pick two distinct gaps `g1, g2 ∈ {1..6}` covering any bad gap in `{1..6}`!
    have hex_g : ∃ g1 g2 : Fin 7, g1.val ≠ 0 ∧ g2.val ≠ 0 ∧ g1 ≠ g2 ∧
        ∀ k : Fin 7, k.val ≠ 0 → k ≠ g1 → k ≠ g2 → R.Adj (v k) (v ⟨(k.val + 1) % 7, Nat.mod_lt _ (by decide)⟩) := by
      by_cases hbad : ∃ k0 : Fin 7, k0.val ≠ 0 ∧ ¬ R.Adj (v k0) (v ⟨(k0.val + 1) % 7, Nat.mod_lt _ (by decide)⟩)
      · obtain ⟨k0, hk0ne, hk0bad⟩ := hbad
        let k1 : Fin 7 := if k0 = 1 then 2 else 1
        have hk1ne0 : k1.val ≠ 0 := by dsimp only [k1]; split_ifs <;> decide
        have hk01 : k0 ≠ k1 := by dsimp only [k1]; split_ifs with h <;> intro he <;> simp_all
        refine ⟨k0, k1, hk0ne, hk1ne0, hk01, fun k _ hkg1 _ => ?_⟩
        by_contra hnr; exact hkg1 (hgap_uniq v hv_inj hvD k k0 hnr hk0bad)
      · push Not at hbad
        exact ⟨1, 2, by decide, by decide, by decide, fun k hk0 _ _ => hbad k hk0⟩
    obtain ⟨g1, g2, hg1_ne0, hg2_ne0, hg12, hgood⟩ := hex_g
    let ins : Fin 7 → List V := fun k =>
      if k = 0 then [p, jf, h] else if k = g1 then [q1] else if k = g2 then [q2] else []
    have hg1_ne : g1 ≠ 0 := fun he => hg1_ne0 (congrArg Fin.val he)
    have hg2_ne : g2 ≠ 0 := fun he => hg2_ne0 (congrArg Fin.val he)
    have hsum_fn : ∀ (f : List V → ℕ), f [] = 0 →
        (∑ k : Fin 7, f (ins k)) = f [p, jf, h] + f [q1] + f [q2] := fun f hf0 => by
      rw [← Finset.add_sum_erase _ _ (mem_univ (0 : Fin 7))]
      have hg1_in : g1 ∈ (univ : Finset (Fin 7)).erase 0 := mem_erase.mpr ⟨hg1_ne, mem_univ _⟩
      rw [← Finset.add_sum_erase _ _ hg1_in]
      have hg2_in : g2 ∈ ((univ : Finset (Fin 7)).erase 0).erase g1 :=
        mem_erase.mpr ⟨hg12.symm, mem_erase.mpr ⟨hg2_ne, mem_univ _⟩⟩
      rw [← Finset.add_sum_erase _ _ hg2_in]
      have hzero : ∑ k ∈ (((univ : Finset (Fin 7)).erase 0).erase g1).erase g2, f (ins k) = 0 :=
        Finset.sum_eq_zero fun k hk => by
          have hk2 : k ≠ g2 := (mem_erase.mp hk).1
          have hk1 : k ≠ g1 := (mem_erase.mp (mem_erase.mp hk).2).1
          have hk0 : k ≠ 0 := (mem_erase.mp (mem_erase.mp (mem_erase.mp hk).2).2).1
          simp [ins, hk0, hk1, hk2, hf0]
      rw [hzero]; simp only [ins, ↓reduceIte, hg1_ne, hg2_ne, hg12.symm]; ring
    have hsum7 : ∀ (g : Fin 7 → ℕ), ∑ k : Fin 7, g k = g 0 + g 1 + g 2 + g 3 + g 4 + g 5 + g 6 := fun g => by
      have hu7 : (univ : Finset (Fin 7)) = {0, 1, 2, 3, 4, 5, 6} := by decide
      rw [hu7]; simp only [Finset.sum_insert, Finset.sum_singleton, mem_insert, mem_singleton,
        Fin.reduceEq, or_self, not_false_eq_true]; ring
    have hlen : ((v 0 :: ins 0) ++ (v 1 :: ins 1) ++ (v 2 :: ins 2) ++ (v 3 :: ins 3) ++
        (v 4 :: ins 4) ++ (v 5 :: ins 5) ++ (v 6 :: ins 6)).length = 12 := by
      have hs := hsum_fn List.length rfl
      have hs7 := hsum7 (fun k => (ins k).length)
      simp only [List.length_append, List.length_cons, List.length_nil] at hs ⊢; omega
    have hndI : (ins 0 ++ ins 1 ++ ins 2 ++ ins 3 ++ ins 4 ++ ins 5 ++ ins 6).Nodup := by
      have hperm : (ins 0 ++ ins 1 ++ ins 2 ++ ins 3 ++ ins 4 ++ ins 5 ++ ins 6).Perm [p, jf, h, q1, q2] := by
        rw [List.perm_iff_count]; intro x
        have hs := hsum_fn (fun l => l.count x) rfl
        have hs7 := hsum7 (fun k => (ins k).count x)
        simp only [List.count_append, List.count_cons, List.count_nil] at hs ⊢; omega
      rw [hperm.nodup_iff]
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
      exact ⟨⟨hne_LR p hpL jf (hJRows hjfJ), hph, hpq1, hpq2⟩,
        ⟨hne_RL jf (hJRows hjfJ) h hhL, hne_RL jf (hJRows hjfJ) q1 hq1L, hne_RL jf (hJRows hjfJ) q2 hq2L⟩,
        ⟨hhq1, hhq2⟩, ⟨hq12, by simp⟩⟩
    refine cycle12_of_7cycle_expand v ins hlen (hnodup_of_blocks v ins hv_inj hvD hndI fun k w hw => by
      dsimp only [ins] at hw; split_ifs at hw <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      · rcases hw with rfl | rfl | rfl
        · exact fun hm => Finset.disjoint_left.mp ctx.hdisj hpL (ctx.hKRows (hD7K hm))
        · exact hjfD
        · exact fun hm => Finset.disjoint_left.mp ctx.hdisj hhL (ctx.hKRows (hD7K hm))
      · subst hw; exact fun hm => Finset.disjoint_left.mp ctx.hdisj hq1L (ctx.hKRows (hD7K hm))
      · subst hw; exact fun hm => Finset.disjoint_left.mp ctx.hdisj hq2L (ctx.hKRows (hD7K hm))) fun k => ?_
    dsimp only [ins]; split_ifs with hk0 hkg1 hkg2
    · subst hk0
      exact ⟨hJ_p a0 (mem_inter.mp ha0).2, (hJ_p jf hjfJ).symm, hJ_h jf hjfJ, (hJ_h a1 (mem_inter.mp ha1).2).symm, trivial⟩
    · exact ⟨hD7_q1 _ (hvD k), (hD7_q1 _ (hvD _)).symm, trivial⟩
    · exact ⟨hD7_q2 _ (hvD k), (hD7_q2 _ (hvD _)).symm, trivial⟩
    · exact ⟨hgood k (fun h => hk0 (Fin.ext h)) hkg1 hkg2, trivial⟩
  · -- **Case F2: `J ⊆ D7`, so `|D7 ∩ J| >= 5 >= 3`!**
    rw [Finset.not_nonempty_iff_eq_empty, sdiff_eq_empty_iff_subset] at hfresh
    have hD7J3 : 3 ≤ (D7 ∩ J).card := by
      rw [Finset.inter_eq_right.mpr hfresh]; omega
    obtain ⟨J3, hJ3sub, hJ3c⟩ := exists_subset_card_eq hD7J3
    obtain ⟨a0, a1, a2, ha01, ha02, ha12, hJ3eq⟩ := Finset.card_eq_three.mp hJ3c
    have ha0 : a0 ∈ D7 ∩ J := hJ3sub (hJ3eq ▸ by simp)
    have ha1 : a1 ∈ D7 ∩ J := hJ3sub (hJ3eq ▸ by simp)
    have ha2 : a2 ∈ D7 ∩ J := hJ3sub (hJ3eq ▸ by simp)
    have hrem4 : (D7 \ {a0, a1, a2}).card = 4 := by
      have hsub3 : ({a0, a1, a2} : Finset V) ⊆ D7 := by
        intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> exact (mem_inter.mp (by assumption)).1
      rw [card_sdiff_of_subset hsub3, hD7c, ← hJ3eq, hJ3c]
    let eRem : Fin 4 ≃ ↥(D7 \ {a0, a1, a2}) := ((D7 \ {a0, a1, a2}).equivFinOfCardEq hrem4).symm
    let v : Fin 7 → V := fun k =>
      if h0 : k.val = 0 then a0 else if h1 : k.val = 1 then a1 else if h2 : k.val = 2 then a2
      else (eRem ⟨k.val - 3, by have := k.isLt; omega⟩).1
    have hv_inj : Function.Injective v := fun i j hEq => by
      dsimp only [v] at hEq; split_ifs at hEq
      · exact Fin.ext (by omega)
      · exact (ha01 hEq).elim
      · exact (ha02 hEq).elim
      · exact ((mem_sdiff.mp (eRem _).2).2 (by rw [← hEq]; simp)).elim
      · exact (ha01 hEq.symm).elim
      · exact Fin.ext (by omega)
      · exact (ha12 hEq).elim
      · exact ((mem_sdiff.mp (eRem _).2).2 (by rw [← hEq]; simp)).elim
      · exact (ha02 hEq.symm).elim
      · exact (ha12 hEq.symm).elim
      · exact Fin.ext (by omega)
      · exact ((mem_sdiff.mp (eRem _).2).2 (by rw [← hEq]; simp)).elim
      · exact ((mem_sdiff.mp (eRem _).2).2 (by rw [hEq]; simp)).elim
      · exact ((mem_sdiff.mp (eRem _).2).2 (by rw [hEq]; simp)).elim
      · exact ((mem_sdiff.mp (eRem _).2).2 (by rw [hEq]; simp)).elim
      · have := congrArg Fin.val (eRem.injective (Subtype.ext hEq)); dsimp only at this; exact Fin.ext (by omega)
    have hvD : ∀ k : Fin 7, v k ∈ D7 := fun k => by
      dsimp only [v]; split_ifs
      · exact (mem_inter.mp ha0).1
      · exact (mem_inter.mp ha1).1
      · exact (mem_inter.mp ha2).1
      · exact (mem_sdiff.mp (eRem _).2).1
    -- Pick a gap `g1 ∈ {2..6}` covering any bad gap in `{2..6}`!
    have hex_g1 : ∃ g1 : Fin 7, 2 ≤ g1.val ∧
        ∀ k : Fin 7, 2 ≤ k.val → k ≠ g1 → R.Adj (v k) (v ⟨(k.val + 1) % 7, Nat.mod_lt _ (by decide)⟩) := by
      by_cases hbad : ∃ k0 : Fin 7, 2 ≤ k0.val ∧ ¬ R.Adj (v k0) (v ⟨(k0.val + 1) % 7, Nat.mod_lt _ (by decide)⟩)
      · obtain ⟨k0, hk0ge, hk0bad⟩ := hbad
        refine ⟨k0, hk0ge, fun k _ hne => ?_⟩
        by_contra hnr; exact hne (hgap_uniq v hv_inj hvD k k0 hnr hk0bad)
      · push Not at hbad
        exact ⟨2, by decide, fun k hk2 _ => hbad k hk2⟩
    obtain ⟨g1, hg1ge, hgood1⟩ := hex_g1
    have hg1_ne0 : g1 ≠ 0 := fun h => by have := congrArg Fin.val h; omega
    have hg1_ne1 : g1 ≠ 1 := fun h => by have := congrArg Fin.val h; omega
    rcases hmode with ⟨xr, hxr, hxr_red⟩ | ⟨ud, hud, hud_q1, hud_q2⟩
    · -- **Mode `x = 2`:** insert `[p]` at `0`, `[h]` at `1`, `[xr]` at `g1`, `[q1]` at `g2`, `[q2]` at `g3`!
      have hrem_g : 2 ≤ (((univ : Finset (Fin 7)).filter fun k : Fin 7 => 2 ≤ k.val).erase g1).card := by
        have hge5 : ((univ : Finset (Fin 7)).filter fun k : Fin 7 => 2 ≤ k.val).card = 5 := by decide
        rw [card_erase_of_mem (mem_filter.mpr ⟨mem_univ g1, hg1ge⟩), hge5]; omega
      obtain ⟨g2, hg2e, g3, hg3e, hg23⟩ := Finset.one_lt_card.mp (by omega : 1 < (((univ : Finset (Fin 7)).filter fun k : Fin 7 => 2 ≤ k.val).erase g1).card)
      have hg2_ne1 : g2 ≠ g1 := (mem_erase.mp hg2e).1
      have hg3_ne1 : g3 ≠ g1 := (mem_erase.mp hg3e).1
      have hg2ge : 2 ≤ g2.val := (mem_filter.mp (mem_erase.mp hg2e).2).2
      have hg3ge : 2 ≤ g3.val := (mem_filter.mp (mem_erase.mp hg3e).2).2
      have hg2_ne0 : g2 ≠ 0 := fun h => by have := congrArg Fin.val h; omega
      have hg2_ne1' : g2 ≠ 1 := fun h => by have := congrArg Fin.val h; omega
      have hg3_ne0 : g3 ≠ 0 := fun h => by have := congrArg Fin.val h; omega
      have hg3_ne1' : g3 ≠ 1 := fun h => by have := congrArg Fin.val h; omega
      let ins : Fin 7 → List V := fun k =>
        if k = 0 then [p] else if k = 1 then [h] else if k = g1 then [xr]
        else if k = g2 then [q1] else if k = g3 then [q2] else []
      have hsum_fn : ∀ (f : List V → ℕ), f [] = 0 →
          (∑ k : Fin 7, f (ins k)) = f [p] + f [h] + f [xr] + f [q1] + f [q2] := fun f hf0 => by
        rw [← Finset.add_sum_erase _ _ (mem_univ (0 : Fin 7))]
        have h1_in : (1 : Fin 7) ∈ (univ : Finset (Fin 7)).erase 0 := by decide
        rw [← Finset.add_sum_erase _ _ h1_in]
        have hg1_in : g1 ∈ ((univ : Finset (Fin 7)).erase 0).erase 1 :=
          mem_erase.mpr ⟨hg1_ne1, mem_erase.mpr ⟨hg1_ne0, mem_univ _⟩⟩
        rw [← Finset.add_sum_erase _ _ hg1_in]
        have hg2_in : g2 ∈ (((univ : Finset (Fin 7)).erase 0).erase 1).erase g1 :=
          mem_erase.mpr ⟨hg2_ne1, mem_erase.mpr ⟨hg2_ne1', mem_erase.mpr ⟨hg2_ne0, mem_univ _⟩⟩⟩
        rw [← Finset.add_sum_erase _ _ hg2_in]
        have hg3_in : g3 ∈ ((((univ : Finset (Fin 7)).erase 0).erase 1).erase g1).erase g2 :=
          mem_erase.mpr ⟨hg23.symm, mem_erase.mpr ⟨hg3_ne1, mem_erase.mpr ⟨hg3_ne1', mem_erase.mpr ⟨hg3_ne0, mem_univ _⟩⟩⟩⟩
        rw [← Finset.add_sum_erase _ _ hg3_in]
        have hzero : ∑ k ∈ (((((univ : Finset (Fin 7)).erase 0).erase 1).erase g1).erase g2).erase g3, f (ins k) = 0 :=
          Finset.sum_eq_zero fun k hk => by
            have hk3 : k ≠ g3 := (mem_erase.mp hk).1
            have hk2 : k ≠ g2 := (mem_erase.mp (mem_erase.mp hk).2).1
            have hk1 : k ≠ g1 := (mem_erase.mp (mem_erase.mp (mem_erase.mp hk).2).2).1
            have hk_1 : k ≠ 1 := (mem_erase.mp (mem_erase.mp (mem_erase.mp (mem_erase.mp hk).2).2).2).1
            have hk_0 : k ≠ 0 := (mem_erase.mp (mem_erase.mp (mem_erase.mp (mem_erase.mp (mem_erase.mp hk).2).2).2).2).1
            simp [ins, hk_0, hk_1, hk1, hk2, hk3, hf0]
        rw [hzero]; simp only [ins, ↓reduceIte, show (1 : Fin 7) ≠ 0 by decide, hg1_ne0, hg1_ne1,
          hg2_ne0, hg2_ne1', hg2_ne1, hg3_ne0, hg3_ne1', hg3_ne1, hg23.symm]; ring
      have hsum7 : ∀ (g : Fin 7 → ℕ), ∑ k : Fin 7, g k = g 0 + g 1 + g 2 + g 3 + g 4 + g 5 + g 6 := fun g => by
        have hu7 : (univ : Finset (Fin 7)) = {0, 1, 2, 3, 4, 5, 6} := by decide
        rw [hu7]; simp only [Finset.sum_insert, Finset.sum_singleton, mem_insert, mem_singleton,
          Fin.reduceEq, or_self, not_false_eq_true]; ring
      have hlen : ((v 0 :: ins 0) ++ (v 1 :: ins 1) ++ (v 2 :: ins 2) ++ (v 3 :: ins 3) ++
          (v 4 :: ins 4) ++ (v 5 :: ins 5) ++ (v 6 :: ins 6)).length = 12 := by
        have hs := hsum_fn List.length rfl
        have hs7 := hsum7 (fun k => (ins k).length)
        simp only [List.length_append, List.length_cons, List.length_nil] at hs ⊢; omega
      have hndI : (ins 0 ++ ins 1 ++ ins 2 ++ ins 3 ++ ins 4 ++ ins 5 ++ ins 6).Nodup := by
        have hperm : (ins 0 ++ ins 1 ++ ins 2 ++ ins 3 ++ ins 4 ++ ins 5 ++ ins 6).Perm [p, h, xr, q1, q2] := by
          rw [List.perm_iff_count]; intro x
          have hs := hsum_fn (fun l => l.count x) rfl
          have hs7 := hsum7 (fun k => (ins k).count x)
          simp only [List.count_append, List.count_cons, List.count_nil] at hs ⊢; omega
        rw [hperm.nodup_iff]
        have hxrR : xr ∈ Rows := (mem_sdiff.mp hxr).1
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
        exact ⟨⟨hph, hne_LR p hpL xr hxrR, hpq1, hpq2⟩,
          ⟨hne_LR h hhL xr hxrR, hhq1, hhq2⟩,
          ⟨hne_RL xr hxrR q1 hq1L, hne_RL xr hxrR q2 hq2L⟩, ⟨hq12, by simp⟩⟩
      refine cycle12_of_7cycle_expand v ins hlen (hnodup_of_blocks v ins hv_inj hvD hndI fun k w hw => by
        dsimp only [ins] at hw; split_ifs at hw <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        · subst hw; exact fun hm => Finset.disjoint_left.mp ctx.hdisj hpL (ctx.hKRows (hD7K hm))
        · subst hw; exact fun hm => Finset.disjoint_left.mp ctx.hdisj hhL (ctx.hKRows (hD7K hm))
        · subst hw; exact (mem_sdiff.mp hxr).2
        · subst hw; exact fun hm => Finset.disjoint_left.mp ctx.hdisj hq1L (ctx.hKRows (hD7K hm))
        · subst hw; exact fun hm => Finset.disjoint_left.mp ctx.hdisj hq2L (ctx.hKRows (hD7K hm))) fun k => ?_
      dsimp only [ins]; split_ifs with hk0 hk1 hkg1 hkg2 hkg3
      · subst hk0; exact ⟨hJ_p a0 (mem_inter.mp ha0).2, (hJ_p a1 (mem_inter.mp ha1).2).symm, trivial⟩
      · subst hk1; exact ⟨hJ_h a1 (mem_inter.mp ha1).2, (hJ_h a2 (mem_inter.mp ha2).2).symm, trivial⟩
      · exact ⟨(hxr_red _ (hvD k)).symm, hxr_red _ (hvD _), trivial⟩
      · exact ⟨hD7_q1 _ (hvD k), (hD7_q1 _ (hvD _)).symm, trivial⟩
      · exact ⟨hD7_q2 _ (hvD k), (hD7_q2 _ (hvD _)).symm, trivial⟩
      · have hk2 : 2 ≤ k.val := by
          by_contra hlt; have : k.val = 0 ∨ k.val = 1 := by omega
          rcases this with h0 | h1
          · exact hk0 (Fin.ext h0)
          · exact hk1 (Fin.ext h1)
        exact ⟨hgood1 k hk2 hkg1, trivial⟩
    · -- **Mode `x <= 1`:** insert `[p]` at `0`, `[h]` at `1`, `[q1, ud, q2]` at `g1`!
      let ins : Fin 7 → List V := fun k =>
        if k = 0 then [p] else if k = 1 then [h] else if k = g1 then [q1, ud, q2] else []
      have hsum_fn : ∀ (f : List V → ℕ), f [] = 0 →
          (∑ k : Fin 7, f (ins k)) = f [p] + f [h] + f [q1, ud, q2] := fun f hf0 => by
        rw [← Finset.add_sum_erase _ _ (mem_univ (0 : Fin 7))]
        have h1_in : (1 : Fin 7) ∈ (univ : Finset (Fin 7)).erase 0 := by decide
        rw [← Finset.add_sum_erase _ _ h1_in]
        have hg1_in : g1 ∈ ((univ : Finset (Fin 7)).erase 0).erase 1 :=
          mem_erase.mpr ⟨hg1_ne1, mem_erase.mpr ⟨hg1_ne0, mem_univ _⟩⟩
        rw [← Finset.add_sum_erase _ _ hg1_in]
        have hzero : ∑ k ∈ (((univ : Finset (Fin 7)).erase 0).erase 1).erase g1, f (ins k) = 0 :=
          Finset.sum_eq_zero fun k hk => by
            have hk1 : k ≠ g1 := (mem_erase.mp hk).1
            have hk_1 : k ≠ 1 := (mem_erase.mp (mem_erase.mp hk).2).1
            have hk_0 : k ≠ 0 := (mem_erase.mp (mem_erase.mp (mem_erase.mp hk).2).2).1
            simp [ins, hk_0, hk_1, hk1, hf0]
        rw [hzero]; simp only [ins, ↓reduceIte, show (1 : Fin 7) ≠ 0 by decide, hg1_ne0, hg1_ne1]; ring
      have hsum7 : ∀ (g : Fin 7 → ℕ), ∑ k : Fin 7, g k = g 0 + g 1 + g 2 + g 3 + g 4 + g 5 + g 6 := fun g => by
        have hu7 : (univ : Finset (Fin 7)) = {0, 1, 2, 3, 4, 5, 6} := by decide
        rw [hu7]; simp only [Finset.sum_insert, Finset.sum_singleton, mem_insert, mem_singleton,
          Fin.reduceEq, or_self, not_false_eq_true]; ring
      have hlen : ((v 0 :: ins 0) ++ (v 1 :: ins 1) ++ (v 2 :: ins 2) ++ (v 3 :: ins 3) ++
          (v 4 :: ins 4) ++ (v 5 :: ins 5) ++ (v 6 :: ins 6)).length = 12 := by
        have hs := hsum_fn List.length rfl
        have hs7 := hsum7 (fun k => (ins k).length)
        simp only [List.length_append, List.length_cons, List.length_nil] at hs ⊢; omega
      have hndI : (ins 0 ++ ins 1 ++ ins 2 ++ ins 3 ++ ins 4 ++ ins 5 ++ ins 6).Nodup := by
        have hperm : (ins 0 ++ ins 1 ++ ins 2 ++ ins 3 ++ ins 4 ++ ins 5 ++ ins 6).Perm [p, h, q1, ud, q2] := by
          rw [List.perm_iff_count]; intro x
          have hs := hsum_fn (fun l => l.count x) rfl
          have hs7 := hsum7 (fun k => (ins k).count x)
          simp only [List.count_append, List.count_cons, List.count_nil] at hs ⊢; omega
        rw [hperm.nodup_iff]
        have hudR : ud ∈ Rows := (mem_sdiff.mp hud).1
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
        exact ⟨⟨hph, hpq1, hne_LR p hpL ud hudR, hpq2⟩,
          ⟨hhq1, hne_LR h hhL ud hudR, hhq2⟩,
          ⟨hne_LR q1 hq1L ud hudR, hq12⟩, ⟨hne_RL ud hudR q2 hq2L, by simp⟩⟩
      refine cycle12_of_7cycle_expand v ins hlen (hnodup_of_blocks v ins hv_inj hvD hndI fun k w hw => by
        dsimp only [ins] at hw; split_ifs at hw <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        · subst hw; exact fun hm => Finset.disjoint_left.mp ctx.hdisj hpL (ctx.hKRows (hD7K hm))
        · subst hw; exact fun hm => Finset.disjoint_left.mp ctx.hdisj hhL (ctx.hKRows (hD7K hm))
        · rcases hw with rfl | rfl | rfl
          · exact fun hm => Finset.disjoint_left.mp ctx.hdisj hq1L (ctx.hKRows (hD7K hm))
          · exact (mem_sdiff.mp hud).2
          · exact fun hm => Finset.disjoint_left.mp ctx.hdisj hq2L (ctx.hKRows (hD7K hm))) fun k => ?_
      dsimp only [ins]; split_ifs with hk0 hk1 hkg1
      · subst hk0; exact ⟨hJ_p a0 (mem_inter.mp ha0).2, (hJ_p a1 (mem_inter.mp ha1).2).symm, trivial⟩
      · subst hk1; exact ⟨hJ_h a1 (mem_inter.mp ha1).2, (hJ_h a2 (mem_inter.mp ha2).2).symm, trivial⟩
      · exact ⟨hD7_q1 _ (hvD k), hud_q1.symm, hud_q2, (hD7_q2 _ (hvD _)).symm, trivial⟩
      · have hk2 : 2 ≤ k.val := by
          by_contra hlt; have : k.val = 0 ∨ k.val = 1 := by omega
          rcases this with h0 | h1
          · exact hk0 (Fin.ext h0)
          · exact hk1 (Fin.ext h1)
        exact ⟨hgood1 k hk2 hkg1, trivial⟩

/-- **Subcase `k = 0`, `|Z1| >= 2` with common blue singleton `w0 ∈ W` (Paper §11.3 line 3781):**
    Reuses `aug_core_KH_le_three`, `aug_core_low_label_false`, `extract_five_label_six`, and `aug_five_label_impossible`. -/
private lemma five_strict_k0_z1_w_singleton {V : Type*} [Fintype V] [DecidableEq V]
    {R B : SimpleGraph V} {Labs Rows K : Finset V}
    (ctx : AugCtx R B Labs Rows K)
    {X J Z0 Z1 P Q W : Finset V} {w0 : V}
    (hXRows : X ⊆ Rows) (hX5 : X.card = 5)
    (hZ1Rows : Z1 ⊆ Rows) (hZ1_ge2 : 2 ≤ Z1.card) (hdisj_XZ1 : Disjoint X Z1)
    (hRows_sub : ∀ y ∈ Rows \ (X ∪ Z1), y ∈ J ∪ Z0)
    (hPLabs : P ⊆ Labs) (hP5 : P.card = 5) (hQDef : Q = Labs \ P) (hWSub : W ⊆ P) (hW4 : W.card = 4) (hw0W : w0 ∈ W)
    (hX_P : ∀ x ∈ X, ∀ y ∈ P, R.Adj x y) (hX_Q : ∀ x ∈ X, ∀ q ∈ Q, B.Adj x q)
    (hJ_W : ∀ j ∈ J, ∀ w ∈ W, B.Adj j w) (hZ0_P : ∀ z ∈ Z0, ∀ y ∈ P, B.Adj z y)
    (hZ1_Q : ∀ z ∈ Z1, ∀ q ∈ Q, B.Adj z q) (hZ1_R3 : ∀ z ∈ Z1, ∀ w ∈ W.erase w0, R.Adj z w) :
    False := by
  set H := X ∪ Z1
  have hHRows : H ⊆ Rows := union_subset hXRows hZ1Rows
  have hH7 : 7 ≤ H.card := by rw [card_union_of_disjoint hdisj_XZ1, hX5]; omega
  have hdisj_HP : Disjoint H P := (ctx.hdisj.mono hPLabs hHRows).symm
  -- Helper: red `10`-path via `P` between any `u ≠ v` inside any `Hrem ⊆ H` with `|Hrem| >= 6` and `|Hrem ∩ X| >= 4`!
  have hpath10_in : ∀ (Hrem : Finset V), Hrem ⊆ H → 6 ≤ Hrem.card → 4 ≤ (Hrem ∩ X).card →
      ∀ u ∈ Hrem, ∀ v ∈ Hrem, u ≠ v →
        ∃ Sel ⊆ Hrem, ∃ (hu : u ∈ Sel) (hv : v ∈ Sel),
          HasBipPath (fun (y : P) (x : Sel) => R.Adj x.1 y.1) 5 ⟨u, hu⟩ ⟨v, hv⟩ := by
    intro Hrem hHremH hHrem6 hHremX4 u hu v hv huv
    set A := ({u, v} : Finset V) ∩ X
    have hA_sub : A ⊆ Hrem ∩ X := fun x hx => by
      obtain ⟨huvx, hxX⟩ := mem_inter.mp hx
      simp only [mem_insert, mem_singleton] at huvx
      exact mem_inter.mpr ⟨by rcases huvx with rfl | rfl <;> assumption, hxX⟩
    have hA_le2 : A.card ≤ 2 := (card_le_card inter_subset_left).trans (le_of_eq (card_pair huv))
    have hremX : 4 - A.card ≤ ((Hrem ∩ X) \ A).card := by
      rw [card_sdiff_of_subset hA_sub]; omega
    obtain ⟨Bsub, hBsub, hBcard⟩ := exists_subset_card_eq hremX
    set Base := ({u, v} : Finset V) ∪ Bsub
    have hBaseH : Base ⊆ Hrem := union_subset (insert_subset hu (singleton_subset_iff.mpr hv))
      (hBsub.trans (sdiff_subset.trans inter_subset_left))
    have hdisj_uvB : Disjoint ({u, v} : Finset V) Bsub := Finset.disjoint_left.mpr fun x h1 h2 =>
      (mem_sdiff.mp (hBsub h2)).2 (mem_inter.mpr ⟨h1, (mem_inter.mp (mem_sdiff.mp (hBsub h2)).1).2⟩)
    have hBase_le6 : Base.card ≤ 6 := by rw [card_union_of_disjoint hdisj_uvB, card_pair huv, hBcard]; omega
    have hrem_pad : 6 - Base.card ≤ (Hrem \ Base).card := by rw [card_sdiff_of_subset hBaseH]; omega
    obtain ⟨Pad, hPadsub, hPadc⟩ := exists_subset_card_eq hrem_pad
    set Sel := Base ∪ Pad
    have hSelH : Sel ⊆ Hrem := union_subset hBaseH (hPadsub.trans sdiff_subset)
    have hSel6 : Sel.card = 6 := by
      rw [card_union_of_disjoint (Finset.disjoint_left.mpr fun x h1 h2 => (mem_sdiff.mp (hPadsub h2)).2 h1), hPadc]
      omega
    have huSel : u ∈ Sel := mem_union_left _ (mem_union_left _ (mem_insert_self _ _))
    have hvSel : v ∈ Sel := mem_union_left _ (mem_union_left _ (mem_insert_of_mem (mem_singleton_self _)))
    have hSelX4 : 4 ≤ (Sel ∩ X).card := by
      have hsub : A ∪ Bsub ⊆ Sel ∩ X := union_subset
        (fun x hx => mem_inter.mpr ⟨mem_union_left _ (mem_union_left _ (mem_inter.mp hx).1), (mem_inter.mp hx).2⟩)
        (fun x hx => mem_inter.mpr ⟨mem_union_left _ (mem_union_right _ hx), (mem_inter.mp (mem_sdiff.mp (hBsub hx)).1).2⟩)
      have hdj : Disjoint A Bsub := Finset.disjoint_left.mpr fun x h1 h2 => (mem_sdiff.mp (hBsub h2)).2 h1
      have hc := (card_union_of_disjoint hdj).symm.le.trans (card_le_card hsub); omega
    refine ⟨Sel, hSelH, huSel, hvSel, ?_⟩
    -- Build `HasBipCycle` on `Sel × Option P` with `Fixed = {none}` (`3 + 4 = 7 > 6`), then open at `none`!
    let H0 : Sel → Option P → Prop := fun x c =>
      match c with
      | some y => R.Adj x.1 y.1
      | none => x.1 = u ∨ x.1 = v
    have hcyc : HasBipCycle H0 6 := by
      by_contra hno
      let Fixed : Finset (Option P) := {none}
      obtain ⟨H', hle, _, hno', hcl⟩ := bip_closure_fixed_cols' (k := 6) (by decide)
        (by rw [Fintype.card_coe, hSel6]) (by rw [Fintype.card_option, Fintype.card_coe, hP5]) Fixed H0 hno
      have hfull : ∀ (x : Sel) (y : P), H' x (some y) := fun x y => by
        by_contra hnot
        have hdx3 : 3 ≤ (univ.filter (H' x)).card := by
          have hxR3 : 3 ≤ (P.filter (R.Adj x.1)).card := by
            rcases mem_union.mp (hHremH (hSelH x.2)) with hxX | hxZ1
            · have hall : P.filter (R.Adj x.1) = P := filter_true_of_mem fun a ha => hX_P x.1 hxX a ha
              rw [hall, hP5]; omega
            · have hsub : W.erase w0 ⊆ P.filter (R.Adj x.1) := fun w hw =>
                mem_filter.mpr ⟨hWSub (erase_subset _ _ hw), hZ1_R3 x.1 hxZ1 w hw⟩
              have hc := card_le_card hsub; rw [card_erase_of_mem hw0W, hW4] at hc; exact hc
          exact hxR3.trans (card_le_of_inj' (s := P.filter (R.Adj x.1))
            (fun a => if ha : a ∈ P then some ⟨a, ha⟩ else some y)
            (fun a ha => by
              have haP := (mem_filter.mp ha).1
              simp only [haP, ↓reduceDIte, mem_filter, mem_univ, true_and]; exact hle x (some ⟨a, haP⟩) (mem_filter.mp ha).2)
            (fun a1 ha1 a2 ha2 hEq => by
              have h1 := (mem_filter.mp ha1).1; have h2 := (mem_filter.mp ha2).1
              simp only [h1, h2, ↓reduceDIte, Option.some.injEq, Subtype.mk.injEq] at hEq; exact hEq))
        have hdy4 : 4 ≤ (univ.filter fun z : Sel => H' z (some y)).card :=
          hSelX4.trans (card_le_of_inj' (s := Sel ∩ X)
            (fun z => if hz : z ∈ Sel then ⟨z, hz⟩ else x)
            (fun z hz => by
              have hzS := (mem_inter.mp hz).1; have hzX := (mem_inter.mp hz).2
              simp only [hzS, ↓reduceDIte, mem_filter, mem_univ, true_and]
              exact hle ⟨z, hzS⟩ (some y) (hX_P z hzX y.1 y.2))
            (fun z1 hz1 z2 hz2 hEq => by
              have h1 := (mem_inter.mp hz1).1; have h2 := (mem_inter.mp hz2).1
              simp only [h1, h2, ↓reduceDIte, Subtype.mk.injEq] at hEq; exact hEq))
        have hnotF : some y ∉ Fixed := by simp [Fixed]
        have := hcl x (some y) hnotF hnot; omega
      exact hno' (linear_forest_spanning_cycle' (k := 6) (m := 1) (by decide) hSel6
        (by rw [Fintype.card_option, Fintype.card_coe, hP5]) (isLinearForestPairs_one huSel hvSel huv)
        (fun _ => none) (fun _ _ _ => Subsingleton.elim _ _)
        (fun _ h1 h2 => ⟨hle ⟨u, h1⟩ none (Or.inl rfl), hle ⟨v, h2⟩ none (Or.inr rfl)⟩)
        (fun x c hne => by
          cases c with
          | none => exact (hne 0 rfl).elim
          | some y => exact hfull x y))
    exact bip_cycle_dummy_col_to_path' (m := 5) (by decide) (by rw [Fintype.card_coe, hSel6])
      (by rw [Fintype.card_coe, hP5]) (fun x => by simp only [H0, Subtype.ext_iff]) hcyc
  -- Check the 4 hypotheses of `aug_core_KH_le_three`!
  have hY_B : ∀ y ∈ Rows \ H, 4 ≤ (P.filter (B.Adj y)).card := fun y hy => by
    rcases mem_union.mp (hRows_sub y hy) with hyJ | hyZ0
    · have hsub : W ⊆ P.filter (B.Adj y) := fun w hw => mem_filter.mpr ⟨hWSub hw, hJ_W y hyJ w hw⟩
      exact (le_of_eq hW4.symm).trans (card_le_card hsub)
    · have hall : P.filter (B.Adj y) = P := filter_true_of_mem fun a ha => hZ0_P y hyZ0 a ha
      rw [hall, hP5]; omega
  have hQ_R : ∀ q ∈ Labs \ P, (H.filter (R.Adj q)).card ≤ 1 := fun q hq => by
    have hem : H.filter (R.Adj q) = ∅ := filter_eq_empty_iff.mpr fun x hx hRq => by
      rcases mem_union.mp hx with hxX | hxZ1
      · exact ctx.not_both hRq.symm (hX_Q x hxX q (hQDef.symm ▸ hq))
      · exact ctx.not_both hRq.symm (hZ1_Q x hxZ1 q (hQDef.symm ▸ hq))
    rw [hem, card_empty]; omega
  have hKY_R : ∀ y ∈ K \ H, (H.filter (R.Adj y)).card ≤ 1 := fun y hy => by
    by_contra hgt
    obtain ⟨u, huf, v, hvf, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < (H.filter (R.Adj y)).card)
    have hHX5 : 4 ≤ (H ∩ X).card := by rw [Finset.inter_eq_right.mpr subset_union_left, hX5]; omega
    obtain ⟨Sel, hSelH, huS, hvS, hpath⟩ := hpath10_in H Subset.rfl (by omega) hHX5 u (mem_filter.mp huf).1 v (mem_filter.mp hvf).1 huv
    have hyP : y ∉ P := fun hm => Finset.disjoint_left.mp ctx.hdisj (hPLabs hm) (ctx.hKRows (mem_sdiff.mp hy).1)
    exact ctx.hnoR (bipPath5_close_outside_vertex (hdisj_HP.mono_left hSelH) hpath (fun hm => (mem_sdiff.mp hy).2 (hSelH hm)) hyP
      (mem_filter.mp huf).2 (mem_filter.mp hvf).2)
  have hKH_R : 7 ≤ (K ∩ H).card → ∀ x ∈ K ∩ H, ((K ∩ H).filter (R.Adj x)).card ≤ 2 := fun _ w hw => by
    by_contra hgt
    obtain ⟨u, huf, v, hvf, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < ((K ∩ H).filter (R.Adj w)).card)
    have huw : u ≠ w := (mem_filter.mp huf).2.ne.symm
    have hvw : v ≠ w := (mem_filter.mp hvf).2.ne.symm
    have hHe6 : 6 ≤ (H.erase w).card := by rw [card_erase_of_mem (mem_inter.mp hw).2]; omega
    have hHeX4 : 4 ≤ ((H.erase w) ∩ X).card := by
      have hsub : X.erase w ⊆ (H.erase w) ∩ X := fun x hx =>
        mem_inter.mpr ⟨mem_erase.mpr ⟨(mem_erase.mp hx).1, mem_union_left _ (mem_erase.mp hx).2⟩, (mem_erase.mp hx).2⟩
      have h1 := Finset.pred_card_le_card_erase (s := X) (a := w); have := card_le_card hsub; omega
    obtain ⟨Sel, hSelH, huS, hvS, hpath⟩ := hpath10_in (H.erase w) (erase_subset _ _) hHe6 hHeX4
      u (mem_erase.mpr ⟨huw, (mem_inter.mp (mem_filter.mp huf).1).2⟩)
      v (mem_erase.mpr ⟨hvw, (mem_inter.mp (mem_filter.mp hvf).1).2⟩) huv
    have hwP : w ∉ P := fun hm => Finset.disjoint_left.mp ctx.hdisj (hPLabs hm) (ctx.hKRows (mem_inter.mp hw).1)
    exact ctx.hnoR (bipPath5_close_outside_vertex (hdisj_HP.mono_left (hSelH.trans (erase_subset _ _))) hpath
      (fun hm => (mem_erase.mp (hSelH hm)).1 rfl) hwP (mem_filter.mp huf).2 (mem_filter.mp hvf).2)
  have hKH3 : (K ∩ H).card ≤ 3 := aug_core_KH_le_three ctx hPLabs hP5 hHRows (by omega) hY_B hQ_R hKY_R hKH_R
  set D := K \ H
  have hD6 : 6 ≤ D.card := by
    have hsp := card_sdiff_add_card_inter K H; rw [ctx.hKcard] at hsp; change D.card + (K ∩ H).card = 9 at hsp; omega
  have hD_B : ∀ y ∈ D, 4 ≤ (P.filter (B.Adj y)).card := fun y hy =>
    hY_B y (mem_sdiff.mpr ⟨ctx.hKRows (mem_sdiff.mp hy).1, (mem_sdiff.mp hy).2⟩)
  have hD_R : ∀ y ∈ D, ((K ∩ H).filter (R.Adj y)).card ≤ 1 := fun y hy =>
    (card_le_card (filter_subset_filter _ inter_subset_right)).trans (hKY_R y hy)
  by_cases hlow : ∃ y0 ∈ P, (D.filter (B.Adj y0)).card ≤ 2
  · obtain ⟨y0, hy0P, hle2⟩ := hlow
    exact aug_core_low_label_false ctx hPLabs hP5 hKH3 hD_B hD_R hy0P hle2
  · push Not at hlow
    have hD_col3 : ∀ y ∈ P, 3 ≤ (D.filter fun x => B.Adj x y).card := fun y hy => by
      have hEq : D.filter (fun x => B.Adj x y) = D.filter (B.Adj y) := by ext x; simp only [mem_filter, B.adj_comm]
      rw [hEq]; have := hlow y hy; omega
    obtain ⟨S6, hS6D, hsys⟩ := extract_five_label_six hP5 hD6 hD_B hD_col3
    exact aug_five_label_impossible ctx.swap (hS6D.trans (sdiff_subset.trans ctx.hKRows)) hPLabs hsys

/-- Helper: if no two disjoint `G`-edges cross disjoint sets `A, B_set`, then all crossing edges form a star! -/
private lemma no_two_disj_imp_star {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {A Bset : Finset V}
    (hno : ∀ a1 ∈ A, ∀ a2 ∈ A, a1 ≠ a2 → ∀ b1 ∈ Bset, ∀ b2 ∈ Bset, b1 ≠ b2 → G.Adj a1 b1 → G.Adj a2 b2 → False) :
    (∀ a ∈ A, ∀ b ∈ Bset, ¬ G.Adj a b) ∨
    (∃ a0 ∈ A, ∀ a ∈ A.erase a0, ∀ b ∈ Bset, ¬ G.Adj a b) ∨
    (∃ b0 ∈ Bset, ∀ a ∈ A, ∀ b ∈ Bset.erase b0, ¬ G.Adj a b) := by
  by_cases hem : ∀ a ∈ A, ∀ b ∈ Bset, ¬ G.Adj a b
  · exact Or.inl hem
  · push Not at hem
    obtain ⟨a0, ha0, b0, hb0, hab0⟩ := hem
    by_cases hstarA : ∀ a ∈ A.erase a0, ∀ b ∈ Bset, ¬ G.Adj a b
    · exact Or.inr (Or.inl ⟨a0, ha0, hstarA⟩)
    · push Not at hstarA
      obtain ⟨a1, ha1e, b1, hb1, hab1⟩ := hstarA
      have ha10 : a1 ≠ a0 := (mem_erase.mp ha1e).1
      have ha1A : a1 ∈ A := (mem_erase.mp ha1e).2
      have hb10 : b1 = b0 := by by_contra hne; exact hno a0 ha0 a1 ha1A ha10.symm b0 hb0 b1 hb1 (Ne.symm hne) hab0 hab1
      subst b1
      refine Or.inr (Or.inr ⟨b0, hb0, fun a ha b hbe hab => ?_⟩)
      have hbne : b ≠ b0 := (mem_erase.mp hbe).1
      have hbB : b ∈ Bset := (mem_erase.mp hbe).2
      by_cases haa0 : a = a0
      · subst haa0; exact hno a1 ha1A a ha ha10 b0 hb0 b hbB hbne.symm hab1 hab
      · exact hno a0 ha0 a ha (Ne.symm haa0) b0 hb0 b hbB hbne.symm hab0 hab

/-- **Crossing Exclusions for `k = 0` Partition `Rows = L ⊔ R_rows` (Paper §11.3 line 3788):**
    (1) No two disjoint blue links cross `(L, R_rows)`.
    (2) No two disjoint red links cross `(X, R_rows)`. -/
private lemma five_strict_k0_no_two_crossings {V : Type*} [Fintype V] [DecidableEq V]
    {R B : SimpleGraph V} {Labs Rows K : Finset V}
    (ctx : AugCtx R B Labs Rows K)
    {L Rrows X Q W : Finset V} {h : V}
    (hLRows : L ⊆ Rows) (hRRows : Rrows ⊆ Rows) (hdisj_LR : Disjoint L Rrows)
    (hXL : X ⊆ L) (hX5 : X.card = 5) (hLX_le1 : (L \ X).card ≤ 1) (hR5 : 5 ≤ Rrows.card)
    (hQLabs : Q ⊆ Labs) (hQ3 : Q.card = 3) (hhQ : h ∈ Q)
    (hWLabs : W ⊆ Labs) (hW4 : W.card = 4) (hdisj_QW : Disjoint Q W)
    (hX_W : ∀ x ∈ X, ∀ w ∈ W, R.Adj x w) (hX_Q : ∀ x ∈ X, ∀ q ∈ Q, B.Adj x q)
    (hL_Q1 : ∀ l ∈ L, ∃ q ∈ Q, B.Adj l q)
    (hR_W : ∀ r ∈ Rrows, ∀ w ∈ W, B.Adj r w) (hR_Qh : ∀ r ∈ Rrows, ∀ q ∈ Q.erase h, R.Adj r q) :
    (∀ l1 ∈ L, ∀ l2 ∈ L, l1 ≠ l2 → ∀ r1 ∈ Rrows, ∀ r2 ∈ Rrows, r1 ≠ r2 → B.Adj l1 r1 → B.Adj l2 r2 → False) ∧
    (∀ x1 ∈ X, ∀ x2 ∈ X, x1 ≠ x2 → ∀ r1 ∈ Rrows, ∀ r2 ∈ Rrows, r1 ≠ r2 → R.Adj x1 r1 → R.Adj x2 r2 → False) := by
  have hne_LaR : ∀ a ∈ Labs, ∀ r ∈ Rows, a ≠ r := fun a ha r hr he => Finset.disjoint_left.mp ctx.hdisj ha (he ▸ hr)
  have hne_RLa : ∀ r ∈ Rows, ∀ a ∈ Labs, r ≠ a := fun r hr a ha => (hne_LaR a ha r hr).symm
  have hne_LRrows : ∀ l ∈ L, ∀ r ∈ Rrows, l ≠ r := fun l hl r hr he => Finset.disjoint_left.mp hdisj_LR hl (he ▸ hr)
  have hne_QW : ∀ q ∈ Q, ∀ w ∈ W, q ≠ w := fun q hq w hw he => Finset.disjoint_left.mp hdisj_QW hq (he ▸ hw)
  constructor
  · -- **(1) No two disjoint blue links across `(L, Rrows)`:**
    have hblue_aux : ∀ l1 ∈ L, ∀ l2 ∈ X, l1 ≠ l2 → ∀ r1 ∈ Rrows, ∀ r2 ∈ Rrows, r1 ≠ r2 →
        B.Adj l1 r1 → B.Adj l2 r2 → False := by
      intro l1 hl1 l2 hl2X hl12 r1 hr1 r2 hr2 hr12 hB1 hB2
      obtain ⟨q1, hq1Q, hBl1q1⟩ := hL_Q1 l1 hl1
      obtain ⟨q2, q3, hq23, hQer⟩ := Finset.card_eq_two.mp (by rw [card_erase_of_mem hq1Q, hQ3] : (Q.erase q1).card = 2)
      have hq2e : q2 ∈ Q.erase q1 := hQer ▸ mem_insert_self _ _
      have hq3e : q3 ∈ Q.erase q1 := hQer ▸ mem_insert_of_mem (mem_singleton_self _)
      have hq21 : q2 ≠ q1 := (mem_erase.mp hq2e).1; have hq2Q : q2 ∈ Q := (mem_erase.mp hq2e).2
      have hq31 : q3 ≠ q1 := (mem_erase.mp hq3e).1; have hq3Q : q3 ∈ Q := (mem_erase.mp hq3e).2
      have hXrem : 3 ≤ ((X.erase l1).erase l2).card := by
        have h1 := Finset.pred_card_le_card_erase (s := X) (a := l1)
        have h2 := Finset.pred_card_le_card_erase (s := X.erase l1) (a := l2); omega
      obtain ⟨x1, hx1e, x2, hx2e, hx12⟩ := Finset.one_lt_card.mp (by omega : 1 < ((X.erase l1).erase l2).card)
      have hx1l2 : x1 ≠ l2 := (mem_erase.mp hx1e).1; have hx1l1 : x1 ≠ l1 := (mem_erase.mp (mem_erase.mp hx1e).2).1
      have hx1X : x1 ∈ X := (mem_erase.mp (mem_erase.mp hx1e).2).2
      have hx2l2 : x2 ≠ l2 := (mem_erase.mp hx2e).1; have hx2l1 : x2 ≠ l1 := (mem_erase.mp (mem_erase.mp hx2e).2).1
      have hx2X : x2 ∈ X := (mem_erase.mp (mem_erase.mp hx2e).2).2
      have hRrem : 3 ≤ ((Rrows.erase r1).erase r2).card := by
        rw [card_erase_of_mem (mem_erase.mpr ⟨hr12.symm, hr2⟩), card_erase_of_mem hr1]; omega
      obtain ⟨r3, hr3e⟩ := Finset.card_pos.mp (by omega : 0 < ((Rrows.erase r1).erase r2).card)
      have hr32 : r3 ≠ r2 := (mem_erase.mp hr3e).1; have hr31 : r3 ≠ r1 := (mem_erase.mp (mem_erase.mp hr3e).2).1
      have hr3R : r3 ∈ Rrows := (mem_erase.mp (mem_erase.mp hr3e).2).2
      obtain ⟨w1, hw1W, w2, hw2W, hw12⟩ := Finset.one_lt_card.mp (by omega : 1 < W.card)
      -- Blue `C_{12}`: `l1 - q1 - x1 - q2 - x2 - q3 - l2 - r2 - w1 - r3 - w2 - r1 - l1`!
      apply ctx.hnoB
      refine cycle12_of_12 l1 q1 x1 q2 x2 q3 l2 r2 w1 r3 w2 r1 ?_
        hBl1q1 (hX_Q x1 hx1X q1 hq1Q).symm (hX_Q x1 hx1X q2 hq2Q) (hX_Q x2 hx2X q2 hq2Q).symm
        (hX_Q x2 hx2X q3 hq3Q) (hX_Q l2 hl2X q3 hq3Q).symm hB2 (hR_W r2 hr2 w1 hw1W)
        (hR_W r3 hr3R w1 hw1W).symm (hR_W r3 hr3R w2 hw2W) (hR_W r1 hr1 w2 hw2W).symm hB1.symm
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
      refine ⟨⟨hne_RLa l1 (hLRows hl1) q1 (hQLabs hq1Q), hx1l1.symm, hne_RLa l1 (hLRows hl1) q2 (hQLabs hq2Q),
        hx2l1.symm, hne_RLa l1 (hLRows hl1) q3 (hQLabs hq3Q), hl12, hne_LRrows l1 hl1 r2 hr2,
        hne_RLa l1 (hLRows hl1) w1 (hWLabs hw1W), hne_LRrows l1 hl1 r3 hr3R,
        hne_RLa l1 (hLRows hl1) w2 (hWLabs hw2W), hne_LRrows l1 hl1 r1 hr1⟩,
        ⟨hne_LaR q1 (hQLabs hq1Q) x1 (hLRows (hXL hx1X)), hq21.symm, hne_LaR q1 (hQLabs hq1Q) x2 (hLRows (hXL hx2X)),
        hq31.symm, hne_LaR q1 (hQLabs hq1Q) l2 (hLRows (hXL hl2X)), hne_LaR q1 (hQLabs hq1Q) r2 (hRRows hr2),
        hne_QW q1 hq1Q w1 hw1W, hne_LaR q1 (hQLabs hq1Q) r3 (hRRows hr3R),
        hne_QW q1 hq1Q w2 hw2W, hne_LaR q1 (hQLabs hq1Q) r1 (hRRows hr1)⟩,
        ⟨hne_RLa x1 (hLRows (hXL hx1X)) q2 (hQLabs hq2Q), hx12, hne_RLa x1 (hLRows (hXL hx1X)) q3 (hQLabs hq3Q),
        hx1l2, hne_LRrows x1 (hXL hx1X) r2 hr2, hne_RLa x1 (hLRows (hXL hx1X)) w1 (hWLabs hw1W),
        hne_LRrows x1 (hXL hx1X) r3 hr3R, hne_RLa x1 (hLRows (hXL hx1X)) w2 (hWLabs hw2W), hne_LRrows x1 (hXL hx1X) r1 hr1⟩,
        ⟨hne_LaR q2 (hQLabs hq2Q) x2 (hLRows (hXL hx2X)), hq23, hne_LaR q2 (hQLabs hq2Q) l2 (hLRows (hXL hl2X)),
        hne_LaR q2 (hQLabs hq2Q) r2 (hRRows hr2), hne_QW q2 hq2Q w1 hw1W, hne_LaR q2 (hQLabs hq2Q) r3 (hRRows hr3R),
        hne_QW q2 hq2Q w2 hw2W, hne_LaR q2 (hQLabs hq2Q) r1 (hRRows hr1)⟩,
        ⟨hne_RLa x2 (hLRows (hXL hx2X)) q3 (hQLabs hq3Q), hx2l2, hne_LRrows x2 (hXL hx2X) r2 hr2,
        hne_RLa x2 (hLRows (hXL hx2X)) w1 (hWLabs hw1W), hne_LRrows x2 (hXL hx2X) r3 hr3R,
        hne_RLa x2 (hLRows (hXL hx2X)) w2 (hWLabs hw2W), hne_LRrows x2 (hXL hx2X) r1 hr1⟩,
        ⟨hne_LaR q3 (hQLabs hq3Q) l2 (hLRows (hXL hl2X)), hne_LaR q3 (hQLabs hq3Q) r2 (hRRows hr2),
        hne_QW q3 hq3Q w1 hw1W, hne_LaR q3 (hQLabs hq3Q) r3 (hRRows hr3R),
        hne_QW q3 hq3Q w2 hw2W, hne_LaR q3 (hQLabs hq3Q) r1 (hRRows hr1)⟩,
        ⟨hne_LRrows l2 (hXL hl2X) r2 hr2, hne_RLa l2 (hLRows (hXL hl2X)) w1 (hWLabs hw1W),
        hne_LRrows l2 (hXL hl2X) r3 hr3R, hne_RLa l2 (hLRows (hXL hl2X)) w2 (hWLabs hw2W), hne_LRrows l2 (hXL hl2X) r1 hr1⟩,
        ⟨hne_RLa r2 (hRRows hr2) w1 (hWLabs hw1W), hr32.symm, hne_RLa r2 (hRRows hr2) w2 (hWLabs hw2W), hr12.symm⟩,
        ⟨hne_LaR w1 (hWLabs hw1W) r3 (hRRows hr3R), hw12, hne_LaR w1 (hWLabs hw1W) r1 (hRRows hr1)⟩,
        ⟨hne_RLa r3 (hRRows hr3R) w2 (hWLabs hw2W), hr31⟩,
        ⟨hne_LaR w2 (hWLabs hw2W) r1 (hRRows hr1), by simp⟩⟩
    intro l1 hl1 l2 hl2 hl12 r1 hr1 r2 hr2 hr12 hB1 hB2
    by_cases hl2X : l2 ∈ X
    · exact hblue_aux l1 hl1 l2 hl2X hl12 r1 hr1 r2 hr2 hr12 hB1 hB2
    · have hl1X : l1 ∈ X := by
        by_contra hl1nX
        have h2 : 1 < (L \ X).card := Finset.one_lt_card.mpr ⟨l1, mem_sdiff.mpr ⟨hl1, hl1nX⟩, l2, mem_sdiff.mpr ⟨hl2, hl2X⟩, hl12⟩
        omega
      exact hblue_aux l2 hl2 l1 hl1X hl12.symm r2 hr2 r1 hr1 hr12.symm hB2 hB1
  · -- **(2) No two disjoint red links across `(X, Rrows)`:**
    intro x1 hx1 x2 hx2 hx12 r1 hr1 r2 hr2 hr12 hR1 hR2
    obtain ⟨x3, x4, x5, hx34, hx35, hx45, hXer⟩ := Finset.card_eq_three.mp
      (by rw [card_erase_of_mem (mem_erase.mpr ⟨hx12.symm, hx2⟩), card_erase_of_mem hx1, hX5] : ((X.erase x1).erase x2).card = 3)
    have hx3e : x3 ∈ (X.erase x1).erase x2 := hXer ▸ by simp
    have hx4e : x4 ∈ (X.erase x1).erase x2 := hXer ▸ by simp
    have hx5e : x5 ∈ (X.erase x1).erase x2 := hXer ▸ by simp
    have hx32 : x3 ≠ x2 := (mem_erase.mp hx3e).1; have hx31 : x3 ≠ x1 := (mem_erase.mp (mem_erase.mp hx3e).2).1
    have hx3X : x3 ∈ X := (mem_erase.mp (mem_erase.mp hx3e).2).2
    have hx42 : x4 ≠ x2 := (mem_erase.mp hx4e).1; have hx41 : x4 ≠ x1 := (mem_erase.mp (mem_erase.mp hx4e).2).1
    have hx4X : x4 ∈ X := (mem_erase.mp (mem_erase.mp hx4e).2).2
    have hx52 : x5 ≠ x2 := (mem_erase.mp hx5e).1; have hx51 : x5 ≠ x1 := (mem_erase.mp (mem_erase.mp hx5e).2).1
    have hx5X : x5 ∈ X := (mem_erase.mp (mem_erase.mp hx5e).2).2
    obtain ⟨w1, hw1W⟩ := Finset.card_pos.mp (by omega : 0 < W.card)
    obtain ⟨w2, w3, w4, hw23, hw24, hw34, hWer⟩ := Finset.card_eq_three.mp
      (by rw [card_erase_of_mem hw1W, hW4] : (W.erase w1).card = 3)
    have hw2e : w2 ∈ W.erase w1 := hWer ▸ by simp
    have hw3e : w3 ∈ W.erase w1 := hWer ▸ by simp
    have hw4e : w4 ∈ W.erase w1 := hWer ▸ by simp
    have hw21 : w2 ≠ w1 := (mem_erase.mp hw2e).1; have hw2W : w2 ∈ W := (mem_erase.mp hw2e).2
    have hw31 : w3 ≠ w1 := (mem_erase.mp hw3e).1; have hw3W : w3 ∈ W := (mem_erase.mp hw3e).2
    have hw41 : w4 ≠ w1 := (mem_erase.mp hw4e).1; have hw4W : w4 ∈ W := (mem_erase.mp hw4e).2
    obtain ⟨q1, hq1e⟩ := Finset.card_pos.mp (by rw [card_erase_of_mem hhQ, hQ3]; omega : 0 < (Q.erase h).card)
    have hq1Q : q1 ∈ Q := (mem_erase.mp hq1e).2
    -- Red `C_{12}`: `x1 - w1 - x3 - w2 - x4 - w3 - x5 - w4 - x2 - r2 - q1 - r1 - x1`!
    apply ctx.hnoR
    refine cycle12_of_12 x1 w1 x3 w2 x4 w3 x5 w4 x2 r2 q1 r1 ?_
      (hX_W x1 hx1 w1 hw1W) (hX_W x3 hx3X w1 hw1W).symm (hX_W x3 hx3X w2 hw2W) (hX_W x4 hx4X w2 hw2W).symm
      (hX_W x4 hx4X w3 hw3W) (hX_W x5 hx5X w3 hw3W).symm (hX_W x5 hx5X w4 hw4W) (hX_W x2 hx2 w4 hw4W).symm
      hR2 (hR_Qh r2 hr2 q1 hq1e) (hR_Qh r1 hr1 q1 hq1e).symm hR1.symm
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
    refine ⟨⟨hne_RLa x1 (hLRows (hXL hx1)) w1 (hWLabs hw1W), hx31.symm, hne_RLa x1 (hLRows (hXL hx1)) w2 (hWLabs hw2W),
      hx41.symm, hne_RLa x1 (hLRows (hXL hx1)) w3 (hWLabs hw3W), hx51.symm,
      hne_RLa x1 (hLRows (hXL hx1)) w4 (hWLabs hw4W), hx12, hne_LRrows x1 (hXL hx1) r2 hr2,
      hne_RLa x1 (hLRows (hXL hx1)) q1 (hQLabs hq1Q), hne_LRrows x1 (hXL hx1) r1 hr1⟩,
      ⟨hne_LaR w1 (hWLabs hw1W) x3 (hLRows (hXL hx3X)), hw21.symm, hne_LaR w1 (hWLabs hw1W) x4 (hLRows (hXL hx4X)),
      hw31.symm, hne_LaR w1 (hWLabs hw1W) x5 (hLRows (hXL hx5X)), hw41.symm,
      hne_LaR w1 (hWLabs hw1W) x2 (hLRows (hXL hx2)), hne_LaR w1 (hWLabs hw1W) r2 (hRRows hr2),
      (hne_QW q1 hq1Q w1 hw1W).symm, hne_LaR w1 (hWLabs hw1W) r1 (hRRows hr1)⟩,
      ⟨hne_RLa x3 (hLRows (hXL hx3X)) w2 (hWLabs hw2W), hx34, hne_RLa x3 (hLRows (hXL hx3X)) w3 (hWLabs hw3W),
      hx35, hne_RLa x3 (hLRows (hXL hx3X)) w4 (hWLabs hw4W), hx32, hne_LRrows x3 (hXL hx3X) r2 hr2,
      hne_RLa x3 (hLRows (hXL hx3X)) q1 (hQLabs hq1Q), hne_LRrows x3 (hXL hx3X) r1 hr1⟩,
      ⟨hne_LaR w2 (hWLabs hw2W) x4 (hLRows (hXL hx4X)), hw23, hne_LaR w2 (hWLabs hw2W) x5 (hLRows (hXL hx5X)),
      hw24, hne_LaR w2 (hWLabs hw2W) x2 (hLRows (hXL hx2)), hne_LaR w2 (hWLabs hw2W) r2 (hRRows hr2),
      (hne_QW q1 hq1Q w2 hw2W).symm, hne_LaR w2 (hWLabs hw2W) r1 (hRRows hr1)⟩,
      ⟨hne_RLa x4 (hLRows (hXL hx4X)) w3 (hWLabs hw3W), hx45, hne_RLa x4 (hLRows (hXL hx4X)) w4 (hWLabs hw4W),
      hx42, hne_LRrows x4 (hXL hx4X) r2 hr2, hne_RLa x4 (hLRows (hXL hx4X)) q1 (hQLabs hq1Q), hne_LRrows x4 (hXL hx4X) r1 hr1⟩,
      ⟨hne_LaR w3 (hWLabs hw3W) x5 (hLRows (hXL hx5X)), hw34, hne_LaR w3 (hWLabs hw3W) x2 (hLRows (hXL hx2)),
      hne_LaR w3 (hWLabs hw3W) r2 (hRRows hr2), (hne_QW q1 hq1Q w3 hw3W).symm, hne_LaR w3 (hWLabs hw3W) r1 (hRRows hr1)⟩,
      ⟨hne_RLa x5 (hLRows (hXL hx5X)) w4 (hWLabs hw4W), hx52, hne_LRrows x5 (hXL hx5X) r2 hr2,
      hne_RLa x5 (hLRows (hXL hx5X)) q1 (hQLabs hq1Q), hne_LRrows x5 (hXL hx5X) r1 hr1⟩,
      ⟨hne_LaR w4 (hWLabs hw4W) x2 (hLRows (hXL hx2)), hne_LaR w4 (hWLabs hw4W) r2 (hRRows hr2),
      (hne_QW q1 hq1Q w4 hw4W).symm, hne_LaR w4 (hWLabs hw4W) r1 (hRRows hr1)⟩,
      ⟨hne_LRrows x2 (hXL hx2) r2 hr2, hne_RLa x2 (hLRows (hXL hx2)) q1 (hQLabs hq1Q), hne_LRrows x2 (hXL hx2) r1 hr1⟩,
      ⟨hne_RLa r2 (hRRows hr2) q1 (hQLabs hq1Q), hr12.symm⟩,
      ⟨hne_LaR q1 (hQLabs hq1Q) r1 (hRRows hr1), by simp⟩⟩

/-- **Partition Finish for `k = 0` (`x = 3`, `x = 2` no-extra/extra, `x <= 1`, Paper §11.3 lines 3790-3800).** -/
private lemma five_strict_k0_partition_finish {V : Type*} [Fintype V] [DecidableEq V]
    {R B : SimpleGraph V} {Labs Rows K : Finset V}
    (ctx : AugCtx R B Labs Rows K)
    {L Rrows X J Z P Q W : Finset V} {p h : V}
    (hLRows : L ⊆ Rows) (hRRows : Rrows ⊆ Rows) (hdisj_LR : Disjoint L Rrows) (hcov_K : K ⊆ L ∪ Rrows)
    (hXL : X ⊆ L) (hX5 : X.card = 5) (hLX_le1 : (L \ X).card ≤ 1)
    (hJRows : J ⊆ Rows) (hJR : J ⊆ Rrows) (hJ5 : 5 ≤ J.card) (hZ5 : Z.card ≤ 5) (hR_sub_JZ : Rrows ⊆ J ∪ Z)
    (hPLabs : P ⊆ Labs) (hP5 : P.card = 5) (hpP : p ∈ P) (hQDef : Q = Labs \ P) (hWDef : W = P.erase p) (hhQ : h ∈ Q)
    (hX_W : ∀ x ∈ X, ∀ w ∈ W, R.Adj x w) (hX_Q : ∀ x ∈ X, ∀ q ∈ Q, B.Adj x q)
    (hL_Q1 : ∀ l ∈ L, ∃ q ∈ Q, B.Adj l q)
    (hJ_pQ : ∀ j ∈ J, ∀ a ∈ insert p Q, R.Adj j a)
    (hR_W : ∀ r ∈ Rrows, ∀ w ∈ W, B.Adj r w) (hR_Qh : ∀ r ∈ Rrows, ∀ q ∈ Q.erase h, R.Adj r q)
    (hExtra : L = X ∨ (∀ r ∈ Rrows, R.Adj r h)) :
    False := by
  have hQLabs : Q ⊆ Labs := by rw [hQDef]; exact sdiff_subset
  have hQ3 : Q.card = 3 := by rw [hQDef, card_sdiff_of_subset hPLabs, ctx.hLabs, hP5]
  have hWLabs : W ⊆ Labs := by rw [hWDef]; exact (erase_subset p P).trans hPLabs
  have hW4 : W.card = 4 := by rw [hWDef, card_erase_of_mem hpP, hP5]
  have hdisj_QW : Disjoint Q W := Finset.disjoint_left.mpr fun a h1 h2 => by
    rw [hQDef] at h1; rw [hWDef] at h2; exact (mem_sdiff.mp h1).2 (erase_subset p P h2)
  have hR5 : 5 ≤ Rrows.card := hJ5.trans (card_le_card hJR)
  obtain ⟨hnoB2, hnoR2⟩ := five_strict_k0_no_two_crossings ctx hLRows hRRows hdisj_LR hXL hX5 hLX_le1 hR5
    hQLabs hQ3 hhQ hWLabs hW4 hdisj_QW hX_W hX_Q hL_Q1 hR_W hR_Qh
  set LK := L ∩ K
  set RK := Rrows ∩ K
  have hdisj_LK_RK : Disjoint LK RK := hdisj_LR.mono inter_subset_left inter_subset_left
  have hLK_RK_9 : LK.card + RK.card = 9 := by
    rw [← card_union_of_disjoint hdisj_LK_RK]
    have hEq : LK ∪ RK = K := Finset.eq_of_subset_of_card_le (union_subset inter_subset_right inter_subset_right)
      (card_le_card fun k hk => by
        rcases mem_union.mp (hcov_K hk) with hL | hR
        · exact mem_union_left _ (mem_inter.mpr ⟨hL, hk⟩)
        · exact mem_union_right _ (mem_inter.mpr ⟨hR, hk⟩))
    rw [hEq, ctx.hKcard]
  have hL_le6 : L.card ≤ 6 := by
    have := card_sdiff_add_card_inter L X; rw [Finset.inter_eq_right.mpr hXL, hX5] at this; omega
  have hRK_ge3 : 3 ≤ RK.card := by have : LK.card ≤ 6 := (card_le_card inter_subset_left).trans hL_le6; omega
  -- `|X ∩ K| <= 2` (a 3-matching across `X ∩ K, RK` has 2 links of the same color, contradicting `hnoB2`/`hnoR2`)!
  have hXK_le2 : (X ∩ K).card ≤ 2 := by
    by_contra hgt
    obtain ⟨A3, hA3, hA3c⟩ := exists_subset_card_eq (by omega : 3 ≤ (X ∩ K).card)
    obtain ⟨a1, a2, a3, ha12, ha13, ha23, hA3eq⟩ := Finset.card_eq_three.mp hA3c
    obtain ⟨B3, hB3, hB3c⟩ := exists_subset_card_eq hRK_ge3
    obtain ⟨b1, b2, b3, hb12, hb13, hb23, hB3eq⟩ := Finset.card_eq_three.mp hB3c
    have ha1 : a1 ∈ X ∩ K := hA3 (hA3eq ▸ by simp); have ha2 : a2 ∈ X ∩ K := hA3 (hA3eq ▸ by simp); have ha3 : a3 ∈ X ∩ K := hA3 (hA3eq ▸ by simp)
    have hb1 : b1 ∈ RK := hB3 (hB3eq ▸ by simp); have hb2 : b2 ∈ RK := hB3 (hB3eq ▸ by simp); have hb3 : b3 ∈ RK := hB3 (hB3eq ▸ by simp)
    have hcov1 := ctx.hK a1 (mem_inter.mp ha1).2 b1 (mem_inter.mp hb1).2 (fun he => Finset.disjoint_left.mp hdisj_LR (hXL (mem_inter.mp ha1).1) (he ▸ (mem_inter.mp hb1).1))
    have hcov2 := ctx.hK a2 (mem_inter.mp ha2).2 b2 (mem_inter.mp hb2).2 (fun he => Finset.disjoint_left.mp hdisj_LR (hXL (mem_inter.mp ha2).1) (he ▸ (mem_inter.mp hb2).1))
    have hcov3 := ctx.hK a3 (mem_inter.mp ha3).2 b3 (mem_inter.mp hb3).2 (fun he => Finset.disjoint_left.mp hdisj_LR (hXL (mem_inter.mp ha3).1) (he ▸ (mem_inter.mp hb3).1))
    rcases hcov1 with h1 | h1 <;> rcases hcov2 with h2 | h2 <;> rcases hcov3 with h3 | h3
    · exact hnoR2 a1 (mem_inter.mp ha1).1 a2 (mem_inter.mp ha2).1 ha12 b1 (mem_inter.mp hb1).1 b2 (mem_inter.mp hb2).1 hb12 h1 h2
    · exact hnoR2 a1 (mem_inter.mp ha1).1 a2 (mem_inter.mp ha2).1 ha12 b1 (mem_inter.mp hb1).1 b2 (mem_inter.mp hb2).1 hb12 h1 h2
    · exact hnoR2 a1 (mem_inter.mp ha1).1 a3 (mem_inter.mp ha3).1 ha13 b1 (mem_inter.mp hb1).1 b3 (mem_inter.mp hb3).1 hb13 h1 h3
    · exact hnoB2 a2 (hXL (mem_inter.mp ha2).1) a3 (hXL (mem_inter.mp ha3).1) ha23 b2 (mem_inter.mp hb2).1 b3 (mem_inter.mp hb3).1 hb23 h2 h3
    · exact hnoR2 a2 (mem_inter.mp ha2).1 a3 (mem_inter.mp ha3).1 ha23 b2 (mem_inter.mp hb2).1 b3 (mem_inter.mp hb3).1 hb23 h2 h3
    · exact hnoB2 a1 (hXL (mem_inter.mp ha1).1) a3 (hXL (mem_inter.mp ha3).1) ha13 b1 (mem_inter.mp hb1).1 b3 (mem_inter.mp hb3).1 hb13 h1 h3
    · exact hnoB2 a1 (hXL (mem_inter.mp ha1).1) a2 (hXL (mem_inter.mp ha2).1) ha12 b1 (mem_inter.mp hb1).1 b2 (mem_inter.mp hb2).1 hb12 h1 h2
    · exact hnoB2 a1 (hXL (mem_inter.mp ha1).1) a2 (hXL (mem_inter.mp ha2).1) ha12 b1 (mem_inter.mp hb1).1 b2 (mem_inter.mp hb2).1 hb12 h1 h2
  have hLK_le3 : LK.card ≤ 3 := by
    have hsub : LK ⊆ (X ∩ K) ∪ (L \ X) := fun l hl => by
      by_cases hlX : l ∈ X
      · exact mem_union_left _ (mem_inter.mpr ⟨hlX, (mem_inter.mp hl).2⟩)
      · exact mem_union_right _ (mem_sdiff.mpr ⟨(mem_inter.mp hl).1, hlX⟩)
    exact (card_le_card hsub).trans ((card_union_le _ _).trans (by omega))
  -- Quartet helper: `QuartetOK B S W` for any `S ⊆ RK`, and `QuartetOK R S (insert w Q)` if `S ⊆ RK` is full red on `Q` and `w` misses `<= 1`!
  have hqB_sub : ∀ S ⊆ RK, QuartetOK B S W := fun S hS => quartetOK_of_total_miss2 hW4 (by
    have hem : (S ×ˢ W).filter (fun e => ¬ B.Adj e.1 e.2) = ∅ :=
      filter_eq_empty_iff.mpr fun e he => not_not.mpr (hR_W e.1 (mem_inter.mp (hS (mem_product.mp he).1)).1 e.2 (mem_product.mp he).2)
    rw [hem, card_empty]; omega)
  have hdisj_RKW : Disjoint RK W := (ctx.hdisj.mono hWLabs (inter_subset_left.trans hRRows)).symm
  -- Also unpack `Q.erase h = {q1, q2}` for `surviving_seven_row_finish`!
  obtain ⟨q1, q2, hq12, hQer⟩ := Finset.card_eq_two.mp (by rw [card_erase_of_mem hhQ, hQ3] : (Q.erase h).card = 2)
  have hq1e : q1 ∈ Q.erase h := hQer ▸ mem_insert_self _ _
  have hq2e : q2 ∈ Q.erase h := hQer ▸ mem_insert_of_mem (mem_singleton_self _)
  have hq1h : q1 ≠ h := (mem_erase.mp hq1e).1; have hq1Q : q1 ∈ Q := (mem_erase.mp hq1e).2
  have hq2h : q2 ≠ h := (mem_erase.mp hq2e).1; have hq2Q : q2 ∈ Q := (mem_erase.mp hq2e).2
  have hpL : p ∈ Labs := hPLabs hpP
  have hpQ : p ∉ Q := fun hm => by rw [hQDef] at hm; exact (mem_sdiff.mp hm).2 hpP
  have hph : p ≠ h := fun he => hpQ (he ▸ hhQ)
  have hpq1 : p ≠ q1 := fun he => hpQ (he ▸ hq1Q)
  have hpq2 : p ≠ q2 := fun he => hpQ (he ▸ hq2Q)
  -- Helper: given `S ⊆ RK`, `∀ r ∈ Rrows, R.Adj r h` (so `S` full red on `Q`), and `w ∉ Q` with `(S.filter fun r => ¬ R.Adj r w).card <= 1`, get `QuartetOK R S (insert w Q)`!
  have hqR_ins : ∀ (S : Finset V), S ⊆ RK → (∀ r ∈ Rrows, R.Adj r h) → ∀ (w : V), w ∉ Q →
      (S.filter fun r => ¬ R.Adj r w).card ≤ 1 → QuartetOK R S (insert w Q) := fun S hS hRh w hwQ hw1 => by
    refine quartetOK_of_total_miss2 (by rw [card_insert_of_notMem hwQ, hQ3]) ?_
    have hsub : (S ×ˢ insert w Q).filter (fun e => ¬ R.Adj e.1 e.2) ⊆ (S.filter fun r => ¬ R.Adj r w).image fun r => (r, w) := by
      intro e he
      obtain ⟨hpm, hnr⟩ := mem_filter.mp he
      obtain ⟨hrS, ha⟩ := mem_product.mp hpm
      rcases mem_insert.mp ha with rfl | haQ
      · exact mem_image.mpr ⟨e.1, mem_filter.mpr ⟨hrS, hnr⟩, rfl⟩
      · exfalso
        by_cases hah : e.2 = h
        · exact hnr (hah ▸ hRh e.1 (mem_inter.mp (hS hrS)).1)
        · exact hnr (hR_Qh e.1 (mem_inter.mp (hS hrS)).1 e.2 (mem_erase.mpr ⟨hah, haQ⟩))
    exact (card_le_card hsub).trans (card_image_le.trans (by omega))
  -- Split on `x = LK.card ∈ {3, 2, <= 1}`!
  have hBstar := no_two_disj_imp_star (G := B) (A := LK) (Bset := RK)
    fun a1 ha1 a2 ha2 h12 b1 hb1 b2 hb2 hb12 h1 h2 =>
      hnoB2 a1 (mem_inter.mp ha1).1 a2 (mem_inter.mp ha2).1 h12 b1 (mem_inter.mp hb1).1 b2 (mem_inter.mp hb2).1 hb12 h1 h2
  by_cases hx3 : LK.card = 3
  · -- **Case `x = 3, y = 6` (necessarily extra-row case!):**
    have hRh : ∀ r ∈ Rrows, R.Adj r h := by
      rcases hExtra with hLX | hRh
      · exfalso; have hEq : LK = X ∩ K := by change L ∩ K = X ∩ K; rw [hLX]
        rw [hEq] at hx3; omega
      · exact hRh
    have hRK6 : RK.card = 6 := by omega
    obtain ⟨l1, l2, l3, hl12, hl13, hl23, hLKeq⟩ := Finset.card_eq_three.mp hx3
    have hl1 : l1 ∈ LK := hLKeq ▸ by simp
    have hl2 : l2 ∈ LK := hLKeq ▸ by simp
    have hl3 : l3 ∈ LK := hLKeq ▸ by simp
    have hLK_notRK : ∀ l ∈ LK, l ∉ RK := fun l hl hm => Finset.disjoint_left.mp hdisj_LK_RK hl hm
    have hLK_notQ : ∀ l ∈ LK, l ∉ Q := fun l hl hm => Finset.disjoint_left.mp ctx.hdisj (hQLabs hm) (hLRows (mem_inter.mp hl).1)
    have hLK_notW : ∀ l ∈ LK, l ∉ W := fun l hl hm => Finset.disjoint_left.mp ctx.hdisj (hWLabs hm) (hLRows (mem_inter.mp hl).1)
    -- Helper: if `s1, s2, s3` are distinct in `LK`, `s1` misses `<= 1` red on `RK`, `3 <= deg_R(s2, RK)`, `2 <= deg_R(s3, RK)`, contradiction!
    have h3_contra : ∀ s1 ∈ LK, ∀ s2 ∈ LK, ∀ s3 ∈ LK, s1 ≠ s2 → s1 ≠ s3 → s2 ≠ s3 →
        (RK.filter fun r => ¬ R.Adj r s1).card ≤ 1 →
        3 ≤ (RK.filter (R.Adj s2)).card → 2 ≤ (RK.filter (R.Adj s3)).card → False := by
      intro s1 hs1 s2 hs2 s3 hs3 h12 h13 h23 hm1 hd2 hd3
      have hqR := hqR_ins RK Subset.rfl hRh s1 (hLK_notQ s1 hs1) hm1
      have hdisj_RKs1Q : Disjoint RK (insert s1 Q) := Finset.disjoint_left.mpr fun r hr hm => by
        rcases mem_insert.mp hm with rfl | hq
        · exact hLK_notRK r hs1 hr
        · exact Finset.disjoint_left.mp ctx.hdisj (hQLabs hq) (hRRows (mem_inter.mp hr).1)
      have hs2_notU : s2 ∉ insert s1 Q := fun hm => by
        rcases mem_insert.mp hm with he | hq; exact h12 he.symm; exact hLK_notQ s2 hs2 hq
      have hs3_notU : s3 ∉ insert s1 Q := fun hm => by
        rcases mem_insert.mp hm with he | hq; exact h13 he.symm; exact hLK_notQ s3 hs3 hq
      have hle1 := hqR.deg3_forces_other_le1 (by rw [card_insert_of_notMem (hLK_notQ s1 hs1), hQ3]) hdisj_RKs1Q (by omega) ctx.hnoR
        (hLK_notRK s2 hs2) hs2_notU (hLK_notRK s3 hs3) hs3_notU h23 hd2
      omega
    rcases hBstar with hnone | ⟨s3, hs3, hstarL⟩ | ⟨r0, hr0, hstarR⟩
    · -- No blue edges at all -> all 3 of `LK` are full red (`6` links) to `RK`!
      have hallR : ∀ l ∈ LK, (RK.filter (R.Adj l)).card = 6 := fun l hl => by
        have htot := ctx.deg_R_add_B_K_disj (S := RK) inter_subset_right (mem_inter.mp hl).2 (hLK_notRK l hl)
        have hB0 : RK.filter (B.Adj l) = ∅ := filter_eq_empty_iff.mpr fun r hr => hnone l hl r hr
        rw [hB0, card_empty, hRK6] at htot; omega
      have hm0 : (RK.filter fun r => ¬ R.Adj r l1).card ≤ 1 := by
        have hEq : RK.filter (fun r => R.Adj r l1) = RK.filter (R.Adj l1) := by ext r; simp only [mem_filter, R.adj_comm]
        have := card_filter_add_neg' RK (fun r => R.Adj r l1); rw [hEq, hallR l1 hl1, hRK6] at this; omega
      exact h3_contra l1 hl1 l2 hl2 l3 hl3 hl12 hl13 hl23 hm0 (by rw [hallR l2 hl2]; omega) (by rw [hallR l3 hl3]; omega)
    · -- Blue star centered in `LK` at `s3`: the other two `s1, s2` are FULL red (`6` links) to `RK`!
      obtain ⟨s1, s2, hs12, hLKer⟩ := Finset.card_eq_two.mp (by rw [card_erase_of_mem hs3, hx3] : (LK.erase s3).card = 2)
      have hs1e : s1 ∈ LK.erase s3 := hLKer ▸ mem_insert_self _ _
      have hs2e : s2 ∈ LK.erase s3 := hLKer ▸ mem_insert_of_mem (mem_singleton_self _)
      have hs13 : s1 ≠ s3 := (mem_erase.mp hs1e).1; have hs1 : s1 ∈ LK := (mem_erase.mp hs1e).2
      have hs23 : s2 ≠ s3 := (mem_erase.mp hs2e).1; have hs2 : s2 ∈ LK := (mem_erase.mp hs2e).2
      have hs1_R6 : (RK.filter (R.Adj s1)).card = 6 := by
        have htot := ctx.deg_R_add_B_K_disj (S := RK) inter_subset_right (mem_inter.mp hs1).2 (hLK_notRK s1 hs1)
        have hB0 : RK.filter (B.Adj s1) = ∅ := filter_eq_empty_iff.mpr fun r hr => hstarL s1 hs1e r hr
        rw [hB0, card_empty, hRK6] at htot; omega
      have hs2_R6 : (RK.filter (R.Adj s2)).card = 6 := by
        have htot := ctx.deg_R_add_B_K_disj (S := RK) inter_subset_right (mem_inter.mp hs2).2 (hLK_notRK s2 hs2)
        have hB0 : RK.filter (B.Adj s2) = ∅ := filter_eq_empty_iff.mpr fun r hr => hstarL s2 hs2e r hr
        rw [hB0, card_empty, hRK6] at htot; omega
      by_cases hs3R2 : 2 ≤ (RK.filter (R.Adj s3)).card
      · have hm0 : (RK.filter fun r => ¬ R.Adj r s1).card ≤ 1 := by
          have hEq : RK.filter (fun r => R.Adj r s1) = RK.filter (R.Adj s1) := by ext r; simp only [mem_filter, R.adj_comm]
          have := card_filter_add_neg' RK (fun r => R.Adj r s1); rw [hEq, hs1_R6, hRK6] at this; omega
        exact h3_contra s1 hs1 s2 hs2 s3 hs3 hs12 hs13 hs23 hm0 (by omega) hs3R2
      · -- `deg_R(s3, RK) <= 1` -> `deg_B(s3, RK) >= 5` -> `p` has `<= 1` blue in `RK` -> `insert p Q` misses `<= 1` red!
        have hs3B5 : 5 ≤ (RK.filter (B.Adj s3)).card := by
          have htot := ctx.deg_R_add_B_K_disj (S := RK) inter_subset_right (mem_inter.mp hs3).2 (hLK_notRK s3 hs3)
          rw [hRK6] at htot; omega
        have hpRK : p ∉ RK := fun hm => Finset.disjoint_left.mp ctx.hdisj hpL (hRRows (mem_inter.mp hm).1)
        have hpW : p ∉ W := fun hm => by rw [hWDef] at hm; exact (mem_erase.mp hm).1 rfl
        have hs3p : s3 ≠ p := fun he => Finset.disjoint_left.mp ctx.hdisj hpL (he ▸ hLRows (mem_inter.mp hs3).1)
        have hpB1 := (hqB_sub RK Subset.rfl).deg3_forces_other_le1 hW4 hdisj_RKW (by omega) ctx.hnoB
          (hLK_notRK s3 hs3) (hLK_notW s3 hs3) hpRK hpW hs3p (by omega)
        have hp_miss1 : (RK.filter fun r => ¬ R.Adj r p).card ≤ 1 := by
          have hEq : RK.filter (fun r => ¬ R.Adj r p) = RK.filter (B.Adj p) := by
            ext r; simp only [mem_filter]
            exact ⟨fun ⟨hr, hnr⟩ => ⟨hr, ((ctx.cross_B_iff_not_R hpL (hRRows (mem_inter.mp hr).1)).mpr hnr).symm⟩,
              fun ⟨hr, hB⟩ => ⟨hr, (ctx.cross_B_iff_not_R hpL (hRRows (mem_inter.mp hr).1)).mp hB.symm⟩⟩
          rw [hEq]; exact hpB1
        have hqR_pQ := hqR_ins RK Subset.rfl hRh p hpQ hp_miss1
        have hdisj_RKpQ : Disjoint RK (insert p Q) := (ctx.hdisj.mono (insert_subset hpL hQLabs) (inter_subset_left.trans hRRows)).symm
        have hs1_notU : s1 ∉ insert p Q := fun hm => Finset.disjoint_left.mp ctx.hdisj (insert_subset hpL hQLabs hm) (hLRows (mem_inter.mp hs1).1)
        have hs2_notU : s2 ∉ insert p Q := fun hm => Finset.disjoint_left.mp ctx.hdisj (insert_subset hpL hQLabs hm) (hLRows (mem_inter.mp hs2).1)
        have hle1 := hqR_pQ.deg3_forces_other_le1 (by rw [card_insert_of_notMem hpQ, hQ3]) hdisj_RKpQ (by omega) ctx.hnoR
          (hLK_notRK s1 hs1) hs1_notU (hLK_notRK s2 hs2) hs2_notU hs12 (by omega)
        omega
    · -- Blue star centered in `RK` at `r0`: every `l ∈ LK` has `<= 1` blue link -> `>= 5` red links!
      have hall_B1 : ∀ l ∈ LK, (RK.filter (B.Adj l)).card ≤ 1 := fun l hl => by
        have hsub : RK.filter (B.Adj l) ⊆ {r0} := fun r hr => by
          by_contra hne
          exact hstarR l hl r (mem_erase.mpr ⟨by simpa using hne, (mem_filter.mp hr).1⟩) (mem_filter.mp hr).2
        exact (card_le_card hsub).trans (by simp)
      have hall_R5 : ∀ l ∈ LK, 5 ≤ (RK.filter (R.Adj l)).card := fun l hl => by
        have htot := ctx.deg_R_add_B_K_disj (S := RK) inter_subset_right (mem_inter.mp hl).2 (hLK_notRK l hl)
        have := hall_B1 l hl; rw [hRK6] at htot; omega
      have hm1 : (RK.filter fun r => ¬ R.Adj r l1).card ≤ 1 := by
        have hEq : RK.filter (fun r => R.Adj r l1) = RK.filter (R.Adj l1) := by ext r; simp only [mem_filter, R.adj_comm]
        have htot := card_filter_add_neg' RK (fun r => R.Adj r l1)
        have h5 := hall_R5 l1 hl1; rw [hEq, hRK6] at htot; omega
      exact h3_contra l1 hl1 l2 hl2 l3 hl3 hl12 hl13 hl23 hm1 (by have := hall_R5 l2 hl2; omega) (by have := hall_R5 l3 hl3; omega)
  · by_cases hx2 : LK.card = 2
    · -- **Case `x = 2, y = 7`:**
      have hRK7 : RK.card = 7 := by omega
      obtain ⟨l1, l2, hl12, hLKeq⟩ := Finset.card_eq_two.mp hx2
      have hl1 : l1 ∈ LK := hLKeq ▸ mem_insert_self _ _
      have hl2 : l2 ∈ LK := hLKeq ▸ mem_insert_of_mem (mem_singleton_self _)
      have hLK_notRK : ∀ l ∈ LK, l ∉ RK := fun l hl hm => Finset.disjoint_left.mp hdisj_LK_RK hl hm
      have hLK_notW : ∀ l ∈ LK, l ∉ W := fun l hl hm => Finset.disjoint_left.mp ctx.hdisj (hWLabs hm) (hLRows (mem_inter.mp hl).1)
      have hLK_notQ : ∀ l ∈ LK, l ∉ Q := fun l hl hm => Finset.disjoint_left.mp ctx.hdisj (hQLabs hm) (hLRows (mem_inter.mp hl).1)
      rcases hExtra with hLX | hRh
      · -- **Subcase `x = 2`, NO extra row (`L = X`):** one of `{l1, l2}` is full red (`x_red`), the other is full blue (`x_blue`)!
        have hl1X : l1 ∈ X := hLX ▸ (mem_inter.mp hl1).1
        have hl2X : l2 ∈ X := hLX ▸ (mem_inter.mp hl2).1
        have htot1 := ctx.deg_R_add_B_K_disj (S := RK) inter_subset_right (mem_inter.mp hl1).2 (hLK_notRK l1 hl1)
        have htot2 := ctx.deg_R_add_B_K_disj (S := RK) inter_subset_right (mem_inter.mp hl2).2 (hLK_notRK l2 hl2)
        rw [hRK7] at htot1 htot2
        have hpair_full : (∃ xr xb, xr ∈ LK ∧ xb ∈ LK ∧ (∀ r ∈ RK, R.Adj xr r) ∧ 4 ≤ (RK.filter (B.Adj xb)).card) := by
          by_cases h1R : 4 ≤ (RK.filter (R.Adj l1)).card
          · -- `l2` cannot have ANY red neighbor in `RK` (else pick another red neighbor of `l1` -> 2 disjoint red links)!
            have hl2_R0 : ∀ r ∈ RK, ¬ R.Adj l2 r := fun r hr hR2r => by
              obtain ⟨r', hr'e⟩ := Finset.card_pos.mp
                (by have := Finset.pred_card_le_card_erase (s := RK.filter (R.Adj l1)) (a := r); omega : 0 < ((RK.filter (R.Adj l1)).erase r).card)
              exact hnoR2 l1 hl1X l2 hl2X hl12 r' (mem_inter.mp (mem_filter.mp (mem_erase.mp hr'e).2).1).1
                r (mem_inter.mp hr).1 (mem_erase.mp hr'e).1 (mem_filter.mp (mem_erase.mp hr'e).2).2 hR2r
            have hl2_B7 : (RK.filter (B.Adj l2)).card = 7 := by
              have hR0 : RK.filter (R.Adj l2) = ∅ := filter_eq_empty_iff.mpr hl2_R0
              rw [hR0, card_empty] at htot2; omega
            -- Now `l1` cannot have ANY blue neighbor in `RK` -> `l1` is FULL red to `RK`!
            have hl1_fullR : ∀ r ∈ RK, R.Adj l1 r := fun r hr => by
              by_contra hnr
              have hB1r : B.Adj l1 r := (ctx.hK l1 (mem_inter.mp hl1).2 r (mem_inter.mp hr).2
                (fun he => hLK_notRK l1 hl1 (he ▸ hr))).resolve_left hnr
              obtain ⟨r', hr'e⟩ := Finset.card_pos.mp
                (by have := Finset.pred_card_le_card_erase (s := RK.filter (B.Adj l2)) (a := r); omega : 0 < ((RK.filter (B.Adj l2)).erase r).card)
              exact hnoB2 l1 (mem_inter.mp hl1).1 l2 (mem_inter.mp hl2).1 hl12 r (mem_inter.mp hr).1
                r' (mem_inter.mp (mem_filter.mp (mem_erase.mp hr'e).2).1).1 (mem_erase.mp hr'e).1.symm hB1r (mem_filter.mp (mem_erase.mp hr'e).2).2
            exact ⟨l1, l2, hl1, hl2, hl1_fullR, by omega⟩
          · have h1B : 4 ≤ (RK.filter (B.Adj l1)).card := by omega
            have hl2_B0 : ∀ r ∈ RK, ¬ B.Adj l2 r := fun r hr hB2r => by
              obtain ⟨r', hr'e⟩ := Finset.card_pos.mp
                (by have := Finset.pred_card_le_card_erase (s := RK.filter (B.Adj l1)) (a := r); omega : 0 < ((RK.filter (B.Adj l1)).erase r).card)
              exact hnoB2 l1 (mem_inter.mp hl1).1 l2 (mem_inter.mp hl2).1 hl12 r' (mem_inter.mp (mem_filter.mp (mem_erase.mp hr'e).2).1).1
                r (mem_inter.mp hr).1 (mem_erase.mp hr'e).1 (mem_filter.mp (mem_erase.mp hr'e).2).2 hB2r
            have hl2_fullR : ∀ r ∈ RK, R.Adj l2 r := fun r hr =>
              (ctx.hK l2 (mem_inter.mp hl2).2 r (mem_inter.mp hr).2 (fun he => hLK_notRK l2 hl2 (he ▸ hr))).resolve_right (hl2_B0 r hr)
            exact ⟨l2, l1, hl2, hl1, hl2_fullR, h1B⟩
        obtain ⟨xr, xb, hxrLK, hxbLK, hxr_red, hxb_B4⟩ := hpair_full
        have hB1 := ((hqB_sub RK Subset.rfl).deg3_internal_bounds hW4 hdisj_RKW (by omega) ctx.hnoB
          (hLK_notRK xb hxbLK) (hLK_notW xb hxbLK) (by omega)).2 hxb_B4
        have hRKJ2 : 2 ≤ (RK ∩ J).card := by
          have hsub : RK ⊆ (RK ∩ J) ∪ Z := fun r hr => by
            rcases mem_union.mp (hR_sub_JZ (mem_inter.mp hr).1) with hrJ | hrZ
            · exact mem_union_left _ (mem_inter.mpr ⟨hr, hrJ⟩)
            · exact mem_union_right _ hrZ
          have hc := (card_le_card hsub).trans (card_union_le _ _); omega
        exact surviving_seven_row_finish ctx inter_subset_right hRK7 hB1 hJRows hJ5 hRKJ2
          hpL (hQLabs hhQ) (hQLabs hq1Q) (hQLabs hq2Q) hph hpq1 hpq2 hq1h.symm hq2h.symm hq12
          (fun x hx => hR_Qh x (mem_inter.mp hx).1 q1 hq1e) (fun x hx => hR_Qh x (mem_inter.mp hx).1 q2 hq2e)
          (fun j hj => hJ_pQ j hj p (mem_insert_self _ _)) (fun j hj => hJ_pQ j hj h (mem_insert_of_mem hhQ))
          (Or.inl ⟨xr, mem_sdiff.mpr ⟨hLRows (mem_inter.mp hxrLK).1, hLK_notRK xr hxrLK⟩, hxr_red⟩)
      · -- **Subcase `x = 2`, EXTRA row (`RK` full red on `Q`!):**
        have hpRK : p ∉ RK := fun hm => Finset.disjoint_left.mp ctx.hdisj hpL (hRRows (mem_inter.mp hm).1)
        have hpW : p ∉ W := fun hm => by rw [hWDef] at hm; exact (mem_erase.mp hm).1 rfl
        by_cases hpB1 : (RK.filter (B.Adj p)).card ≤ 1
        · -- `insert p Q` misses `<= 1` red on `RK` AND `W` misses `0` blue! Opposite majorities `>= 4` -> `21 <= 1 + 1`!
          have hp_miss1 : (RK.filter fun r => ¬ R.Adj r p).card ≤ 1 := by
            have hEq : RK.filter (fun r => ¬ R.Adj r p) = RK.filter (B.Adj p) := by
              ext r; simp only [mem_filter]
              exact ⟨fun ⟨hr, hnr⟩ => ⟨hr, ((ctx.cross_B_iff_not_R hpL (hRRows (mem_inter.mp hr).1)).mpr hnr).symm⟩,
                fun ⟨hr, hB⟩ => ⟨hr, (ctx.cross_B_iff_not_R hpL (hRRows (mem_inter.mp hr).1)).mp hB.symm⟩⟩
            rw [hEq]; exact hpB1
          have hqR := hqR_ins RK Subset.rfl hRh p hpQ hp_miss1
          have hqB := hqB_sub RK Subset.rfl
          have hdisj_RKpQ : Disjoint RK (insert p Q) := (ctx.hdisj.mono (insert_subset hpL hQLabs) (inter_subset_left.trans hRRows)).symm
          have hl_notU : ∀ l ∈ LK, l ∉ insert p Q := fun l hl hm =>
            Finset.disjoint_left.mp ctx.hdisj (insert_subset hpL hQLabs hm) (hLRows (mem_inter.mp hl).1)
          have htot1 := ctx.deg_R_add_B_K_disj (S := RK) inter_subset_right (mem_inter.mp hl1).2 (hLK_notRK l1 hl1)
          have htot2 := ctx.deg_R_add_B_K_disj (S := RK) inter_subset_right (mem_inter.mp hl2).2 (hLK_notRK l2 hl2)
          rw [hRK7] at htot1 htot2
          have hE21 := ctx.edgeCount_R_add_B_K (S := RK) inter_subset_right; rw [hRK7] at hE21; norm_num at hE21
          by_cases h1R : 4 ≤ (RK.filter (R.Adj l1)).card
          · have h2R1 := hqR.deg3_forces_other_le1 (by rw [card_insert_of_notMem hpQ, hQ3]) hdisj_RKpQ (by omega) ctx.hnoR
              (hLK_notRK l1 hl1) (hl_notU l1 hl1) (hLK_notRK l2 hl2) (hl_notU l2 hl2) hl12 (by omega)
            have hR1 := (hqR.deg3_internal_bounds (by rw [card_insert_of_notMem hpQ, hQ3]) hdisj_RKpQ (by omega) ctx.hnoR
              (hLK_notRK l1 hl1) (hl_notU l1 hl1) (by omega)).2 h1R
            have hB1 := (hqB.deg3_internal_bounds hW4 hdisj_RKW (by omega) ctx.hnoB
              (hLK_notRK l2 hl2) (hLK_notW l2 hl2) (by omega)).2 (by omega)
            omega
          · have h1B : 4 ≤ (RK.filter (B.Adj l1)).card := by omega
            have h2B1 := hqB.deg3_forces_other_le1 hW4 hdisj_RKW (by omega) ctx.hnoB
              (hLK_notRK l1 hl1) (hLK_notW l1 hl1) (hLK_notRK l2 hl2) (hLK_notW l2 hl2) hl12 (by omega)
            have hB1 := (hqB.deg3_internal_bounds hW4 hdisj_RKW (by omega) ctx.hnoB
              (hLK_notRK l1 hl1) (hLK_notW l1 hl1) (by omega)).2 h1B
            have hR1 := (hqR.deg3_internal_bounds (by rw [card_insert_of_notMem hpQ, hQ3]) hdisj_RKpQ (by omega) ctx.hnoR
              (hLK_notRK l2 hl2) (hl_notU l2 hl2) (by omega)).2 (by omega)
            omega
        · -- `2 <= deg_B(p, RK)`: blue pair `(a, b)` via `p` forces both `l1, l2` to have `<= 2` blue; star gives one `s1` with `<= 1` blue!
          obtain ⟨a, haf, b, hbf, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (RK.filter (B.Adj p)).card)
          have haRK := (mem_filter.mp haf).1; have hbRK := (mem_filter.mp hbf).1
          have hqB := hqB_sub RK Subset.rfl
          have hall_Ble2 : ∀ l ∈ LK, (RK.filter (B.Adj l)).card ≤ 2 := fun l hl => by
            by_contra hge3
            have hlp : l ≠ p := fun he => Finset.disjoint_left.mp ctx.hdisj hpL (he ▸ hLRows (mem_inter.mp hl).1)
            have hp_le1 := hqB.deg3_forces_other_le1 hW4 hdisj_RKW (by omega) ctx.hnoB
              (hLK_notRK l hl) (hLK_notW l hl) hpRK hpW hlp (by omega)
            omega
          -- Pick `(s1, s2)` ordering `{l1, l2}` with `deg_B(s1, RK) <= 1`!
          have hex_s1 : ∃ s1 s2, s1 ∈ LK ∧ s2 ∈ LK ∧ s1 ≠ s2 ∧ (RK.filter (B.Adj s1)).card ≤ 1 := by
            rcases hBstar with hnone | ⟨s0, hs0, hstarL⟩ | ⟨r0, _, hstarR⟩
            · refine ⟨l1, l2, hl1, hl2, hl12, ?_⟩
              have h0 : RK.filter (B.Adj l1) = ∅ := filter_eq_empty_iff.mpr fun r hr => hnone l1 hl1 r hr
              rw [h0, card_empty]; omega
            · by_cases hs01 : s0 = l1
              · refine ⟨l2, l1, hl2, hl1, hl12.symm, ?_⟩
                have h0 : RK.filter (B.Adj l2) = ∅ := filter_eq_empty_iff.mpr fun r hr =>
                  hstarL l2 (mem_erase.mpr ⟨by rw [hs01]; exact hl12.symm, hl2⟩) r hr
                rw [h0, card_empty]; omega
              · refine ⟨l1, l2, hl1, hl2, hl12, ?_⟩
                have h0 : RK.filter (B.Adj l1) = ∅ := filter_eq_empty_iff.mpr fun r hr =>
                  hstarL l1 (mem_erase.mpr ⟨Ne.symm hs01, hl1⟩) r hr
                rw [h0, card_empty]; omega
            · refine ⟨l1, l2, hl1, hl2, hl12, ?_⟩
              have hsub : RK.filter (B.Adj l1) ⊆ {r0} := fun r hr => by
                by_contra hne; exact hstarR l1 hl1 r (mem_erase.mpr ⟨by simpa using hne, (mem_filter.mp hr).1⟩) (mem_filter.mp hr).2
              exact (card_le_card hsub).trans (by simp)
          obtain ⟨s1, s2, hs1, hs2, hs12, hs1B1⟩ := hex_s1
          have hs1_miss1 : (RK.filter fun r => ¬ R.Adj r s1).card ≤ 1 := by
            have hsub : RK.filter (fun r => ¬ R.Adj r s1) ⊆ RK.filter (B.Adj s1) := fun r hr =>
              mem_filter.mpr ⟨(mem_filter.mp hr).1, ((ctx.hK r (mem_inter.mp (mem_filter.mp hr).1).2 s1
                (mem_inter.mp hs1).2 (fun he => hLK_notRK s1 hs1 (he ▸ (mem_filter.mp hr).1))).resolve_left (mem_filter.mp hr).2).symm⟩
            exact (card_le_card hsub).trans hs1B1
          have hqR := hqR_ins RK Subset.rfl hRh s1 (hLK_notQ s1 hs1) hs1_miss1
          have hdisj_RKs1Q : Disjoint RK (insert s1 Q) := Finset.disjoint_left.mpr fun r hr hm => by
            rcases mem_insert.mp hm with rfl | hq
            · exact hLK_notRK r hs1 hr
            · exact Finset.disjoint_left.mp ctx.hdisj (hQLabs hq) (hRRows (mem_inter.mp hr).1)
          have hs2_notU : s2 ∉ insert s1 Q := fun hm => by
            rcases mem_insert.mp hm with he | hq; exact hs12 he.symm; exact hLK_notQ s2 hs2 hq
          have hs2_R5 : 5 ≤ (RK.filter (R.Adj s2)).card := by
            have htot := ctx.deg_R_add_B_K_disj (S := RK) inter_subset_right (mem_inter.mp hs2).2 (hLK_notRK s2 hs2)
            have := hall_Ble2 s2 hs2; rw [hRK7] at htot; omega
          have hR_le1 := (hqR.deg3_internal_bounds (by rw [card_insert_of_notMem (hLK_notQ s1 hs1), hQ3]) hdisj_RKs1Q (by omega) ctx.hnoR
            (hLK_notRK s2 hs2) hs2_notU (by omega)).2 (by omega)
          -- Delete one of `{a, b}` via `hqB.pair_delete_leaves_le1` -> 6 vertices with `<= 1` blue and `<= 1` red (`15 <= 2`)!
          have hdel := hqB.pair_delete_leaves_le1 hW4 hdisj_RKW (by omega) ctx.hnoB hpRK hpW haRK hbRK hab
            (mem_filter.mp haf).2 (mem_filter.mp hbf).2
          have hcontra6 : ∀ u ∈ RK, edgeCountIn B (RK.erase u) ≤ 1 → False := fun u hu hBu1 => by
            have hRu1 : edgeCountIn R (RK.erase u) ≤ 1 := by
              have h2a := two_mul_edgeCountIn R (RK.erase u); have h2b := two_mul_edgeCountIn R RK
              have hsub : ((RK.erase u) ×ˢ (RK.erase u)).filter (fun e => R.Adj e.1 e.2) ⊆ (RK ×ˢ RK).filter fun e => R.Adj e.1 e.2 :=
                filter_subset_filter _ (Finset.product_subset_product (erase_subset _ _) (erase_subset _ _))
              have hc := card_le_card hsub; unfold orderedEdgesIn at h2a h2b; omega
            have hE15 := ctx.edgeCount_R_add_B_K (S := RK.erase u) ((erase_subset _ _).trans inter_subset_right)
            rw [card_erase_of_mem hu, hRK7] at hE15; norm_num at hE15; omega
          rcases hdel with hBa | hBb
          · exact hcontra6 a haRK hBa
          · exact hcontra6 b hbRK hBb
    · -- **Case `x <= 1, y >= 8`:** take `D8 ⊆ RK` (`|D8| = 8`)!
      obtain ⟨D8, hD8RK, hD8c⟩ := exists_subset_card_eq (by omega : 8 ≤ RK.card)
      have hqB8 := hqB_sub D8 hD8RK
      have hdisj_D8W : Disjoint D8 W := hdisj_RKW.mono_left hD8RK
      have hpD8 : p ∉ D8 := fun hm => Finset.disjoint_left.mp ctx.hdisj hpL (hRRows (mem_inter.mp (hD8RK hm)).1)
      have hpW : p ∉ W := fun hm => by rw [hWDef] at hm; exact (mem_erase.mp hm).1 rfl
      have hhD8 : h ∉ D8 := fun hm => Finset.disjoint_left.mp ctx.hdisj (hQLabs hhQ) (hRRows (mem_inter.mp (hD8RK hm)).1)
      have hhW : h ∉ W := fun hm => Finset.disjoint_left.mp hdisj_QW hhQ hm
      by_cases hpairB : 2 ≤ (D8.filter (B.Adj p)).card ∨ 2 ≤ (D8.filter (B.Adj h)).card
      · -- Blue pair via `p` or `h`: delete one end -> `D7` (`|D7| = 7`, `edgeCountIn B D7 <= 1`) -> `surviving_seven_row_finish` (Mode B)!
        have hex_del : ∃ u ∈ D8, edgeCountIn B (D8.erase u) ≤ 1 := by
          rcases hpairB with hp2 | hh2
          · obtain ⟨a, haf, b, hbf, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (D8.filter (B.Adj p)).card)
            rcases hqB8.pair_delete_leaves_le1 hW4 hdisj_D8W (by omega) ctx.hnoB hpD8 hpW
              (mem_filter.mp haf).1 (mem_filter.mp hbf).1 hab (mem_filter.mp haf).2 (mem_filter.mp hbf).2 with h1 | h2
            · exact ⟨a, (mem_filter.mp haf).1, h1⟩
            · exact ⟨b, (mem_filter.mp hbf).1, h2⟩
          · obtain ⟨a, haf, b, hbf, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (D8.filter (B.Adj h)).card)
            rcases hqB8.pair_delete_leaves_le1 hW4 hdisj_D8W (by omega) ctx.hnoB hhD8 hhW
              (mem_filter.mp haf).1 (mem_filter.mp hbf).1 hab (mem_filter.mp haf).2 (mem_filter.mp hbf).2 with h1 | h2
            · exact ⟨a, (mem_filter.mp haf).1, h1⟩
            · exact ⟨b, (mem_filter.mp hbf).1, h2⟩
        obtain ⟨u, huD8, hB1⟩ := hex_del
        set D7 := D8.erase u
        have hD7c : D7.card = 7 := by rw [card_erase_of_mem huD8, hD8c]
        have hD7RK : D7 ⊆ RK := (erase_subset _ _).trans hD8RK
        have hD7J2 : 2 ≤ (D7 ∩ J).card := by
          have hsub : D7 ⊆ (D7 ∩ J) ∪ Z := fun r hr => by
            rcases mem_union.mp (hR_sub_JZ (mem_inter.mp (hD7RK hr)).1) with hrJ | hrZ
            · exact mem_union_left _ (mem_inter.mpr ⟨hr, hrJ⟩)
            · exact mem_union_right _ hrZ
          have hc := (card_le_card hsub).trans (card_union_le _ _); omega
        have huR : u ∈ Rrows := (mem_inter.mp (hD8RK huD8)).1
        exact surviving_seven_row_finish ctx (hD7RK.trans inter_subset_right) hD7c hB1 hJRows hJ5 hD7J2
          hpL (hQLabs hhQ) (hQLabs hq1Q) (hQLabs hq2Q) hph hpq1 hpq2 hq1h.symm hq2h.symm hq12
          (fun x hx => hR_Qh x (mem_inter.mp (hD7RK hx)).1 q1 hq1e)
          (fun x hx => hR_Qh x (mem_inter.mp (hD7RK hx)).1 q2 hq2e)
          (fun j hj => hJ_pQ j hj p (mem_insert_self _ _)) (fun j hj => hJ_pQ j hj h (mem_insert_of_mem hhQ))
          (Or.inr ⟨u, mem_sdiff.mpr ⟨hRRows huR, fun hm => (mem_erase.mp hm).1 rfl⟩, hR_Qh u huR q1 hq1e, hR_Qh u huR q2 hq2e⟩)
      · -- Both `p` and `h` have `<= 1` blue contact on `D8`, so `insert p Q` has `<= 2` red misses TOTAL on `D8`!
        push Not at hpairB
        have hmiss2 : ((D8 ×ˢ insert p Q).filter fun e => ¬ R.Adj e.1 e.2).card ≤ 2 := by
          have hsub : (D8 ×ˢ insert p Q).filter (fun e => ¬ R.Adj e.1 e.2) ⊆
              ((D8.filter (B.Adj p)).image fun r => (r, p)) ∪ ((D8.filter (B.Adj h)).image fun r => (r, h)) := by
            intro e he
            obtain ⟨hpm, hnr⟩ := mem_filter.mp he
            obtain ⟨hrD, ha⟩ := mem_product.mp hpm
            have hrR : e.1 ∈ Rows := hRRows (mem_inter.mp (hD8RK hrD)).1
            rcases mem_insert.mp ha with rfl | haQ
            · exact mem_union_left _ (mem_image.mpr ⟨e.1, mem_filter.mpr ⟨hrD, ((ctx.cross_B_iff_not_R hpL hrR).mpr hnr).symm⟩, rfl⟩)
            · by_cases hah : e.2 = h
              · subst hah
                exact mem_union_right _ (mem_image.mpr ⟨e.1, mem_filter.mpr ⟨hrD, ((ctx.cross_B_iff_not_R (hQLabs hhQ) hrR).mpr hnr).symm⟩, rfl⟩)
              · exact (hnr (hR_Qh e.1 (mem_inter.mp (hD8RK hrD)).1 e.2 (mem_erase.mpr ⟨hah, haQ⟩))).elim
          exact (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le |>.trans (by omega)))
        have hqR8 : QuartetOK R D8 (insert p Q) := quartetOK_of_total_miss2 (by rw [card_insert_of_notMem hpQ, hQ3]) hmiss2
        have hdisj_D8pQ : Disjoint D8 (insert p Q) := (ctx.hdisj.mono (insert_subset hpL hQLabs) ((hD8RK.trans inter_subset_left).trans hRRows)).symm
        have hR8 := hqR8.eight_edges_le8 (by rw [card_insert_of_notMem hpQ, hQ3]) hdisj_D8pQ hD8c ctx.hnoR
        have hB8 := hqB8.eight_edges_le8 hW4 hdisj_D8W hD8c ctx.hnoB
        have hE28 := ctx.edgeCount_R_add_B_K (hD8RK.trans inter_subset_right)
        rw [hD8c] at hE28; norm_num at hE28; omega

/-- **Finishing the `k = 0` Five-Row Boundary (Paper §11.3 lines 3775-3800).** -/
private theorem five_strict_finish_k_zero {V : Type*} [Fintype V] [DecidableEq V]
    {R B : SimpleGraph V} {Labs Rows K : Finset V}
    (ctx : AugCtx R B Labs Rows K)
    (h5 : (Rows.filter fun r => 5 ≤ (Labs.filter (R.Adj r)).card).card = 5)
    {P : Finset V} (hPLabs : P ⊆ Labs) (hP5 : P.card = 5) {p : V} (hpP : p ∈ P)
    (hX_P : ∀ x ∈ Rows.filter fun r => 5 ≤ (Labs.filter (R.Adj r)).card, ∀ y ∈ P, R.Adj x y)
    (hX_Q : ∀ x ∈ Rows.filter fun r => 5 ≤ (Labs.filter (R.Adj r)).card, ∀ q ∈ Labs \ P, B.Adj x q)
    (hJ_eq : ∀ s ∈ Rows.filter fun r => (Labs.filter (R.Adj r)).card = 4, Labs.filter (R.Adj s) = insert p (Labs \ P)) :
    False := by
  set X := Rows.filter fun r => 5 ≤ (Labs.filter (R.Adj r)).card
  set J := Rows.filter fun r => (Labs.filter (R.Adj r)).card = 4
  set Z := Rows.filter fun r => 5 ≤ (Labs.filter (B.Adj r)).card
  set Q := Labs \ P
  set W := P.erase p
  have hXRows : X ⊆ Rows := filter_subset _ _
  have hJRows : J ⊆ Rows := filter_subset _ _
  have hZRows : Z ⊆ Rows := filter_subset _ _
  have hQLabs : Q ⊆ Labs := sdiff_subset
  have hQ3 : Q.card = 3 := by rw [card_sdiff_of_subset hPLabs, ctx.hLabs, hP5]
  have hWLabs : W ⊆ Labs := (erase_subset p P).trans hPLabs
  have hW4 : W.card = 4 := by rw [card_erase_of_mem hpP, hP5]
  have hpL : p ∈ Labs := hPLabs hpP
  have hpQ : p ∉ Q := fun hm => (mem_sdiff.mp hm).2 hpP
  have hdisj_QW : Disjoint Q W := Finset.disjoint_left.mpr fun a h1 h2 => (mem_sdiff.mp h1).2 (erase_subset p P h2)
  have hZ5 : Z.card ≤ 5 := aug_strict_le_five ctx.swap
  have hdisj_XJ : Disjoint X J := Finset.disjoint_left.mpr fun r h1 h2 => by
    have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
  have hdisj_XZ : Disjoint X Z := Finset.disjoint_left.mpr fun r h1 h2 => by
    have htot := ctx.deg_R_add_B_labs Subset.rfl (mem_filter.mp h1).1; rw [ctx.hLabs] at htot
    have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
  have hdisj_JZ : Disjoint J Z := Finset.disjoint_left.mpr fun r h1 h2 => by
    have htot := ctx.deg_R_add_B_labs Subset.rfl (mem_filter.mp h1).1; rw [ctx.hLabs] at htot
    have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
  have hRows_cov : Rows ⊆ X ∪ J ∪ Z := fun r hr => by
    have htot := ctx.deg_R_add_B_labs Subset.rfl hr; rw [ctx.hLabs] at htot
    by_cases hR5 : 5 ≤ (Labs.filter (R.Adj r)).card
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hr, hR5⟩))
    · by_cases hR4 : (Labs.filter (R.Adj r)).card = 4
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hr, hR4⟩))
      · exact mem_union_right _ (mem_filter.mpr ⟨hr, by omega⟩)
  have hJ5 : 5 ≤ J.card := by
    have hc := (card_le_card hRows_cov).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le X J) _))
    rw [ctx.hRows, h5] at hc; omega
  have hX_W : ∀ x ∈ X, ∀ w ∈ W, R.Adj x w := fun x hx w hw => hX_P x hx w (erase_subset p P hw)
  have hJ_pQ : ∀ j ∈ J, ∀ a ∈ insert p Q, R.Adj j a := fun j hj a ha =>
    (mem_filter.mp ((hJ_eq j hj).symm ▸ ha)).2
  have hJ_W : ∀ j ∈ J, ∀ w ∈ W, B.Adj j w := fun j hj w hw =>
    (ctx.cross_B_iff_not_R (hWLabs hw) (hJRows hj)).mpr fun hRjw => by
      have hm : w ∈ insert p Q := (hJ_eq j hj) ▸ mem_filter.mpr ⟨hWLabs hw, hRjw⟩
      rcases mem_insert.mp hm with rfl | hq
      · exact (mem_erase.mp hw).1 rfl
      · exact Finset.disjoint_left.mp hdisj_QW hq hw
  have hne_LaR : ∀ a ∈ Labs, ∀ r ∈ Rows, a ≠ r := fun a ha r hr he => Finset.disjoint_left.mp ctx.hdisj ha (he ▸ hr)
  have hne_RLa : ∀ r ∈ Rows, ∀ a ∈ Labs, r ≠ a := fun r hr a ha => (hne_LaR a ha r hr).symm
  have hne_QW : ∀ q ∈ Q, ∀ w ∈ W, q ≠ w := fun q hq w hw he => Finset.disjoint_left.mp hdisj_QW hq (he ▸ hw)
  -- **Red restriction (Paper line 3775):** no `z ∈ Z` meets both `W` and `Q` in red!
  have hZ_no_red_WQ : ∀ z ∈ Z, ∀ w ∈ W, R.Adj z w → ∀ q ∈ Q, ¬ R.Adj z q := by
    intro z hz w1 hw1W hRzw q1 hq1Q hRzq
    obtain ⟨w2, w3, _, hw23, _, _, hWer⟩ := Finset.card_eq_three.mp (by rw [card_erase_of_mem hw1W, hW4] : (W.erase w1).card = 3)
    have hw2e : w2 ∈ W.erase w1 := hWer ▸ by simp
    have hw3e : w3 ∈ W.erase w1 := hWer ▸ by simp
    have hw21 : w2 ≠ w1 := (mem_erase.mp hw2e).1; have hw2W : w2 ∈ W := (mem_erase.mp hw2e).2
    have hw31 : w3 ≠ w1 := (mem_erase.mp hw3e).1; have hw3W : w3 ∈ W := (mem_erase.mp hw3e).2
    obtain ⟨q2, hq2e⟩ := Finset.card_pos.mp (by rw [card_erase_of_mem hq1Q, hQ3]; omega : 0 < (Q.erase q1).card)
    have hq21 : q2 ≠ q1 := (mem_erase.mp hq2e).1; have hq2Q : q2 ∈ Q := (mem_erase.mp hq2e).2
    obtain ⟨X3, hX3, hX3c⟩ := exists_subset_card_eq (by omega : 3 ≤ X.card)
    obtain ⟨x1, x2, x3, hx12, hx13, hx23, hX3eq⟩ := Finset.card_eq_three.mp hX3c
    have hx1X : x1 ∈ X := hX3 (hX3eq ▸ by simp)
    have hx2X : x2 ∈ X := hX3 (hX3eq ▸ by simp)
    have hx3X : x3 ∈ X := hX3 (hX3eq ▸ by simp)
    obtain ⟨j1, hj1J, j2, hj2J, hj12⟩ := Finset.one_lt_card.mp (by omega : 1 < J.card)
    have hne_ZX : ∀ x ∈ X, z ≠ x := fun x hx he => Finset.disjoint_left.mp hdisj_XZ hx (he ▸ hz)
    have hne_ZJ : ∀ j ∈ J, z ≠ j := fun j hj he => Finset.disjoint_left.mp hdisj_JZ hj (he ▸ hz)
    have hne_XJ : ∀ x ∈ X, ∀ j ∈ J, x ≠ j := fun x hx j hj he => Finset.disjoint_left.mp hdisj_XJ hx (he ▸ hj)
    have hne_pW : ∀ w ∈ W, p ≠ w := fun w hw he => (mem_erase.mp hw).1 he.symm
    have hne_pQ : ∀ q ∈ Q, p ≠ q := fun q hq he => hpQ (he ▸ hq)
    -- Red `C_{12}`: `z - w1 - x1 - w2 - x2 - w3 - x3 - p - j1 - q2 - j2 - q1 - z`!
    apply ctx.hnoR
    refine cycle12_of_12 z w1 x1 w2 x2 w3 x3 p j1 q2 j2 q1 ?_
      hRzw (hX_W x1 hx1X w1 hw1W).symm (hX_W x1 hx1X w2 hw2W) (hX_W x2 hx2X w2 hw2W).symm
      (hX_W x2 hx2X w3 hw3W) (hX_W x3 hx3X w3 hw3W).symm (hX_P x3 hx3X p hpP) (hJ_pQ j1 hj1J p (mem_insert_self _ _)).symm
      (hJ_pQ j1 hj1J q2 (mem_insert_of_mem hq2Q)) (hJ_pQ j2 hj2J q2 (mem_insert_of_mem hq2Q)).symm
      (hJ_pQ j2 hj2J q1 (mem_insert_of_mem hq1Q)) hRzq.symm
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
    refine ⟨⟨hne_RLa z (hZRows hz) w1 (hWLabs hw1W), hne_ZX x1 hx1X, hne_RLa z (hZRows hz) w2 (hWLabs hw2W),
      hne_ZX x2 hx2X, hne_RLa z (hZRows hz) w3 (hWLabs hw3W), hne_ZX x3 hx3X, hne_RLa z (hZRows hz) p hpL,
      hne_ZJ j1 hj1J, hne_RLa z (hZRows hz) q2 (hQLabs hq2Q), hne_ZJ j2 hj2J, hne_RLa z (hZRows hz) q1 (hQLabs hq1Q)⟩,
      ⟨hne_LaR w1 (hWLabs hw1W) x1 (hXRows hx1X), hw21.symm, hne_LaR w1 (hWLabs hw1W) x2 (hXRows hx2X),
      hw31.symm, hne_LaR w1 (hWLabs hw1W) x3 (hXRows hx3X), (hne_pW w1 hw1W).symm, hne_LaR w1 (hWLabs hw1W) j1 (hJRows hj1J),
      (hne_QW q2 hq2Q w1 hw1W).symm, hne_LaR w1 (hWLabs hw1W) j2 (hJRows hj2J), (hne_QW q1 hq1Q w1 hw1W).symm⟩,
      ⟨hne_RLa x1 (hXRows hx1X) w2 (hWLabs hw2W), hx12, hne_RLa x1 (hXRows hx1X) w3 (hWLabs hw3W),
      hx13, hne_RLa x1 (hXRows hx1X) p hpL, hne_XJ x1 hx1X j1 hj1J, hne_RLa x1 (hXRows hx1X) q2 (hQLabs hq2Q),
      hne_XJ x1 hx1X j2 hj2J, hne_RLa x1 (hXRows hx1X) q1 (hQLabs hq1Q)⟩,
      ⟨hne_LaR w2 (hWLabs hw2W) x2 (hXRows hx2X), hw23, hne_LaR w2 (hWLabs hw2W) x3 (hXRows hx3X),
      (hne_pW w2 hw2W).symm, hne_LaR w2 (hWLabs hw2W) j1 (hJRows hj1J), (hne_QW q2 hq2Q w2 hw2W).symm,
      hne_LaR w2 (hWLabs hw2W) j2 (hJRows hj2J), (hne_QW q1 hq1Q w2 hw2W).symm⟩,
      ⟨hne_RLa x2 (hXRows hx2X) w3 (hWLabs hw3W), hx23, hne_RLa x2 (hXRows hx2X) p hpL, hne_XJ x2 hx2X j1 hj1J,
      hne_RLa x2 (hXRows hx2X) q2 (hQLabs hq2Q), hne_XJ x2 hx2X j2 hj2J, hne_RLa x2 (hXRows hx2X) q1 (hQLabs hq1Q)⟩,
      ⟨hne_LaR w3 (hWLabs hw3W) x3 (hXRows hx3X), (hne_pW w3 hw3W).symm, hne_LaR w3 (hWLabs hw3W) j1 (hJRows hj1J),
      (hne_QW q2 hq2Q w3 hw3W).symm, hne_LaR w3 (hWLabs hw3W) j2 (hJRows hj2J), (hne_QW q1 hq1Q w3 hw3W).symm⟩,
      ⟨hne_RLa x3 (hXRows hx3X) p hpL, hne_XJ x3 hx3X j1 hj1J, hne_RLa x3 (hXRows hx3X) q2 (hQLabs hq2Q),
      hne_XJ x3 hx3X j2 hj2J, hne_RLa x3 (hXRows hx3X) q1 (hQLabs hq1Q)⟩,
      ⟨hne_LaR p hpL j1 (hJRows hj1J), hne_pQ q2 hq2Q, hne_LaR p hpL j2 (hJRows hj2J), hne_pQ q1 hq1Q⟩,
      ⟨hne_RLa j1 (hJRows hj1J) q2 (hQLabs hq2Q), hj12, hne_RLa j1 (hJRows hj1J) q1 (hQLabs hq1Q)⟩,
      ⟨hne_LaR q2 (hQLabs hq2Q) j2 (hJRows hj2J), hq21⟩,
      ⟨hne_RLa j2 (hJRows hj2J) q1 (hQLabs hq1Q), by simp⟩⟩
  -- **Case `b <= 1` (`Z.card <= 1`, Paper line 3777):**
  by_cases hb1 : Z.card ≤ 1
  · have hJK_le5 : (K ∩ J).card ≤ 5 :=
      common_full_quartet_both_colors_le_five ctx inter_subset_left (insert_subset hpL hQLabs)
        (by rw [card_insert_of_notMem hpQ, hQ3]) hWLabs hW4
        (fun x hx a ha => hJ_pQ x (mem_inter.mp hx).2 a ha) (fun x hx w hw => hJ_W x (mem_inter.mp hx).2 w hw)
    have hK_cov : K ⊆ (K ∩ X) ∪ (K ∩ J) ∪ Z := fun k hk => by
      rcases mem_union.mp (hRows_cov (ctx.hKRows hk)) with hXJ | hZ
      · rcases mem_union.mp hXJ with hX | hJ
        · exact mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨hk, hX⟩))
        · exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨hk, hJ⟩))
      · exact mem_union_right _ hZ
    have hK_sum := (card_le_card hK_cov).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
    rw [ctx.hKcard] at hK_sum
    have hKX_le5 : (K ∩ X).card ≤ 5 := (card_le_card inter_subset_right).trans (le_of_eq h5)
    have hKX3 : 3 ≤ (K ∩ X).card := by omega
    have hKJ3 : 3 ≤ (K ∩ J).card := by omega
    -- No 2 disjoint monochromatic links across `X, J`!
    have hno2_same : (∀ u1 ∈ X, ∀ u2 ∈ X, u1 ≠ u2 → ∀ v1 ∈ J, ∀ v2 ∈ J, v1 ≠ v2 → R.Adj u1 v1 → R.Adj u2 v2 → False) ∧
        (∀ u1 ∈ X, ∀ u2 ∈ X, u1 ≠ u2 → ∀ v1 ∈ J, ∀ v2 ∈ J, v1 ≠ v2 → B.Adj u1 v1 → B.Adj u2 v2 → False) := by
      have hne_XJ : ∀ x ∈ X, ∀ j ∈ J, x ≠ j := fun x hx j hj he => Finset.disjoint_left.mp hdisj_XJ hx (he ▸ hj)
      constructor
      · intro u1 hu1 u2 hu2 hu12 v1 hv1 v2 hv2 hv12 hR1 hR2
        obtain ⟨x1, x2, _, hx12, _, _, hXer⟩ := Finset.card_eq_three.mp
          (by rw [card_erase_of_mem (mem_erase.mpr ⟨hu12.symm, hu2⟩), card_erase_of_mem hu1, h5] : ((X.erase u1).erase u2).card = 3)
        have hx1e : x1 ∈ (X.erase u1).erase u2 := hXer ▸ by simp
        have hx2e : x2 ∈ (X.erase u1).erase u2 := hXer ▸ by simp
        have hx1u2 := (mem_erase.mp hx1e).1; have hx1u1 := (mem_erase.mp (mem_erase.mp hx1e).2).1; have hx1X := (mem_erase.mp (mem_erase.mp hx1e).2).2
        have hx2u2 := (mem_erase.mp hx2e).1; have hx2u1 := (mem_erase.mp (mem_erase.mp hx2e).2).1; have hx2X := (mem_erase.mp (mem_erase.mp hx2e).2).2
        obtain ⟨j1, hj1e⟩ := Finset.card_pos.mp
          (by rw [card_erase_of_mem (mem_erase.mpr ⟨hv12.symm, hv2⟩), card_erase_of_mem hv1]; omega : 0 < ((J.erase v1).erase v2).card)
        have hj1v2 := (mem_erase.mp hj1e).1; have hj1v1 := (mem_erase.mp (mem_erase.mp hj1e).2).1; have hj1J := (mem_erase.mp (mem_erase.mp hj1e).2).2
        obtain ⟨W3, hW3, hW3c⟩ := exists_subset_card_eq (by omega : 3 ≤ W.card)
        obtain ⟨w1, w2, w3, hw12, hw13, hw23, hW3eq⟩ := Finset.card_eq_three.mp hW3c
        have hw1W : w1 ∈ W := hW3 (hW3eq ▸ by simp)
        have hw2W : w2 ∈ W := hW3 (hW3eq ▸ by simp)
        have hw3W : w3 ∈ W := hW3 (hW3eq ▸ by simp)
        obtain ⟨q1, hq1Q, q2, hq2Q, hq12⟩ := Finset.one_lt_card.mp (by omega : 1 < Q.card)
        apply ctx.hnoR
        refine cycle12_of_12 u1 w1 x1 w2 x2 w3 u2 v2 q1 j1 q2 v1 ?_
          (hX_W u1 hu1 w1 hw1W) (hX_W x1 hx1X w1 hw1W).symm (hX_W x1 hx1X w2 hw2W) (hX_W x2 hx2X w2 hw2W).symm
          (hX_W x2 hx2X w3 hw3W) (hX_W u2 hu2 w3 hw3W).symm hR2 (hJ_pQ v2 hv2 q1 (mem_insert_of_mem hq1Q))
          (hJ_pQ j1 hj1J q1 (mem_insert_of_mem hq1Q)).symm (hJ_pQ j1 hj1J q2 (mem_insert_of_mem hq2Q))
          (hJ_pQ v1 hv1 q2 (mem_insert_of_mem hq2Q)).symm hR1.symm
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
        refine ⟨⟨hne_RLa u1 (hXRows hu1) w1 (hWLabs hw1W), hx1u1.symm, hne_RLa u1 (hXRows hu1) w2 (hWLabs hw2W),
          hx2u1.symm, hne_RLa u1 (hXRows hu1) w3 (hWLabs hw3W), hu12, hne_XJ u1 hu1 v2 hv2,
          hne_RLa u1 (hXRows hu1) q1 (hQLabs hq1Q), hne_XJ u1 hu1 j1 hj1J, hne_RLa u1 (hXRows hu1) q2 (hQLabs hq2Q), hne_XJ u1 hu1 v1 hv1⟩,
          ⟨hne_LaR w1 (hWLabs hw1W) x1 (hXRows hx1X), hw12, hne_LaR w1 (hWLabs hw1W) x2 (hXRows hx2X),
          hw13, hne_LaR w1 (hWLabs hw1W) u2 (hXRows hu2), hne_LaR w1 (hWLabs hw1W) v2 (hJRows hv2),
          (hne_QW q1 hq1Q w1 hw1W).symm, hne_LaR w1 (hWLabs hw1W) j1 (hJRows hj1J), (hne_QW q2 hq2Q w1 hw1W).symm, hne_LaR w1 (hWLabs hw1W) v1 (hJRows hv1)⟩,
          ⟨hne_RLa x1 (hXRows hx1X) w2 (hWLabs hw2W), hx12, hne_RLa x1 (hXRows hx1X) w3 (hWLabs hw3W),
          hx1u2, hne_XJ x1 hx1X v2 hv2, hne_RLa x1 (hXRows hx1X) q1 (hQLabs hq1Q),
          hne_XJ x1 hx1X j1 hj1J, hne_RLa x1 (hXRows hx1X) q2 (hQLabs hq2Q), hne_XJ x1 hx1X v1 hv1⟩,
          ⟨hne_LaR w2 (hWLabs hw2W) x2 (hXRows hx2X), hw23, hne_LaR w2 (hWLabs hw2W) u2 (hXRows hu2),
          hne_LaR w2 (hWLabs hw2W) v2 (hJRows hv2), (hne_QW q1 hq1Q w2 hw2W).symm, hne_LaR w2 (hWLabs hw2W) j1 (hJRows hj1J),
          (hne_QW q2 hq2Q w2 hw2W).symm, hne_LaR w2 (hWLabs hw2W) v1 (hJRows hv1)⟩,
          ⟨hne_RLa x2 (hXRows hx2X) w3 (hWLabs hw3W), hx2u2, hne_XJ x2 hx2X v2 hv2,
          hne_RLa x2 (hXRows hx2X) q1 (hQLabs hq1Q), hne_XJ x2 hx2X j1 hj1J, hne_RLa x2 (hXRows hx2X) q2 (hQLabs hq2Q), hne_XJ x2 hx2X v1 hv1⟩,
          ⟨hne_LaR w3 (hWLabs hw3W) u2 (hXRows hu2), hne_LaR w3 (hWLabs hw3W) v2 (hJRows hv2),
          (hne_QW q1 hq1Q w3 hw3W).symm, hne_LaR w3 (hWLabs hw3W) j1 (hJRows hj1J), (hne_QW q2 hq2Q w3 hw3W).symm, hne_LaR w3 (hWLabs hw3W) v1 (hJRows hv1)⟩,
          ⟨hne_XJ u2 hu2 v2 hv2, hne_RLa u2 (hXRows hu2) q1 (hQLabs hq1Q), hne_XJ u2 hu2 j1 hj1J, hne_RLa u2 (hXRows hu2) q2 (hQLabs hq2Q), hne_XJ u2 hu2 v1 hv1⟩,
          ⟨hne_RLa v2 (hJRows hv2) q1 (hQLabs hq1Q), hj1v2.symm, hne_RLa v2 (hJRows hv2) q2 (hQLabs hq2Q), hv12.symm⟩,
          ⟨hne_LaR q1 (hQLabs hq1Q) j1 (hJRows hj1J), hq12, hne_LaR q1 (hQLabs hq1Q) v1 (hJRows hv1)⟩,
          ⟨hne_RLa j1 (hJRows hj1J) q2 (hQLabs hq2Q), hj1v1⟩,
          ⟨hne_LaR q2 (hQLabs hq2Q) v1 (hJRows hv1), by simp⟩⟩
      · intro u1 hu1 u2 hu2 hu12 v1 hv1 v2 hv2 hv12 hB1 hB2
        obtain ⟨x1, x2, _, hx12, _, _, hXer⟩ := Finset.card_eq_three.mp
          (by rw [card_erase_of_mem (mem_erase.mpr ⟨hu12.symm, hu2⟩), card_erase_of_mem hu1, h5] : ((X.erase u1).erase u2).card = 3)
        have hx1e : x1 ∈ (X.erase u1).erase u2 := hXer ▸ by simp
        have hx2e : x2 ∈ (X.erase u1).erase u2 := hXer ▸ by simp
        have hx1u2 := (mem_erase.mp hx1e).1; have hx1u1 := (mem_erase.mp (mem_erase.mp hx1e).2).1; have hx1X := (mem_erase.mp (mem_erase.mp hx1e).2).2
        have hx2u2 := (mem_erase.mp hx2e).1; have hx2u1 := (mem_erase.mp (mem_erase.mp hx2e).2).1; have hx2X := (mem_erase.mp (mem_erase.mp hx2e).2).2
        obtain ⟨j1, hj1e⟩ := Finset.card_pos.mp
          (by rw [card_erase_of_mem (mem_erase.mpr ⟨hv12.symm, hv2⟩), card_erase_of_mem hv1]; omega : 0 < ((J.erase v1).erase v2).card)
        have hj1v2 := (mem_erase.mp hj1e).1; have hj1v1 := (mem_erase.mp (mem_erase.mp hj1e).2).1; have hj1J := (mem_erase.mp (mem_erase.mp hj1e).2).2
        obtain ⟨q1, q2, q3, hq12, hq13, hq23, hQeq⟩ := Finset.card_eq_three.mp hQ3
        have hq1Q : q1 ∈ Q := hQeq ▸ by simp
        have hq2Q : q2 ∈ Q := hQeq ▸ by simp
        have hq3Q : q3 ∈ Q := hQeq ▸ by simp
        obtain ⟨w1, hw1W, w2, hw2W, hw12⟩ := Finset.one_lt_card.mp (by omega : 1 < W.card)
        apply ctx.hnoB
        refine cycle12_of_12 u1 q1 x1 q2 x2 q3 u2 v2 w1 j1 w2 v1 ?_
          (hX_Q u1 hu1 q1 hq1Q) (hX_Q x1 hx1X q1 hq1Q).symm (hX_Q x1 hx1X q2 hq2Q) (hX_Q x2 hx2X q2 hq2Q).symm
          (hX_Q x2 hx2X q3 hq3Q) (hX_Q u2 hu2 q3 hq3Q).symm hB2 (hJ_W v2 hv2 w1 hw1W)
          (hJ_W j1 hj1J w1 hw1W).symm (hJ_W j1 hj1J w2 hw2W) (hJ_W v1 hv1 w2 hw2W).symm hB1.symm
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
        refine ⟨⟨hne_RLa u1 (hXRows hu1) q1 (hQLabs hq1Q), hx1u1.symm, hne_RLa u1 (hXRows hu1) q2 (hQLabs hq2Q),
          hx2u1.symm, hne_RLa u1 (hXRows hu1) q3 (hQLabs hq3Q), hu12, hne_XJ u1 hu1 v2 hv2,
          hne_RLa u1 (hXRows hu1) w1 (hWLabs hw1W), hne_XJ u1 hu1 j1 hj1J, hne_RLa u1 (hXRows hu1) w2 (hWLabs hw2W), hne_XJ u1 hu1 v1 hv1⟩,
          ⟨hne_LaR q1 (hQLabs hq1Q) x1 (hXRows hx1X), hq12, hne_LaR q1 (hQLabs hq1Q) x2 (hXRows hx2X),
          hq13, hne_LaR q1 (hQLabs hq1Q) u2 (hXRows hu2), hne_LaR q1 (hQLabs hq1Q) v2 (hJRows hv2),
          hne_QW q1 hq1Q w1 hw1W, hne_LaR q1 (hQLabs hq1Q) j1 (hJRows hj1J), hne_QW q1 hq1Q w2 hw2W, hne_LaR q1 (hQLabs hq1Q) v1 (hJRows hv1)⟩,
          ⟨hne_RLa x1 (hXRows hx1X) q2 (hQLabs hq2Q), hx12, hne_RLa x1 (hXRows hx1X) q3 (hQLabs hq3Q),
          hx1u2, hne_XJ x1 hx1X v2 hv2, hne_RLa x1 (hXRows hx1X) w1 (hWLabs hw1W),
          hne_XJ x1 hx1X j1 hj1J, hne_RLa x1 (hXRows hx1X) w2 (hWLabs hw2W), hne_XJ x1 hx1X v1 hv1⟩,
          ⟨hne_LaR q2 (hQLabs hq2Q) x2 (hXRows hx2X), hq23, hne_LaR q2 (hQLabs hq2Q) u2 (hXRows hu2),
          hne_LaR q2 (hQLabs hq2Q) v2 (hJRows hv2), hne_QW q2 hq2Q w1 hw1W, hne_LaR q2 (hQLabs hq2Q) j1 (hJRows hj1J),
          hne_QW q2 hq2Q w2 hw2W, hne_LaR q2 (hQLabs hq2Q) v1 (hJRows hv1)⟩,
          ⟨hne_RLa x2 (hXRows hx2X) q3 (hQLabs hq3Q), hx2u2, hne_XJ x2 hx2X v2 hv2,
          hne_RLa x2 (hXRows hx2X) w1 (hWLabs hw1W), hne_XJ x2 hx2X j1 hj1J, hne_RLa x2 (hXRows hx2X) w2 (hWLabs hw2W), hne_XJ x2 hx2X v1 hv1⟩,
          ⟨hne_LaR q3 (hQLabs hq3Q) u2 (hXRows hu2), hne_LaR q3 (hQLabs hq3Q) v2 (hJRows hv2),
          hne_QW q3 hq3Q w1 hw1W, hne_LaR q3 (hQLabs hq3Q) j1 (hJRows hj1J), hne_QW q3 hq3Q w2 hw2W, hne_LaR q3 (hQLabs hq3Q) v1 (hJRows hv1)⟩,
          ⟨hne_XJ u2 hu2 v2 hv2, hne_RLa u2 (hXRows hu2) w1 (hWLabs hw1W), hne_XJ u2 hu2 j1 hj1J, hne_RLa u2 (hXRows hu2) w2 (hWLabs hw2W), hne_XJ u2 hu2 v1 hv1⟩,
          ⟨hne_RLa v2 (hJRows hv2) w1 (hWLabs hw1W), hj1v2.symm, hne_RLa v2 (hJRows hv2) w2 (hWLabs hw2W), hv12.symm⟩,
          ⟨hne_LaR w1 (hWLabs hw1W) j1 (hJRows hj1J), hw12, hne_LaR w1 (hWLabs hw1W) v1 (hJRows hv1)⟩,
          ⟨hne_RLa j1 (hJRows hj1J) w2 (hWLabs hw2W), hj1v1⟩,
          ⟨hne_LaR w2 (hWLabs hw2W) v1 (hJRows hv1), by simp⟩⟩
    obtain ⟨A3, hA3, hA3c⟩ := exists_subset_card_eq hKX3
    obtain ⟨a1, a2, a3, ha12, ha13, ha23, hA3eq⟩ := Finset.card_eq_three.mp hA3c
    obtain ⟨B3, hB3, hB3c⟩ := exists_subset_card_eq hKJ3
    obtain ⟨b1, b2, b3, hb12, hb13, hb23, hB3eq⟩ := Finset.card_eq_three.mp hB3c
    have ha1 : a1 ∈ K ∩ X := hA3 (hA3eq ▸ by simp)
    have ha2 : a2 ∈ K ∩ X := hA3 (hA3eq ▸ by simp)
    have ha3 : a3 ∈ K ∩ X := hA3 (hA3eq ▸ by simp)
    have hb1 : b1 ∈ K ∩ J := hB3 (hB3eq ▸ by simp)
    have hb2 : b2 ∈ K ∩ J := hB3 (hB3eq ▸ by simp)
    have hb3 : b3 ∈ K ∩ J := hB3 (hB3eq ▸ by simp)
    have hc1 := ctx.hK a1 (mem_inter.mp ha1).1 b1 (mem_inter.mp hb1).1 (fun he => Finset.disjoint_left.mp hdisj_XJ (mem_inter.mp ha1).2 (he ▸ (mem_inter.mp hb1).2))
    have hc2 := ctx.hK a2 (mem_inter.mp ha2).1 b2 (mem_inter.mp hb2).1 (fun he => Finset.disjoint_left.mp hdisj_XJ (mem_inter.mp ha2).2 (he ▸ (mem_inter.mp hb2).2))
    have hc3 := ctx.hK a3 (mem_inter.mp ha3).1 b3 (mem_inter.mp hb3).1 (fun he => Finset.disjoint_left.mp hdisj_XJ (mem_inter.mp ha3).2 (he ▸ (mem_inter.mp hb3).2))
    rcases hc1 with h1 | h1 <;> rcases hc2 with h2 | h2 <;> rcases hc3 with h3 | h3
    · exact hno2_same.1 a1 (mem_inter.mp ha1).2 a2 (mem_inter.mp ha2).2 ha12 b1 (mem_inter.mp hb1).2 b2 (mem_inter.mp hb2).2 hb12 h1 h2
    · exact hno2_same.1 a1 (mem_inter.mp ha1).2 a2 (mem_inter.mp ha2).2 ha12 b1 (mem_inter.mp hb1).2 b2 (mem_inter.mp hb2).2 hb12 h1 h2
    · exact hno2_same.1 a1 (mem_inter.mp ha1).2 a3 (mem_inter.mp ha3).2 ha13 b1 (mem_inter.mp hb1).2 b3 (mem_inter.mp hb3).2 hb13 h1 h3
    · exact hno2_same.2 a2 (mem_inter.mp ha2).2 a3 (mem_inter.mp ha3).2 ha23 b2 (mem_inter.mp hb2).2 b3 (mem_inter.mp hb3).2 hb23 h2 h3
    · exact hno2_same.1 a2 (mem_inter.mp ha2).2 a3 (mem_inter.mp ha3).2 ha23 b2 (mem_inter.mp hb2).2 b3 (mem_inter.mp hb3).2 hb23 h2 h3
    · exact hno2_same.2 a1 (mem_inter.mp ha1).2 a3 (mem_inter.mp ha3).2 ha13 b1 (mem_inter.mp hb1).2 b3 (mem_inter.mp hb3).2 hb13 h1 h3
    · exact hno2_same.2 a1 (mem_inter.mp ha1).2 a2 (mem_inter.mp ha2).2 ha12 b1 (mem_inter.mp hb1).2 b2 (mem_inter.mp hb2).2 hb12 h1 h2
    · exact hno2_same.2 a1 (mem_inter.mp ha1).2 a2 (mem_inter.mp ha2).2 ha12 b1 (mem_inter.mp hb1).2 b2 (mem_inter.mp hb2).2 hb12 h1 h2
  · -- **Case `b >= 2` (Paper lines 3779-3800):** split `Z = Z0 ⊔ Z1`!
    set Z0 := Z.filter fun z => ∀ q ∈ Q, ¬ B.Adj z q
    set Z1 := Z \ Z0
    have hZ0Z : Z0 ⊆ Z := filter_subset _ _
    have hZ1Z : Z1 ⊆ Z := sdiff_subset
    have hZ0_Qred : ∀ z ∈ Z0, ∀ q ∈ Q, R.Adj z q := fun z hz q hq =>
      (ctx.cross_R_iff_not_B (hQLabs hq) (hZRows (hZ0Z hz))).mpr ((mem_filter.mp hz).2 q hq)
    have hZ0_Pblue : ∀ z ∈ Z0, ∀ y ∈ P, B.Adj z y := fun z hz y hy => by
      have hsub : Labs.filter (B.Adj z) ⊆ P := fun a ha => by
        by_contra haP
        exact (mem_filter.mp hz).2 a (mem_sdiff.mpr ⟨(mem_filter.mp ha).1, haP⟩) (mem_filter.mp ha).2
      have hEq : Labs.filter (B.Adj z) = P :=
        Finset.eq_of_subset_of_card_le hsub (by rw [hP5]; exact (mem_filter.mp (hZ0Z hz)).2)
      exact (mem_filter.mp (hEq.symm ▸ hy)).2
    have hZ1_Qpos : ∀ z ∈ Z1, ∃ q ∈ Q, B.Adj z q := fun z hz => by
      have hnot : ¬ ∀ q ∈ Q, ¬ B.Adj z q := fun hall => (mem_sdiff.mp hz).2 (mem_filter.mpr ⟨(mem_sdiff.mp hz).1, hall⟩)
      push Not at hnot; exact hnot
    have hZ1_Wpos : ∀ z ∈ Z1, ∃ w ∈ W, B.Adj z w := fun z hz => by
      by_contra hall; push Not at hall
      have hsub : Labs.filter (B.Adj z) ⊆ insert p Q := fun a ha => by
        obtain ⟨haL, hBa⟩ := mem_filter.mp ha
        by_cases haP : a ∈ P
        · by_cases hap : a = p
          · exact hap ▸ mem_insert_self _ _
          · exact (hall a (mem_erase.mpr ⟨hap, haP⟩) hBa).elim
        · exact mem_insert_of_mem (mem_sdiff.mpr ⟨haL, haP⟩)
      have hc := (mem_filter.mp (hZ1Z hz)).2.trans (card_le_card hsub)
      rw [card_insert_of_notMem hpQ, hQ3] at hc; omega
    -- No two distinct `z1, z2 ∈ Z1` have distinct blue reps on BOTH `W` and `Q`!
    have hZ1_no_dist : ∀ z1 ∈ Z1, ∀ z2 ∈ Z1, z1 ≠ z2 → ∀ w1 ∈ W, ∀ w2 ∈ W, w1 ≠ w2 →
        ∀ q1 ∈ Q, ∀ q2 ∈ Q, q1 ≠ q2 → B.Adj z1 w1 → B.Adj z2 w2 → B.Adj z1 q1 → B.Adj z2 q2 → False := by
      intro z1 hz1 z2 hz2 hz12 w1 hw1W w2 hw2W hw12 q1 hq1Q q2 hq2Q hq12 hBw1 hBw2 hBq1 hBq2
      obtain ⟨w3, hw3e⟩ := Finset.card_pos.mp
        (by rw [card_erase_of_mem (mem_erase.mpr ⟨hw12.symm, hw2W⟩), card_erase_of_mem hw1W, hW4]; omega : 0 < ((W.erase w1).erase w2).card)
      have hw32 := (mem_erase.mp hw3e).1; have hw31 := (mem_erase.mp (mem_erase.mp hw3e).2).1; have hw3W := (mem_erase.mp (mem_erase.mp hw3e).2).2
      obtain ⟨q3, hq3e⟩ := Finset.card_pos.mp
        (by rw [card_erase_of_mem (mem_erase.mpr ⟨hq12.symm, hq2Q⟩), card_erase_of_mem hq1Q, hQ3]; omega : 0 < ((Q.erase q1).erase q2).card)
      have hq32 := (mem_erase.mp hq3e).1; have hq31 := (mem_erase.mp (mem_erase.mp hq3e).2).1; have hq3Q := (mem_erase.mp (mem_erase.mp hq3e).2).2
      obtain ⟨j1, hj1J, j2, hj2J, hj12⟩ := Finset.one_lt_card.mp (by omega : 1 < J.card)
      obtain ⟨x1, hx1X, x2, hx2X, hx12⟩ := Finset.one_lt_card.mp (by omega : 1 < X.card)
      have hne_ZX : ∀ z ∈ Z, ∀ x ∈ X, z ≠ x := fun z hz x hx he => Finset.disjoint_left.mp hdisj_XZ hx (he ▸ hz)
      have hne_ZJ : ∀ z ∈ Z, ∀ j ∈ J, z ≠ j := fun z hz j hj he => Finset.disjoint_left.mp hdisj_JZ hj (he ▸ hz)
      have hne_JX : ∀ j ∈ J, ∀ x ∈ X, j ≠ x := fun j hj x hx he => Finset.disjoint_left.mp hdisj_XJ hx (he ▸ hj)
      -- Blue `C_{12}`: `z1 - w1 - j1 - w3 - j2 - w2 - z2 - q2 - x1 - q3 - x2 - q1 - z1`!
      apply ctx.hnoB
      refine cycle12_of_12 z1 w1 j1 w3 j2 w2 z2 q2 x1 q3 x2 q1 ?_
        hBw1 (hJ_W j1 hj1J w1 hw1W).symm (hJ_W j1 hj1J w3 hw3W) (hJ_W j2 hj2J w3 hw3W).symm
        (hJ_W j2 hj2J w2 hw2W) hBw2.symm hBq2 (hX_Q x1 hx1X q2 hq2Q).symm
        (hX_Q x1 hx1X q3 hq3Q) (hX_Q x2 hx2X q3 hq3Q).symm (hX_Q x2 hx2X q1 hq1Q) hBq1.symm
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
      refine ⟨⟨hne_RLa z1 (hZRows (hZ1Z hz1)) w1 (hWLabs hw1W), hne_ZJ z1 (hZ1Z hz1) j1 hj1J,
        hne_RLa z1 (hZRows (hZ1Z hz1)) w3 (hWLabs hw3W), hne_ZJ z1 (hZ1Z hz1) j2 hj2J,
        hne_RLa z1 (hZRows (hZ1Z hz1)) w2 (hWLabs hw2W), hz12, hne_RLa z1 (hZRows (hZ1Z hz1)) q2 (hQLabs hq2Q),
        hne_ZX z1 (hZ1Z hz1) x1 hx1X, hne_RLa z1 (hZRows (hZ1Z hz1)) q3 (hQLabs hq3Q),
        hne_ZX z1 (hZ1Z hz1) x2 hx2X, hne_RLa z1 (hZRows (hZ1Z hz1)) q1 (hQLabs hq1Q)⟩,
        ⟨hne_LaR w1 (hWLabs hw1W) j1 (hJRows hj1J), hw31.symm, hne_LaR w1 (hWLabs hw1W) j2 (hJRows hj2J),
        hw12, hne_LaR w1 (hWLabs hw1W) z2 (hZRows (hZ1Z hz2)), (hne_QW q2 hq2Q w1 hw1W).symm,
        hne_LaR w1 (hWLabs hw1W) x1 (hXRows hx1X), (hne_QW q3 hq3Q w1 hw1W).symm,
        hne_LaR w1 (hWLabs hw1W) x2 (hXRows hx2X), (hne_QW q1 hq1Q w1 hw1W).symm⟩,
        ⟨hne_RLa j1 (hJRows hj1J) w3 (hWLabs hw3W), hj12, hne_RLa j1 (hJRows hj1J) w2 (hWLabs hw2W),
        (hne_ZJ z2 (hZ1Z hz2) j1 hj1J).symm, hne_RLa j1 (hJRows hj1J) q2 (hQLabs hq2Q), hne_JX j1 hj1J x1 hx1X,
        hne_RLa j1 (hJRows hj1J) q3 (hQLabs hq3Q), hne_JX j1 hj1J x2 hx2X, hne_RLa j1 (hJRows hj1J) q1 (hQLabs hq1Q)⟩,
        ⟨hne_LaR w3 (hWLabs hw3W) j2 (hJRows hj2J), hw32, hne_LaR w3 (hWLabs hw3W) z2 (hZRows (hZ1Z hz2)),
        (hne_QW q2 hq2Q w3 hw3W).symm, hne_LaR w3 (hWLabs hw3W) x1 (hXRows hx1X), (hne_QW q3 hq3Q w3 hw3W).symm,
        hne_LaR w3 (hWLabs hw3W) x2 (hXRows hx2X), (hne_QW q1 hq1Q w3 hw3W).symm⟩,
        ⟨hne_RLa j2 (hJRows hj2J) w2 (hWLabs hw2W), (hne_ZJ z2 (hZ1Z hz2) j2 hj2J).symm,
        hne_RLa j2 (hJRows hj2J) q2 (hQLabs hq2Q), hne_JX j2 hj2J x1 hx1X,
        hne_RLa j2 (hJRows hj2J) q3 (hQLabs hq3Q), hne_JX j2 hj2J x2 hx2X, hne_RLa j2 (hJRows hj2J) q1 (hQLabs hq1Q)⟩,
        ⟨hne_LaR w2 (hWLabs hw2W) z2 (hZRows (hZ1Z hz2)), (hne_QW q2 hq2Q w2 hw2W).symm,
        hne_LaR w2 (hWLabs hw2W) x1 (hXRows hx1X), (hne_QW q3 hq3Q w2 hw2W).symm,
        hne_LaR w2 (hWLabs hw2W) x2 (hXRows hx2X), (hne_QW q1 hq1Q w2 hw2W).symm⟩,
        ⟨hne_RLa z2 (hZRows (hZ1Z hz2)) q2 (hQLabs hq2Q), hne_ZX z2 (hZ1Z hz2) x1 hx1X,
        hne_RLa z2 (hZRows (hZ1Z hz2)) q3 (hQLabs hq3Q), hne_ZX z2 (hZ1Z hz2) x2 hx2X,
        hne_RLa z2 (hZRows (hZ1Z hz2)) q1 (hQLabs hq1Q)⟩,
        ⟨hne_LaR q2 (hQLabs hq2Q) x1 (hXRows hx1X), hq32.symm, hne_LaR q2 (hQLabs hq2Q) x2 (hXRows hx2X), hq12.symm⟩,
        ⟨hne_RLa x1 (hXRows hx1X) q3 (hQLabs hq3Q), hx12, hne_RLa x1 (hXRows hx1X) q1 (hQLabs hq1Q)⟩,
        ⟨hne_LaR q3 (hQLabs hq3Q) x2 (hXRows hx2X), hq31⟩,
        ⟨hne_RLa x2 (hXRows hx2X) q1 (hQLabs hq1Q), by simp⟩⟩
    by_cases hZ1_ge2 : 2 ≤ Z1.card
    · -- **`|Z1| >= 2`: common blue singleton in either `W` or `Q`!**
      obtain ⟨z0, hz0⟩ := Finset.card_pos.mp (by omega : 0 < Z1.card)
      have hWQ_sum : (W.filter (B.Adj z0)).card + (Q.filter (B.Adj z0)).card ≥ 4 := by
        have hsub : Labs.filter (B.Adj z0) ⊆ insert p (W ∪ Q) := fun a ha => by
          have haL := (mem_filter.mp ha).1
          by_cases haP : a ∈ P
          · by_cases hap : a = p
            · exact hap ▸ mem_insert_self _ _
            · exact mem_insert_of_mem (mem_union_left _ (mem_erase.mpr ⟨hap, haP⟩))
          · exact mem_insert_of_mem (mem_union_right _ (mem_sdiff.mpr ⟨haL, haP⟩))
        have hsub' : Labs.filter (B.Adj z0) ⊆ {p} ∪ W.filter (B.Adj z0) ∪ Q.filter (B.Adj z0) := fun a ha => by
          have hBa := (mem_filter.mp ha).2
          rcases mem_insert.mp (hsub ha) with rfl | hWQ
          · exact mem_union_left _ (mem_union_left _ (mem_singleton_self _))
          · rcases mem_union.mp hWQ with hW | hQ
            · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hW, hBa⟩))
            · exact mem_union_right _ (mem_filter.mpr ⟨hQ, hBa⟩)
        have hc := (mem_filter.mp (hZ1Z hz0)).2.trans ((card_le_card hsub').trans ((card_union_le _ _).trans
          (Nat.add_le_add_right (card_union_le _ _) _)))
        rw [card_singleton] at hc; omega
      by_cases hz0W2 : 2 ≤ (W.filter (B.Adj z0)).card
      · -- Common blue singleton `h ∈ Q` across ALL of `Z1`!
        obtain ⟨h, hhQ, hBz0h⟩ := hZ1_Qpos z0 hz0
        have hZ1_only_h : ∀ z ∈ Z1, ∀ q ∈ Q, B.Adj z q → q = h := fun z hz q hq hBzq => by
          by_contra hne
          by_cases hzz0 : z = z0
          · subst hzz0
            obtain ⟨z2, hz2e⟩ := Finset.card_pos.mp (by rw [card_erase_of_mem hz0]; omega : 0 < (Z1.erase z).card)
            have hz2Z1 := (mem_erase.mp hz2e).2; have hz2ne := (mem_erase.mp hz2e).1
            obtain ⟨q2, hq2Q, hBz2q2⟩ := hZ1_Qpos z2 hz2Z1
            obtain ⟨w2, hw2W, hBz2w2⟩ := hZ1_Wpos z2 hz2Z1
            obtain ⟨w1, hw1e⟩ := Finset.card_pos.mp
              (by have := Finset.pred_card_le_card_erase (s := W.filter (B.Adj z)) (a := w2); omega : 0 < ((W.filter (B.Adj z)).erase w2).card)
            have hw1W := (mem_filter.mp (mem_erase.mp hw1e).2).1; have hw12 := (mem_erase.mp hw1e).1
            have hBz1w1 := (mem_filter.mp (mem_erase.mp hw1e).2).2
            by_cases hq2h : q2 = h
            · exact hZ1_no_dist z hz z2 hz2Z1 hz2ne.symm w1 hw1W w2 hw2W hw12 q hq q2 hq2Q (hq2h ▸ hne) hBz1w1 hBz2w2 hBzq hBz2q2
            · exact hZ1_no_dist z hz z2 hz2Z1 hz2ne.symm w1 hw1W w2 hw2W hw12 h hhQ q2 hq2Q (Ne.symm hq2h) hBz1w1 hBz2w2 hBz0h hBz2q2
          · obtain ⟨w2, hw2W, hBzw2⟩ := hZ1_Wpos z hz
            obtain ⟨w1, hw1e⟩ := Finset.card_pos.mp
              (by have := Finset.pred_card_le_card_erase (s := W.filter (B.Adj z0)) (a := w2); omega : 0 < ((W.filter (B.Adj z0)).erase w2).card)
            exact hZ1_no_dist z0 hz0 z hz (Ne.symm hzz0) w1 (mem_filter.mp (mem_erase.mp hw1e).2).1 w2 hw2W (mem_erase.mp hw1e).1
              h hhQ q hq (Ne.symm hne) (mem_filter.mp (mem_erase.mp hw1e).2).2 hBzw2 hBz0h hBzq
        -- Every `z ∈ Z1` sees `Q.erase h` in RED, hence by `hZ_no_red_WQ` sees ALL of `W` in BLUE!
        have hZ1_Qh_red : ∀ z ∈ Z1, ∀ q ∈ Q.erase h, R.Adj z q := fun z hz q hq =>
          (ctx.cross_R_iff_not_B (hQLabs (erase_subset _ _ hq)) (hZRows (hZ1Z hz))).mpr
            fun hB => (mem_erase.mp hq).1 (hZ1_only_h z hz q (erase_subset _ _ hq) hB)
        have hZ1_W_blue : ∀ z ∈ Z1, ∀ w ∈ W, B.Adj z w := fun z hz w hw => by
          obtain ⟨q1, hq1e⟩ := Finset.card_pos.mp (by rw [card_erase_of_mem hhQ, hQ3]; omega : 0 < (Q.erase h).card)
          exact (ctx.cross_B_iff_not_R (hWLabs hw) (hZRows (hZ1Z hz))).mpr fun hR =>
            hZ_no_red_WQ z (hZ1Z hz) w hw hR q1 (erase_subset _ _ hq1e) (hZ1_Qh_red z hz q1 hq1e)
        -- Call `five_strict_k0_partition_finish` with `L = X`, `Rrows = J ∪ Z` (no extra row)!
        refine five_strict_k0_partition_finish ctx (L := X) (Rrows := J ∪ Z) (X := X) (J := J) (Z := Z)
          (P := P) (Q := Q) (W := W) (p := p) (h := h) hXRows (union_subset hJRows hZRows)
          (Finset.disjoint_union_right.mpr ⟨hdisj_XJ, hdisj_XZ⟩)
          (fun k hk => by
            rcases mem_union.mp (hRows_cov (ctx.hKRows hk)) with hXJ | hZ
            · rcases mem_union.mp hXJ with hX | hJ
              · exact mem_union_left _ hX
              · exact mem_union_right _ (mem_union_left _ hJ)
            · exact mem_union_right _ (mem_union_right _ hZ))
          Subset.rfl h5 (by simp) hJRows subset_union_left hJ5 hZ5 Subset.rfl
          hPLabs hP5 hpP rfl rfl hhQ hX_W hX_Q
          (fun x hx => by obtain ⟨q, hq⟩ := Finset.card_pos.mp (by omega : 0 < Q.card); exact ⟨q, hq, hX_Q x hx q hq⟩)
          hJ_pQ
          (fun r hr w hw => by
            rcases mem_union.mp hr with hrJ | hrZ
            · exact hJ_W r hrJ w hw
            · by_cases hrZ0 : r ∈ Z0
              · exact hZ0_Pblue r hrZ0 w (erase_subset p P hw)
              · exact hZ1_W_blue r (mem_sdiff.mpr ⟨hrZ, hrZ0⟩) w hw)
          (fun r hr q hq => by
            rcases mem_union.mp hr with hrJ | hrZ
            · exact hJ_pQ r hrJ q (mem_insert_of_mem (erase_subset _ _ hq))
            · by_cases hrZ0 : r ∈ Z0
              · exact hZ0_Qred r hrZ0 q (erase_subset _ _ hq)
              · exact hZ1_Qh_red r (mem_sdiff.mpr ⟨hrZ, hrZ0⟩) q hq)
          (Or.inl rfl)
      · -- Common blue singleton `w0 ∈ W` across ALL of `Z1` -> `five_strict_k0_z1_w_singleton`!
        have hz0Q2 : 2 ≤ (Q.filter (B.Adj z0)).card := by omega
        obtain ⟨w0, hw0W, hBz0w0⟩ := hZ1_Wpos z0 hz0
        have hZ1_only_w0 : ∀ z ∈ Z1, ∀ w ∈ W, B.Adj z w → w = w0 := fun z hz w hw hBzw => by
          by_contra hne
          by_cases hzz0 : z = z0
          · subst hzz0
            have h2 : 1 < (W.filter (B.Adj z)).card :=
              Finset.one_lt_card.mpr ⟨w, mem_filter.mpr ⟨hw, hBzw⟩, w0, mem_filter.mpr ⟨hw0W, hBz0w0⟩, hne⟩
            omega
          · obtain ⟨q2, hq2Q, hBzq2⟩ := hZ1_Qpos z hz
            obtain ⟨q1, hq1e⟩ := Finset.card_pos.mp
              (by have := Finset.pred_card_le_card_erase (s := Q.filter (B.Adj z0)) (a := q2); omega : 0 < ((Q.filter (B.Adj z0)).erase q2).card)
            exact hZ1_no_dist z0 hz0 z hz (Ne.symm hzz0) w0 hw0W w hw (Ne.symm hne)
              q1 (mem_filter.mp (mem_erase.mp hq1e).2).1 q2 hq2Q (mem_erase.mp hq1e).1
              hBz0w0 hBzw (mem_filter.mp (mem_erase.mp hq1e).2).2 hBzq2
        have hZ1_R3 : ∀ z ∈ Z1, ∀ w ∈ W.erase w0, R.Adj z w := fun z hz w hw =>
          (ctx.cross_R_iff_not_B (hWLabs (erase_subset _ _ hw)) (hZRows (hZ1Z hz))).mpr
            fun hB => (mem_erase.mp hw).1 (hZ1_only_w0 z hz w (erase_subset _ _ hw) hB)
        have hZ1_Q : ∀ z ∈ Z1, ∀ q ∈ Q, B.Adj z q := fun z hz q hq => by
          have hsub : Labs.filter (B.Adj z) ⊆ insert w0 (insert p Q) := fun a ha => by
            obtain ⟨haL, hBa⟩ := mem_filter.mp ha
            by_cases haP : a ∈ P
            · by_cases hap : a = p
              · exact mem_insert_of_mem (hap ▸ mem_insert_self _ _)
              · rw [hZ1_only_w0 z hz a (mem_erase.mpr ⟨hap, haP⟩) hBa]; exact mem_insert_self _ _
            · exact mem_insert_of_mem (mem_insert_of_mem (mem_sdiff.mpr ⟨haL, haP⟩))
          have hw0_not : w0 ∉ insert p Q := fun hm => by
            rcases mem_insert.mp hm with rfl | hq'
            · exact (mem_erase.mp hw0W).1 rfl
            · exact Finset.disjoint_left.mp hdisj_QW hq' hw0W
          have hEq : Labs.filter (B.Adj z) = insert w0 (insert p Q) :=
            Finset.eq_of_subset_of_card_le hsub (by rw [card_insert_of_notMem hw0_not, card_insert_of_notMem hpQ, hQ3]; exact (mem_filter.mp (hZ1Z hz)).2)
          exact (mem_filter.mp (hEq.symm ▸ mem_insert_of_mem (mem_insert_of_mem hq))).2
        exact five_strict_k0_z1_w_singleton ctx hXRows h5 (hZ1Z.trans hZRows) hZ1_ge2
          (hdisj_XZ.mono_right hZ1Z)
          (fun y hy => by
            rcases mem_union.mp (hRows_cov (mem_sdiff.mp hy).1) with hXJ | hZ
            · rcases mem_union.mp hXJ with hX | hJ
              · exact ((mem_sdiff.mp hy).2 (mem_union_left _ hX)).elim
              · exact mem_union_left _ hJ
            · by_cases hyZ0 : y ∈ Z0
              · exact mem_union_right _ hyZ0
              · exact ((mem_sdiff.mp hy).2 (mem_union_right _ (mem_sdiff.mpr ⟨hZ, hyZ0⟩))).elim)
          hPLabs hP5 rfl (erase_subset p P) hW4 hw0W hX_P hX_Q hJ_W hZ0_Pblue hZ1_Q hZ1_R3
    · -- **`|Z1| <= 1`: set `L = X ∪ Z1`, `Rrows = J ∪ Z0`, pick any `h ∈ Q`!**
      obtain ⟨h, hhQ⟩ := Finset.card_pos.mp (by omega : 0 < Q.card)
      have hZ1_le1 : Z1.card ≤ 1 := by omega
      have hdisj_XZ1 : Disjoint X Z1 := hdisj_XZ.mono_right hZ1Z
      have hLX_le1 : ((X ∪ Z1) \ X).card ≤ 1 := by
        have hsub : (X ∪ Z1) \ X ⊆ Z1 := fun x hx => (mem_union.mp (mem_sdiff.mp hx).1).resolve_left (mem_sdiff.mp hx).2
        exact (card_le_card hsub).trans hZ1_le1
      refine five_strict_k0_partition_finish ctx (L := X ∪ Z1) (Rrows := J ∪ Z0) (X := X) (J := J) (Z := Z)
        (P := P) (Q := Q) (W := W) (p := p) (h := h)
        (union_subset hXRows (hZ1Z.trans hZRows)) (union_subset hJRows (hZ0Z.trans hZRows))
        (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_right.mpr ⟨hdisj_XJ, hdisj_XZ.mono_right hZ0Z⟩,
          Finset.disjoint_union_right.mpr ⟨(hdisj_JZ.mono_right hZ1Z).symm, disjoint_sdiff_self_left⟩⟩)
        (fun k hk => by
          rcases mem_union.mp (hRows_cov (ctx.hKRows hk)) with hXJ | hZ
          · rcases mem_union.mp hXJ with hX | hJ
            · exact mem_union_left _ (mem_union_left _ hX)
            · exact mem_union_right _ (mem_union_left _ hJ)
          · by_cases hkZ0 : k ∈ Z0
            · exact mem_union_right _ (mem_union_right _ hkZ0)
            · exact mem_union_left _ (mem_union_right _ (mem_sdiff.mpr ⟨hZ, hkZ0⟩)))
        subset_union_left h5 hLX_le1 hJRows subset_union_left hJ5 hZ5 (union_subset subset_union_left (hZ0Z.trans subset_union_right))
        hPLabs hP5 hpP rfl rfl hhQ hX_W hX_Q
        (fun l hl => by
          rcases mem_union.mp hl with hlX | hlZ1
          · exact ⟨h, hhQ, hX_Q l hlX h hhQ⟩
          · exact hZ1_Qpos l hlZ1)
        hJ_pQ
        (fun r hr w hw => by
          rcases mem_union.mp hr with hrJ | hrZ0
          · exact hJ_W r hrJ w hw
          · exact hZ0_Pblue r hrZ0 w (erase_subset p P hw))
        (fun r hr q hq => by
          rcases mem_union.mp hr with hrJ | hrZ0
          · exact hJ_pQ r hrJ q (mem_insert_of_mem (erase_subset _ _ hq))
          · exact hZ0_Qred r hrZ0 q (erase_subset _ _ hq))
        (Or.inr fun r hr => by
          rcases mem_union.mp hr with hrJ | hrZ0
          · exact hJ_pQ r hrJ h (mem_insert_of_mem hhQ)
          · exact hZ0_Qred r hrZ0 h hhQ)

/-- Internal Classical version of the Strict-Majority Exclusion Theorem (Paper §§11.1-11.3). -/
private theorem aug_strict_le_four_internal {V : Type*} [Fintype V] [DecidableEq V]
    {R B : SimpleGraph V} {Labs Rows K : Finset V}
    (ctx : AugCtx R B Labs Rows K) :
    (Rows.filter fun r => 5 ≤ (Labs.filter (R.Adj r)).card).card ≤ 4 := by
  by_contra hgt
  have hle5 := aug_strict_le_five ctx
  have h5 : (Rows.filter fun r => 5 ≤ (Labs.filter (R.Adj r)).card).card = 5 := by omega
  rcases five_strict_classification ctx h5 with
    ⟨P, hPLabs, hP5, p, hpP, hMT, hTeq, hQ1, hp2, hV3⟩ |
    ⟨P, hPLabs, hP5, p, hpP, hXP, hXQ, hJeq⟩
  · exact five_strict_finish_k_pos ctx h5 hPLabs hP5 hpP hMT hTeq hQ1 hp2 hV3
  · exact five_strict_finish_k_zero ctx h5 hPLabs hP5 hpP hXP hXQ hJeq

end

end AugStrictInternal

/-! ## Section 6: Public Export (`C1.aug_strict_le_four`) -/

/-- **Strict-Majority Exclusion Theorem (Paper §§11.1-11.3):**
    In any red/blue coloring of the complete bipartite graph `Labs × Rows` (`|Labs| = 8`, `|Rows| = 15`)
    and a `9`-clique `K ⊆ Rows` avoiding monochromatic `C_{12}`, at most `4` rows have at least `5`
    red neighbors in `Labs`. -/
theorem aug_strict_le_four {V : Type*} [Fintype V] [DecidableEq V]
    {R B : SimpleGraph V} [DecidableRel R.Adj] [DecidableRel B.Adj]
    (hRB : Disjoint R B)
    {Labs Rows K : Finset V}
    (hLabs : Labs.card = 8) (hRows : Rows.card = 15) (hdisj : Disjoint Labs Rows)
    (hKRows : K ⊆ Rows) (hKcard : K.card = 9)
    (hcross : ∀ a ∈ Labs, ∀ r ∈ Rows, R.Adj a r ∨ B.Adj a r)
    (hK : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → R.Adj x y ∨ B.Adj x y)
    (hnoR : ¬ (cycleGraph 12 ⊑ R)) (hnoB : ¬ (cycleGraph 12 ⊑ B)) :
    (Rows.filter fun r => 5 ≤ (Labs.filter (R.Adj r)).card).card ≤ 4 := by
  have h := aug_strict_le_four_internal
    ⟨hRB, hLabs, hRows, hdisj, hKRows, hKcard, hcross, hK, hnoR, hnoB⟩
  convert h using 2
  ext r
  simp only [Finset.mem_filter]
  constructor <;> rintro ⟨hr, h5⟩ <;> refine ⟨hr, ?_⟩
  · convert h5 using 2 <;> (ext a; simp)
  · convert h5 using 2 <;> (ext a; simp)

end C1
