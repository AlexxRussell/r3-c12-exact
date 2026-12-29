module

public import CycleProofs.C1L4Tools

@[expose] public section

/-!
# C1EndpointLemma: Endpoint Lemma with One Deficient Row (`ALLK_HOSTS_COMPLETE.md` §2)

Proves Theorem 1 completely from first principles in stock Lean 4:
For `k ≥ 4`, `|α| = k - 1`, `|β| = 2k - 1`, a family `F : α → Finset β` of `k`-sets,
and an independent `(k - 1)`-set `S : Finset β` in the endpoint adjacency graph `EndAdj F`,
either `EndAdj F` contains a `k`-clique `K : Finset β`, or `F` consists of exactly two
`k`-sets meeting in a single point `z`, both occurring.
-/

open SimpleGraph Finset

namespace C1

/-! ## Section 1: Endpoint Adjacency and Augmented Bipartite Relation -/

/-- Endpoint adjacency in an indexed family `F : α → Finset β` using each index of `α` once. -/
def EndAdj {α β : Type*} [Fintype α] (F : α → Finset β) (u v : β) : Prop :=
  u ≠ v ∧ ∃ (xs : Fin (Fintype.card α) → α) (ys : Fin (Fintype.card α + 1) → β),
    Function.Injective xs ∧ Function.Injective ys ∧
    ys ⟨0, Nat.zero_lt_succ _⟩ = u ∧
    ys ⟨Fintype.card α, Nat.lt_succ_self _⟩ = v ∧
    ∀ r : Fin (Fintype.card α),
      ys ⟨r.val, by omega⟩ ∈ F (xs r) ∧ ys ⟨r.val + 1, by omega⟩ ∈ F (xs r)

theorem endAdj_symm {α β : Type*} [Fintype α] {F : α → Finset β} {u v : β}
    (h : EndAdj F u v) : EndAdj F v u := by
  obtain ⟨huv, xs, ys, hxs, hys, hy0, hyl, hinc⟩ := h
  refine ⟨huv.symm, fun r => xs ⟨Fintype.card α - 1 - r.val, by omega⟩,
    fun r => ys ⟨Fintype.card α - r.val, by omega⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    have h1 := congrArg Fin.val (hxs hab); dsimp only at h1
    exact Fin.ext (by omega)
  · intro a b hab
    have h1 := congrArg Fin.val (hys hab); dsimp only at h1
    exact Fin.ext (by omega)
  · simpa using hyl
  · simpa using hy0
  · intro r
    have hr := hinc ⟨Fintype.card α - 1 - r.val, by omega⟩
    dsimp only at hr ⊢
    have hidx1 : (⟨Fintype.card α - 1 - r.val + 1, by omega⟩ : Fin (Fintype.card α + 1)) =
        ⟨Fintype.card α - r.val, by omega⟩ :=
      Fin.ext (by dsimp only; omega)
    have hidx2 : (⟨Fintype.card α - (r.val + 1), by omega⟩ : Fin (Fintype.card α + 1)) =
        ⟨Fintype.card α - 1 - r.val, by omega⟩ :=
      Fin.ext (by dsimp only; omega)
    rw [hidx2, ← hidx1]
    exact ⟨hr.2, hr.1⟩

section EndpointProof

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

omit [DecidableEq α] [Fintype β] [DecidableEq β] in
/-- Build `EndAdj F u v` from `Fin (k - 1) → α` and `Fin k → β` when `Fintype.card α = k - 1`. -/
private lemma endAdj_of_fin {F : α → Finset β} {k : ℕ} (hk : 2 ≤ k)
    (hcardA : Fintype.card α = k - 1) {u v : β} (huv : u ≠ v)
    (xs : Fin (k - 1) → α) (ys : Fin k → β)
    (hxs : Function.Injective xs) (hys : Function.Injective ys)
    (hy0 : ys ⟨0, by omega⟩ = u) (hyl : ys ⟨k - 1, by omega⟩ = v)
    (hinc : ∀ r : Fin (k - 1),
      ys ⟨r.val, by omega⟩ ∈ F (xs r) ∧ ys ⟨r.val + 1, by omega⟩ ∈ F (xs r)) :
    EndAdj F u v := by
  refine ⟨huv, fun r => xs ⟨r.val, by omega⟩, fun r => ys ⟨r.val, by omega⟩,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    have h1 := congrArg Fin.val (hxs hab); dsimp only at h1; exact Fin.ext h1
  · intro a b hab
    have h1 := congrArg Fin.val (hys hab); dsimp only at h1; exact Fin.ext h1
  · exact hy0
  · convert hyl using 2; exact Fin.ext (by dsimp only; omega)
  · intro r
    exact hinc ⟨r.val, by omega⟩

/-- Augmented bipartite relation on `Option α × β`: `none` is the deficient row `S`,
    and `some a` is the ordinary row `F a`. -/
private def augRel (F : α → Finset β) (S : Finset β) : Option α → β → Prop
  | none, y => y ∈ S
  | some a, y => y ∈ F a

private instance instDecidableRelAugRel (F : α → Finset β) (S : Finset β) :
    DecidableRel (augRel F S) := fun o y =>
  match o with
  | none => inferInstanceAs (Decidable (y ∈ S))
  | some a => inferInstanceAs (Decidable (y ∈ F a))

omit [Fintype α] [DecidableEq α] in
private lemma filter_augRel_none (F : α → Finset β) (S : Finset β) :
    univ.filter (augRel F S none) = S := by
  ext y; simp [augRel]

omit [Fintype α] [DecidableEq α] in
private lemma filter_augRel_some (F : α → Finset β) (S : Finset β) (a : α) :
    univ.filter (augRel F S (some a)) = F a := by
  ext y; simp [augRel]

omit [DecidableEq α] [Fintype β] [DecidableEq β] in
/-- Independence of `S` in `EndAdj F` forbids any `2k`-cycle in `augRel F S`. -/
private lemma no_bip_cycle_augRel {k : ℕ} (hk : 4 ≤ k)
    (hcardA : Fintype.card α = k - 1)
    {F : α → Finset β} {S : Finset β}
    (hind : ∀ u ∈ S, ∀ v ∈ S, ¬ EndAdj F u v) :
    ¬ HasBipCycle (augRel F S) k := by
  rintro ⟨xs, ys, hxs, hys, hadj⟩
  have hcardO : Fintype.card (Option α) = k := by rw [Fintype.card_option, hcardA]; omega
  have hxs_surj : Function.Surjective xs :=
    (Finite.injective_iff_surjective_of_equiv (Fintype.equivOfCardEq (by rw [Fintype.card_fin, hcardO]))).mp hxs
  obtain ⟨q, hxq⟩ := hxs_surj none
  have hne_none : ∀ r : Fin (k - 1), xs ⟨(q.val + 1 + r.val) % k, Nat.mod_lt _ (by omega)⟩ ≠ none := by
    intro r hr
    have h1 := congrArg Fin.val (hxs (hr.trans hxq.symm))
    dsimp only at h1
    have hq := q.isLt; have hrl := r.isLt
    by_cases hc : q.val + 1 + r.val < k
    · rw [Nat.mod_eq_of_lt hc] at h1; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h1; omega
  have hsome : ∀ r : Fin (k - 1), ∃ a : α, xs ⟨(q.val + 1 + r.val) % k, Nat.mod_lt _ (by omega)⟩ = some a := by
    intro r
    cases hEq : xs ⟨(q.val + 1 + r.val) % k, Nat.mod_lt _ (by omega)⟩ with
    | none => exact (hne_none r hEq).elim
    | some a => exact ⟨a, rfl⟩
  choose xs' hxs' using hsome
  let ys' : Fin k → β := fun r => ys ⟨(q.val + r.val) % k, Nat.mod_lt _ (by omega)⟩
  have hshift_inj : ∀ (c : ℕ) (r1 r2 : Fin k), (c + r1.val) % k = (c + r2.val) % k → r1 = r2 := by
    intro c r1 r2 h1
    set s := c % k
    have hs : s < k := Nat.mod_lt _ (by omega)
    have hmod : (s + r1.val) % k = (s + r2.val) % k :=
      calc (s + r1.val) % k = (c + r1.val) % k := by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        _ = (c + r2.val) % k := h1
        _ = (s + r2.val) % k := by symm; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have hr1 := r1.isLt; have hr2 := r2.isLt
    apply Fin.ext
    by_cases c1 : s + r1.val < k <;> by_cases c2 : s + r2.val < k
    · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_of_lt c2] at hmod; omega
    · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hmod; omega
    · rw [Nat.mod_eq_of_lt c2, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hmod; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hmod; omega
  have hxs'_inj : Function.Injective xs' := by
    intro r1 r2 hab
    have h1 : xs ⟨(q.val + 1 + r1.val) % k, Nat.mod_lt _ (by omega)⟩ =
        xs ⟨(q.val + 1 + r2.val) % k, Nat.mod_lt _ (by omega)⟩ := by
      rw [hxs' r1, hxs' r2, hab]
    have h2 := hshift_inj (q.val + 1) ⟨r1.val, by omega⟩ ⟨r2.val, by omega⟩ (congrArg Fin.val (hxs h1))
    have h3 := congrArg Fin.val h2; dsimp only at h3
    exact Fin.ext h3
  have hys'_inj : Function.Injective ys' := fun r1 r2 h =>
    hshift_inj q.val r1 r2 (congrArg Fin.val (hys h))
  let u := ys' ⟨0, by omega⟩
  let v := ys' ⟨k - 1, by omega⟩
  have huS : u ∈ S := by
    have h1 := (hadj q).1
    rw [hxq] at h1
    have hEq : ys' ⟨0, by omega⟩ = ys q := by
      dsimp only [ys']; congr 1; apply Fin.ext; dsimp only
      rw [Nat.add_zero, Nat.mod_eq_of_lt q.isLt]
    rw [show u = ys q from hEq]; exact h1
  have hvS : v ∈ S := by
    let qprev : Fin k := ⟨(q.val + (k - 1)) % k, Nat.mod_lt _ (by omega)⟩
    have hstep : (⟨(qprev.val + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = q := by
      apply Fin.ext; dsimp only [qprev]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show q.val + (k - 1) + 1 = q.val + k by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt q.isLt]
    have h1 := (hadj qprev).2
    rw [hstep, hxq] at h1
    exact h1
  have huv : u ≠ v := fun h => by
    have h1 := congrArg Fin.val (hys'_inj h); dsimp only at h1; omega
  apply hind u huS v hvS
  refine endAdj_of_fin (by omega) hcardA huv xs' ys' hxs'_inj hys'_inj rfl rfl ?_
  intro r
  have h1 := (hadj ⟨(q.val + r.val) % k, Nat.mod_lt _ (by omega)⟩).2
  have hstep1 : (⟨((q.val + r.val) % k + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) =
      ⟨(q.val + 1 + r.val) % k, Nat.mod_lt _ (by omega)⟩ := by
    apply Fin.ext; dsimp only
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1; omega
  rw [hstep1, hxs' r] at h1
  have h2 := (hadj ⟨(q.val + 1 + r.val) % k, Nat.mod_lt _ (by omega)⟩).1
  rw [hxs' r] at h2
  have hstep2 : (⟨(q.val + (r.val + 1)) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) =
      ⟨(q.val + 1 + r.val) % k, Nat.mod_lt _ (by omega)⟩ := by
    apply Fin.ext; dsimp only; congr 1; omega
  exact ⟨h1, by dsimp only [ys']; rw [hstep2]; exact h2⟩

/-! ## Section 2: Alternating Paths, Reversal, Rotation, and Good Paths -/

/-- An alternating row-to-row simple path in `Option α × β` with `l + 1` rows and `l` labels. -/
private structure EpPath (R : Option α → β → Prop) (l : ℕ) where
  x : Fin (l + 1) → Option α
  y : Fin l → β
  hx : Function.Injective x
  hy : Function.Injective y
  hL : ∀ i : Fin l, R (x ⟨i.val, by omega⟩) (y i)
  hR : ∀ i : Fin l, R (x ⟨i.val + 1, by omega⟩) (y i)

private def epRotX (l i j : ℕ) (hi : i ≤ l) (_hj : j ≤ l) (r : Fin (l + 1)) : Fin (l + 1) :=
  if h1 : r.val ≤ i then ⟨i - r.val, by omega⟩
  else if h2 : r.val < j then r
  else ⟨l + j - r.val, by omega⟩

private def epRotY (l i j : ℕ) (hi : i ≤ l) (_hj : j ≤ l) (r : Fin l) : Fin l :=
  if h1 : r.val < i then ⟨i - 1 - r.val, by omega⟩
  else if h2 : r.val < j then r
  else ⟨l + j - 1 - r.val, by omega⟩

private lemma epRotX_invol {l i j : ℕ} (hij : i < j) (hj : j ≤ l) (r : Fin (l + 1)) :
    epRotX l i j (by omega) hj (epRotX l i j (by omega) hj r) = r := by
  apply Fin.ext; unfold epRotX
  by_cases h1 : r.val ≤ i
  · rw [dite_eq_left h1]; dsimp only
    rw [dite_eq_left (by omega : i - r.val ≤ i)]; dsimp only; omega
  · rw [dite_eq_right h1]
    by_cases h2 : r.val < j
    · rw [dite_eq_left h2, dite_eq_right h1, dite_eq_left h2]
    · rw [dite_eq_right h2]; dsimp only
      rw [dite_eq_right (by omega : ¬ (l + j - r.val ≤ i)),
          dite_eq_right (by omega : ¬ (l + j - r.val < j))]
      dsimp only; omega

private lemma epRotY_invol {l i j : ℕ} (hij : i < j) (hj : j ≤ l) (r : Fin l) :
    epRotY l i j (by omega) hj (epRotY l i j (by omega) hj r) = r := by
  apply Fin.ext; unfold epRotY
  by_cases h1 : r.val < i
  · rw [dite_eq_left h1]; dsimp only
    rw [dite_eq_left (by omega : i - 1 - r.val < i)]; dsimp only; omega
  · rw [dite_eq_right h1]
    by_cases h2 : r.val < j
    · rw [dite_eq_left h2, dite_eq_right h1, dite_eq_left h2]
    · rw [dite_eq_right h2]; dsimp only
      rw [dite_eq_right (by omega : ¬ (l + j - 1 - r.val < i)),
          dite_eq_right (by omega : ¬ (l + j - 1 - r.val < j))]
      dsimp only; omega

private lemma epRotX_inj {l i j : ℕ} (hij : i < j) (hj : j ≤ l) :
    Function.Injective (epRotX l i j (by omega) hj) :=
  Function.LeftInverse.injective (epRotX_invol hij hj)

private lemma epRotY_inj {l i j : ℕ} (hij : i < j) (hj : j ≤ l) :
    Function.Injective (epRotY l i j (by omega) hj) :=
  Function.LeftInverse.injective (epRotY_invol hij hj)

/-- Unified path rotation reversing segments `0..i` and `j..l` while preserving row and label sets. -/
private def epRotate {R : Option α → β → Prop} {l : ℕ} (P : EpPath R l)
    (i j : Fin (l + 1)) (hij : i.val < j.val)
    (hi : R (P.x ⟨0, by omega⟩) (P.y ⟨i.val, by omega⟩))
    (hj : R (P.x ⟨l, by omega⟩) (P.y ⟨j.val - 1, by omega⟩)) : EpPath R l where
  x := fun r => P.x (epRotX l i.val j.val (by omega) (by omega) r)
  y := fun r => P.y (epRotY l i.val j.val (by omega) (by omega) r)
  hx := P.hx.comp (epRotX_inj hij (by omega))
  hy := P.hy.comp (epRotY_inj hij (by omega))
  hL := by
    intro r; dsimp only [epRotX, epRotY]
    by_cases h1 : r.val < i.val
    · rw [dite_eq_left (by omega : r.val ≤ i.val), dite_eq_left h1]
      have hidx : (⟨i.val - r.val, by omega⟩ : Fin (l + 1)) =
          ⟨(⟨i.val - 1 - r.val, by omega⟩ : Fin l).val + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hidx]; exact P.hR ⟨i.val - 1 - r.val, by omega⟩
    · by_cases h2 : r.val = i.val
      · rw [dite_eq_left (by omega : r.val ≤ i.val), dite_eq_right h1, dite_eq_left (by omega : r.val < j.val)]
        have hx0 : (⟨i.val - r.val, by omega⟩ : Fin (l + 1)) = ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega)
        have hyi : r = ⟨i.val, by omega⟩ := Fin.ext h2
        rw [hx0, hyi]; exact hi
      · by_cases h3 : r.val < j.val
        · rw [dite_eq_right (by omega : ¬ (r.val ≤ i.val)), dite_eq_left h3, dite_eq_right h1, dite_eq_left h3]
          exact P.hL r
        · rw [dite_eq_right (by omega : ¬ (r.val ≤ i.val)), dite_eq_right h3, dite_eq_right h1, dite_eq_right h3]
          have hidx : (⟨l + j.val - r.val, by omega⟩ : Fin (l + 1)) =
              ⟨(⟨l + j.val - 1 - r.val, by omega⟩ : Fin l).val + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [hidx]; exact P.hR ⟨l + j.val - 1 - r.val, by omega⟩
  hR := by
    intro r; dsimp only [epRotX, epRotY]
    by_cases h1 : r.val < i.val
    · rw [dite_eq_left (by omega : r.val + 1 ≤ i.val), dite_eq_left h1]
      have hidx : (⟨i.val - (r.val + 1), by omega⟩ : Fin (l + 1)) =
          ⟨(⟨i.val - 1 - r.val, by omega⟩ : Fin l).val, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hidx]; exact P.hL ⟨i.val - 1 - r.val, by omega⟩
    · by_cases h3 : r.val + 1 < j.val
      · rw [dite_eq_right (by omega : ¬ (r.val + 1 ≤ i.val)), dite_eq_left h3,
            dite_eq_right h1, dite_eq_left (by omega : r.val < j.val)]
        exact P.hR r
      · by_cases h4 : r.val + 1 = j.val
        · rw [dite_eq_right (by omega : ¬ (r.val + 1 ≤ i.val)), dite_eq_right h3,
              dite_eq_right h1, dite_eq_left (by omega : r.val < j.val)]
          have hxl : (⟨l + j.val - (r.val + 1), by omega⟩ : Fin (l + 1)) = ⟨l, by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          have hyj : r = ⟨j.val - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [hxl, hyj]; exact hj
        · rw [dite_eq_right (by omega : ¬ (r.val + 1 ≤ i.val)), dite_eq_right h3,
              dite_eq_right h1, dite_eq_right (by omega : ¬ (r.val < j.val))]
          have hidx : (⟨l + j.val - (r.val + 1), by omega⟩ : Fin (l + 1)) =
              ⟨(⟨l + j.val - 1 - r.val, by omega⟩ : Fin l).val, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [hidx]; exact P.hL ⟨l + j.val - 1 - r.val, by omega⟩

omit [Fintype α] [DecidableEq α] [Fintype β] in
private lemma epRotate_image_y {R : Option α → β → Prop} {l : ℕ} (P : EpPath R l)
    (i j : Fin (l + 1)) (hij : i.val < j.val)
    (hi : R (P.x ⟨0, by omega⟩) (P.y ⟨i.val, by omega⟩))
    (hj : R (P.x ⟨l, by omega⟩) (P.y ⟨j.val - 1, by omega⟩)) :
    univ.image (epRotate P i j hij hi hj).y = univ.image P.y := by
  ext w; simp only [mem_image, mem_univ, true_and, epRotate]
  constructor
  · rintro ⟨r, rfl⟩; exact ⟨epRotY l i.val j.val (by omega) (by omega) r, rfl⟩
  · rintro ⟨r, rfl⟩
    exact ⟨epRotY l i.val j.val (by omega) (by omega) r, by rw [epRotY_invol hij (by omega)]⟩

omit [Fintype α] [Fintype β] [DecidableEq β] in
private lemma epRotate_image_x {R : Option α → β → Prop} {l : ℕ} (P : EpPath R l)
    (i j : Fin (l + 1)) (hij : i.val < j.val)
    (hi : R (P.x ⟨0, by omega⟩) (P.y ⟨i.val, by omega⟩))
    (hj : R (P.x ⟨l, by omega⟩) (P.y ⟨j.val - 1, by omega⟩)) :
    univ.image (epRotate P i j hij hi hj).x = univ.image P.x := by
  ext o; simp only [mem_image, mem_univ, true_and, epRotate]
  constructor
  · rintro ⟨r, rfl⟩; exact ⟨epRotX l i.val j.val (by omega) (by omega) r, rfl⟩
  · rintro ⟨r, rfl⟩
    exact ⟨epRotX l i.val j.val (by omega) (by omega) r, by rw [epRotX_invol hij (by omega)]⟩

omit [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] in
private lemma epRotate_x0 {R : Option α → β → Prop} {l : ℕ} (P : EpPath R l)
    (i j : Fin (l + 1)) (hij : i.val < j.val)
    (hi : R (P.x ⟨0, by omega⟩) (P.y ⟨i.val, by omega⟩))
    (hj : R (P.x ⟨l, by omega⟩) (P.y ⟨j.val - 1, by omega⟩)) :
    (epRotate P i j hij hi hj).x ⟨0, by omega⟩ = P.x i := by
  dsimp only [epRotate, epRotX]; rw [dite_eq_left (Nat.zero_le _)]; congr 1

omit [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] in
private lemma epRotate_xl {R : Option α → β → Prop} {l : ℕ} (P : EpPath R l)
    (i j : Fin (l + 1)) (hij : i.val < j.val)
    (hi : R (P.x ⟨0, by omega⟩) (P.y ⟨i.val, by omega⟩))
    (hj : R (P.x ⟨l, by omega⟩) (P.y ⟨j.val - 1, by omega⟩)) :
    (epRotate P i j hij hi hj).x ⟨l, by omega⟩ = P.x j := by
  dsimp only [epRotate, epRotX]
  rw [dite_eq_right (by omega : ¬ (l ≤ i.val)), dite_eq_right (by omega : ¬ (l < j.val))]
  congr 1; exact Fin.ext (by dsimp only; omega)

/-- Reverse the entire alternating path. -/
private def epReverse {R : Option α → β → Prop} {l : ℕ} (P : EpPath R l) : EpPath R l where
  x := fun r => P.x ⟨l - r.val, by omega⟩
  y := fun r => P.y ⟨l - 1 - r.val, by omega⟩
  hx := fun a b hab => by
    have h1 := congrArg Fin.val (P.hx hab); dsimp only at h1; exact Fin.ext (by omega)
  hy := fun a b hab => by
    have h1 := congrArg Fin.val (P.hy hab); dsimp only at h1; exact Fin.ext (by omega)
  hL := fun r => by
    have h1 := P.hR ⟨l - 1 - r.val, by omega⟩
    have hidx : (⟨l - 1 - r.val + 1, by omega⟩ : Fin (l + 1)) = ⟨l - r.val, by omega⟩ :=
      Fin.ext (by dsimp only; omega)
    rw [hidx] at h1; exact h1
  hR := fun r => by
    have h1 := P.hL ⟨l - 1 - r.val, by omega⟩
    have hidx : (⟨l - (r.val + 1), by omega⟩ : Fin (l + 1)) = ⟨l - 1 - r.val, by omega⟩ :=
      Fin.ext (by dsimp only; omega)
    rw [hidx]; exact h1

omit [Fintype α] [DecidableEq α] [Fintype β] in
private lemma epReverse_image_y {R : Option α → β → Prop} {l : ℕ} (P : EpPath R l) :
    univ.image (epReverse P).y = univ.image P.y := by
  ext w; simp only [mem_image, mem_univ, true_and, epReverse]
  constructor
  · rintro ⟨r, rfl⟩; exact ⟨⟨l - 1 - r.val, by omega⟩, rfl⟩
  · rintro ⟨r, rfl⟩
    refine ⟨⟨l - 1 - r.val, by omega⟩, ?_⟩
    congr 1; exact Fin.ext (by dsimp only; omega)

/-- A good path has ordinary endpoints, `none` internal, and at least one label outside `S`. -/
private def IsGoodPath (S : Finset β) {R : Option α → β → Prop} {l : ℕ} (P : EpPath R l) : Prop :=
  P.x ⟨0, Nat.zero_lt_succ _⟩ ≠ none ∧
  P.x ⟨l, Nat.lt_succ_self _⟩ ≠ none ∧
  (∃ p : Fin (l + 1), P.x p = none) ∧
  (∃ q : Fin l, P.y q ∉ S)

omit [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] in
private lemma isGoodPath_ge_three {F : α → Finset β} {S : Finset β} {l : ℕ}
    {P : EpPath (augRel F S) l} (hP : IsGoodPath S P) : 3 ≤ l := by
  obtain ⟨hx0, hxl, ⟨p, hp⟩, ⟨q, hq⟩⟩ := hP
  have hp0 : 0 < p.val := by
    by_contra h0; exact hx0 (by convert hp using 2; exact Fin.ext (by dsimp only; omega))
  have hpl : p.val < l := by
    by_contra hl; exact hxl (by convert hp using 2; exact Fin.ext (by dsimp only; omega))
  by_contra hlt
  have hl2 : l = 2 := by omega
  have hp1 : p.val = 1 := by omega
  have hq_cases : q.val = 0 ∨ q.val = 1 := by omega
  rcases hq_cases with hq0 | hq1
  · have h1 := P.hR q
    have hidx : (⟨q.val + 1, by omega⟩ : Fin (l + 1)) = p := Fin.ext (by dsimp only; omega)
    rw [hidx, hp] at h1; exact hq h1
  · have h1 := P.hL q
    have hidx : (⟨q.val, by omega⟩ : Fin (l + 1)) = p := Fin.ext (by dsimp only; omega)
    rw [hidx, hp] at h1; exact hq h1

omit [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] in
private lemma isGoodPath_reverse {R : Option α → β → Prop} {S : Finset β} {l : ℕ}
    {P : EpPath R l} (hP : IsGoodPath S P) : IsGoodPath S (epReverse P) := by
  obtain ⟨hx0, hxl, ⟨p, hp⟩, ⟨q, hq⟩⟩ := hP
  refine ⟨?_, ?_, ⟨⟨l - p.val, by omega⟩, ?_⟩, ⟨⟨l - 1 - q.val, by omega⟩, ?_⟩⟩
  · simpa [epReverse] using hxl
  · simpa [epReverse] using hx0
  · dsimp only [epReverse]; convert hp using 2; exact Fin.ext (by dsimp only; omega)
  · dsimp only [epReverse]
    have hq_idx : (⟨l - 1 - (l - 1 - q.val), by omega⟩ : Fin l) = q := Fin.ext (by dsimp only; omega)
    rw [hq_idx]; exact hq

omit [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] in
private lemma isGoodPath_rotate {R : Option α → β → Prop} {S : Finset β} {l : ℕ}
    {P : EpPath R l} (hP : IsGoodPath S P)
    (i j : Fin (l + 1)) (hij : i.val < j.val)
    (hi : R (P.x ⟨0, by omega⟩) (P.y ⟨i.val, by omega⟩))
    (hj : R (P.x ⟨l, by omega⟩) (P.y ⟨j.val - 1, by omega⟩))
    (hxi : P.x i ≠ none) (hxj : P.x j ≠ none) :
    IsGoodPath S (epRotate P i j hij hi hj) := by
  obtain ⟨_, _, ⟨p, hp⟩, ⟨q, hq⟩⟩ := hP
  refine ⟨by rw [epRotate_x0]; exact hxi, by rw [epRotate_xl]; exact hxj,
    ⟨epRotX l i.val j.val (by omega) (by omega) p, by
      dsimp only [epRotate]; rw [epRotX_invol hij (by omega)]; exact hp⟩,
    ⟨epRotY l i.val j.val (by omega) (by omega) q, by
      dsimp only [epRotate]; rw [epRotY_invol hij (by omega)]; exact hq⟩⟩

private def epExtNbhd (R : Option α → β → Prop) [DecidableRel R] {l : ℕ}
    (P : EpPath R l) (o : Option α) : Finset β :=
  (univ.filter (R o)) \ univ.image P.y

private def epPathD (R : Option α → β → Prop) [DecidableRel R] {l : ℕ}
    (P : EpPath R l) : Finset (Fin (l + 1)) :=
  univ.filter fun i => ∃ h : i.val < l, R (P.x ⟨0, by omega⟩) (P.y ⟨i.val, h⟩)

private def epPathE (R : Option α → β → Prop) [DecidableRel R] {l : ℕ}
    (P : EpPath R l) : Finset (Fin (l + 1)) :=
  univ.filter fun j => ∃ h : 0 < j.val, R (P.x ⟨l, by omega⟩) (P.y ⟨j.val - 1, by omega⟩)

omit [Fintype α] [DecidableEq α] in
private lemma epPathD_card_eq {R : Option α → β → Prop} [DecidableRel R] {l : ℕ} (P : EpPath R l) :
    (epPathD R P).card = ((univ.filter (R (P.x ⟨0, by omega⟩))) ∩ univ.image P.y).card := by
  refine card_bij (fun i hi => P.y ⟨i.val, (mem_filter.mp hi).2.1⟩) ?_ ?_ ?_
  · intro i hi; obtain ⟨_, hlt, hR⟩ := mem_filter.mp hi
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hR⟩, mem_image.mpr ⟨⟨i.val, hlt⟩, mem_univ _, rfl⟩⟩
  · intro i1 _ i2 _ heq; have h1 := congrArg Fin.val (P.hy heq); dsimp only at h1; exact Fin.ext h1
  · intro w hw; obtain ⟨hw1, hw2⟩ := mem_inter.mp hw
    obtain ⟨r, _, rfl⟩ := mem_image.mp hw2
    exact ⟨⟨r.val, by omega⟩, mem_filter.mpr ⟨mem_univ _, r.isLt, (mem_filter.mp hw1).2⟩, rfl⟩

omit [Fintype α] [DecidableEq α] in
private lemma epPathE_card_eq {R : Option α → β → Prop} [DecidableRel R] {l : ℕ} (P : EpPath R l) :
    (epPathE R P).card = ((univ.filter (R (P.x ⟨l, by omega⟩))) ∩ univ.image P.y).card := by
  refine card_bij (fun j hj => P.y ⟨j.val - 1, by have := (mem_filter.mp hj).2.1; omega⟩) ?_ ?_ ?_
  · intro j hj; obtain ⟨_, hpos, hR⟩ := mem_filter.mp hj
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hR⟩,
      mem_image.mpr ⟨⟨j.val - 1, by omega⟩, mem_univ _, rfl⟩⟩
  · intro j1 hj1 j2 hj2 heq
    have h1 := congrArg Fin.val (P.hy heq); dsimp only at h1
    have hp1 := (mem_filter.mp hj1).2.1; have hp2 := (mem_filter.mp hj2).2.1
    exact Fin.ext (by omega)
  · intro w hw; obtain ⟨hw1, hw2⟩ := mem_inter.mp hw
    obtain ⟨r, _, rfl⟩ := mem_image.mp hw2
    refine ⟨⟨r.val + 1, by omega⟩, mem_filter.mpr ⟨mem_univ _, by dsimp only; omega, ?_⟩, ?_⟩
    · have hidx : (⟨r.val + 1 - 1, by omega⟩ : Fin l) = r := Fin.ext (by dsimp only; omega)
      rw [hidx]; exact (mem_filter.mp hw1).2
    · congr 1

omit [Fintype α] [DecidableEq α] in
private lemma epExtNbhd_add_inter {R : Option α → β → Prop} [DecidableRel R] {l : ℕ}
    (P : EpPath R l) (o : Option α) :
    (epExtNbhd R P o).card + ((univ.filter (R o)) ∩ univ.image P.y).card =
      (univ.filter (R o)).card := by
  unfold epExtNbhd; rw [add_comm, card_inter_add_card_sdiff]

omit [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] in
private lemma epPathD_zero_mem {R : Option α → β → Prop} [DecidableRel R] {l : ℕ}
    (hl : 1 ≤ l) (P : EpPath R l) : (⟨0, by omega⟩ : Fin (l + 1)) ∈ epPathD R P :=
  mem_filter.mpr ⟨mem_univ _, by dsimp only; omega, P.hL ⟨0, by omega⟩⟩

omit [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] in
private lemma epPathE_last_mem {R : Option α → β → Prop} [DecidableRel R] {l : ℕ}
    (hl : 1 ≤ l) (P : EpPath R l) : (⟨l, by omega⟩ : Fin (l + 1)) ∈ epPathE R P := by
  refine mem_filter.mpr ⟨mem_univ _, by dsimp only; omega, ?_⟩
  have hidx : (⟨l - 1 + 1, by omega⟩ : Fin (l + 1)) = ⟨l, by omega⟩ := Fin.ext (by dsimp only; omega)
  simpa [hidx] using P.hR ⟨l - 1, by omega⟩

omit [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] in
private lemma epReverse_mem_D_iff {R : Option α → β → Prop} [DecidableRel R] {l : ℕ}
    (P : EpPath R l) (r : Fin (l + 1)) :
    r ∈ epPathD R (epReverse P) ↔ (⟨l - r.val, by omega⟩ : Fin (l + 1)) ∈ epPathE R P := by
  rw [epPathD, epPathE, Finset.mem_filter, Finset.mem_filter]
  simp only [mem_univ, true_and, epReverse]
  constructor
  · rintro ⟨hlt, hR⟩
    refine ⟨by omega, ?_⟩
    have hx : (⟨l - 0, by omega⟩ : Fin (l + 1)) = ⟨l, by omega⟩ := Fin.ext (by dsimp only; omega)
    have hy : (⟨l - 1 - r.val, by omega⟩ : Fin l) = ⟨l - r.val - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [hx, hy] at hR; exact hR
  · rintro ⟨hpos, hR⟩
    refine ⟨by omega, ?_⟩
    have hx : (⟨l - 0, by omega⟩ : Fin (l + 1)) = ⟨l, by omega⟩ := Fin.ext (by dsimp only; omega)
    have hy : (⟨l - 1 - r.val, by omega⟩ : Fin l) = ⟨l - r.val - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [hx, hy]; exact hR

omit [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] in
private lemma epReverse_mem_E_iff {R : Option α → β → Prop} [DecidableRel R] {l : ℕ}
    (P : EpPath R l) (r : Fin (l + 1)) :
    r ∈ epPathE R (epReverse P) ↔ (⟨l - r.val, by omega⟩ : Fin (l + 1)) ∈ epPathD R P := by
  rw [epPathD, epPathE, Finset.mem_filter, Finset.mem_filter]
  simp only [mem_univ, true_and, epReverse]
  constructor
  · rintro ⟨hpos, hR⟩
    refine ⟨by omega, ?_⟩
    have hx : (⟨l - l, by omega⟩ : Fin (l + 1)) = ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega)
    have hy : (⟨l - 1 - (r.val - 1), by omega⟩ : Fin l) = ⟨l - r.val, by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [hx, hy] at hR; exact hR
  · rintro ⟨hlt, hR⟩
    refine ⟨by omega, ?_⟩
    have hx : (⟨l - l, by omega⟩ : Fin (l + 1)) = ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega)
    have hy : (⟨l - 1 - (r.val - 1), by omega⟩ : Fin l) = ⟨l - r.val, by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [hx, hy]; exact hR

/-! ## Section 3: No Good Cycle, Path Counting, and Maximality (`l = k - 1`) -/

/-- A bipartite `2t`-cycle using `none` and at least one label outside `S`. -/
private def HasGoodCycle (R : Option α → β → Prop) (S : Finset β) (t : ℕ) : Prop :=
  ∃ (xs : Fin t → Option α) (ys : Fin t → β),
    Function.Injective xs ∧ Function.Injective ys ∧
    (∃ p : Fin t, xs p = none) ∧ (∃ q : Fin t, ys q ∉ S) ∧
    ∀ r : Fin t, R (xs r) (ys r) ∧
      R (xs ⟨(r.val + 1) % t, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) r.isLt)⟩) (ys r)

omit [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] in
private lemma shift_fin_inj {t : ℕ} (ht : 1 ≤ t) (c : ℕ) {r1 r2 : Fin t}
    (h : (c + r1.val) % t = (c + r2.val) % t) : r1 = r2 := by
  set s := c % t
  have hs : s < t := Nat.mod_lt _ (by omega)
  have hmod : (s + r1.val) % t = (s + r2.val) % t :=
    calc (s + r1.val) % t = (c + r1.val) % t := by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      _ = (c + r2.val) % t := h
      _ = (s + r2.val) % t := by symm; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have hr1 := r1.isLt; have hr2 := r2.isLt
  apply Fin.ext
  by_cases c1 : s + r1.val < t <;> by_cases c2 : s + r2.val < t
  · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_of_lt c2] at hmod; omega
  · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hmod; omega
  · rw [Nat.mod_eq_of_lt c2, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hmod; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hmod; omega

omit [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] in
/-- Helper for Subcase 1 of `no_good_cycle_of_max`: enter a `2(l+1)`-cycle at a cycle label `ys r0`
    from a fresh ordinary row `x_new`, traversing in the direction ending at an ordinary row. -/
private lemma extend_good_cycle_hit {R : Option α → β → Prop} {S : Finset β} {l : ℕ} (hl : 3 ≤ l)
    {xs : Fin (l + 1) → Option α} {ys : Fin (l + 1) → β}
    (hxs : Function.Injective xs) (hys : Function.Injective ys)
    (hp_ex : ∃ p : Fin (l + 1), xs p = none) (hq_ex : ∃ q : Fin (l + 1), ys q ∉ S)
    (hadj : ∀ r : Fin (l + 1), R (xs r) (ys r) ∧
      R (xs ⟨(r.val + 1) % (l + 1), Nat.mod_lt _ (by omega)⟩) (ys r))
    (x_new : Option α) (hx_ord : x_new ≠ none) (hx_fresh : ∀ r, xs r ≠ x_new)
    (r0 : Fin (l + 1)) (hhit : R x_new (ys r0)) :
    ∃ P : EpPath R (l + 1), IsGoodPath S P := by
  let t := l + 1
  obtain ⟨p, hp⟩ := hp_ex
  obtain ⟨q, hq⟩ := hq_ex
  by_cases hend : xs r0 ≠ none
  · -- Forward traversal: `x_new, ys r0, xs (r0+1), ys (r0+1), ..., ys (r0+l), xs r0`.
    let P : EpPath R t := {
      x := fun i => if h0 : i.val = 0 then x_new else xs ⟨(r0.val + i.val) % t, Nat.mod_lt _ (by omega)⟩
      y := fun i => ys ⟨(r0.val + i.val) % t, Nat.mod_lt _ (by omega)⟩
      hx := by
        intro a b hab; dsimp only at hab; split_ifs at hab with ha hb hb
        · exact Fin.ext (by omega)
        · exact (hx_fresh _ hab.symm).elim
        · exact (hx_fresh _ hab).elim
        · have h1 := congrArg Fin.val (hxs hab); dsimp only at h1
          have h2 : (r0.val + 1 + (a.val - 1)) % t = (r0.val + 1 + (b.val - 1)) % t := by
            rw [show r0.val + 1 + (a.val - 1) = r0.val + a.val by omega,
                show r0.val + 1 + (b.val - 1) = r0.val + b.val by omega]; exact h1
          have h3 := shift_fin_inj (t := t) (by omega) (r0.val + 1)
            (r1 := ⟨a.val - 1, by omega⟩) (r2 := ⟨b.val - 1, by omega⟩) h2
          have h4 := congrArg Fin.val h3; dsimp only at h4; exact Fin.ext (by omega)
      hy := fun a b hab => shift_fin_inj (by omega) r0.val (congrArg Fin.val (hys hab))
      hL := by
        intro i; dsimp only
        by_cases hi : i.val = 0
        · rw [dite_eq_left hi]
          have hEq : (⟨(r0.val + i.val) % t, Nat.mod_lt _ (by omega)⟩ : Fin t) = r0 :=
            Fin.ext (by dsimp only; rw [hi, Nat.add_zero, Nat.mod_eq_of_lt r0.isLt])
          rw [hEq]; exact hhit
        · rw [dite_eq_right hi]; exact (hadj ⟨(r0.val + i.val) % t, Nat.mod_lt _ (by omega)⟩).1
      hR := by
        intro i; dsimp only; rw [dite_eq_right (by omega : ¬ (i.val + 1 = 0))]
        have hstep : (⟨(r0.val + (i.val + 1)) % t, Nat.mod_lt _ (by omega)⟩ : Fin t) =
            ⟨((r0.val + i.val) % t + 1) % t, Nat.mod_lt _ (by omega)⟩ := by
          apply Fin.ext; dsimp only; symm
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
        rw [hstep]; exact (hadj ⟨(r0.val + i.val) % t, Nat.mod_lt _ (by omega)⟩).2
    }
    refine ⟨P, by dsimp only [P]; rw [dite_eq_left rfl]; exact hx_ord, ?_, ?_, ?_⟩
    · dsimp only [P]; rw [dite_eq_right (by omega : ¬ (t = 0))]
      have hEq : (⟨(r0.val + t) % t, Nat.mod_lt _ (by omega)⟩ : Fin t) = r0 :=
        Fin.ext (by dsimp only; rw [Nat.add_mod_right, Nat.mod_eq_of_lt r0.isLt])
      rw [hEq]; exact hend
    · -- `p` appears at index `ip := (p + t - r0) % t`, nonzero since `xs r0 ≠ none = xs p`.
      have hpne : p ≠ r0 := fun h => hend (h ▸ hp)
      set d := (p.val + t - r0.val) % t
      have hd_pos : 0 < d := by
        by_contra h0
        have hd0 : d = 0 := by omega
        have h1 : (r0.val + d) % t = p.val := by
          dsimp only [d]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
            show r0.val + (p.val + t - r0.val) = p.val + t by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt p.isLt]
        rw [hd0, Nat.add_zero, Nat.mod_eq_of_lt r0.isLt] at h1
        exact hpne (Fin.ext h1.symm)
      have hd_lt : d < t := Nat.mod_lt _ (by omega)
      refine ⟨⟨d, by omega⟩, ?_⟩
      dsimp only [P]; rw [dite_eq_right (by omega : ¬ (d = 0))]
      have hEq : (⟨(r0.val + d) % t, Nat.mod_lt _ (by omega)⟩ : Fin t) = p := by
        apply Fin.ext; dsimp only [d]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
          show r0.val + (p.val + t - r0.val) = p.val + t by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt p.isLt]
      rw [hEq]; exact hp
    · set dq := (q.val + t - r0.val) % t
      refine ⟨⟨dq, Nat.mod_lt _ (by omega)⟩, ?_⟩
      dsimp only [P]
      have hEq : (⟨(r0.val + dq) % t, Nat.mod_lt _ (by omega)⟩ : Fin t) = q := by
        apply Fin.ext; dsimp only [dq]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
          show r0.val + (q.val + t - r0.val) = q.val + t by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt q.isLt]
      rw [hEq]; exact hq
  · -- `xs r0 = none`, so `xs ((r0 + 1) % t) ≠ none`. Traverse backward:
    -- `x_new, ys r0, xs r0, ys (r0-1), xs (r0-1), ..., ys (r0+1), xs (r0+1)`.
    have hxr0 : xs r0 = none := not_not.mp hend
    let r1 : Fin t := ⟨(r0.val + 1) % t, Nat.mod_lt _ (by omega)⟩
    have hr1_ne : r1 ≠ r0 := fun h => by
      have hv := congrArg Fin.val h; dsimp only [r1] at hv
      by_cases hc : r0.val + 1 < t
      · rw [Nat.mod_eq_of_lt hc] at hv; omega
      · rw [show r0.val + 1 = t by omega, Nat.mod_self] at hv; omega
    have hend1 : xs r1 ≠ none := fun h => hr1_ne (hxs (h.trans hxr0.symm))
    let P : EpPath R t := {
      x := fun i => if h0 : i.val = 0 then x_new
        else xs ⟨(r0.val + 1 + t - i.val) % t, Nat.mod_lt _ (by omega)⟩
      y := fun i => ys ⟨(r0.val + t - i.val) % t, Nat.mod_lt _ (by omega)⟩
      hx := by
        intro a b hab; dsimp only at hab; split_ifs at hab with ha hb hb
        · exact Fin.ext (by omega)
        · exact (hx_fresh _ hab.symm).elim
        · exact (hx_fresh _ hab).elim
        · have h1 := congrArg Fin.val (hxs hab); dsimp only at h1
          have h2 : (r0.val + 1 + (t - a.val)) % t = (r0.val + 1 + (t - b.val)) % t := by
            rw [show r0.val + 1 + (t - a.val) = r0.val + 1 + t - a.val by omega,
                show r0.val + 1 + (t - b.val) = r0.val + 1 + t - b.val by omega]; exact h1
          have h3 := shift_fin_inj (t := t) (by omega) (r0.val + 1)
            (r1 := ⟨t - a.val, by omega⟩) (r2 := ⟨t - b.val, by omega⟩) h2
          have h4 := congrArg Fin.val h3; dsimp only at h4; exact Fin.ext (by omega)
      hy := fun a b hab => by
        have h1 := congrArg Fin.val (hys hab); dsimp only at h1
        have h2 : (r0.val + 1 + (t - 1 - a.val)) % t = (r0.val + 1 + (t - 1 - b.val)) % t := by
          rw [show r0.val + 1 + (t - 1 - a.val) = r0.val + t - a.val by omega,
              show r0.val + 1 + (t - 1 - b.val) = r0.val + t - b.val by omega]; exact h1
        have h3 := shift_fin_inj (t := t) (by omega) (r0.val + 1)
          (r1 := ⟨t - 1 - a.val, by omega⟩) (r2 := ⟨t - 1 - b.val, by omega⟩) h2
        have h4 := congrArg Fin.val h3; dsimp only at h4; exact Fin.ext (by omega)
      hL := by
        intro i; dsimp only
        by_cases hi : i.val = 0
        · rw [dite_eq_left hi]
          have hEq : (⟨(r0.val + t - i.val) % t, Nat.mod_lt _ (by omega)⟩ : Fin t) = r0 :=
            Fin.ext (by dsimp only; rw [hi, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt r0.isLt])
          rw [hEq]; exact hhit
        · rw [dite_eq_right hi]
          have hstep : (⟨(r0.val + 1 + t - i.val) % t, Nat.mod_lt _ (by omega)⟩ : Fin t) =
              ⟨((r0.val + t - i.val) % t + 1) % t, Nat.mod_lt _ (by omega)⟩ := by
            apply Fin.ext; dsimp only; symm
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1; omega
          rw [hstep]; exact (hadj ⟨(r0.val + t - i.val) % t, Nat.mod_lt _ (by omega)⟩).2
      hR := by
        intro i; dsimp only; rw [dite_eq_right (by omega : ¬ (i.val + 1 = 0))]
        have hidx : (⟨(r0.val + 1 + t - (i.val + 1)) % t, Nat.mod_lt _ (by omega)⟩ : Fin t) =
            ⟨(r0.val + t - i.val) % t, Nat.mod_lt _ (by omega)⟩ := by
          apply Fin.ext; dsimp only; congr 1; omega
        rw [hidx]; exact (hadj ⟨(r0.val + t - i.val) % t, Nat.mod_lt _ (by omega)⟩).1
    }
    refine ⟨P, by dsimp only [P]; rw [dite_eq_left rfl]; exact hx_ord, ?_, ?_, ?_⟩
    · dsimp only [P]; rw [dite_eq_right (by omega : ¬ (t = 0))]
      have hEq : (⟨(r0.val + 1 + t - t) % t, Nat.mod_lt _ (by omega)⟩ : Fin t) = r1 :=
        Fin.ext (by dsimp only [r1]; rw [Nat.add_sub_cancel])
      rw [hEq]; exact hend1
    · -- `none = xs r0` appears at index `1`!
      refine ⟨⟨1, by omega⟩, ?_⟩
      dsimp only [P]; rw [dite_eq_right (by omega : ¬ (1 = 0))]
      have hEq : (⟨(r0.val + 1 + t - 1) % t, Nat.mod_lt _ (by omega)⟩ : Fin t) = r0 :=
        Fin.ext (by dsimp only; rw [show r0.val + 1 + t - 1 = r0.val + t by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt r0.isLt])
      rw [hEq]; exact hxr0
    · let dq := (r0.val + t - q.val) % t
      refine ⟨⟨dq, Nat.mod_lt _ (by omega)⟩, ?_⟩
      dsimp only [P]
      have hEq : (⟨(r0.val + t - dq) % t, Nat.mod_lt _ (by omega)⟩ : Fin t) = q := by
        apply Fin.ext; dsimp only [dq]
        have hlt := q.isLt; have hr0l := r0.isLt
        by_cases hc : q.val ≤ r0.val
        · have hd : (r0.val + t - q.val) % t = r0.val - q.val := by
            rw [show r0.val + t - q.val = (r0.val - q.val) + t by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega)]
          rw [hd, show r0.val + t - (r0.val - q.val) = q.val + t by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
        · have hd : (r0.val + t - q.val) % t = r0.val + t - q.val := Nat.mod_eq_of_lt (by omega)
          rw [hd, show r0.val + t - (r0.val + t - q.val) = q.val by omega, Nat.mod_eq_of_lt hlt]
      rw [hEq]; exact hq

omit [Fintype α] [DecidableEq α] in
/-- Helper for Subcase 2 of `no_good_cycle_of_max`: when `x_new` sees no cycle label, break the
    cycle at a label `ys b` not equal to `ys q` and not incident to `xs p = none`. -/
private lemma extend_good_cycle_miss {k l : ℕ} (hl : 3 ≤ l) (hlk : l ≤ k - 1)
    (hcardB : Fintype.card β = 2 * k - 1)
    {F : α → Finset β} (hF : ∀ a : α, (F a).card = k) {S : Finset β}
    {xs : Fin (l + 1) → Option α} {ys : Fin (l + 1) → β}
    (hxs : Function.Injective xs) (hys : Function.Injective ys)
    (hp_ex : ∃ p : Fin (l + 1), xs p = none) (hq_ex : ∃ q : Fin (l + 1), ys q ∉ S)
    (hadj : ∀ r : Fin (l + 1), augRel F S (xs r) (ys r) ∧
      augRel F S (xs ⟨(r.val + 1) % (l + 1), Nat.mod_lt _ (by omega)⟩) (ys r))
    (x_new : Option α) (hx_ord : x_new ≠ none) (hx_fresh : ∀ r, xs r ≠ x_new)
    (hmiss : ∀ r, ¬ augRel F S x_new (ys r)) :
    ∃ P : EpPath (augRel F S) (l + 1), IsGoodPath S P := by
  let t := l + 1
  obtain ⟨p, hp⟩ := hp_ex
  obtain ⟨q, hq⟩ := hq_ex
  let pprev : Fin t := ⟨(p.val + t - 1) % t, Nat.mod_lt _ (by omega)⟩
  let forb : Finset (Fin t) := {q, p, pprev}
  have hforb_lt : forb.card < (univ : Finset (Fin t)).card := by
    have h1 : forb.card ≤ 3 := by
      calc forb.card ≤ ({p, pprev} : Finset (Fin t)).card + 1 := card_insert_le _ _
        _ ≤ ({pprev} : Finset (Fin t)).card + 1 + 1 := by have := card_insert_le p {pprev}; omega
        _ = 3 := by simp
    rw [card_univ, Fintype.card_fin]; omega
  obtain ⟨b, _, hb_not⟩ := exists_mem_notMem_of_card_lt_card hforb_lt
  have hbq : b ≠ q := fun h => hb_not (by simp [forb, h])
  have hbp : b ≠ p := fun h => hb_not (by simp [forb, h])
  have hbpp : b ≠ pprev := fun h => hb_not (by simp [forb, h])
  let b1 : Fin t := ⟨(b.val + 1) % t, Nat.mod_lt _ (by omega)⟩
  have hxb_ord : xs b ≠ none := fun h => hbp (hxs (h.trans hp.symm))
  have hxb1_ord : xs b1 ≠ none := by
    intro h
    have hEq : b1 = p := hxs (h.trans hp.symm)
    apply hbpp; apply Fin.ext; dsimp only [pprev]
    have hv := congrArg Fin.val hEq; dsimp only [b1] at hv
    rw [← hv]
    by_cases hc : b.val + 1 < t
    · rw [Nat.mod_eq_of_lt hc, show b.val + 1 + t - 1 = b.val + t by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt b.isLt]
    · rw [show b.val + 1 = t by omega, Nat.mod_self, Nat.zero_add,
          Nat.mod_eq_of_lt (by omega)]; omega
  -- Both `x_new` and `xs b1` are ordinary rows, so they share a neighbour `w` (which avoids `image ys`).
  have hdeg_ord : ∀ o : Option α, o ≠ none → (univ.filter (augRel F S o)).card = k := by
    intro o ho
    cases o with
    | none => exact (ho rfl).elim
    | some a => rw [filter_augRel_some]; exact hF a
  have hinter : ((univ.filter (augRel F S x_new)) ∩ (univ.filter (augRel F S (xs b1)))).Nonempty := by
    rw [← card_pos]
    have h1 := hdeg_ord x_new hx_ord
    have h2 := hdeg_ord (xs b1) hxb1_ord
    have hun : ((univ.filter (augRel F S x_new)) ∪ (univ.filter (augRel F S (xs b1)))).card ≤ 2 * k - 1 := by
      calc _ ≤ (univ : Finset β).card := card_le_univ _
        _ = 2 * k - 1 := by rw [card_univ, hcardB]
    have hcu := card_union_add_card_inter (univ.filter (augRel F S x_new)) (univ.filter (augRel F S (xs b1)))
    omega
  obtain ⟨w, hw⟩ := hinter
  have hw_new : augRel F S x_new w := (mem_filter.mp (mem_inter.mp hw).1).2
  have hw_b1 : augRel F S (xs b1) w := (mem_filter.mp (mem_inter.mp hw).2).2
  have hw_fresh : ∀ r : Fin t, ys r ≠ w := fun r hr => hmiss r (hr.symm ▸ hw_new)
  -- Path: `x_new, w, xs (b+1), ys (b+1), xs (b+2), ..., ys (b-1), xs b`.
  let P : EpPath (augRel F S) t := {
    x := fun i => if h0 : i.val = 0 then x_new else xs ⟨(b.val + i.val) % t, Nat.mod_lt _ (by omega)⟩
    y := fun i => if h0 : i.val = 0 then w else ys ⟨(b.val + i.val) % t, Nat.mod_lt _ (by omega)⟩
    hx := by
      intro i j hij; dsimp only at hij; split_ifs at hij with hi hj hj
      · exact Fin.ext (by omega)
      · exact (hx_fresh _ hij.symm).elim
      · exact (hx_fresh _ hij).elim
      · have h1 := congrArg Fin.val (hxs hij); dsimp only at h1
        have h2 : (b.val + 1 + (i.val - 1)) % t = (b.val + 1 + (j.val - 1)) % t := by
          rw [show b.val + 1 + (i.val - 1) = b.val + i.val by omega,
              show b.val + 1 + (j.val - 1) = b.val + j.val by omega]; exact h1
        have h3 := shift_fin_inj (t := t) (by omega) (b.val + 1)
          (r1 := ⟨i.val - 1, by omega⟩) (r2 := ⟨j.val - 1, by omega⟩) h2
        have h4 := congrArg Fin.val h3; dsimp only at h4; exact Fin.ext (by omega)
    hy := by
      intro i j hij; dsimp only at hij; split_ifs at hij with hi hj hj
      · exact Fin.ext (by omega)
      · exact (hw_fresh _ hij.symm).elim
      · exact (hw_fresh _ hij).elim
      · exact shift_fin_inj (by omega) b.val (congrArg Fin.val (hys hij))
    hL := by
      intro i; dsimp only
      by_cases hi : i.val = 0
      · rw [dite_eq_left hi, dite_eq_left hi]; exact hw_new
      · rw [dite_eq_right hi, dite_eq_right hi]; exact (hadj ⟨(b.val + i.val) % t, Nat.mod_lt _ (by omega)⟩).1
    hR := by
      intro i; dsimp only; rw [dite_eq_right (by omega : ¬ (i.val + 1 = 0))]
      by_cases hi : i.val = 0
      · rw [dite_eq_left hi]
        have hEq : (⟨(b.val + (i.val + 1)) % t, Nat.mod_lt _ (by omega)⟩ : Fin t) = b1 := by
          apply Fin.ext; dsimp only [b1]; rw [hi]
        rw [hEq]; exact hw_b1
      · rw [dite_eq_right hi]
        have hstep : (⟨(b.val + (i.val + 1)) % t, Nat.mod_lt _ (by omega)⟩ : Fin t) =
            ⟨((b.val + i.val) % t + 1) % t, Nat.mod_lt _ (by omega)⟩ := by
          apply Fin.ext; dsimp only; symm
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
        rw [hstep]; exact (hadj ⟨(b.val + i.val) % t, Nat.mod_lt _ (by omega)⟩).2
  }
  refine ⟨P, by dsimp only [P]; rw [dite_eq_left rfl]; exact hx_ord, ?_, ?_, ?_⟩
  · dsimp only [P]; rw [dite_eq_right (by omega : ¬ (t = 0))]
    have hEq : (⟨(b.val + t) % t, Nat.mod_lt _ (by omega)⟩ : Fin t) = b :=
      Fin.ext (by dsimp only; rw [Nat.add_mod_right, Nat.mod_eq_of_lt b.isLt])
    rw [hEq]; exact hxb_ord
  · set dp := (p.val + t - b.val) % t
    have hdp_pos : 0 < dp := by
      by_contra h0
      have hd0 : dp = 0 := by omega
      have h1 : (b.val + dp) % t = p.val := by
        dsimp only [dp]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
          show b.val + (p.val + t - b.val) = p.val + t by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt p.isLt]
      rw [hd0, Nat.add_zero, Nat.mod_eq_of_lt b.isLt] at h1
      exact hbp (Fin.ext h1)
    have hdp_lt : dp < t := Nat.mod_lt _ (by omega)
    refine ⟨⟨dp, by omega⟩, ?_⟩
    dsimp only [P]; rw [dite_eq_right (by omega : ¬ (dp = 0))]
    have hEq : (⟨(b.val + dp) % t, Nat.mod_lt _ (by omega)⟩ : Fin t) = p := by
      apply Fin.ext; dsimp only [dp]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
        show b.val + (p.val + t - b.val) = p.val + t by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt p.isLt]
    rw [hEq]; exact hp
  · set dq := (q.val + t - b.val) % t
    have hdq_pos : 0 < dq := by
      by_contra h0
      have hd0 : dq = 0 := by omega
      have h1 : (b.val + dq) % t = q.val := by
        dsimp only [dq]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
          show b.val + (q.val + t - b.val) = q.val + t by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt q.isLt]
      rw [hd0, Nat.add_zero, Nat.mod_eq_of_lt b.isLt] at h1
      exact hbq (Fin.ext h1)
    refine ⟨⟨dq, Nat.mod_lt _ (by omega)⟩, ?_⟩
    dsimp only [P]; rw [dite_eq_right (by omega : ¬ (dq = 0))]
    have hEq : (⟨(b.val + dq) % t, Nat.mod_lt _ (by omega)⟩ : Fin t) = q := by
      apply Fin.ext; dsimp only [dq]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
        show b.val + (q.val + t - b.val) = q.val + t by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt q.isLt]
    rw [hEq]; exact hq

/-- A maximal good path of length `l` forbids any good `2(l+1)`-cycle. -/
private lemma no_good_cycle_of_max {k l : ℕ}
    (hcardA : Fintype.card α = k - 1) (hcardB : Fintype.card β = 2 * k - 1)
    {F : α → Finset β} (hF : ∀ a : α, (F a).card = k) {S : Finset β}
    (hno : ¬ HasBipCycle (augRel F S) k)
    (hl3 : 3 ≤ l) (hlk : l ≤ k - 1)
    (hmax : ¬ ∃ P : EpPath (augRel F S) (l + 1), IsGoodPath S P) :
    ¬ HasGoodCycle (augRel F S) S (l + 1) := by
  rintro ⟨xs, ys, hxs, hys, hp_ex, hq_ex, hadj⟩
  by_cases htop : l = k - 1
  · have hEq : l + 1 = k := by omega
    apply hno
    rw [← hEq]
    exact ⟨xs, ys, hxs, hys, hadj⟩
  · have hcardO : Fintype.card (Option α) = k := by rw [Fintype.card_option, hcardA]; omega
    have hlt : (univ.image xs).card < (univ : Finset (Option α)).card := by
      rw [card_image_of_injective _ hxs, card_univ, Fintype.card_fin, card_univ, hcardO]; omega
    obtain ⟨x_new, _, hx_new⟩ := exists_mem_notMem_of_card_lt_card hlt
    have hx_fresh : ∀ r, xs r ≠ x_new := fun r hr => hx_new (mem_image.mpr ⟨r, mem_univ _, hr⟩)
    obtain ⟨p, hp⟩ := hp_ex
    have hx_ord : x_new ≠ none := fun h => hx_fresh p (hp.trans h.symm)
    by_cases hhit : ∃ r0 : Fin (l + 1), augRel F S x_new (ys r0)
    · obtain ⟨r0, hr0⟩ := hhit
      exact hmax (extend_good_cycle_hit hl3 hxs hys ⟨p, hp⟩ hq_ex hadj x_new hx_ord hx_fresh r0 hr0)
    · push Not at hhit
      exact hmax (extend_good_cycle_miss hl3 hlk hcardB hF hxs hys ⟨p, hp⟩ hq_ex hadj x_new hx_ord hx_fresh hhit)

omit [Fintype α] [DecidableEq α] in
/-- Any path containing `none` and an outside-`S` label (even if `none` is an endpoint) has
    disjoint external neighbourhoods at its endpoints when no good `2(l+1)`-cycle exists. -/
private lemma epDisjoint_ext_ends {R : Option α → β → Prop} [DecidableRel R] {S : Finset β} {l : ℕ}
    (Q : EpPath R l) (hp_ex : ∃ p : Fin (l + 1), Q.x p = none) (hq_ex : ∃ q : Fin l, Q.y q ∉ S)
    (hno : ¬ HasGoodCycle R S (l + 1)) :
    Disjoint (epExtNbhd R Q (Q.x ⟨0, by omega⟩)) (epExtNbhd R Q (Q.x ⟨l, by omega⟩)) := by
  rw [Finset.disjoint_left]
  intro w hw1 hw2
  obtain ⟨hR0, hwI⟩ := mem_sdiff.mp hw1
  obtain ⟨hRl, _⟩ := mem_sdiff.mp hw2
  have h0 : R (Q.x ⟨0, by omega⟩) w := (mem_filter.mp hR0).2
  have hl : R (Q.x ⟨l, by omega⟩) w := (mem_filter.mp hRl).2
  have hw_ne : ∀ r : Fin l, Q.y r ≠ w := fun r hr => hwI (mem_image.mpr ⟨r, mem_univ _, hr⟩)
  obtain ⟨q, hq⟩ := hq_ex
  apply hno
  refine ⟨Q.x, fun r => if hr : r.val < l then Q.y ⟨r.val, hr⟩ else w, Q.hx, ?_, hp_ex,
    ⟨⟨q.val, by omega⟩, by dsimp only; rw [dite_eq_left q.isLt]; exact hq⟩, ?_⟩
  · intro a b hab; dsimp only at hab; split_ifs at hab with ha hb hb
    · have h1 := congrArg Fin.val (Q.hy hab); dsimp only at h1; exact Fin.ext h1
    · exact (hw_ne _ hab).elim
    · exact (hw_ne _ hab.symm).elim
    · exact Fin.ext (by omega)
  · intro r; dsimp only
    by_cases hr : r.val < l
    · rw [dite_eq_left hr]
      have h1 : Q.x r = Q.x ⟨(⟨r.val, hr⟩ : Fin l).val, by omega⟩ := rfl
      have h2 : Q.x ⟨(r.val + 1) % (l + 1), Nat.mod_lt _ (by omega)⟩ =
          Q.x ⟨(⟨r.val, hr⟩ : Fin l).val + 1, by omega⟩ := by
        congr 1; exact Fin.ext (by dsimp only; rw [Nat.mod_eq_of_lt (by omega)])
      rw [h1, h2]; exact ⟨Q.hL ⟨r.val, hr⟩, Q.hR ⟨r.val, hr⟩⟩
    · rw [dite_eq_right hr]
      have hrl : r = ⟨l, by omega⟩ := Fin.ext (by dsimp only; omega)
      have hnext : (⟨(r.val + 1) % (l + 1), Nat.mod_lt _ (by omega)⟩ : Fin (l + 1)) = ⟨0, by omega⟩ :=
        Fin.ext (by dsimp only; rw [show r.val + 1 = l + 1 by omega, Nat.mod_self])
      rw [hnext]; exact ⟨hrl.symm ▸ hl, h0⟩

omit [Fintype α] [DecidableEq α] in
private lemma epExtNbhd_disjoint_of_DE {R : Option α → β → Prop} [DecidableRel R] {S : Finset β} {l : ℕ}
    (P : EpPath R l) (hp_ex : ∃ p : Fin (l + 1), P.x p = none) (hq_ex : ∃ q : Fin l, P.y q ∉ S)
    (hno : ¬ HasGoodCycle R S (l + 1))
    {i j : Fin (l + 1)} (hi : i ∈ epPathD R P) (hj : j ∈ epPathE R P) (hij : i.val < j.val) :
    Disjoint (epExtNbhd R P (P.x i)) (epExtNbhd R P (P.x j)) := by
  obtain ⟨_, hlt, hRi⟩ := mem_filter.mp hi
  obtain ⟨_, hpos, hRj⟩ := mem_filter.mp hj
  let P' := epRotate P i j hij hRi hRj
  obtain ⟨p, hp⟩ := hp_ex
  obtain ⟨q, hq⟩ := hq_ex
  have hp' : ∃ p' : Fin (l + 1), P'.x p' = none :=
    ⟨epRotX l i.val j.val (by omega) (by omega) p, by
      dsimp only [P', epRotate]; rw [epRotX_invol hij (by omega)]; exact hp⟩
  have hq' : ∃ q' : Fin l, P'.y q' ∉ S :=
    ⟨epRotY l i.val j.val (by omega) (by omega) q, by
      dsimp only [P', epRotate]; rw [epRotY_invol hij (by omega)]; exact hq⟩
  have hdisj := epDisjoint_ext_ends P' hp' hq' hno
  have hI : univ.image P'.y = univ.image P.y := epRotate_image_y P i j hij hRi hRj
  have hx0 : P'.x ⟨0, by omega⟩ = P.x i := epRotate_x0 P i j hij hRi hRj
  have hxl : P'.x ⟨l, by omega⟩ = P.x j := epRotate_xl P i j hij hRi hRj
  unfold epExtNbhd; rw [← hI, ← hx0, ← hxl]; exact hdisj

omit [Fintype α] [DecidableEq α] in
private lemma epExtNbhd_card_ge {k l : ℕ}
    {F : α → Finset β} (hF : ∀ a : α, (F a).card = k)
    {S : Finset β} (hS : S.card = k - 1)
    (P : EpPath (augRel F S) l) (hq_ex : ∃ q : Fin l, P.y q ∉ S) (o : Option α) :
    k - l ≤ (epExtNbhd (augRel F S) P o).card := by
  have hI_card : (univ.image P.y).card = l := by
    rw [card_image_of_injective _ P.hy, card_univ, Fintype.card_fin]
  have hadd := epExtNbhd_add_inter P o
  cases o with
  | some a =>
    have hdeg : (univ.filter (augRel F S (some a))).card = k := by rw [filter_augRel_some]; exact hF a
    have hle : ((univ.filter (augRel F S (some a))) ∩ univ.image P.y).card ≤ l :=
      (card_le_card inter_subset_right).trans hI_card.le
    omega
  | none =>
    obtain ⟨q, hq⟩ := hq_ex
    have hl_pos : 1 ≤ l := by have := q.isLt; omega
    have hdeg : (univ.filter (augRel F S none)).card = k - 1 := by rw [filter_augRel_none]; exact hS
    have hsub : (univ.filter (augRel F S none)) ∩ univ.image P.y ⊆ (univ.image P.y).erase (P.y q) := by
      intro w hw
      have hwS : w ∈ S := (mem_filter.mp (mem_inter.mp hw).1).2
      have hwI : w ∈ univ.image P.y := (mem_inter.mp hw).2
      exact mem_erase.mpr ⟨fun heq => hq (heq ▸ hwS), hwI⟩
    have hle : ((univ.filter (augRel F S none)) ∩ univ.image P.y).card ≤ l - 1 := by
      calc _ ≤ ((univ.image P.y).erase (P.y q)).card := card_le_card hsub
        _ = l - 1 := by rw [card_erase_of_mem (mem_image.mpr ⟨q, mem_univ _, rfl⟩), hI_card]
    omega

omit [Fintype α] [DecidableEq α] in
/-- Exact counting identities on any good path `P` avoiding good `2(l+1)`-cycles. -/
private lemma epPath_counting {k l : ℕ}
    (hcardB : Fintype.card β = 2 * k - 1)
    {F : α → Finset β} (hF : ∀ a : α, (F a).card = k)
    {S : Finset β} (hS : S.card = k - 1)
    (hl1 : 1 ≤ l) (hlk : l ≤ k - 1)
    (P : EpPath (augRel F S) l) (hP : IsGoodPath S P)
    (hno : ¬ HasGoodCycle (augRel F S) S (l + 1)) :
    epPathD (augRel F S) P ∪ epPathE (augRel F S) P = univ ∧
    (epExtNbhd (augRel F S) P (P.x ⟨0, by omega⟩)).card + (epPathD (augRel F S) P).card = k ∧
    (epExtNbhd (augRel F S) P (P.x ⟨l, by omega⟩)).card + (epPathE (augRel F S) P).card = k ∧
    (∀ i ∈ epPathD (augRel F S) P ∩ epPathE (augRel F S) P,
      (epExtNbhd (augRel F S) P (P.x i)).card = 1 ∧ l = k - 1 ∧
      (P.x i ≠ none → ∀ r : Fin l, augRel F S (P.x i) (P.y r))) ∧
    univ \ univ.image P.y =
      epExtNbhd (augRel F S) P (P.x ⟨0, by omega⟩) ∪ epExtNbhd (augRel F S) P (P.x ⟨l, by omega⟩) ∪
      (epPathD (augRel F S) P ∩ epPathE (augRel F S) P).biUnion (fun i => epExtNbhd (augRel F S) P (P.x i)) := by
  let R := augRel F S
  obtain ⟨hx0, hxl, hp_ex, hq_ex⟩ := hP
  let O := (univ : Finset β) \ univ.image P.y
  let A := epExtNbhd R P (P.x ⟨0, by omega⟩)
  let B := epExtNbhd R P (P.x ⟨l, by omega⟩)
  let D := epPathD R P
  let E := epPathE R P
  let H := D ∩ E
  let M := H.biUnion (fun i => epExtNbhd R P (P.x i))
  have hI_card : (univ.image P.y).card = l := by
    rw [card_image_of_injective _ P.hy, card_univ, Fintype.card_fin]
  have hO_card : O.card = 2 * k - 1 - l := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, hcardB, hI_card]
  have hA_sub : A ⊆ O := sdiff_subset_sdiff (subset_univ _) (Subset.refl _)
  have hB_sub : B ⊆ O := sdiff_subset_sdiff (subset_univ _) (Subset.refl _)
  have hM_sub : M ⊆ O := fun w hw => by
    obtain ⟨i, _, hwi⟩ := mem_biUnion.mp hw
    exact sdiff_subset_sdiff (subset_univ _) (Subset.refl _) hwi
  have hAB : Disjoint A B := epDisjoint_ext_ends P hp_ex hq_ex hno
  have hAM : Disjoint A M := by
    rw [Finset.disjoint_left]; intro w hwA hwM
    obtain ⟨i, hiH, hwi⟩ := mem_biUnion.mp hwM
    have hiE := (mem_inter.mp hiH).2
    exact Finset.disjoint_left.mp
      (epExtNbhd_disjoint_of_DE P hp_ex hq_ex hno (epPathD_zero_mem hl1 P) hiE (mem_filter.mp hiE).2.1) hwA hwi
  have hBM : Disjoint B M := by
    rw [Finset.disjoint_left]; intro w hwB hwM
    obtain ⟨i, hiH, hwi⟩ := mem_biUnion.mp hwM
    have hiD := (mem_inter.mp hiH).1
    exact Finset.disjoint_left.mp
      (epExtNbhd_disjoint_of_DE P hp_ex hq_ex hno hiD (epPathE_last_mem hl1 P) (mem_filter.mp hiD).2.1) hwi hwB
  have hM_pw : (H : Set (Fin (l + 1))).PairwiseDisjoint (fun i => epExtNbhd R P (P.x i)) := by
    intro i hi j hj hne; dsimp only [Function.onFun]
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact epExtNbhd_disjoint_of_DE P hp_ex hq_ex hno (mem_inter.mp hi).1 (mem_inter.mp hj).2 hlt
    · exact (epExtNbhd_disjoint_of_DE P hp_ex hq_ex hno (mem_inter.mp hj).1 (mem_inter.mp hi).2 hgt).symm
  have hM_card : M.card = ∑ i ∈ H, (epExtNbhd R P (P.x i)).card := card_biUnion hM_pw
  have hABM_sub : A ∪ B ∪ M ⊆ O := union_subset (union_subset hA_sub hB_sub) hM_sub
  have hABM_card : (A ∪ B ∪ M).card = A.card + B.card + M.card := by
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hAM, hBM⟩), card_union_of_disjoint hAB]
  have hEach_ge : ∀ o : Option α, k - l ≤ (epExtNbhd R P o).card := epExtNbhd_card_ge hF hS P hq_ex
  have hM_ge : H.card * (k - l) ≤ M.card := by
    rw [hM_card]
    calc H.card * (k - l) = ∑ _i ∈ H, (k - l) := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ i ∈ H, (epExtNbhd R P (P.x i)).card := sum_le_sum fun i _ => hEach_ge (P.x i)
  have hH_le_M : H.card ≤ M.card := by
    calc H.card = H.card * 1 := (Nat.mul_one _).symm
      _ ≤ H.card * (k - l) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ M.card := hM_ge
  have hdeg_ord : ∀ o : Option α, o ≠ none → (univ.filter (R o)).card = k := by
    intro o ho; cases o with
    | none => exact (ho rfl).elim
    | some a => rw [filter_augRel_some]; exact hF a
  have hAD_eq : A.card + D.card = k := by
    rw [epPathD_card_eq, epExtNbhd_add_inter]; exact hdeg_ord _ hx0
  have hBE_eq : B.card + E.card = k := by
    rw [epPathE_card_eq, epExtNbhd_add_inter]; exact hdeg_ord _ hxl
  have hDE_union_le : (D ∪ E).card ≤ l + 1 := by
    calc (D ∪ E).card ≤ (univ : Finset (Fin (l + 1))).card := card_le_univ _
      _ = l + 1 := by rw [card_univ, Fintype.card_fin]
  have hDE_eq : (D ∪ E).card + H.card = D.card + E.card := card_union_add_card_inter D E
  have hABM_le_O : (A ∪ B ∪ M).card ≤ O.card := card_le_card hABM_sub
  have hDE_card : (D ∪ E).card = l + 1 := by omega
  have hDE_univ : D ∪ E = univ :=
    eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ, Fintype.card_fin]; exact hDE_card.ge)
  have hM_eq_H : M.card = H.card := by omega
  have hABM_eq_O : A ∪ B ∪ M = O := eq_of_subset_of_card_le hABM_sub (by omega)
  refine ⟨hDE_univ, hAD_eq, hBE_eq, ?_, hABM_eq_O.symm⟩
  intro i hiH
  have hge1 : 1 ≤ (epExtNbhd R P (P.x i)).card := by have := hEach_ge (P.x i); omega
  have hsum_eq : ∑ j ∈ H, (epExtNbhd R P (P.x j)).card = ∑ _j ∈ H, 1 := by
    rw [sum_const, smul_eq_mul, Nat.mul_one, ← hM_card, hM_eq_H]
  have hle1 : (epExtNbhd R P (P.x i)).card = 1 := by
    by_contra hne
    have hgt : 2 ≤ (epExtNbhd R P (P.x i)).card := by omega
    have hrest : ∑ j ∈ H.erase i, 1 ≤ ∑ j ∈ H.erase i, (epExtNbhd R P (P.x j)).card :=
      sum_le_sum fun j _ => by have := hEach_ge (P.x j); omega
    have hsplit1 := add_sum_erase H (fun j => (epExtNbhd R P (P.x j)).card) hiH
    have hsplit2 := add_sum_erase H (fun _ => (1 : ℕ)) hiH
    omega
  have hlk_eq : l = k - 1 := by have := hEach_ge (P.x i); omega
  refine ⟨hle1, hlk_eq, fun hord r => ?_⟩
  have h1 := epExtNbhd_add_inter P (P.x i)
  have hdeg_i := hdeg_ord (P.x i) hord
  change (epExtNbhd R P (P.x i)).card + ((univ.filter (R (P.x i))) ∩ univ.image P.y).card =
    (univ.filter (R (P.x i))).card at h1
  have hinter_ge : l ≤ ((univ.filter (R (P.x i))) ∩ univ.image P.y).card := by omega
  have hEqI : (univ.filter (R (P.x i))) ∩ univ.image P.y = univ.image P.y :=
    eq_of_subset_of_card_le inter_subset_right (by rw [hI_card]; exact hinter_ge)
  have hmem : P.y r ∈ (univ.filter (R (P.x i))) ∩ univ.image P.y := by
    rw [hEqI]; exact mem_image.mpr ⟨r, mem_univ _, rfl⟩
  exact (mem_filter.mp (mem_inter.mp hmem).1).2

/-- Every maximal good path uses all `k` rows (`l = k - 1`). -/
private lemma epMax_path_len {k l : ℕ}
    (hcardA : Fintype.card α = k - 1) (hcardB : Fintype.card β = 2 * k - 1)
    {F : α → Finset β} (hF : ∀ a : α, (F a).card = k)
    {S : Finset β} (hS : S.card = k - 1)
    (hno : ¬ HasBipCycle (augRel F S) k)
    (hlk : l ≤ k - 1)
    (P : EpPath (augRel F S) l) (hP : IsGoodPath S P)
    (hmax : ¬ ∃ Q : EpPath (augRel F S) (l + 1), IsGoodPath S Q) :
    l = k - 1 := by
  have hl3 : 3 ≤ l := isGoodPath_ge_three hP
  by_contra hne
  have hlt : l < k - 1 := by omega
  have hno_cyc := no_good_cycle_of_max hcardA hcardB hF hno hl3 hlk hmax
  obtain ⟨_, _, _, hH, hO_eq⟩ := epPath_counting hcardB hF hS (by omega) hlk P hP hno_cyc
  have hH_empty : epPathD (augRel F S) P ∩ epPathE (augRel F S) P = ∅ := by
    rw [eq_empty_iff_forall_notMem]; intro i hi; have := (hH i hi).2.1; omega
  rw [hH_empty, biUnion_empty, union_empty] at hO_eq
  have hcardO : Fintype.card (Option α) = k := by rw [Fintype.card_option, hcardA]; omega
  have hcard_lt : (univ.image P.x).card < (univ : Finset (Option α)).card := by
    rw [card_image_of_injective _ P.hx, card_univ, Fintype.card_fin, card_univ, hcardO]; omega
  obtain ⟨x_new, _, hx_new⟩ := exists_mem_notMem_of_card_lt_card hcard_lt
  have hx_ne : ∀ r : Fin (l + 1), P.x r ≠ x_new := fun r hr => hx_new (mem_image.mpr ⟨r, mem_univ _, hr⟩)
  obtain ⟨hx0, hxl, ⟨p, hp⟩, ⟨q, hq⟩⟩ := hP
  have hx_ord : x_new ≠ none := fun h => hx_ne p (hp.trans h.symm)
  have hext_pos : (epExtNbhd (augRel F S) P x_new).Nonempty := by
    rw [← card_pos]; have := epExtNbhd_card_ge hF hS P ⟨q, hq⟩ x_new; omega
  obtain ⟨w, hw⟩ := hext_pos
  have hRnew : augRel F S x_new w := (mem_filter.mp (mem_sdiff.mp hw).1).2
  have hw_notI : w ∉ univ.image P.y := (mem_sdiff.mp hw).2
  have hw_ne : ∀ r : Fin l, P.y r ≠ w := fun r hr => hw_notI (mem_image.mpr ⟨r, mem_univ _, hr⟩)
  have hwO : w ∈ univ \ univ.image P.y := mem_sdiff.mpr ⟨mem_univ _, hw_notI⟩
  rw [hO_eq] at hwO
  apply hmax
  rcases mem_union.mp hwO with hwA | hwB
  · have hR0 : augRel F S (P.x ⟨0, by omega⟩) w := (mem_filter.mp (mem_sdiff.mp hwA).1).2
    let Q : EpPath (augRel F S) (l + 1) := {
      x := fun r => if h0 : r.val = 0 then x_new else P.x ⟨r.val - 1, by omega⟩
      y := fun r => if h0 : r.val = 0 then w else P.y ⟨r.val - 1, by omega⟩
      hx := by
        intro a b hab; dsimp only at hab; split_ifs at hab with ha hb hb
        · exact Fin.ext (by omega)
        · exact (hx_ne _ hab.symm).elim
        · exact (hx_ne _ hab).elim
        · have h1 := congrArg Fin.val (P.hx hab); dsimp only at h1; exact Fin.ext (by omega)
      hy := by
        intro a b hab; dsimp only at hab; split_ifs at hab with ha hb hb
        · exact Fin.ext (by omega)
        · exact (hw_ne _ hab.symm).elim
        · exact (hw_ne _ hab).elim
        · have h1 := congrArg Fin.val (P.hy hab); dsimp only at h1; exact Fin.ext (by omega)
      hL := by
        intro r; dsimp only; by_cases hr : r.val = 0
        · rw [dite_eq_left hr, dite_eq_left hr]; exact hRnew
        · rw [dite_eq_right hr, dite_eq_right hr]; exact P.hL ⟨r.val - 1, by omega⟩
      hR := by
        intro r; dsimp only; rw [dite_eq_right (by omega : ¬ (r.val + 1 = 0))]
        by_cases hr : r.val = 0
        · rw [dite_eq_left hr]
          have h0 : (⟨r.val + 1 - 1, by omega⟩ : Fin (l + 1)) = ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [h0]; exact hR0
        · rw [dite_eq_right hr]
          have hidx : (⟨r.val + 1 - 1, by omega⟩ : Fin (l + 1)) =
              ⟨(⟨r.val - 1, by omega⟩ : Fin l).val + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [hidx]; exact P.hR ⟨r.val - 1, by omega⟩
    }
    refine ⟨Q, by dsimp only [Q]; rw [dite_eq_left rfl]; exact hx_ord,
      by dsimp only [Q]; rw [dite_eq_right (by omega)]; exact hxl,
      ⟨⟨p.val + 1, by omega⟩, by dsimp only [Q]; rw [dite_eq_right (by omega)]; exact hp⟩,
      ⟨⟨q.val + 1, by omega⟩, by dsimp only [Q]; rw [dite_eq_right (by omega)]; exact hq⟩⟩
  · have hRl : augRel F S (P.x ⟨l, by omega⟩) w := (mem_filter.mp (mem_sdiff.mp hwB).1).2
    let Q : EpPath (augRel F S) (l + 1) := {
      x := fun r => if hr : r.val ≤ l then P.x ⟨r.val, by omega⟩ else x_new
      y := fun r => if hr : r.val < l then P.y ⟨r.val, hr⟩ else w
      hx := by
        intro a b hab; dsimp only at hab; split_ifs at hab with ha hb hb
        · have h1 := congrArg Fin.val (P.hx hab); dsimp only at h1; exact Fin.ext h1
        · exact (hx_ne _ hab).elim
        · exact (hx_ne _ hab.symm).elim
        · exact Fin.ext (by omega)
      hy := by
        intro a b hab; dsimp only at hab; split_ifs at hab with ha hb hb
        · have h1 := congrArg Fin.val (P.hy hab); dsimp only at h1; exact Fin.ext h1
        · exact (hw_ne _ hab).elim
        · exact (hw_ne _ hab.symm).elim
        · exact Fin.ext (by omega)
      hL := by
        intro r; dsimp only; by_cases hr : r.val < l
        · rw [dite_eq_left (by omega : r.val ≤ l), dite_eq_left hr]; exact P.hL ⟨r.val, hr⟩
        · rw [dite_eq_left (by omega : r.val ≤ l), dite_eq_right hr]
          have hrl : (⟨r.val, by omega⟩ : Fin (l + 1)) = ⟨l, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [hrl]; exact hRl
      hR := by
        intro r; dsimp only; by_cases hr : r.val < l
        · rw [dite_eq_left (by omega : r.val + 1 ≤ l), dite_eq_left hr]; exact P.hR ⟨r.val, hr⟩
        · rw [dite_eq_right (by omega : ¬ (r.val + 1 ≤ l)), dite_eq_right hr]; exact hRnew
    }
    refine ⟨Q, by dsimp only [Q]; rw [dite_eq_left (Nat.zero_le _)]; exact hx0,
      by dsimp only [Q]; rw [dite_eq_right (by omega)]; exact hx_ord,
      ⟨⟨p.val, by omega⟩, by dsimp only [Q]; rw [dite_eq_left (by omega)]; exact hp⟩,
      ⟨⟨q.val, by omega⟩, by dsimp only [Q]; rw [dite_eq_left q.isLt]; exact hq⟩⟩

/-! ## Section 4: Clique Builders -/

omit [Fintype β] in
/-- **Clique Builder 1 (Core + Private Labels, with at most one row missing at most one core label):**
    Covers both Case 1 (ordinary common position) and the size-2 matching branch when no good path exists. -/
private lemma clique_of_core_and_priv_one_miss {k : ℕ} (hk : 4 ≤ k)
    (hcardA : Fintype.card α = k - 1) {F : α → Finset β}
    (I : Finset β) (hI : I.card = k - 1)
    (priv : α → β) (hpriv_inj : Function.Injective priv)
    (hpriv_notI : ∀ a, priv a ∉ I) (hpriv_mem : ∀ a, priv a ∈ F a)
    (a0 : α) (s_miss : β) (hs_miss : s_miss ∈ I)
    (hfull : ∀ a : α, a ≠ a0 → ∀ y ∈ I, y ∈ F a)
    (ha0 : ∀ y ∈ I, y ≠ s_miss → y ∈ F a0) :
    ∃ K : Finset β, K.card = k ∧ ∀ u ∈ K, ∀ v ∈ K, u ≠ v → EndAdj F u v := by
  have hI_er_card : (I.erase s_miss).card = k - 2 := by rw [card_erase_of_mem hs_miss, hI]; omega
  have hI_er_non : (I.erase s_miss).Nonempty := by rw [← card_pos]; omega
  obtain ⟨c0, hc0_er⟩ := hI_er_non
  have hc0_I : c0 ∈ I := mem_of_mem_erase hc0_er
  have hc0_ne : c0 ≠ s_miss := (mem_erase.mp hc0_er).1
  let K : Finset β := insert c0 (univ.image priv)
  have hc0_not_im : c0 ∉ univ.image priv := by
    intro h; obtain ⟨a, _, ha⟩ := mem_image.mp h; exact hpriv_notI a (ha.symm ▸ hc0_I)
  have hK_card : K.card = k := by
    rw [card_insert_of_notMem hc0_not_im, card_image_of_injective _ hpriv_inj, card_univ, hcardA]; omega
  -- Helper for `priv a1` to `c0`.
  have h_priv_c0 : ∀ a1 : α, EndAdj F (priv a1) c0 := by
    intro a1
    have hne_pc : priv a1 ≠ c0 := fun h => hpriv_notI a1 (h.symm ▸ hc0_I)
    by_cases ha10 : a1 = a0
    · subst ha10
      have hcard_er2 : ((I.erase s_miss).erase c0).card = k - 3 := by
        rw [card_erase_of_mem hc0_er, hI_er_card]; omega
      obtain ⟨y_good, hy_good⟩ := card_pos.mp (by omega : 0 < ((I.erase s_miss).erase c0).card)
      have hyg_ne_c0 : y_good ≠ c0 := (mem_erase.mp hy_good).1
      have hyg_er : y_good ∈ I.erase s_miss := mem_of_mem_erase hy_good
      have hyg_I : y_good ∈ I := mem_of_mem_erase hyg_er
      have hyg_ne_miss : y_good ≠ s_miss := (mem_erase.mp hyg_er).1
      obtain ⟨xs, hxs_inj, _, hxs0⟩ := finset_enum_head (univ : Finset α) (by rw [card_univ, hcardA])
        (by omega) a1 (mem_univ _)
      obtain ⟨g, hg_inj, hg_mem, hg0, hgl⟩ := finset_enum_ends I hI (by omega) y_good c0 hyg_I hc0_I hyg_ne_c0
      let ys : Fin k → β := fun r => if h0 : r.val = 0 then priv a1 else g ⟨r.val - 1, by omega⟩
      refine endAdj_of_fin (by omega) hcardA hne_pc xs ys hxs_inj ?_ ?_ ?_ ?_
      · intro r1 r2 hEq; dsimp only [ys] at hEq; split_ifs at hEq with h1 h2 h2
        · exact Fin.ext (by omega)
        · exact (hpriv_notI a1 (hEq.symm ▸ hg_mem _)).elim
        · exact (hpriv_notI a1 (hEq ▸ hg_mem _)).elim
        · have h := congrArg Fin.val (hg_inj hEq); dsimp only at h; exact Fin.ext (by omega)
      · dsimp only [ys]; rw [dite_eq_left rfl]
      · dsimp only [ys]; rw [dite_eq_right (by omega)]; convert hgl using 2
      · intro r; dsimp only [ys]
        by_cases hr0 : r.val = 0
        · rw [dite_eq_left hr0, dite_eq_right (by omega : ¬ (r.val + 1 = 0))]
          have hxr : xs r = a1 := by convert hxs0 using 2; exact Fin.ext hr0
          have hg1 : g ⟨r.val + 1 - 1, by omega⟩ = y_good := by
            convert hg0 using 2; exact Fin.ext (by dsimp only; omega)
          rw [hxr, hg1]
          exact ⟨hpriv_mem a1, ha0 y_good hyg_I hyg_ne_miss⟩
        · rw [dite_eq_right hr0, dite_eq_right (by omega : ¬ (r.val + 1 = 0))]
          have hxr_ne : xs r ≠ a1 := fun h => hr0 (congrArg Fin.val (hxs_inj (h.trans hxs0.symm)))
          exact ⟨hfull _ hxr_ne _ (hg_mem _), hfull _ hxr_ne _ (hg_mem _)⟩
    · obtain ⟨xs, hxs_inj, _, hxs0, hxsl⟩ := finset_enum_ends (univ : Finset α) (by rw [card_univ, hcardA])
        (by omega) a1 a0 (mem_univ _) (mem_univ _) ha10
      obtain ⟨g, hg_inj, hg_mem, hg0, hgl⟩ := finset_enum_ends I hI (by omega) s_miss c0 hs_miss hc0_I hc0_ne.symm
      let ys : Fin k → β := fun r => if h0 : r.val = 0 then priv a1 else g ⟨r.val - 1, by omega⟩
      refine endAdj_of_fin (by omega) hcardA hne_pc xs ys hxs_inj ?_ ?_ ?_ ?_
      · intro r1 r2 hEq; dsimp only [ys] at hEq; split_ifs at hEq with h1 h2 h2
        · exact Fin.ext (by omega)
        · exact (hpriv_notI a1 (hEq.symm ▸ hg_mem _)).elim
        · exact (hpriv_notI a1 (hEq ▸ hg_mem _)).elim
        · have h := congrArg Fin.val (hg_inj hEq); dsimp only at h; exact Fin.ext (by omega)
      · dsimp only [ys]; rw [dite_eq_left rfl]
      · dsimp only [ys]; rw [dite_eq_right (by omega)]; convert hgl using 2
      · intro r; dsimp only [ys]
        by_cases hr0 : r.val = 0
        · rw [dite_eq_left hr0, dite_eq_right (by omega : ¬ (r.val + 1 = 0))]
          have hxr : xs r = a1 := by convert hxs0 using 2; exact Fin.ext hr0
          rw [hxr]; exact ⟨hpriv_mem a1, hfull a1 ha10 _ (hg_mem _)⟩
        · rw [dite_eq_right hr0, dite_eq_right (by omega : ¬ (r.val + 1 = 0))]
          by_cases hrl : r.val = k - 2
          · have hxr : xs r = a0 := by convert hxsl using 2; exact Fin.ext (by dsimp only; omega)
            rw [hxr]
            have hne1 : g ⟨r.val - 1, by omega⟩ ≠ s_miss := fun h => by
              have h1 := congrArg Fin.val (hg_inj (h.trans hg0.symm)); dsimp only at h1; omega
            have hne2 : g ⟨r.val + 1 - 1, by omega⟩ ≠ s_miss := fun h => by
              have h1 := congrArg Fin.val (hg_inj (h.trans hg0.symm)); dsimp only at h1; omega
            exact ⟨ha0 _ (hg_mem _) hne1, ha0 _ (hg_mem _) hne2⟩
          · have hxr_ne : xs r ≠ a0 := fun h => by
              have h1 := congrArg Fin.val (hxs_inj (h.trans hxsl.symm)); dsimp only at h1; omega
            exact ⟨hfull _ hxr_ne _ (hg_mem _), hfull _ hxr_ne _ (hg_mem _)⟩
  refine ⟨K, hK_card, fun u hu v hv huv => ?_⟩
  rcases mem_insert.mp hu with rfl | huP <;> rcases mem_insert.mp hv with rfl | hvP
  · exact (huv rfl).elim
  · obtain ⟨a2, _, rfl⟩ := mem_image.mp hvP
    exact endAdj_symm (h_priv_c0 a2)
  · obtain ⟨a1, _, rfl⟩ := mem_image.mp huP
    exact h_priv_c0 a1
  · obtain ⟨a1, _, rfl⟩ := mem_image.mp huP
    obtain ⟨a2, _, rfl⟩ := mem_image.mp hvP
    have ha12 : a1 ≠ a2 := fun h => huv (congrArg priv h)
    obtain ⟨xs, hxs_inj, _, hxs0, hxsl⟩ := finset_enum_ends (univ : Finset α) (by rw [card_univ, hcardA])
      (by omega) a1 a2 (mem_univ _) (mem_univ _) ha12
    obtain ⟨g, hg_inj, hg_mem⟩ := finset_enum (I.erase s_miss) hI_er_card
    let ys : Fin k → β := fun r =>
      if h0 : r.val = 0 then priv a1
      else if hl : r.val = k - 1 then priv a2
      else g ⟨r.val - 1, by omega⟩
    have hmem_all : ∀ (a : α) (j : Fin (k - 2)), g j ∈ F a := by
      intro a j
      have hj := hg_mem j
      by_cases ha : a = a0
      · subst ha; exact ha0 _ (mem_of_mem_erase hj) (mem_erase.mp hj).1
      · exact hfull a ha _ (mem_of_mem_erase hj)
    refine endAdj_of_fin (by omega) hcardA huv xs ys hxs_inj ?_ ?_ ?_ ?_
    · intro r1 r2 hEq; dsimp only [ys] at hEq
      split_ifs at hEq with c1 c2 c3 c4 c5 c6
      · exact Fin.ext (by omega)
      · exact (huv hEq).elim
      · exact (hpriv_notI a1 (hEq.symm ▸ mem_of_mem_erase (hg_mem _))).elim
      · exact (huv hEq.symm).elim
      · exact Fin.ext (by omega)
      · exact (hpriv_notI a2 (hEq.symm ▸ mem_of_mem_erase (hg_mem _))).elim
      · exact (hpriv_notI a1 (hEq ▸ mem_of_mem_erase (hg_mem _))).elim
      · exact (hpriv_notI a2 (hEq ▸ mem_of_mem_erase (hg_mem _))).elim
      · have h := congrArg Fin.val (hg_inj hEq); dsimp only at h; exact Fin.ext (by omega)
    · dsimp only [ys]; rw [dite_eq_left rfl]
    · dsimp only [ys]; rw [dite_eq_right (by omega), dite_eq_left rfl]
    · intro r; dsimp only [ys]
      constructor
      · by_cases hr0 : r.val = 0
        · rw [dite_eq_left hr0]
          have hxr : xs r = a1 := by convert hxs0 using 2; exact Fin.ext hr0
          rw [hxr]; exact hpriv_mem a1
        · rw [dite_eq_right hr0, dite_eq_right (by omega : ¬ (r.val = k - 1))]
          exact hmem_all _ _
      · rw [dite_eq_right (by omega : ¬ (r.val + 1 = 0))]
        by_cases hrl : r.val + 1 = k - 1
        · rw [dite_eq_left hrl]
          have hxr : xs r = a2 := by convert hxsl using 2; exact Fin.ext (by dsimp only; omega)
          rw [hxr]; exact hpriv_mem a2
        · rw [dite_eq_right hrl]; exact hmem_all _ _

omit [Fintype β] in
/-- **Clique Builder 2 (Two Row Types Sharing Two Common Labels, `ALLK_HOSTS_COMPLETE.md` §2 Case 2):**
    `X1` occurs at least twice, `X2` at least once, `E1, E2` are disjoint `(k - 2)`-sets, and
    `z1 ≠ z2` are two shared labels. -/
private lemma clique_of_two_types_two_common {k : ℕ} (hk : 4 ≤ k)
    (hcardA : Fintype.card α = k - 1) {F : α → Finset β}
    (X1 X2 : Finset α) (E1 E2 : Finset β) (z1 z2 : β)
    (hX_disj : Disjoint X1 X2) (hX_un : X1 ∪ X2 = univ)
    (hX1_ge : 2 ≤ X1.card) (hX2_ge : 1 ≤ X2.card)
    (hE1 : E1.card = k - 2) (hE2 : E2.card = k - 2) (hE_disj : Disjoint E1 E2)
    (hz12 : z1 ≠ z2) (hz1E1 : z1 ∉ E1) (hz1E2 : z1 ∉ E2) (hz2E1 : z2 ∉ E1) (hz2E2 : z2 ∉ E2)
    (hF1 : ∀ a ∈ X1, ∀ y, y ∈ F a ↔ y ∈ E1 ∨ y = z1 ∨ y = z2)
    (hF2 : ∀ a ∈ X2, ∀ y, y ∈ F a ↔ y ∈ E2 ∨ y = z1 ∨ y = z2) :
    ∃ K : Finset β, K.card = k ∧ ∀ u ∈ K, ∀ v ∈ K, u ≠ v → EndAdj F u v := by
  set r1 := X1.card
  set r2 := X2.card
  have hr_sum : r1 + r2 = k - 1 := by
    rw [← card_union_of_disjoint hX_disj, hX_un, card_univ, hcardA]
  obtain ⟨fX1, hfX1_inj, hfX1_mem⟩ := finset_enum X1 rfl
  obtain ⟨fX2, hfX2_inj, hfX2_mem⟩ := finset_enum X2 rfl
  have hX_ne : ∀ i j, fX1 i ≠ fX2 j := fun i j h =>
    Finset.disjoint_left.mp hX_disj (hfX1_mem i) (h ▸ hfX2_mem j)
  obtain ⟨e2s, he2s⟩ := card_pos.mp (by omega : 0 < E2.card)
  let K : Finset β := insert z1 (insert e2s E1)
  have he2s_notE1 : e2s ∉ E1 := Finset.disjoint_right.mp hE_disj he2s
  have hz1_not : z1 ∉ insert e2s E1 := fun h => by
    rcases mem_insert.mp h with rfl | h1
    · exact hz1E2 he2s
    · exact hz1E1 h1
  have hK_card : K.card = k := by
    rw [card_insert_of_notMem hz1_not, card_insert_of_notMem he2s_notE1, hE1]; omega
  -- Common `X1`-then-`X2` row ordering `xs12`.
  let xs12 : Fin (k - 1) → α := fun idx =>
    if h : idx.val < r1 then fX1 ⟨idx.val, h⟩ else fX2 ⟨idx.val - r1, by omega⟩
  have hxs12_inj : Function.Injective xs12 := by
    intro a b hab; dsimp only [xs12] at hab; split_ifs at hab with ha hb hb
    · have h1 := congrArg Fin.val (hfX1_inj hab); dsimp only at h1; exact Fin.ext h1
    · exact (hX_ne _ _ hab).elim
    · exact (hX_ne _ _ hab.symm).elim
    · have h := congrArg Fin.val (hfX2_inj hab); dsimp only at h; exact Fin.ext (by omega)
  refine ⟨K, hK_card, fun u hu v hv huv => ?_⟩
  -- Subcase helpers:
  have h_E1_e2s : ∀ a ∈ E1, EndAdj F a e2s := by
    intro a ha
    have hne : a ≠ e2s := fun h => he2s_notE1 (h ▸ ha)
    obtain ⟨g1, hg1_inj, hg1_mem, hg1_0⟩ := finset_enum_head E1 hE1 (by omega) a ha
    obtain ⟨g2, hg2_inj, hg2_mem, hg2_0⟩ := finset_enum_head E2 hE2 (by omega) e2s he2s
    let ys : Fin k → β := fun idx =>
      if h1 : idx.val < r1 then g1 ⟨idx.val, by omega⟩
      else if h2 : idx.val = r1 then z1
      else g2 ⟨k - 1 - idx.val, by omega⟩
    refine endAdj_of_fin (by omega) hcardA hne xs12 ys hxs12_inj ?_ ?_ ?_ ?_
    · intro i j hEq; dsimp only [ys] at hEq
      split_ifs at hEq with c1 c2 c3 c4 c5 c6
      · have h1 := congrArg Fin.val (hg1_inj hEq); dsimp only at h1; exact Fin.ext h1
      · exact (hz1E1 (hEq ▸ hg1_mem _)).elim
      · exact (Finset.disjoint_left.mp hE_disj (hg1_mem _) (hEq ▸ hg2_mem _)).elim
      · exact (hz1E1 (hEq.symm ▸ hg1_mem _)).elim
      · exact Fin.ext (by omega)
      · exact (hz1E2 (hEq ▸ hg2_mem _)).elim
      · exact (Finset.disjoint_left.mp hE_disj (hg1_mem _) (hEq.symm ▸ hg2_mem _)).elim
      · exact (hz1E2 (hEq.symm ▸ hg2_mem _)).elim
      · have h := congrArg Fin.val (hg2_inj hEq); dsimp only at h; exact Fin.ext (by omega)
    · dsimp only [ys]; rw [dite_eq_left (by omega)]; exact hg1_0
    · dsimp only [ys]; rw [dite_eq_right (by omega), dite_eq_right (by omega)]
      convert hg2_0 using 2; exact Fin.ext (by dsimp only; omega)
    · intro idx; dsimp only [xs12, ys]
      by_cases h1 : idx.val < r1
      · rw [dite_eq_left h1, dite_eq_left h1]
        refine ⟨(hF1 _ (hfX1_mem _) _).mpr (Or.inl (hg1_mem _)), ?_⟩
        by_cases h1n : idx.val + 1 < r1
        · rw [dite_eq_left h1n]; exact (hF1 _ (hfX1_mem _) _).mpr (Or.inl (hg1_mem _))
        · rw [dite_eq_right h1n, dite_eq_left (by omega)]; exact (hF1 _ (hfX1_mem _) _).mpr (Or.inr (Or.inl rfl))
      · rw [dite_eq_right h1, dite_eq_right h1, dite_eq_right (by omega : ¬ (idx.val + 1 < r1)),
            dite_eq_right (by omega : ¬ (idx.val + 1 = r1))]
        refine ⟨?_, (hF2 _ (hfX2_mem _) _).mpr (Or.inl (hg2_mem _))⟩
        by_cases h2 : idx.val = r1
        · rw [dite_eq_left h2]; exact (hF2 _ (hfX2_mem _) _).mpr (Or.inr (Or.inl rfl))
        · rw [dite_eq_right h2]; exact (hF2 _ (hfX2_mem _) _).mpr (Or.inl (hg2_mem _))
  have h_E1_z1 : ∀ a ∈ E1, EndAdj F a z1 := by
    intro a ha
    have hne : a ≠ z1 := fun h => hz1E1 (h ▸ ha)
    obtain ⟨g1, hg1_inj, hg1_mem, hg1_0⟩ := finset_enum_head E1 hE1 (by omega) a ha
    obtain ⟨g2, hg2_inj, hg2_mem⟩ := finset_enum E2 hE2
    let ys : Fin k → β := fun idx =>
      if h1 : idx.val < r1 then g1 ⟨idx.val, by omega⟩
      else if h2 : idx.val = r1 then z2
      else if h3 : idx.val < k - 1 then g2 ⟨idx.val - r1 - 1, by omega⟩
      else z1
    refine endAdj_of_fin (by omega) hcardA hne xs12 ys hxs12_inj ?_ ?_ ?_ ?_
    · intro i j hEq; dsimp only [ys] at hEq
      split_ifs at hEq with c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12
      · have h1 := congrArg Fin.val (hg1_inj hEq); dsimp only at h1; exact Fin.ext h1
      · exact (hz2E1 (hEq ▸ hg1_mem _)).elim
      · exact (Finset.disjoint_left.mp hE_disj (hg1_mem _) (hEq ▸ hg2_mem _)).elim
      · exact (hz1E1 (hEq ▸ hg1_mem _)).elim
      · exact (hz2E1 (hEq.symm ▸ hg1_mem _)).elim
      · exact Fin.ext (by omega)
      · exact (hz2E2 (hEq ▸ hg2_mem _)).elim
      · exact (hz12 hEq.symm).elim
      · exact (Finset.disjoint_left.mp hE_disj (hg1_mem _) (hEq.symm ▸ hg2_mem _)).elim
      · exact (hz2E2 (hEq.symm ▸ hg2_mem _)).elim
      · have h := congrArg Fin.val (hg2_inj hEq); dsimp only at h; exact Fin.ext (by omega)
      · exact (hz1E2 (hEq ▸ hg2_mem _)).elim
      · exact (hz1E1 (hEq.symm ▸ hg1_mem _)).elim
      · exact (hz12 hEq).elim
      · exact (hz1E2 (hEq.symm ▸ hg2_mem _)).elim
      · exact Fin.ext (by omega)
    · dsimp only [ys]; rw [dite_eq_left (by omega)]; exact hg1_0
    · dsimp only [ys]; rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega)]
    · intro idx; dsimp only [xs12, ys]
      by_cases h1 : idx.val < r1
      · rw [dite_eq_left h1, dite_eq_left h1]
        refine ⟨(hF1 _ (hfX1_mem _) _).mpr (Or.inl (hg1_mem _)), ?_⟩
        by_cases h1n : idx.val + 1 < r1
        · rw [dite_eq_left h1n]; exact (hF1 _ (hfX1_mem _) _).mpr (Or.inl (hg1_mem _))
        · rw [dite_eq_right h1n, dite_eq_left (by omega)]; exact (hF1 _ (hfX1_mem _) _).mpr (Or.inr (Or.inr rfl))
      · rw [dite_eq_right h1, dite_eq_right h1, dite_eq_right (by omega : ¬ (idx.val + 1 < r1)),
            dite_eq_right (by omega : ¬ (idx.val + 1 = r1))]
        constructor
        · by_cases h2 : idx.val = r1
          · rw [dite_eq_left h2]; exact (hF2 _ (hfX2_mem _) _).mpr (Or.inr (Or.inr rfl))
          · rw [dite_eq_right h2, dite_eq_left (by omega)]; exact (hF2 _ (hfX2_mem _) _).mpr (Or.inl (hg2_mem _))
        · by_cases h3 : idx.val + 1 < k - 1
          · rw [dite_eq_left h3]; exact (hF2 _ (hfX2_mem _) _).mpr (Or.inl (hg2_mem _))
          · rw [dite_eq_right h3]; exact (hF2 _ (hfX2_mem _) _).mpr (Or.inr (Or.inl rfl))
  have h_e2s_z1 : EndAdj F e2s z1 := by
    have hne : e2s ≠ z1 := fun h => hz1E2 (h ▸ he2s)
    let xs21 : Fin (k - 1) → α := fun idx =>
      if h : idx.val < r2 then fX2 ⟨idx.val, h⟩ else fX1 ⟨idx.val - r2, by omega⟩
    have hxs21_inj : Function.Injective xs21 := by
      intro a b hab; dsimp only [xs21] at hab; split_ifs at hab with ha hb hb
      · have h1 := congrArg Fin.val (hfX2_inj hab); dsimp only at h1; exact Fin.ext h1
      · exact (hX_ne _ _ hab.symm).elim
      · exact (hX_ne _ _ hab).elim
      · have h := congrArg Fin.val (hfX1_inj hab); dsimp only at h; exact Fin.ext (by omega)
    obtain ⟨g2, hg2_inj, hg2_mem, hg2_0⟩ := finset_enum_head E2 hE2 (by omega) e2s he2s
    obtain ⟨g1, hg1_inj, hg1_mem⟩ := finset_enum E1 hE1
    let ys : Fin k → β := fun idx =>
      if h1 : idx.val < r2 then g2 ⟨idx.val, by omega⟩
      else if h2 : idx.val = r2 then z2
      else if h3 : idx.val < k - 1 then g1 ⟨idx.val - r2 - 1, by omega⟩
      else z1
    refine endAdj_of_fin (by omega) hcardA hne xs21 ys hxs21_inj ?_ ?_ ?_ ?_
    · intro i j hEq; dsimp only [ys] at hEq
      split_ifs at hEq with c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12
      · have h1 := congrArg Fin.val (hg2_inj hEq); dsimp only at h1; exact Fin.ext h1
      · exact (hz2E2 (hEq ▸ hg2_mem _)).elim
      · exact (Finset.disjoint_left.mp hE_disj (hEq ▸ hg1_mem _) (hg2_mem _)).elim
      · exact (hz1E2 (hEq ▸ hg2_mem _)).elim
      · exact (hz2E2 (hEq.symm ▸ hg2_mem _)).elim
      · exact Fin.ext (by omega)
      · exact (hz2E1 (hEq ▸ hg1_mem _)).elim
      · exact (hz12 hEq.symm).elim
      · exact (Finset.disjoint_left.mp hE_disj (hg1_mem _) (hEq ▸ hg2_mem _)).elim
      · exact (hz2E1 (hEq.symm ▸ hg1_mem _)).elim
      · have h := congrArg Fin.val (hg1_inj hEq); dsimp only at h; exact Fin.ext (by omega)
      · exact (hz1E1 (hEq ▸ hg1_mem _)).elim
      · exact (hz1E2 (hEq.symm ▸ hg2_mem _)).elim
      · exact (hz12 hEq).elim
      · exact (hz1E1 (hEq.symm ▸ hg1_mem _)).elim
      · exact Fin.ext (by omega)
    · dsimp only [ys]; rw [dite_eq_left (by omega)]; exact hg2_0
    · dsimp only [ys]; rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega)]
    · intro idx; dsimp only [xs21, ys]
      by_cases h1 : idx.val < r2
      · rw [dite_eq_left h1, dite_eq_left h1]
        refine ⟨(hF2 _ (hfX2_mem _) _).mpr (Or.inl (hg2_mem _)), ?_⟩
        by_cases h1n : idx.val + 1 < r2
        · rw [dite_eq_left h1n]; exact (hF2 _ (hfX2_mem _) _).mpr (Or.inl (hg2_mem _))
        · rw [dite_eq_right h1n, dite_eq_left (by omega)]; exact (hF2 _ (hfX2_mem _) _).mpr (Or.inr (Or.inr rfl))
      · rw [dite_eq_right h1, dite_eq_right h1, dite_eq_right (by omega : ¬ (idx.val + 1 < r2)),
            dite_eq_right (by omega : ¬ (idx.val + 1 = r2))]
        constructor
        · by_cases h2 : idx.val = r2
          · rw [dite_eq_left h2]; exact (hF1 _ (hfX1_mem _) _).mpr (Or.inr (Or.inr rfl))
          · rw [dite_eq_right h2, dite_eq_left (by omega)]; exact (hF1 _ (hfX1_mem _) _).mpr (Or.inl (hg1_mem _))
        · by_cases h3 : idx.val + 1 < k - 1
          · rw [dite_eq_left h3]; exact (hF1 _ (hfX1_mem _) _).mpr (Or.inl (hg1_mem _))
          · rw [dite_eq_right h3]; exact (hF1 _ (hfX1_mem _) _).mpr (Or.inr (Or.inl rfl))
  -- Dispatch all pairs in `K = {z1, e2s} ∪ E1`.
  rcases mem_insert.mp hu with rfl | hu1
  · rcases mem_insert.mp hv with rfl | hv1
    · exact (huv rfl).elim
    · rcases mem_insert.mp hv1 with rfl | hvE1
      · exact endAdj_symm h_e2s_z1
      · exact endAdj_symm (h_E1_z1 _ hvE1)
  · rcases mem_insert.mp hu1 with rfl | huE1
    · rcases mem_insert.mp hv with rfl | hv1
      · exact h_e2s_z1
      · rcases mem_insert.mp hv1 with rfl | hvE1
        · exact (huv rfl).elim
        · exact endAdj_symm (h_E1_e2s _ hvE1)
    · rcases mem_insert.mp hv with rfl | hv1
      · exact h_E1_z1 _ huE1
      · rcases mem_insert.mp hv1 with rfl | hvE1
        · exact h_E1_e2s _ huE1
        · -- Both `u, v ∈ E1`, `u ≠ v`: split `X1` as `fX1 0`, then `X2`, then `fX1 1 .. fX1 (r1 - 1)`.
          let xs : Fin (k - 1) → α := fun idx =>
            if h0 : idx.val = 0 then fX1 ⟨0, by omega⟩
            else if h2 : idx.val ≤ r2 then fX2 ⟨idx.val - 1, by omega⟩
            else fX1 ⟨idx.val - r2, by omega⟩
          have hxs_inj : Function.Injective xs := by
            intro a b hab; dsimp only [xs] at hab
            split_ifs at hab with c1 c2 c3 c4 c5 c6
            · exact Fin.ext (by omega)
            · exact (hX_ne _ _ hab).elim
            · have h := congrArg Fin.val (hfX1_inj hab); dsimp only at h; omega
            · exact (hX_ne _ _ hab.symm).elim
            · have h := congrArg Fin.val (hfX2_inj hab); dsimp only at h; exact Fin.ext (by omega)
            · exact (hX_ne _ _ hab.symm).elim
            · have h := congrArg Fin.val (hfX1_inj hab); dsimp only at h; omega
            · exact (hX_ne _ _ hab).elim
            · have h := congrArg Fin.val (hfX1_inj hab); dsimp only at h; exact Fin.ext (by omega)
          have hE1_er : (E1.erase u).card = k - 3 := by rw [card_erase_of_mem huE1, hE1]; omega
          obtain ⟨g1, hg1_inj, hg1_mem, hg1_0⟩ := finset_enum_head (E1.erase u) hE1_er (by omega) v
            (mem_erase.mpr ⟨huv.symm, hvE1⟩)
          obtain ⟨g2, hg2_inj, hg2_mem⟩ := finset_enum E2 hE2
          let ys : Fin k → β := fun idx =>
            if h0 : idx.val = 0 then u
            else if h1 : idx.val = 1 then z1
            else if h2 : idx.val ≤ r2 then g2 ⟨idx.val - 2, by omega⟩
            else if h3 : idx.val = r2 + 1 then z2
            else g1 ⟨k - 1 - idx.val, by omega⟩
          refine endAdj_of_fin (by omega) hcardA huv xs ys hxs_inj ?_ ?_ ?_ ?_
          · intro a b hEq; dsimp only [ys] at hEq
            split_ifs at hEq
            · exact Fin.ext (by omega)
            · exact (hz1E1 (hEq ▸ huE1)).elim
            · exact (Finset.disjoint_left.mp hE_disj huE1 (hEq ▸ hg2_mem _)).elim
            · exact (hz2E1 (hEq ▸ huE1)).elim
            · exact ((mem_erase.mp (hg1_mem _)).1 hEq.symm).elim
            · exact (hz1E1 (hEq.symm ▸ huE1)).elim
            · exact Fin.ext (by omega)
            · exact (hz1E2 (hEq ▸ hg2_mem _)).elim
            · exact (hz12 hEq).elim
            · exact (hz1E1 (hEq ▸ mem_of_mem_erase (hg1_mem _))).elim
            · exact (Finset.disjoint_left.mp hE_disj huE1 (hEq.symm ▸ hg2_mem _)).elim
            · exact (hz1E2 (hEq.symm ▸ hg2_mem _)).elim
            · have h := congrArg Fin.val (hg2_inj hEq); dsimp only at h; exact Fin.ext (by omega)
            · exact (hz2E2 (hEq ▸ hg2_mem _)).elim
            · exact (Finset.disjoint_left.mp hE_disj (mem_of_mem_erase (hg1_mem _)) (hEq ▸ hg2_mem _)).elim
            · exact (hz2E1 (hEq.symm ▸ huE1)).elim
            · exact (hz12 hEq.symm).elim
            · exact (hz2E2 (hEq.symm ▸ hg2_mem _)).elim
            · exact Fin.ext (by omega)
            · exact (hz2E1 (hEq ▸ mem_of_mem_erase (hg1_mem _))).elim
            · exact ((mem_erase.mp (hg1_mem _)).1 hEq).elim
            · exact (hz1E1 (hEq.symm ▸ mem_of_mem_erase (hg1_mem _))).elim
            · exact (Finset.disjoint_left.mp hE_disj (mem_of_mem_erase (hg1_mem _)) (hEq.symm ▸ hg2_mem _)).elim
            · exact (hz2E1 (hEq.symm ▸ mem_of_mem_erase (hg1_mem _))).elim
            · have h := congrArg Fin.val (hg1_inj hEq); dsimp only at h; exact Fin.ext (by omega)
          · dsimp only [ys]; rw [dite_eq_left rfl]
          · dsimp only [ys]
            rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega)]
            convert hg1_0 using 2; exact Fin.ext (by dsimp only; omega)
          · intro idx; dsimp only [xs, ys]
            by_cases h0 : idx.val = 0
            · rw [dite_eq_left h0, dite_eq_left h0, dite_eq_right (by omega : ¬ (idx.val + 1 = 0)),
                  dite_eq_left (by omega : idx.val + 1 = 1)]
              exact ⟨(hF1 _ (hfX1_mem _) _).mpr (Or.inl huE1),
                (hF1 _ (hfX1_mem _) _).mpr (Or.inr (Or.inl rfl))⟩
            · by_cases h2 : idx.val ≤ r2
              · rw [dite_eq_right h0, dite_eq_left h2, dite_eq_right h0, dite_eq_right (by omega : ¬ (idx.val + 1 = 0)),
                    dite_eq_right (by omega : ¬ (idx.val + 1 = 1))]
                constructor
                · by_cases h1 : idx.val = 1
                  · rw [dite_eq_left h1]; exact (hF2 _ (hfX2_mem _) _).mpr (Or.inr (Or.inl rfl))
                  · rw [dite_eq_right h1, dite_eq_left h2]; exact (hF2 _ (hfX2_mem _) _).mpr (Or.inl (hg2_mem _))
                · by_cases h2n : idx.val + 1 ≤ r2
                  · rw [dite_eq_left h2n]; exact (hF2 _ (hfX2_mem _) _).mpr (Or.inl (hg2_mem _))
                  · rw [dite_eq_right h2n, dite_eq_left (by omega)]; exact (hF2 _ (hfX2_mem _) _).mpr (Or.inr (Or.inr rfl))
              · rw [dite_eq_right h0, dite_eq_right h2, dite_eq_right h0, dite_eq_right (by omega : ¬ (idx.val = 1)), dite_eq_right h2,
                    dite_eq_right (by omega : ¬ (idx.val + 1 = 0)), dite_eq_right (by omega : ¬ (idx.val + 1 = 1)),
                    dite_eq_right (by omega : ¬ (idx.val + 1 ≤ r2)), dite_eq_right (by omega : ¬ (idx.val + 1 = r2 + 1))]
                refine ⟨?_, (hF1 _ (hfX1_mem _) _).mpr (Or.inl (mem_of_mem_erase (hg1_mem _)))⟩
                by_cases h3 : idx.val = r2 + 1
                · rw [dite_eq_left h3]; exact (hF1 _ (hfX1_mem _) _).mpr (Or.inr (Or.inr rfl))
                · rw [dite_eq_right h3]; exact (hF1 _ (hfX1_mem _) _).mpr (Or.inl (mem_of_mem_erase (hg1_mem _)))

omit [Fintype β] in
/-- **Clique Builder 3 (Single-Row Case with `|F a0 ∩ H| ≥ 2`, `ALLK_HOSTS_COMPLETE.md` §2):**
    All rows `a ≠ a0` equal a `k`-set `H`, and `|F a0 ∩ H| ≥ 2`. -/
private lemma clique_of_single_row_ge2 {k : ℕ} (hk : 4 ≤ k)
    (hcardA : Fintype.card α = k - 1) {F : α → Finset β} (hF : ∀ a : α, (F a).card = k)
    (H : Finset β) (hH : H.card = k) (a0 : α)
    (hrest : ∀ a : α, a ≠ a0 → F a = H) (hge2 : 2 ≤ (F a0 ∩ H).card) :
    ∃ K : Finset β, K.card = k ∧ ∀ u ∈ K, ∀ v ∈ K, u ≠ v → EndAdj F u v := by
  by_cases hfull : F a0 = H
  · refine ⟨H, hH, fun u hu v hv huv => ?_⟩
    obtain ⟨xs, hxs_inj, _⟩ := finset_enum (univ : Finset α) (by rw [card_univ, hcardA])
    obtain ⟨ys, hys_inj, hys_mem, hy0, hyl⟩ := finset_enum_ends H hH (by omega) u v hu hv huv
    refine endAdj_of_fin (by omega) hcardA huv xs ys hxs_inj hys_inj hy0 hyl fun r => ?_
    have hFr : F (xs r) = H := by
      by_cases h : xs r = a0
      · exact h ▸ hfull
      · exact hrest _ h
    rw [hFr]; exact ⟨hys_mem _, hys_mem _⟩
  · -- `2 ≤ |F a0 ∩ H| < k`, so `F a0 \ H` is nonempty.
    have hlt : (F a0 ∩ H).card < k := by
      by_contra hge
      have hEq : F a0 ∩ H = H := eq_of_subset_of_card_le inter_subset_right (by omega)
      have hsub : H ⊆ F a0 := hEq ▸ inter_subset_left
      exact hfull (eq_of_subset_of_card_le hsub (by rw [hH, hF a0])).symm
    have hsdiff_pos : 0 < (F a0 \ H).card := by
      have h1 := card_inter_add_card_sdiff (F a0) H
      rw [hF a0] at h1; omega
    obtain ⟨s_add, hs_add⟩ := card_pos.mp hsdiff_pos
    have hs_in : s_add ∈ F a0 := (mem_sdiff.mp hs_add).1
    have hs_notH : s_add ∉ H := (mem_sdiff.mp hs_add).2
    obtain ⟨h_rem, hh_rem⟩ := card_pos.mp (by omega : 0 < (F a0 ∩ H).card)
    have hrem_in : h_rem ∈ F a0 := (mem_inter.mp hh_rem).1
    have hrem_H : h_rem ∈ H := (mem_inter.mp hh_rem).2
    obtain ⟨j1, hj1⟩ := card_pos.mp (by
      rw [card_erase_of_mem hh_rem]; omega : 0 < ((F a0 ∩ H).erase h_rem).card)
    have hj1_ne_rem : j1 ≠ h_rem := (mem_erase.mp hj1).1
    have hj1_in : j1 ∈ F a0 := (mem_inter.mp (mem_of_mem_erase hj1)).1
    have hj1_H : j1 ∈ H := (mem_inter.mp (mem_of_mem_erase hj1)).2
    let K : Finset β := insert s_add (H.erase h_rem)
    have hs_notK : s_add ∉ H.erase h_rem := fun h => hs_notH (mem_of_mem_erase h)
    have hK_card : K.card = k := by
      rw [card_insert_of_notMem hs_notK, card_erase_of_mem hrem_H, hH]; omega
    -- Helper: `s_add` to any `v ∈ H.erase h_rem`.
    have h_sadd : ∀ v ∈ H.erase h_rem, EndAdj F s_add v := by
      intro v hv
      have hv_H : v ∈ H := mem_of_mem_erase hv
      have hv_ne_rem : v ≠ h_rem := (mem_erase.mp hv).1
      have hne_sv : s_add ≠ v := fun h => hs_notH (h ▸ hv_H)
      obtain ⟨xs, hxs_inj, _, hxs0⟩ := finset_enum_head (univ : Finset α) (by rw [card_univ, hcardA])
        (by omega) a0 (mem_univ _)
      have hcard_drop : ((H.erase h_rem).erase v).card = k - 2 := by
        rw [card_erase_of_mem hv, card_erase_of_mem hrem_H, hH]; omega
      obtain ⟨h_drop, hh_drop⟩ := card_pos.mp (by omega : 0 < ((H.erase h_rem).erase v).card)
      have hdrop_ne_v : h_drop ≠ v := (mem_erase.mp hh_drop).1
      have hdrop_ne_rem : h_drop ≠ h_rem := (mem_erase.mp (mem_of_mem_erase hh_drop)).1
      have hdrop_H : h_drop ∈ H := mem_of_mem_erase (mem_of_mem_erase hh_drop)
      obtain ⟨g, hg_inj, hg_mem, hg0, hgl⟩ := finset_enum_ends (H.erase h_drop)
        (by rw [card_erase_of_mem hdrop_H, hH]) (by omega) h_rem v
        (mem_erase.mpr ⟨hdrop_ne_rem.symm, hrem_H⟩) (mem_erase.mpr ⟨hdrop_ne_v.symm, hv_H⟩) hv_ne_rem.symm
      let ys : Fin k → β := fun r => if h0 : r.val = 0 then s_add else g ⟨r.val - 1, by omega⟩
      refine endAdj_of_fin (by omega) hcardA hne_sv xs ys hxs_inj ?_ ?_ ?_ ?_
      · intro a b hEq; dsimp only [ys] at hEq; split_ifs at hEq with ha hb hb
        · exact Fin.ext (by omega)
        · exact (hs_notH (hEq.symm ▸ mem_of_mem_erase (hg_mem _))).elim
        · exact (hs_notH (hEq ▸ mem_of_mem_erase (hg_mem _))).elim
        · have h := congrArg Fin.val (hg_inj hEq); dsimp only at h; exact Fin.ext (by omega)
      · dsimp only [ys]; rw [dite_eq_left rfl]
      · dsimp only [ys]; rw [dite_eq_right (by omega)]; convert hgl using 2
      · intro r; dsimp only [ys]
        by_cases hr0 : r.val = 0
        · rw [dite_eq_left hr0, dite_eq_right (by omega : ¬ (r.val + 1 = 0))]
          have hxr : xs r = a0 := by convert hxs0 using 2; exact Fin.ext hr0
          have hg1 : g ⟨r.val + 1 - 1, by omega⟩ = h_rem := by
            convert hg0 using 2; exact Fin.ext (by dsimp only; omega)
          rw [hxr, hg1]; exact ⟨hs_in, hrem_in⟩
        · rw [dite_eq_right hr0, dite_eq_right (by omega : ¬ (r.val + 1 = 0))]
          have hxr_ne : xs r ≠ a0 := fun h => hr0 (congrArg Fin.val (hxs_inj (h.trans hxs0.symm)))
          rw [hrest _ hxr_ne]
          exact ⟨mem_of_mem_erase (hg_mem _), mem_of_mem_erase (hg_mem _)⟩
    -- Helper: `u, v ∈ H.erase h_rem` (`u ≠ v`) when `u ∈ F a0`.
    have h_mem_F0 : ∀ u ∈ H.erase h_rem, ∀ v ∈ H.erase h_rem, u ≠ v → u ∈ F a0 → EndAdj F u v := by
      intro u hu v hv huv huF0
      have hu_H : u ∈ H := mem_of_mem_erase hu
      have hv_H : v ∈ H := mem_of_mem_erase hv
      have hu_ne_rem : u ≠ h_rem := (mem_erase.mp hu).1
      have hv_ne_rem : v ≠ h_rem := (mem_erase.mp hv).1
      obtain ⟨xs, hxs_inj, _, hxs0⟩ := finset_enum_head (univ : Finset α) (by rw [card_univ, hcardA])
        (by omega) a0 (mem_univ _)
      obtain ⟨g, hg_inj, hg_mem, hg0, hgl⟩ := finset_enum_ends (H.erase u)
        (by rw [card_erase_of_mem hu_H, hH]) (by omega) h_rem v
        (mem_erase.mpr ⟨hu_ne_rem.symm, hrem_H⟩) (mem_erase.mpr ⟨huv.symm, hv_H⟩) hv_ne_rem.symm
      let ys : Fin k → β := fun r => if h0 : r.val = 0 then u else g ⟨r.val - 1, by omega⟩
      refine endAdj_of_fin (by omega) hcardA huv xs ys hxs_inj ?_ ?_ ?_ ?_
      · intro a b hEq; dsimp only [ys] at hEq; split_ifs at hEq with ha hb hb
        · exact Fin.ext (by omega)
        · exact ((mem_erase.mp (hg_mem _)).1 hEq.symm).elim
        · exact ((mem_erase.mp (hg_mem _)).1 hEq).elim
        · have h := congrArg Fin.val (hg_inj hEq); dsimp only at h; exact Fin.ext (by omega)
      · dsimp only [ys]; rw [dite_eq_left rfl]
      · dsimp only [ys]; rw [dite_eq_right (by omega)]; convert hgl using 2
      · intro r; dsimp only [ys]
        by_cases hr0 : r.val = 0
        · rw [dite_eq_left hr0, dite_eq_right (by omega : ¬ (r.val + 1 = 0))]
          have hxr : xs r = a0 := by convert hxs0 using 2; exact Fin.ext hr0
          have hg1 : g ⟨r.val + 1 - 1, by omega⟩ = h_rem := by
            convert hg0 using 2; exact Fin.ext (by dsimp only; omega)
          rw [hxr, hg1]; exact ⟨huF0, hrem_in⟩
        · rw [dite_eq_right hr0, dite_eq_right (by omega : ¬ (r.val + 1 = 0))]
          have hxr_ne : xs r ≠ a0 := fun h => hr0 (congrArg Fin.val (hxs_inj (h.trans hxs0.symm)))
          rw [hrest _ hxr_ne]
          exact ⟨mem_of_mem_erase (hg_mem _), mem_of_mem_erase (hg_mem _)⟩
    refine ⟨K, hK_card, fun u hu v hv huv => ?_⟩
    rcases mem_insert.mp hu with rfl | huH <;> rcases mem_insert.mp hv with rfl | hvH
    · exact (huv rfl).elim
    · exact h_sadd v hvH
    · exact endAdj_symm (h_sadd u huH)
    · by_cases huF : u ∈ F a0
      · exact h_mem_F0 u huH v hvH huv huF
      · by_cases hvF : v ∈ F a0
        · exact endAdj_symm (h_mem_F0 v hvH u huH huv.symm hvF)
        · -- Neither `u` nor `v` is in `F a0`, so `u, h_rem, j1, v` are 4 distinct elements of `H`!
          have hu_H : u ∈ H := mem_of_mem_erase huH
          have hv_H : v ∈ H := mem_of_mem_erase hvH
          have hu_ne_rem : u ≠ h_rem := fun h => huF (h ▸ hrem_in)
          have hu_ne_j1 : u ≠ j1 := fun h => huF (h ▸ hj1_in)
          have hv_ne_rem : v ≠ h_rem := fun h => hvF (h ▸ hrem_in)
          have hv_ne_j1 : v ≠ j1 := fun h => hvF (h ▸ hj1_in)
          obtain ⟨xs0, hxs0_inj, _, hxs0_0⟩ := finset_enum_head (univ : Finset α) (by rw [card_univ, hcardA])
            (by omega) a0 (mem_univ _)
          let swap01 : Fin (k - 1) → Fin (k - 1) := fun r =>
            if r.val = 0 then ⟨1, by omega⟩ else if r.val = 1 then ⟨0, by omega⟩ else r
          have hswap_invol : ∀ r, swap01 (swap01 r) = r := by
            intro r; apply Fin.ext; dsimp only [swap01]
            by_cases h0 : r.val = 0
            · rw [ite_eq_left h0]; dsimp only; rw [ite_eq_right (by omega), ite_eq_left rfl]; dsimp only; omega
            · by_cases h1 : r.val = 1
              · rw [ite_eq_right h0, ite_eq_left h1]; dsimp only; rw [ite_eq_left rfl]; dsimp only; omega
              · rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h0, ite_eq_right h1]
          let xs : Fin (k - 1) → α := xs0 ∘ swap01
          have hxs_inj : Function.Injective xs := hxs0_inj.comp (Function.LeftInverse.injective hswap_invol)
          have hxs1 : xs ⟨1, by omega⟩ = a0 := by
            dsimp only [xs, Function.comp, swap01]; rw [ite_eq_right (by omega), ite_eq_left rfl]; exact hxs0_0
          let H4 : Finset β := (((H.erase u).erase v).erase h_rem).erase j1
          have hH4_card : H4.card = k - 4 := by
            have hv1 : v ∈ H.erase u := mem_erase.mpr ⟨huv.symm, hv_H⟩
            have hr2 : h_rem ∈ (H.erase u).erase v := mem_erase.mpr ⟨hv_ne_rem.symm, mem_erase.mpr ⟨hu_ne_rem.symm, hrem_H⟩⟩
            have hj3 : j1 ∈ ((H.erase u).erase v).erase h_rem :=
              mem_erase.mpr ⟨hj1_ne_rem, mem_erase.mpr ⟨hv_ne_j1.symm, mem_erase.mpr ⟨hu_ne_j1.symm, hj1_H⟩⟩⟩
            rw [card_erase_of_mem hj3, card_erase_of_mem hr2, card_erase_of_mem hv1, card_erase_of_mem hu_H, hH]; omega
          obtain ⟨g, hg_inj, hg_mem⟩ := finset_enum H4 hH4_card
          have hg_H : ∀ i, g i ∈ H := fun i =>
            mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase (hg_mem i))))
          have hg_ne_u : ∀ i, g i ≠ u := fun i =>
            (mem_erase.mp (mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase (hg_mem i))))).1
          have hg_ne_v : ∀ i, g i ≠ v := fun i =>
            (mem_erase.mp (mem_of_mem_erase (mem_of_mem_erase (hg_mem i)))).1
          have hg_ne_rem : ∀ i, g i ≠ h_rem := fun i =>
            (mem_erase.mp (mem_of_mem_erase (hg_mem i))).1
          have hg_ne_j1 : ∀ i, g i ≠ j1 := fun i => (mem_erase.mp (hg_mem i)).1
          let ys : Fin k → β := fun r =>
            if h0 : r.val = 0 then u
            else if h1 : r.val = 1 then h_rem
            else if h2 : r.val = 2 then j1
            else if hl : r.val = k - 1 then v
            else g ⟨r.val - 3, by omega⟩
          refine endAdj_of_fin (by omega) hcardA huv xs ys hxs_inj ?_ ?_ ?_ ?_
          · intro a b hEq; dsimp only [ys] at hEq
            split_ifs at hEq
            · exact Fin.ext (by omega)
            · exact (hu_ne_rem hEq).elim
            · exact (hu_ne_j1 hEq).elim
            · exact (huv hEq).elim
            · exact (hg_ne_u _ hEq.symm).elim
            · exact (hu_ne_rem hEq.symm).elim
            · exact Fin.ext (by omega)
            · exact (hj1_ne_rem hEq.symm).elim
            · exact (hv_ne_rem hEq.symm).elim
            · exact (hg_ne_rem _ hEq.symm).elim
            · exact (hu_ne_j1 hEq.symm).elim
            · exact (hj1_ne_rem hEq).elim
            · exact Fin.ext (by omega)
            · exact (hv_ne_j1 hEq.symm).elim
            · exact (hg_ne_j1 _ hEq.symm).elim
            · exact (huv hEq.symm).elim
            · exact (hv_ne_rem hEq).elim
            · exact (hv_ne_j1 hEq).elim
            · exact Fin.ext (by omega)
            · exact (hg_ne_v _ hEq.symm).elim
            · exact (hg_ne_u _ hEq).elim
            · exact (hg_ne_rem _ hEq).elim
            · exact (hg_ne_j1 _ hEq).elim
            · exact (hg_ne_v _ hEq).elim
            · have h := congrArg Fin.val (hg_inj hEq); dsimp only at h; exact Fin.ext (by omega)
          · dsimp only [ys]; rw [dite_eq_left rfl]
          · dsimp only [ys]; rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left rfl]
          · intro r
            by_cases hr1 : r.val = 1
            · have hxr : xs r = a0 := by convert hxs1 using 2; exact Fin.ext hr1
              rw [hxr]; dsimp only [ys]
              rw [dite_eq_right (by omega : ¬ (r.val = 0)), dite_eq_left hr1,
                  dite_eq_right (by omega : ¬ (r.val + 1 = 0)), dite_eq_right (by omega : ¬ (r.val + 1 = 1)),
                  dite_eq_left (by omega : r.val + 1 = 2)]
              exact ⟨hrem_in, hj1_in⟩
            · have hxr_ne : xs r ≠ a0 := fun h => by
                have h1 := congrArg Fin.val (hxs_inj (h.trans hxs1.symm)); dsimp only at h1; omega
              rw [hrest _ hxr_ne]
              have hys_H : ∀ q : Fin k, ys q ∈ H := fun q => by
                dsimp only [ys]; split_ifs
                · exact hu_H
                · exact hrem_H
                · exact hj1_H
                · exact hv_H
                · exact hg_H _
              exact ⟨hys_H _, hys_H _⟩

omit [Fintype β] in
/-- **Clique Builder 4 (Single-Point Case via Hall SDR, `ALLK_HOSTS_COMPLETE.md` §2):**
    All `k - 1` rows are `k`-subsets of a common `(k + 1)`-set `U`. -/
private lemma clique_of_common_k_plus_one {k : ℕ} (hk : 4 ≤ k)
    (hcardA : Fintype.card α = k - 1) {F : α → Finset β} (hF : ∀ a : α, (F a).card = k)
    (U : Finset β) (hU : U.card = k + 1) (hsub : ∀ a : α, F a ⊆ U) :
    ∃ K : Finset β, K.card = k ∧ ∀ u ∈ K, ∀ v ∈ K, u ≠ v → EndAdj F u v := by
  have hom_ex : ∀ a : α, ∃ z : β, U \ F a = {z} := by
    intro a; apply card_eq_one.mp
    rw [card_sdiff_of_subset (hsub a), hU, hF a]; omega
  choose om hom using hom_ex
  have hom_U : ∀ a : α, om a ∈ U := fun a => (mem_sdiff.mp (hom a ▸ mem_singleton_self _)).1
  have hmem_F : ∀ (a : α) (y : β), y ∈ U → (y ∈ F a ↔ y ≠ om a) := by
    intro a y hyU
    constructor
    · intro hyF heq
      exact (mem_sdiff.mp (hom a ▸ mem_singleton_self (om a))).2 (heq ▸ hyF)
    · intro hne
      by_contra hnot
      have h1 : y ∈ U \ F a := mem_sdiff.mpr ⟨hyU, hnot⟩
      rw [hom a] at h1; exact hne (mem_singleton.mp h1)
  let cnt : β → ℕ := fun z => (univ.filter fun a : α => om a = z).card
  obtain ⟨z_star, hz_star_U, hz_max⟩ := exists_max_image U cnt (card_pos.mp (by omega))
  -- Some row omits `z_star`, and every `z ∈ K := U.erase z_star` has `2 * cnt z ≤ k - 1`.
  have hcnt_pos : 0 < cnt z_star := by
    obtain ⟨a_any, _⟩ := card_pos.mp (by rw [card_univ, hcardA]; omega : 0 < (univ : Finset α).card)
    have h1 : 1 ≤ cnt (om a_any) := card_pos.mpr ⟨a_any, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
    exact h1.trans (hz_max _ (hom_U a_any))
  obtain ⟨a_full, ha_full_mem⟩ := card_pos.mp hcnt_pos
  have ha_full : om a_full = z_star := (mem_filter.mp ha_full_mem).2
  let K : Finset β := U.erase z_star
  have hK_card : K.card = k := by rw [card_erase_of_mem hz_star_U, hU]; omega
  have hcnt_le : ∀ z ∈ K, cnt z ≤ k - 3 := by
    intro z hzK
    have hz_ne : z ≠ z_star := (mem_erase.mp hzK).1
    have hz_U : z ∈ U := mem_of_mem_erase hzK
    have hdisj : Disjoint (univ.filter fun a : α => om a = z) (univ.filter fun a : α => om a = z_star) := by
      rw [Finset.disjoint_left]; intro a h1 h2
      exact hz_ne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
    have hsum : cnt z + cnt z_star ≤ k - 1 := by
      calc cnt z + cnt z_star = ((univ.filter fun a : α => om a = z) ∪
            (univ.filter fun a : α => om a = z_star)).card := (card_union_of_disjoint hdisj).symm
        _ ≤ (univ : Finset α).card := card_le_univ _
        _ = k - 1 := by rw [card_univ, hcardA]
    have hle := hz_max z hz_U
    omega
  refine ⟨K, hK_card, fun u hu v hv huv => ?_⟩
  obtain ⟨ys, hys_inj, hys_mem, hy0, hyl⟩ := finset_enum_ends K hK_card (by omega) u v hu hv huv
  let T : α → Finset (Fin (k - 1)) := fun a =>
    univ.filter fun r : Fin (k - 1) => ys ⟨r.val, by omega⟩ ∈ F a ∧ ys ⟨r.val + 1, by omega⟩ ∈ F a
  have hTa_full : T a_full = univ := by
    ext r; simp only [T, mem_filter, mem_univ, true_and, iff_true]
    have h1 := hys_mem ⟨r.val, by omega⟩
    have h2 := hys_mem ⟨r.val + 1, by omega⟩
    exact ⟨(hmem_F a_full _ (mem_of_mem_erase h1)).mpr (ha_full ▸ (mem_erase.mp h1).1),
      (hmem_F a_full _ (mem_of_mem_erase h2)).mpr (ha_full ▸ (mem_erase.mp h2).1)⟩
  have hTa_ge : ∀ a : α, k - 3 ≤ (T a).card := by
    intro a
    have hmiss_le : (univ.filter fun r : Fin (k - 1) =>
        ¬ (ys ⟨r.val, by omega⟩ ∈ F a ∧ ys ⟨r.val + 1, by omega⟩ ∈ F a)).card ≤ 2 := by
      by_cases hex : ∃ q : Fin k, ys q = om a
      · obtain ⟨q, hq⟩ := hex
        let bad : Finset (Fin (k - 1)) := univ.filter fun r : Fin (k - 1) => r.val = q.val ∨ r.val + 1 = q.val
        have hsub_bad : (univ.filter fun r : Fin (k - 1) =>
            ¬ (ys ⟨r.val, by omega⟩ ∈ F a ∧ ys ⟨r.val + 1, by omega⟩ ∈ F a)) ⊆ bad := by
          intro r hr
          have hnot := (mem_filter.mp hr).2
          refine mem_filter.mpr ⟨mem_univ _, ?_⟩
          by_contra hneither
          push Not at hneither
          apply hnot
          refine ⟨(hmem_F a _ (mem_of_mem_erase (hys_mem _))).mpr fun heq => hneither.1 ?_,
            (hmem_F a _ (mem_of_mem_erase (hys_mem _))).mpr fun heq => hneither.2 ?_⟩
          · exact congrArg Fin.val (hys_inj (heq.trans hq.symm))
          · exact congrArg Fin.val (hys_inj (heq.trans hq.symm))
        have hbad_le : bad.card ≤ 2 := by
          have hsub2 : bad ⊆ (univ.filter fun r : Fin (k - 1) => r.val = q.val) ∪
              (univ.filter fun r : Fin (k - 1) => r.val + 1 = q.val) := by
            intro r hr; rcases (mem_filter.mp hr).2 with h1 | h2
            · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h1⟩)
            · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h2⟩)
          have hc1 : (univ.filter fun r : Fin (k - 1) => r.val = q.val).card ≤ 1 :=
            card_le_one.mpr fun r1 hr1 r2 hr2 =>
              Fin.ext ((mem_filter.mp hr1).2.trans (mem_filter.mp hr2).2.symm)
          have hc2 : (univ.filter fun r : Fin (k - 1) => r.val + 1 = q.val).card ≤ 1 :=
            card_le_one.mpr fun r1 hr1 r2 hr2 => by
              have h1 := (mem_filter.mp hr1).2; have h2 := (mem_filter.mp hr2).2
              exact Fin.ext (by omega)
          exact (card_le_card hsub2).trans ((card_union_le _ _).trans (by omega))
        exact (card_le_card hsub_bad).trans hbad_le
      · push Not at hex
        have hemp : (univ.filter fun r : Fin (k - 1) =>
            ¬ (ys ⟨r.val, by omega⟩ ∈ F a ∧ ys ⟨r.val + 1, by omega⟩ ∈ F a)) = ∅ := by
          rw [eq_empty_iff_forall_notMem]; intro r hr
          exact (mem_filter.mp hr).2
            ⟨(hmem_F a _ (mem_of_mem_erase (hys_mem _))).mpr (hex _),
             (hmem_F a _ (mem_of_mem_erase (hys_mem _))).mpr (hex _)⟩
        rw [hemp, card_empty]; omega
    have hsum := card_filter_add_not (univ : Finset (Fin (k - 1)))
      (fun r : Fin (k - 1) => ys ⟨r.val, by omega⟩ ∈ F a ∧ ys ⟨r.val + 1, by omega⟩ ∈ F a)
    rw [card_univ, Fintype.card_fin] at hsum
    change (T a).card + _ = k - 1 at hsum
    omega
  -- Verify Hall's condition for `T`.
  have hHall : ∀ W : Finset α, W.card ≤ (W.biUnion T).card := by
    intro W
    by_cases hW0 : W.card = 0
    · omega
    · by_cases hWsmall : W.card ≤ k - 3
      · obtain ⟨a, ha⟩ := card_pos.mp (by omega : 0 < W.card)
        exact hWsmall.trans ((hTa_ge a).trans (card_le_card (subset_biUnion_of_mem T ha)))
      · have hW_le : W.card ≤ k - 1 := by
          calc W.card ≤ (univ : Finset α).card := card_le_univ _
            _ = k - 1 := by rw [card_univ, hcardA]
        by_cases hWfull : W.card = k - 1
        · have hWuniv : W = univ :=
            eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ, hcardA]; omega)
          have hsub_u : (univ : Finset (Fin (k - 1))) ⊆ W.biUnion T := by
            rw [← hTa_full]; exact subset_biUnion_of_mem T (hWuniv ▸ mem_univ a_full)
          have hge := card_le_card hsub_u
          rw [card_univ, Fintype.card_fin] at hge; omega
        · -- `W.card = k - 2`: if `(W.biUnion T).card ≤ k - 3`, two missed gaps force all `a ∈ W`
          -- to share the same omitted interior point, contradicting `cnt z ≤ k - 3`!
          by_contra hlt
          have hcompl_ge : 2 ≤ (univ \ W.biUnion T).card := by
            rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]; omega
          obtain ⟨r1, hr1, r2, hr2, hr12⟩ := one_lt_card.mp (by omega : 1 < (univ \ W.biUnion T).card)
          -- WLOG `r1.val < r2.val`.
          have hpair : ∃ p1 p2 : Fin (k - 1), p1.val < p2.val ∧
              p1 ∉ W.biUnion T ∧ p2 ∉ W.biUnion T := by
            rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hr12) with hlt1 | hgt1
            · exact ⟨r1, r2, hlt1, (mem_sdiff.mp hr1).2, (mem_sdiff.mp hr2).2⟩
            · exact ⟨r2, r1, hgt1, (mem_sdiff.mp hr2).2, (mem_sdiff.mp hr1).2⟩
          obtain ⟨p1, p2, hp12, hp1_not, hp2_not⟩ := hpair
          have hmiss_p : ∀ a ∈ W, ∀ p : Fin (k - 1), p ∉ W.biUnion T →
              om a = ys ⟨p.val, by omega⟩ ∨ om a = ys ⟨p.val + 1, by omega⟩ := by
            intro a ha p hp_not
            have hnotT : p ∉ T a := fun h => hp_not (mem_biUnion.mpr ⟨a, ha, h⟩)
            simp only [T, mem_filter, mem_univ, true_and, not_and_or] at hnotT
            rcases hnotT with h1 | h2
            · left; by_contra hne
              exact h1 ((hmem_F a _ (mem_of_mem_erase (hys_mem _))).mpr (Ne.symm hne))
            · right; by_contra hne
              exact h2 ((hmem_F a _ (mem_of_mem_erase (hys_mem _))).mpr (Ne.symm hne))
          by_cases hadj_p : p1.val + 1 = p2.val
          · have hsub_cnt : W ⊆ univ.filter fun a : α => om a = ys ⟨p2.val, by omega⟩ := by
              intro a ha
              refine mem_filter.mpr ⟨mem_univ _, ?_⟩
              rcases hmiss_p a ha p1 hp1_not with h1 | h1 <;>
                rcases hmiss_p a ha p2 hp2_not with h2 | h2
              · have := congrArg Fin.val (hys_inj (h1.symm.trans h2)); dsimp only at this; omega
              · have := congrArg Fin.val (hys_inj (h1.symm.trans h2)); dsimp only at this; omega
              · exact h2
              · have := congrArg Fin.val (hys_inj (h1.symm.trans h2)); dsimp only at this; omega
            have hW_le_cnt := card_le_card hsub_cnt
            have hcnt_bd := hcnt_le (ys ⟨p2.val, by omega⟩) (hys_mem _)
            change W.card ≤ cnt (ys ⟨p2.val, by omega⟩) at hW_le_cnt
            omega
          · obtain ⟨a, ha⟩ := card_pos.mp (by omega : 0 < W.card)
            rcases hmiss_p a ha p1 hp1_not with h1 | h1 <;>
              rcases hmiss_p a ha p2 hp2_not with h2 | h2
            · have := congrArg Fin.val (hys_inj (h1.symm.trans h2)); dsimp only at this; omega
            · have := congrArg Fin.val (hys_inj (h1.symm.trans h2)); dsimp only at this; omega
            · have := congrArg Fin.val (hys_inj (h1.symm.trans h2)); dsimp only at this; omega
            · have := congrArg Fin.val (hys_inj (h1.symm.trans h2)); dsimp only at this; omega
  obtain ⟨g, hg_inj, hg_mem⟩ := hall_sdr T hHall
  have hg_bij : Function.Bijective g :=
    ⟨hg_inj, (Finite.injective_iff_surjective_of_equiv
      (Fintype.equivOfCardEq (by rw [Fintype.card_fin, hcardA]))).mp hg_inj⟩
  let e : α ≃ Fin (k - 1) := Equiv.ofBijective g hg_bij
  refine endAdj_of_fin (by omega) hcardA huv e.symm ys e.symm.injective hys_inj hy0 hyl fun r => ?_
  have h1 : g (e.symm r) ∈ T (e.symm r) := hg_mem (e.symm r)
  have h2 : g (e.symm r) = r := e.apply_symm_apply r
  rw [h2] at h1
  exact (mem_filter.mp h1).2

/-! ## Section 5: The Three Spanning-Path Cases (`l = k - 1`) -/

omit [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] in
private lemma no_good_cycle_top {k : ℕ} (hk : 4 ≤ k)
    {F : α → Finset β} {S : Finset β} (hno : ¬ HasBipCycle (augRel F S) k) :
    ¬ HasGoodCycle (augRel F S) S ((k - 1) + 1) := by
  rintro ⟨xs, ys, hxs, hys, _, _, hadj⟩
  apply hno
  have hEq : (k - 1) + 1 = k := by omega
  rw [← hEq]
  exact ⟨xs, ys, hxs, hys, hadj⟩

/-- **Case 1 (`ALLK_HOSTS_COMPLETE.md` §2):** If some spanning good path has an ordinary common
    position `i ∈ D ∩ E`, then all ordinary rows share the `(k - 1)`-core `I` and have distinct
    private labels, yielding a `k`-clique in `EndAdj F`. -/
private lemma good_path_case_ord_common {k : ℕ} (hk : 4 ≤ k)
    (hcardA : Fintype.card α = k - 1) (hcardB : Fintype.card β = 2 * k - 1)
    {F : α → Finset β} (hF : ∀ a : α, (F a).card = k)
    {S : Finset β} (hS : S.card = k - 1)
    (hno : ¬ HasBipCycle (augRel F S) k)
    (Q : EpPath (augRel F S) (k - 1)) (hQ : IsGoodPath S Q)
    (i : Fin ((k - 1) + 1)) (hiH : i ∈ epPathD (augRel F S) Q ∩ epPathE (augRel F S) Q)
    (hi_ord : Q.x i ≠ none) :
    ∃ K : Finset β, K.card = k ∧ ∀ u ∈ K, ∀ v ∈ K, u ≠ v → EndAdj F u v := by
  let R := augRel F S
  have hno_top := no_good_cycle_top hk hno
  -- Step 0: Orient so that position `i0 - 1` is also ordinary.
  have hOriented : ∃ (Q0 : EpPath R (k - 1)) (i0 : Fin ((k - 1) + 1)),
      IsGoodPath S Q0 ∧ i0 ∈ epPathD R Q0 ∩ epPathE R Q0 ∧
      Q0.x i0 ≠ none ∧ Q0.x ⟨i0.val - 1, by omega⟩ ≠ none := by
    have hiD : i ∈ epPathD R Q := (mem_inter.mp hiH).1
    have hiE : i ∈ epPathE R Q := (mem_inter.mp hiH).2
    have hlt_i : i.val < k - 1 := (mem_filter.mp hiD).2.1
    have hpos_i : 0 < i.val := (mem_filter.mp hiE).2.1
    by_cases hpred : Q.x ⟨i.val - 1, by omega⟩ ≠ none
    · exact ⟨Q, i, hQ, hiH, hi_ord, hpred⟩
    · have hpred_eq : Q.x ⟨i.val - 1, by omega⟩ = none := not_not.mp hpred
      let Qr := epReverse Q
      let ir : Fin ((k - 1) + 1) := ⟨(k - 1) - i.val, by omega⟩
      have hback : (⟨(k - 1) - ir.val, by omega⟩ : Fin ((k - 1) + 1)) = i :=
        Fin.ext (by dsimp only [ir]; omega)
      have hir_D : ir ∈ epPathD R Qr := (epReverse_mem_D_iff Q ir).mpr (hback ▸ hiE)
      have hir_E : ir ∈ epPathE R Qr := (epReverse_mem_E_iff Q ir).mpr (hback ▸ hiD)
      have hir_ord : Qr.x ir ≠ none := by dsimp only [Qr, epReverse]; rw [hback]; exact hi_ord
      have hir_pred : Qr.x ⟨ir.val - 1, by omega⟩ ≠ none := by
        dsimp only [Qr, epReverse]
        intro hEq
        have h1 := congrArg Fin.val (Q.hx (hEq.trans hpred_eq.symm))
        dsimp only [ir] at h1; omega
      exact ⟨Qr, ir, isGoodPath_reverse hQ, mem_inter.mpr ⟨hir_D, hir_E⟩, hir_ord, hir_pred⟩
  obtain ⟨Q0, i0, hQ0, hi0H, hi0_ord, hi0_pred⟩ := hOriented
  obtain ⟨_, _, _, hH_Q0, _⟩ := epPath_counting hcardB hF hS (by omega) (le_refl _) Q0 hQ0 hno_top
  have hi0D : i0 ∈ epPathD R Q0 := (mem_inter.mp hi0H).1
  have hi0E : i0 ∈ epPathE R Q0 := (mem_inter.mp hi0H).2
  have hlt_i0 : i0.val < k - 1 := (mem_filter.mp hi0D).2.1
  have hpos_i0 : 0 < i0.val := (mem_filter.mp hi0E).2.1
  have hRi0 : R (Q0.x ⟨0, by omega⟩) (Q0.y ⟨i0.val, hlt_i0⟩) := (mem_filter.mp hi0D).2.2
  have hlastE := epPathE_last_mem (by omega : 1 ≤ k - 1) Q0
  have hRlast : R (Q0.x ⟨k - 1, by omega⟩) (Q0.y ⟨(k - 1) - 1, by omega⟩) := (mem_filter.mp hlastE).2.2
  -- Step 1: Prefix rotation `P1 := epRotate Q0 i0 (k - 1)`.
  let P1 := epRotate Q0 i0 ⟨k - 1, by omega⟩ hlt_i0 hRi0 hRlast
  have hP1 : IsGoodPath S P1 := isGoodPath_rotate hQ0 i0 ⟨k - 1, by omega⟩ hlt_i0 hRi0 hRlast hi0_ord hQ0.2.1
  have hI1 : univ.image P1.y = univ.image Q0.y := epRotate_image_y Q0 i0 ⟨k - 1, by omega⟩ hlt_i0 hRi0 hRlast
  have hP1_x0_allI : ∀ w ∈ univ.image P1.y, R (P1.x ⟨0, by omega⟩) w := by
    intro w hw; rw [hI1] at hw
    obtain ⟨r, _, rfl⟩ := mem_image.mp hw
    rw [epRotate_x0]; exact (hH_Q0 i0 hi0H).2.2 hi0_ord r
  have hP1_x1_eq : P1.x ⟨1, by omega⟩ = Q0.x ⟨i0.val - 1, by omega⟩ := by
    dsimp only [P1, epRotate, epRotX]; rw [dite_eq_left (by omega : 1 ≤ i0.val)]
  have hP1_x1_ord : P1.x ⟨1, by omega⟩ ≠ none := hP1_x1_eq ▸ hi0_pred
  have h1_D1 : (⟨1, by omega⟩ : Fin ((k - 1) + 1)) ∈ epPathD R P1 :=
    mem_filter.mpr ⟨mem_univ _, by dsimp only; omega, hP1_x0_allI _ (mem_image.mpr ⟨⟨1, by omega⟩, mem_univ _, rfl⟩)⟩
  have h1_E1 : (⟨1, by omega⟩ : Fin ((k - 1) + 1)) ∈ epPathE R P1 := by
    refine mem_filter.mpr ⟨mem_univ _, by dsimp only; omega, ?_⟩
    have hxl1 : P1.x ⟨k - 1, by omega⟩ = Q0.x ⟨k - 1, by omega⟩ :=
      epRotate_xl Q0 i0 ⟨k - 1, by omega⟩ hlt_i0 hRi0 hRlast
    have hy01 : P1.y ⟨0, by omega⟩ = Q0.y ⟨i0.val - 1, by omega⟩ := by
      dsimp only [P1, epRotate, epRotY]; rw [dite_eq_left (by omega : 0 < i0.val)]; congr 1
    dsimp only; rw [hxl1, hy01]; exact (mem_filter.mp hi0E).2.2
  obtain ⟨_, _, _, hH_P1, _⟩ := epPath_counting hcardB hF hS (by omega) (le_refl _) P1 hP1 hno_top
  have hP1_x1_allI : ∀ w ∈ univ.image P1.y, R (P1.x ⟨1, by omega⟩) w := by
    intro w hw; obtain ⟨r, _, rfl⟩ := mem_image.mp hw
    exact (hH_P1 ⟨1, by omega⟩ (mem_inter.mpr ⟨h1_D1, h1_E1⟩)).2.2 hP1_x1_ord r
  -- Step 2: Suffix rotation `P2 := epRotate P1 0 1`.
  have h0_D1 := epPathD_zero_mem (by omega : 1 ≤ k - 1) P1
  let P2 := epRotate P1 ⟨0, by omega⟩ ⟨1, by omega⟩ (by dsimp only; omega)
    (mem_filter.mp h0_D1).2.2 (mem_filter.mp h1_E1).2.2
  have hP2 : IsGoodPath S P2 := isGoodPath_rotate hP1 ⟨0, by omega⟩ ⟨1, by omega⟩ (by dsimp only; omega)
    (mem_filter.mp h0_D1).2.2 (mem_filter.mp h1_E1).2.2 hP1.1 hP1_x1_ord
  have hI2 : univ.image P2.y = univ.image P1.y :=
    epRotate_image_y P1 ⟨0, by omega⟩ ⟨1, by omega⟩ (by dsimp only; omega)
      (mem_filter.mp h0_D1).2.2 (mem_filter.mp h1_E1).2.2
  let I : Finset β := univ.image P2.y
  have hI_card : I.card = k - 1 := by rw [card_image_of_injective _ P2.hy, card_univ, Fintype.card_fin]
  have hP2_x0_allI : ∀ w ∈ I, R (P2.x ⟨0, by omega⟩) w := by
    intro w hw; rw [show I = univ.image P1.y from hI2] at hw; rw [epRotate_x0]; exact hP1_x0_allI w hw
  have hP2_xl_allI : ∀ w ∈ I, R (P2.x ⟨k - 1, by omega⟩) w := by
    intro w hw; rw [show I = univ.image P1.y from hI2] at hw; rw [epRotate_xl]; exact hP1_x1_allI w hw
  have hD_of_lt : ∀ r : Fin ((k - 1) + 1), r.val < k - 1 → r ∈ epPathD R P2 := fun r hr =>
    mem_filter.mpr ⟨mem_univ _, hr, hP2_x0_allI _ (mem_image.mpr ⟨⟨r.val, hr⟩, mem_univ _, rfl⟩)⟩
  have hE_of_pos : ∀ r : Fin ((k - 1) + 1), 0 < r.val → r ∈ epPathE R P2 := fun r hr =>
    mem_filter.mpr ⟨mem_univ _, hr, hP2_xl_allI _ (mem_image.mpr ⟨⟨r.val - 1, by omega⟩, mem_univ _, rfl⟩)⟩
  obtain ⟨_, hAD2, hBE2, hH_P2, _⟩ := epPath_counting hcardB hF hS (by omega) (le_refl _) P2 hP2 hno_top
  change (epExtNbhd R P2 (P2.x ⟨0, by omega⟩)).card + (epPathD R P2).card = k at hAD2
  change (epExtNbhd R P2 (P2.x ⟨k - 1, by omega⟩)).card + (epPathE R P2).card = k at hBE2
  have hD2_card : (epPathD R P2).card = k - 1 := by
    rw [epPathD_card_eq]
    have hEq : (univ.filter (R (P2.x ⟨0, by omega⟩))) ∩ I = I := by
      ext w; simp only [mem_inter, mem_filter, mem_univ, true_and]
      exact ⟨fun h => h.2, fun hw => ⟨hP2_x0_allI w hw, hw⟩⟩
    rw [show univ.image P2.y = I from rfl, hEq, hI_card]
  have hE2_card : (epPathE R P2).card = k - 1 := by
    rw [epPathE_card_eq]
    have hEq : (univ.filter (R (P2.x ⟨k - 1, by omega⟩))) ∩ I = I := by
      ext w; simp only [mem_inter, mem_filter, mem_univ, true_and]
      exact ⟨fun h => h.2, fun hw => ⟨hP2_xl_allI w hw, hw⟩⟩
    rw [show univ.image P2.y = I from rfl, hEq, hI_card]
  have hcardO : Fintype.card (Option α) = k := by rw [Fintype.card_option, hcardA]; omega
  have hP2_surj : Function.Surjective P2.x :=
    (Finite.injective_iff_surjective_of_equiv (Fintype.equivOfCardEq (by rw [Fintype.card_fin, hcardO]; omega))).mp P2.hx
  have hOrd_prop : ∀ r : Fin ((k - 1) + 1), P2.x r ≠ none →
      (epExtNbhd R P2 (P2.x r)).card = 1 ∧ (∀ w ∈ I, R (P2.x r) w) := by
    intro r hord
    by_cases hr0 : r.val = 0
    · have hEq : r = ⟨0, by omega⟩ := Fin.ext hr0
      rw [hEq]; exact ⟨by omega, hP2_x0_allI⟩
    · by_cases hrl : r.val = k - 1
      · have hEq : r = ⟨k - 1, by omega⟩ := Fin.ext hrl
        rw [hEq]; exact ⟨by omega, hP2_xl_allI⟩
      · have hrH : r ∈ epPathD R P2 ∩ epPathE R P2 := mem_inter.mpr ⟨hD_of_lt r (by omega), hE_of_pos r (by omega)⟩
        refine ⟨(hH_P2 r hrH).1, fun w hw => ?_⟩
        obtain ⟨t, _, rfl⟩ := mem_image.mp hw
        exact (hH_P2 r hrH).2.2 hord t
  have hExt_disj : ∀ r1 r2 : Fin ((k - 1) + 1), r1 ≠ r2 →
      Disjoint (epExtNbhd R P2 (P2.x r1)) (epExtNbhd R P2 (P2.x r2)) := by
    intro r1 r2 hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact epExtNbhd_disjoint_of_DE P2 hP2.2.2.1 hP2.2.2.2 hno_top
        (hD_of_lt r1 (by omega)) (hE_of_pos r2 (by omega)) hlt
    · exact (epExtNbhd_disjoint_of_DE P2 hP2.2.2.1 hP2.2.2.2 hno_top
        (hD_of_lt r2 (by omega)) (hE_of_pos r1 (by omega)) hgt).symm
  have hpriv_ex : ∀ a : α, ∃ p : β, epExtNbhd R P2 (some a) = {p} := by
    intro a; obtain ⟨r, hr⟩ := hP2_surj (some a)
    rw [← hr]; exact card_eq_one.mp (hOrd_prop r (by rw [hr]; exact Option.some_ne_none a)).1
  choose priv hpriv using hpriv_ex
  have hpriv_inj : Function.Injective priv := by
    intro a1 a2 hEq
    obtain ⟨r1, hr1⟩ := hP2_surj (some a1)
    obtain ⟨r2, hr2⟩ := hP2_surj (some a2)
    by_contra hne
    have hrne : r1 ≠ r2 := fun h => hne (Option.some.inj (hr1.symm.trans (h ▸ hr2)))
    have hdisj := hExt_disj r1 r2 hrne
    rw [hr1, hr2, hpriv a1, hpriv a2, hEq] at hdisj
    exact Finset.disjoint_left.mp hdisj (mem_singleton_self _) (mem_singleton_self _)
  have hpriv_notI : ∀ a, priv a ∉ I := fun a =>
    (mem_sdiff.mp (hpriv a ▸ mem_singleton_self (priv a))).2
  have hpriv_mem : ∀ a, priv a ∈ F a := fun a =>
    (mem_filter.mp (mem_sdiff.mp (hpriv a ▸ mem_singleton_self (priv a))).1).2
  have hallI : ∀ a : α, ∀ y ∈ I, y ∈ F a := by
    intro a y hy; obtain ⟨r, hr⟩ := hP2_surj (some a)
    have h1 := (hOrd_prop r (by rw [hr]; exact Option.some_ne_none a)).2 y hy
    rw [hr] at h1; exact h1
  obtain ⟨a0, _⟩ := card_pos.mp (by rw [card_univ, hcardA]; omega : 0 < (univ : Finset α).card)
  obtain ⟨s_miss, hs_miss⟩ := card_pos.mp (by omega : 0 < I.card)
  exact clique_of_core_and_priv_one_miss hk hcardA I hI_card priv hpriv_inj hpriv_notI hpriv_mem
    a0 s_miss hs_miss (fun a _ y hy => hallI a y hy) (fun y hy _ => hallI a0 y hy)

omit [Fintype α] [DecidableEq α] in
/-- Helper for Case 2: when only `none` can be common on spanning good paths with label set `I`,
    any path with `none` common has `D = {r ≤ p}` and `E = {p ≤ r}` and left/right external sets. -/
private lemma special_common_structure {k : ℕ} (hk : 4 ≤ k)
    (hcardB : Fintype.card β = 2 * k - 1)
    {F : α → Finset β} (hF : ∀ a : α, (F a).card = k)
    {S : Finset β} (hS : S.card = k - 1)
    (hno : ¬ HasBipCycle (augRel F S) k)
    (I : Finset β)
    (hno_ord : ∀ Q : EpPath (augRel F S) (k - 1), IsGoodPath S Q → univ.image Q.y = I →
      ∀ r ∈ epPathD (augRel F S) Q ∩ epPathE (augRel F S) Q, Q.x r = none) :
    ∀ (Q : EpPath (augRel F S) (k - 1)) (_hQ : IsGoodPath S Q) (_hIQ : univ.image Q.y = I)
      (p : Fin ((k - 1) + 1)) (_hp : Q.x p = none)
      (_hpH : p ∈ epPathD (augRel F S) Q ∩ epPathE (augRel F S) Q),
      (∀ i ∈ epPathD (augRel F S) Q, i.val < p.val →
        epExtNbhd (augRel F S) Q (Q.x i) = epExtNbhd (augRel F S) Q (Q.x ⟨0, by omega⟩)) ∧
      (∀ r : Fin ((k - 1) + 1), r ∈ epPathD (augRel F S) Q ↔ r.val ≤ p.val) ∧
      (∀ r : Fin ((k - 1) + 1), r ∈ epPathE (augRel F S) Q ↔ p.val ≤ r.val) := by
  let R := augRel F S
  have hno_top := no_good_cycle_top hk hno
  -- Step 1: On any such `Q`, ordinary `D`-rows contain `A(Q)` externally, and equal `A(Q)` when `i < p`.
  have hSub_D : ∀ (Q : EpPath R (k - 1)) (hQ : IsGoodPath S Q) (hIQ : univ.image Q.y = I)
      (p : Fin ((k - 1) + 1)) (hp : Q.x p = none) (hpH : p ∈ epPathD R Q ∩ epPathE R Q)
      (i : Fin ((k - 1) + 1)) (hiD : i ∈ epPathD R Q) (hi_ord : Q.x i ≠ none),
      epExtNbhd R Q (Q.x ⟨0, by omega⟩) ⊆ epExtNbhd R Q (Q.x i) ∧
      (i.val < p.val → epExtNbhd R Q (Q.x i) = epExtNbhd R Q (Q.x ⟨0, by omega⟩)) := by
    intro Q hQ hIQ p hp hpH i hiD hi_ord
    have hi_lt : i.val < k - 1 := (mem_filter.mp hiD).2.1
    have hRi := (mem_filter.mp hiD).2.2
    have hRlast := (mem_filter.mp (epPathE_last_mem (by omega : 1 ≤ k - 1) Q)).2.2
    let Q' := epRotate Q i ⟨k - 1, by omega⟩ hi_lt hRi hRlast
    have hQ' : IsGoodPath S Q' := isGoodPath_rotate hQ i ⟨k - 1, by omega⟩ hi_lt hRi hRlast hi_ord hQ.2.1
    have hIQ' : univ.image Q'.y = I := (epRotate_image_y Q i ⟨k - 1, by omega⟩ hi_lt hRi hRlast).trans hIQ
    obtain ⟨_, _, _, _, hOQ⟩ := epPath_counting hcardB hF hS (by omega) (le_refl _) Q hQ hno_top
    obtain ⟨_, _, _, _, hOQ'⟩ := epPath_counting hcardB hF hS (by omega) (le_refl _) Q' hQ' hno_top
    have hH_Q_eq : epPathD R Q ∩ epPathE R Q = {p} := by
      ext r; simp only [mem_singleton]
      exact ⟨fun hr => Q.hx ((hno_ord Q hQ hIQ r hr).trans hp.symm), fun h => h ▸ hpH⟩
    have hM_Q_eq : (epPathD R Q ∩ epPathE R Q).biUnion (fun r => epExtNbhd R Q (Q.x r)) =
        epExtNbhd R Q none := by rw [hH_Q_eq, Finset.singleton_biUnion, hp]
    rw [hM_Q_eq] at hOQ
    have hC_eq : epExtNbhd R Q' none = epExtNbhd R Q none := by
      unfold epExtNbhd; rw [hIQ', hIQ]
    have hM_Q'_sub : (epPathD R Q' ∩ epPathE R Q').biUnion (fun r => epExtNbhd R Q' (Q'.x r)) ⊆
        epExtNbhd R Q none := by
      intro w hw; obtain ⟨r, hr, hwr⟩ := mem_biUnion.mp hw
      rw [hno_ord Q' hQ' hIQ' r hr, hC_eq] at hwr; exact hwr
    have hA'_eq : epExtNbhd R Q' (Q'.x ⟨0, by omega⟩) = epExtNbhd R Q (Q.x i) := by
      unfold epExtNbhd; rw [hIQ', hIQ, epRotate_x0]
    have hB'_eq : epExtNbhd R Q' (Q'.x ⟨k - 1, by omega⟩) = epExtNbhd R Q (Q.x ⟨k - 1, by omega⟩) := by
      unfold epExtNbhd; rw [hIQ', hIQ, epRotate_xl]
    have hdisjAB := epDisjoint_ext_ends Q hQ.2.2.1 hQ.2.2.2 hno_top
    have hdisjAC : Disjoint (epExtNbhd R Q (Q.x ⟨0, by omega⟩)) (epExtNbhd R Q none) := by
      rw [← hp]; exact epExtNbhd_disjoint_of_DE Q hQ.2.2.1 hQ.2.2.2 hno_top
        (epPathD_zero_mem (by omega : 1 ≤ k - 1) Q) (mem_inter.mp hpH).2 (mem_filter.mp (mem_inter.mp hpH).2).2.1
    have hdisjA'B : Disjoint (epExtNbhd R Q (Q.x i)) (epExtNbhd R Q (Q.x ⟨k - 1, by omega⟩)) := by
      rw [← hA'_eq, ← hB'_eq]; exact epDisjoint_ext_ends Q' hQ'.2.2.1 hQ'.2.2.2 hno_top
    have hsub : epExtNbhd R Q (Q.x ⟨0, by omega⟩) ⊆ epExtNbhd R Q (Q.x i) := by
      intro w hwA
      have hwO : w ∈ univ \ univ.image Q'.y := by
        rw [hIQ', ← hIQ, hOQ]; exact mem_union_left _ (mem_union_left _ hwA)
      rw [hOQ'] at hwO
      rcases mem_union.mp hwO with hwAB' | hwM'
      · rcases mem_union.mp hwAB' with hwA' | hwB'
        · rwa [hA'_eq] at hwA'
        · rw [hB'_eq] at hwB'; exact (Finset.disjoint_left.mp hdisjAB hwA hwB').elim
      · exact (Finset.disjoint_left.mp hdisjAC hwA (hM_Q'_sub hwM')).elim
    refine ⟨hsub, fun hip => Finset.Subset.antisymm ?_ hsub⟩
    have hdisjA'C : Disjoint (epExtNbhd R Q (Q.x i)) (epExtNbhd R Q none) := by
      rw [← hp]; exact epExtNbhd_disjoint_of_DE Q hQ.2.2.1 hQ.2.2.2 hno_top hiD (mem_inter.mp hpH).2 hip
    intro w hwA'
    have hwO : w ∈ univ \ univ.image Q.y := sdiff_subset_sdiff (subset_univ _) (Subset.refl _) hwA'
    rw [hOQ] at hwO
    rcases mem_union.mp hwO with hwAB | hwC
    · rcases mem_union.mp hwAB with hwA | hwB
      · exact hwA
      · exact (Finset.disjoint_left.mp hdisjA'B hwA' hwB).elim
    · exact (Finset.disjoint_left.mp hdisjA'C hwA' hwC).elim
  -- Step 2: Every `i ∈ D(Q)` satisfies `i.val ≤ p.val`.
  have hOrd_D : ∀ (Q : EpPath R (k - 1)) (hQ : IsGoodPath S Q) (hIQ : univ.image Q.y = I)
      (p : Fin ((k - 1) + 1)) (hp : Q.x p = none) (hpH : p ∈ epPathD R Q ∩ epPathE R Q)
      (i : Fin ((k - 1) + 1)) (hiD : i ∈ epPathD R Q), i.val ≤ p.val := by
    intro Q hQ hIQ p hp hpH i hiD
    by_contra hgt
    have hip : p.val < i.val := by omega
    have hi_ord : Q.x i ≠ none := fun h => by
      have := congrArg Fin.val (Q.hx (h.trans hp.symm)); omega
    have hE_non : (epPathE R Q).Nonempty := ⟨p, (mem_inter.mp hpH).2⟩
    let j0 := (epPathE R Q).min' hE_non
    have hj0_E : j0 ∈ epPathE R Q := min'_mem _ hE_non
    have hj0_le_p : j0.val ≤ p.val := min'_le _ p (mem_inter.mp hpH).2
    have hj0_pos : 0 < j0.val := (mem_filter.mp hj0_E).2.1
    let jm1 : Fin ((k - 1) + 1) := ⟨j0.val - 1, by omega⟩
    have hjm1_notE : jm1 ∉ epPathE R Q := fun h => by
      have hle := min'_le (epPathE R Q) jm1 h; change j0.val ≤ j0.val - 1 at hle; omega
    obtain ⟨hDE_Q, _, _, _, _⟩ := epPath_counting hcardB hF hS (by omega) (le_refl _) Q hQ hno_top
    have hjm1_D : jm1 ∈ epPathD R Q := by
      have hmem : jm1 ∈ epPathD R Q ∪ epPathE R Q := by rw [hDE_Q]; exact mem_univ _
      rcases mem_union.mp hmem with hD | hE
      · exact hD
      · exact (hjm1_notE hE).elim
    have hjm1_ord : Q.x jm1 ≠ none := fun h => by
      have := congrArg Fin.val (Q.hx (h.trans hp.symm)); dsimp only [jm1] at this; omega
    have hExt_jm1 : epExtNbhd R Q (Q.x jm1) = epExtNbhd R Q (Q.x ⟨0, by omega⟩) :=
      (hSub_D Q hQ hIQ p hp hpH jm1 hjm1_D hjm1_ord).2 (by dsimp only [jm1]; omega)
    have hA_sub_i : epExtNbhd R Q (Q.x ⟨0, by omega⟩) ⊆ epExtNbhd R Q (Q.x i) :=
      (hSub_D Q hQ hIQ p hp hpH i hiD hi_ord).1
    have hi_lt : i.val < k - 1 := (mem_filter.mp hiD).2.1
    have hRi := (mem_filter.mp hiD).2.2
    have hRlast := (mem_filter.mp (epPathE_last_mem (by omega : 1 ≤ k - 1) Q)).2.2
    let Q' := epRotate Q i ⟨k - 1, by omega⟩ hi_lt hRi hRlast
    have hQ' : IsGoodPath S Q' := isGoodPath_rotate hQ i ⟨k - 1, by omega⟩ hi_lt hRi hRlast hi_ord hQ.2.1
    have hI' : univ.image Q'.y = univ.image Q.y := epRotate_image_y Q i ⟨k - 1, by omega⟩ hi_lt hRi hRlast
    let r0 : Fin ((k - 1) + 1) := ⟨i.val - j0.val + 1, by omega⟩
    have hr0_x : Q'.x r0 = Q.x jm1 := by
      dsimp only [Q', epRotate, epRotX, r0, jm1]
      rw [dite_eq_left (by omega : i.val - j0.val + 1 ≤ i.val)]
      congr 1; exact Fin.ext (by dsimp only; omega)
    have hr0_E : r0 ∈ epPathE R Q' := by
      refine mem_filter.mpr ⟨mem_univ _, by dsimp only [r0]; omega, ?_⟩
      have hxl' : Q'.x ⟨k - 1, by omega⟩ = Q.x ⟨k - 1, by omega⟩ :=
        epRotate_xl Q i ⟨k - 1, by omega⟩ hi_lt hRi hRlast
      have hy' : Q'.y ⟨r0.val - 1, by omega⟩ = Q.y ⟨j0.val - 1, by omega⟩ := by
        dsimp only [Q', epRotate, epRotY, r0]
        rw [dite_eq_left (by omega : i.val - j0.val + 1 - 1 < i.val)]
        congr 1; exact Fin.ext (by dsimp only; omega)
      rw [hxl', hy']; exact (mem_filter.mp hj0_E).2.2
    have hdisj := epExtNbhd_disjoint_of_DE Q' hQ'.2.2.1 hQ'.2.2.2 hno_top
      (epPathD_zero_mem (by omega : 1 ≤ k - 1) Q') hr0_E (by dsimp only [r0]; omega)
    have hx0' : epExtNbhd R Q' (Q'.x ⟨0, by omega⟩) = epExtNbhd R Q (Q.x i) := by
      unfold epExtNbhd; rw [hI', epRotate_x0]
    have hxr0' : epExtNbhd R Q' (Q'.x r0) = epExtNbhd R Q (Q.x ⟨0, by omega⟩) := by
      unfold epExtNbhd; rw [hI', hr0_x]; exact hExt_jm1
    rw [hx0', hxr0'] at hdisj
    have hAge := epExtNbhd_card_ge hF hS Q hQ.2.2.2 (Q.x ⟨0, Nat.zero_lt_succ _⟩)
    change k - (k - 1) ≤ (epExtNbhd R Q (Q.x ⟨0, Nat.zero_lt_succ _⟩)).card at hAge
    have hApos : 0 < (epExtNbhd R Q (Q.x ⟨0, Nat.zero_lt_succ _⟩)).card := by omega
    obtain ⟨w, hwA⟩ := card_pos.mp hApos
    exact Finset.disjoint_left.mp hdisj (hA_sub_i hwA) hwA
  -- Step 3: Conclude both `D` and `E` descriptions via `hOrd_D` and `epReverse`.
  intro Q hQ hIQ p hp hpH
  obtain ⟨hDE_Q, _, _, _, _⟩ := epPath_counting hcardB hF hS (by omega) (le_refl _) Q hQ hno_top
  have hOrd_E : ∀ j ∈ epPathE R Q, p.val ≤ j.val := by
    intro j hjE
    let Qr := epReverse Q
    let pr : Fin ((k - 1) + 1) := ⟨(k - 1) - p.val, by omega⟩
    let jr : Fin ((k - 1) + 1) := ⟨(k - 1) - j.val, by omega⟩
    have hpr_back : (⟨(k - 1) - pr.val, by omega⟩ : Fin ((k - 1) + 1)) = p := Fin.ext (by dsimp only [pr]; omega)
    have hjr_back : (⟨(k - 1) - jr.val, by omega⟩ : Fin ((k - 1) + 1)) = j := Fin.ext (by dsimp only [jr]; omega)
    have hpr_eq : Qr.x pr = none := by dsimp only [Qr, epReverse]; rw [hpr_back]; exact hp
    have hprH : pr ∈ epPathD R Qr ∩ epPathE R Qr :=
      mem_inter.mpr ⟨(epReverse_mem_D_iff Q pr).mpr (hpr_back ▸ (mem_inter.mp hpH).2),
        (epReverse_mem_E_iff Q pr).mpr (hpr_back ▸ (mem_inter.mp hpH).1)⟩
    have hjrD : jr ∈ epPathD R Qr := (epReverse_mem_D_iff Q jr).mpr (hjr_back ▸ hjE)
    have hle := hOrd_D Qr (isGoodPath_reverse hQ) ((epReverse_image_y Q).trans hIQ) pr hpr_eq hprH jr hjrD
    dsimp only [pr, jr] at hle; omega
  refine ⟨fun i hiD hip => (hSub_D Q hQ hIQ p hp hpH i hiD (fun h => by
      have := congrArg Fin.val (Q.hx (h.trans hp.symm)); omega)).2 hip, ?_, ?_⟩
  · intro r
    constructor
    · exact hOrd_D Q hQ hIQ p hp hpH r
    · intro hle
      by_cases hEq : r.val = p.val
      · exact Fin.ext hEq ▸ (mem_inter.mp hpH).1
      · have hmem : r ∈ epPathD R Q ∪ epPathE R Q := by rw [hDE_Q]; exact mem_univ _
        rcases mem_union.mp hmem with hD | hE
        · exact hD
        · have := hOrd_E r hE; omega
  · intro r
    constructor
    · exact hOrd_E r
    · intro hge
      by_cases hEq : r.val = p.val
      · exact Fin.ext hEq ▸ (mem_inter.mp hpH).2
      · have hmem : r ∈ epPathD R Q ∪ epPathE R Q := by rw [hDE_Q]; exact mem_univ _
        rcases mem_union.mp hmem with hD | hE
        · have := hOrd_D Q hQ hIQ p hp hpH r hD; omega
        · exact hE

omit [Fintype α] [DecidableEq α] in
/-- Left-side neighbourhood characterization for Case 2 (`i < p`). -/
private lemma special_common_nbhd_left {k : ℕ} (hk : 4 ≤ k)
    (hcardB : Fintype.card β = 2 * k - 1)
    {F : α → Finset β} (hF : ∀ a : α, (F a).card = k)
    {S : Finset β} (hS : S.card = k - 1)
    (hno : ¬ HasBipCycle (augRel F S) k)
    (P0 : EpPath (augRel F S) (k - 1)) (hP0 : IsGoodPath S P0)
    (hno_ord : ∀ Q : EpPath (augRel F S) (k - 1), IsGoodPath S Q → univ.image Q.y = univ.image P0.y →
      ∀ r ∈ epPathD (augRel F S) Q ∩ epPathE (augRel F S) Q, Q.x r = none)
    (p : Fin ((k - 1) + 1)) (hp : P0.x p = none) (hp_pos : 0 < p.val) (hp_lt : p.val < k - 1)
    (hpH : p ∈ epPathD (augRel F S) P0 ∩ epPathE (augRel F S) P0)
    (i : Fin ((k - 1) + 1)) (hip : i.val < p.val) (a : α) (hi_eq : P0.x i = some a) :
    ∀ y : β, y ∈ F a ↔
      y ∈ epExtNbhd (augRel F S) P0 (P0.x ⟨0, Nat.zero_lt_succ _⟩) ∪
          (univ.filter fun t : Fin (k - 1) => t.val < p.val - 1).image P0.y ∨
      y = P0.y ⟨p.val - 1, by omega⟩ ∨ y = P0.y ⟨p.val, hp_lt⟩ := by
  let R := augRel F S
  have hno_top := no_good_cycle_top hk hno
  let I := univ.image P0.y
  let A := epExtNbhd R P0 (P0.x ⟨0, Nat.zero_lt_succ _⟩)
  let B := epExtNbhd R P0 (P0.x ⟨k - 1, Nat.lt_succ_self _⟩)
  let C := epExtNbhd R P0 none
  have hstruct := special_common_structure hk hcardB hF hS hno I hno_ord
  obtain ⟨hExt_L, hD_iff, _⟩ := hstruct P0 hP0 rfl p hp hpH
  obtain ⟨_, _, _, _, hO_0⟩ := epPath_counting hcardB hF hS (by omega) (le_refl _) P0 hP0 hno_top
  have hH_0_eq : epPathD R P0 ∩ epPathE R P0 = {p} := by
    ext r; simp only [mem_singleton]
    exact ⟨fun hr => P0.hx ((hno_ord P0 hP0 rfl r hr).trans hp.symm), fun h => h ▸ hpH⟩
  rw [hH_0_eq, Finset.singleton_biUnion, hp] at hO_0
  have hC_pos : 0 < C.card := by
    have hCge := epExtNbhd_card_ge hF hS P0 hP0.2.2.2 none
    change k - (k - 1) ≤ C.card at hCge; omega
  have hdisjAC : Disjoint A C := by
    rw [show C = epExtNbhd R P0 (P0.x p) from by rw [hp]]
    exact epExtNbhd_disjoint_of_DE P0 hP0.2.2.1 hP0.2.2.2 hno_top
      (epPathD_zero_mem (by omega : 1 ≤ k - 1) P0) (mem_inter.mp hpH).2 hp_pos
  have hdisjBC : Disjoint B C := by
    rw [show C = epExtNbhd R P0 (P0.x p) from by rw [hp]]
    exact (epExtNbhd_disjoint_of_DE P0 hP0.2.2.1 hP0.2.2.2 hno_top
      (mem_inter.mp hpH).1 (epPathE_last_mem (by omega : 1 ≤ k - 1) P0) hp_lt).symm
  have hiD : i ∈ epPathD R P0 := (hD_iff i).mpr (by omega)
  have hi_lt : i.val < k - 1 := by omega
  have hRi := (mem_filter.mp hiD).2.2
  have hRlast := (mem_filter.mp (epPathE_last_mem (by omega : 1 ≤ k - 1) P0)).2.2
  let Q := epRotate P0 i ⟨k - 1, by omega⟩ hi_lt hRi hRlast
  have hQ : IsGoodPath S Q := isGoodPath_rotate hP0 i ⟨k - 1, by omega⟩ hi_lt hRi hRlast
    (by rw [hi_eq]; exact Option.some_ne_none a) hP0.2.1
  have hIQ : univ.image Q.y = I := epRotate_image_y P0 i ⟨k - 1, by omega⟩ hi_lt hRi hRlast
  have hQx0 : Q.x ⟨0, by omega⟩ = some a := by rw [epRotate_x0, hi_eq]
  have hQxp : Q.x p = none := by
    dsimp only [Q, epRotate, epRotX]
    rw [dite_eq_right (by omega : ¬ (p.val ≤ i.val)), dite_eq_left hp_lt]; exact hp
  have hExtA : epExtNbhd R Q (Q.x ⟨0, by omega⟩) = A := by
    unfold epExtNbhd; rw [hIQ, epRotate_x0]; exact hExt_L i hiD hip
  have hExtB : epExtNbhd R Q (Q.x ⟨k - 1, by omega⟩) = B := by
    unfold epExtNbhd; rw [hIQ, epRotate_xl]; rfl
  obtain ⟨_, _, _, _, hOQ⟩ := epPath_counting hcardB hF hS (by omega) (le_refl _) Q hQ hno_top
  have hQpH : p ∈ epPathD R Q ∩ epPathE R Q := by
    by_contra hnot
    have hemp : epPathD R Q ∩ epPathE R Q = ∅ := by
      rw [eq_empty_iff_forall_notMem]; intro r hr
      have hrp : r = p := Q.hx ((hno_ord Q hQ hIQ r hr).trans hQxp.symm)
      exact hnot (hrp ▸ hr)
    rw [hemp, biUnion_empty, union_empty, hExtA, hExtB, hIQ] at hOQ
    obtain ⟨c, hc⟩ := card_pos.mp hC_pos
    have hcO : c ∈ univ \ I := by rw [hO_0]; exact mem_union_right _ hc
    rw [hOQ] at hcO
    rcases mem_union.mp hcO with hcA | hcB
    · exact Finset.disjoint_left.mp hdisjAC hcA hc
    · exact Finset.disjoint_left.mp hdisjBC hcB hc
  have hDQ_iff := (hstruct Q hQ hIQ p hQxp hQpH).2.1
  let IL : Finset β := (univ.filter fun t : Fin (k - 1) => t.val < p.val - 1).image P0.y
  have hIL_sub : IL ⊆ I := image_subset_image (subset_univ _)
  intro y
  by_cases hyI : y ∈ I
  · obtain ⟨t, _, rfl⟩ := mem_image.mp hyI
    let t' : Fin (k - 1) := epRotY (k - 1) i.val (k - 1) (by omega) (le_refl _) t
    have ht_eq : Q.y t' = P0.y t := by dsimp only [Q, epRotate, t']; rw [epRotY_invol hi_lt (le_refl _)]
    have ht'_le_iff : t'.val ≤ p.val ↔ t.val ≤ p.val := by
      dsimp only [t', epRotY]
      by_cases h1 : t.val < i.val
      · rw [dite_eq_left h1]; dsimp only; omega
      · rw [dite_eq_right h1, dite_eq_left t.isLt]
    have hR_iff : R (some a) (P0.y t) ↔ t.val ≤ p.val := by
      rw [← hQx0, ← ht_eq]
      have hmem : (⟨t'.val, by omega⟩ : Fin ((k - 1) + 1)) ∈ epPathD R Q ↔ R (Q.x ⟨0, by omega⟩) (Q.y t') := by
        rw [epPathD, Finset.mem_filter]; simp only [mem_univ, true_and]
        exact ⟨fun ⟨_, hR⟩ => hR, fun hR => ⟨t'.isLt, hR⟩⟩
      rw [← hmem, hDQ_iff, ht'_le_iff]
    change R (some a) (P0.y t) ↔ _
    rw [hR_iff]
    constructor
    · intro htp
      by_cases h1 : t.val = p.val - 1
      · right; left; congr 1; exact Fin.ext h1
      · by_cases h2 : t.val = p.val
        · right; right; congr 1; exact Fin.ext h2
        · left; exact mem_union_right _ (mem_image.mpr ⟨t, mem_filter.mpr ⟨mem_univ _, by omega⟩, rfl⟩)
    · rintro (hEL | hz1 | hz2)
      · rcases mem_union.mp hEL with hA | hIL
        · exact ((mem_sdiff.mp hA).2 (mem_image.mpr ⟨t, mem_univ _, rfl⟩)).elim
        · obtain ⟨u, hu, heq⟩ := mem_image.mp hIL
          have := congrArg Fin.val (P0.hy heq); have := (mem_filter.mp hu).2; omega
      · have := congrArg Fin.val (P0.hy hz1); dsimp only at this; omega
      · have := congrArg Fin.val (P0.hy hz2); dsimp only at this; omega
  · constructor
    · intro hyF
      have hmem : y ∈ epExtNbhd R P0 (P0.x i) := mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, hi_eq ▸ hyF⟩, hyI⟩
      rw [hExt_L i hiD hip] at hmem; exact Or.inl (mem_union_left _ hmem)
    · rintro (hEL | rfl | rfl)
      · rcases mem_union.mp hEL with hA | hIL
        · rw [← hExt_L i hiD hip] at hA
          have h1 := (mem_filter.mp (mem_sdiff.mp hA).1).2; rwa [hi_eq] at h1
        · exact (hyI (hIL_sub hIL)).elim
      · exact (hyI (mem_image.mpr ⟨⟨p.val - 1, by omega⟩, mem_univ _, rfl⟩)).elim
      · exact (hyI (mem_image.mpr ⟨⟨p.val, hp_lt⟩, mem_univ _, rfl⟩)).elim

omit [Fintype α] [DecidableEq α] in
/-- Right-side neighbourhood characterization for Case 2 (`p < j`). -/
private lemma special_common_nbhd_right {k : ℕ} (hk : 4 ≤ k)
    (hcardB : Fintype.card β = 2 * k - 1)
    {F : α → Finset β} (hF : ∀ a : α, (F a).card = k)
    {S : Finset β} (hS : S.card = k - 1)
    (hno : ¬ HasBipCycle (augRel F S) k)
    (P0 : EpPath (augRel F S) (k - 1)) (hP0 : IsGoodPath S P0)
    (hno_ord : ∀ Q : EpPath (augRel F S) (k - 1), IsGoodPath S Q → univ.image Q.y = univ.image P0.y →
      ∀ r ∈ epPathD (augRel F S) Q ∩ epPathE (augRel F S) Q, Q.x r = none)
    (p : Fin ((k - 1) + 1)) (hp : P0.x p = none) (hp_pos : 0 < p.val) (hp_lt : p.val < k - 1)
    (hpH : p ∈ epPathD (augRel F S) P0 ∩ epPathE (augRel F S) P0)
    (j : Fin ((k - 1) + 1)) (hpj : p.val < j.val) (a : α) (hj_eq : P0.x j = some a) :
    ∀ y : β, y ∈ F a ↔
      y ∈ epExtNbhd (augRel F S) P0 (P0.x ⟨k - 1, Nat.lt_succ_self _⟩) ∪
          (univ.filter fun t : Fin (k - 1) => p.val < t.val).image P0.y ∨
      y = P0.y ⟨p.val - 1, by omega⟩ ∨ y = P0.y ⟨p.val, hp_lt⟩ := by
  let R := augRel F S
  have hno_top := no_good_cycle_top hk hno
  let I := univ.image P0.y
  let A := epExtNbhd R P0 (P0.x ⟨0, Nat.zero_lt_succ _⟩)
  let B := epExtNbhd R P0 (P0.x ⟨k - 1, Nat.lt_succ_self _⟩)
  let C := epExtNbhd R P0 none
  have hstruct := special_common_structure hk hcardB hF hS hno I hno_ord
  obtain ⟨_, _, hE_iff⟩ := hstruct P0 hP0 rfl p hp hpH
  obtain ⟨_, _, _, _, hO_0⟩ := epPath_counting hcardB hF hS (by omega) (le_refl _) P0 hP0 hno_top
  have hH_0_eq : epPathD R P0 ∩ epPathE R P0 = {p} := by
    ext r; simp only [mem_singleton]
    exact ⟨fun hr => P0.hx ((hno_ord P0 hP0 rfl r hr).trans hp.symm), fun h => h ▸ hpH⟩
  rw [hH_0_eq, Finset.singleton_biUnion, hp] at hO_0
  have hC_pos : 0 < C.card := by
    have hCge := epExtNbhd_card_ge hF hS P0 hP0.2.2.2 none
    change k - (k - 1) ≤ C.card at hCge; omega
  have hdisjAC : Disjoint A C := by
    rw [show C = epExtNbhd R P0 (P0.x p) from by rw [hp]]
    exact epExtNbhd_disjoint_of_DE P0 hP0.2.2.1 hP0.2.2.2 hno_top
      (epPathD_zero_mem (by omega : 1 ≤ k - 1) P0) (mem_inter.mp hpH).2 hp_pos
  have hdisjBC : Disjoint B C := by
    rw [show C = epExtNbhd R P0 (P0.x p) from by rw [hp]]
    exact (epExtNbhd_disjoint_of_DE P0 hP0.2.2.1 hP0.2.2.2 hno_top
      (mem_inter.mp hpH).1 (epPathE_last_mem (by omega : 1 ≤ k - 1) P0) hp_lt).symm
  have hjE : j ∈ epPathE R P0 := (hE_iff j).mpr (by omega)
  have hExt_R : epExtNbhd R P0 (P0.x j) = B := by
    let Pr := epReverse P0
    let pr : Fin ((k - 1) + 1) := ⟨(k - 1) - p.val, by omega⟩
    let jr : Fin ((k - 1) + 1) := ⟨(k - 1) - j.val, by omega⟩
    have hpr_back : (⟨(k - 1) - pr.val, by omega⟩ : Fin ((k - 1) + 1)) = p := Fin.ext (by dsimp only [pr]; omega)
    have hjr_back : (⟨(k - 1) - jr.val, by omega⟩ : Fin ((k - 1) + 1)) = j := Fin.ext (by dsimp only [jr]; omega)
    have hprH : pr ∈ epPathD R Pr ∩ epPathE R Pr :=
      mem_inter.mpr ⟨(epReverse_mem_D_iff P0 pr).mpr (hpr_back ▸ (mem_inter.mp hpH).2),
        (epReverse_mem_E_iff P0 pr).mpr (hpr_back ▸ (mem_inter.mp hpH).1)⟩
    have hjrD : jr ∈ epPathD R Pr := (epReverse_mem_D_iff P0 jr).mpr (hjr_back ▸ hjE)
    have h1 := (hstruct Pr (isGoodPath_reverse hP0) (epReverse_image_y P0) pr
      (by dsimp only [Pr, epReverse]; rw [hpr_back]; exact hp) hprH).1 jr hjrD (by dsimp only [jr, pr]; omega)
    have hxj : Pr.x jr = P0.x j := by dsimp only [Pr, epReverse]; rw [hjr_back]
    have hx0 : Pr.x ⟨0, by omega⟩ = P0.x ⟨k - 1, by omega⟩ := by dsimp only [Pr, epReverse]; congr 1
    rw [hxj, hx0] at h1
    unfold epExtNbhd at h1 ⊢
    rw [epReverse_image_y] at h1
    exact h1
  have hj_pos : 0 < j.val := by omega
  have hRj := (mem_filter.mp hjE).2.2
  have hR0 := (mem_filter.mp (epPathD_zero_mem (by omega : 1 ≤ k - 1) P0)).2.2
  let Q := epRotate P0 ⟨0, by omega⟩ j hj_pos hR0 hRj
  have hQ : IsGoodPath S Q := isGoodPath_rotate hP0 ⟨0, by omega⟩ j hj_pos hR0 hRj hP0.1
    (by rw [hj_eq]; exact Option.some_ne_none a)
  have hIQ : univ.image Q.y = I := epRotate_image_y P0 ⟨0, by omega⟩ j hj_pos hR0 hRj
  have hQxl : Q.x ⟨k - 1, by omega⟩ = some a := by rw [epRotate_xl, hj_eq]
  have hQxp : Q.x p = none := by
    dsimp only [Q, epRotate, epRotX]
    rw [dite_eq_right (by omega : ¬ (p.val ≤ 0)), dite_eq_left hpj]; exact hp
  have hExtA : epExtNbhd R Q (Q.x ⟨0, by omega⟩) = A := by
    unfold epExtNbhd; rw [hIQ, epRotate_x0]; rfl
  have hExtB : epExtNbhd R Q (Q.x ⟨k - 1, by omega⟩) = B := by
    unfold epExtNbhd; rw [hIQ, epRotate_xl]; exact hExt_R
  obtain ⟨_, _, _, _, hOQ⟩ := epPath_counting hcardB hF hS (by omega) (le_refl _) Q hQ hno_top
  have hQpH : p ∈ epPathD R Q ∩ epPathE R Q := by
    by_contra hnot
    have hemp : epPathD R Q ∩ epPathE R Q = ∅ := by
      rw [eq_empty_iff_forall_notMem]; intro r hr
      have hrp : r = p := Q.hx ((hno_ord Q hQ hIQ r hr).trans hQxp.symm)
      exact hnot (hrp ▸ hr)
    rw [hemp, biUnion_empty, union_empty, hExtA, hExtB, hIQ] at hOQ
    obtain ⟨c, hc⟩ := card_pos.mp hC_pos
    have hcO : c ∈ univ \ I := by rw [hO_0]; exact mem_union_right _ hc
    rw [hOQ] at hcO
    rcases mem_union.mp hcO with hcA | hcB
    · exact Finset.disjoint_left.mp hdisjAC hcA hc
    · exact Finset.disjoint_left.mp hdisjBC hcB hc
  have hEQ_iff := (hstruct Q hQ hIQ p hQxp hQpH).2.2
  let IR : Finset β := (univ.filter fun t : Fin (k - 1) => p.val < t.val).image P0.y
  have hIR_sub : IR ⊆ I := image_subset_image (subset_univ _)
  intro y
  by_cases hyI : y ∈ I
  · obtain ⟨t, _, rfl⟩ := mem_image.mp hyI
    let t' : Fin (k - 1) := epRotY (k - 1) 0 j.val (Nat.zero_le _) (by omega) t
    have ht_eq : Q.y t' = P0.y t := by dsimp only [Q, epRotate, t']; rw [epRotY_invol hj_pos (by omega)]
    have ht'_ge_iff : p.val - 1 ≤ t'.val ↔ p.val - 1 ≤ t.val := by
      dsimp only [t', epRotY]
      rw [dite_eq_right (by omega : ¬ (t.val < 0))]
      by_cases h2 : t.val < j.val
      · rw [dite_eq_left h2]
      · rw [dite_eq_right h2]; dsimp only; omega
    have hR_iff : R (some a) (P0.y t) ↔ p.val - 1 ≤ t.val := by
      rw [← hQxl, ← ht_eq]
      have hmem : (⟨t'.val + 1, by omega⟩ : Fin ((k - 1) + 1)) ∈ epPathE R Q ↔
          R (Q.x ⟨k - 1, by omega⟩) (Q.y t') := by
        rw [epPathE, Finset.mem_filter]; simp only [mem_univ, true_and]
        constructor
        · rintro ⟨_, hR⟩; convert hR using 2; exact Fin.ext (by dsimp only; omega)
        · intro hR; refine ⟨by omega, ?_⟩; convert hR using 2; exact Fin.ext (by dsimp only; omega)
      rw [← hmem, hEQ_iff]
      dsimp only
      have : p.val ≤ t'.val + 1 ↔ p.val - 1 ≤ t'.val := by omega
      rw [this, ht'_ge_iff]
    change R (some a) (P0.y t) ↔ _
    rw [hR_iff]
    constructor
    · intro hpt
      by_cases h1 : t.val = p.val - 1
      · right; left; congr 1; exact Fin.ext h1
      · by_cases h2 : t.val = p.val
        · right; right; congr 1; exact Fin.ext h2
        · left; exact mem_union_right _ (mem_image.mpr ⟨t, mem_filter.mpr ⟨mem_univ _, by omega⟩, rfl⟩)
    · rintro (hER | hz1 | hz2)
      · rcases mem_union.mp hER with hB | hIR
        · exact ((mem_sdiff.mp hB).2 (mem_image.mpr ⟨t, mem_univ _, rfl⟩)).elim
        · obtain ⟨u, hu, heq⟩ := mem_image.mp hIR
          have := congrArg Fin.val (P0.hy heq); have := (mem_filter.mp hu).2; omega
      · have := congrArg Fin.val (P0.hy hz1); dsimp only at this; omega
      · have := congrArg Fin.val (P0.hy hz2); dsimp only at this; omega
  · constructor
    · intro hyF
      have hmem : y ∈ epExtNbhd R P0 (P0.x j) := mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, hj_eq ▸ hyF⟩, hyI⟩
      rw [hExt_R] at hmem; exact Or.inl (mem_union_left _ hmem)
    · rintro (hER | rfl | rfl)
      · rcases mem_union.mp hER with hB | hIR
        · change y ∈ B at hB
          rw [← hExt_R] at hB
          have h1 := (mem_filter.mp (mem_sdiff.mp hB).1).2; rwa [hj_eq] at h1
        · exact (hyI (hIR_sub hIR)).elim
      · exact (hyI (mem_image.mpr ⟨⟨p.val - 1, by omega⟩, mem_univ _, rfl⟩)).elim
      · exact (hyI (mem_image.mpr ⟨⟨p.val, hp_lt⟩, mem_univ _, rfl⟩)).elim

/-- **Case 2 (`ALLK_HOSTS_COMPLETE.md` §2):** When only `none` can be common on spanning good paths
    with label set `I`, and `none` is common on `P0`, the ordinary rows split into two nonempty
    classes whose neighbourhoods share two labels `Q.y (p - 1), Q.y p`, yielding a `k`-clique. -/
private lemma good_path_case_special_common {k : ℕ} (hk : 4 ≤ k)
    (hcardA : Fintype.card α = k - 1) (hcardB : Fintype.card β = 2 * k - 1)
    {F : α → Finset β} (hF : ∀ a : α, (F a).card = k)
    {S : Finset β} (hS : S.card = k - 1)
    (hno : ¬ HasBipCycle (augRel F S) k)
    (P0 : EpPath (augRel F S) (k - 1)) (hP0 : IsGoodPath S P0)
    (hno_ord : ∀ Q : EpPath (augRel F S) (k - 1), IsGoodPath S Q → univ.image Q.y = univ.image P0.y →
      ∀ r ∈ epPathD (augRel F S) Q ∩ epPathE (augRel F S) Q, Q.x r = none)
    (hcom : (epPathD (augRel F S) P0 ∩ epPathE (augRel F S) P0).Nonempty) :
    ∃ K : Finset β, K.card = k ∧ ∀ u ∈ K, ∀ v ∈ K, u ≠ v → EndAdj F u v := by
  let R := augRel F S
  have hno_top := no_good_cycle_top hk hno
  let I := univ.image P0.y
  obtain ⟨p, hpH⟩ := hcom
  have hp : P0.x p = none := hno_ord P0 hP0 rfl p hpH
  have hp_pos : 0 < p.val := (mem_filter.mp (mem_inter.mp hpH).2).2.1
  have hp_lt : p.val < k - 1 := (mem_filter.mp (mem_inter.mp hpH).1).2.1
  have hstruct := special_common_structure hk hcardB hF hS hno I hno_ord
  obtain ⟨_, hD_iff, hE_iff⟩ := hstruct P0 hP0 rfl p hp hpH
  obtain ⟨_, hAD_0, hBE_0, _, _⟩ := epPath_counting hcardB hF hS (by omega) (le_refl _) P0 hP0 hno_top
  let A := epExtNbhd R P0 (P0.x ⟨0, Nat.zero_lt_succ _⟩)
  let B := epExtNbhd R P0 (P0.x ⟨k - 1, Nat.lt_succ_self _⟩)
  change A.card + (epPathD R P0).card = k at hAD_0
  change B.card + (epPathE R P0).card = k at hBE_0
  have hdisjAB := epDisjoint_ext_ends P0 hP0.2.2.1 hP0.2.2.2 hno_top
  have hD_card : (epPathD R P0).card = p.val + 1 := by
    have hbij : (epPathD R P0).card = (Finset.range (p.val + 1)).card := by
      refine card_bij (fun r _ => r.val) ?_ ?_ ?_
      · intro r hr; exact mem_range.mpr (by have := (hD_iff r).mp hr; omega)
      · intro r1 _ r2 _ h; exact Fin.ext h
      · intro m hm; exact ⟨⟨m, by have := mem_range.mp hm; omega⟩, (hD_iff _).mpr (by have := mem_range.mp hm; dsimp only; omega), rfl⟩
    rw [hbij, card_range]
  have hE_card : (epPathE R P0).card = k - p.val := by
    have hbij : (epPathE R P0).card = (Finset.range (k - p.val)).card := by
      refine card_bij (fun r _ => r.val - p.val) ?_ ?_ ?_
      · intro r hr; exact mem_range.mpr (by have := (hE_iff r).mp hr; omega)
      · intro r1 hr1 r2 hr2 h
        have h1 := (hE_iff r1).mp hr1; have h2 := (hE_iff r2).mp hr2; exact Fin.ext (by omega)
      · intro m hm
        exact ⟨⟨m + p.val, by have := mem_range.mp hm; omega⟩,
          (hE_iff _).mpr (by dsimp only; omega), by dsimp only; omega⟩
    rw [hbij, card_range]
  have hA_card : A.card = k - 1 - p.val := by omega
  have hB_card : B.card = p.val := by omega
  let z1 : β := P0.y ⟨p.val - 1, by omega⟩
  let z2 : β := P0.y ⟨p.val, hp_lt⟩
  have hz12 : z1 ≠ z2 := fun h => by have := congrArg Fin.val (P0.hy h); dsimp only at this; omega
  let IL : Finset β := (univ.filter fun t : Fin (k - 1) => t.val < p.val - 1).image P0.y
  let IR : Finset β := (univ.filter fun t : Fin (k - 1) => p.val < t.val).image P0.y
  let EL : Finset β := A ∪ IL
  let ER : Finset β := B ∪ IR
  have hIL_card : IL.card = p.val - 1 := by
    rw [card_image_of_injective _ P0.hy]
    have hbij : (univ.filter fun t : Fin (k - 1) => t.val < p.val - 1).card = (Finset.range (p.val - 1)).card := by
      refine card_bij (fun t _ => t.val) ?_ ?_ ?_
      · intro t ht; exact mem_range.mpr (mem_filter.mp ht).2
      · intro t1 _ t2 _ h; exact Fin.ext h
      · intro m hm; exact ⟨⟨m, by have := mem_range.mp hm; omega⟩, mem_filter.mpr ⟨mem_univ _, mem_range.mp hm⟩, rfl⟩
    rw [hbij, card_range]
  have hIR_card : IR.card = k - 2 - p.val := by
    rw [card_image_of_injective _ P0.hy]
    have hbij : (univ.filter fun t : Fin (k - 1) => p.val < t.val).card = (Finset.range (k - 2 - p.val)).card := by
      refine card_bij (fun t _ => t.val - (p.val + 1)) ?_ ?_ ?_
      · intro t ht; exact mem_range.mpr (by have := (mem_filter.mp ht).2; omega)
      · intro t1 ht1 t2 ht2 h
        have h1 := (mem_filter.mp ht1).2; have h2 := (mem_filter.mp ht2).2; exact Fin.ext (by omega)
      · intro m hm; exact ⟨⟨m + p.val + 1, by have := mem_range.mp hm; omega⟩,
          mem_filter.mpr ⟨mem_univ _, by dsimp only; omega⟩, by dsimp only; omega⟩
    rw [hbij, card_range]
  have hA_disj_I : Disjoint A I := disjoint_sdiff_self_left
  have hB_disj_I : Disjoint B I := disjoint_sdiff_self_left
  have hIL_sub : IL ⊆ I := image_subset_image (subset_univ _)
  have hIR_sub : IR ⊆ I := image_subset_image (subset_univ _)
  have hEL_card : EL.card = k - 2 := by
    rw [card_union_of_disjoint (Disjoint.mono_right hIL_sub hA_disj_I), hA_card, hIL_card]; omega
  have hER_card : ER.card = k - 2 := by
    rw [card_union_of_disjoint (Disjoint.mono_right hIR_sub hB_disj_I), hB_card, hIR_card]; omega
  have hIL_disj_IR : Disjoint IL IR := by
    rw [Finset.disjoint_left]; intro w hw1 hw2
    obtain ⟨t1, ht1, rfl⟩ := mem_image.mp hw1
    obtain ⟨t2, ht2, heq⟩ := mem_image.mp hw2
    have h1 := congrArg Fin.val (P0.hy heq)
    have := (mem_filter.mp ht1).2; have := (mem_filter.mp ht2).2; omega
  have hE_disj : Disjoint EL ER :=
    disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨hdisjAB, Disjoint.mono_right hIR_sub hA_disj_I⟩,
      disjoint_union_right.mpr ⟨(Disjoint.mono_right hIL_sub hB_disj_I).symm, hIL_disj_IR⟩⟩
  have hz1_notEL : z1 ∉ EL := fun h => by
    rcases mem_union.mp h with hA | hL
    · exact (mem_sdiff.mp hA).2 (mem_image.mpr ⟨⟨p.val - 1, by omega⟩, mem_univ _, rfl⟩)
    · obtain ⟨t, ht, heq⟩ := mem_image.mp hL
      have := congrArg Fin.val (P0.hy heq); dsimp only at this; have := (mem_filter.mp ht).2; omega
  have hz1_notER : z1 ∉ ER := fun h => by
    rcases mem_union.mp h with hB | hR
    · exact (mem_sdiff.mp hB).2 (mem_image.mpr ⟨⟨p.val - 1, by omega⟩, mem_univ _, rfl⟩)
    · obtain ⟨t, ht, heq⟩ := mem_image.mp hR
      have := congrArg Fin.val (P0.hy heq); dsimp only at this; have := (mem_filter.mp ht).2; omega
  have hz2_notEL : z2 ∉ EL := fun h => by
    rcases mem_union.mp h with hA | hL
    · exact (mem_sdiff.mp hA).2 (mem_image.mpr ⟨⟨p.val, hp_lt⟩, mem_univ _, rfl⟩)
    · obtain ⟨t, ht, heq⟩ := mem_image.mp hL
      have := congrArg Fin.val (P0.hy heq); dsimp only at this; have := (mem_filter.mp ht).2; omega
  have hz2_notER : z2 ∉ ER := fun h => by
    rcases mem_union.mp h with hB | hR
    · exact (mem_sdiff.mp hB).2 (mem_image.mpr ⟨⟨p.val, hp_lt⟩, mem_univ _, rfl⟩)
    · obtain ⟨t, ht, heq⟩ := mem_image.mp hR
      have := congrArg Fin.val (P0.hy heq); dsimp only at this; have := (mem_filter.mp ht).2; omega
  have hcardO : Fintype.card (Option α) = k := by rw [Fintype.card_option, hcardA]; omega
  have hP0_surj : Function.Surjective P0.x :=
    (Finite.injective_iff_surjective_of_equiv (Fintype.equivOfCardEq (by rw [Fintype.card_fin, hcardO]; omega))).mp P0.hx
  let XL : Finset α := univ.filter fun a : α => ∃ i : Fin ((k - 1) + 1), i.val < p.val ∧ P0.x i = some a
  let XR : Finset α := univ.filter fun a : α => ∃ j : Fin ((k - 1) + 1), p.val < j.val ∧ P0.x j = some a
  have hX_disj : Disjoint XL XR := by
    rw [Finset.disjoint_left]; intro a haL haR
    obtain ⟨i, hip, hi⟩ := (mem_filter.mp haL).2
    obtain ⟨j, hpj, hj⟩ := (mem_filter.mp haR).2
    have := congrArg Fin.val (P0.hx (hi.trans hj.symm)); omega
  have hX_un : XL ∪ XR = univ := by
    ext a; simp only [XL, XR, mem_union, mem_filter, mem_univ, true_and, iff_true]
    obtain ⟨r, hr⟩ := hP0_surj (some a)
    have hr_ne : r ≠ p := fun h => Option.some_ne_none a (hr.symm.trans (h ▸ hp))
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hr_ne) with hlt | hgt
    · exact Or.inl ⟨r, hlt, hr⟩
    · exact Or.inr ⟨r, hgt, hr⟩
  have hXL_pos : 1 ≤ XL.card := by
    cases h0 : P0.x ⟨0, by omega⟩ with
    | none => exact (hP0.1 h0).elim
    | some a => exact card_pos.mpr ⟨a, mem_filter.mpr ⟨mem_univ _, ⟨0, by omega⟩, by dsimp only; omega, h0⟩⟩
  have hXR_pos : 1 ≤ XR.card := by
    cases hl : P0.x ⟨k - 1, by omega⟩ with
    | none => exact (hP0.2.1 hl).elim
    | some a => exact card_pos.mpr ⟨a, mem_filter.mpr ⟨mem_univ _, ⟨k - 1, by omega⟩, by dsimp only; omega, hl⟩⟩
  have hFL : ∀ a ∈ XL, ∀ y, y ∈ F a ↔ y ∈ EL ∨ y = z1 ∨ y = z2 := by
    intro a ha y
    obtain ⟨i, hip, hi_eq⟩ := (mem_filter.mp ha).2
    exact special_common_nbhd_left hk hcardB hF hS hno P0 hP0 hno_ord p hp hp_pos hp_lt hpH i hip a hi_eq y
  have hFR : ∀ a ∈ XR, ∀ y, y ∈ F a ↔ y ∈ ER ∨ y = z1 ∨ y = z2 := by
    intro a ha y
    obtain ⟨j, hpj, hj_eq⟩ := (mem_filter.mp ha).2
    exact special_common_nbhd_right hk hcardB hF hS hno P0 hP0 hno_ord p hp hp_pos hp_lt hpH j hpj a hj_eq y
  have hX_sum : XL.card + XR.card = k - 1 := by
    rw [← card_union_of_disjoint hX_disj, hX_un, card_univ, hcardA]
  by_cases hXL2 : 2 ≤ XL.card
  · exact clique_of_two_types_two_common hk hcardA XL XR EL ER z1 z2 hX_disj hX_un hXL2 hXR_pos
      hEL_card hER_card hE_disj hz12 hz1_notEL hz1_notER hz2_notEL hz2_notER hFL hFR
  · have hXR2 : 2 ≤ XR.card := by omega
    exact clique_of_two_types_two_common hk hcardA XR XL ER EL z1 z2 hX_disj.symm
      (by rw [union_comm]; exact hX_un) hXR2 hXL_pos hER_card hEL_card hE_disj.symm
      hz12 hz1_notER hz1_notEL hz2_notER hz2_notEL hFR hFL

/-- **Case 3 (`ALLK_HOSTS_COMPLETE.md` §2):** When no spanning good path with label set `I` has any
    common position (`D ∩ E = ∅`), the ordinary rows split into two nonempty wings meeting in a
    single shared label `z`. -/
private lemma good_path_case_no_common {k : ℕ} (hk : 4 ≤ k)
    (hcardA : Fintype.card α = k - 1) (hcardB : Fintype.card β = 2 * k - 1)
    {F : α → Finset β} (hF : ∀ a : α, (F a).card = k)
    {S : Finset β} (hS : S.card = k - 1)
    (hno : ¬ HasBipCycle (augRel F S) k)
    (P0 : EpPath (augRel F S) (k - 1)) (hP0 : IsGoodPath S P0)
    (hnone : ∀ Q : EpPath (augRel F S) (k - 1), IsGoodPath S Q → univ.image Q.y = univ.image P0.y →
      epPathD (augRel F S) Q ∩ epPathE (augRel F S) Q = ∅) :
    ∃ (Y1 Y2 : Finset β) (z : β) (X1 X2 : Finset α),
      Y1.card = k - 1 ∧ Y2.card = k - 1 ∧ Disjoint Y1 Y2 ∧ z ∉ Y1 ∧ z ∉ Y2 ∧
      Disjoint X1 X2 ∧ X1 ∪ X2 = univ ∧ X1.Nonempty ∧ X2.Nonempty ∧
      (∀ i ∈ X1, F i = insert z Y1) ∧ (∀ i ∈ X2, F i = insert z Y2) := by
  let R := augRel F S
  have hno_top := no_good_cycle_top hk hno
  let I := univ.image P0.y
  -- External sets of ordinary `D`-rows and `E`-rows equal `A(Q)` and `B(Q)`.
  have hExt_D : ∀ (Q : EpPath R (k - 1)) (_hQ : IsGoodPath S Q) (_hIQ : univ.image Q.y = I)
      (i : Fin ((k - 1) + 1)) (_hiD : i ∈ epPathD R Q) (_hi_ord : Q.x i ≠ none),
      epExtNbhd R Q (Q.x i) = epExtNbhd R Q (Q.x ⟨0, by omega⟩) := by
    intro Q hQ hIQ i hiD hi_ord
    have hi_lt : i.val < k - 1 := (mem_filter.mp hiD).2.1
    have hRi := (mem_filter.mp hiD).2.2
    have hRlast := (mem_filter.mp (epPathE_last_mem (by omega : 1 ≤ k - 1) Q)).2.2
    let Q' := epRotate Q i ⟨k - 1, by omega⟩ hi_lt hRi hRlast
    have hQ' : IsGoodPath S Q' := isGoodPath_rotate hQ i ⟨k - 1, by omega⟩ hi_lt hRi hRlast hi_ord hQ.2.1
    have hIQ' : univ.image Q'.y = I := (epRotate_image_y Q i ⟨k - 1, by omega⟩ hi_lt hRi hRlast).trans hIQ
    obtain ⟨_, _, _, _, hOQ⟩ := epPath_counting hcardB hF hS (by omega) (le_refl _) Q hQ hno_top
    obtain ⟨_, _, _, _, hOQ'⟩ := epPath_counting hcardB hF hS (by omega) (le_refl _) Q' hQ' hno_top
    rw [hnone Q hQ hIQ, biUnion_empty, union_empty] at hOQ
    rw [hnone Q' hQ' hIQ', biUnion_empty, union_empty] at hOQ'
    change univ \ univ.image Q.y = epExtNbhd R Q (Q.x ⟨0, by omega⟩) ∪ epExtNbhd R Q (Q.x ⟨k - 1, by omega⟩) at hOQ
    change univ \ univ.image Q'.y = epExtNbhd R Q' (Q'.x ⟨0, by omega⟩) ∪ epExtNbhd R Q' (Q'.x ⟨k - 1, by omega⟩) at hOQ'
    have hdisjQ := epDisjoint_ext_ends Q hQ.2.2.1 hQ.2.2.2 hno_top
    have hdisjQ' := epDisjoint_ext_ends Q' hQ'.2.2.1 hQ'.2.2.2 hno_top
    have hA_eq : epExtNbhd R Q' (Q'.x ⟨0, by omega⟩) = epExtNbhd R Q (Q.x i) := by
      unfold epExtNbhd; rw [hIQ', hIQ, epRotate_x0]
    have hB_eq : epExtNbhd R Q' (Q'.x ⟨k - 1, by omega⟩) = epExtNbhd R Q (Q.x ⟨k - 1, by omega⟩) := by
      unfold epExtNbhd; rw [hIQ', hIQ, epRotate_xl]
    have hun_eq : epExtNbhd R Q (Q.x i) ∪ epExtNbhd R Q (Q.x ⟨k - 1, by omega⟩) =
        epExtNbhd R Q (Q.x ⟨0, by omega⟩) ∪ epExtNbhd R Q (Q.x ⟨k - 1, by omega⟩) :=
      calc epExtNbhd R Q (Q.x i) ∪ epExtNbhd R Q (Q.x ⟨k - 1, by omega⟩)
          = epExtNbhd R Q' (Q'.x ⟨0, by omega⟩) ∪ epExtNbhd R Q' (Q'.x ⟨k - 1, by omega⟩) := by rw [hA_eq, hB_eq]
        _ = univ \ univ.image Q'.y := hOQ'.symm
        _ = univ \ univ.image Q.y := by rw [hIQ', hIQ]
        _ = epExtNbhd R Q (Q.x ⟨0, by omega⟩) ∪ epExtNbhd R Q (Q.x ⟨k - 1, by omega⟩) := hOQ
    have hdisj' : Disjoint (epExtNbhd R Q (Q.x i)) (epExtNbhd R Q (Q.x ⟨k - 1, by omega⟩)) := by
      rw [← hA_eq, ← hB_eq]; exact hdisjQ'
    ext w; constructor
    · intro hw
      have h1 : w ∈ epExtNbhd R Q (Q.x ⟨0, by omega⟩) ∪ epExtNbhd R Q (Q.x ⟨k - 1, by omega⟩) := by
        rw [← hun_eq]; exact mem_union_left _ hw
      rcases mem_union.mp h1 with hA | hB
      · exact hA
      · exact (Finset.disjoint_left.mp hdisj' hw hB).elim
    · intro hw
      have h1 : w ∈ epExtNbhd R Q (Q.x i) ∪ epExtNbhd R Q (Q.x ⟨k - 1, by omega⟩) := by
        rw [hun_eq]; exact mem_union_left _ hw
      rcases mem_union.mp h1 with hi | hB
      · exact hi
      · exact (Finset.disjoint_left.mp hdisjQ hw hB).elim
  have hExt_E : ∀ (Q : EpPath R (k - 1)) (_hQ : IsGoodPath S Q) (_hIQ : univ.image Q.y = I)
      (j : Fin ((k - 1) + 1)) (_hjE : j ∈ epPathE R Q) (_hj_ord : Q.x j ≠ none),
      epExtNbhd R Q (Q.x j) = epExtNbhd R Q (Q.x ⟨k - 1, by omega⟩) := by
    intro Q hQ hIQ j hjE hj_ord
    let Qr := epReverse Q
    let jr : Fin ((k - 1) + 1) := ⟨(k - 1) - j.val, by omega⟩
    have hjr_back : (⟨(k - 1) - jr.val, by omega⟩ : Fin ((k - 1) + 1)) = j := Fin.ext (by dsimp only [jr]; omega)
    have h1 := hExt_D Qr (isGoodPath_reverse hQ) ((epReverse_image_y Q).trans hIQ) jr
      ((epReverse_mem_D_iff Q jr).mpr (hjr_back ▸ hjE))
      (by dsimp only [Qr, epReverse]; rw [hjr_back]; exact hj_ord)
    have hxj : Qr.x jr = Q.x j := by dsimp only [Qr, epReverse]; rw [hjr_back]
    have hx0 : Qr.x ⟨0, by omega⟩ = Q.x ⟨k - 1, by omega⟩ := by
      dsimp only [Qr, epReverse]; congr 1
    rw [hxj, hx0] at h1
    unfold epExtNbhd at h1 ⊢
    rw [epReverse_image_y] at h1
    exact h1
  -- Even for `none`, `r ∈ D(Q) → extNbhd ⊆ A(Q)` and `r ∈ E(Q) → extNbhd ⊆ B(Q)`.
  have hSub_D_any : ∀ (Q : EpPath R (k - 1)) (hQ : IsGoodPath S Q) (hIQ : univ.image Q.y = I)
      (r : Fin ((k - 1) + 1)), r ∈ epPathD R Q → epExtNbhd R Q (Q.x r) ⊆ epExtNbhd R Q (Q.x ⟨0, by omega⟩) := by
    intro Q hQ hIQ r hrD
    obtain ⟨_, _, _, _, hOQ⟩ := epPath_counting hcardB hF hS (by omega) (le_refl _) Q hQ hno_top
    rw [hnone Q hQ hIQ, biUnion_empty, union_empty] at hOQ
    have hdisj := epExtNbhd_disjoint_of_DE Q hQ.2.2.1 hQ.2.2.2 hno_top hrD
      (epPathE_last_mem (by omega : 1 ≤ k - 1) Q) (mem_filter.mp hrD).2.1
    intro w hw
    have hwO : w ∈ univ \ univ.image Q.y := sdiff_subset_sdiff (subset_univ _) (Subset.refl _) hw
    rw [hOQ] at hwO
    rcases mem_union.mp hwO with hA | hB
    · exact hA
    · exact (Finset.disjoint_left.mp hdisj hw hB).elim
  have hSub_E_any : ∀ (Q : EpPath R (k - 1)) (hQ : IsGoodPath S Q) (hIQ : univ.image Q.y = I)
      (r : Fin ((k - 1) + 1)), r ∈ epPathE R Q → epExtNbhd R Q (Q.x r) ⊆ epExtNbhd R Q (Q.x ⟨k - 1, by omega⟩) := by
    intro Q hQ hIQ r hrE
    obtain ⟨_, _, _, _, hOQ⟩ := epPath_counting hcardB hF hS (by omega) (le_refl _) Q hQ hno_top
    rw [hnone Q hQ hIQ, biUnion_empty, union_empty] at hOQ
    have hdisj := epExtNbhd_disjoint_of_DE Q hQ.2.2.1 hQ.2.2.2 hno_top
      (epPathD_zero_mem (by omega : 1 ≤ k - 1) Q) hrE (mem_filter.mp hrE).2.1
    intro w hw
    have hwO : w ∈ univ \ univ.image Q.y := sdiff_subset_sdiff (subset_univ _) (Subset.refl _) hw
    rw [hOQ] at hwO
    rcases mem_union.mp hwO with hA | hB
    · exact (Finset.disjoint_left.mp hdisj hA hw).elim
    · exact hB
  -- No inversion: first for ordinary `i ∈ D(Q)`, then for all `i ∈ D(Q)`.
  have hD_lt_E_ord : ∀ (Q : EpPath R (k - 1)) (hQ : IsGoodPath S Q) (hIQ : univ.image Q.y = I)
      (i j : Fin ((k - 1) + 1)), i ∈ epPathD R Q → Q.x i ≠ none → j ∈ epPathE R Q → i.val < j.val := by
    intro Q hQ hIQ i j hiD hi_ord hjE
    by_contra hge
    let j0 := (epPathE R Q).min' ⟨j, hjE⟩
    have hj0_E : j0 ∈ epPathE R Q := min'_mem _ ⟨j, hjE⟩
    have hj0_le : j0.val ≤ j.val := min'_le _ j hjE
    have hj0_pos : 0 < j0.val := (mem_filter.mp hj0_E).2.1
    have hj0_ne_i : j0 ≠ i := fun h => by
      have hmem : j0 ∈ epPathD R Q ∩ epPathE R Q := mem_inter.mpr ⟨h ▸ hiD, hj0_E⟩
      rw [hnone Q hQ hIQ] at hmem; exact notMem_empty _ hmem
    have hj0_lt_i : j0.val < i.val := by have := Fin.val_ne_of_ne hj0_ne_i; omega
    let jm1 : Fin ((k - 1) + 1) := ⟨j0.val - 1, by omega⟩
    have hjm1_notE : jm1 ∉ epPathE R Q := fun h => by
      have hle := min'_le (epPathE R Q) jm1 h; change j0.val ≤ j0.val - 1 at hle; omega
    obtain ⟨hDE_Q, _, _, _, _⟩ := epPath_counting hcardB hF hS (by omega) (le_refl _) Q hQ hno_top
    have hjm1_D : jm1 ∈ epPathD R Q := by
      have hmem : jm1 ∈ epPathD R Q ∪ epPathE R Q := by rw [hDE_Q]; exact mem_univ _
      rcases mem_union.mp hmem with hD | hE
      · exact hD
      · exact (hjm1_notE hE).elim
    have hi_lt : i.val < k - 1 := (mem_filter.mp hiD).2.1
    have hRi := (mem_filter.mp hiD).2.2
    have hRlast := (mem_filter.mp (epPathE_last_mem (by omega : 1 ≤ k - 1) Q)).2.2
    let Q' := epRotate Q i ⟨k - 1, by omega⟩ hi_lt hRi hRlast
    have hQ' : IsGoodPath S Q' := isGoodPath_rotate hQ i ⟨k - 1, by omega⟩ hi_lt hRi hRlast hi_ord hQ.2.1
    have hIQ' : univ.image Q'.y = I := (epRotate_image_y Q i ⟨k - 1, by omega⟩ hi_lt hRi hRlast).trans hIQ
    let r0 : Fin ((k - 1) + 1) := ⟨i.val - j0.val + 1, by omega⟩
    have hr0_x : Q'.x r0 = Q.x jm1 := by
      dsimp only [Q', epRotate, epRotX, r0, jm1]
      rw [dite_eq_left (by omega : i.val - j0.val + 1 ≤ i.val)]
      congr 1; exact Fin.ext (by dsimp only; omega)
    have hr0_E : r0 ∈ epPathE R Q' := by
      refine mem_filter.mpr ⟨mem_univ _, by dsimp only [r0]; omega, ?_⟩
      have hxl' : Q'.x ⟨k - 1, by omega⟩ = Q.x ⟨k - 1, by omega⟩ :=
        epRotate_xl Q i ⟨k - 1, by omega⟩ hi_lt hRi hRlast
      have hy' : Q'.y ⟨r0.val - 1, by omega⟩ = Q.y ⟨j0.val - 1, by omega⟩ := by
        dsimp only [Q', epRotate, epRotY, r0]
        rw [dite_eq_left (by omega : i.val - j0.val + 1 - 1 < i.val)]
        congr 1; exact Fin.ext (by dsimp only; omega)
      rw [hxl', hy']; exact (mem_filter.mp hj0_E).2.2
    have hsubA : epExtNbhd R Q (Q.x jm1) ⊆ epExtNbhd R Q (Q.x ⟨0, by omega⟩) :=
      hSub_D_any Q hQ hIQ jm1 hjm1_D
    have hsubB : epExtNbhd R Q (Q.x jm1) ⊆ epExtNbhd R Q (Q.x ⟨k - 1, by omega⟩) := by
      have h1 := hSub_E_any Q' hQ' hIQ' r0 hr0_E
      unfold epExtNbhd at h1 ⊢
      rw [hIQ', ← hIQ, hr0_x, epRotate_xl] at h1; exact h1
    have hge_jm1 := epExtNbhd_card_ge hF hS Q hQ.2.2.2 (Q.x jm1)
    change k - (k - 1) ≤ (epExtNbhd R Q (Q.x jm1)).card at hge_jm1
    obtain ⟨w, hw⟩ := card_pos.mp (by omega : 0 < (epExtNbhd R Q (Q.x jm1)).card)
    exact Finset.disjoint_left.mp (epDisjoint_ext_ends Q hQ.2.2.1 hQ.2.2.2 hno_top) (hsubA hw) (hsubB hw)
  have hD_lt_E : ∀ (Q : EpPath R (k - 1)) (hQ : IsGoodPath S Q) (hIQ : univ.image Q.y = I)
      (i j : Fin ((k - 1) + 1)), i ∈ epPathD R Q → j ∈ epPathE R Q → i.val < j.val := by
    intro Q hQ hIQ i j hiD hjE
    by_cases hi_ord : Q.x i ≠ none
    · exact hD_lt_E_ord Q hQ hIQ i j hiD hi_ord hjE
    · have hi_none : Q.x i = none := not_not.mp hi_ord
      have hij_ne : i ≠ j := fun h => by
        have hmem : i ∈ epPathD R Q ∩ epPathE R Q := mem_inter.mpr ⟨hiD, h ▸ hjE⟩
        rw [hnone Q hQ hIQ] at hmem; exact notMem_empty _ hmem
      have hj_ord : Q.x j ≠ none := fun h => hij_ne (Q.hx (hi_none.trans h.symm))
      let Qr := epReverse Q
      let ir : Fin ((k - 1) + 1) := ⟨(k - 1) - j.val, by omega⟩
      let jr : Fin ((k - 1) + 1) := ⟨(k - 1) - i.val, by omega⟩
      have hir_back : (⟨(k - 1) - ir.val, by omega⟩ : Fin ((k - 1) + 1)) = j := Fin.ext (by dsimp only [ir]; omega)
      have hjr_back : (⟨(k - 1) - jr.val, by omega⟩ : Fin ((k - 1) + 1)) = i := Fin.ext (by dsimp only [jr]; omega)
      have hlt := hD_lt_E_ord Qr (isGoodPath_reverse hQ) ((epReverse_image_y Q).trans hIQ) ir jr
        ((epReverse_mem_D_iff Q ir).mpr (hir_back ▸ hjE))
        (by dsimp only [Qr, epReverse]; rw [hir_back]; exact hj_ord)
        ((epReverse_mem_E_iff Q jr).mpr (hjr_back ▸ hiD))
      dsimp only [ir, jr] at hlt; omega
  have hD_prefix : ∀ (Q : EpPath R (k - 1)) (hQ : IsGoodPath S Q) (hIQ : univ.image Q.y = I)
      (r : Fin ((k - 1) + 1)), r ∈ epPathD R Q ↔ r.val < (epPathD R Q).card := by
    intro Q hQ hIQ r
    obtain ⟨hDE_Q, _, _, _, _⟩ := epPath_counting hcardB hF hS (by omega) (le_refl _) Q hQ hno_top
    have hD_eq : epPathD R Q = univ.filter (fun t : Fin ((k - 1) + 1) => t.val < (epPathD R Q).card) := by
      have hsub : epPathD R Q ⊆ univ.filter (fun t : Fin ((k - 1) + 1) => t.val < (epPathD R Q).card) := by
        intro t ht
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        by_contra hge
        have hlt_sub : univ.filter (fun u : Fin ((k - 1) + 1) => u.val ≤ t.val) ⊆ epPathD R Q := by
          intro u hu
          have hule : u.val ≤ t.val := (mem_filter.mp hu).2
          have hu_in : u ∈ epPathD R Q ∪ epPathE R Q := by rw [hDE_Q]; exact mem_univ _
          rcases mem_union.mp hu_in with hD | hE
          · exact hD
          · have := hD_lt_E Q hQ hIQ t u ht hE; omega
        have hcard_le := card_le_card hlt_sub
        have hcard_pref : (univ.filter (fun u : Fin ((k - 1) + 1) => u.val ≤ t.val)).card = t.val + 1 := by
          have hbij : (univ.filter (fun u : Fin ((k - 1) + 1) => u.val ≤ t.val)).card =
              (Finset.range (t.val + 1)).card := by
            refine card_bij (fun u _ => u.val) ?_ ?_ ?_
            · intro u hu; exact mem_range.mpr (by have := (mem_filter.mp hu).2; omega)
            · intro u1 _ u2 _ h; exact Fin.ext h
            · intro m hm; exact ⟨⟨m, by have := mem_range.mp hm; omega⟩,
                mem_filter.mpr ⟨mem_univ _, by have := mem_range.mp hm; dsimp only; omega⟩, rfl⟩
          rw [hbij, card_range]
        omega
      refine eq_of_subset_of_card_le hsub ?_
      have hD_le : (epPathD R Q).card ≤ (k - 1) + 1 := by
        calc (epPathD R Q).card ≤ (univ : Finset (Fin ((k - 1) + 1))).card := card_le_univ _
          _ = (k - 1) + 1 := by rw [card_univ, Fintype.card_fin]
      have hbij : (univ.filter (fun t : Fin ((k - 1) + 1) => t.val < (epPathD R Q).card)).card =
          (Finset.range (epPathD R Q).card).card := by
        refine card_bij (fun t _ => t.val) ?_ ?_ ?_
        · intro t ht; exact mem_range.mpr (mem_filter.mp ht).2
        · intro t1 _ t2 _ h; exact Fin.ext h
        · intro m hm; exact ⟨⟨m, by have := mem_range.mp hm; omega⟩, mem_filter.mpr ⟨mem_univ _, mem_range.mp hm⟩, rfl⟩
      rw [hbij, card_range]
    conv_lhs => rw [hD_eq]
    simp
  have hE_suffix : ∀ (Q : EpPath R (k - 1)) (hQ : IsGoodPath S Q) (hIQ : univ.image Q.y = I)
      (r : Fin ((k - 1) + 1)), r ∈ epPathE R Q ↔ (epPathD R Q).card ≤ r.val := by
    intro Q hQ hIQ r
    obtain ⟨hDE_Q, _, _, _, _⟩ := epPath_counting hcardB hF hS (by omega) (le_refl _) Q hQ hno_top
    have hdisj := Finset.disjoint_iff_inter_eq_empty.mpr (hnone Q hQ hIQ)
    constructor
    · intro hrE; have := Finset.disjoint_right.mp hdisj hrE; rw [hD_prefix Q hQ hIQ r] at this; omega
    · intro hge
      have hrNotD : r ∉ epPathD R Q := by rw [hD_prefix Q hQ hIQ r]; omega
      have hmem : r ∈ epPathD R Q ∪ epPathE R Q := by rw [hDE_Q]; exact mem_univ _
      rcases mem_union.mp hmem with hD | hE
      · exact (hrNotD hD).elim
      · exact hE
  -- Assemble the two wings from `P0`.
  obtain ⟨hDE_0, hAD_0, hBE_0, _, hO_0⟩ := epPath_counting hcardB hF hS (by omega) (le_refl _) P0 hP0 hno_top
  change (epExtNbhd R P0 (P0.x ⟨0, by omega⟩)).card + (epPathD R P0).card = k at hAD_0
  change (epExtNbhd R P0 (P0.x ⟨k - 1, by omega⟩)).card + (epPathE R P0).card = k at hBE_0
  rw [hnone P0 hP0 rfl, biUnion_empty, union_empty] at hO_0
  let b := (epPathD R P0).card
  have hb_pos : 1 ≤ b := card_pos.mpr ⟨_, epPathD_zero_mem (by omega : 1 ≤ k - 1) P0⟩
  have hb_le : b ≤ k - 1 := by
    rw [show b = (epPathD R P0).card from rfl, epPathD_card_eq]
    calc _ ≤ (univ.image P0.y).card := card_le_card inter_subset_right
      _ = k - 1 := by rw [card_image_of_injective _ P0.hy, card_univ, Fintype.card_fin]
  let z : β := P0.y ⟨b - 1, by omega⟩
  let I1 : Finset β := (univ.filter fun t : Fin (k - 1) => t.val < b - 1).image P0.y
  let I2 : Finset β := (univ.filter fun t : Fin (k - 1) => b ≤ t.val).image P0.y
  let Y1 : Finset β := epExtNbhd R P0 (P0.x ⟨0, by omega⟩) ∪ I1
  let Y2 : Finset β := epExtNbhd R P0 (P0.x ⟨k - 1, by omega⟩) ∪ I2
  let X1 : Finset α := univ.filter fun a : α => ∃ i ∈ epPathD R P0, P0.x i = some a
  let X2 : Finset α := univ.filter fun a : α => ∃ j ∈ epPathE R P0, P0.x j = some a
  have hcardO : Fintype.card (Option α) = k := by rw [Fintype.card_option, hcardA]; omega
  have hP0_surj : Function.Surjective P0.x :=
    (Finite.injective_iff_surjective_of_equiv (Fintype.equivOfCardEq (by rw [Fintype.card_fin, hcardO]; omega))).mp P0.hx
  have hI1_card : I1.card = b - 1 := by
    rw [card_image_of_injective _ P0.hy]
    have hbij : (univ.filter fun t : Fin (k - 1) => t.val < b - 1).card = (Finset.range (b - 1)).card := by
      refine card_bij (fun t _ => t.val) ?_ ?_ ?_
      · intro t ht; exact mem_range.mpr (mem_filter.mp ht).2
      · intro t1 _ t2 _ h; exact Fin.ext h
      · intro m hm; exact ⟨⟨m, by have := mem_range.mp hm; omega⟩, mem_filter.mpr ⟨mem_univ _, mem_range.mp hm⟩, rfl⟩
    rw [hbij, card_range]
  have hI2_card : I2.card = k - 1 - b := by
    rw [card_image_of_injective _ P0.hy]
    have hbij : (univ.filter fun t : Fin (k - 1) => b ≤ t.val).card = (Finset.range (k - 1 - b)).card := by
      refine card_bij (fun t _ => t.val - b) ?_ ?_ ?_
      · intro t ht; exact mem_range.mpr (by have := (mem_filter.mp ht).2; omega)
      · intro t1 ht1 t2 ht2 h
        have h1 := (mem_filter.mp ht1).2; have h2 := (mem_filter.mp ht2).2; exact Fin.ext (by omega)
      · intro m hm; exact ⟨⟨m + b, by have := mem_range.mp hm; omega⟩,
          mem_filter.mpr ⟨mem_univ _, by dsimp only; omega⟩, by dsimp only; omega⟩
    rw [hbij, card_range]
  have hA_disj_I : Disjoint (epExtNbhd R P0 (P0.x ⟨0, by omega⟩)) I := disjoint_sdiff_self_left
  have hB_disj_I : Disjoint (epExtNbhd R P0 (P0.x ⟨k - 1, by omega⟩)) I := disjoint_sdiff_self_left
  have hI1_sub : I1 ⊆ I := image_subset_image (subset_univ _)
  have hI2_sub : I2 ⊆ I := image_subset_image (subset_univ _)
  have hY1_card : Y1.card = k - 1 := by
    rw [card_union_of_disjoint (Disjoint.mono_right hI1_sub hA_disj_I), hI1_card]; omega
  have hE_card : (epPathE R P0).card = k - b := by
    have hcu := card_union_add_card_inter (epPathD R P0) (epPathE R P0)
    rw [hDE_0, hnone P0 hP0 rfl, card_univ, Fintype.card_fin, card_empty] at hcu; omega
  have hY2_card : Y2.card = k - 1 := by
    rw [card_union_of_disjoint (Disjoint.mono_right hI2_sub hB_disj_I), hI2_card]; omega
  have hI1_disj_I2 : Disjoint I1 I2 := by
    rw [Finset.disjoint_left]; intro w hw1 hw2
    obtain ⟨t1, ht1, rfl⟩ := mem_image.mp hw1
    obtain ⟨t2, ht2, heq⟩ := mem_image.mp hw2
    have := congrArg Fin.val (P0.hy heq); have := (mem_filter.mp ht1).2; have := (mem_filter.mp ht2).2; omega
  have hY1_disj_Y2 : Disjoint Y1 Y2 :=
    disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨epDisjoint_ext_ends P0 hP0.2.2.1 hP0.2.2.2 hno_top,
      Disjoint.mono_right hI2_sub hA_disj_I⟩,
      disjoint_union_right.mpr ⟨(Disjoint.mono_right hI1_sub hB_disj_I).symm, hI1_disj_I2⟩⟩
  have hz_not_Y1 : z ∉ Y1 := fun h => by
    rcases mem_union.mp h with hA | h1
    · exact (mem_sdiff.mp hA).2 (mem_image.mpr ⟨⟨b - 1, by omega⟩, mem_univ _, rfl⟩)
    · obtain ⟨t, ht, heq⟩ := mem_image.mp h1
      have := congrArg Fin.val (P0.hy heq); dsimp only at this; have := (mem_filter.mp ht).2; omega
  have hz_not_Y2 : z ∉ Y2 := fun h => by
    rcases mem_union.mp h with hB | h2
    · exact (mem_sdiff.mp hB).2 (mem_image.mpr ⟨⟨b - 1, by omega⟩, mem_univ _, rfl⟩)
    · obtain ⟨t, ht, heq⟩ := mem_image.mp h2
      have := congrArg Fin.val (P0.hy heq); dsimp only at this; have := (mem_filter.mp ht).2; omega
  have hX1_disj_X2 : Disjoint X1 X2 := by
    rw [Finset.disjoint_left]; intro a ha1 ha2
    obtain ⟨i, hiD, hi⟩ := (mem_filter.mp ha1).2
    obtain ⟨j, hjE, hj⟩ := (mem_filter.mp ha2).2
    have hij := P0.hx (hi.trans hj.symm)
    have hmem : j ∈ epPathD R P0 ∩ epPathE R P0 := mem_inter.mpr ⟨hij ▸ hiD, hjE⟩
    rw [hnone P0 hP0 rfl] at hmem; exact notMem_empty _ hmem
  have hX_union : X1 ∪ X2 = univ := by
    ext a; simp only [X1, X2, mem_union, mem_filter, mem_univ, true_and, iff_true]
    obtain ⟨r, hr⟩ := hP0_surj (some a)
    have hmem : r ∈ epPathD R P0 ∪ epPathE R P0 := by rw [hDE_0]; exact mem_univ _
    rcases mem_union.mp hmem with hD | hE
    · exact Or.inl ⟨r, hD, hr⟩
    · exact Or.inr ⟨r, hE, hr⟩
  have hX1_non : X1.Nonempty := by
    cases h0 : P0.x ⟨0, by omega⟩ with
    | none => exact (hP0.1 h0).elim
    | some a => exact ⟨a, mem_filter.mpr ⟨mem_univ _, ⟨0, by omega⟩, epPathD_zero_mem (by omega) P0, h0⟩⟩
  have hX2_non : X2.Nonempty := by
    cases hl : P0.x ⟨k - 1, by omega⟩ with
    | none => exact (hP0.2.1 hl).elim
    | some a => exact ⟨a, mem_filter.mpr ⟨mem_univ _, ⟨k - 1, by omega⟩, epPathE_last_mem (by omega) P0, hl⟩⟩
  refine ⟨Y1, Y2, z, X1, X2, hY1_card, hY2_card, hY1_disj_Y2, hz_not_Y1, hz_not_Y2,
    hX1_disj_X2, hX_union, hX1_non, hX2_non, ?_, ?_⟩
  · intro a ha1; ext y; rw [mem_insert]
    obtain ⟨i, hiD, hi_eq⟩ := (mem_filter.mp ha1).2
    have hi_lt_b : i.val < b := (hD_prefix P0 hP0 rfl i).mp hiD
    have hi_lt : i.val < k - 1 := by omega
    have hRi := (mem_filter.mp hiD).2.2
    have hRlast := (mem_filter.mp (epPathE_last_mem (by omega : 1 ≤ k - 1) P0)).2.2
    let Q := epRotate P0 i ⟨k - 1, by omega⟩ hi_lt hRi hRlast
    have hQ : IsGoodPath S Q := isGoodPath_rotate hP0 i ⟨k - 1, by omega⟩ hi_lt hRi hRlast
      (by rw [hi_eq]; exact Option.some_ne_none a) hP0.2.1
    have hIQ : univ.image Q.y = I := epRotate_image_y P0 i ⟨k - 1, by omega⟩ hi_lt hRi hRlast
    have hx0Q : Q.x ⟨0, by omega⟩ = some a := by rw [epRotate_x0, hi_eq]
    have hExt_eq : epExtNbhd R Q (Q.x ⟨0, by omega⟩) = epExtNbhd R P0 (P0.x ⟨0, by omega⟩) := by
      unfold epExtNbhd; rw [hIQ, epRotate_x0]
      exact hExt_D P0 hP0 rfl i hiD (by rw [hi_eq]; exact Option.some_ne_none a)
    obtain ⟨_, hAD_Q, _, _, _⟩ := epPath_counting hcardB hF hS (by omega) (le_refl _) Q hQ hno_top
    change (epExtNbhd R Q (Q.x ⟨0, by omega⟩)).card + (epPathD R Q).card = k at hAD_Q
    have hDQ_card : (epPathD R Q).card = b := by
      have := congrArg Finset.card hExt_eq; omega
    by_cases hyI : y ∈ I
    · obtain ⟨t, _, rfl⟩ := mem_image.mp hyI
      let t' : Fin (k - 1) := epRotY (k - 1) i.val (k - 1) (by omega) (le_refl _) t
      have ht_eq : Q.y t' = P0.y t := by dsimp only [Q, epRotate, t']; rw [epRotY_invol hi_lt (le_refl _)]
      have ht'_lt_iff : t'.val < b ↔ t.val < b := by
        dsimp only [t', epRotY]
        by_cases h1 : t.val < i.val
        · rw [dite_eq_left h1]; dsimp only; omega
        · rw [dite_eq_right h1, dite_eq_left t.isLt]
      have hR_iff : R (some a) (P0.y t) ↔ t.val < b := by
        rw [← hx0Q, ← ht_eq]
        have hmem : (⟨t'.val, by omega⟩ : Fin ((k - 1) + 1)) ∈ epPathD R Q ↔ R (Q.x ⟨0, by omega⟩) (Q.y t') := by
          rw [epPathD, Finset.mem_filter]; simp only [mem_univ, true_and]
          exact ⟨fun ⟨_, hR⟩ => hR, fun hR => ⟨t'.isLt, hR⟩⟩
        rw [← hmem, hD_prefix Q hQ hIQ, hDQ_card, ht'_lt_iff]
      change R (some a) (P0.y t) ↔ _
      rw [hR_iff]
      constructor
      · intro htb
        by_cases hEq : t.val = b - 1
        · left; congr 1; exact Fin.ext hEq
        · right; exact mem_union_right _ (mem_image.mpr ⟨t, mem_filter.mpr ⟨mem_univ _, by omega⟩, rfl⟩)
      · rintro (hyz | hy1)
        · have := congrArg Fin.val (P0.hy hyz); dsimp only at this; omega
        · rcases mem_union.mp hy1 with hA | hI1
          · exact ((mem_sdiff.mp hA).2 (mem_image.mpr ⟨t, mem_univ _, rfl⟩)).elim
          · obtain ⟨u, hu, heq⟩ := mem_image.mp hI1
            have := congrArg Fin.val (P0.hy heq); have := (mem_filter.mp hu).2; omega
    · constructor
      · intro hyF
        have hmem : y ∈ epExtNbhd R P0 (P0.x i) := mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, hi_eq ▸ hyF⟩, hyI⟩
        rw [hExt_D P0 hP0 rfl i hiD (by rw [hi_eq]; exact Option.some_ne_none a)] at hmem
        exact Or.inr (mem_union_left _ hmem)
      · rintro (rfl | hy1)
        · exact (hyI (mem_image.mpr ⟨⟨b - 1, by omega⟩, mem_univ _, rfl⟩)).elim
        · rcases mem_union.mp hy1 with hA | hI1
          · rw [← hExt_D P0 hP0 rfl i hiD (by rw [hi_eq]; exact Option.some_ne_none a)] at hA
            have h1 := (mem_filter.mp (mem_sdiff.mp hA).1).2; rwa [hi_eq] at h1
          · exact (hyI (hI1_sub hI1)).elim
  · intro a ha2; ext y; rw [mem_insert]
    obtain ⟨j, hjE, hj_eq⟩ := (mem_filter.mp ha2).2
    have hj_ge_b : b ≤ j.val := (hE_suffix P0 hP0 rfl j).mp hjE
    have hj_pos : 0 < j.val := by omega
    have hRj := (mem_filter.mp hjE).2.2
    have hR0 := (mem_filter.mp (epPathD_zero_mem (by omega : 1 ≤ k - 1) P0)).2.2
    let Q := epRotate P0 ⟨0, by omega⟩ j hj_pos hR0 hRj
    have hQ : IsGoodPath S Q := isGoodPath_rotate hP0 ⟨0, by omega⟩ j hj_pos hR0 hRj hP0.1
      (by rw [hj_eq]; exact Option.some_ne_none a)
    have hIQ : univ.image Q.y = I := epRotate_image_y P0 ⟨0, by omega⟩ j hj_pos hR0 hRj
    have hxlQ : Q.x ⟨k - 1, by omega⟩ = some a := by rw [epRotate_xl, hj_eq]
    have hExt_eq : epExtNbhd R Q (Q.x ⟨k - 1, by omega⟩) = epExtNbhd R P0 (P0.x ⟨k - 1, by omega⟩) := by
      unfold epExtNbhd; rw [hIQ, epRotate_xl]
      exact hExt_E P0 hP0 rfl j hjE (by rw [hj_eq]; exact Option.some_ne_none a)
    obtain ⟨hDE_Q, _, hBE_Q, _, _⟩ := epPath_counting hcardB hF hS (by omega) (le_refl _) Q hQ hno_top
    change (epExtNbhd R Q (Q.x ⟨k - 1, by omega⟩)).card + (epPathE R Q).card = k at hBE_Q
    have hEQ_card : (epPathE R Q).card = (epPathE R P0).card := by
      have := congrArg Finset.card hExt_eq; omega
    have hDQ_card : (epPathD R Q).card = b := by
      have hcu := card_union_add_card_inter (epPathD R Q) (epPathE R Q)
      rw [hDE_Q, hnone Q hQ hIQ, card_univ, Fintype.card_fin, card_empty] at hcu; omega
    by_cases hyI : y ∈ I
    · obtain ⟨t, _, rfl⟩ := mem_image.mp hyI
      let t' : Fin (k - 1) := epRotY (k - 1) 0 j.val (Nat.zero_le _) (by omega) t
      have ht_eq : Q.y t' = P0.y t := by dsimp only [Q, epRotate, t']; rw [epRotY_invol hj_pos (by omega)]
      have ht'_ge_iff : b - 1 ≤ t'.val ↔ b - 1 ≤ t.val := by
        dsimp only [t', epRotY]
        rw [dite_eq_right (by omega : ¬ (t.val < 0))]
        by_cases h2 : t.val < j.val
        · rw [dite_eq_left h2]
        · rw [dite_eq_right h2]; dsimp only; omega
      have hR_iff : R (some a) (P0.y t) ↔ b - 1 ≤ t.val := by
        rw [← hxlQ, ← ht_eq]
        have hmem : (⟨t'.val + 1, by omega⟩ : Fin ((k - 1) + 1)) ∈ epPathE R Q ↔
            R (Q.x ⟨k - 1, by omega⟩) (Q.y t') := by
          rw [epPathE, Finset.mem_filter]; simp only [mem_univ, true_and]
          constructor
          · rintro ⟨_, hR⟩; convert hR using 2; exact Fin.ext (by dsimp only; omega)
          · intro hR; refine ⟨by omega, ?_⟩; convert hR using 2; exact Fin.ext (by dsimp only; omega)
        rw [← hmem, hE_suffix Q hQ hIQ, hDQ_card]
        dsimp only
        have : b ≤ t'.val + 1 ↔ b - 1 ≤ t'.val := by omega
        rw [this, ht'_ge_iff]
      change R (some a) (P0.y t) ↔ _
      rw [hR_iff]
      constructor
      · intro htb
        by_cases hEq : t.val = b - 1
        · left; congr 1; exact Fin.ext hEq
        · right; exact mem_union_right _ (mem_image.mpr ⟨t, mem_filter.mpr ⟨mem_univ _, by omega⟩, rfl⟩)
      · rintro (hyz | hy2)
        · have := congrArg Fin.val (P0.hy hyz); dsimp only at this; omega
        · rcases mem_union.mp hy2 with hB | hI2
          · exact ((mem_sdiff.mp hB).2 (mem_image.mpr ⟨t, mem_univ _, rfl⟩)).elim
          · obtain ⟨u, hu, heq⟩ := mem_image.mp hI2
            have := congrArg Fin.val (P0.hy heq); have := (mem_filter.mp hu).2; omega
    · constructor
      · intro hyF
        have hmem : y ∈ epExtNbhd R P0 (P0.x j) := mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, hj_eq ▸ hyF⟩, hyI⟩
        rw [hExt_E P0 hP0 rfl j hjE (by rw [hj_eq]; exact Option.some_ne_none a)] at hmem
        exact Or.inr (mem_union_left _ hmem)
      · rintro (rfl | hy2)
        · exact (hyI (mem_image.mpr ⟨⟨b - 1, by omega⟩, mem_univ _, rfl⟩)).elim
        · rcases mem_union.mp hy2 with hB | hI2
          · rw [← hExt_E P0 hP0 rfl j hjE (by rw [hj_eq]; exact Option.some_ne_none a)] at hB
            have h1 := (mem_filter.mp (mem_sdiff.mp hB).1).2; rwa [hj_eq] at h1
          · exact (hyI (hI2_sub hI2)).elim

/-! ## Section 6: No-Good-Path Branch and Main Theorem -/

omit [Fintype α] [DecidableEq α] in
/-- If no good path exists, any matching of size 2 `(i, u), (j, v)` into `S` forces `F i ∩ (univ \ S)`
    to be disjoint from `F l ∩ (univ \ S)` for every third row `l ∉ {i, j}`. -/
private lemma no_good_path_matching2_disj {F : α → Finset β} {S : Finset β}
    (hno_gp : ¬ ∃ l : ℕ, ∃ P : EpPath (augRel F S) l, IsGoodPath S P)
    {i j l : α} {u v : β} (hij : i ≠ j) (hli : l ≠ i) (hlj : l ≠ j)
    (huS : u ∈ S) (hvS : v ∈ S) (huv : u ≠ v) (hui : u ∈ F i) (hvj : v ∈ F j) :
    Disjoint (F i ∩ (univ \ S)) (F l ∩ (univ \ S)) := by
  rw [Finset.disjoint_left]
  intro w hwi hwl
  have hwiF : w ∈ F i := (mem_inter.mp hwi).1
  have hwlF : w ∈ F l := (mem_inter.mp hwl).1
  have hw_notS : w ∉ S := (mem_sdiff.mp (mem_inter.mp hwi).2).2
  have hwu : w ≠ u := fun h => hw_notS (h ▸ huS)
  have hwv : w ≠ v := fun h => hw_notS (h ▸ hvS)
  -- Good path of length 3: `some l - w - some i - u - none - v - some j`.
  let P : EpPath (augRel F S) 3 := {
    x := fun r =>
      if r.val = 0 then some l
      else if r.val = 1 then some i
      else if r.val = 2 then none
      else some j
    y := fun r => if r.val = 0 then w else if r.val = 1 then u else v
    hx := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> dsimp only at hab <;>
        first
        | rfl
        | exact (hli (Option.some.inj hab)).elim
        | exact (hli (Option.some.inj hab.symm)).elim
        | exact (hlj (Option.some.inj hab)).elim
        | exact (hlj (Option.some.inj hab.symm)).elim
        | exact (hij (Option.some.inj hab)).elim
        | exact (hij (Option.some.inj hab.symm)).elim
        | exact (Option.some_ne_none _ hab).elim
        | exact (Option.some_ne_none _ hab.symm).elim
    hy := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> dsimp only at hab <;>
        first
        | rfl
        | exact (hwu hab).elim
        | exact (hwu hab.symm).elim
        | exact (hwv hab).elim
        | exact (hwv hab.symm).elim
        | exact (huv hab).elim
        | exact (huv hab.symm).elim
    hL := by
      intro r; fin_cases r <;> dsimp only [augRel]
      · exact hwlF
      · exact hui
      · exact hvS
    hR := by
      intro r; fin_cases r <;> dsimp only [augRel]
      · exact hwiF
      · exact huS
      · exact hvj
  }
  exact hno_gp ⟨3, P, by dsimp only [P]; exact Option.some_ne_none l,
    by dsimp only [P]; exact Option.some_ne_none j,
    ⟨⟨2, by omega⟩, by dsimp only [P]; rfl⟩,
    ⟨⟨0, by omega⟩, by dsimp only [P]; exact hw_notS⟩⟩

/-- No-good-path branch when there is a matching of size 2 into `S`: all external sets `F a ∩ H`
    are pairwise disjoint, giving a `k`-clique via `clique_of_core_and_priv_one_miss`. -/
private lemma no_good_path_matching2 {k : ℕ} (hk : 4 ≤ k)
    (hcardA : Fintype.card α = k - 1) (hcardB : Fintype.card β = 2 * k - 1)
    {F : α → Finset β} (hF : ∀ a : α, (F a).card = k)
    {S : Finset β} (hS : S.card = k - 1)
    (hno_gp : ¬ ∃ l : ℕ, ∃ P : EpPath (augRel F S) l, IsGoodPath S P)
    {i j : α} {u v : β} (hij : i ≠ j)
    (huS : u ∈ S) (hvS : v ∈ S) (huv : u ≠ v) (hui : u ∈ F i) (hvj : v ∈ F j) :
    ∃ K : Finset β, K.card = k ∧ ∀ a ∈ K, ∀ b ∈ K, a ≠ b → EndAdj F a b := by
  let H : Finset β := univ \ S
  have hH_card : H.card = k := by rw [card_sdiff_of_subset (subset_univ _), card_univ, hcardB, hS]; omega
  have hsplit_F : ∀ a : α, (F a ∩ S).card + (F a ∩ H).card = k := by
    intro a
    have hEq : F a ∩ H = F a \ S := by ext y; simp [H, and_comm]
    rw [hEq, card_inter_add_card_sdiff, hF a]
  have hExt_ge1 : ∀ a : α, 1 ≤ (F a ∩ H).card := by
    intro a; have h1 := hsplit_F a
    have h2 : (F a ∩ S).card ≤ k - 1 := (card_le_card inter_subset_right).trans hS.le
    omega
  -- Every third row `l ∉ {i, j}` meets `S`.
  have hmeetS : ∀ l : α, l ≠ i → l ≠ j → (F l ∩ S).Nonempty := by
    intro l hli hlj
    by_contra hnot
    have hemp : F l ∩ S = ∅ := not_nonempty_iff_eq_empty.mp hnot
    have hsub : F l ⊆ H := fun y hy => mem_sdiff.mpr ⟨mem_univ _, fun hyS =>
      notMem_empty y (hemp ▸ mem_inter.mpr ⟨hy, hyS⟩)⟩
    have hEq : F l = H := eq_of_subset_of_card_le hsub (by rw [hF l, hH_card])
    have hdisj := no_good_path_matching2_disj hno_gp hij hli hlj huS hvS huv hui hvj
    obtain ⟨w, hw⟩ := card_pos.mp (by have := hExt_ge1 i; omega : 0 < (F i ∩ H).card)
    have hwl : w ∈ F l ∩ H := mem_inter.mpr ⟨hEq ▸ (mem_inter.mp hw).2, (mem_inter.mp hw).2⟩
    exact Finset.disjoint_left.mp hdisj hw hwl
  -- First show `F i ∩ H` and `F j ∩ H` are disjoint via any third row `l ∉ {i, j}`.
  have hDisj_ij : Disjoint (F i ∩ H) (F j ∩ H) := by
    have hlt : ({i, j} : Finset α).card < (univ : Finset α).card := by
      rw [card_pair hij, card_univ, hcardA]; omega
    obtain ⟨l, _, hl_not⟩ := exists_mem_notMem_of_card_lt_card hlt
    have hli : l ≠ i := fun h => hl_not (by simp [h])
    have hlj : l ≠ j := fun h => hl_not (by simp [h])
    obtain ⟨y, hy⟩ := hmeetS l hli hlj
    have hyF : y ∈ F l := (mem_inter.mp hy).1
    have hyS : y ∈ S := (mem_inter.mp hy).2
    by_cases hyu : y = u
    · have hyv : v ≠ y := fun h => huv (h.trans hyu).symm
      exact (no_good_path_matching2_disj hno_gp hlj.symm hij hli.symm hvS hyS hyv hvj hyF).symm
    · exact no_good_path_matching2_disj hno_gp hli.symm hij.symm hlj.symm huS hyS (Ne.symm hyu) hui hyF
  -- All external sets `F a ∩ H` are pairwise disjoint across ALL `a : α`!
  have hAll_disj : ∀ a b : α, a ≠ b → Disjoint (F a ∩ H) (F b ∩ H) := by
    intro a b hab
    by_cases hai : a = i
    · subst hai
      by_cases hbj : b = j
      · subst hbj; exact hDisj_ij
      · exact no_good_path_matching2_disj hno_gp hij hab.symm hbj huS hvS huv hui hvj
    · by_cases haj : a = j
      · subst haj
        by_cases hbi : b = i
        · subst hbi; exact hDisj_ij.symm
        · exact no_good_path_matching2_disj hno_gp hij.symm hab.symm hbi hvS huS huv.symm hvj hui
      · by_cases hbi : b = i
        · subst hbi; exact (no_good_path_matching2_disj hno_gp hij hai haj huS hvS huv hui hvj).symm
        · by_cases hbj : b = j
          · subst hbj; exact (no_good_path_matching2_disj hno_gp hij.symm haj hai hvS huS huv.symm hvj hui).symm
          · obtain ⟨y, hy⟩ := hmeetS a hai haj
            have hyF : y ∈ F a := (mem_inter.mp hy).1
            have hyS : y ∈ S := (mem_inter.mp hy).2
            by_cases hyu : y = u
            · have hyv : y ≠ v := hyu.symm ▸ huv
              exact no_good_path_matching2_disj hno_gp haj hab.symm hbj hyS hvS hyv hyF hvj
            · exact no_good_path_matching2_disj hno_gp hai hab.symm hbi hyS huS hyu hyF hui
  -- Sum of `|F a ∩ H|` is at most `|H| = k`, while `|α| = k - 1` and each term is `≥ 1`.
  have hsum_le : ∑ a : α, (F a ∩ H).card ≤ k := by
    have hpw : ((univ : Finset α) : Set α).PairwiseDisjoint (fun a => F a ∩ H) :=
      fun a _ b _ hab => hAll_disj a b hab
    have hsub : (univ : Finset α).biUnion (fun a => F a ∩ H) ⊆ H :=
      biUnion_subset.mpr fun _ _ => inter_subset_right
    calc ∑ a : α, (F a ∩ H).card = ((univ : Finset α).biUnion (fun a => F a ∩ H)).card := (card_biUnion hpw).symm
      _ ≤ H.card := card_le_card hsub
      _ = k := hH_card
  have hpriv_ex : ∀ a : α, ∃ p : β, p ∈ F a ∩ H := fun a => card_pos.mp (by have := hExt_ge1 a; omega)
  choose priv hpriv using hpriv_ex
  have hpriv_inj : Function.Injective priv := by
    intro a b hab; by_contra hne
    exact Finset.disjoint_left.mp (hAll_disj a b hne) (hpriv a) (hab ▸ hpriv b)
  have hpriv_notS : ∀ a, priv a ∉ S := fun a => (mem_sdiff.mp (mem_inter.mp (hpriv a)).2).2
  have hpriv_mem : ∀ a, priv a ∈ F a := fun a => (mem_inter.mp (hpriv a)).1
  have h_one_full : ∀ a : α, (F a ∩ H).card = 1 → ∀ y ∈ S, y ∈ F a := by
    intro a h1 y hyS
    have hcap : (F a ∩ S).card = k - 1 := by have := hsplit_F a; omega
    have hEq : F a ∩ S = S := eq_of_subset_of_card_le inter_subset_right (by rw [hcap, hS])
    exact (mem_inter.mp (hEq.symm ▸ hyS)).1
  by_cases hex2 : ∃ a0 : α, 2 ≤ (F a0 ∩ H).card
  · obtain ⟨a0, ha0_ge2⟩ := hex2
    have hrest_ge1 : k - 2 ≤ ∑ a ∈ (univ : Finset α).erase a0, (F a ∩ H).card := by
      have hcard_er : ((univ : Finset α).erase a0).card = k - 2 := by
        rw [card_erase_of_mem (mem_univ a0), card_univ, hcardA]; omega
      calc k - 2 = ∑ _a ∈ (univ : Finset α).erase a0, 1 := by rw [sum_const, smul_eq_mul, Nat.mul_one, hcard_er]
        _ ≤ ∑ a ∈ (univ : Finset α).erase a0, (F a ∩ H).card := sum_le_sum fun a _ => hExt_ge1 a
    have hsplit_sum := add_sum_erase (univ : Finset α) (fun a => (F a ∩ H).card) (mem_univ a0)
    have ha0_eq2 : (F a0 ∩ H).card = 2 := by omega
    have hrest_eq1 : ∀ a : α, a ≠ a0 → (F a ∩ H).card = 1 := by
      intro a hne; by_contra hne1
      have hge2 : 2 ≤ (F a ∩ H).card := by have := hExt_ge1 a; omega
      have hmem_er : a ∈ (univ : Finset α).erase a0 := mem_erase.mpr ⟨hne, mem_univ a⟩
      have hsplit2 := add_sum_erase ((univ : Finset α).erase a0) (fun x => (F x ∩ H).card) hmem_er
      have hcard_er2 : (((univ : Finset α).erase a0).erase a).card = k - 3 := by
        rw [card_erase_of_mem hmem_er, card_erase_of_mem (mem_univ a0), card_univ, hcardA]; omega
      have hrest2 : k - 3 ≤ ∑ x ∈ ((univ : Finset α).erase a0).erase a, (F x ∩ H).card := by
        calc k - 3 = ∑ _x ∈ ((univ : Finset α).erase a0).erase a, 1 := by
              rw [sum_const, smul_eq_mul, Nat.mul_one, hcard_er2]
          _ ≤ _ := sum_le_sum fun x _ => hExt_ge1 x
      omega
    have ha0_sdiff : (S \ F a0).card = 1 := by
      have h1 := card_inter_add_card_sdiff S (F a0)
      have h2 := hsplit_F a0
      rw [inter_comm] at h1; rw [hS] at h1; omega
    obtain ⟨s_miss, hs_eq⟩ := card_eq_one.mp ha0_sdiff
    have hs_miss_S : s_miss ∈ S := (mem_sdiff.mp (hs_eq ▸ mem_singleton_self s_miss)).1
    have ha0_ok : ∀ y ∈ S, y ≠ s_miss → y ∈ F a0 := by
      intro y hyS hne; by_contra hnot
      have hmem : y ∈ S \ F a0 := mem_sdiff.mpr ⟨hyS, hnot⟩
      rw [hs_eq] at hmem; exact hne (mem_singleton.mp hmem)
    exact clique_of_core_and_priv_one_miss hk hcardA S hS priv hpriv_inj hpriv_notS hpriv_mem
      a0 s_miss hs_miss_S (fun a hne => h_one_full a (hrest_eq1 a hne)) ha0_ok
  · push Not at hex2
    have hall1 : ∀ a : α, (F a ∩ H).card = 1 := fun a => by have := hExt_ge1 a; have := hex2 a; omega
    obtain ⟨a0, _⟩ := card_pos.mp (by rw [card_univ, hcardA]; omega : 0 < (univ : Finset α).card)
    obtain ⟨s_miss, hs_miss⟩ := card_pos.mp (by omega : 0 < S.card)
    exact clique_of_core_and_priv_one_miss hk hcardA S hS priv hpriv_inj hpriv_notS hpriv_mem
      a0 s_miss hs_miss (fun a _ => h_one_full a (hall1 a)) (fun y hy _ => h_one_full a0 (hall1 a0) y hy)

omit [Fintype β] in
/-- Elementary König dichotomy: without a matching of size 2 between `α` and `S`, all incidences
    meet either a single row `a0 : α` or a single point `s0 ∈ S`. -/
private lemma no_matching2_dichotomy {k : ℕ} (hk : 4 ≤ k)
    (hcardA : Fintype.card α = k - 1) {F : α → Finset β} {S : Finset β}
    (hnom : ¬ ∃ (i j : α) (u v : β), i ≠ j ∧ u ∈ S ∧ v ∈ S ∧ u ≠ v ∧ u ∈ F i ∧ v ∈ F j) :
    (∃ a0 : α, ∀ a : α, a ≠ a0 → Disjoint (F a) S) ∨
    (∃ s0 ∈ S, ∀ a : α, ∀ y ∈ S, y ∈ F a → y = s0) := by
  by_cases htwo : ∃ (a1 a2 : α) (y1 y2 : β), y1 ∈ S ∧ y2 ∈ S ∧ y1 ≠ y2 ∧ y1 ∈ F a1 ∧ y2 ∈ F a2
  · left
    obtain ⟨a1, a2, y1, y2, hy1S, hy2S, hy12, hy1F, hy2F⟩ := htwo
    have ha12 : a1 = a2 := by
      by_contra hne; exact hnom ⟨a1, a2, y1, y2, hne, hy1S, hy2S, hy12, hy1F, hy2F⟩
    subst ha12
    refine ⟨a1, fun a ha => ?_⟩
    rw [Finset.disjoint_left]; intro y hyF hyS
    by_cases hy1 : y = y1
    · exact hnom ⟨a, a1, y, y2, ha, hyS, hy2S, hy1.symm ▸ hy12, hyF, hy2F⟩
    · exact hnom ⟨a, a1, y, y1, ha, hyS, hy1S, hy1, hyF, hy1F⟩
  · push Not at htwo
    by_cases hex : ∃ (a1 : α) (s0 : β), s0 ∈ S ∧ s0 ∈ F a1
    · right
      obtain ⟨a1, s0, hs0S, hs0F⟩ := hex
      refine ⟨s0, hs0S, fun a y hyS hyF => ?_⟩
      by_contra hne
      exact htwo a1 a s0 y hs0S hyS (Ne.symm hne) hs0F hyF
    · left
      push Not at hex
      obtain ⟨a0, _⟩ := card_pos.mp (by rw [card_univ, hcardA]; omega : 0 < (univ : Finset α).card)
      exact ⟨a0, fun a _ => Finset.disjoint_left.mpr fun y hyF hyS => hex a y hyS hyF⟩

/-- No-good-path single-row branch: `|F a0 ∩ H| = 1` gives two wings; `≥ 2` gives a `k`-clique. -/
private lemma no_good_path_single_row {k : ℕ} (hk : 4 ≤ k)
    (hcardA : Fintype.card α = k - 1) (hcardB : Fintype.card β = 2 * k - 1)
    {F : α → Finset β} (hF : ∀ a : α, (F a).card = k)
    {S : Finset β} (hS : S.card = k - 1)
    (a0 : α) (hdisj : ∀ a : α, a ≠ a0 → Disjoint (F a) S) :
    (∃ K : Finset β, K.card = k ∧ ∀ u ∈ K, ∀ v ∈ K, u ≠ v → EndAdj F u v) ∨
    (∃ (Y1 Y2 : Finset β) (z : β) (X1 X2 : Finset α),
      Y1.card = k - 1 ∧ Y2.card = k - 1 ∧ Disjoint Y1 Y2 ∧ z ∉ Y1 ∧ z ∉ Y2 ∧
      Disjoint X1 X2 ∧ X1 ∪ X2 = univ ∧ X1.Nonempty ∧ X2.Nonempty ∧
      (∀ i ∈ X1, F i = insert z Y1) ∧ (∀ i ∈ X2, F i = insert z Y2)) := by
  let H : Finset β := univ \ S
  have hH_card : H.card = k := by rw [card_sdiff_of_subset (subset_univ _), card_univ, hcardB, hS]; omega
  have hrest : ∀ a : α, a ≠ a0 → F a = H := by
    intro a ha
    have hsub : F a ⊆ H := fun y hy => mem_sdiff.mpr ⟨mem_univ _, Finset.disjoint_left.mp (hdisj a ha) hy⟩
    exact eq_of_subset_of_card_le hsub (by rw [hF a, hH_card])
  have hsplit0 : (F a0 ∩ S).card + (F a0 ∩ H).card = k := by
    have hEq : F a0 ∩ H = F a0 \ S := by ext y; simp [H, and_comm]
    rw [hEq, card_inter_add_card_sdiff, hF a0]
  have hge1 : 1 ≤ (F a0 ∩ H).card := by
    have hle : (F a0 ∩ S).card ≤ k - 1 := (card_le_card inter_subset_right).trans hS.le
    omega
  by_cases hge2 : 2 ≤ (F a0 ∩ H).card
  · exact Or.inl (clique_of_single_row_ge2 hk hcardA hF H hH_card a0 hrest hge2)
  · right
    have heq1 : (F a0 ∩ H).card = 1 := by omega
    obtain ⟨z, hz_eq⟩ := card_eq_one.mp heq1
    have hz_in : z ∈ F a0 ∩ H := hz_eq ▸ mem_singleton_self z
    have hz_F0 : z ∈ F a0 := (mem_inter.mp hz_in).1
    have hz_H : z ∈ H := (mem_inter.mp hz_in).2
    have hz_notS : z ∉ S := (mem_sdiff.mp hz_H).2
    have hS_sub : S ⊆ F a0 := by
      have hcap : (F a0 ∩ S).card = k - 1 := by omega
      have hEq : F a0 ∩ S = S := eq_of_subset_of_card_le inter_subset_right (by rw [hcap, hS])
      exact hEq ▸ inter_subset_left
    have hF0_eq : F a0 = insert z S := by
      have hsub : insert z S ⊆ F a0 := insert_subset_iff.mpr ⟨hz_F0, hS_sub⟩
      exact (eq_of_subset_of_card_le hsub (by rw [card_insert_of_notMem hz_notS, hS, hF a0]; omega)).symm
    let Y1 := H.erase z
    let X1 := (univ : Finset α).erase a0
    let X2 : Finset α := {a0}
    refine ⟨Y1, S, z, X1, X2, by rw [card_erase_of_mem hz_H, hH_card], hS,
      Finset.disjoint_left.mpr fun y hy1 hyS => (mem_sdiff.mp (mem_of_mem_erase hy1)).2 hyS,
      notMem_erase z H, hz_notS,
      Finset.disjoint_singleton_right.mpr (notMem_erase a0 univ),
      by ext a; simp [X1, X2],
      card_pos.mp (by rw [card_erase_of_mem (mem_univ a0), card_univ, hcardA]; omega),
      ⟨a0, mem_singleton_self a0⟩, ?_, ?_⟩
    · intro a ha; rw [hrest a (mem_erase.mp ha).1, insert_erase hz_H]
    · intro a ha; rw [mem_singleton.mp ha]; exact hF0_eq

end EndpointProof

/-! ## Public Main Theorem -/

/-- **Theorem 1 (Endpoint Lemma with One Deficient Row, `ALLK_HOSTS_COMPLETE.md` §2):**
    For `k ≥ 4`, `|α| = k - 1`, `|β| = 2k - 1`, a family `F : α → Finset β` of `k`-sets,
    and an independent `(k - 1)`-set `S` in `EndAdj F`, either `EndAdj F` contains a `k`-clique,
    or `F` consists of exactly two `k`-sets meeting in a single point `z`, both occurring. -/
theorem endpoint_lemma {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {k : ℕ} (hk : 4 ≤ k)
    (hcardA : Fintype.card α = k - 1) (hcardB : Fintype.card β = 2 * k - 1)
    (F : α → Finset β) (hF : ∀ i : α, (F i).card = k)
    (S : Finset β) (hS : S.card = k - 1)
    (hind : ∀ u ∈ S, ∀ v ∈ S, ¬ EndAdj F u v) :
    (∃ K : Finset β, K.card = k ∧ ∀ u ∈ K, ∀ v ∈ K, u ≠ v → EndAdj F u v) ∨
    (∃ (Y1 Y2 : Finset β) (z : β) (X1 X2 : Finset α),
      Y1.card = k - 1 ∧ Y2.card = k - 1 ∧ Disjoint Y1 Y2 ∧ z ∉ Y1 ∧ z ∉ Y2 ∧
      Disjoint X1 X2 ∧ X1 ∪ X2 = univ ∧ X1.Nonempty ∧ X2.Nonempty ∧
      (∀ i ∈ X1, F i = insert z Y1) ∧ (∀ i ∈ X2, F i = insert z Y2)) := by
  classical
  have hno := no_bip_cycle_augRel hk hcardA hind
  by_cases hex : ∃ l : ℕ, ∃ P : EpPath (augRel F S) l, IsGoodPath S P
  · -- A good path exists: pick one of maximum length `l < k`.
    have hcardO : Fintype.card (Option α) = k := by rw [Fintype.card_option, hcardA]; omega
    have hbound : ∀ l : ℕ, (∃ P : EpPath (augRel F S) l, IsGoodPath S P) → l < k := by
      rintro l ⟨P, _⟩
      have h1 := Fintype.card_le_of_injective P.x P.hx
      rw [Fintype.card_fin, hcardO] at h1; omega
    let L : Finset ℕ := (Finset.range k).filter fun l => ∃ P : EpPath (augRel F S) l, IsGoodPath S P
    have hL_non : L.Nonempty := by
      obtain ⟨l0, hl0⟩ := hex
      exact ⟨l0, mem_filter.mpr ⟨mem_range.mpr (hbound l0 hl0), hl0⟩⟩
    obtain ⟨l, hl_max_eq, hl_mem⟩ : ∃ l, l = L.max' hL_non ∧ l ∈ L := ⟨_, rfl, max'_mem L hL_non⟩
    obtain ⟨hl_lt, P, hP⟩ := mem_filter.mp hl_mem
    have hlk : l ≤ k - 1 := by have := mem_range.mp hl_lt; omega
    have hmax : ¬ ∃ Q : EpPath (augRel F S) (l + 1), IsGoodPath S Q := by
      intro hnext
      have hlt' := hbound (l + 1) hnext
      have hmem : l + 1 ∈ L := mem_filter.mpr ⟨mem_range.mpr hlt', hnext⟩
      have hle := le_max' L (l + 1) hmem
      omega
    have hl_eq : l = k - 1 := epMax_path_len hcardA hcardB hF hS hno hlk P hP hmax
    clear hl_max_eq hl_mem hl_lt hlk hmax
    subst hl_eq
    let I := univ.image P.y
    -- Case 1: an ordinary common position occurs on some spanning good path with label set `I`.
    by_cases hcase1 : ∃ (Q : EpPath (augRel F S) (k - 1)) (_ : IsGoodPath S Q),
        univ.image Q.y = I ∧ ∃ i ∈ epPathD (augRel F S) Q ∩ epPathE (augRel F S) Q, Q.x i ≠ none
    · obtain ⟨Q, hQ, _, i, hiH, hi_ord⟩ := hcase1
      exact Or.inl (good_path_case_ord_common hk hcardA hcardB hF hS hno Q hQ i hiH hi_ord)
    · push Not at hcase1
      have hno_ord : ∀ Q : EpPath (augRel F S) (k - 1), IsGoodPath S Q → univ.image Q.y = I →
          ∀ r ∈ epPathD (augRel F S) Q ∩ epPathE (augRel F S) Q, Q.x r = none :=
        fun Q hQ hIQ r hr => hcase1 Q hQ hIQ r hr
      -- Case 2: only `none` can be common, and it occurs on some spanning good path with label set `I`.
      by_cases hcase2 : ∃ (Q : EpPath (augRel F S) (k - 1)) (_ : IsGoodPath S Q),
          univ.image Q.y = I ∧ (epPathD (augRel F S) Q ∩ epPathE (augRel F S) Q).Nonempty
      · obtain ⟨Q, hQ, hIQ, hcom⟩ := hcase2
        exact Or.inl (good_path_case_special_common hk hcardA hcardB hF hS hno Q hQ
          (fun Q' hQ' hIQ' => hno_ord Q' hQ' (hIQ'.trans hIQ)) hcom)
      · -- Case 3: no common position on any spanning good path with label set `I`.
        push Not at hcase2
        exact Or.inr (good_path_case_no_common hk hcardA hcardB hF hS hno P hP hcase2)
  · -- No good path exists: split on whether there is a matching of size 2 into `S`.
    by_cases hm2 : ∃ (i j : α) (u v : β), i ≠ j ∧ u ∈ S ∧ v ∈ S ∧ u ≠ v ∧ u ∈ F i ∧ v ∈ F j
    · obtain ⟨i, j, u, v, hij, huS, hvS, huv, hui, hvj⟩ := hm2
      exact Or.inl (no_good_path_matching2 hk hcardA hcardB hF hS hex hij huS hvS huv hui hvj)
    · rcases no_matching2_dichotomy hk hcardA hm2 with ⟨a0, ha0⟩ | ⟨s0, hs0S, hs0⟩
      · exact no_good_path_single_row hk hcardA hcardB hF hS a0 ha0
      · left
        let U : Finset β := insert s0 (univ \ S)
        have hs0_not : s0 ∉ (univ : Finset β) \ S := fun h => (mem_sdiff.mp h).2 hs0S
        have hU_card : U.card = k + 1 := by
          rw [card_insert_of_notMem hs0_not, card_sdiff_of_subset (subset_univ _), card_univ, hcardB, hS]; omega
        have hsub : ∀ a : α, F a ⊆ U := fun a y hy => by
          by_cases hyS : y ∈ S
          · exact mem_insert.mpr (Or.inl (hs0 a y hyS hy))
          · exact mem_insert.mpr (Or.inr (mem_sdiff.mpr ⟨mem_univ _, hyS⟩))
        exact clique_of_common_k_plus_one hk hcardA hF U hU_card hsub

end C1
