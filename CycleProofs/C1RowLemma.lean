module

public import CycleProofs.C1Bridge
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

/-!
# C1RowLemma: The One-Colour & Two-Colour Row Lemma (`TRACK6A_HOST_LAWS.md` §1)

Proves Lemma 1 (Row Lemma) completely from first principles with zero black-box inputs:
- For any `k ≥ 3`, `|X| = k`, `|Y| = 2k - 1`, and bipartite relation `R : X → Y → Prop` with
  every row of degree `≥ k` avoiding `C_{2k}`:
  1. Either there is a common `(k - 1)`-core `I ⊆ Y` plus an injective private label `priv : X → Y`
     disjoint from `I`,
  2. Or there are two disjoint `(k - 1)`-sets `Y₁, Y₂ ⊆ Y` and a shared label `z ∉ Y₁ ∪ Y₂`
     partitioning `X = X₁ ⊔ X₂` (`X₁, X₂` nonempty) with `N(x) = Yᵢ ∪ {z}` for `x ∈ Xᵢ`.
- Consequences:
  * `row_lemma_padded`: `|X| = k`, `|Y| ≤ 2k - 2`, all row degrees `≥ k` forces `C_{2k}`.
  * `row_lemma_two_colour`: in a 2-colouring avoiding `C_{2k}` in both colours, Case 1 is
    ruled out by an opposite-colour `C_{2k}` (`i ↦ (i + 2) % k`), leaving strictly Case 2.
-/

open SimpleGraph Finset

namespace C1

/-! ## Bipartite Even Cycles and Graph Bridge -/

/-- A simple alternating `2t`-cycle in a bipartite relation `R : α → β → Prop`:
    `xs 0, ys 0, xs 1, ys 1, ..., xs (t-1), ys (t-1), xs 0`. -/
def HasBipCycle {α β : Type*} (R : α → β → Prop) (t : ℕ) : Prop :=
  ∃ (xs : Fin t → α) (ys : Fin t → β),
    Function.Injective xs ∧ Function.Injective ys ∧
    ∀ i : Fin t, R (xs i) (ys i) ∧
      R (xs ⟨(i.val + 1) % t, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩) (ys i)

theorem HasBipCycle.mono {α β : Type*} {R R' : α → β → Prop} {t : ℕ}
    (hsub : ∀ a b, R a b → R' a b) (h : HasBipCycle R t) : HasBipCycle R' t := by
  obtain ⟨xs, ys, hxs, hys, hadj⟩ := h
  exact ⟨xs, ys, hxs, hys, fun i => ⟨hsub _ _ (hadj i).1, hsub _ _ (hadj i).2⟩⟩

theorem HasBipCycle.symm {α β : Type*} {R : α → β → Prop} {t : ℕ}
    (h : HasBipCycle R t) : HasBipCycle (fun b a => R a b) t := by
  obtain ⟨xs, ys, hxs, hys, hadj⟩ := h
  refine ⟨ys, fun i => xs ⟨(i.val + 1) % t, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩,
    hys, ?_, ?_⟩
  · intro i j hij
    have h1 := hxs hij
    have hv := congrArg Fin.val h1
    dsimp only at hv
    have hi := i.isLt
    have hj := j.isLt
    apply Fin.ext
    by_cases h1i : i.val + 1 < t <;> by_cases h1j : j.val + 1 < t
    · rw [Nat.mod_eq_of_lt h1i, Nat.mod_eq_of_lt h1j] at hv; omega
    · rw [Nat.mod_eq_of_lt h1i, show j.val + 1 = t by omega, Nat.mod_self] at hv; omega
    · rw [show i.val + 1 = t by omega, Nat.mod_self, Nat.mod_eq_of_lt h1j] at hv; omega
    · omega
  · intro i
    have ht : 0 < t := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
    refine ⟨(hadj i).2, ?_⟩
    have hnext := (hadj ⟨(i.val + 1) % t, Nat.mod_lt _ ht⟩).1
    exact hnext

theorem HasBipCycle.symm_iff {α β : Type*} {R : α → β → Prop} {t : ℕ} :
    HasBipCycle (fun b a => R a b) t ↔ HasBipCycle R t :=
  ⟨HasBipCycle.symm, HasBipCycle.symm⟩

theorem HasBipCycle.map {α β α' β' : Type*} {R : α → β → Prop} {R' : α' → β' → Prop} {t : ℕ}
    (f : α → α') (g : β → β') (hf : Function.Injective f) (hg : Function.Injective g)
    (hmap : ∀ a b, R a b → R' (f a) (g b)) (h : HasBipCycle R t) : HasBipCycle R' t := by
  obtain ⟨xs, ys, hxs, hys, hadj⟩ := h
  exact ⟨f ∘ xs, g ∘ ys, hf.comp hxs, hg.comp hys,
    fun i => ⟨hmap _ _ (hadj i).1, hmap _ _ (hadj i).2⟩⟩

theorem HasBipCycle.of_pad {α β γ : Type*} {R : α → β → Prop} {t : ℕ}
    (h : HasBipCycle (fun a (y : β ⊕ γ) => Sum.elim (R a) (fun _ => False) y) t) :
    HasBipCycle R t := by
  obtain ⟨xs, ys, hxs, hys, hadj⟩ := h
  have hleft : ∀ i : Fin t, ∃ b : β, ys i = Sum.inl b := by
    intro i
    cases hEq : ys i with
    | inl b => exact ⟨b, rfl⟩
    | inr c =>
      have h1 := (hadj i).1
      rw [hEq] at h1
      exact h1.elim
  choose ys' hys' using hleft
  refine ⟨xs, ys', hxs, ?_, ?_⟩
  · intro i j hij
    apply hys
    rw [hys' i, hys' j, hij]
  · intro i
    have h1 := (hadj i).1
    have h2 := (hadj i).2
    rw [hys' i] at h1 h2
    exact ⟨h1, h2⟩

theorem HasBipCycle.to_cycleGraph {α β V : Type*} {R : α → β → Prop} {G : SimpleGraph V}
    {t : ℕ} (ht : 2 ≤ t)
    (fX : α → V) (fY : β → V)
    (hfX : Function.Injective fX) (hfY : Function.Injective fY)
    (hdisj : ∀ a b, fX a ≠ fY b)
    (hEdge : ∀ a b, R a b → G.Adj (fX a) (fY b))
    (h : HasBipCycle R t) :
    cycleGraph (2 * t) ⊑ G := by
  obtain ⟨xs, ys, hxs, hys, hadj⟩ := h
  refine (cycle_copy_iff_mod (by omega) G).mpr ?_
  let v : Fin (2 * t) → V := fun p =>
    if p.val % 2 = 0 then fX (xs ⟨p.val / 2, by omega⟩)
    else fY (ys ⟨p.val / 2, by omega⟩)
  refine ⟨v, ?_, ?_⟩
  · intro p q hpq
    dsimp only [v] at hpq
    split_ifs at hpq with hp hq hq
    · have h1 := hxs (hfX hpq)
      have hv := congrArg Fin.val h1
      dsimp only at hv
      exact Fin.ext (by omega)
    · exact (hdisj _ _ hpq).elim
    · exact (hdisj _ _ hpq.symm).elim
    · have h1 := hys (hfY hpq)
      have hv := congrArg Fin.val h1
      dsimp only at hv
      exact Fin.ext (by omega)
  · intro p
    dsimp only [v]
    by_cases hp : p.val % 2 = 0
    · have hlt : p.val + 1 < 2 * t := by omega
      have hq : (p.val + 1) % (2 * t) % 2 ≠ 0 := by rw [Nat.mod_eq_of_lt hlt]; omega
      rw [ite_eq_left hp, ite_eq_right hq]
      have hdiv : (p.val + 1) % (2 * t) / 2 = p.val / 2 := by rw [Nat.mod_eq_of_lt hlt]; omega
      have hfin : (⟨(p.val + 1) % (2 * t) / 2, by omega⟩ : Fin t) = ⟨p.val / 2, by omega⟩ :=
        Fin.ext hdiv
      rw [hfin]
      exact hEdge _ _ (hadj ⟨p.val / 2, by omega⟩).1
    · have hq : (p.val + 1) % (2 * t) % 2 = 0 := by
        by_cases hlt : p.val + 1 < 2 * t
        · rw [Nat.mod_eq_of_lt hlt]; omega
        · rw [show p.val + 1 = 2 * t by omega, Nat.mod_self]
      rw [ite_eq_right hp, ite_eq_left hq]
      have hdiv : (p.val + 1) % (2 * t) / 2 = (p.val / 2 + 1) % t := by
        by_cases hlt : p.val + 1 < 2 * t
        · rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega)]; omega
        · rw [show p.val + 1 = 2 * t by omega, Nat.mod_self,
            show p.val / 2 + 1 = t by omega, Nat.mod_self]
      have hfin : (⟨(p.val + 1) % (2 * t) / 2, by rw [hdiv]; exact Nat.mod_lt _ (by omega)⟩ : Fin t) =
          ⟨(p.val / 2 + 1) % t, Nat.mod_lt _ (by omega)⟩ := Fin.ext hdiv
      rw [hfin]
      exact (hEdge _ _ (hadj ⟨p.val / 2, by omega⟩).2).symm

/-! ## Alternating Row-to-Row Paths and Unified Involution Rotations -/

section RowLemmaProof

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- An alternating row-to-row simple path with `s + 1` rows and `s` internal labels. -/
private structure AltPath (R : α → β → Prop) (s : ℕ) where
  x : Fin (s + 1) → α
  y : Fin s → β
  hx : Function.Injective x
  hy : Function.Injective y
  hL : ∀ i : Fin s, R (x ⟨i.val, by omega⟩) (y i)
  hR : ∀ i : Fin s, R (x ⟨i.val + 1, by omega⟩) (y i)

private def rotX (s i j : ℕ) (hi : i ≤ s) (_hj : j ≤ s) (r : Fin (s + 1)) : Fin (s + 1) :=
  if h1 : r.val ≤ i then ⟨i - r.val, by omega⟩
  else if h2 : r.val < j then r
  else ⟨s + j - r.val, by omega⟩

private def rotY (s i j : ℕ) (hi : i ≤ s) (_hj : j ≤ s) (r : Fin s) : Fin s :=
  if h1 : r.val < i then ⟨i - 1 - r.val, by omega⟩
  else if h2 : r.val < j then r
  else ⟨s + j - 1 - r.val, by omega⟩

private lemma rotX_invol {s i j : ℕ} (hij : i < j) (hj : j ≤ s) (r : Fin (s + 1)) :
    rotX s i j (by omega) hj (rotX s i j (by omega) hj r) = r := by
  apply Fin.ext
  unfold rotX
  by_cases h1 : r.val ≤ i
  · rw [dite_eq_left h1]; dsimp only
    rw [dite_eq_left (by omega : i - r.val ≤ i)]; dsimp only; omega
  · rw [dite_eq_right h1]
    by_cases h2 : r.val < j
    · rw [dite_eq_left h2, dite_eq_right h1, dite_eq_left h2]
    · rw [dite_eq_right h2]; dsimp only
      rw [dite_eq_right (by omega : ¬ (s + j - r.val ≤ i)),
          dite_eq_right (by omega : ¬ (s + j - r.val < j))]
      dsimp only; omega

private lemma rotY_invol {s i j : ℕ} (hij : i < j) (hj : j ≤ s) (r : Fin s) :
    rotY s i j (by omega) hj (rotY s i j (by omega) hj r) = r := by
  apply Fin.ext
  unfold rotY
  by_cases h1 : r.val < i
  · rw [dite_eq_left h1]; dsimp only
    rw [dite_eq_left (by omega : i - 1 - r.val < i)]; dsimp only; omega
  · rw [dite_eq_right h1]
    by_cases h2 : r.val < j
    · rw [dite_eq_left h2, dite_eq_right h1, dite_eq_left h2]
    · rw [dite_eq_right h2]; dsimp only
      rw [dite_eq_right (by omega : ¬ (s + j - 1 - r.val < i)),
          dite_eq_right (by omega : ¬ (s + j - 1 - r.val < j))]
      dsimp only; omega

private lemma rotX_inj {s i j : ℕ} (hij : i < j) (hj : j ≤ s) :
    Function.Injective (rotX s i j (by omega) hj) :=
  Function.LeftInverse.injective (rotX_invol hij hj)

private lemma rotY_inj {s i j : ℕ} (hij : i < j) (hj : j ≤ s) :
    Function.Injective (rotY s i j (by omega) hj) :=
  Function.LeftInverse.injective (rotY_invol hij hj)

/-- Unified path rotation reversing segments `0..i` and `j..s` while bridging via `y i` and `y (j-1)`.
    Works uniformly for prefix reversal (`j = s`), suffix reversal (`i = 0`), single-bridge (`j = i + 1`),
    and general two-bridge (`i < j`), preserving the exact sets of rows and internal labels! -/
private def rotatePath {R : α → β → Prop} {s : ℕ} (P : AltPath R s)
    (i j : Fin (s + 1)) (hij : i.val < j.val)
    (hi : R (P.x ⟨0, by omega⟩) (P.y ⟨i.val, by omega⟩))
    (hj : R (P.x ⟨s, by omega⟩) (P.y ⟨j.val - 1, by omega⟩)) : AltPath R s where
  x := fun r => P.x (rotX s i.val j.val (by omega) (by omega) r)
  y := fun r => P.y (rotY s i.val j.val (by omega) (by omega) r)
  hx := P.hx.comp (rotX_inj hij (by omega))
  hy := P.hy.comp (rotY_inj hij (by omega))
  hL := by
    intro r
    dsimp only [rotX, rotY]
    by_cases h1 : r.val < i.val
    · rw [dite_eq_left (by omega : r.val ≤ i.val), dite_eq_left h1]
      have hidx : (⟨i.val - r.val, by omega⟩ : Fin (s + 1)) =
          ⟨(⟨i.val - 1 - r.val, by omega⟩ : Fin s).val + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hidx]
      exact P.hR ⟨i.val - 1 - r.val, by omega⟩
    · by_cases h2 : r.val = i.val
      · rw [dite_eq_left (by omega : r.val ≤ i.val), dite_eq_right h1, dite_eq_left (by omega : r.val < j.val)]
        have hx0 : (⟨i.val - r.val, by omega⟩ : Fin (s + 1)) = ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega)
        have hyi : r = ⟨i.val, by omega⟩ := Fin.ext h2
        rw [hx0, hyi]
        exact hi
      · by_cases h3 : r.val < j.val
        · rw [dite_eq_right (by omega : ¬ (r.val ≤ i.val)), dite_eq_left h3, dite_eq_right h1, dite_eq_left h3]
          exact P.hL r
        · rw [dite_eq_right (by omega : ¬ (r.val ≤ i.val)), dite_eq_right h3, dite_eq_right h1, dite_eq_right h3]
          have hidx : (⟨s + j.val - r.val, by omega⟩ : Fin (s + 1)) =
              ⟨(⟨s + j.val - 1 - r.val, by omega⟩ : Fin s).val + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [hidx]
          exact P.hR ⟨s + j.val - 1 - r.val, by omega⟩
  hR := by
    intro r
    dsimp only [rotX, rotY]
    by_cases h1 : r.val < i.val
    · rw [dite_eq_left (by omega : r.val + 1 ≤ i.val), dite_eq_left h1]
      have hidx : (⟨i.val - (r.val + 1), by omega⟩ : Fin (s + 1)) =
          ⟨(⟨i.val - 1 - r.val, by omega⟩ : Fin s).val, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hidx]
      exact P.hL ⟨i.val - 1 - r.val, by omega⟩
    · by_cases h3 : r.val + 1 < j.val
      · rw [dite_eq_right (by omega : ¬ (r.val + 1 ≤ i.val)), dite_eq_left h3,
            dite_eq_right h1, dite_eq_left (by omega : r.val < j.val)]
        exact P.hR r
      · by_cases h4 : r.val + 1 = j.val
        · rw [dite_eq_right (by omega : ¬ (r.val + 1 ≤ i.val)), dite_eq_right h3,
              dite_eq_right h1, dite_eq_left (by omega : r.val < j.val)]
          have hxs : (⟨s + j.val - (r.val + 1), by omega⟩ : Fin (s + 1)) = ⟨s, by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          have hyj : r = ⟨j.val - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [hxs, hyj]
          exact hj
        · rw [dite_eq_right (by omega : ¬ (r.val + 1 ≤ i.val)), dite_eq_right h3,
              dite_eq_right h1, dite_eq_right (by omega : ¬ (r.val < j.val))]
          have hidx : (⟨s + j.val - (r.val + 1), by omega⟩ : Fin (s + 1)) =
              ⟨(⟨s + j.val - 1 - r.val, by omega⟩ : Fin s).val, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [hidx]
          exact P.hL ⟨s + j.val - 1 - r.val, by omega⟩

omit [Fintype α] [DecidableEq α] [Fintype β] in
private lemma rotatePath_image_y {R : α → β → Prop} {s : ℕ} (P : AltPath R s)
    (i j : Fin (s + 1)) (hij : i.val < j.val)
    (hi : R (P.x ⟨0, by omega⟩) (P.y ⟨i.val, by omega⟩))
    (hj : R (P.x ⟨s, by omega⟩) (P.y ⟨j.val - 1, by omega⟩)) :
    univ.image (rotatePath P i j hij hi hj).y = univ.image P.y := by
  ext w
  simp only [mem_image, mem_univ, true_and, rotatePath]
  constructor
  · rintro ⟨r, rfl⟩; exact ⟨rotY s i.val j.val (by omega) (by omega) r, rfl⟩
  · rintro ⟨r, rfl⟩
    exact ⟨rotY s i.val j.val (by omega) (by omega) r, by rw [rotY_invol hij (by omega)]⟩

omit [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] in
private lemma rotatePath_x0 {R : α → β → Prop} {s : ℕ} (P : AltPath R s)
    (i j : Fin (s + 1)) (hij : i.val < j.val)
    (hi : R (P.x ⟨0, by omega⟩) (P.y ⟨i.val, by omega⟩))
    (hj : R (P.x ⟨s, by omega⟩) (P.y ⟨j.val - 1, by omega⟩)) :
    (rotatePath P i j hij hi hj).x ⟨0, by omega⟩ = P.x i := by
  dsimp only [rotatePath, rotX]
  rw [dite_eq_left (Nat.zero_le _)]
  congr 1

omit [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] in
private lemma rotatePath_xs {R : α → β → Prop} {s : ℕ} (P : AltPath R s)
    (i j : Fin (s + 1)) (hij : i.val < j.val)
    (hi : R (P.x ⟨0, by omega⟩) (P.y ⟨i.val, by omega⟩))
    (hj : R (P.x ⟨s, by omega⟩) (P.y ⟨j.val - 1, by omega⟩)) :
    (rotatePath P i j hij hi hj).x ⟨s, by omega⟩ = P.x j := by
  dsimp only [rotatePath, rotX]
  rw [dite_eq_right (by omega : ¬ (s ≤ i.val)), dite_eq_right (by omega : ¬ (s < j.val))]
  congr 1; exact Fin.ext (by dsimp only; omega)

/-- Any maximal-length alternating path cannot have a cycle of length `2(s + 1)` in `R`. -/
private lemma no_cycle_of_max {k s : ℕ} (hk : 3 ≤ k)
    (hcardX : Fintype.card α = k) (hcardY : Fintype.card β = 2 * k - 1)
    {R : α → β → Prop} [DecidableRel R]
    (hdeg : ∀ x : α, k ≤ (univ.filter (R x)).card)
    (hno : ¬ HasBipCycle R k)
    (hs1 : 1 ≤ s) (hsk : s ≤ k - 1)
    (hmax : ¬ Nonempty (AltPath R (s + 1))) :
    ¬ HasBipCycle R (s + 1) := by
  intro hcyc
  by_cases htop : s = k - 1
  · have hEq : s + 1 = k := by omega
    rw [hEq] at hcyc
    exact hno hcyc
  · obtain ⟨xs, ys, hxs, hys, hadj⟩ := hcyc
    have hlt : (univ.image xs).card < (univ : Finset α).card := by
      rw [card_image_of_injective _ hxs, card_univ, Fintype.card_fin, card_univ, hcardX]; omega
    obtain ⟨x_new, _, hx_new⟩ := exists_mem_notMem_of_card_lt_card hlt
    have hx_ne : ∀ r : Fin (s + 1), xs r ≠ x_new := by
      intro r hr; exact hx_new (mem_image.mpr ⟨r, mem_univ _, hr⟩)
    -- `x_new` and `xs 0` share a label `w` because each has `≥ k` neighbours in `2k - 1` labels.
    have hinter : ((univ.filter (R x_new)) ∩ (univ.filter (R (xs ⟨0, by omega⟩)))).Nonempty := by
      rw [← card_pos]
      have h1 := hdeg x_new
      have h2 := hdeg (xs ⟨0, by omega⟩)
      have hun : ((univ.filter (R x_new)) ∪ (univ.filter (R (xs ⟨0, by omega⟩)))).card ≤ 2 * k - 1 := by
        calc _ ≤ (univ : Finset β).card := card_le_univ _
          _ = 2 * k - 1 := by rw [card_univ, hcardY]
      have hcu := card_union_add_card_inter (univ.filter (R x_new)) (univ.filter (R (xs ⟨0, by omega⟩)))
      omega
    obtain ⟨w, hw⟩ := hinter
    obtain ⟨hw1, hw2⟩ := mem_inter.mp hw
    have hRnew : R x_new w := (mem_filter.mp hw1).2
    have hR0 : R (xs ⟨0, by omega⟩) w := (mem_filter.mp hw2).2
    apply hmax
    by_cases hwY : w ∈ univ.image ys
    · -- Case A: `w = ys j` lies on the cycle. Traverse `x_new, ys j, xs (j+1), ..., xs j`.
      obtain ⟨j, _, rfl⟩ := mem_image.mp hwY
      refine ⟨{
        x := fun r =>
          if h0 : r.val = 0 then x_new
          else xs ⟨(j.val + r.val) % (s + 1), Nat.mod_lt _ (by omega)⟩
        y := fun r => ys ⟨(j.val + r.val) % (s + 1), Nat.mod_lt _ (by omega)⟩
        hx := by
          intro a b hab
          dsimp only at hab
          split_ifs at hab with ha hb hb
          · exact Fin.ext (by omega)
          · exact (hx_ne _ hab.symm).elim
          · exact (hx_ne _ hab).elim
          · have h1 := congrArg Fin.val (hxs hab)
            dsimp only at h1
            have ha1 : 1 ≤ a.val := by omega
            have hb1 : 1 ≤ b.val := by omega
            have ha2 : a.val ≤ s + 1 := by omega
            have hb2 : b.val ≤ s + 1 := by omega
            have hjLt := j.isLt
            apply Fin.ext
            by_cases hja : j.val + a.val < s + 1 <;> by_cases hjb : j.val + b.val < s + 1
            · rw [Nat.mod_eq_of_lt hja, Nat.mod_eq_of_lt hjb] at h1; omega
            · rw [Nat.mod_eq_of_lt hja, Nat.mod_eq_sub_mod (by omega),
                  Nat.mod_eq_of_lt (by omega)] at h1; omega
            · rw [Nat.mod_eq_of_lt hjb, Nat.mod_eq_sub_mod (by omega),
                  Nat.mod_eq_of_lt (by omega)] at h1; omega
            · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
                  Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h1; omega
        hy := by
          intro a b hab
          have h1 := congrArg Fin.val (hys hab)
          dsimp only at h1
          have ha := a.isLt; have hb := b.isLt; have hjLt := j.isLt
          apply Fin.ext
          by_cases hja : j.val + a.val < s + 1 <;> by_cases hjb : j.val + b.val < s + 1
          · rw [Nat.mod_eq_of_lt hja, Nat.mod_eq_of_lt hjb] at h1; omega
          · rw [Nat.mod_eq_of_lt hja, Nat.mod_eq_sub_mod (by omega),
                Nat.mod_eq_of_lt (by omega)] at h1; omega
          · rw [Nat.mod_eq_of_lt hjb, Nat.mod_eq_sub_mod (by omega),
                Nat.mod_eq_of_lt (by omega)] at h1; omega
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
                Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h1; omega
        hL := by
          intro r
          dsimp only
          by_cases hr : r.val = 0
          · rw [dite_eq_left hr]
            have hyr : (⟨(j.val + r.val) % (s + 1), Nat.mod_lt _ (by omega)⟩ : Fin (s + 1)) = j := by
              apply Fin.ext; dsimp only; rw [hr, Nat.add_zero, Nat.mod_eq_of_lt j.isLt]
            rw [hyr]; exact hRnew
          · rw [dite_eq_right hr]
            exact (hadj ⟨(j.val + r.val) % (s + 1), Nat.mod_lt _ (by omega)⟩).1
        hR := by
          intro r
          dsimp only
          rw [dite_eq_right (by omega : ¬ (r.val + 1 = 0))]
          have hstep : (⟨(j.val + (r.val + 1)) % (s + 1), Nat.mod_lt _ (by omega)⟩ : Fin (s + 1)) =
              ⟨((⟨(j.val + r.val) % (s + 1), Nat.mod_lt _ (by omega)⟩ : Fin (s + 1)).val + 1) % (s + 1),
                Nat.mod_lt _ (by omega)⟩ := by
            apply Fin.ext; dsimp only
            symm
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
          rw [hstep]
          exact (hadj ⟨(j.val + r.val) % (s + 1), Nat.mod_lt _ (by omega)⟩).2
      }⟩
    · -- Case B: `w ∉ image ys`. Prepend `x_new, w` to `xs 0, ys 0, ..., xs s`.
      have hw_ne : ∀ r : Fin (s + 1), ys r ≠ w := fun r hr => hwY (mem_image.mpr ⟨r, mem_univ _, hr⟩)
      refine ⟨{
        x := fun r =>
          if h0 : r.val = 0 then x_new else xs ⟨r.val - 1, by omega⟩
        y := fun r =>
          if h0 : r.val = 0 then w else ys ⟨r.val - 1, by omega⟩
        hx := by
          intro a b hab
          dsimp only at hab
          split_ifs at hab with ha hb hb
          · exact Fin.ext (by omega)
          · exact (hx_ne _ hab.symm).elim
          · exact (hx_ne _ hab).elim
          · have h1 := congrArg Fin.val (hxs hab); dsimp only at h1; exact Fin.ext (by omega)
        hy := by
          intro a b hab
          dsimp only at hab
          split_ifs at hab with ha hb hb
          · exact Fin.ext (by omega)
          · exact (hw_ne _ hab.symm).elim
          · exact (hw_ne _ hab).elim
          · have h1 := congrArg Fin.val (hys hab); dsimp only at h1; exact Fin.ext (by omega)
        hL := by
          intro r
          dsimp only
          by_cases hr : r.val = 0
          · rw [dite_eq_left hr, dite_eq_left hr]; exact hRnew
          · rw [dite_eq_right hr, dite_eq_right hr]; exact (hadj ⟨r.val - 1, by omega⟩).1
        hR := by
          intro r
          dsimp only
          rw [dite_eq_right (by omega : ¬ (r.val + 1 = 0))]
          by_cases hr : r.val = 0
          · rw [dite_eq_left hr]
            have hx0 : (⟨r.val + 1 - 1, by omega⟩ : Fin (s + 1)) = ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega)
            rw [hx0]; exact hR0
          · rw [dite_eq_right hr]
            have hstep : (⟨r.val + 1 - 1, by omega⟩ : Fin (s + 1)) =
                ⟨((⟨r.val - 1, by omega⟩ : Fin (s + 1)).val + 1) % (s + 1),
                  Nat.mod_lt _ (by omega)⟩ := by
              apply Fin.ext; dsimp only
              rw [show r.val - 1 + 1 = r.val by omega, Nat.mod_eq_of_lt (by omega)]; omega
            rw [hstep]
            exact (hadj ⟨r.val - 1, by omega⟩).2
      }⟩

omit [Fintype α] [DecidableEq α] in
/-- An alternating path cannot have a common external neighbour of its two endpoints when `R`
    avoids `2(s+1)`-cycles. -/
private lemma disjoint_ext_ends {R : α → β → Prop} [DecidableRel R] {s : ℕ}
    (P : AltPath R s) (hno : ¬ HasBipCycle R (s + 1)) :
    Disjoint ((univ.filter (R (P.x ⟨0, by omega⟩))) \ univ.image P.y)
      ((univ.filter (R (P.x ⟨s, by omega⟩))) \ univ.image P.y) := by
  rw [Finset.disjoint_left]
  intro w hw1 hw2
  obtain ⟨hR0, hwI⟩ := mem_sdiff.mp hw1
  obtain ⟨hRs, _⟩ := mem_sdiff.mp hw2
  have h0 : R (P.x ⟨0, by omega⟩) w := (mem_filter.mp hR0).2
  have hs : R (P.x ⟨s, by omega⟩) w := (mem_filter.mp hRs).2
  have hw_ne : ∀ r : Fin s, P.y r ≠ w := fun r hr => hwI (mem_image.mpr ⟨r, mem_univ _, hr⟩)
  apply hno
  refine ⟨P.x, fun r => if hr : r.val < s then P.y ⟨r.val, hr⟩ else w, P.hx, ?_, ?_⟩
  · intro a b hab
    dsimp only at hab
    split_ifs at hab with ha hb hb
    · have h1 := congrArg Fin.val (P.hy hab); dsimp only at h1; exact Fin.ext h1
    · exact (hw_ne _ hab).elim
    · exact (hw_ne _ hab.symm).elim
    · exact Fin.ext (by omega)
  · intro r
    dsimp only
    by_cases hr : r.val < s
    · rw [dite_eq_left hr]
      have h1 : P.x r = P.x ⟨(⟨r.val, hr⟩ : Fin s).val, by omega⟩ := rfl
      have h2 : P.x ⟨(r.val + 1) % (s + 1), Nat.mod_lt _ (by omega)⟩ =
          P.x ⟨(⟨r.val, hr⟩ : Fin s).val + 1, by omega⟩ := by
        congr 1; apply Fin.ext; dsimp only; rw [Nat.mod_eq_of_lt (by omega)]
      rw [h1, h2]
      exact ⟨P.hL ⟨r.val, hr⟩, P.hR ⟨r.val, hr⟩⟩
    · rw [dite_eq_right hr]
      have hrs : r = ⟨s, by omega⟩ := Fin.ext (by dsimp only; omega)
      have hnext : (⟨(r.val + 1) % (s + 1), Nat.mod_lt _ (by omega)⟩ : Fin (s + 1)) =
          ⟨0, by omega⟩ := by
        apply Fin.ext; dsimp only; rw [show r.val + 1 = s + 1 by omega, Nat.mod_self]
      rw [hnext]
      exact ⟨hrs.symm ▸ hs, h0⟩

/-- External neighbourhood of a row relative to a path's internal labels `I = image P.y`. -/
private def extNbhd (R : α → β → Prop) [DecidableRel R] {s : ℕ} (P : AltPath R s) (a : α) : Finset β :=
  (univ.filter (R a)) \ univ.image P.y

/-- `D(P)`: positions `i < s` where `x 0` sees `y i`. -/
private def pathD (R : α → β → Prop) [DecidableRel R] {s : ℕ} (P : AltPath R s) : Finset (Fin (s + 1)) :=
  univ.filter fun i => ∃ h : i.val < s, R (P.x ⟨0, by omega⟩) (P.y ⟨i.val, h⟩)

/-- `E(P)`: positions `j > 0` where `x s` sees `y (j - 1)`. -/
private def pathE (R : α → β → Prop) [DecidableRel R] {s : ℕ} (P : AltPath R s) : Finset (Fin (s + 1)) :=
  univ.filter fun j => ∃ h : 0 < j.val, R (P.x ⟨s, by omega⟩) (P.y ⟨j.val - 1, by omega⟩)

omit [Fintype α] [DecidableEq α] in
private lemma pathD_card_eq {R : α → β → Prop} [DecidableRel R] {s : ℕ} (P : AltPath R s) :
    (pathD R P).card = ((univ.filter (R (P.x ⟨0, by omega⟩))) ∩ univ.image P.y).card := by
  refine card_bij (fun i hi => P.y ⟨i.val, (mem_filter.mp hi).2.1⟩) ?_ ?_ ?_
  · intro i hi
    obtain ⟨_, hlt, hR⟩ := mem_filter.mp hi
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hR⟩, mem_image.mpr ⟨⟨i.val, hlt⟩, mem_univ _, rfl⟩⟩
  · intro i1 hi1 i2 hi2 heq
    have h1 := congrArg Fin.val (P.hy heq)
    dsimp only at h1
    exact Fin.ext h1
  · intro w hw
    obtain ⟨hw1, hw2⟩ := mem_inter.mp hw
    have hR : R (P.x ⟨0, by omega⟩) w := (mem_filter.mp hw1).2
    obtain ⟨r, _, rfl⟩ := mem_image.mp hw2
    exact ⟨⟨r.val, by omega⟩, mem_filter.mpr ⟨mem_univ _, r.isLt, hR⟩, rfl⟩

omit [Fintype α] [DecidableEq α] in
private lemma pathE_card_eq {R : α → β → Prop} [DecidableRel R] {s : ℕ} (P : AltPath R s) :
    (pathE R P).card = ((univ.filter (R (P.x ⟨s, by omega⟩))) ∩ univ.image P.y).card := by
  refine card_bij (fun j hj => P.y ⟨j.val - 1, by
      have hpos := (mem_filter.mp hj).2.1
      omega⟩) ?_ ?_ ?_
  · intro j hj
    obtain ⟨_, hpos, hR⟩ := mem_filter.mp hj
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hR⟩,
      mem_image.mpr ⟨⟨j.val - 1, by omega⟩, mem_univ _, rfl⟩⟩
  · intro j1 hj1 j2 hj2 heq
    have h1 := congrArg Fin.val (P.hy heq)
    dsimp only at h1
    have hp1 := (mem_filter.mp hj1).2.1
    have hp2 := (mem_filter.mp hj2).2.1
    exact Fin.ext (by omega)
  · intro w hw
    obtain ⟨hw1, hw2⟩ := mem_inter.mp hw
    have hR : R (P.x ⟨s, by omega⟩) w := (mem_filter.mp hw1).2
    obtain ⟨r, _, rfl⟩ := mem_image.mp hw2
    refine ⟨⟨r.val + 1, by omega⟩, mem_filter.mpr ⟨mem_univ _, by dsimp only; omega, ?_⟩, ?_⟩
    · have hidx : (⟨r.val + 1 - 1, by omega⟩ : Fin s) = r := Fin.ext (by dsimp only; omega)
      rw [hidx]; exact hR
    · congr 1

omit [Fintype α] [DecidableEq α] in
private lemma extNbhd_add_inter {R : α → β → Prop} [DecidableRel R] {s : ℕ}
    (P : AltPath R s) (a : α) :
    (extNbhd R P a).card + ((univ.filter (R a)) ∩ univ.image P.y).card =
      (univ.filter (R a)).card := by
  unfold extNbhd
  rw [add_comm, card_inter_add_card_sdiff]

omit [Fintype α] [DecidableEq α] in
private lemma extNbhd_disjoint_of_DE {R : α → β → Prop} [DecidableRel R] {s : ℕ}
    (P : AltPath R s) (hno : ¬ HasBipCycle R (s + 1))
    {i j : Fin (s + 1)} (hi : i ∈ pathD R P) (hj : j ∈ pathE R P) (hij : i.val < j.val) :
    Disjoint (extNbhd R P (P.x i)) (extNbhd R P (P.x j)) := by
  obtain ⟨_, hlt, hRi⟩ := mem_filter.mp hi
  obtain ⟨_, hpos, hRj⟩ := mem_filter.mp hj
  let P' := rotatePath P i j hij hRi hRj
  have hdisj := disjoint_ext_ends P' hno
  have hI : univ.image P'.y = univ.image P.y := rotatePath_image_y P i j hij hRi hRj
  have hx0 : P'.x ⟨0, by omega⟩ = P.x i := rotatePath_x0 P i j hij hRi hRj
  have hxs : P'.x ⟨s, by omega⟩ = P.x j := rotatePath_xs P i j hij hRi hRj
  unfold extNbhd
  rw [← hI, ← hx0, ← hxs]
  exact hdisj

omit [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] in
private lemma pathD_zero_mem {R : α → β → Prop} [DecidableRel R] {s : ℕ}
    (hs : 1 ≤ s) (P : AltPath R s) : (⟨0, by omega⟩ : Fin (s + 1)) ∈ pathD R P :=
  mem_filter.mpr ⟨mem_univ _, by dsimp only; omega, P.hL ⟨0, by omega⟩⟩

omit [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] in
private lemma pathE_last_mem {R : α → β → Prop} [DecidableRel R] {s : ℕ}
    (hs : 1 ≤ s) (P : AltPath R s) : (⟨s, by omega⟩ : Fin (s + 1)) ∈ pathE R P := by
  refine mem_filter.mpr ⟨mem_univ _, by dsimp only; omega, ?_⟩
  have hidx : (⟨s - 1 + 1, by omega⟩ : Fin (s + 1)) = ⟨s, by omega⟩ := Fin.ext (by dsimp only; omega)
  have h := P.hR ⟨s - 1, by omega⟩
  simpa [hidx] using h

omit [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] in
private lemma zero_notMem_pathE {R : α → β → Prop} [DecidableRel R] {s : ℕ}
    (P : AltPath R s) : (⟨0, by omega⟩ : Fin (s + 1)) ∉ pathE R P := by
  intro h
  exact Nat.lt_irrefl 0 (mem_filter.mp h).2.1

omit [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] in
private lemma last_notMem_pathD {R : α → β → Prop} [DecidableRel R] {s : ℕ}
    (P : AltPath R s) : (⟨s, by omega⟩ : Fin (s + 1)) ∉ pathD R P := by
  intro h
  exact Nat.lt_irrefl s (mem_filter.mp h).2.1

omit [Fintype α] [DecidableEq α] in
/-- Core counting identities on any `AltPath R s` when `R` avoids `2(s+1)`-cycles. -/
private lemma path_counting {k s : ℕ}
    (hcardY : Fintype.card β = 2 * k - 1)
    {R : α → β → Prop} [DecidableRel R]
    (hdeg : ∀ x : α, k ≤ (univ.filter (R x)).card)
    (hs1 : 1 ≤ s) (hsk : s ≤ k - 1)
    (P : AltPath R s) (hno : ¬ HasBipCycle R (s + 1)) :
    pathD R P ∪ pathE R P = univ ∧
    (extNbhd R P (P.x ⟨0, by omega⟩)).card + (pathD R P).card = k ∧
    (extNbhd R P (P.x ⟨s, by omega⟩)).card + (pathE R P).card = k ∧
    (∀ i ∈ pathD R P ∩ pathE R P,
      (extNbhd R P (P.x i)).card = 1 ∧ s = k - 1 ∧
      ∀ r : Fin s, R (P.x i) (P.y r)) ∧
    univ \ univ.image P.y =
      extNbhd R P (P.x ⟨0, by omega⟩) ∪ extNbhd R P (P.x ⟨s, by omega⟩) ∪
      (pathD R P ∩ pathE R P).biUnion (fun i => extNbhd R P (P.x i)) := by
  let O := (univ : Finset β) \ univ.image P.y
  let A := extNbhd R P (P.x ⟨0, by omega⟩)
  let B := extNbhd R P (P.x ⟨s, by omega⟩)
  let D := pathD R P
  let E := pathE R P
  let H := D ∩ E
  let M := H.biUnion (fun i => extNbhd R P (P.x i))
  have hI_card : (univ.image P.y).card = s := by
    rw [card_image_of_injective _ P.hy, card_univ, Fintype.card_fin]
  have hO_card : O.card = 2 * k - 1 - s := by
    have hsub : univ.image P.y ⊆ (univ : Finset β) := subset_univ _
    rw [card_sdiff_of_subset hsub, card_univ, hcardY, hI_card]
  have hA_sub : A ⊆ O := sdiff_subset_sdiff (subset_univ _) (Subset.refl _)
  have hB_sub : B ⊆ O := sdiff_subset_sdiff (subset_univ _) (Subset.refl _)
  have hM_sub : M ⊆ O := by
    intro w hw
    obtain ⟨i, _, hwi⟩ := mem_biUnion.mp hw
    exact sdiff_subset_sdiff (subset_univ _) (Subset.refl _) hwi
  have hAB : Disjoint A B := disjoint_ext_ends P hno
  have hAM : Disjoint A M := by
    rw [Finset.disjoint_left]
    intro w hwA hwM
    obtain ⟨i, hiH, hwi⟩ := mem_biUnion.mp hwM
    have hiE : i ∈ E := (mem_inter.mp hiH).2
    have hpos : 0 < i.val := (mem_filter.mp hiE).2.1
    exact Finset.disjoint_left.mp (extNbhd_disjoint_of_DE P hno (pathD_zero_mem hs1 P) hiE hpos) hwA hwi
  have hBM : Disjoint B M := by
    rw [Finset.disjoint_left]
    intro w hwB hwM
    obtain ⟨i, hiH, hwi⟩ := mem_biUnion.mp hwM
    have hiD : i ∈ D := (mem_inter.mp hiH).1
    have hlt : i.val < s := (mem_filter.mp hiD).2.1
    exact Finset.disjoint_left.mp (extNbhd_disjoint_of_DE P hno hiD (pathE_last_mem hs1 P) hlt) hwi hwB
  have hM_pw : (H : Set (Fin (s + 1))).PairwiseDisjoint (fun i => extNbhd R P (P.x i)) := by
    intro i hi j hj hne
    dsimp only [Function.onFun]
    have hiD : i ∈ D := (mem_inter.mp hi).1
    have hiE : i ∈ E := (mem_inter.mp hi).2
    have hjD : j ∈ D := (mem_inter.mp hj).1
    have hjE : j ∈ E := (mem_inter.mp hj).2
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact extNbhd_disjoint_of_DE P hno hiD hjE hlt
    · exact (extNbhd_disjoint_of_DE P hno hjD hiE hgt).symm
  have hM_card : M.card = ∑ i ∈ H, (extNbhd R P (P.x i)).card := card_biUnion hM_pw
  have hABM_sub : A ∪ B ∪ M ⊆ O := union_subset (union_subset hA_sub hB_sub) hM_sub
  have hABM_card : (A ∪ B ∪ M).card = A.card + B.card + M.card := by
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hAM, hBM⟩), card_union_of_disjoint hAB]
  have hEach_ge : ∀ a : α, k - s ≤ (extNbhd R P a).card := by
    intro a
    have h1 := extNbhd_add_inter P a
    have h2 : ((univ.filter (R a)) ∩ univ.image P.y).card ≤ s := by
      calc _ ≤ (univ.image P.y).card := card_le_card inter_subset_right
        _ = s := hI_card
    have h3 := hdeg a
    omega
  have hM_ge : H.card * (k - s) ≤ M.card := by
    rw [hM_card]
    calc H.card * (k - s) = ∑ _i ∈ H, (k - s) := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ i ∈ H, (extNbhd R P (P.x i)).card := sum_le_sum fun i _ => hEach_ge (P.x i)
  have hH_le_M : H.card ≤ M.card := by
    have h1 : 1 ≤ k - s := by omega
    calc H.card = H.card * 1 := (Nat.mul_one _).symm
      _ ≤ H.card * (k - s) := Nat.mul_le_mul_left _ h1
      _ ≤ M.card := hM_ge
  have hAD_ge : k ≤ A.card + D.card := by
    rw [pathD_card_eq, extNbhd_add_inter]; exact hdeg _
  have hBE_ge : k ≤ B.card + E.card := by
    rw [pathE_card_eq, extNbhd_add_inter]; exact hdeg _
  have hDE_union_le : (D ∪ E).card ≤ s + 1 := by
    calc (D ∪ E).card ≤ (univ : Finset (Fin (s + 1))).card := card_le_univ _
      _ = s + 1 := by rw [card_univ, Fintype.card_fin]
  have hDE_eq : (D ∪ E).card + H.card = D.card + E.card := card_union_add_card_inter D E
  have hABM_le_O : (A ∪ B ∪ M).card ≤ O.card := card_le_card hABM_sub
  -- Pin all inequalities to exact equality!
  have hDE_card : (D ∪ E).card = s + 1 := by omega
  have hDE_univ : D ∪ E = univ :=
    eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ, Fintype.card_fin]; exact hDE_card.ge)
  have hAD_eq : A.card + D.card = k := by omega
  have hBE_eq : B.card + E.card = k := by omega
  have hM_eq_H : M.card = H.card := by omega
  have hABM_eq_O : A ∪ B ∪ M = O :=
    eq_of_subset_of_card_le hABM_sub (by omega)
  refine ⟨hDE_univ, hAD_eq, hBE_eq, ?_, hABM_eq_O.symm⟩
  intro i hiH
  have hge1 : 1 ≤ (extNbhd R P (P.x i)).card := by have := hEach_ge (P.x i); omega
  have hsum_eq : ∑ j ∈ H, (extNbhd R P (P.x j)).card = ∑ _j ∈ H, 1 := by
    rw [sum_const, smul_eq_mul, Nat.mul_one, ← hM_card, hM_eq_H]
  have hle1 : (extNbhd R P (P.x i)).card = 1 := by
    by_contra hne
    have hgt : 2 ≤ (extNbhd R P (P.x i)).card := by omega
    have hrest : ∑ j ∈ H.erase i, 1 ≤ ∑ j ∈ H.erase i, (extNbhd R P (P.x j)).card :=
      sum_le_sum fun j _ => by have := hEach_ge (P.x j); omega
    have hsplit1 := add_sum_erase H (fun j => (extNbhd R P (P.x j)).card) hiH
    have hsplit2 := add_sum_erase H (fun _ => (1 : ℕ)) hiH
    omega
  have hks : s = k - 1 := by have := hEach_ge (P.x i); omega
  have hallI : ∀ r : Fin s, R (P.x i) (P.y r) := by
    have h1 := extNbhd_add_inter P (P.x i)
    have hdeg_i := hdeg (P.x i)
    have hinter_ge : s ≤ ((univ.filter (R (P.x i))) ∩ univ.image P.y).card := by omega
    have hEqI : (univ.filter (R (P.x i))) ∩ univ.image P.y = univ.image P.y :=
      eq_of_subset_of_card_le inter_subset_right (by rw [hI_card]; exact hinter_ge)
    intro r
    have hmem : P.y r ∈ (univ.filter (R (P.x i))) ∩ univ.image P.y := by
      rw [hEqI]; exact mem_image.mpr ⟨r, mem_univ _, rfl⟩
    exact (mem_filter.mp (mem_inter.mp hmem).1).2
  exact ⟨hle1, hks, hallI⟩

/-- Every maximal-length alternating path uses all `k` rows (`s = k - 1`). -/
private lemma max_path_len {k s : ℕ} (hk : 3 ≤ k)
    (hcardX : Fintype.card α = k) (hcardY : Fintype.card β = 2 * k - 1)
    {R : α → β → Prop} [DecidableRel R]
    (hdeg : ∀ x : α, k ≤ (univ.filter (R x)).card)
    (hno : ¬ HasBipCycle R k)
    (hs1 : 1 ≤ s) (hsk : s ≤ k - 1)
    (P : AltPath R s) (hmax : ¬ Nonempty (AltPath R (s + 1))) :
    s = k - 1 := by
  by_contra hne
  have hlt : s < k - 1 := by omega
  have hno_cyc := no_cycle_of_max hk hcardX hcardY hdeg hno hs1 hsk hmax
  obtain ⟨_, _, _, hH, hO_eq⟩ := path_counting hcardY hdeg hs1 hsk P hno_cyc
  have hH_empty : pathD R P ∩ pathE R P = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro i hi
    have := (hH i hi).2.1
    omega
  rw [hH_empty, biUnion_empty, union_empty] at hO_eq
  -- Pick a fresh row `x_new ∉ image P.x`.
  have hcard_lt : (univ.image P.x).card < (univ : Finset α).card := by
    rw [card_image_of_injective _ P.hx, card_univ, Fintype.card_fin, card_univ, hcardX]; omega
  obtain ⟨x_new, _, hx_new⟩ := exists_mem_notMem_of_card_lt_card hcard_lt
  have hx_ne : ∀ r : Fin (s + 1), P.x r ≠ x_new := fun r hr => hx_new (mem_image.mpr ⟨r, mem_univ _, hr⟩)
  -- `x_new` has an external neighbour `w ∈ O = A ∪ B`.
  have hext_pos : (extNbhd R P x_new).Nonempty := by
    rw [← card_pos]
    have h1 := extNbhd_add_inter P x_new
    have h2 : ((univ.filter (R x_new)) ∩ univ.image P.y).card ≤ s := by
      calc _ ≤ (univ.image P.y).card := card_le_card inter_subset_right
        _ = s := by rw [card_image_of_injective _ P.hy, card_univ, Fintype.card_fin]
    have h3 := hdeg x_new
    omega
  obtain ⟨w, hw⟩ := hext_pos
  have hRnew : R x_new w := (mem_filter.mp (mem_sdiff.mp hw).1).2
  have hw_notI : w ∉ univ.image P.y := (mem_sdiff.mp hw).2
  have hw_ne : ∀ r : Fin s, P.y r ≠ w := fun r hr => hw_notI (mem_image.mpr ⟨r, mem_univ _, hr⟩)
  have hwO : w ∈ univ \ univ.image P.y := mem_sdiff.mpr ⟨mem_univ _, hw_notI⟩
  rw [hO_eq] at hwO
  apply hmax
  rcases mem_union.mp hwO with hwA | hwB
  · -- Prepend `x_new, w` before `P.x 0`.
    have hR0 : R (P.x ⟨0, by omega⟩) w := (mem_filter.mp (mem_sdiff.mp hwA).1).2
    refine ⟨{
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
          have h0 : (⟨r.val + 1 - 1, by omega⟩ : Fin (s + 1)) = ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [h0]; exact hR0
        · rw [dite_eq_right hr]
          have hidx : (⟨r.val + 1 - 1, by omega⟩ : Fin (s + 1)) = ⟨(⟨r.val - 1, by omega⟩ : Fin s).val + 1, by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          rw [hidx]; exact P.hR ⟨r.val - 1, by omega⟩
    }⟩
  · -- Append `w, x_new` after `P.x s`.
    have hRs : R (P.x ⟨s, by omega⟩) w := (mem_filter.mp (mem_sdiff.mp hwB).1).2
    refine ⟨{
      x := fun r => if hr : r.val ≤ s then P.x ⟨r.val, by omega⟩ else x_new
      y := fun r => if hr : r.val < s then P.y ⟨r.val, hr⟩ else w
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
        intro r; dsimp only; by_cases hr : r.val < s
        · rw [dite_eq_left (by omega : r.val ≤ s), dite_eq_left hr]; exact P.hL ⟨r.val, hr⟩
        · rw [dite_eq_left (by omega : r.val ≤ s), dite_eq_right hr]
          have hrs : (⟨r.val, by omega⟩ : Fin (s + 1)) = ⟨s, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [hrs]; exact hRs
      hR := by
        intro r; dsimp only; by_cases hr : r.val < s
        · rw [dite_eq_left (by omega : r.val + 1 ≤ s), dite_eq_left hr]; exact P.hR ⟨r.val, hr⟩
        · rw [dite_eq_right (by omega : ¬ (r.val + 1 ≤ s)), dite_eq_right hr]; exact hRnew
    }⟩

/-- Case 1 of Lemma 1: if some spanning path has a common position `i ∈ D ∩ E`, then all `k` rows
    share the `(k - 1)`-core `I` and each has a unique distinct private label outside `I`. -/
private lemma row_lemma_case_common {k : ℕ} (hk : 3 ≤ k)
    (hcardX : Fintype.card α = k) (hcardY : Fintype.card β = 2 * k - 1)
    {R : α → β → Prop} [DecidableRel R]
    (hdeg : ∀ x : α, k ≤ (univ.filter (R x)).card)
    (hno : ¬ HasBipCycle R k)
    (P : AltPath R (k - 1)) (hnon : (pathD R P ∩ pathE R P).Nonempty) :
    ∃ (I : Finset β) (priv : α → β),
      I.card = k - 1 ∧ Function.Injective priv ∧ (∀ x, priv x ∉ I) ∧
      ∀ x y, R x y ↔ y ∈ I ∨ y = priv x := by
  have hno' : ¬ HasBipCycle R ((k - 1) + 1) := by rwa [show (k - 1) + 1 = k by omega]
  obtain ⟨i, hiH⟩ := hnon
  obtain ⟨_, _, _, hH_P, _⟩ := path_counting hcardY hdeg (by omega) (le_refl _) P hno'
  have hiD : i ∈ pathD R P := (mem_inter.mp hiH).1
  have hiE : i ∈ pathE R P := (mem_inter.mp hiH).2
  have hlt_i : i.val < k - 1 := (mem_filter.mp hiD).2.1
  have hpos_i : 0 < i.val := (mem_filter.mp hiE).2.1
  have hRi : R (P.x ⟨0, by omega⟩) (P.y ⟨i.val, hlt_i⟩) := (mem_filter.mp hiD).2.2
  have hlast_E := pathE_last_mem (by omega : 1 ≤ k - 1) P
  have hRlast : R (P.x ⟨k - 1, by omega⟩) (P.y ⟨(k - 1) - 1, by omega⟩) := (mem_filter.mp hlast_E).2.2
  -- Step 1: prefix rotation `P1 := rotatePath P i (k - 1)`.
  let P1 := rotatePath P i ⟨k - 1, by omega⟩ hlt_i hRi hRlast
  have hI1 : univ.image P1.y = univ.image P.y := rotatePath_image_y P i ⟨k - 1, by omega⟩ hlt_i hRi hRlast
  have hP1_x0_allI : ∀ w ∈ univ.image P1.y, R (P1.x ⟨0, by omega⟩) w := by
    intro w hw
    rw [hI1] at hw
    obtain ⟨r, _, rfl⟩ := mem_image.mp hw
    rw [rotatePath_x0]
    exact (hH_P i hiH).2.2 r
  have h1_in_D1 : (⟨1, by omega⟩ : Fin ((k - 1) + 1)) ∈ pathD R P1 := by
    refine mem_filter.mpr ⟨mem_univ _, by dsimp only; omega, ?_⟩
    exact hP1_x0_allI _ (mem_image.mpr ⟨⟨1, by omega⟩, mem_univ _, rfl⟩)
  have h1_in_E1 : (⟨1, by omega⟩ : Fin ((k - 1) + 1)) ∈ pathE R P1 := by
    refine mem_filter.mpr ⟨mem_univ _, by dsimp only; omega, ?_⟩
    have hxs1 : P1.x ⟨k - 1, by omega⟩ = P.x ⟨k - 1, by omega⟩ := rotatePath_xs P i ⟨k - 1, by omega⟩ hlt_i hRi hRlast
    have hy01 : P1.y ⟨0, by omega⟩ = P.y ⟨i.val - 1, by omega⟩ := by
      dsimp only [P1, rotatePath, rotY]
      rw [dite_eq_left (by omega : 0 < i.val)]
      congr 1
    dsimp only
    rw [hxs1, hy01]
    exact (mem_filter.mp hiE).2.2
  obtain ⟨_, _, _, hH_P1, _⟩ := path_counting hcardY hdeg (by omega) (le_refl _) P1 hno'
  have hP1_x1_allI : ∀ w ∈ univ.image P1.y, R (P1.x ⟨1, by omega⟩) w := by
    intro w hw
    obtain ⟨r, _, rfl⟩ := mem_image.mp hw
    exact (hH_P1 ⟨1, by omega⟩ (mem_inter.mpr ⟨h1_in_D1, h1_in_E1⟩)).2.2 r
  -- Step 2: single-bridge suffix rotation `P2 := rotatePath P1 0 1`.
  have h0_in_D1 := pathD_zero_mem (by omega : 1 ≤ k - 1) P1
  let P2 := rotatePath P1 ⟨0, by omega⟩ ⟨1, by omega⟩ (by dsimp only; omega)
    (mem_filter.mp h0_in_D1).2.2 (mem_filter.mp h1_in_E1).2.2
  have hI2 : univ.image P2.y = univ.image P1.y :=
    rotatePath_image_y P1 ⟨0, by omega⟩ ⟨1, by omega⟩ (by dsimp only; omega)
      (mem_filter.mp h0_in_D1).2.2 (mem_filter.mp h1_in_E1).2.2
  have hP2_x0_allI : ∀ w ∈ univ.image P2.y, R (P2.x ⟨0, by omega⟩) w := by
    rw [hI2, rotatePath_x0]; exact hP1_x0_allI
  have hP2_xs_allI : ∀ w ∈ univ.image P2.y, R (P2.x ⟨k - 1, by omega⟩) w := by
    rw [hI2, rotatePath_xs]; exact hP1_x1_allI
  -- Every interior position `0 < r < k - 1` lies in `D(P2) ∩ E(P2)`!
  have hint_in_H2 : ∀ r : Fin ((k - 1) + 1), 0 < r.val → r.val < k - 1 →
      r ∈ pathD R P2 ∩ pathE R P2 := by
    intro r hr0 hrk
    refine mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hrk, ?_⟩,
      mem_filter.mpr ⟨mem_univ _, hr0, ?_⟩⟩
    · exact hP2_x0_allI _ (mem_image.mpr ⟨⟨r.val, hrk⟩, mem_univ _, rfl⟩)
    · exact hP2_xs_allI _ (mem_image.mpr ⟨⟨r.val - 1, by omega⟩, mem_univ _, rfl⟩)
  obtain ⟨_, hAD2, hBE2, hH_P2, _⟩ := path_counting hcardY hdeg (by omega) (le_refl _) P2 hno'
  -- Every `r : Fin ((k - 1) + 1)` sees ALL of `I := image P2.y` and has `|extNbhd P2 (P2.x r)| = 1`!
  let I := univ.image P2.y
  have hI_card : I.card = k - 1 := by
    rw [card_image_of_injective _ P2.hy, card_univ, Fintype.card_fin]
  have hP2_surj : Function.Surjective P2.x := by
    have hcard_eq : Fintype.card (Fin ((k - 1) + 1)) = Fintype.card α := by
      rw [Fintype.card_fin, hcardX]; omega
    exact (Finite.injective_iff_surjective_of_equiv (Fintype.equivOfCardEq hcard_eq)).mp P2.hx
  have hD2_card : (pathD R P2).card = k - 1 := by
    rw [pathD_card_eq]
    have hEq : (univ.filter (R (P2.x ⟨0, by omega⟩))) ∩ I = I := by
      ext w; simp only [mem_inter, mem_filter, mem_univ, true_and]
      exact ⟨fun h => h.2, fun hw => ⟨hP2_x0_allI w hw, hw⟩⟩
    rw [hEq, hI_card]
  have hE2_card : (pathE R P2).card = k - 1 := by
    rw [pathE_card_eq]
    have hEq : (univ.filter (R (P2.x ⟨k - 1, by omega⟩))) ∩ I = I := by
      ext w; simp only [mem_inter, mem_filter, mem_univ, true_and]
      exact ⟨fun h => h.2, fun hw => ⟨hP2_xs_allI w hw, hw⟩⟩
    rw [hEq, hI_card]
  have hExt_card_one : ∀ r : Fin ((k - 1) + 1),
      (extNbhd R P2 (P2.x r)).card = 1 ∧ (∀ w ∈ I, R (P2.x r) w) := by
    intro r
    by_cases hr0 : r.val = 0
    · have hEq : r = ⟨0, by omega⟩ := Fin.ext hr0
      rw [hEq]; exact ⟨by omega, hP2_x0_allI⟩
    · by_cases hrk : r.val = k - 1
      · have hEq : r = ⟨k - 1, by omega⟩ := Fin.ext hrk
        rw [hEq]; exact ⟨by omega, hP2_xs_allI⟩
      · have hrH := hint_in_H2 r (by omega) (by omega)
        refine ⟨(hH_P2 r hrH).1, ?_⟩
        intro w hw
        obtain ⟨t, _, rfl⟩ := mem_image.mp hw
        exact (hH_P2 r hrH).2.2 t
  -- Pairwise disjointness of `extNbhd R P2 (P2.x r)` across all `r`!
  have hExt_disj : ∀ r1 r2 : Fin ((k - 1) + 1), r1 ≠ r2 →
      Disjoint (extNbhd R P2 (P2.x r1)) (extNbhd R P2 (P2.x r2)) := by
    intro r1 r2 hne
    have hD_of_lt : ∀ r : Fin ((k - 1) + 1), r.val < k - 1 → r ∈ pathD R P2 := by
      intro r hr
      exact mem_filter.mpr ⟨mem_univ _, hr, hP2_x0_allI _ (mem_image.mpr ⟨⟨r.val, hr⟩, mem_univ _, rfl⟩)⟩
    have hE_of_pos : ∀ r : Fin ((k - 1) + 1), 0 < r.val → r ∈ pathE R P2 := by
      intro r hr
      exact mem_filter.mpr ⟨mem_univ _, hr, hP2_xs_allI _ (mem_image.mpr ⟨⟨r.val - 1, by omega⟩, mem_univ _, rfl⟩)⟩
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact extNbhd_disjoint_of_DE P2 hno' (hD_of_lt r1 (by omega)) (hE_of_pos r2 (by omega)) hlt
    · exact (extNbhd_disjoint_of_DE P2 hno' (hD_of_lt r2 (by omega)) (hE_of_pos r1 (by omega)) hgt).symm
  -- Extract the unique private label `priv x` for every `x : α`.
  have hpriv_ex : ∀ x : α, ∃ p : β, extNbhd R P2 x = {p} := by
    intro x
    obtain ⟨r, rfl⟩ := hP2_surj x
    exact card_eq_one.mp (hExt_card_one r).1
  choose priv hpriv using hpriv_ex
  refine ⟨I, priv, hI_card, ?_, ?_, ?_⟩
  · intro x1 x2 hEq
    obtain ⟨r1, rfl⟩ := hP2_surj x1
    obtain ⟨r2, rfl⟩ := hP2_surj x2
    by_contra hne
    have hrne : r1 ≠ r2 := fun h => hne (congrArg P2.x h)
    have hdisj := hExt_disj r1 r2 hrne
    rw [hpriv (P2.x r1), hpriv (P2.x r2), hEq] at hdisj
    exact Finset.disjoint_left.mp hdisj (mem_singleton_self _) (mem_singleton_self _)
  · intro x
    have hmem : priv x ∈ extNbhd R P2 x := by rw [hpriv x]; exact mem_singleton_self _
    exact (mem_sdiff.mp hmem).2
  · intro x y
    obtain ⟨r, rfl⟩ := hP2_surj x
    constructor
    · intro hR
      by_cases hyI : y ∈ I
      · exact Or.inl hyI
      · right
        have hmem : y ∈ extNbhd R P2 (P2.x r) := mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, hR⟩, hyI⟩
        rw [hpriv (P2.x r)] at hmem
        exact mem_singleton.mp hmem
    · rintro (hyI | rfl)
      · exact (hExt_card_one r).2 y hyI
      · have hmem : priv (P2.x r) ∈ extNbhd R P2 (P2.x r) := by
          rw [hpriv (P2.x r)]; exact mem_singleton_self _
        exact (mem_filter.mp (mem_sdiff.mp hmem).1).2

/-- Case 2 of Lemma 1: if no spanning path has a common position (`D ∩ E = ∅`), then the rows split
    into two nonempty classes whose neighbourhoods are `Y₁ ∪ {z}` and `Y₂ ∪ {z}` (`|Yᵢ| = k - 1`). -/
private lemma row_lemma_case_two {k : ℕ} (hk : 3 ≤ k)
    (hcardX : Fintype.card α = k) (hcardY : Fintype.card β = 2 * k - 1)
    {R : α → β → Prop} [DecidableRel R]
    (hdeg : ∀ x : α, k ≤ (univ.filter (R x)).card)
    (hno : ¬ HasBipCycle R k)
    (hnone : ∀ Q : AltPath R (k - 1), pathD R Q ∩ pathE R Q = ∅)
    (P : AltPath R (k - 1)) :
    ∃ (Y1 Y2 : Finset β) (z : β) (X1 X2 : Finset α),
      Y1.card = k - 1 ∧ Y2.card = k - 1 ∧ Disjoint Y1 Y2 ∧ z ∉ Y1 ∧ z ∉ Y2 ∧
      Disjoint X1 X2 ∧ X1 ∪ X2 = univ ∧ X1.Nonempty ∧ X2.Nonempty ∧
      (∀ x ∈ X1, ∀ y, R x y ↔ y ∈ Y1 ∨ y = z) ∧
      (∀ x ∈ X2, ∀ y, R x y ↔ y ∈ Y2 ∨ y = z) := by
  have hno' : ¬ HasBipCycle R ((k - 1) + 1) := by rwa [show (k - 1) + 1 = k by omega]
  have hs1 : 1 ≤ k - 1 := by omega
  -- Helper: on any spanning path `Q`, `D(Q)` and `E(Q)` partition `Fin k`, `O(Q) = A(Q) ⊔ B(Q)`,
  -- every `D`-row has `extNbhd = A(Q)`, every `E`-row has `extNbhd = B(Q)`,
  -- and `D(Q) = {r | r < |B(Q)|}`, `E(Q) = {r | |B(Q)| ≤ r}`.
  have hExt_D : ∀ (Q : AltPath R (k - 1)) (i : Fin ((k - 1) + 1)), i ∈ pathD R Q →
      extNbhd R Q (Q.x i) = extNbhd R Q (Q.x ⟨0, by omega⟩) := by
    intro Q i hiD
    have hlt : i.val < k - 1 := (mem_filter.mp hiD).2.1
    have hRi := (mem_filter.mp hiD).2.2
    have hlastE := pathE_last_mem hs1 Q
    have hRlast := (mem_filter.mp hlastE).2.2
    let Q' := rotatePath Q i ⟨k - 1, by omega⟩ hlt hRi hRlast
    have hI' : univ.image Q'.y = univ.image Q.y := rotatePath_image_y Q i ⟨k - 1, by omega⟩ hlt hRi hRlast
    obtain ⟨_, _, _, _, hOQ⟩ := path_counting hcardY hdeg hs1 (le_refl _) Q hno'
    obtain ⟨_, _, _, _, hOQ'⟩ := path_counting hcardY hdeg hs1 (le_refl _) Q' hno'
    rw [hnone Q, biUnion_empty, union_empty] at hOQ
    rw [hnone Q', biUnion_empty, union_empty] at hOQ'
    have hdisjQ := disjoint_ext_ends Q hno'
    have hdisjQ' := disjoint_ext_ends Q' hno'
    have hB_eq : extNbhd R Q' (Q'.x ⟨k - 1, by omega⟩) = extNbhd R Q (Q.x ⟨k - 1, by omega⟩) := by
      unfold extNbhd; rw [hI', rotatePath_xs]
    have hA_eq : extNbhd R Q' (Q'.x ⟨0, by omega⟩) = extNbhd R Q (Q.x i) := by
      unfold extNbhd; rw [hI', rotatePath_x0]
    have hun_eq : extNbhd R Q (Q.x i) ∪ extNbhd R Q (Q.x ⟨k - 1, by omega⟩) =
        extNbhd R Q (Q.x ⟨0, by omega⟩) ∪ extNbhd R Q (Q.x ⟨k - 1, by omega⟩) :=
      calc extNbhd R Q (Q.x i) ∪ extNbhd R Q (Q.x ⟨k - 1, by omega⟩)
          = extNbhd R Q' (Q'.x ⟨0, by omega⟩) ∪ extNbhd R Q' (Q'.x ⟨k - 1, by omega⟩) := by rw [hA_eq, hB_eq]
        _ = univ \ univ.image Q'.y := hOQ'.symm
        _ = univ \ univ.image Q.y := by rw [hI']
        _ = extNbhd R Q (Q.x ⟨0, by omega⟩) ∪ extNbhd R Q (Q.x ⟨k - 1, by omega⟩) := hOQ
    have hdisj' : Disjoint (extNbhd R Q (Q.x i)) (extNbhd R Q (Q.x ⟨k - 1, by omega⟩)) := by
      rw [← hA_eq, ← hB_eq]; exact hdisjQ'
    ext w
    constructor
    · intro hw
      have h1 : w ∈ extNbhd R Q (Q.x ⟨0, by omega⟩) ∪ extNbhd R Q (Q.x ⟨k - 1, by omega⟩) := by
        rw [← hun_eq]; exact mem_union_left _ hw
      rcases mem_union.mp h1 with hA | hB
      · exact hA
      · exact (Finset.disjoint_left.mp hdisj' hw hB).elim
    · intro hw
      have h1 : w ∈ extNbhd R Q (Q.x i) ∪ extNbhd R Q (Q.x ⟨k - 1, by omega⟩) := by
        rw [hun_eq]; exact mem_union_left _ hw
      rcases mem_union.mp h1 with hi | hB
      · exact hi
      · exact (Finset.disjoint_left.mp hdisjQ hw hB).elim
  have hExt_E : ∀ (Q : AltPath R (k - 1)) (j : Fin ((k - 1) + 1)), j ∈ pathE R Q →
      extNbhd R Q (Q.x j) = extNbhd R Q (Q.x ⟨k - 1, by omega⟩) := by
    intro Q j hjE
    have hpos : 0 < j.val := (mem_filter.mp hjE).2.1
    have hRj := (mem_filter.mp hjE).2.2
    have h0D := pathD_zero_mem hs1 Q
    have hR0 := (mem_filter.mp h0D).2.2
    let Q' := rotatePath Q ⟨0, by omega⟩ j hpos hR0 hRj
    have hI' : univ.image Q'.y = univ.image Q.y := rotatePath_image_y Q ⟨0, by omega⟩ j hpos hR0 hRj
    obtain ⟨_, _, _, _, hOQ⟩ := path_counting hcardY hdeg hs1 (le_refl _) Q hno'
    obtain ⟨_, _, _, _, hOQ'⟩ := path_counting hcardY hdeg hs1 (le_refl _) Q' hno'
    rw [hnone Q, biUnion_empty, union_empty] at hOQ
    rw [hnone Q', biUnion_empty, union_empty] at hOQ'
    have hdisjQ := disjoint_ext_ends Q hno'
    have hdisjQ' := disjoint_ext_ends Q' hno'
    have hA_eq : extNbhd R Q' (Q'.x ⟨0, by omega⟩) = extNbhd R Q (Q.x ⟨0, by omega⟩) := by
      unfold extNbhd; rw [hI', rotatePath_x0]
    have hB_eq : extNbhd R Q' (Q'.x ⟨k - 1, by omega⟩) = extNbhd R Q (Q.x j) := by
      unfold extNbhd; rw [hI', rotatePath_xs]
    have hun_eq : extNbhd R Q (Q.x ⟨0, by omega⟩) ∪ extNbhd R Q (Q.x j) =
        extNbhd R Q (Q.x ⟨0, by omega⟩) ∪ extNbhd R Q (Q.x ⟨k - 1, by omega⟩) :=
      calc extNbhd R Q (Q.x ⟨0, by omega⟩) ∪ extNbhd R Q (Q.x j)
          = extNbhd R Q' (Q'.x ⟨0, by omega⟩) ∪ extNbhd R Q' (Q'.x ⟨k - 1, by omega⟩) := by rw [hA_eq, hB_eq]
        _ = univ \ univ.image Q'.y := hOQ'.symm
        _ = univ \ univ.image Q.y := by rw [hI']
        _ = extNbhd R Q (Q.x ⟨0, by omega⟩) ∪ extNbhd R Q (Q.x ⟨k - 1, by omega⟩) := hOQ
    have hdisj' : Disjoint (extNbhd R Q (Q.x ⟨0, by omega⟩)) (extNbhd R Q (Q.x j)) := by
      rw [← hA_eq, ← hB_eq]; exact hdisjQ'
    ext w
    constructor
    · intro hw
      have h1 : w ∈ extNbhd R Q (Q.x ⟨0, by omega⟩) ∪ extNbhd R Q (Q.x ⟨k - 1, by omega⟩) := by
        rw [← hun_eq]; exact mem_union_right _ hw
      rcases mem_union.mp h1 with hA | hB
      · exact (Finset.disjoint_left.mp hdisj' hA hw).elim
      · exact hB
    · intro hw
      have h1 : w ∈ extNbhd R Q (Q.x ⟨0, by omega⟩) ∪ extNbhd R Q (Q.x j) := by
        rw [hun_eq]; exact mem_union_right _ hw
      rcases mem_union.mp h1 with hA | hj
      · exact (Finset.disjoint_left.mp hdisjQ hA hw).elim
      · exact hj
  -- Next: on ANY spanning path `Q`, every `D`-index is strictly smaller than every `E`-index!
  have hD_lt_E : ∀ (Q : AltPath R (k - 1)) (i j : Fin ((k - 1) + 1)),
      i ∈ pathD R Q → j ∈ pathE R Q → i.val < j.val := by
    intro Q i j hiD hjE
    by_contra hge
    -- Let `j0` be the smallest index in `E(Q)`.
    have hE_non : (pathE R Q).Nonempty := ⟨j, hjE⟩
    let j0 := (pathE R Q).min' hE_non
    have hj0_E : j0 ∈ pathE R Q := min'_mem _ hE_non
    have hj0_le : j0.val ≤ j.val := min'_le _ j hjE
    have hj0_pos : 0 < j0.val := (mem_filter.mp hj0_E).2.1
    have hj0_lt_i : j0.val < i.val := by
      have hne : j0 ≠ i := by
        intro heq
        have hmem : j0 ∈ pathD R Q ∩ pathE R Q := mem_inter.mpr ⟨heq ▸ hiD, hj0_E⟩
        rw [hnone Q] at hmem; exact notMem_empty _ hmem
      have hne' : j0.val ≠ i.val := Fin.val_ne_of_ne hne
      omega
    -- `j0 - 1 ∉ E(Q)`, hence `j0 - 1 ∈ D(Q)`.
    let jm1 : Fin ((k - 1) + 1) := ⟨j0.val - 1, by omega⟩
    have hjm1_notE : jm1 ∉ pathE R Q := by
      intro hmem
      have hle := min'_le (pathE R Q) jm1 hmem
      change j0.val ≤ j0.val - 1 at hle
      omega
    obtain ⟨hDE_Q, hAD_Q, _, _, _⟩ := path_counting hcardY hdeg hs1 (le_refl _) Q hno'
    have hjm1_D : jm1 ∈ pathD R Q := by
      have hmem : jm1 ∈ pathD R Q ∪ pathE R Q := by rw [hDE_Q]; exact mem_univ _
      rcases mem_union.mp hmem with hD | hE
      · exact hD
      · exact (hjm1_notE hE).elim
    -- Prefix-rotate `Q` at `i`: `Q' := rotatePath Q i (k - 1)`.
    have hi_lt : i.val < k - 1 := (mem_filter.mp hiD).2.1
    have hRi := (mem_filter.mp hiD).2.2
    have hlastE := pathE_last_mem hs1 Q
    have hRlast := (mem_filter.mp hlastE).2.2
    let Q' := rotatePath Q i ⟨k - 1, by omega⟩ hi_lt hRi hRlast
    have hI' : univ.image Q'.y = univ.image Q.y :=
      rotatePath_image_y Q i ⟨k - 1, by omega⟩ hi_lt hRi hRlast
    -- In `Q'`, position `r0 := i - j0 + 1` holds `Q.x (j0 - 1)` AND is preceded by `Q.y (j0 - 1)`!
    let r0 : Fin ((k - 1) + 1) := ⟨i.val - j0.val + 1, by omega⟩
    have hr0_x : Q'.x r0 = Q.x jm1 := by
      dsimp only [Q', rotatePath, rotX, r0, jm1]
      rw [dite_eq_left (by omega : i.val - j0.val + 1 ≤ i.val)]
      congr 1; exact Fin.ext (by dsimp only; omega)
    have hr0_E : r0 ∈ pathE R Q' := by
      refine mem_filter.mpr ⟨mem_univ _, by dsimp only [r0]; omega, ?_⟩
      have hxs' : Q'.x ⟨k - 1, by omega⟩ = Q.x ⟨k - 1, by omega⟩ :=
        rotatePath_xs Q i ⟨k - 1, by omega⟩ hi_lt hRi hRlast
      have hy' : Q'.y ⟨r0.val - 1, by omega⟩ = Q.y ⟨j0.val - 1, by omega⟩ := by
        dsimp only [Q', rotatePath, rotY, r0]
        rw [dite_eq_left (by omega : i.val - j0.val + 1 - 1 < i.val)]
        congr 1; exact Fin.ext (by dsimp only; omega)
      rw [hxs', hy']
      exact (mem_filter.mp hj0_E).2.2
    have hExt_eq_B : extNbhd R Q (Q.x jm1) = extNbhd R Q (Q.x ⟨k - 1, by omega⟩) := by
      have h1 := hExt_E Q' r0 hr0_E
      unfold extNbhd at h1 ⊢
      rw [hI', hr0_x, rotatePath_xs] at h1
      exact h1
    have hExt_eq_A : extNbhd R Q (Q.x jm1) = extNbhd R Q (Q.x ⟨0, by omega⟩) := hExt_D Q jm1 hjm1_D
    have hA_eq_B : extNbhd R Q (Q.x ⟨0, by omega⟩) = extNbhd R Q (Q.x ⟨k - 1, by omega⟩) :=
      hExt_eq_A.symm.trans hExt_eq_B
    have hA_non : (extNbhd R Q (Q.x ⟨0, by omega⟩)).Nonempty := by
      rw [← card_pos]
      have hD_le : (pathD R Q).card ≤ k - 1 := by
        rw [pathD_card_eq]
        calc _ ≤ (univ.image Q.y).card := card_le_card inter_subset_right
          _ = k - 1 := by rw [card_image_of_injective _ Q.hy, card_univ, Fintype.card_fin]
      omega
    obtain ⟨w, hw⟩ := hA_non
    have hwB : w ∈ extNbhd R Q (Q.x ⟨k - 1, by omega⟩) := hA_eq_B ▸ hw
    exact Finset.disjoint_left.mp (disjoint_ext_ends Q hno') hw hwB
  -- Consequently, on ANY spanning path `Q`, `D(Q) = {r | r < |D(Q)|}` and `E(Q) = {r | |D(Q)| ≤ r}`!
  have hD_prefix : ∀ (Q : AltPath R (k - 1)) (r : Fin ((k - 1) + 1)),
      r ∈ pathD R Q ↔ r.val < (pathD R Q).card := by
    intro Q r
    obtain ⟨hDE_Q, _, _, _, _⟩ := path_counting hcardY hdeg hs1 (le_refl _) Q hno'
    have hdisj : Disjoint (pathD R Q) (pathE R Q) := Finset.disjoint_iff_inter_eq_empty.mpr (hnone Q)
    have hD_eq : pathD R Q = univ.filter (fun t : Fin ((k - 1) + 1) => t.val < (pathD R Q).card) := by
      -- Every element of `D` is smaller than every element of `E = Dᶜ`, so `D` is an initial segment!
      have hsub : pathD R Q ⊆ univ.filter (fun t : Fin ((k - 1) + 1) => t.val < (pathD R Q).card) := by
        intro t ht
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        by_contra hge
        have hlt_sub : univ.filter (fun u : Fin ((k - 1) + 1) => u.val ≤ t.val) ⊆ pathD R Q := by
          intro u hu
          have hule : u.val ≤ t.val := (mem_filter.mp hu).2
          have hu_in : u ∈ pathD R Q ∪ pathE R Q := by rw [hDE_Q]; exact mem_univ _
          rcases mem_union.mp hu_in with hD | hE
          · exact hD
          · have := hD_lt_E Q t u ht hE; omega
        have hcard_le := card_le_card hlt_sub
        have hcard_pref : (univ.filter (fun u : Fin ((k - 1) + 1) => u.val ≤ t.val)).card = t.val + 1 := by
          have hbij : (univ.filter (fun u : Fin ((k - 1) + 1) => u.val ≤ t.val)).card =
              (Finset.range (t.val + 1)).card := by
            refine card_bij (fun u _ => u.val) ?_ ?_ ?_
            · intro u hu; exact mem_range.mpr (by have := (mem_filter.mp hu).2; omega)
            · intro u1 _ u2 _ h; exact Fin.ext h
            · intro m hm
              have hmlt : m < t.val + 1 := mem_range.mp hm
              exact ⟨⟨m, by omega⟩, mem_filter.mpr ⟨mem_univ _, by dsimp only; omega⟩, rfl⟩
          rw [hbij, card_range]
        omega
      refine eq_of_subset_of_card_le hsub ?_
      have hcard_f : (univ.filter (fun t : Fin ((k - 1) + 1) => t.val < (pathD R Q).card)).card =
          (pathD R Q).card := by
        have hD_le : (pathD R Q).card ≤ (k - 1) + 1 := by
          calc (pathD R Q).card ≤ (univ : Finset (Fin ((k - 1) + 1))).card := card_le_univ _
            _ = (k - 1) + 1 := by rw [card_univ, Fintype.card_fin]
        have hbij : (univ.filter (fun t : Fin ((k - 1) + 1) => t.val < (pathD R Q).card)).card =
            (Finset.range (pathD R Q).card).card := by
          refine card_bij (fun t _ => t.val) ?_ ?_ ?_
          · intro t ht; exact mem_range.mpr (mem_filter.mp ht).2
          · intro t1 _ t2 _ h; exact Fin.ext h
          · intro m hm
            have hmlt := mem_range.mp hm
            exact ⟨⟨m, by omega⟩, mem_filter.mpr ⟨mem_univ _, hmlt⟩, rfl⟩
        rw [hbij, card_range]
      omega
    conv_lhs => rw [hD_eq]
    simp
  have hE_suffix : ∀ (Q : AltPath R (k - 1)) (r : Fin ((k - 1) + 1)),
      r ∈ pathE R Q ↔ (pathD R Q).card ≤ r.val := by
    intro Q r
    obtain ⟨hDE_Q, _, _, _, _⟩ := path_counting hcardY hdeg hs1 (le_refl _) Q hno'
    have hdisj := Finset.disjoint_iff_inter_eq_empty.mpr (hnone Q)
    constructor
    · intro hrE
      have hrNotD : r ∉ pathD R Q := Finset.disjoint_right.mp hdisj hrE
      rw [hD_prefix Q r] at hrNotD; omega
    · intro hge
      have hrNotD : r ∉ pathD R Q := by rw [hD_prefix Q r]; omega
      have hmem : r ∈ pathD R Q ∪ pathE R Q := by rw [hDE_Q]; exact mem_univ _
      rcases mem_union.mp hmem with hD | hE
      · exact (hrNotD hD).elim
      · exact hE
  -- Now set up the two exact neighbourhoods for our fixed spanning path `P`!
  obtain ⟨hDE_P, hAD_P, hBE_P, _, hO_P⟩ := path_counting hcardY hdeg hs1 (le_refl _) P hno'
  rw [hnone P, biUnion_empty, union_empty] at hO_P
  let b := (pathD R P).card
  have hb_pos : 1 ≤ b := by
    have : (⟨0, by omega⟩ : Fin ((k - 1) + 1)) ∈ pathD R P := pathD_zero_mem hs1 P
    exact card_pos.mpr ⟨_, this⟩
  have hb_le : b ≤ k - 1 := by
    rw [show b = (pathD R P).card from rfl, pathD_card_eq]
    calc _ ≤ (univ.image P.y).card := card_le_card inter_subset_right
      _ = k - 1 := by rw [card_image_of_injective _ P.hy, card_univ, Fintype.card_fin]
  let z : β := P.y ⟨b - 1, by omega⟩
  let I1 : Finset β := (univ.filter fun t : Fin (k - 1) => t.val < b - 1).image P.y
  let I2 : Finset β := (univ.filter fun t : Fin (k - 1) => b ≤ t.val).image P.y
  let Y1 : Finset β := extNbhd R P (P.x ⟨0, by omega⟩) ∪ I1
  let Y2 : Finset β := extNbhd R P (P.x ⟨k - 1, by omega⟩) ∪ I2
  let X1 : Finset α := (pathD R P).image P.x
  let X2 : Finset α := (pathE R P).image P.x
  have hP_surj : Function.Surjective P.x := by
    have hcard_eq : Fintype.card (Fin ((k - 1) + 1)) = Fintype.card α := by
      rw [Fintype.card_fin, hcardX]; omega
    exact (Finite.injective_iff_surjective_of_equiv (Fintype.equivOfCardEq hcard_eq)).mp P.hx
  have hI1_card : I1.card = b - 1 := by
    rw [card_image_of_injective _ P.hy]
    have hbij : (univ.filter fun t : Fin (k - 1) => t.val < b - 1).card = (Finset.range (b - 1)).card := by
      refine card_bij (fun t _ => t.val) ?_ ?_ ?_
      · intro t ht; exact mem_range.mpr (mem_filter.mp ht).2
      · intro t1 _ t2 _ h; exact Fin.ext h
      · intro m hm; exact ⟨⟨m, by have := mem_range.mp hm; omega⟩, mem_filter.mpr ⟨mem_univ _, mem_range.mp hm⟩, rfl⟩
    rw [hbij, card_range]
  have hI2_card : I2.card = k - 1 - b := by
    rw [card_image_of_injective _ P.hy]
    have hbij : (univ.filter fun t : Fin (k - 1) => b ≤ t.val).card = (Finset.range (k - 1 - b)).card := by
      refine card_bij (fun t _ => t.val - b) ?_ ?_ ?_
      · intro t ht; exact mem_range.mpr (by have := (mem_filter.mp ht).2; omega)
      · intro t1 ht1 t2 ht2 h
        have h1 := (mem_filter.mp ht1).2; have h2 := (mem_filter.mp ht2).2
        exact Fin.ext (by omega)
      · intro m hm
        have hmlt := mem_range.mp hm
        exact ⟨⟨m + b, by omega⟩, mem_filter.mpr ⟨mem_univ _, by dsimp only; omega⟩, by dsimp only; omega⟩
    rw [hbij, card_range]
  have hA_disj_I : Disjoint (extNbhd R P (P.x ⟨0, by omega⟩)) (univ.image P.y) :=
    disjoint_sdiff_self_left
  have hB_disj_I : Disjoint (extNbhd R P (P.x ⟨k - 1, by omega⟩)) (univ.image P.y) :=
    disjoint_sdiff_self_left
  have hI1_sub : I1 ⊆ univ.image P.y := image_subset_image (subset_univ _)
  have hI2_sub : I2 ⊆ univ.image P.y := image_subset_image (subset_univ _)
  have hA_disj_I1 : Disjoint (extNbhd R P (P.x ⟨0, by omega⟩)) I1 :=
    Disjoint.mono_right hI1_sub hA_disj_I
  have hB_disj_I2 : Disjoint (extNbhd R P (P.x ⟨k - 1, by omega⟩)) I2 :=
    Disjoint.mono_right hI2_sub hB_disj_I
  have hY1_card : Y1.card = k - 1 := by
    rw [card_union_of_disjoint hA_disj_I1, hI1_card]; omega
  have hE_card : (pathE R P).card = k - b := by
    have hcu := card_union_add_card_inter (pathD R P) (pathE R P)
    rw [hDE_P, hnone P, card_univ, Fintype.card_fin, card_empty] at hcu
    omega
  have hY2_card : Y2.card = k - 1 := by
    rw [card_union_of_disjoint hB_disj_I2, hI2_card]; omega
  have hI1_disj_I2 : Disjoint I1 I2 := by
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    obtain ⟨t1, ht1, rfl⟩ := mem_image.mp hw1
    obtain ⟨t2, ht2, heq⟩ := mem_image.mp hw2
    have h1 := congrArg Fin.val (P.hy heq)
    have hlt1 := (mem_filter.mp ht1).2
    have hge2 := (mem_filter.mp ht2).2
    omega
  have hY1_disj_Y2 : Disjoint Y1 Y2 := by
    refine disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨disjoint_ext_ends P hno',
      Disjoint.mono_right hI2_sub hA_disj_I⟩,
      disjoint_union_right.mpr ⟨(Disjoint.mono_right hI1_sub hB_disj_I).symm, hI1_disj_I2⟩⟩
  have hz_not_Y1 : z ∉ Y1 := by
    intro hz
    rcases mem_union.mp hz with hzA | hzI1
    · exact (mem_sdiff.mp hzA).2 (mem_image.mpr ⟨⟨b - 1, by omega⟩, mem_univ _, rfl⟩)
    · obtain ⟨t, ht, heq⟩ := mem_image.mp hzI1
      have h1 := congrArg Fin.val (P.hy heq); dsimp only at h1
      have hlt := (mem_filter.mp ht).2; omega
  have hz_not_Y2 : z ∉ Y2 := by
    intro hz
    rcases mem_union.mp hz with hzB | hzI2
    · exact (mem_sdiff.mp hzB).2 (mem_image.mpr ⟨⟨b - 1, by omega⟩, mem_univ _, rfl⟩)
    · obtain ⟨t, ht, heq⟩ := mem_image.mp hzI2
      have h1 := congrArg Fin.val (P.hy heq); dsimp only at h1
      have hge := (mem_filter.mp ht).2; omega
  have hX1_disj_X2 : Disjoint X1 X2 := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    obtain ⟨i, hiD, rfl⟩ := mem_image.mp hx1
    obtain ⟨j, hjE, heq⟩ := mem_image.mp hx2
    have hij := P.hx heq
    have hmem : j ∈ pathD R P ∩ pathE R P := mem_inter.mpr ⟨hij ▸ hiD, hjE⟩
    rw [hnone P] at hmem; exact notMem_empty _ hmem
  have hX_union : X1 ∪ X2 = univ := by
    rw [← image_union, hDE_P]
    ext x; simp only [mem_image, mem_univ, true_and, iff_true]
    exact hP_surj x
  refine ⟨Y1, Y2, z, X1, X2, hY1_card, hY2_card, hY1_disj_Y2, hz_not_Y1, hz_not_Y2,
    hX1_disj_X2, hX_union, ⟨P.x ⟨0, by omega⟩, mem_image.mpr ⟨_, pathD_zero_mem hs1 P, rfl⟩⟩,
    ⟨P.x ⟨k - 1, by omega⟩, mem_image.mpr ⟨_, pathE_last_mem hs1 P, rfl⟩⟩, ?_, ?_⟩
  · -- Neighbourhood of every `x ∈ X1` is `Y1 ∪ {z}`.
    intro x hx1 y
    obtain ⟨i, hiD, rfl⟩ := mem_image.mp hx1
    have hi_lt_b : i.val < b := (hD_prefix P i).mp hiD
    have hi_lt : i.val < k - 1 := by omega
    have hRi := (mem_filter.mp hiD).2.2
    have hRlast := (mem_filter.mp (pathE_last_mem hs1 P)).2.2
    let Q := rotatePath P i ⟨k - 1, by omega⟩ hi_lt hRi hRlast
    have hIQ : univ.image Q.y = univ.image P.y := rotatePath_image_y P i ⟨k - 1, by omega⟩ hi_lt hRi hRlast
    have hx0Q : Q.x ⟨0, by omega⟩ = P.x i := rotatePath_x0 P i ⟨k - 1, by omega⟩ hi_lt hRi hRlast
    have hExt_eq : extNbhd R Q (Q.x ⟨0, by omega⟩) = extNbhd R P (P.x ⟨0, by omega⟩) := by
      unfold extNbhd; rw [hIQ, hx0Q]; exact hExt_D P i hiD
    obtain ⟨_, hAD_Q, _, _, _⟩ := path_counting hcardY hdeg hs1 (le_refl _) Q hno'
    have hDQ_card : (pathD R Q).card = b := by
      have hA_card : (extNbhd R Q (Q.x ⟨0, by omega⟩)).card = (extNbhd R P (P.x ⟨0, by omega⟩)).card :=
        congrArg Finset.card hExt_eq
      omega
    by_cases hyI : y ∈ univ.image P.y
    · obtain ⟨t, _, rfl⟩ := mem_image.mp hyI
      -- `rotY (k-1) i (k-1)` is an involution preserving `{t | t < b}`!
      let t' : Fin (k - 1) := rotY (k - 1) i.val (k - 1) (by omega) (le_refl _) t
      have ht_eq : Q.y t' = P.y t := by
        dsimp only [Q, rotatePath, t']; rw [rotY_invol hi_lt (le_refl _)]
      have ht'_lt_iff : t'.val < b ↔ t.val < b := by
        dsimp only [t', rotY]
        by_cases h1 : t.val < i.val
        · rw [dite_eq_left h1]; dsimp only; omega
        · rw [dite_eq_right h1, dite_eq_left t.isLt]
      have hR_iff : R (P.x i) (P.y t) ↔ t.val < b := by
        rw [← hx0Q, ← ht_eq]
        have hmem : (⟨t'.val, by omega⟩ : Fin ((k - 1) + 1)) ∈ pathD R Q ↔ R (Q.x ⟨0, by omega⟩) (Q.y t') := by
          simp only [pathD, mem_filter, mem_univ, true_and]
          exact ⟨fun ⟨_, hR⟩ => hR, fun hR => ⟨t'.isLt, hR⟩⟩
        rw [← hmem, hD_prefix Q, hDQ_card, ht'_lt_iff]
      rw [hR_iff]
      constructor
      · intro htb
        by_cases hEq : t.val = b - 1
        · right; congr 1; exact Fin.ext hEq
        · left; exact mem_union_right _ (mem_image.mpr ⟨t, mem_filter.mpr ⟨mem_univ _, by omega⟩, rfl⟩)
      · rintro (hy1 | hyz)
        · rcases mem_union.mp hy1 with hA | hI1
          · exact ((mem_sdiff.mp hA).2 (mem_image.mpr ⟨t, mem_univ _, rfl⟩)).elim
          · obtain ⟨u, hu, heq⟩ := mem_image.mp hI1
            have h1 := congrArg Fin.val (P.hy heq); have := (mem_filter.mp hu).2; omega
        · have h1 := congrArg Fin.val (P.hy hyz); dsimp only at h1; omega
    · -- `y ∉ image P.y`: `R (P.x i) y ↔ y ∈ extNbhd R P (P.x i) = extNbhd R P (P.x 0)`.
      constructor
      · intro hR
        have hmem : y ∈ extNbhd R P (P.x i) := mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, hR⟩, hyI⟩
        rw [hExt_D P i hiD] at hmem
        exact Or.inl (mem_union_left _ hmem)
      · rintro (hy1 | rfl)
        · rcases mem_union.mp hy1 with hA | hI1
          · rw [← hExt_D P i hiD] at hA
            exact (mem_filter.mp (mem_sdiff.mp hA).1).2
          · exact (hyI (hI1_sub hI1)).elim
        · exact (hyI (mem_image.mpr ⟨⟨b - 1, by omega⟩, mem_univ _, rfl⟩)).elim
  · -- Neighbourhood of every `x ∈ X2` is `Y2 ∪ {z}`.
    intro x hx2 y
    obtain ⟨j, hjE, rfl⟩ := mem_image.mp hx2
    have hj_ge_b : b ≤ j.val := (hE_suffix P j).mp hjE
    have hj_pos : 0 < j.val := by omega
    have hRj := (mem_filter.mp hjE).2.2
    have hR0 := (mem_filter.mp (pathD_zero_mem hs1 P)).2.2
    let Q := rotatePath P ⟨0, by omega⟩ j hj_pos hR0 hRj
    have hIQ : univ.image Q.y = univ.image P.y := rotatePath_image_y P ⟨0, by omega⟩ j hj_pos hR0 hRj
    have hxsQ : Q.x ⟨k - 1, by omega⟩ = P.x j := rotatePath_xs P ⟨0, by omega⟩ j hj_pos hR0 hRj
    have hExt_eq : extNbhd R Q (Q.x ⟨k - 1, by omega⟩) = extNbhd R P (P.x ⟨k - 1, by omega⟩) := by
      unfold extNbhd; rw [hIQ, hxsQ]; exact hExt_E P j hjE
    obtain ⟨hDE_Q, _, hBE_Q, _, _⟩ := path_counting hcardY hdeg hs1 (le_refl _) Q hno'
    have hEQ_card : (pathE R Q).card = (pathE R P).card := by
      have hB_card : (extNbhd R Q (Q.x ⟨k - 1, by omega⟩)).card = (extNbhd R P (P.x ⟨k - 1, by omega⟩)).card :=
        congrArg Finset.card hExt_eq
      omega
    have hDQ_card : (pathD R Q).card = b := by
      have hcu := card_union_add_card_inter (pathD R Q) (pathE R Q)
      rw [hDE_Q, hnone Q, card_univ, Fintype.card_fin, card_empty] at hcu
      omega
    by_cases hyI : y ∈ univ.image P.y
    · obtain ⟨t, _, rfl⟩ := mem_image.mp hyI
      let t' : Fin (k - 1) := rotY (k - 1) 0 j.val (Nat.zero_le _) (by omega) t
      have ht_eq : Q.y t' = P.y t := by
        dsimp only [Q, rotatePath, t']; rw [rotY_invol hj_pos (by omega)]
      have ht'_ge_iff : b - 1 ≤ t'.val ↔ b - 1 ≤ t.val := by
        dsimp only [t', rotY]
        rw [dite_eq_right (by omega : ¬ (t.val < 0))]
        by_cases h2 : t.val < j.val
        · rw [dite_eq_left h2]
        · rw [dite_eq_right h2]; dsimp only; omega
      have hR_iff : R (P.x j) (P.y t) ↔ b - 1 ≤ t.val := by
        rw [← hxsQ, ← ht_eq]
        have hmem : (⟨t'.val + 1, by omega⟩ : Fin ((k - 1) + 1)) ∈ pathE R Q ↔ R (Q.x ⟨k - 1, by omega⟩) (Q.y t') := by
          simp only [pathE, mem_filter, mem_univ, true_and]
          constructor
          · rintro ⟨_, hR⟩
            have hidx : (⟨t'.val + 1 - 1, by omega⟩ : Fin (k - 1)) = t' := Fin.ext (by dsimp only; omega)
            rwa [hidx] at hR
          · intro hR
            refine ⟨by omega, ?_⟩
            have hidx : (⟨t'.val + 1 - 1, by omega⟩ : Fin (k - 1)) = t' := Fin.ext (by dsimp only; omega)
            rwa [hidx]
        rw [← hmem, hE_suffix Q, hDQ_card]
        dsimp only
        have : b ≤ t'.val + 1 ↔ b - 1 ≤ t'.val := by omega
        rw [this, ht'_ge_iff]
      rw [hR_iff]
      constructor
      · intro htb
        by_cases hEq : t.val = b - 1
        · right; congr 1; exact Fin.ext hEq
        · left; exact mem_union_right _ (mem_image.mpr ⟨t, mem_filter.mpr ⟨mem_univ _, by omega⟩, rfl⟩)
      · rintro (hy2 | hyz)
        · rcases mem_union.mp hy2 with hB | hI2
          · exact ((mem_sdiff.mp hB).2 (mem_image.mpr ⟨t, mem_univ _, rfl⟩)).elim
          · obtain ⟨u, hu, heq⟩ := mem_image.mp hI2
            have h1 := congrArg Fin.val (P.hy heq); have := (mem_filter.mp hu).2; omega
        · have h1 := congrArg Fin.val (P.hy hyz); dsimp only at h1; omega
    · constructor
      · intro hR
        have hmem : y ∈ extNbhd R P (P.x j) := mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, hR⟩, hyI⟩
        rw [hExt_E P j hjE] at hmem
        exact Or.inl (mem_union_left _ hmem)
      · rintro (hy2 | rfl)
        · rcases mem_union.mp hy2 with hB | hI2
          · rw [← hExt_E P j hjE] at hB
            exact (mem_filter.mp (mem_sdiff.mp hB).1).2
          · exact (hyI (hI2_sub hI2)).elim
        · exact (hyI (mem_image.mpr ⟨⟨b - 1, by omega⟩, mem_univ _, rfl⟩)).elim

/-- **Lemma 1 (The One-Colour Row Lemma, `TRACK6A_HOST_LAWS.md` §1):**
    For `k ≥ 3`, `|X| = k`, `|Y| = 2k - 1`, if every row sees at least `k` labels and `R` avoids
    `C_{2k}`, then either all rows share a `(k - 1)`-core plus distinct private labels, or the rows
    split into two nonempty classes with neighbourhoods `Y₁ ∪ {z}` and `Y₂ ∪ {z}` (`|Yᵢ| = k - 1`). -/
theorem row_lemma {k : ℕ} (hk : 3 ≤ k)
    (hcardX : Fintype.card α = k) (hcardY : Fintype.card β = 2 * k - 1)
    (R : α → β → Prop) [DecidableRel R]
    (hdeg : ∀ x : α, k ≤ (univ.filter (R x)).card)
    (hno : ¬ HasBipCycle R k) :
    (∃ (I : Finset β) (priv : α → β),
      I.card = k - 1 ∧ Function.Injective priv ∧ (∀ x, priv x ∉ I) ∧
      ∀ x y, R x y ↔ y ∈ I ∨ y = priv x) ∨
    (∃ (Y1 Y2 : Finset β) (z : β) (X1 X2 : Finset α),
      Y1.card = k - 1 ∧ Y2.card = k - 1 ∧ Disjoint Y1 Y2 ∧ z ∉ Y1 ∧ z ∉ Y2 ∧
      Disjoint X1 X2 ∧ X1 ∪ X2 = univ ∧ X1.Nonempty ∧ X2.Nonempty ∧
      (∀ x ∈ X1, ∀ y, R x y ↔ y ∈ Y1 ∨ y = z) ∧
      (∀ x ∈ X2, ∀ y, R x y ↔ y ∈ Y2 ∨ y = z)) := by
  classical
  -- Step 1: an alternating path of length `s = 1` (two rows, one shared label) exists.
  have hex1 : Nonempty (AltPath R 1) := by
    let e : Fin k ≃ α := (Fintype.equivFinOfCardEq hcardX).symm
    let x0 := e ⟨0, by omega⟩
    let x1 := e ⟨1, by omega⟩
    have hne : x0 ≠ x1 := fun h => by
      have h1 := congrArg Fin.val (e.injective h); dsimp only at h1; omega
    have hinter : ((univ.filter (R x0)) ∩ (univ.filter (R x1))).Nonempty := by
      rw [← card_pos]
      have h1 := hdeg x0
      have h2 := hdeg x1
      have hun : ((univ.filter (R x0)) ∪ (univ.filter (R x1))).card ≤ 2 * k - 1 := by
        calc _ ≤ (univ : Finset β).card := card_le_univ _
          _ = 2 * k - 1 := by rw [card_univ, hcardY]
      have hcu := card_union_add_card_inter (univ.filter (R x0)) (univ.filter (R x1))
      omega
    obtain ⟨w, hw⟩ := hinter
    obtain ⟨hw0, hw1⟩ := mem_inter.mp hw
    refine ⟨{
      x := fun r => if r.val = 0 then x0 else x1
      y := fun _ => w
      hx := by
        intro a b hab; dsimp only at hab; split_ifs at hab with ha hb hb
        · exact Fin.ext (by omega)
        · exact (hne hab).elim
        · exact (hne hab.symm).elim
        · exact Fin.ext (by omega)
      hy := fun a b _ => Subsingleton.elim a b
      hL := fun r => by
        have hr0 : r.val = 0 := by omega
        dsimp only; rw [ite_eq_left hr0]; exact (mem_filter.mp hw0).2
      hR := fun r => by
        have hr0 : r.val = 0 := by omega
        dsimp only; rw [ite_eq_right (by omega : ¬ (r.val + 1 = 0))]; exact (mem_filter.mp hw1).2
    }⟩
  -- Step 2: choose maximum `s ∈ {1..k-1}` with `Nonempty (AltPath R s)`.
  let S := (Finset.range k).filter fun s => 1 ≤ s ∧ Nonempty (AltPath R s)
  have h1S : 1 ∈ S := mem_filter.mpr ⟨mem_range.mpr (by omega), le_refl _, hex1⟩
  let s := S.max' ⟨1, h1S⟩
  have hs_mem : s ∈ S := max'_mem S ⟨1, h1S⟩
  obtain ⟨hs_lt, hs1, ⟨P⟩⟩ := mem_filter.mp hs_mem
  have hsk : s ≤ k - 1 := by have := mem_range.mp hs_lt; omega
  have hmax : ¬ Nonempty (AltPath R (s + 1)) := by
    intro hnext
    by_cases hlt : s + 1 < k
    · have hmem : s + 1 ∈ S := mem_filter.mpr ⟨mem_range.mpr hlt, by omega, hnext⟩
      have hle := le_max' S (s + 1) hmem
      omega
    · obtain ⟨Q⟩ := hnext
      have hcard_le : s + 2 ≤ Fintype.card α := by
        have h1 := Fintype.card_le_of_injective Q.x Q.hx
        rw [Fintype.card_fin] at h1; exact h1
      omega
  have hs_eq : s = k - 1 := max_path_len hk hcardX hcardY hdeg hno hs1 hsk P hmax
  let P0 : AltPath R (k - 1) := hs_eq ▸ P
  -- Step 3: split on whether ANY spanning path has a common position `i ∈ D ∩ E`.
  by_cases hcom : ∃ Q : AltPath R (k - 1), (pathD R Q ∩ pathE R Q).Nonempty
  · obtain ⟨Q, hQ⟩ := hcom
    exact Or.inl (row_lemma_case_common hk hcardX hcardY hdeg hno Q hQ)
  · push Not at hcom
    exact Or.inr (row_lemma_case_two hk hcardX hcardY hdeg hno hcom P0)

/-- **Padded Row Lemma (`TRACK6A_HOST_LAWS.md` §1):**
    `k` rows of degree `≥ k` into at most `2k - 2` labels ALWAYS force `C_{2k}` (`k ≥ 3`). -/
theorem row_lemma_padded {k : ℕ} (hk : 3 ≤ k)
    (hcardX : Fintype.card α = k) (hcardY : Fintype.card β ≤ 2 * k - 2)
    (R : α → β → Prop) [DecidableRel R]
    (hdeg : ∀ x : α, k ≤ (univ.filter (R x)).card) :
    HasBipCycle R k := by
  classical
  let r := (2 * k - 1) - Fintype.card β
  let R' : α → (β ⊕ Fin r) → Prop := fun x y => Sum.elim (R x) (fun _ => False) y
  by_contra hno
  have hno' : ¬ HasBipCycle R' k := fun h => hno (HasBipCycle.of_pad h)
  have hcardY' : Fintype.card (β ⊕ Fin r) = 2 * k - 1 := by
    rw [Fintype.card_sum, Fintype.card_fin]; omega
  have hdeg' : ∀ x : α, k ≤ (univ.filter (R' x)).card := by
    intro x
    have hle : (univ.filter (R x)).card ≤ (univ.filter (R' x)).card := by
      refine card_le_card_of_injOn Sum.inl ?_ (fun _ _ _ _ h => Sum.inl.inj h)
      intro b hb
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hb).2⟩
    exact (hdeg x).trans hle
  let dummy : β ⊕ Fin r := Sum.inr ⟨0, by omega⟩
  rcases row_lemma hk hcardX hcardY' R' hdeg' hno' with
    ⟨I, priv, hI_card, hpriv_inj, hpriv_disj, hR'⟩ |
    ⟨Y1, Y2, z, X1, X2, hY1, hY2, hdisjY, hz1, hz2, _, _, ⟨x1, hx1⟩, ⟨x2, hx2⟩, hR1, hR2⟩
  · -- `I` and `image priv` are disjoint subsets of `β ⊕ Fin r` with cardinalities summing to `2k - 1`.
    have hdisj : Disjoint I (univ.image priv) := by
      rw [Finset.disjoint_left]
      intro y hyI hyP
      obtain ⟨x, _, rfl⟩ := mem_image.mp hyP
      exact hpriv_disj x hyI
    have hcard_un : (I ∪ univ.image priv).card = Fintype.card (β ⊕ Fin r) := by
      rw [card_union_of_disjoint hdisj, card_image_of_injective _ hpriv_inj,
        card_univ, hcardX, hI_card, hcardY']; omega
    have huniv : I ∪ univ.image priv = univ :=
      eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ]; exact hcard_un.ge)
    have hmem : dummy ∈ I ∪ univ.image priv := by rw [huniv]; exact mem_univ _
    rcases mem_union.mp hmem with hdI | hdP
    · let e : Fin k ≃ α := (Fintype.equivFinOfCardEq hcardX).symm
      have hfalse : R' (e ⟨0, by omega⟩) dummy := (hR' _ dummy).mpr (Or.inl hdI)
      exact hfalse
    · obtain ⟨x, _, hpx⟩ := mem_image.mp hdP
      have hfalse : R' x dummy := (hR' x dummy).mpr (Or.inr hpx.symm)
      exact hfalse
  · -- `Y1 ∪ Y2 ∪ {z}` has cardinality `2k - 1`, so `dummy` belongs to one of them!
    have hcard_un : (insert z (Y1 ∪ Y2)).card = Fintype.card (β ⊕ Fin r) := by
      have hzU : z ∉ Y1 ∪ Y2 := fun h => by rcases mem_union.mp h with h1 | h2 <;> [exact hz1 h1; exact hz2 h2]
      rw [card_insert_of_notMem hzU, card_union_of_disjoint hdisjY, hY1, hY2, hcardY']; omega
    have huniv : insert z (Y1 ∪ Y2) = univ :=
      eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ]; exact hcard_un.ge)
    have hmem : dummy ∈ insert z (Y1 ∪ Y2) := by rw [huniv]; exact mem_univ _
    rcases mem_insert.mp hmem with hdz | hdU
    · exact (hR1 x1 hx1 dummy).mpr (Or.inr hdz)
    · rcases mem_union.mp hdU with hd1 | hd2
      · exact (hR1 x1 hx1 dummy).mpr (Or.inl hd1)
      · exact (hR2 x2 hx2 dummy).mpr (Or.inl hd2)

/-- **Two-Colour Row Lemma (`TRACK6A_HOST_LAWS.md` §1):**
    When BOTH `R` and its complement `¬ R` avoid `C_{2k}` (`k ≥ 3`), Case 1 (common core + private
    labels) is excluded by the opposite-colour cycle `i ↦ (i + 2) % k`, leaving strictly Case 2! -/
theorem row_lemma_two_colour {k : ℕ} (hk : 3 ≤ k)
    (hcardX : Fintype.card α = k) (hcardY : Fintype.card β = 2 * k - 1)
    (R : α → β → Prop) [DecidableRel R]
    (hdeg : ∀ x : α, k ≤ (univ.filter (R x)).card)
    (hnoR : ¬ HasBipCycle R k)
    (hnoB : ¬ HasBipCycle (fun x y => ¬ R x y) k) :
    ∃ (Y1 Y2 : Finset β) (z : β) (X1 X2 : Finset α),
      Y1.card = k - 1 ∧ Y2.card = k - 1 ∧ Disjoint Y1 Y2 ∧ z ∉ Y1 ∧ z ∉ Y2 ∧
      Disjoint X1 X2 ∧ X1 ∪ X2 = univ ∧ X1.Nonempty ∧ X2.Nonempty ∧
      (∀ x ∈ X1, ∀ y, R x y ↔ y ∈ Y1 ∨ y = z) ∧
      (∀ x ∈ X2, ∀ y, R x y ↔ y ∈ Y2 ∨ y = z) := by
  rcases row_lemma hk hcardX hcardY R hdeg hnoR with
    ⟨I, priv, _, hpriv_inj, hpriv_disj, hR⟩ | hCase2
  · exfalso
    apply hnoB
    let e : Fin k ≃ α := (Fintype.equivFinOfCardEq hcardX).symm
    let xs : Fin k → α := fun i => e i
    let ys : Fin k → β := fun i => priv (e ⟨(i.val + 2) % k, Nat.mod_lt _ (by omega)⟩)
    refine ⟨xs, ys, e.injective, ?_, ?_⟩
    · intro a b hab
      have h1 := congrArg Fin.val (e.injective (hpriv_inj hab))
      dsimp only at h1
      have ha := a.isLt; have hb := b.isLt
      apply Fin.ext
      by_cases ha2 : a.val + 2 < k <;> by_cases hb2 : b.val + 2 < k
      · rw [Nat.mod_eq_of_lt ha2, Nat.mod_eq_of_lt hb2] at h1; omega
      · rw [Nat.mod_eq_of_lt ha2] at h1
        have : (b.val + 2) % k = b.val + 2 - k := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [this] at h1; omega
      · rw [Nat.mod_eq_of_lt hb2] at h1
        have : (a.val + 2) % k = a.val + 2 - k := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [this] at h1; omega
      · have hma : (a.val + 2) % k = a.val + 2 - k := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        have hmb : (b.val + 2) % k = b.val + 2 - k := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hma, hmb] at h1; omega
    · intro i
      dsimp only [xs, ys]
      constructor
      · intro h1
        rcases (hR _ _).mp h1 with hI | hEq
        · exact hpriv_disj _ hI
        · have hv := congrArg Fin.val (e.injective (hpriv_inj hEq))
          dsimp only at hv
          have hi := i.isLt
          by_cases h2 : i.val + 2 < k
          · rw [Nat.mod_eq_of_lt h2] at hv; omega
          · have hm : (i.val + 2) % k = i.val + 2 - k := by
              rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
            rw [hm] at hv; omega
      · intro h2
        rcases (hR _ _).mp h2 with hI | hEq
        · exact hpriv_disj _ hI
        · have hv := congrArg Fin.val (e.injective (hpriv_inj hEq))
          dsimp only at hv
          have hi := i.isLt
          by_cases h1 : i.val + 1 < k
          · by_cases h2' : i.val + 2 < k
            · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2'] at hv; omega
            · have hm : (i.val + 2) % k = i.val + 2 - k := by
                rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
              rw [Nat.mod_eq_of_lt h1, hm] at hv; omega
          · have h1m : (i.val + 1) % k = 0 := by rw [show i.val + 1 = k by omega, Nat.mod_self]
            have h2m : (i.val + 2) % k = 1 := by
              rw [show i.val + 2 = k + 1 by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
            rw [h1m, h2m] at hv; omega
  · exact hCase2

end RowLemmaProof

end C1
