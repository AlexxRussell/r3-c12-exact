module

public import CycleProofs.C12Common

@[expose] public section

/-!
# C12HostR9: Rooted Nine-Row Host Theorem `R9` (§3)

Proves the analytic rooted nine-row host theorem `host_R9` (Section 3)
with zero finite search tables and zero black boxes:
1. `transpose_lemma_9_points`: 6 indexed 5-sets on 9 points with >= 6 repeated points yield either
   a bipartite `C_12` or a balanced split into two 5-sets sharing one point (each occurring >= 2 times).
2. `majority_family_dichotomy`: any family of >= 6 majority-red labels against 9 rows avoiding `C_12`
   is either Split (two 4-row wings plus a shared row) or Ordinary (5 repeated rows, outside rows
   having red degree <= 1).
3. Reusable Section 3 path, forest, counting, and closure helpers (`ordinary_ten_path`,
   `four_row_linear_forest_c12`, `seven_by_seven_orientation_green_c12`, etc.).
4. `host_R9`: 9 rows joined to 14 labels with `edgeCountIn G Y <= 56` forces a monochromatic `C_12`.
-/

open SimpleGraph Finset

namespace C1

noncomputable section
open scoped Classical

/-! ## Section 1: Transpose Lemma on Nine Points (§3) -/

section TransposeNine

variable {W : Type*} [DecidableEq W]

private structure R9AltPath {α β : Type*} (R : α → β → Prop) (s : ℕ) where
  x : Fin (s + 1) → α
  y : Fin s → β
  hx : Function.Injective x
  hy : Function.Injective y
  hL : ∀ i : Fin s, R (x ⟨i.val, by omega⟩) (y i)
  hR : ∀ i : Fin s, R (x ⟨i.val + 1, by omega⟩) (y i)

private def r9RotX (s i j : ℕ) (hi : i ≤ s) (_hj : j ≤ s) (r : Fin (s + 1)) : Fin (s + 1) :=
  if h1 : r.val ≤ i then ⟨i - r.val, by omega⟩
  else if h2 : r.val < j then r
  else ⟨s + j - r.val, by omega⟩

private def r9RotY (s i j : ℕ) (hi : i ≤ s) (_hj : j ≤ s) (r : Fin s) : Fin s :=
  if h1 : r.val < i then ⟨i - 1 - r.val, by omega⟩
  else if h2 : r.val < j then r
  else ⟨s + j - 1 - r.val, by omega⟩

private lemma r9RotX_invol {s i j : ℕ} (hij : i < j) (hj : j ≤ s) (r : Fin (s + 1)) :
    r9RotX s i j (by omega) hj (r9RotX s i j (by omega) hj r) = r := by
  apply Fin.ext; unfold r9RotX
  by_cases h1 : r.val ≤ i
  · rw [dite_eq_left h1]; dsimp only; rw [dite_eq_left (by omega : i - r.val ≤ i)]; dsimp only; omega
  · rw [dite_eq_right h1]
    by_cases h2 : r.val < j
    · rw [dite_eq_left h2, dite_eq_right h1, dite_eq_left h2]
    · rw [dite_eq_right h2]; dsimp only
      rw [dite_eq_right (by omega : ¬ (s + j - r.val ≤ i)), dite_eq_right (by omega : ¬ (s + j - r.val < j))]
      dsimp only; omega

private lemma r9RotY_invol {s i j : ℕ} (hij : i < j) (hj : j ≤ s) (r : Fin s) :
    r9RotY s i j (by omega) hj (r9RotY s i j (by omega) hj r) = r := by
  apply Fin.ext; unfold r9RotY
  by_cases h1 : r.val < i
  · rw [dite_eq_left h1]; dsimp only; rw [dite_eq_left (by omega : i - 1 - r.val < i)]; dsimp only; omega
  · rw [dite_eq_right h1]
    by_cases h2 : r.val < j
    · rw [dite_eq_left h2, dite_eq_right h1, dite_eq_left h2]
    · rw [dite_eq_right h2]; dsimp only
      rw [dite_eq_right (by omega : ¬ (s + j - 1 - r.val < i)),
          dite_eq_right (by omega : ¬ (s + j - 1 - r.val < j))]
      dsimp only; omega

private def r9RotatePath {α β : Type*} {R : α → β → Prop} {s : ℕ} (P : R9AltPath R s)
    (i j : Fin (s + 1)) (hij : i.val < j.val)
    (hi : R (P.x ⟨0, by omega⟩) (P.y ⟨i.val, by omega⟩))
    (hj : R (P.x ⟨s, by omega⟩) (P.y ⟨j.val - 1, by omega⟩)) : R9AltPath R s where
  x := fun r => P.x (r9RotX s i.val j.val (by omega) (by omega) r)
  y := fun r => P.y (r9RotY s i.val j.val (by omega) (by omega) r)
  hx := P.hx.comp (Function.LeftInverse.injective (r9RotX_invol hij (by omega)))
  hy := P.hy.comp (Function.LeftInverse.injective (r9RotY_invol hij (by omega)))
  hL := by
    intro r; dsimp only [r9RotX, r9RotY]
    by_cases h1 : r.val < i.val
    · rw [dite_eq_left (by omega : r.val ≤ i.val), dite_eq_left h1]
      have hidx : (⟨i.val - r.val, by omega⟩ : Fin (s + 1)) =
          ⟨(⟨i.val - 1 - r.val, by omega⟩ : Fin s).val + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hidx]; exact P.hR ⟨i.val - 1 - r.val, by omega⟩
    · by_cases h2 : r.val = i.val
      · rw [dite_eq_left (by omega : r.val ≤ i.val), dite_eq_right h1, dite_eq_left (by omega : r.val < j.val)]
        have hx0 : (⟨i.val - r.val, by omega⟩ : Fin (s + 1)) = ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega)
        have hyi : r = ⟨i.val, by omega⟩ := Fin.ext h2
        rw [hx0, hyi]; exact hi
      · by_cases h3 : r.val < j.val
        · rw [dite_eq_right (by omega : ¬ (r.val ≤ i.val)), dite_eq_left h3, dite_eq_right h1, dite_eq_left h3]
          exact P.hL r
        · rw [dite_eq_right (by omega : ¬ (r.val ≤ i.val)), dite_eq_right h3, dite_eq_right h1, dite_eq_right h3]
          have hidx : (⟨s + j.val - r.val, by omega⟩ : Fin (s + 1)) =
              ⟨(⟨s + j.val - 1 - r.val, by omega⟩ : Fin s).val + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [hidx]; exact P.hR ⟨s + j.val - 1 - r.val, by omega⟩
  hR := by
    intro r; dsimp only [r9RotX, r9RotY]
    by_cases h1 : r.val < i.val
    · rw [dite_eq_left (by omega : r.val + 1 ≤ i.val), dite_eq_left h1]
      have hidx : (⟨i.val - (r.val + 1), by omega⟩ : Fin (s + 1)) =
          ⟨(⟨i.val - 1 - r.val, by omega⟩ : Fin s).val, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hidx]; exact P.hL ⟨i.val - 1 - r.val, by omega⟩
    · by_cases h2 : r.val + 1 < j.val
      · rw [dite_eq_right (by omega : ¬ (r.val + 1 ≤ i.val)), dite_eq_left h2, dite_eq_right h1, dite_eq_left (by omega : r.val < j.val)]
        exact P.hR r
      · by_cases h3 : r.val + 1 = j.val
        · rw [dite_eq_right (by omega : ¬ (r.val + 1 ≤ i.val)), dite_eq_right h2, dite_eq_right h1, dite_eq_left (by omega : r.val < j.val)]
          have hxs : (⟨s + j.val - (r.val + 1), by omega⟩ : Fin (s + 1)) = ⟨s, by omega⟩ := Fin.ext (by dsimp only; omega)
          have hyj : r = ⟨j.val - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [hxs, hyj]; exact hj
        · rw [dite_eq_right (by omega : ¬ (r.val + 1 ≤ i.val)), dite_eq_right h2, dite_eq_right h1, dite_eq_right (by omega : ¬ (r.val < j.val))]
          have hidx : (⟨s + j.val - (r.val + 1), by omega⟩ : Fin (s + 1)) =
              ⟨(⟨s + j.val - 1 - r.val, by omega⟩ : Fin s).val, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [hidx]; exact P.hL ⟨s + j.val - 1 - r.val, by omega⟩

private def r9RevPath {α β : Type*} {R : α → β → Prop} {s : ℕ} (P : R9AltPath R s) :
    R9AltPath R s where
  x := fun r => P.x ⟨s - r.val, by omega⟩
  y := fun r => P.y ⟨s - 1 - r.val, by omega⟩
  hx := fun a b h => by
    have hv := congrArg Fin.val (P.hx h); dsimp only at hv
    have := a.isLt; have := b.isLt; exact Fin.ext (by omega)
  hy := fun a b h => by
    have hv := congrArg Fin.val (P.hy h); dsimp only at hv
    have := a.isLt; have := b.isLt; exact Fin.ext (by omega)
  hL := fun r => by
    have hidx : (⟨s - r.val, by omega⟩ : Fin (s + 1)) =
        ⟨(⟨s - 1 - r.val, by omega⟩ : Fin s).val + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [hidx]; exact P.hR ⟨s - 1 - r.val, by omega⟩
  hR := fun r => by
    have hidx : (⟨s - (r.val + 1), by omega⟩ : Fin (s + 1)) =
        ⟨(⟨s - 1 - r.val, by omega⟩ : Fin s).val, by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [hidx]; exact P.hL ⟨s - 1 - r.val, by omega⟩

private def r9PathI {α β : Type*} [DecidableEq β] {R : α → β → Prop} {s : ℕ} (P : R9AltPath R s) :
    Finset β :=
  univ.image P.y

private def r9ExtNbhd {α β : Type*} [Fintype β] [DecidableEq β] (R : α → β → Prop)
    {s : ℕ} (P : R9AltPath R s) (a : α) : Finset β :=
  (univ.filter (R a)) \ r9PathI P

private def r9PathD {α β : Type*} (R : α → β → Prop) {s : ℕ} (P : R9AltPath R s) :
    Finset (Fin (s + 1)) :=
  univ.filter fun i => ∃ hi : i.val < s, R (P.x ⟨0, by omega⟩) (P.y ⟨i.val, hi⟩)

private def r9PathE {α β : Type*} (R : α → β → Prop) {s : ℕ} (P : R9AltPath R s) :
    Finset (Fin (s + 1)) :=
  univ.filter fun j => ∃ hj : 0 < j.val, R (P.x ⟨s, by omega⟩) (P.y ⟨j.val - 1, by omega⟩)

private lemma r9RotatePath_pathI {α β : Type*} [DecidableEq β] {R : α → β → Prop} {s : ℕ}
    (P : R9AltPath R s) (i j : Fin (s + 1)) (hij : i.val < j.val)
    (hi : R (P.x ⟨0, by omega⟩) (P.y ⟨i.val, by omega⟩))
    (hj : R (P.x ⟨s, by omega⟩) (P.y ⟨j.val - 1, by omega⟩)) :
    r9PathI (r9RotatePath P i j hij hi hj) = r9PathI P := by
  ext w; simp only [r9PathI, mem_image, mem_univ, true_and, r9RotatePath]
  constructor
  · rintro ⟨r, rfl⟩; exact ⟨_, rfl⟩
  · rintro ⟨r, rfl⟩
    refine ⟨r9RotY s i.val j.val (by omega) (by omega) r, ?_⟩
    rw [r9RotY_invol hij (by omega)]

private lemma r9RevPath_pathI {α β : Type*} [DecidableEq β] {R : α → β → Prop} {s : ℕ}
    (P : R9AltPath R s) : r9PathI (r9RevPath P) = r9PathI P := by
  ext w; simp only [r9PathI, mem_image, mem_univ, true_and, r9RevPath]
  constructor
  · rintro ⟨r, rfl⟩; exact ⟨_, rfl⟩
  · rintro ⟨r, rfl⟩
    refine ⟨⟨s - 1 - r.val, by omega⟩, ?_⟩
    congr 1; apply Fin.ext; dsimp only; omega

private lemma r9RotatePath_x0 {α β : Type*} {R : α → β → Prop} {s : ℕ}
    (P : R9AltPath R s) (i j : Fin (s + 1)) (hij : i.val < j.val)
    (hi : R (P.x ⟨0, by omega⟩) (P.y ⟨i.val, by omega⟩))
    (hj : R (P.x ⟨s, by omega⟩) (P.y ⟨j.val - 1, by omega⟩)) :
    (r9RotatePath P i j hij hi hj).x ⟨0, by omega⟩ = P.x i := by
  dsimp only [r9RotatePath, r9RotX]
  rw [dite_eq_left (Nat.zero_le _)]
  congr 1

private lemma r9RotatePath_xs {α β : Type*} {R : α → β → Prop} {s : ℕ}
    (P : R9AltPath R s) (i j : Fin (s + 1)) (hij : i.val < j.val)
    (hi : R (P.x ⟨0, by omega⟩) (P.y ⟨i.val, by omega⟩))
    (hj : R (P.x ⟨s, by omega⟩) (P.y ⟨j.val - 1, by omega⟩)) :
    (r9RotatePath P i j hij hi hj).x ⟨s, by omega⟩ = P.x j := by
  dsimp only [r9RotatePath, r9RotX]
  rw [dite_eq_right (by omega : ¬ (s ≤ i.val)), dite_eq_right (by omega : ¬ (s < j.val))]
  congr 1; apply Fin.ext; dsimp only; omega

private lemma r9RotatePath5_x0 {α β : Type*} {R : α → β → Prop}
    (P : R9AltPath R 5) (i j : Fin 6) (hij : i.val < j.val)
    (hi : R (P.x 0) (P.y ⟨i.val, by omega⟩))
    (hj : R (P.x 5) (P.y ⟨j.val - 1, by omega⟩)) :
    (r9RotatePath P i j hij hi hj).x 0 = P.x i :=
  r9RotatePath_x0 P i j hij hi hj

private lemma r9RotatePath5_x5 {α β : Type*} {R : α → β → Prop}
    (P : R9AltPath R 5) (i j : Fin 6) (hij : i.val < j.val)
    (hi : R (P.x 0) (P.y ⟨i.val, by omega⟩))
    (hj : R (P.x 5) (P.y ⟨j.val - 1, by omega⟩)) :
    (r9RotatePath P i j hij hi hj).x 5 = P.x j :=
  r9RotatePath_xs P i j hij hi hj

private def r9Vec4 {α : Type*} (a0 a1 a2 a3 : α) : Fin 4 → α
  | ⟨0, _⟩ => a0 | ⟨1, _⟩ => a1 | ⟨2, _⟩ => a2 | ⟨3, _⟩ => a3

private def r9Vec6 {α : Type*} (a0 a1 a2 a3 a4 a5 : α) : Fin 6 → α
  | ⟨0, _⟩ => a0 | ⟨1, _⟩ => a1 | ⟨2, _⟩ => a2 | ⟨3, _⟩ => a3 | ⟨4, _⟩ => a4 | ⟨5, _⟩ => a5

private lemma r9_inj6 {α : Type*} (a0 a1 a2 a3 a4 a5 : α)
    (h01 : a0 ≠ a1) (h02 : a0 ≠ a2) (h03 : a0 ≠ a3) (h04 : a0 ≠ a4) (h05 : a0 ≠ a5)
    (h12 : a1 ≠ a2) (h13 : a1 ≠ a3) (h14 : a1 ≠ a4) (h15 : a1 ≠ a5)
    (h23 : a2 ≠ a3) (h24 : a2 ≠ a4) (h25 : a2 ≠ a5)
    (h34 : a3 ≠ a4) (h35 : a3 ≠ a5) (h45 : a4 ≠ a5) :
    Function.Injective (r9Vec6 a0 a1 a2 a3 a4 a5) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp only [r9Vec6] at h <;>
    first | rfl | exact (h01 h).elim | exact (h01 h.symm).elim |
      exact (h02 h).elim | exact (h02 h.symm).elim |
      exact (h03 h).elim | exact (h03 h.symm).elim |
      exact (h04 h).elim | exact (h04 h.symm).elim |
      exact (h05 h).elim | exact (h05 h.symm).elim |
      exact (h12 h).elim | exact (h12 h.symm).elim |
      exact (h13 h).elim | exact (h13 h.symm).elim |
      exact (h14 h).elim | exact (h14 h.symm).elim |
      exact (h15 h).elim | exact (h15 h.symm).elim |
      exact (h23 h).elim | exact (h23 h.symm).elim |
      exact (h24 h).elim | exact (h24 h.symm).elim |
      exact (h25 h).elim | exact (h25 h.symm).elim |
      exact (h34 h).elim | exact (h34 h.symm).elim |
      exact (h35 h).elim | exact (h35 h.symm).elim |
      exact (h45 h).elim | exact (h45 h.symm).elim

private lemma r9_six_cycle_from_vec {α β : Type*} {R : α → β → Prop}
    (x0 x1 x2 x3 x4 x5 : α) (y0 y1 y2 y3 y4 y5 : β)
    (hx : Function.Injective (r9Vec6 x0 x1 x2 x3 x4 x5))
    (hy : Function.Injective (r9Vec6 y0 y1 y2 y3 y4 y5))
    (h0 : R x0 y0 ∧ R x1 y0) (h1 : R x1 y1 ∧ R x2 y1) (h2 : R x2 y2 ∧ R x3 y2)
    (h3 : R x3 y3 ∧ R x4 y3) (h4 : R x4 y4 ∧ R x5 y4) (h5 : R x5 y5 ∧ R x0 y5) :
    HasBipCycle R 6 := by
  refine ⟨r9Vec6 x0 x1 x2 x3 x4 x5, r9Vec6 y0 y1 y2 y3 y4 y5, hx, hy, fun i => ?_⟩
  fin_cases i <;> assumption

private lemma r9Path_close_cycle {α β : Type*} [DecidableEq β] {R : α → β → Prop} {s : ℕ}
    (P : R9AltPath R s) (w : β) (hwI : w ∉ r9PathI P)
    (h0 : R (P.x ⟨0, by omega⟩) w) (hs : R (P.x ⟨s, by omega⟩) w) :
    HasBipCycle (fun (a : Fin (s + 1)) (b : β) => R (P.x a) b) (s + 1) := by
  let ys : Fin (s + 1) → β := fun r => if hr : r.val < s then P.y ⟨r.val, hr⟩ else w
  refine ⟨id, ys, Function.injective_id, ?_, ?_⟩
  · intro a b hEq; dsimp only [ys] at hEq
    split_ifs at hEq with ha hb hb
    · have := congrArg Fin.val (P.hy hEq); dsimp only at this; exact Fin.ext this
    · exact (hwI (hEq ▸ mem_image.mpr ⟨_, mem_univ _, rfl⟩)).elim
    · exact (hwI (hEq.symm ▸ mem_image.mpr ⟨_, mem_univ _, rfl⟩)).elim
    · have := a.isLt; have := b.isLt; exact Fin.ext (by omega)
  · intro r; dsimp only [ys, id]
    have hr := r.isLt
    by_cases hlt : r.val < s
    · rw [dite_eq_left hlt]
      have hnext : (r.val + 1) % (s + 1) = r.val + 1 := Nat.mod_eq_of_lt (by omega)
      refine ⟨P.hL ⟨r.val, hlt⟩, ?_⟩
      convert P.hR ⟨r.val, hlt⟩ using 2 <;> exact Fin.ext (by dsimp only; exact hnext)
    · rw [dite_eq_right hlt]
      have hrs : r = ⟨s, by omega⟩ := Fin.ext (by dsimp only; omega)
      have hwrap : (⟨(r.val + 1) % (s + 1), Nat.mod_lt _ (by omega)⟩ : Fin (s + 1)) = ⟨0, by omega⟩ :=
        Fin.ext (by dsimp only; rw [show r.val + 1 = s + 1 by omega, Nat.mod_self])
      exact ⟨hrs ▸ hs, hwrap ▸ h0⟩

/-- In a 6-by-9 bipartite graph with all row degrees 5, closing any non-spanning path `P` (`s < 5`)
    into a cycle on its `s + 1` rows produces a longer path `R9AltPath R (s + 1)`. -/
private lemma r9_extend_of_closed_path {U : Finset W} (hU : U.card = 9)
    {R : Fin 6 → U → Prop} (hdeg : ∀ i : Fin 6, (univ.filter (R i)).card = 5)
    {s : ℕ} (hs : s < 5) (P : R9AltPath R s)
    (w : U) (hwI : w ∉ r9PathI P)
    (h0 : R (P.x ⟨0, by omega⟩) w) (hlast : R (P.x ⟨s, by omega⟩) w) :
    Nonempty (R9AltPath R (s + 1)) := by
  have hex_z : ∃ z : Fin 6, z ∉ univ.image P.x := by
    by_contra hall; push Not at hall
    have hcard : (univ.image P.x).card = 6 := by
      have hsub : (univ : Finset (Fin 6)) ⊆ univ.image P.x := fun z _ => hall z
      have hle := card_le_card hsub; rw [card_univ, Fintype.card_fin] at hle
      have hle2 : (univ.image P.x).card ≤ 6 := (card_le_univ _).trans (by rw [Fintype.card_fin])
      omega
    rw [card_image_of_injective _ P.hx, card_univ, Fintype.card_fin] at hcard; omega
  obtain ⟨z, hz⟩ := hex_z
  have hz_ne : ∀ r : Fin (s + 1), P.x r ≠ z := fun r h => hz (mem_image.mpr ⟨r, mem_univ _, h⟩)
  have hinter : ((univ.filter (R z)) ∩ (univ.filter (R (P.x ⟨0, by omega⟩)))).Nonempty := by
    rw [← card_pos]
    have hcu := card_union_add_card_inter (univ.filter (R z)) (univ.filter (R (P.x ⟨0, by omega⟩)))
    have hun : ((univ.filter (R z)) ∪ (univ.filter (R (P.x ⟨0, by omega⟩)))).card ≤ 9 :=
      (card_le_univ _).trans (by rw [Fintype.card_coe, hU])
    rw [hdeg z, hdeg _] at hcu; omega
  obtain ⟨c, hc⟩ := hinter
  have hcz : R z c := (mem_filter.mp (mem_inter.mp hc).1).2
  have hc0 : R (P.x ⟨0, by omega⟩) c := (mem_filter.mp (mem_inter.mp hc).2).2
  let cycY : Fin (s + 1) → U := fun r => if hr : r.val < s then P.y ⟨r.val, hr⟩ else w
  have hcycY_inj : Function.Injective cycY := by
    intro a b hEq; dsimp only [cycY] at hEq
    split_ifs at hEq with ha hb hb
    · have := congrArg Fin.val (P.hy hEq); dsimp only at this; exact Fin.ext this
    · exact (hwI (hEq ▸ mem_image.mpr ⟨_, mem_univ _, rfl⟩)).elim
    · exact (hwI (hEq.symm ▸ mem_image.mpr ⟨_, mem_univ _, rfl⟩)).elim
    · have := a.isLt; have := b.isLt; exact Fin.ext (by omega)
  by_cases hc_cyc : ∃ r0 : Fin (s + 1), cycY r0 = c
  · obtain ⟨r0, hr0⟩ := hc_cyc
    have hcyc_adj : ∀ r : Fin (s + 1),
        R (P.x r) (cycY r) ∧ R (P.x ⟨(r.val + 1) % (s + 1), Nat.mod_lt _ (by omega)⟩) (cycY r) := by
      intro r; dsimp only [cycY]; have hr := r.isLt
      by_cases hlt : r.val < s
      · rw [dite_eq_left hlt]
        have hnext : (r.val + 1) % (s + 1) = r.val + 1 := Nat.mod_eq_of_lt (by omega)
        refine ⟨P.hL ⟨r.val, hlt⟩, ?_⟩
        convert P.hR ⟨r.val, hlt⟩ using 2 <;> exact Fin.ext (by dsimp only; exact hnext)
      · rw [dite_eq_right hlt]
        have hrs : r = ⟨s, by omega⟩ := Fin.ext (by dsimp only; omega)
        have hwrap : (⟨(r.val + 1) % (s + 1), Nat.mod_lt _ (by omega)⟩ : Fin (s + 1)) = ⟨0, by omega⟩ :=
          Fin.ext (by dsimp only; rw [show r.val + 1 = s + 1 by omega, Nat.mod_self])
        exact ⟨hrs ▸ hlast, hwrap ▸ h0⟩
    have hshift_inj : ∀ (c0 : ℕ) (a b : Fin (s + 1)),
        (c0 + a.val) % (s + 1) = (c0 + b.val) % (s + 1) → a = b := by
      intro c0 a b h1
      set m := c0 % (s + 1)
      have hm : m < s + 1 := Nat.mod_lt _ (by omega)
      have hmod : (m + a.val) % (s + 1) = (m + b.val) % (s + 1) := by
        calc (m + a.val) % (s + 1) = (c0 + a.val) % (s + 1) := by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          _ = (c0 + b.val) % (s + 1) := h1
          _ = (m + b.val) % (s + 1) := by symm; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have ha := a.isLt; have hb := b.isLt; apply Fin.ext
      by_cases c1 : m + a.val < s + 1 <;> by_cases c2 : m + b.val < s + 1
      · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_of_lt c2] at hmod; omega
      · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hmod; omega
      · rw [Nat.mod_eq_of_lt c2, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hmod; omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hmod; omega
    refine ⟨{
      x := fun i => if hi : i.val = 0 then z
        else P.x ⟨(r0.val + i.val) % (s + 1), Nat.mod_lt _ (by omega)⟩
      y := fun i => cycY ⟨(r0.val + i.val) % (s + 1), Nat.mod_lt _ (by omega)⟩
      hx := by
        intro a b hEq; dsimp only at hEq
        split_ifs at hEq with ha hb hb
        · exact Fin.ext (by omega)
        · exact (hz_ne _ hEq.symm).elim
        · exact (hz_ne _ hEq).elim
        · have hv := congrArg Fin.val (P.hx hEq); dsimp only at hv
          have ha' := a.isLt; have hb' := b.isLt
          have h1 := hshift_inj (r0.val + 1) ⟨a.val - 1, by omega⟩ ⟨b.val - 1, by omega⟩
            (by dsimp only; rw [show r0.val + 1 + (a.val - 1) = r0.val + a.val by omega,
                                show r0.val + 1 + (b.val - 1) = r0.val + b.val by omega]; exact hv)
          have := congrArg Fin.val h1; dsimp only at this; exact Fin.ext (by omega)
      hy := fun a b hEq => hshift_inj r0.val a b (congrArg Fin.val (hcycY_inj hEq))
      hL := by
        intro i; dsimp only
        by_cases hi : i.val = 0
        · rw [dite_eq_left hi]
          have h0' : (⟨(r0.val + i.val) % (s + 1), Nat.mod_lt _ (by omega)⟩ : Fin (s + 1)) = r0 :=
            Fin.ext (by dsimp only; rw [hi, Nat.add_zero, Nat.mod_eq_of_lt r0.isLt])
          rw [h0', hr0]; exact hcz
        · rw [dite_eq_right hi]; exact (hcyc_adj _).1
      hR := by
        intro i; dsimp only
        rw [dite_eq_right (by omega : ¬ (i.val + 1 = 0))]
        have hstep : (⟨(r0.val + (i.val + 1)) % (s + 1), Nat.mod_lt _ (by omega)⟩ : Fin (s + 1)) =
            ⟨(((r0.val + i.val) % (s + 1)) + 1) % (s + 1), Nat.mod_lt _ (by omega)⟩ := by
          apply Fin.ext; dsimp only; rw [Nat.mod_add_mod, Nat.add_assoc]
        rw [hstep]; exact (hcyc_adj ⟨(r0.val + i.val) % (s + 1), Nat.mod_lt _ (by omega)⟩).2
    }⟩
  · push Not at hc_cyc
    have hcI : ∀ r : Fin s, P.y r ≠ c := fun r h =>
      hc_cyc ⟨r.val, by omega⟩ (by dsimp only [cycY]; rw [dite_eq_left r.isLt]; exact h)
    refine ⟨{
      x := fun i => if hi : i.val = 0 then z else P.x ⟨i.val - 1, by have := i.isLt; omega⟩
      y := fun i => if hi : i.val = 0 then c else P.y ⟨i.val - 1, by have := i.isLt; omega⟩
      hx := by
        intro a b hEq; dsimp only at hEq; split_ifs at hEq with ha hb hb
        · exact Fin.ext (by omega)
        · exact (hz_ne _ hEq.symm).elim
        · exact (hz_ne _ hEq).elim
        · have := congrArg Fin.val (P.hx hEq); dsimp only at this; exact Fin.ext (by omega)
      hy := by
        intro a b hEq; dsimp only at hEq; split_ifs at hEq with ha hb hb
        · exact Fin.ext (by omega)
        · exact (hcI _ hEq.symm).elim
        · exact (hcI _ hEq).elim
        · have := congrArg Fin.val (P.hy hEq); dsimp only at this; exact Fin.ext (by omega)
      hL := by
        intro i; dsimp only
        by_cases hi : i.val = 0
        · rw [dite_eq_left hi, dite_eq_left hi]; exact hcz
        · rw [dite_eq_right hi, dite_eq_right hi]; exact P.hL ⟨i.val - 1, by omega⟩
      hR := by
        intro i; dsimp only
        rw [dite_eq_right (by omega : ¬ (i.val + 1 = 0))]
        by_cases hi : i.val = 0
        · rw [dite_eq_left hi]
          have h0' : (⟨i.val + 1 - 1, by omega⟩ : Fin (s + 1)) = ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [h0']; exact hc0
        · rw [dite_eq_right hi]
          have hidx : (⟨i.val + 1 - 1, by omega⟩ : Fin (s + 1)) =
              ⟨(⟨i.val - 1, by omega⟩ : Fin s).val + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [hidx]; exact P.hR ⟨i.val - 1, by omega⟩
    }⟩

/-- Key exterior-neighbourhood disjointness & counting identities on any maximal `R9AltPath R s`. -/
private lemma r9_path_disj_and_bounds {U : Finset W} (hU : U.card = 9)
    {R : Fin 6 → U → Prop} (hdeg : ∀ i : Fin 6, (univ.filter (R i)).card = 5)
    (hno : ¬ HasBipCycle R 6)
    {s : ℕ} (hs1 : 1 ≤ s) (hs5 : s ≤ 5) (P : R9AltPath R s)
    (hmax : s < 5 → ¬ Nonempty (R9AltPath R (s + 1))) :
    (∀ i ∈ r9PathD R P, ∀ j ∈ r9PathE R P, i.val < j.val →
      Disjoint (r9ExtNbhd R P (P.x i)) (r9ExtNbhd R P (P.x j))) ∧
    ((r9PathD R P).card + (r9ExtNbhd R P (P.x ⟨0, by omega⟩)).card = 5) ∧
    ((r9PathE R P).card + (r9ExtNbhd R P (P.x ⟨s, by omega⟩)).card = 5) ∧
    ((r9ExtNbhd R P (P.x ⟨0, by omega⟩)).card + (r9ExtNbhd R P (P.x ⟨s, by omega⟩)).card +
      ∑ i ∈ r9PathD R P ∩ r9PathE R P, (r9ExtNbhd R P (P.x i)).card ≤ 9 - s) ∧
    ((r9ExtNbhd R P (P.x ⟨0, by omega⟩)).card + (r9ExtNbhd R P (P.x ⟨s, by omega⟩)).card +
      (r9PathD R P ∩ r9PathE R P).card + (r9PathD R P ∪ r9PathE R P).card = 10) := by
  have hno_close : ∀ Q : R9AltPath R s,
      Disjoint (r9ExtNbhd R Q (Q.x ⟨0, by omega⟩)) (r9ExtNbhd R Q (Q.x ⟨s, by omega⟩)) := by
    intro Q; rw [Finset.disjoint_left]; intro w hw0 hws
    have hwI : w ∉ r9PathI Q := (mem_sdiff.mp hw0).2
    have h0 : R (Q.x ⟨0, by omega⟩) w := (mem_filter.mp (mem_sdiff.mp hw0).1).2
    have hlast : R (Q.x ⟨s, by omega⟩) w := (mem_filter.mp (mem_sdiff.mp hws).1).2
    by_cases hlt : s < 5
    · exact hmax hlt (r9_extend_of_closed_path hU hdeg hlt Q w hwI h0 hlast)
    · have hsEq : s = 5 := by omega
      subst hsEq
      exact hno ((r9Path_close_cycle Q w hwI h0 hlast).map Q.x id Q.hx Function.injective_id fun _ _ h => h)
  have hdisjDE : ∀ i ∈ r9PathD R P, ∀ j ∈ r9PathE R P, i.val < j.val →
      Disjoint (r9ExtNbhd R P (P.x i)) (r9ExtNbhd R P (P.x j)) := by
    intro i hi j hj hij
    obtain ⟨hiLt, hRi⟩ := (mem_filter.mp hi).2
    obtain ⟨hjGt, hRj⟩ := (mem_filter.mp hj).2
    let Q := r9RotatePath P i j hij hRi hRj
    have hQ := hno_close Q
    have hI : r9PathI Q = r9PathI P := r9RotatePath_pathI P i j hij hRi hRj
    have hx0 : Q.x ⟨0, by omega⟩ = P.x i := r9RotatePath_x0 P i j hij hRi hRj
    have hxs : Q.x ⟨s, by omega⟩ = P.x j := r9RotatePath_xs P i j hij hRi hRj
    simpa only [r9ExtNbhd, hI, hx0, hxs] using hQ
  have hD_card : (r9PathD R P).card + (r9ExtNbhd R P (P.x ⟨0, by omega⟩)).card = 5 := by
    have hbij : (r9PathD R P).card = ((univ.filter (R (P.x ⟨0, by omega⟩))) ∩ r9PathI P).card := by
      refine card_bij (fun i hi => P.y ⟨i.val, (mem_filter.mp hi).2.1⟩) ?_ ?_ ?_
      · intro i hi
        obtain ⟨hiLt, hRi⟩ := (mem_filter.mp hi).2
        exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hRi⟩, mem_image.mpr ⟨_, mem_univ _, rfl⟩⟩
      · intro a ha b hb hEq
        have := congrArg Fin.val (P.hy hEq); dsimp only at this; exact Fin.ext this
      · intro w hw
        obtain ⟨hwR, hwI⟩ := mem_inter.mp hw
        obtain ⟨r, _, rfl⟩ := mem_image.mp hwI
        exact ⟨⟨r.val, by omega⟩, mem_filter.mpr ⟨mem_univ _, r.isLt, (mem_filter.mp hwR).2⟩, rfl⟩
    rw [hbij, r9ExtNbhd, card_inter_add_card_sdiff, hdeg]
  have hE_card : (r9PathE R P).card + (r9ExtNbhd R P (P.x ⟨s, by omega⟩)).card = 5 := by
    have hbij : (r9PathE R P).card = ((univ.filter (R (P.x ⟨s, by omega⟩))) ∩ r9PathI P).card := by
      refine card_bij (fun j hj => P.y ⟨j.val - 1, by have := j.isLt; have := (mem_filter.mp hj).2.1; omega⟩) ?_ ?_ ?_
      · intro j hj
        obtain ⟨hjGt, hRj⟩ := (mem_filter.mp hj).2
        exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hRj⟩, mem_image.mpr ⟨_, mem_univ _, rfl⟩⟩
      · intro a ha b hb hEq
        have haGt := (mem_filter.mp ha).2.1; have hbGt := (mem_filter.mp hb).2.1
        have := congrArg Fin.val (P.hy hEq); dsimp only at this; exact Fin.ext (by omega)
      · intro w hw
        obtain ⟨hwR, hwI⟩ := mem_inter.mp hw
        obtain ⟨r, _, rfl⟩ := mem_image.mp hwI
        exact ⟨⟨r.val + 1, by omega⟩, mem_filter.mpr ⟨mem_univ _, by dsimp only; omega, (mem_filter.mp hwR).2⟩, rfl⟩
    rw [hbij, r9ExtNbhd, card_inter_add_card_sdiff, hdeg]
  have h0D : (⟨0, by omega⟩ : Fin (s + 1)) ∈ r9PathD R P :=
    mem_filter.mpr ⟨mem_univ _, by dsimp only; omega, P.hL ⟨0, by omega⟩⟩
  have hsE : (⟨s, by omega⟩ : Fin (s + 1)) ∈ r9PathE R P :=
    mem_filter.mpr ⟨mem_univ _, by dsimp only; omega, by convert P.hR ⟨s - 1, by omega⟩ using 2 <;> exact Fin.ext (by dsimp only; omega)⟩
  let S : Finset (Fin (s + 1)) := insert ⟨0, by omega⟩ (insert ⟨s, by omega⟩ (r9PathD R P ∩ r9PathE R P))
  have h0NotDE : (⟨0, by omega⟩ : Fin (s + 1)) ∉ r9PathD R P ∩ r9PathE R P := by
    intro h; have := (mem_filter.mp (mem_inter.mp h).2).2.1; dsimp only at this; omega
  have hsNotDE : (⟨s, by omega⟩ : Fin (s + 1)) ∉ r9PathD R P ∩ r9PathE R P := by
    intro h; have := (mem_filter.mp (mem_inter.mp h).1).2.1; dsimp only at this; omega
  have h0NeS : (⟨0, by omega⟩ : Fin (s + 1)) ≠ ⟨s, by omega⟩ := fun h => by
    have := congrArg Fin.val h; dsimp only at this; omega
  have hpw : Set.PairwiseDisjoint (S : Set (Fin (s + 1))) (fun i => r9ExtNbhd R P (P.x i)) := by
    intro a ha b hb hab
    have hlt_or : a.val < b.val ∨ b.val < a.val := by have : a.val ≠ b.val := fun h => hab (Fin.ext h); omega
    have hpair : ∀ u v : Fin (s + 1), u ∈ S → v ∈ S → u.val < v.val →
        Disjoint (r9ExtNbhd R P (P.x u)) (r9ExtNbhd R P (P.x v)) := by
      intro u v hu hv huv
      have huD : u ∈ r9PathD R P := by
        rcases mem_insert.mp hu with rfl | hu'
        · exact h0D
        · rcases mem_insert.mp hu' with rfl | hu''
          · have := v.isLt; dsimp only at huv; omega
          · exact (mem_inter.mp hu'').1
      have hvE : v ∈ r9PathE R P := by
        rcases mem_insert.mp hv with rfl | hv'
        · dsimp only at huv; omega
        · rcases mem_insert.mp hv' with rfl | hv''
          · exact hsE
          · exact (mem_inter.mp hv'').2
      exact hdisjDE u huD v hvE huv
    rcases hlt_or with h | h
    · exact hpair a b ha hb h
    · exact (hpair b a hb ha h).symm
  have hO_card : (univ \ r9PathI P : Finset U).card = 9 - s := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (subset_univ _),
        card_univ, Fintype.card_coe, hU, r9PathI, card_image_of_injective _ P.hy,
        card_univ, Fintype.card_fin]
  have hsum_le : (r9ExtNbhd R P (P.x ⟨0, by omega⟩)).card + (r9ExtNbhd R P (P.x ⟨s, by omega⟩)).card +
      ∑ i ∈ r9PathD R P ∩ r9PathE R P, (r9ExtNbhd R P (P.x i)).card ≤ 9 - s := by
    have hbi_sub : S.biUnion (fun i => r9ExtNbhd R P (P.x i)) ⊆ univ \ r9PathI P := by
      intro w hw; obtain ⟨i, _, hwi⟩ := mem_biUnion.mp hw
      exact mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hwi).2⟩
    have hbi_card : (S.biUnion fun i => r9ExtNbhd R P (P.x i)).card =
        ∑ i ∈ S, (r9ExtNbhd R P (P.x i)).card := card_biUnion hpw
    have hle := card_le_card hbi_sub
    rw [hbi_card, hO_card] at hle
    have hSsum : ∑ i ∈ S, (r9ExtNbhd R P (P.x i)).card =
        (r9ExtNbhd R P (P.x ⟨0, by omega⟩)).card + (r9ExtNbhd R P (P.x ⟨s, by omega⟩)).card +
        ∑ i ∈ r9PathD R P ∩ r9PathE R P, (r9ExtNbhd R P (P.x i)).card := by
      dsimp only [S]
      rw [sum_insert (by intro h; rcases mem_insert.mp h with h1 | h2; exact h0NeS h1; exact h0NotDE h2),
          sum_insert hsNotDE]; omega
    omega
  have hDE_eq : (r9ExtNbhd R P (P.x ⟨0, by omega⟩)).card + (r9ExtNbhd R P (P.x ⟨s, by omega⟩)).card +
      (r9PathD R P ∩ r9PathE R P).card + (r9PathD R P ∪ r9PathE R P).card = 10 := by
    have hcu := card_union_add_card_inter (r9PathD R P) (r9PathE R P)
    omega
  exact ⟨hdisjDE, hD_card, hE_card, hsum_le, hDE_eq⟩

private lemma r9_path_disj_and_bounds5 {U : Finset W} (hU : U.card = 9)
    {R : Fin 6 → U → Prop} (hdeg : ∀ i : Fin 6, (univ.filter (R i)).card = 5)
    (hno : ¬ HasBipCycle R 6) (P : R9AltPath R 5) :
    (∀ i ∈ r9PathD R P, ∀ j ∈ r9PathE R P, i.val < j.val →
      Disjoint (r9ExtNbhd R P (P.x i)) (r9ExtNbhd R P (P.x j))) ∧
    ((r9PathD R P).card + (r9ExtNbhd R P (P.x 0)).card = 5) ∧
    ((r9PathE R P).card + (r9ExtNbhd R P (P.x 5)).card = 5) ∧
    ((r9ExtNbhd R P (P.x 0)).card + (r9ExtNbhd R P (P.x 5)).card +
      ∑ i ∈ r9PathD R P ∩ r9PathE R P, (r9ExtNbhd R P (P.x i)).card ≤ 4) ∧
    ((r9ExtNbhd R P (P.x 0)).card + (r9ExtNbhd R P (P.x 5)).card +
      (r9PathD R P ∩ r9PathE R P).card + (r9PathD R P ∪ r9PathE R P).card = 10) :=
  r9_path_disj_and_bounds hU hdeg hno (by omega) (le_refl 5) P (fun h => by omega)

/-- Every maximal alternating path in a `C_12`-free 6-by-9 5-regular bipartite graph spans all 6 rows (`s = 5`). -/
private lemma r9_max_path_is_spanning {U : Finset W} (hU : U.card = 9)
    {R : Fin 6 → U → Prop} (hdeg : ∀ i : Fin 6, (univ.filter (R i)).card = 5)
    (hno : ¬ HasBipCycle R 6)
    {s : ℕ} (hs1 : 1 ≤ s) (hs5 : s ≤ 5) (P : R9AltPath R s)
    (hmax : s < 5 → ¬ Nonempty (R9AltPath R (s + 1))) :
    s = 5 := by
  by_contra hne
  have hlt : s < 5 := by omega
  obtain ⟨hdisjDE, _, _, hsum_le, hDE_eq⟩ := r9_path_disj_and_bounds hU hdeg hno hs1 hs5 P hmax
  have hpos : ∀ a : Fin 6, 1 ≤ (r9ExtNbhd R P a).card := by
    intro a
    have hsub : (univ.filter (R a)) ∩ r9PathI P ⊆ r9PathI P := inter_subset_right
    have hle : ((univ.filter (R a)) ∩ r9PathI P).card ≤ s := by
      have h1 := card_le_card hsub
      rwa [r9PathI, card_image_of_injective _ P.hy, card_univ, Fintype.card_fin] at h1
    have hsd := card_inter_add_card_sdiff (univ.filter (R a)) (r9PathI P)
    rw [hdeg a] at hsd
    change ((univ.filter (R a)) ∩ r9PathI P).card + (r9ExtNbhd R P a).card = 5 at hsd
    omega
  have hsum_ge : (r9PathD R P ∩ r9PathE R P).card ≤
      ∑ i ∈ r9PathD R P ∩ r9PathE R P, (r9ExtNbhd R P (P.x i)).card := by
    calc (r9PathD R P ∩ r9PathE R P).card = ∑ _i ∈ r9PathD R P ∩ r9PathE R P, 1 := by simp
      _ ≤ _ := sum_le_sum fun i _ => hpos (P.x i)
  let S : Finset (Fin (s + 1)) := insert ⟨0, by omega⟩ (insert ⟨s, by omega⟩ (r9PathD R P ∩ r9PathE R P))
  have h0D : (⟨0, by omega⟩ : Fin (s + 1)) ∈ r9PathD R P :=
    mem_filter.mpr ⟨mem_univ _, by dsimp only; omega, P.hL ⟨0, by omega⟩⟩
  have hsE : (⟨s, by omega⟩ : Fin (s + 1)) ∈ r9PathE R P :=
    mem_filter.mpr ⟨mem_univ _, by dsimp only; omega, by convert P.hR ⟨s - 1, by omega⟩ using 2 <;> exact Fin.ext (by dsimp only; omega)⟩
  have h0NotDE : (⟨0, by omega⟩ : Fin (s + 1)) ∉ r9PathD R P ∩ r9PathE R P := by
    intro h; have := (mem_filter.mp (mem_inter.mp h).2).2.1; dsimp only at this; omega
  have hsNotDE : (⟨s, by omega⟩ : Fin (s + 1)) ∉ r9PathD R P ∩ r9PathE R P := by
    intro h; have := (mem_filter.mp (mem_inter.mp h).1).2.1; dsimp only at this; omega
  have h0NeS : (⟨0, by omega⟩ : Fin (s + 1)) ≠ ⟨s, by omega⟩ := fun h => by
    have := congrArg Fin.val h; dsimp only at this; omega
  have hpw : Set.PairwiseDisjoint (S : Set (Fin (s + 1))) (fun i => r9ExtNbhd R P (P.x i)) := by
    intro a ha b hb hab
    have hlt_or : a.val < b.val ∨ b.val < a.val := by have : a.val ≠ b.val := fun h => hab (Fin.ext h); omega
    have hpair : ∀ u v : Fin (s + 1), u ∈ S → v ∈ S → u.val < v.val →
        Disjoint (r9ExtNbhd R P (P.x u)) (r9ExtNbhd R P (P.x v)) := by
      intro u v hu hv huv
      have huD : u ∈ r9PathD R P := by
        rcases mem_insert.mp hu with rfl | hu'
        · exact h0D
        · rcases mem_insert.mp hu' with rfl | hu''
          · have := v.isLt; dsimp only at huv; omega
          · exact (mem_inter.mp hu'').1
      have hvE : v ∈ r9PathE R P := by
        rcases mem_insert.mp hv with rfl | hv'
        · dsimp only at huv; omega
        · rcases mem_insert.mp hv' with rfl | hv''
          · exact hsE
          · exact (mem_inter.mp hv'').2
      exact hdisjDE u huD v hvE huv
    rcases hlt_or with h | h
    · exact hpair a b ha hb h
    · exact (hpair b a hb ha h).symm
  have hbi_sub : S.biUnion (fun i => r9ExtNbhd R P (P.x i)) ⊆ univ \ r9PathI P := by
    intro w hw; obtain ⟨i, _, hwi⟩ := mem_biUnion.mp hw
    exact mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hwi).2⟩
  have hO_card : (univ \ r9PathI P : Finset U).card = 9 - s := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (subset_univ _),
        card_univ, Fintype.card_coe, hU, r9PathI, card_image_of_injective _ P.hy,
        card_univ, Fintype.card_fin]
  have hSsum : ∑ i ∈ S, (r9ExtNbhd R P (P.x i)).card =
      (r9ExtNbhd R P (P.x ⟨0, by omega⟩)).card + (r9ExtNbhd R P (P.x ⟨s, by omega⟩)).card +
      ∑ i ∈ r9PathD R P ∩ r9PathE R P, (r9ExtNbhd R P (P.x i)).card := by
    dsimp only [S]
    rw [sum_insert (by intro h; rcases mem_insert.mp h with h1 | h2; exact h0NeS h1; exact h0NotDE h2),
        sum_insert hsNotDE]; omega
  have hbi_eq : S.biUnion (fun i => r9ExtNbhd R P (P.x i)) = univ \ r9PathI P := by
    apply eq_of_subset_of_card_le hbi_sub
    rw [card_biUnion hpw, hO_card, hSsum]
    have hcard_un : (r9PathD R P ∪ r9PathE R P).card ≤ s + 1 :=
      (card_le_univ _).trans (by rw [Fintype.card_fin])
    omega
  have hex_z : ∃ z : Fin 6, z ∉ univ.image P.x := by
    by_contra hall; push Not at hall
    have hcard : (univ.image P.x).card = 6 := by
      have hsub : (univ : Finset (Fin 6)) ⊆ univ.image P.x := fun z _ => hall z
      have hle := card_le_card hsub; rw [card_univ, Fintype.card_fin] at hle
      have hle2 : (univ.image P.x).card ≤ 6 := (card_le_univ _).trans (by rw [Fintype.card_fin])
      omega
    rw [card_image_of_injective _ P.hx, card_univ, Fintype.card_fin] at hcard; omega
  obtain ⟨z, hz⟩ := hex_z
  obtain ⟨w, hw⟩ := card_pos.mp (by have := hpos z; omega : 0 < (r9ExtNbhd R P z).card)
  have hwO : w ∈ univ \ r9PathI P := mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hw).2⟩
  rw [← hbi_eq] at hwO
  obtain ⟨i, hiS, hwi⟩ := mem_biUnion.mp hwO
  have hzw : R z w := (mem_filter.mp (mem_sdiff.mp hw).1).2
  have hiw : R (P.x i) w := (mem_filter.mp (mem_sdiff.mp hwi).1).2
  have hwI : w ∉ r9PathI P := (mem_sdiff.mp hw).2
  have hexQ : ∃ Q : R9AltPath R s, Q.x ⟨0, by omega⟩ = P.x i ∧ r9PathI Q = r9PathI P ∧
      univ.image Q.x = univ.image P.x := by
    rcases mem_insert.mp hiS with rfl | hiS'
    · exact ⟨P, rfl, rfl, rfl⟩
    · rcases mem_insert.mp hiS' with rfl | hiDE
      · refine ⟨r9RevPath P, ?_, r9RevPath_pathI P, ?_⟩
        · dsimp only [r9RevPath]; congr 1
        · ext a; simp only [mem_image, mem_univ, true_and, r9RevPath]
          exact ⟨fun ⟨r, hr⟩ => ⟨_, hr⟩, fun ⟨r, hr⟩ => ⟨⟨s - r.val, by omega⟩, by convert hr using 2 <;> exact Fin.ext (by dsimp only; omega)⟩⟩
      · have hiD := (mem_inter.mp hiDE).1
        obtain ⟨hiLt, hRi⟩ := (mem_filter.mp hiD).2
        have hRs : R (P.x ⟨s, by omega⟩) (P.y ⟨s - 1, by omega⟩) := by
          convert P.hR ⟨s - 1, by omega⟩ using 2 <;> exact Fin.ext (by dsimp only; omega)
        refine ⟨r9RotatePath P i ⟨s, by omega⟩ hiLt hRi hRs,
          r9RotatePath_x0 P i ⟨s, by omega⟩ hiLt hRi hRs,
          r9RotatePath_pathI P i ⟨s, by omega⟩ hiLt hRi hRs, ?_⟩
        ext a; simp only [mem_image, mem_univ, true_and, r9RotatePath]
        constructor
        · rintro ⟨r, rfl⟩; exact ⟨_, rfl⟩
        · rintro ⟨r, rfl⟩
          refine ⟨r9RotX s i.val s (by omega) (le_refl _) r, ?_⟩
          rw [r9RotX_invol hiLt (le_refl _)]
  obtain ⟨Q, hQ0, hQI, hQX⟩ := hexQ
  apply hmax hlt
  have hz_ne : ∀ r : Fin (s + 1), Q.x r ≠ z := fun r h => hz (hQX ▸ mem_image.mpr ⟨r, mem_univ _, h⟩)
  have hw_ne : ∀ r : Fin s, Q.y r ≠ w := fun r h => hwI (hQI ▸ mem_image.mpr ⟨r, mem_univ _, h⟩)
  refine ⟨{
    x := fun r => if hr : r.val = 0 then z else Q.x ⟨r.val - 1, by have := r.isLt; omega⟩
    y := fun r => if hr : r.val = 0 then w else Q.y ⟨r.val - 1, by have := r.isLt; omega⟩
    hx := by
      intro a b hEq; dsimp only at hEq; split_ifs at hEq with ha hb hb
      · exact Fin.ext (by omega)
      · exact (hz_ne _ hEq.symm).elim
      · exact (hz_ne _ hEq).elim
      · have := congrArg Fin.val (Q.hx hEq); dsimp only at this; exact Fin.ext (by omega)
    hy := by
      intro a b hEq; dsimp only at hEq; split_ifs at hEq with ha hb hb
      · exact Fin.ext (by omega)
      · exact (hw_ne _ hEq.symm).elim
      · exact (hw_ne _ hEq).elim
      · have := congrArg Fin.val (Q.hy hEq); dsimp only at this; exact Fin.ext (by omega)
    hL := by
      intro r; dsimp only
      by_cases hr : r.val = 0
      · rw [dite_eq_left hr, dite_eq_left hr]; exact hzw
      · rw [dite_eq_right hr, dite_eq_right hr]; exact Q.hL ⟨r.val - 1, by omega⟩
    hR := by
      intro r; dsimp only; rw [dite_eq_right (by omega : ¬ (r.val + 1 = 0))]
      by_cases hr : r.val = 0
      · rw [dite_eq_left hr]
        have h0' : (⟨r.val + 1 - 1, by omega⟩ : Fin (s + 1)) = ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [h0', hQ0]; exact hiw
      · rw [dite_eq_right hr]
        have hidx : (⟨r.val + 1 - 1, by omega⟩ : Fin (s + 1)) =
            ⟨(⟨r.val - 1, by omega⟩ : Fin s).val + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [hidx]; exact Q.hR ⟨r.val - 1, by omega⟩
  }⟩

/-- Helper for Case B2 (line 908): four rows each missing `<= 1` column of a 5-set `I` allow an
    alternating path between any two prescribed ends `u ≠ v` using all 4 rows and 3 distinct
    columns in `I.erase p`. -/
private lemma r9_four_row_path {α β : Type*} [DecidableEq α] [DecidableEq β]
    {R : α → β → Prop} {D : Finset α} {I : Finset β}
    (hD : D.card = 4) (hI : I.card = 5)
    (hmiss : ∀ d ∈ D, (I.filter fun c => ¬ R d c).card ≤ 1)
    {u v : α} (hu : u ∈ D) (hv : v ∈ D) (huv : u ≠ v)
    {p : β} (hp : p ∈ I) :
    ∃ (xs : Fin 4 → α) (ys : Fin 3 → β),
      Function.Injective xs ∧ Function.Injective ys ∧
      (∀ i, xs i ∈ D) ∧ (∀ j, ys j ∈ I.erase p) ∧
      xs 0 = u ∧ xs 3 = v ∧
      (∀ j : Fin 3, R (xs ⟨j.val, by omega⟩) (ys j) ∧ R (xs ⟨j.val + 1, by omega⟩) (ys j)) := by
  let M := (D.erase u).erase v
  have hM : M.card = 2 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨huv.symm, hv⟩), card_erase_of_mem hu, hD]
  obtain ⟨m1, m2, hm12, hMeq⟩ := card_eq_two.mp hM
  have hm1D : m1 ∈ D := erase_subset _ _ (erase_subset _ _ (hMeq ▸ mem_insert_self _ _))
  have hm2D : m2 ∈ D := erase_subset _ _ (erase_subset _ _ (hMeq ▸ mem_insert_of_mem (mem_singleton_self _)))
  have hm1u : m1 ≠ u := (mem_erase.mp (erase_subset _ _ (hMeq ▸ mem_insert_self _ _))).1
  have hm1v : m1 ≠ v := (mem_erase.mp (hMeq ▸ mem_insert_self _ _)).1
  have hm2u : m2 ≠ u := (mem_erase.mp (erase_subset _ _ (hMeq ▸ mem_insert_of_mem (mem_singleton_self _)))).1
  have hm2v : m2 ≠ v := (mem_erase.mp (hMeq ▸ mem_insert_of_mem (mem_singleton_self _))).1
  let I4 := I.erase p
  have hI4 : I4.card = 4 := by rw [card_erase_of_mem hp, hI]
  have hmiss4 : ∀ d ∈ D, (I4.filter fun c => ¬ R d c).card ≤ 1 := fun d hd =>
    (card_le_card fun c hc => mem_filter.mpr ⟨erase_subset _ _ (mem_filter.mp hc).1, (mem_filter.mp hc).2⟩).trans (hmiss d hd)
  have htry : ∀ a b : α, a ∈ D → b ∈ D → a ≠ u → a ≠ v → b ≠ u → b ≠ v → a ≠ b →
      (let L0 := I4.filter fun c => R u c ∧ R a c
       let L1 := I4.filter fun c => R a c ∧ R b c
       let L2 := I4.filter fun c => R b c ∧ R v c
       3 ≤ (L0 ∪ L1 ∪ L2).card) →
      ∃ (xs : Fin 4 → α) (ys : Fin 3 → β),
        Function.Injective xs ∧ Function.Injective ys ∧
        (∀ i, xs i ∈ D) ∧ (∀ j, ys j ∈ I4) ∧
        xs 0 = u ∧ xs 3 = v ∧
        (∀ j : Fin 3, R (xs ⟨j.val, by omega⟩) (ys j) ∧ R (xs ⟨j.val + 1, by omega⟩) (ys j)) := by
    intro a b haD hbD hau hav hbu hbv hab h3
    let xs : Fin 4 → α := r9Vec4 u a b v
    have hxs_inj : Function.Injective xs := by
      intro i j hEq; fin_cases i <;> fin_cases j <;> simp only [xs, r9Vec4] at hEq <;>
        first | rfl | exact (huv hEq).elim | exact (huv hEq.symm).elim |
          exact (hau hEq).elim | exact (hau hEq.symm).elim |
          exact (hav hEq).elim | exact (hav hEq.symm).elim |
          exact (hbu hEq).elim | exact (hbu hEq.symm).elim |
          exact (hbv hEq).elim | exact (hbv hEq.symm).elim |
          exact (hab hEq).elim | exact (hab hEq.symm).elim
    have hxsD : ∀ i, xs i ∈ D := fun i => by fin_cases i <;> simp [xs, r9Vec4, hu, haD, hbD, hv]
    let t : Fin 3 → Finset β := fun j =>
      I4.filter fun c => R (xs ⟨j.val, by omega⟩) c ∧ R (xs ⟨j.val + 1, by omega⟩) c
    have ht_ge2 : ∀ j : Fin 3, 2 ≤ (t j).card := by
      intro j
      have hbad : (I4 \ t j).card ≤ 2 := by
        have hsub : I4 \ t j ⊆ (I4.filter fun c => ¬ R (xs ⟨j.val, by omega⟩) c) ∪
            (I4.filter fun c => ¬ R (xs ⟨j.val + 1, by omega⟩) c) := by
          intro c hc; obtain ⟨hcI, hnt⟩ := mem_sdiff.mp hc
          simp only [t, mem_filter, not_and] at hnt
          by_cases h1 : R (xs ⟨j.val, by omega⟩) c
          · exact mem_union_right _ (mem_filter.mpr ⟨hcI, hnt hcI h1⟩)
          · exact mem_union_left _ (mem_filter.mpr ⟨hcI, h1⟩)
        calc (I4 \ t j).card ≤ _ := card_le_card hsub
          _ ≤ _ := card_union_le _ _
          _ ≤ 1 + 1 := Nat.add_le_add (hmiss4 _ (hxsD _)) (hmiss4 _ (hxsD _))
      have hsd := card_sdiff_add_card_eq_card (filter_subset (fun c => R (xs ⟨j.val, by omega⟩) c ∧ R (xs ⟨j.val + 1, by omega⟩) c) I4)
      change (I4 \ t j).card + (t j).card = I4.card at hsd; omega
    have hHall : ∀ s : Finset (Fin 3), s.card ≤ (s.biUnion t).card := by
      intro s
      by_cases hs0 : s.card = 0
      · omega
      · by_cases hs3 : s.card = 3
        · have hs_univ : s = univ := eq_univ_of_card s (by rw [Fintype.card_fin]; exact hs3)
          rw [hs_univ, card_univ, Fintype.card_fin]
          have hbi : (univ : Finset (Fin 3)).biUnion t = t 0 ∪ t 1 ∪ t 2 := by
            ext c; simp only [mem_biUnion, mem_univ, true_and, mem_union]
            exact ⟨fun ⟨k, hk⟩ => by fin_cases k; exact Or.inl (Or.inl hk); exact Or.inl (Or.inr hk); exact Or.inr hk,
              fun h => by rcases h with (h | h) | h; exact ⟨0, h⟩; exact ⟨1, h⟩; exact ⟨2, h⟩⟩
          rw [hbi]; exact h3
        · obtain ⟨j0, hj0⟩ := card_pos.mp (by omega : 0 < s.card)
          have hle : (t j0).card ≤ (s.biUnion t).card := card_le_card (subset_biUnion_of_mem t hj0)
          have := ht_ge2 j0
          have hs_le2 : s.card ≤ 2 := by have := card_le_univ s; rw [Fintype.card_fin] at this; omega
          omega
    obtain ⟨ys, hys_inj, hys_mem⟩ := hall_sdr t hHall
    exact ⟨xs, ys, hxs_inj, hys_inj, hxsD, fun j => (mem_filter.mp (hys_mem j)).1, rfl, rfl,
      fun j => (mem_filter.mp (hys_mem j)).2⟩
  let L0 := I4.filter fun c => R u c ∧ R m1 c
  let L1 := I4.filter fun c => R m1 c ∧ R m2 c
  let L2 := I4.filter fun c => R m2 c ∧ R v c
  by_cases h12 : 3 ≤ (L0 ∪ L1 ∪ L2).card
  · exact htry m1 m2 hm1D hm2D hm1u hm1v hm2u hm2v hm12 h12
  · refine htry m2 m1 hm2D hm1D hm2u hm2v hm1u hm1v hm12.symm ?_
    let Bad := I4 \ (L0 ∪ L1 ∪ L2)
    have hBad_ge : 2 ≤ Bad.card := by
      have hsub : L0 ∪ L1 ∪ L2 ⊆ I4 :=
        union_subset (union_subset (filter_subset _ _) (filter_subset _ _)) (filter_subset _ _)
      have hsd := card_sdiff_add_card_eq_card hsub; change Bad.card + _ = _ at hsd; omega
    obtain ⟨c1, hc1, c2, hc2, hc12⟩ := one_lt_card.mp (by omega : 1 < Bad.card)
    have hc1I : c1 ∈ I4 := (mem_sdiff.mp hc1).1
    have hc2I : c2 ∈ I4 := (mem_sdiff.mp hc2).1
    have hc1_not : c1 ∉ L0 ∧ c1 ∉ L1 ∧ c1 ∉ L2 := by
      have h := (mem_sdiff.mp hc1).2; simp only [mem_union, not_or] at h; exact ⟨h.1.1, h.1.2, h.2⟩
    have hc2_not : c2 ∉ L0 ∧ c2 ∉ L1 ∧ c2 ∉ L2 := by
      have h := (mem_sdiff.mp hc2).2; simp only [mem_union, not_or] at h; exact ⟨h.1.1, h.1.2, h.2⟩
    have hno_both : ∀ d ∈ D, R d c1 ∨ R d c2 := by
      intro d hd; by_contra h; push Not at h
      have hsub : ({c1, c2} : Finset β) ⊆ I4.filter (fun c => ¬ R d c) := by
        intro c hc; simp only [mem_insert, mem_singleton] at hc
        rcases hc with rfl | rfl
        · exact mem_filter.mpr ⟨hc1I, h.1⟩
        · exact mem_filter.mpr ⟨hc2I, h.2⟩
      have hle := card_le_card hsub; rw [card_pair hc12] at hle; have := hmiss4 d hd; omega
    have hsame : (R u c2 ∧ R m2 c2) ∨ (R u c1 ∧ R m2 c1) := by
      rcases hno_both m1 hm1D with hm1c1 | hm1c2
      · have hnu1 : ¬ R u c1 := fun h => hc1_not.1 (mem_filter.mpr ⟨hc1I, h, hm1c1⟩)
        have hnm21 : ¬ R m2 c1 := fun h => hc1_not.2.1 (mem_filter.mpr ⟨hc1I, hm1c1, h⟩)
        exact Or.inl ⟨(hno_both u hu).resolve_left hnu1, (hno_both m2 hm2D).resolve_left hnm21⟩
      · have hnu2 : ¬ R u c2 := fun h => hc2_not.1 (mem_filter.mpr ⟨hc2I, h, hm1c2⟩)
        have hnm22 : ¬ R m2 c2 := fun h => hc2_not.2.1 (mem_filter.mpr ⟨hc2I, hm1c2, h⟩)
        exact Or.inr ⟨(hno_both u hu).resolve_right hnu2, (hno_both m2 hm2D).resolve_right hnm22⟩
    have hL1_ge2 : 2 ≤ L1.card := by
      have hsub : I4 \ L1 ⊆ (I4.filter fun c => ¬ R m1 c) ∪ (I4.filter fun c => ¬ R m2 c) := by
        intro c hc; obtain ⟨hcI, hnl⟩ := mem_sdiff.mp hc
        simp only [L1, mem_filter, not_and] at hnl
        by_cases h1 : R m1 c
        · exact mem_union_right _ (mem_filter.mpr ⟨hcI, hnl hcI h1⟩)
        · exact mem_union_left _ (mem_filter.mpr ⟨hcI, h1⟩)
      have hle := (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add (hmiss4 m1 hm1D) (hmiss4 m2 hm2D)))
      have hsd := card_sdiff_add_card_eq_card (filter_subset (fun c => R m1 c ∧ R m2 c) I4)
      change (I4 \ L1).card + L1.card = I4.card at hsd; omega
    have hL1_sub : L1 ⊆ (I4.filter fun c => R m2 c ∧ R m1 c) := fun c hc =>
      mem_filter.mpr ⟨(mem_filter.mp hc).1, (mem_filter.mp hc).2.2, (mem_filter.mp hc).2.1⟩
    rcases hsame with ⟨hu2, hm22⟩ | ⟨hu1, hm21⟩
    · have hsub : insert c2 L1 ⊆ (I4.filter fun c => R u c ∧ R m2 c) ∪
          (I4.filter fun c => R m2 c ∧ R m1 c) ∪ (I4.filter fun c => R m1 c ∧ R v c) := by
        intro c hc; rcases mem_insert.mp hc with rfl | hcL1
        · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hc2I, hu2, hm22⟩))
        · exact mem_union_left _ (mem_union_right _ (hL1_sub hcL1))
      have hle := card_le_card hsub; rw [card_insert_of_notMem hc2_not.2.1] at hle; omega
    · have hsub : insert c1 L1 ⊆ (I4.filter fun c => R u c ∧ R m2 c) ∪
          (I4.filter fun c => R m2 c ∧ R m1 c) ∪ (I4.filter fun c => R m1 c ∧ R v c) := by
        intro c hc; rcases mem_insert.mp hc with rfl | hcL1
        · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hc1I, hu1, hm21⟩))
        · exact mem_union_left _ (mem_union_right _ (hL1_sub hcL1))
      have hle := card_le_card hsub; rw [card_insert_of_notMem hc1_not.2.1] at hle; omega

/-- Helper for Case A (`b = 1`) and Case B2c: given 6 rows `Fin 6` and 6 columns `insert wstar I`
    (`|I| = 5`, `wstar ∉ I`), close a `C_12` in the closure `H'` when all rows except possibly `rX`
    see every `c ∈ I` with `deg_I >= 3`, and at most one `y0 ∈ I` has `deg_I = 2`. -/
private lemma r9_caseA_closure_c12 {U : Finset W}
    {R : Fin 6 → U → Prop} (P : R9AltPath R 5) (hno : ¬ HasBipCycle R 6)
    {I : Finset U} (hI_card : I.card = 5)
    {wstar : U} (hwstarI : wstar ∉ I)
    {rX rD : Fin 6} (hrX_ne0 : rX ≠ 0) (hrD_ne0 : rD ≠ 0) (hrD_neX : rD ≠ rX)
    (hP0_allI : ∀ c ∈ I, R (P.x 0) c)
    (hRXw : R (P.x rX) wstar) (hRDw : R (P.x rD) wstar)
    (hX_degI : 2 ≤ (I.filter (R (P.x rX))).card)
    (hdeg_nonX : ∀ r : Fin 6, r ≠ rX → 4 ≤ (I.filter (R (P.x r))).card)
    (hI_deg2 : ∀ c ∈ I, 2 ≤ (univ.filter fun r : Fin 6 => R (P.x r) c).card)
    (hlow_le1 : (I.filter fun c => (univ.filter fun r : Fin 6 => R (P.x r) c).card = 2).card ≤ 1) :
    False := by
  let S6 : Finset U := insert wstar I
  have hS6_card : Fintype.card S6 = 6 := by rw [Fintype.card_coe, card_insert_of_notMem hwstarI, hI_card]
  have hnoS6 : ¬ HasBipCycle (fun (r : Fin 6) (c : S6) => R (P.x r) c.1) 6 := fun h =>
    hno (h.map P.x Subtype.val P.hx Subtype.val_injective fun _ _ hr => hr)
  obtain ⟨H', hHsub, hnoH', hcl⟩ := exists_maximal_bip_no_cycle (by decide : 2 ≤ 6) (Fintype.card_fin 6) hS6_card
    (fun (r : Fin 6) (c : S6) => R (P.x r) c.1) hnoS6
  have hfill_ge3 : ∀ r : Fin 6, r ≠ rX → ∀ c : S6, c.1 ∈ I →
      3 ≤ (univ.filter fun r' : Fin 6 => R (P.x r') c.1).card → H' r c := by
    intro r hr c _ hc3; by_contra hnot
    have h1 : 4 ≤ (univ.filter (H' r)).card := by
      have hle : (I.filter (R (P.x r))).card ≤ (univ.filter (H' r)).card :=
        card_le_card_of_injOn (fun u => if hu : u ∈ I then ⟨u, mem_insert_of_mem hu⟩ else ⟨wstar, mem_insert_self _ _⟩)
          (fun u hu => by dsimp only; rw [dite_eq_left (mem_filter.mp hu).1]; exact mem_filter.mpr ⟨mem_univ _, hHsub r _ (mem_filter.mp hu).2⟩)
          (fun u1 hu1 u2 hu2 h => by dsimp only at h; rw [dite_eq_left (mem_filter.mp hu1).1, dite_eq_left (mem_filter.mp hu2).1] at h; exact congrArg Subtype.val h)
      exact (hdeg_nonX r hr).trans hle
    have h2 : 3 ≤ (univ.filter fun r' => H' r' c).card :=
      hc3.trans (card_le_card fun r' hr' => mem_filter.mpr ⟨mem_univ _, hHsub r' c (mem_filter.mp hr').2⟩)
    have h3 := hcl r c hnot; omega
  let wS : S6 := ⟨wstar, mem_insert_self _ _⟩
  apply hnoH'
  by_cases hex_low : ∃ y0 ∈ I, (univ.filter fun r : Fin 6 => R (P.x r) y0).card = 2
  · obtain ⟨y0, hy0I, hy0_deg⟩ := hex_low
    have hge3_ne : ∀ c ∈ I, c ≠ y0 → 3 ≤ (univ.filter fun r : Fin 6 => R (P.x r) c).card := by
      intro c hcI hne; have h2 := hI_deg2 c hcI; by_contra hlt
      have hsub : ({c, y0} : Finset U) ⊆ I.filter fun u => (univ.filter fun r : Fin 6 => R (P.x r) u).card = 2 := by
        intro u hu; simp only [mem_insert, mem_singleton] at hu
        rcases hu with rfl | rfl
        · exact mem_filter.mpr ⟨hcI, by omega⟩
        · exact mem_filter.mpr ⟨hy0I, hy0_deg⟩
      have := card_le_card hsub; rw [card_pair hne] at this; omega
    have h0_in : (0 : Fin 6) ∈ univ.filter fun r : Fin 6 => R (P.x r) y0 :=
      mem_filter.mpr ⟨mem_univ _, hP0_allI y0 hy0I⟩
    have hother_card : ((univ.filter fun r : Fin 6 => R (P.x r) y0).erase 0).card = 1 := by
      rw [card_erase_of_mem h0_in, hy0_deg]
    obtain ⟨rZ, hrZ_eq⟩ := card_eq_one.mp hother_card
    have hrZ_mem : rZ ∈ (univ.filter fun r : Fin 6 => R (P.x r) y0).erase 0 := hrZ_eq ▸ mem_singleton_self _
    have hrZ_ne0 : rZ ≠ 0 := (mem_erase.mp hrZ_mem).1
    have hRZy0 : R (P.x rZ) y0 := (mem_filter.mp (mem_erase.mp hrZ_mem).2).2
    let y0S : S6 := ⟨y0, mem_insert_of_mem hy0I⟩
    by_cases hZX : rZ = rX
    · subst hZX
      let R3 : Finset (Fin 6) := ((univ.erase rD).erase rZ).erase 0
      have hR3 : R3.card = 3 := by
        rw [card_erase_of_mem (mem_erase.mpr ⟨hrX_ne0.symm, mem_erase.mpr ⟨hrD_ne0.symm, mem_univ _⟩⟩),
            card_erase_of_mem (mem_erase.mpr ⟨hrD_neX.symm, mem_univ _⟩),
            card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
      let eR : Fin 3 ≃ R3 := (R3.equivFinOfCardEq hR3).symm
      let I4 : Finset U := I.erase y0
      have hI4 : I4.card = 4 := by rw [card_erase_of_mem hy0I, hI_card]
      let eI : Fin 4 ≃ I4 := (I4.equivFinOfCardEq hI4).symm
      have hmemR : ∀ j : Fin 3, (eR j).1 ≠ 0 ∧ (eR j).1 ≠ rZ ∧ (eR j).1 ≠ rD := fun j =>
        ⟨(mem_erase.mp (eR j).2).1, (mem_erase.mp (erase_subset _ _ (eR j).2)).1,
         (mem_erase.mp (erase_subset _ _ (erase_subset _ _ (eR j).2))).1⟩
      have hneR : ∀ i j : Fin 3, i ≠ j → (eR i).1 ≠ (eR j).1 := fun i j hij h => hij (eR.injective (Subtype.ext h))
      let cI : Fin 4 → S6 := fun j => ⟨(eI j).1, mem_insert_of_mem (erase_subset _ _ (eI j).2)⟩
      have hneI : ∀ i j : Fin 4, i ≠ j → cI i ≠ cI j := fun i j hij h => hij (eI.injective (Subtype.ext (congrArg (Subtype.val : S6 → U) h)))
      have hcI_ne_w : ∀ j : Fin 4, wS ≠ cI j := fun j h => by
        have hv : wstar = (eI j).1 := congrArg (Subtype.val : S6 → U) h
        exact hwstarI (hv ▸ erase_subset _ _ (eI j).2)
      have hcI_ne_y0 : ∀ j : Fin 4, y0S ≠ cI j := fun j h => (mem_erase.mp (eI j).2).1 (congrArg (Subtype.val : S6 → U) h).symm
      have hwy0' : wS ≠ y0S := fun h => by
        have hv : wstar = y0 := congrArg (Subtype.val : S6 → U) h
        exact hwstarI (hv ▸ hy0I)
      have hfill4 : ∀ r : Fin 6, r ≠ rZ → ∀ j : Fin 4, H' r (cI j) := fun r hr j =>
        hfill_ge3 r hr (cI j) (erase_subset _ _ (eI j).2) (hge3_ne _ (erase_subset _ _ (eI j).2) (mem_erase.mp (eI j).2).1)
      refine r9_six_cycle_from_vec rD rZ 0 (eR 0).1 (eR 1).1 (eR 2).1 wS y0S (cI 0) (cI 1) (cI 2) (cI 3)
        (r9_inj6 _ _ _ _ _ _ hrD_neX hrD_ne0 (hmemR 0).2.2.symm (hmemR 1).2.2.symm (hmemR 2).2.2.symm
          hrX_ne0 (hmemR 0).2.1.symm (hmemR 1).2.1.symm (hmemR 2).2.1.symm
          (hmemR 0).1.symm (hmemR 1).1.symm (hmemR 2).1.symm
          (hneR 0 1 (by decide)) (hneR 0 2 (by decide)) (hneR 1 2 (by decide)))
        (r9_inj6 _ _ _ _ _ _ hwy0'
          (hcI_ne_w 0) (hcI_ne_w 1) (hcI_ne_w 2) (hcI_ne_w 3)
          (hcI_ne_y0 0) (hcI_ne_y0 1) (hcI_ne_y0 2) (hcI_ne_y0 3)
          (hneI 0 1 (by decide)) (hneI 0 2 (by decide)) (hneI 0 3 (by decide))
          (hneI 1 2 (by decide)) (hneI 1 3 (by decide)) (hneI 2 3 (by decide)))
        ⟨hHsub _ _ hRDw, hHsub _ _ hRXw⟩
        ⟨hHsub _ _ hRZy0, hHsub _ _ (hP0_allI y0 hy0I)⟩
        ⟨hfill4 0 hrX_ne0.symm 0, hfill4 _ (hmemR 0).2.1 0⟩
        ⟨hfill4 _ (hmemR 0).2.1 1, hfill4 _ (hmemR 1).2.1 1⟩
        ⟨hfill4 _ (hmemR 1).2.1 2, hfill4 _ (hmemR 2).2.1 2⟩
        ⟨hfill4 _ (hmemR 2).2.1 3, hfill4 rD hrD_neX 3⟩
    · have hy1_pos : 0 < ((I.filter (R (P.x rX))).erase y0).card := by
        by_cases hmem : y0 ∈ I.filter (R (P.x rX))
        · rw [card_erase_of_mem hmem]; omega
        · rw [erase_eq_of_notMem hmem]; omega
      obtain ⟨y1, hy1_mem⟩ := card_pos.mp hy1_pos
      have hy1_ne0 : y1 ≠ y0 := (mem_erase.mp hy1_mem).1
      have hy1I : y1 ∈ I := (mem_filter.mp (mem_erase.mp hy1_mem).2).1
      have hRXy1 : R (P.x rX) y1 := (mem_filter.mp (mem_erase.mp hy1_mem).2).2
      let y1S : S6 := ⟨y1, mem_insert_of_mem hy1I⟩
      let I3 : Finset U := (I.erase y0).erase y1
      have hI3 : I3.card = 3 := by
        rw [card_erase_of_mem (mem_erase.mpr ⟨hy1_ne0, hy1I⟩), card_erase_of_mem hy0I, hI_card]
      let eI : Fin 3 ≃ I3 := (I3.equivFinOfCardEq hI3).symm
      have hmemI3 : ∀ j : Fin 3, (eI j).1 ∈ I ∧ (eI j).1 ≠ y0 ∧ (eI j).1 ≠ y1 := fun j =>
        ⟨erase_subset _ _ (erase_subset _ _ (eI j).2),
         (mem_erase.mp (erase_subset _ _ (eI j).2)).1, (mem_erase.mp (eI j).2).1⟩
      let cI : Fin 3 → S6 := fun j => ⟨(eI j).1, mem_insert_of_mem (hmemI3 j).1⟩
      have hneI : ∀ i j : Fin 3, i ≠ j → cI i ≠ cI j := fun i j hij h => hij (eI.injective (Subtype.ext (congrArg (Subtype.val : S6 → U) h)))
      have hcI_ne_w : ∀ j : Fin 3, wS ≠ cI j := fun j h => by
        have hv : wstar = (eI j).1 := congrArg (Subtype.val : S6 → U) h
        exact hwstarI (hv ▸ (hmemI3 j).1)
      have hcI_ne_y0 : ∀ j : Fin 3, y0S ≠ cI j := fun j h => (hmemI3 j).2.1 (congrArg (Subtype.val : S6 → U) h).symm
      have hcI_ne_y1 : ∀ j : Fin 3, y1S ≠ cI j := fun j h => (hmemI3 j).2.2 (congrArg (Subtype.val : S6 → U) h).symm
      have hwy0 : wS ≠ y0S := fun h => by have hv : wstar = y0 := congrArg (Subtype.val : S6 → U) h; exact hwstarI (hv ▸ hy0I)
      have hwy1 : wS ≠ y1S := fun h => by have hv : wstar = y1 := congrArg (Subtype.val : S6 → U) h; exact hwstarI (hv ▸ hy1I)
      have hy01 : y0S ≠ y1S := fun h => hy1_ne0 (congrArg (Subtype.val : S6 → U) h).symm
      have hfill3 : ∀ r : Fin 6, r ≠ rX → ∀ j : Fin 3, H' r (cI j) := fun r hr j =>
        hfill_ge3 r hr (cI j) (hmemI3 j).1 (hge3_ne _ (hmemI3 j).1 (hmemI3 j).2.1)
      have hfill_y1 : ∀ r : Fin 6, r ≠ rX → H' r y1S := fun r hr =>
        hfill_ge3 r hr y1S hy1I (hge3_ne y1 hy1I hy1_ne0)
      by_cases hZD : rZ = rD
      · subst hZD
        let R3 : Finset (Fin 6) := ((univ.erase 0).erase rZ).erase rX
        have hR3 : R3.card = 3 := by
          rw [card_erase_of_mem (mem_erase.mpr ⟨hrD_neX.symm, mem_erase.mpr ⟨hrX_ne0, mem_univ _⟩⟩),
              card_erase_of_mem (mem_erase.mpr ⟨hrD_ne0, mem_univ _⟩),
              card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
        let eR : Fin 3 ≃ R3 := (R3.equivFinOfCardEq hR3).symm
        have hmemR : ∀ j : Fin 3, (eR j).1 ≠ rX ∧ (eR j).1 ≠ rZ ∧ (eR j).1 ≠ 0 := fun j =>
          ⟨(mem_erase.mp (eR j).2).1, (mem_erase.mp (erase_subset _ _ (eR j).2)).1,
           (mem_erase.mp (erase_subset _ _ (erase_subset _ _ (eR j).2))).1⟩
        have hneR : ∀ i j : Fin 3, i ≠ j → (eR i).1 ≠ (eR j).1 := fun i j hij h => hij (eR.injective (Subtype.ext h))
        refine r9_six_cycle_from_vec 0 rZ rX (eR 0).1 (eR 1).1 (eR 2).1 y0S wS y1S (cI 0) (cI 1) (cI 2)
          (r9_inj6 _ _ _ _ _ _ hrD_ne0.symm hrX_ne0.symm (hmemR 0).2.2.symm (hmemR 1).2.2.symm (hmemR 2).2.2.symm
            hrD_neX (hmemR 0).2.1.symm (hmemR 1).2.1.symm (hmemR 2).2.1.symm
            (hmemR 0).1.symm (hmemR 1).1.symm (hmemR 2).1.symm
            (hneR 0 1 (by decide)) (hneR 0 2 (by decide)) (hneR 1 2 (by decide)))
          (r9_inj6 _ _ _ _ _ _ hwy0.symm hy01 (hcI_ne_y0 0) (hcI_ne_y0 1) (hcI_ne_y0 2)
            hwy1 (hcI_ne_w 0) (hcI_ne_w 1) (hcI_ne_w 2)
            (hcI_ne_y1 0) (hcI_ne_y1 1) (hcI_ne_y1 2)
            (hneI 0 1 (by decide)) (hneI 0 2 (by decide)) (hneI 1 2 (by decide)))
          ⟨hHsub _ _ (hP0_allI y0 hy0I), hHsub _ _ hRZy0⟩
          ⟨hHsub _ _ hRDw, hHsub _ _ hRXw⟩
          ⟨hHsub _ _ hRXy1, hfill_y1 _ (hmemR 0).1⟩
          ⟨hfill3 _ (hmemR 0).1 0, hfill3 _ (hmemR 1).1 0⟩
          ⟨hfill3 _ (hmemR 1).1 1, hfill3 _ (hmemR 2).1 1⟩
          ⟨hfill3 _ (hmemR 2).1 2, hfill3 0 hrX_ne0.symm 2⟩
      · let R2 : Finset (Fin 6) := (((univ.erase 0).erase rZ).erase rD).erase rX
        have hR2 : R2.card = 2 := by
          rw [card_erase_of_mem (mem_erase.mpr ⟨hrD_neX.symm, mem_erase.mpr ⟨Ne.symm hZX, mem_erase.mpr ⟨hrX_ne0, mem_univ _⟩⟩⟩),
              card_erase_of_mem (mem_erase.mpr ⟨Ne.symm hZD, mem_erase.mpr ⟨hrD_ne0, mem_univ _⟩⟩),
              card_erase_of_mem (mem_erase.mpr ⟨hrZ_ne0, mem_univ _⟩),
              card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
        let eR : Fin 2 ≃ R2 := (R2.equivFinOfCardEq hR2).symm
        have hmemR : ∀ j : Fin 2, (eR j).1 ≠ rX ∧ (eR j).1 ≠ rD ∧ (eR j).1 ≠ rZ ∧ (eR j).1 ≠ 0 := fun j =>
          ⟨(mem_erase.mp (eR j).2).1, (mem_erase.mp (erase_subset _ _ (eR j).2)).1,
           (mem_erase.mp (erase_subset _ _ (erase_subset _ _ (eR j).2))).1,
           (mem_erase.mp (erase_subset _ _ (erase_subset _ _ (erase_subset _ _ (eR j).2)))).1⟩
        have hneR01 : (eR 0).1 ≠ (eR 1).1 := fun h => by have := eR.injective (Subtype.ext h); simp at this
        refine r9_six_cycle_from_vec rD rX (eR 0).1 (eR 1).1 0 rZ wS y1S (cI 0) (cI 1) y0S (cI 2)
          (r9_inj6 _ _ _ _ _ _ hrD_neX (hmemR 0).2.1.symm (hmemR 1).2.1.symm hrD_ne0 (Ne.symm hZD)
            (hmemR 0).1.symm (hmemR 1).1.symm hrX_ne0 (Ne.symm hZX)
            hneR01 (hmemR 0).2.2.2 (hmemR 0).2.2.1
            (hmemR 1).2.2.2 (hmemR 1).2.2.1 hrZ_ne0.symm)
          (r9_inj6 _ _ _ _ _ _ hwy1 (hcI_ne_w 0) (hcI_ne_w 1) hwy0 (hcI_ne_w 2)
            (hcI_ne_y1 0) (hcI_ne_y1 1) hy01.symm (hcI_ne_y1 2)
            (hneI 0 1 (by decide)) (hcI_ne_y0 0).symm (hneI 0 2 (by decide))
            (hcI_ne_y0 1).symm (hneI 1 2 (by decide)) (hcI_ne_y0 2))
          ⟨hHsub _ _ hRDw, hHsub _ _ hRXw⟩
          ⟨hHsub _ _ hRXy1, hfill_y1 _ (hmemR 0).1⟩
          ⟨hfill3 _ (hmemR 0).1 0, hfill3 _ (hmemR 1).1 0⟩
          ⟨hfill3 _ (hmemR 1).1 1, hfill3 0 hrX_ne0.symm 1⟩
          ⟨hHsub _ _ (hP0_allI y0 hy0I), hHsub _ _ hRZy0⟩
          ⟨hfill3 rZ hZX 2, hfill3 rD hrD_neX 2⟩
  · push Not at hex_low
    have hall_ge3 : ∀ c ∈ I, 3 ≤ (univ.filter fun r : Fin 6 => R (P.x r) c).card := fun c hc => by
      have h2 := hI_deg2 c hc; have hne := hex_low c hc; omega
    obtain ⟨y1, hy1_mem⟩ := card_pos.mp (by omega : 0 < (I.filter (R (P.x rX))).card)
    have hy1I : y1 ∈ I := (mem_filter.mp hy1_mem).1
    have hRXy1 : R (P.x rX) y1 := (mem_filter.mp hy1_mem).2
    let R4 : Finset (Fin 6) := (univ.erase rD).erase rX
    have hR4 : R4.card = 4 := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hrD_neX.symm, mem_univ _⟩), card_erase_of_mem (mem_univ _),
          card_univ, Fintype.card_fin]
    let eR : Fin 4 ≃ R4 := (R4.equivFinOfCardEq hR4).symm
    let I4 : Finset U := I.erase y1
    have hI4 : I4.card = 4 := by rw [card_erase_of_mem hy1I, hI_card]
    let eI : Fin 4 ≃ I4 := (I4.equivFinOfCardEq hI4).symm
    let y1S : S6 := ⟨y1, mem_insert_of_mem hy1I⟩
    let cI : Fin 4 → S6 := fun j => ⟨(eI j).1, mem_insert_of_mem (erase_subset _ _ (eI j).2)⟩
    have hmemR : ∀ j : Fin 4, (eR j).1 ≠ rX ∧ (eR j).1 ≠ rD := fun j =>
      ⟨(mem_erase.mp (eR j).2).1, (mem_erase.mp (erase_subset _ _ (eR j).2)).1⟩
    have hneR : ∀ i j : Fin 4, i ≠ j → (eR i).1 ≠ (eR j).1 := fun i j hij h => hij (eR.injective (Subtype.ext h))
    have hneI : ∀ i j : Fin 4, i ≠ j → cI i ≠ cI j := fun i j hij h => hij (eI.injective (Subtype.ext (congrArg (Subtype.val : S6 → U) h)))
    have hcI_ne_w : ∀ j : Fin 4, wS ≠ cI j := fun j h => by
      have hv : wstar = (eI j).1 := congrArg (Subtype.val : S6 → U) h
      exact hwstarI (hv ▸ erase_subset _ _ (eI j).2)
    have hcI_ne_y1 : ∀ j : Fin 4, y1S ≠ cI j := fun j h => (mem_erase.mp (eI j).2).1 (congrArg (Subtype.val : S6 → U) h).symm
    have hwy1' : wS ≠ y1S := fun h => by
      have hv : wstar = y1 := congrArg (Subtype.val : S6 → U) h
      exact hwstarI (hv ▸ hy1I)
    have hfill4 : ∀ r : Fin 6, r ≠ rX → ∀ j : Fin 4, H' r (cI j) := fun r hr j =>
      hfill_ge3 r hr (cI j) (erase_subset _ _ (eI j).2) (hall_ge3 _ (erase_subset _ _ (eI j).2))
    refine r9_six_cycle_from_vec rD rX (eR 0).1 (eR 1).1 (eR 2).1 (eR 3).1 wS y1S (cI 0) (cI 1) (cI 2) (cI 3)
      (r9_inj6 _ _ _ _ _ _ hrD_neX (hmemR 0).2.symm (hmemR 1).2.symm (hmemR 2).2.symm (hmemR 3).2.symm
        (hmemR 0).1.symm (hmemR 1).1.symm (hmemR 2).1.symm (hmemR 3).1.symm
        (hneR 0 1 (by decide)) (hneR 0 2 (by decide)) (hneR 0 3 (by decide))
        (hneR 1 2 (by decide)) (hneR 1 3 (by decide)) (hneR 2 3 (by decide)))
      (r9_inj6 _ _ _ _ _ _ hwy1'
        (hcI_ne_w 0) (hcI_ne_w 1) (hcI_ne_w 2) (hcI_ne_w 3)
        (hcI_ne_y1 0) (hcI_ne_y1 1) (hcI_ne_y1 2) (hcI_ne_y1 3)
        (hneI 0 1 (by decide)) (hneI 0 2 (by decide)) (hneI 0 3 (by decide))
        (hneI 1 2 (by decide)) (hneI 1 3 (by decide)) (hneI 2 3 (by decide)))
      ⟨hHsub _ _ hRDw, hHsub _ _ hRXw⟩
      ⟨hHsub _ _ hRXy1, hfill_ge3 _ (hmemR 0).1 y1S hy1I (hall_ge3 y1 hy1I)⟩
      ⟨hfill4 _ (hmemR 0).1 0, hfill4 _ (hmemR 1).1 0⟩
      ⟨hfill4 _ (hmemR 1).1 1, hfill4 _ (hmemR 2).1 1⟩
      ⟨hfill4 _ (hmemR 2).1 2, hfill4 _ (hmemR 3).1 2⟩
      ⟨hfill4 _ (hmemR 3).1 3, hfill4 rD hrD_neX 3⟩

/-- Case A of `transpose_lemma_9_points` (lines 900-902): some row has exterior degree 0. -/
private lemma r9_case_zero_ext {U : Finset W} (hU : U.card = 9)
    {R : Fin 6 → U → Prop} (hdeg : ∀ i : Fin 6, (univ.filter (R i)).card = 5)
    (hno : ¬ HasBipCycle R 6)
    (hrepU : 6 ≤ (univ.filter fun u : U => 2 ≤ (univ.filter fun i : Fin 6 => R i u).card).card)
    (P0 : R9AltPath R 5) (hzero : ∃ a : Fin 6, ((univ.filter (R a)) \ r9PathI P0).card = 0) :
    False := by
  let I : Finset U := r9PathI P0
  let O : Finset U := univ \ I
  have hI_card : I.card = 5 := by dsimp only [I, r9PathI]; rw [card_image_of_injective _ P0.hy, card_univ, Fintype.card_fin]
  have hO_card : O.card = 4 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (subset_univ _), card_univ, Fintype.card_coe, hU, hI_card]
  have hx_bij : ∀ P : R9AltPath R 5, Function.Bijective P.x := fun P =>
    (Fintype.bijective_iff_injective_and_card P.x).mpr ⟨P.hx, by simp⟩
  have hExt_eq : ∀ Q : R9AltPath R 5, r9PathI Q = I → ∀ a : Fin 6, r9ExtNbhd R Q a = (univ.filter (R a)) \ I :=
    fun Q hQI a => by simp only [r9ExtNbhd, hQI]
  have hex_Pz : ∃ Pz : R9AltPath R 5, r9PathI Pz = I ∧ (r9ExtNbhd R Pz (Pz.x 0)).card = 0 := by
    obtain ⟨a0, ha0⟩ := hzero
    obtain ⟨r0, hr0⟩ := (hx_bij P0).2 a0
    have hr0_ext : (r9ExtNbhd R P0 (P0.x r0)).card = 0 := by rwa [hr0, hExt_eq P0 rfl]
    by_cases hrD : r0 ∈ r9PathD R P0
    · obtain ⟨hrLt, hRr⟩ := (mem_filter.mp hrD).2
      let Q := r9RotatePath P0 r0 5 hrLt hRr (P0.hR 4)
      have hQI : r9PathI Q = I := r9RotatePath_pathI P0 r0 5 hrLt hRr (P0.hR 4)
      refine ⟨Q, hQI, ?_⟩
      rw [r9RotatePath5_x0, hExt_eq Q hQI, ← hExt_eq P0 rfl]; exact hr0_ext
    · by_cases hrE : r0 ∈ r9PathE R P0
      · obtain ⟨hrGt, hRr⟩ := (mem_filter.mp hrE).2
        let Q := r9RevPath (r9RotatePath P0 0 r0 hrGt (P0.hL 0) hRr)
        have hQI : r9PathI Q = I := by rw [r9RevPath_pathI, r9RotatePath_pathI]
        refine ⟨Q, hQI, ?_⟩
        have hQ0 : Q.x 0 = P0.x r0 := by
          dsimp only [Q, r9RevPath]
          change (r9RotatePath P0 0 r0 hrGt (P0.hL 0) hRr).x 5 = P0.x r0
          exact r9RotatePath5_x5 P0 0 r0 hrGt (P0.hL 0) hRr
        rw [hQ0, hExt_eq Q hQI, ← hExt_eq P0 rfl]; exact hr0_ext
      · obtain ⟨_, _, _, hsum_le, hDE_eq⟩ := r9_path_disj_and_bounds5 hU hdeg hno P0
        have hun_le5 : (r9PathD R P0 ∪ r9PathE R P0).card ≤ 5 := by
          have hss : r9PathD R P0 ∪ r9PathE R P0 ⊆ univ.erase r0 := fun r hr =>
            mem_erase.mpr ⟨fun hEq => by subst hEq; rcases mem_union.mp hr with h1 | h2 <;> [exact hrD h1; exact hrE h2], mem_univ _⟩
          calc (r9PathD R P0 ∪ r9PathE R P0).card ≤ (univ.erase r0).card := card_le_card hss
            _ = 5 := by rw [card_erase_of_mem (mem_univ r0), card_univ, Fintype.card_fin]
        have hlt_sum : ∑ i ∈ r9PathD R P0 ∩ r9PathE R P0, (r9ExtNbhd R P0 (P0.x i)).card <
            (r9PathD R P0 ∩ r9PathE R P0).card := by omega
        have hex_i : ∃ i ∈ r9PathD R P0 ∩ r9PathE R P0, (r9ExtNbhd R P0 (P0.x i)).card = 0 := by
          by_contra hall; push Not at hall
          have hge : (r9PathD R P0 ∩ r9PathE R P0).card ≤
              ∑ i ∈ r9PathD R P0 ∩ r9PathE R P0, (r9ExtNbhd R P0 (P0.x i)).card := by
            calc _ = ∑ _i ∈ r9PathD R P0 ∩ r9PathE R P0, 1 := by simp
              _ ≤ _ := sum_le_sum fun i hi => by have := hall i hi; omega
          omega
        obtain ⟨i, hiDE, hi0⟩ := hex_i
        obtain ⟨hiLt, hRi⟩ := (mem_filter.mp (mem_inter.mp hiDE).1).2
        let Q := r9RotatePath P0 i 5 hiLt hRi (P0.hR 4)
        have hQI : r9PathI Q = I := r9RotatePath_pathI P0 i 5 hiLt hRi (P0.hR 4)
        refine ⟨Q, hQI, ?_⟩
        rw [r9RotatePath5_x0, hExt_eq Q hQI, ← hExt_eq P0 rfl]; exact hi0
  let Sb := (Finset.range 5).filter fun b =>
    ∃ P : R9AltPath R 5, r9PathI P = I ∧ (r9ExtNbhd R P (P.x 0)).card = 0 ∧ (r9ExtNbhd R P (P.x 5)).card = b
  have hSb_ne : Sb.Nonempty := by
    obtain ⟨Pz, hPzI, hPz0⟩ := hex_Pz
    have hb_le4 : (r9ExtNbhd R Pz (Pz.x 5)).card ≤ 4 := by
      calc _ ≤ O.card := card_le_card fun w hw => mem_sdiff.mpr ⟨mem_univ _, hPzI ▸ (mem_sdiff.mp hw).2⟩
        _ = 4 := hO_card
    exact ⟨_, mem_filter.mpr ⟨mem_range.mpr (by omega), Pz, hPzI, hPz0, rfl⟩⟩
  let b := Sb.min' hSb_ne
  obtain ⟨hb_lt, P, hPI, hP0, hPb⟩ := mem_filter.mp (min'_mem Sb hSb_ne)
  have hPb' : (r9ExtNbhd R P (P.x 5)).card = b := hPb
  have hb_min : ∀ Q : R9AltPath R 5, r9PathI Q = I → (r9ExtNbhd R Q (Q.x 0)).card = 0 →
      b ≤ (r9ExtNbhd R Q (Q.x 5)).card := by
    intro Q hQI hQ0
    have hle4 : (r9ExtNbhd R Q (Q.x 5)).card ≤ 4 := by
      calc _ ≤ O.card := card_le_card fun w hw => mem_sdiff.mpr ⟨mem_univ _, hQI ▸ (mem_sdiff.mp hw).2⟩
        _ = 4 := hO_card
    exact min'_le Sb _ (mem_filter.mpr ⟨mem_range.mpr (by omega), Q, hQI, hQ0, rfl⟩)
  obtain ⟨hdisjDE, _, hE_card, _, _⟩ := r9_path_disj_and_bounds5 hU hdeg hno P
  have hP0_allI : ∀ c ∈ I, R (P.x 0) c := by
    have hsub : univ.filter (R (P.x 0)) ⊆ I := by
      intro c hc; by_contra hcI
      have hmem : c ∈ r9ExtNbhd R P (P.x 0) := mem_sdiff.mpr ⟨hc, hPI.symm ▸ hcI⟩
      rw [card_eq_zero.mp hP0] at hmem; exact notMem_empty _ hmem
    have hEq : univ.filter (R (P.x 0)) = I := eq_of_subset_of_card_le hsub (by rw [hI_card, hdeg])
    intro c hc; exact (mem_filter.mp (hEq ▸ hc)).2
  have hD_all : ∀ i : Fin 6, i.val < 5 → i ∈ r9PathD R P := fun i hi =>
    mem_filter.mpr ⟨mem_univ _, hi, hP0_allI _ (hPI ▸ mem_image.mpr ⟨_, mem_univ _, rfl⟩)⟩
  have hE_ge_b : ∀ j ∈ r9PathE R P, b ≤ (r9ExtNbhd R P (P.x j)).card := by
    intro j hj; obtain ⟨hjGt, hRj⟩ := (mem_filter.mp hj).2
    let Q := r9RotatePath P 0 j hjGt (P.hL 0) hRj
    have hQI : r9PathI Q = I := (r9RotatePath_pathI P 0 j hjGt (P.hL 0) hRj).trans hPI
    have hQ0 : (r9ExtNbhd R Q (Q.x 0)).card = 0 := by
      rw [r9RotatePath5_x0, hExt_eq Q hQI, ← hExt_eq P hPI]; exact hP0
    have hQ5 := hb_min Q hQI hQ0
    rwa [r9RotatePath5_x5, hExt_eq Q hQI, ← hExt_eq P hPI] at hQ5
  have hE_pw : Set.PairwiseDisjoint (r9PathE R P : Set (Fin 6)) (fun j => r9ExtNbhd R P (P.x j)) := by
    intro j1 hj1 j2 hj2 hne
    have hlt_or : j1.val < j2.val ∨ j2.val < j1.val := by have : j1.val ≠ j2.val := fun h => hne (Fin.ext h); omega
    rcases hlt_or with h | h
    · exact hdisjDE j1 (hD_all j1 (by have := j2.isLt; omega)) j2 hj2 h
    · exact (hdisjDE j2 (hD_all j2 (by have := j1.isLt; omega)) j1 hj1 h).symm
  have hE_sum_le : ∑ j ∈ r9PathE R P, (r9ExtNbhd R P (P.x j)).card ≤ 4 := by
    have hsub : (r9PathE R P).biUnion (fun j => r9ExtNbhd R P (P.x j)) ⊆ O := by
      intro w hw; obtain ⟨j, _, hwj⟩ := mem_biUnion.mp hw
      exact mem_sdiff.mpr ⟨mem_univ _, hPI ▸ (mem_sdiff.mp hwj).2⟩
    have hle := card_le_card hsub; rw [card_biUnion hE_pw, hO_card] at hle; exact hle
  have hmul_le : b * (5 - b) ≤ 4 := by
    have hEsz : (r9PathE R P).card = 5 - b := by omega
    calc b * (5 - b) = (r9PathE R P).card * b := by rw [hEsz, Nat.mul_comm]
      _ = ∑ _j ∈ r9PathE R P, b := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ j ∈ r9PathE R P, (r9ExtNbhd R P (P.x j)).card := sum_le_sum hE_ge_b
      _ ≤ 4 := hE_sum_le
  have hb_cases : b = 0 ∨ b = 1 ∨ b = 4 := by
    have hb5 : b < 5 := mem_range.mp hb_lt
    have h5 : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 := by omega
    rcases h5 with h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · rw [h] at hmul_le; omega
    · rw [h] at hmul_le; omega
    · exact Or.inr (Or.inr h)
  have hno_unique_O : ¬ (∀ w ∈ O, (univ.filter fun a : Fin 6 => R a w).card ≤ 1) := by
    intro hall
    have hsub : (univ.filter fun u : U => 2 ≤ (univ.filter fun i : Fin 6 => R i u).card) ⊆ I := by
      intro u hu; by_contra huI
      have := hall u (mem_sdiff.mpr ⟨mem_univ _, huI⟩)
      have := (mem_filter.mp hu).2; omega
    have hle := card_le_card hsub; rw [hI_card] at hle; omega
  rcases hb_cases with hb0 | hb1 | hb4
  · apply hno_unique_O; intro w hwO; by_contra hgt; push Not at hgt
    obtain ⟨a1, ha1, a2, ha2, ha12⟩ := one_lt_card.mp hgt
    obtain ⟨j1, rfl⟩ := (hx_bij P).2 a1; obtain ⟨j2, rfl⟩ := (hx_bij P).2 a2
    have hE5 : (r9PathE R P).card = 5 := by omega
    have h0NotE : (0 : Fin 6) ∉ r9PathE R P := by intro h; have := (mem_filter.mp h).2.1; simp at this
    have hE_eq : r9PathE R P = univ.erase 0 :=
      eq_of_subset_of_card_le (fun j hj => mem_erase.mpr ⟨fun h => h0NotE (h ▸ hj), mem_univ _⟩)
        (by rw [card_erase_of_mem (mem_univ 0), card_univ, Fintype.card_fin, hE5])
    have hj1ne0 : j1 ≠ 0 := fun h => by
      subst h; have hm : w ∈ r9ExtNbhd R P (P.x 0) := mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ha1).2⟩, hPI.symm ▸ (mem_sdiff.mp hwO).2⟩
      rw [card_eq_zero.mp hP0] at hm; exact notMem_empty _ hm
    have hj2ne0 : j2 ≠ 0 := fun h => by
      subst h; have hm : w ∈ r9ExtNbhd R P (P.x 0) := mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ha2).2⟩, hPI.symm ▸ (mem_sdiff.mp hwO).2⟩
      rw [card_eq_zero.mp hP0] at hm; exact notMem_empty _ hm
    exact Finset.disjoint_left.mp (hE_pw (hE_eq.symm ▸ mem_erase.mpr ⟨hj1ne0, mem_univ _⟩)
      (hE_eq.symm ▸ mem_erase.mpr ⟨hj2ne0, mem_univ _⟩) (fun h => ha12 (congrArg P.x h)))
      (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ha1).2⟩, hPI.symm ▸ (mem_sdiff.mp hwO).2⟩)
      (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ha2).2⟩, hPI.symm ▸ (mem_sdiff.mp hwO).2⟩)
  · have hE4 : (r9PathE R P).card = 4 := by omega
    have hE_eq1 : ∀ j ∈ r9PathE R P, (r9ExtNbhd R P (P.x j)).card = 1 := by
      intro j hj; have h1 := hE_ge_b j hj; by_contra hne1
      have hsum_ge : 5 ≤ ∑ k ∈ r9PathE R P, (r9ExtNbhd R P (P.x k)).card := by
        rw [← add_sum_erase _ _ hj]
        have hrest : 3 ≤ ∑ k ∈ (r9PathE R P).erase j, (r9ExtNbhd R P (P.x k)).card := by
          calc 3 = ((r9PathE R P).erase j).card * 1 := by rw [card_erase_of_mem hj, hE4]
            _ = ∑ _k ∈ (r9PathE R P).erase j, 1 := by rw [sum_const, smul_eq_mul]
            _ ≤ _ := sum_le_sum fun k hk => by have := hE_ge_b k (erase_subset _ _ hk); omega
        omega
      omega
    have hE_union : (r9PathE R P).biUnion (fun j => r9ExtNbhd R P (P.x j)) = O := by
      apply eq_of_subset_of_card_le
      · intro w hw; obtain ⟨j, _, hwj⟩ := mem_biUnion.mp hw
        exact mem_sdiff.mpr ⟨mem_univ _, hPI ▸ (mem_sdiff.mp hwj).2⟩
      · rw [card_biUnion hE_pw, hO_card]
        calc 4 = (r9PathE R P).card * 1 := by rw [hE4]
          _ = ∑ _j ∈ r9PathE R P, 1 := by rw [sum_const, smul_eq_mul]
          _ = ∑ j ∈ r9PathE R P, (r9ExtNbhd R P (P.x j)).card := sum_congr rfl fun j hj => (hE_eq1 j hj).symm
          _ ≤ _ := le_refl _
    have h0NotE : (0 : Fin 6) ∉ r9PathE R P := by intro h; have := (mem_filter.mp h).2.1; simp at this
    have h5E : (5 : Fin 6) ∈ r9PathE R P := mem_filter.mpr ⟨mem_univ _, by decide, P.hR 4⟩
    have hcomp_card : (univ \ insert (0 : Fin 6) (r9PathE R P)).card = 1 := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (subset_univ _), card_univ, Fintype.card_fin,
          card_insert_of_notMem h0NotE, hE4]
    obtain ⟨rX, hrX_eq⟩ := card_eq_one.mp hcomp_card
    have hrX_mem : rX ∈ univ \ insert (0 : Fin 6) (r9PathE R P) := hrX_eq ▸ mem_singleton_self rX
    have hrX_ne0 : rX ≠ 0 := fun h => (mem_sdiff.mp hrX_mem).2 (h ▸ mem_insert_self _ _)
    have hrX_notE : rX ∉ r9PathE R P := fun h => (mem_sdiff.mp hrX_mem).2 (mem_insert_of_mem h)
    have hrX_ne5 : rX ≠ 5 := fun h => hrX_notE (h ▸ h5E)
    have hex_w : ∃ wstar ∈ O, ∃ rD ∈ r9PathE R P, R (P.x rX) wstar ∧ R (P.x rD) wstar := by
      by_contra hall; push Not at hall
      apply hno_unique_O; intro w hwO
      obtain ⟨rD, hrDE, hwrD⟩ := mem_biUnion.mp (hE_union.symm ▸ hwO)
      have hRrD : R (P.x rD) w := (mem_filter.mp (mem_sdiff.mp hwrD).1).2
      have hsub : univ.filter (fun a : Fin 6 => R a w) ⊆ {P.x rD} := by
        intro a ha; obtain ⟨r, rfl⟩ := (hx_bij P).2 a
        have hRr : R (P.x r) w := (mem_filter.mp ha).2; rw [mem_singleton]
        by_cases hr0 : r = 0
        · subst hr0; have hm : w ∈ r9ExtNbhd R P (P.x 0) := mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, hRr⟩, hPI.symm ▸ (mem_sdiff.mp hwO).2⟩
          rw [card_eq_zero.mp hP0] at hm; exact (notMem_empty _ hm).elim
        · by_cases hrE : r ∈ r9PathE R P
          · by_contra hne
            exact Finset.disjoint_left.mp (hE_pw hrE hrDE fun h => hne (congrArg P.x h))
              (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, hRr⟩, hPI.symm ▸ (mem_sdiff.mp hwO).2⟩) hwrD
          · have hrX' : r = rX := by
              have hm : r ∈ univ \ insert (0 : Fin 6) (r9PathE R P) := mem_sdiff.mpr ⟨mem_univ _, by simp [hr0, hrE]⟩
              rw [hrX_eq, mem_singleton] at hm; exact hm
            subst hrX'; exact (hall w hwO rD hrDE hRr hRrD).elim
      exact (card_le_card hsub).trans (by simp)
    obtain ⟨wstar, hwstarO, rD, hrDE, hRXw, hRDw⟩ := hex_w
    have hdeg_nonX : ∀ r : Fin 6, r ≠ rX → 4 ≤ (I.filter (R (P.x r))).card := by
      intro r hr
      by_cases hr0 : r = 0
      · subst hr0; rw [filter_true_of_mem hP0_allI, hI_card]; omega
      · have hrE : r ∈ r9PathE R P := by
          by_contra hnotE
          have hm : r ∈ univ \ insert (0 : Fin 6) (r9PathE R P) := mem_sdiff.mpr ⟨mem_univ _, by simp [hr0, hnotE]⟩
          rw [hrX_eq, mem_singleton] at hm; exact hr hm
        have hsd := card_inter_add_card_sdiff (univ.filter (R (P.x r))) I
        rw [hdeg (P.x r)] at hsd
        have he1 : ((univ.filter (R (P.x r))) \ I).card = 1 := by have := hE_eq1 r hrE; rwa [hExt_eq P hPI] at this
        have hEq : I.filter (R (P.x r)) = (univ.filter (R (P.x r))) ∩ I := by
          ext c; simp only [mem_filter, mem_inter, mem_univ, true_and]; tauto
        rw [hEq]; omega
    have hX_degI : 2 ≤ (I.filter (R (P.x rX))).card := by
      have hr1 : 0 < rX.val := by have h := Fin.val_ne_of_ne hrX_ne0; change rX.val ≠ 0 at h; omega
      have hr4 : rX.val < 5 := by have := rX.isLt; have h := Fin.val_ne_of_ne hrX_ne5; change rX.val ≠ 5 at h; omega
      let c1 := P.y ⟨rX.val - 1, by omega⟩; let c2 := P.y ⟨rX.val, hr4⟩
      have hc12 : c1 ≠ c2 := fun h => by have := congrArg Fin.val (P.hy h); dsimp only at this; omega
      have hsub : ({c1, c2} : Finset U) ⊆ I.filter (R (P.x rX)) := by
        intro c hc; simp only [mem_insert, mem_singleton] at hc; rcases hc with rfl | rfl
        · refine mem_filter.mpr ⟨hPI ▸ mem_image.mpr ⟨_, mem_univ _, rfl⟩, ?_⟩
          convert P.hR ⟨rX.val - 1, by omega⟩ using 2 <;> exact Fin.ext (by dsimp only; omega)
        · exact mem_filter.mpr ⟨hPI ▸ mem_image.mpr ⟨_, mem_univ _, rfl⟩, P.hL ⟨rX.val, hr4⟩⟩
      calc 2 = ({c1, c2} : Finset U).card := (card_pair hc12).symm
        _ ≤ _ := card_le_card hsub
    have hI_deg2 : ∀ c ∈ I, 2 ≤ (univ.filter fun r : Fin 6 => R (P.x r) c).card := by
      intro c hc; rw [← hPI] at hc; obtain ⟨k, _, rfl⟩ := mem_image.mp hc
      have hne : (⟨k.val, by omega⟩ : Fin 6) ≠ ⟨k.val + 1, by omega⟩ := fun h => by
        have := congrArg Fin.val h; dsimp only at this; omega
      have hsub : ({⟨k.val, by omega⟩, ⟨k.val + 1, by omega⟩} : Finset (Fin 6)) ⊆
          univ.filter fun r : Fin 6 => R (P.x r) (P.y k) := by
        intro r hr; simp only [mem_insert, mem_singleton] at hr; rcases hr with rfl | rfl
        · exact mem_filter.mpr ⟨mem_univ _, P.hL k⟩
        · exact mem_filter.mpr ⟨mem_univ _, P.hR k⟩
      calc 2 = _ := (card_pair hne).symm
        _ ≤ _ := card_le_card hsub
    have hlow_le1 : (I.filter fun c => (univ.filter fun r : Fin 6 => R (P.x r) c).card = 2).card ≤ 1 := by
      by_contra hge2; push Not at hge2
      have hsum_rows : 23 ≤ ∑ r : Fin 6, (I.filter (R (P.x r))).card := by
        have hsum_E : 16 ≤ ∑ r ∈ r9PathE R P, (I.filter (R (P.x r))).card := by
          calc 16 = (r9PathE R P).card * 4 := by rw [hE4]
            _ = ∑ _r ∈ r9PathE R P, 4 := by rw [sum_const, smul_eq_mul]
            _ ≤ _ := sum_le_sum fun r hr => hdeg_nonX r fun h => hrX_notE (h ▸ hr)
        have h0_5 : (I.filter (R (P.x 0))).card = 5 := by rw [filter_true_of_mem hP0_allI, hI_card]
        have hpart : (univ : Finset (Fin 6)) = insert 0 (insert rX (r9PathE R P)) := by
          ext r; simp only [mem_univ, mem_insert, true_iff]
          by_cases h0 : r = 0
          · exact Or.inl h0
          · by_cases hE : r ∈ r9PathE R P
            · exact Or.inr (Or.inr hE)
            · have hm : r ∈ univ \ insert (0 : Fin 6) (r9PathE R P) := mem_sdiff.mpr ⟨mem_univ _, by simp [h0, hE]⟩
              rw [hrX_eq, mem_singleton] at hm; exact Or.inr (Or.inl hm)
        rw [hpart, sum_insert (by simp [hrX_ne0.symm, h0NotE]), sum_insert hrX_notE, h0_5]; omega
      have hsum_eq : ∑ r : Fin 6, (I.filter (R (P.x r))).card =
          ∑ c ∈ I, (univ.filter fun r : Fin 6 => R (P.x r) c).card := by simp_rw [card_filter]; rw [sum_comm]
      let Low := I.filter fun c => (univ.filter fun r : Fin 6 => R (P.x r) c).card = 2
      have hge2' : 2 ≤ Low.card := hge2
      have hsum_cols : ∑ c ∈ I, (univ.filter fun r : Fin 6 => R (P.x r) c).card ≤ 22 := by
        have hsplit := sum_sdiff (filter_subset (fun c => (univ.filter fun r : Fin 6 => R (P.x r) c).card = 2) I)
          (f := fun c => (univ.filter fun r : Fin 6 => R (P.x r) c).card)
        have hLow_sum : ∑ c ∈ Low, (univ.filter fun r : Fin 6 => R (P.x r) c).card = 2 * Low.card := by
          rw [sum_congr rfl fun c hc => (mem_filter.mp hc).2, sum_const, smul_eq_mul, Nat.mul_comm]
        have hRest_sum : ∑ c ∈ I \ Low, (univ.filter fun r : Fin 6 => R (P.x r) c).card ≤ 6 * (I \ Low).card := by
          calc _ ≤ ∑ _c ∈ I \ Low, 6 := sum_le_sum fun c _ => (card_le_univ _).trans (by rw [Fintype.card_fin])
            _ = 6 * (I \ Low).card := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
        have hsd := card_sdiff_add_card_eq_card (filter_subset (fun c => (univ.filter fun r : Fin 6 => R (P.x r) c).card = 2) I)
        change (I \ Low).card + Low.card = I.card at hsd; rw [hI_card] at hsd
        change ∑ c ∈ I \ Low, _ + ∑ c ∈ Low, _ = _ at hsplit; omega
      omega
    exact r9_caseA_closure_c12 P hno hI_card (mem_sdiff.mp hwstarO).2 hrX_ne0
      (fun h => h0NotE (h ▸ hrDE)) (fun h => hrX_notE (h ▸ hrDE))
      hP0_allI hRXw hRDw hX_degI hdeg_nonX hI_deg2 hlow_le1
  · apply hno_unique_O; intro w hwO
    have h5_allO : r9ExtNbhd R P (P.x 5) = O :=
      eq_of_subset_of_card_le (fun u hu => mem_sdiff.mpr ⟨mem_univ _, hPI ▸ (mem_sdiff.mp hu).2⟩) (by rw [hO_card]; omega)
    have h5E : (5 : Fin 6) ∈ r9PathE R P := mem_filter.mpr ⟨mem_univ _, by decide, P.hR 4⟩
    have hsub : univ.filter (fun a : Fin 6 => R a w) ⊆ {P.x 5} := by
      intro a ha; obtain ⟨r, rfl⟩ := (hx_bij P).2 a; rw [mem_singleton]; by_contra hne
      have hrLt : r.val < 5 := by have := r.isLt; have : r.val ≠ 5 := fun h => hne (congrArg P.x (Fin.ext h)); omega
      exact Finset.disjoint_left.mp (hdisjDE r (hD_all r hrLt) 5 h5E hrLt)
        (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ha).2⟩, hPI.symm ▸ (mem_sdiff.mp hwO).2⟩)
        (h5_allO.symm ▸ hwO)
    exact (card_le_card hsub).trans (by simp)

/-- Shared equality properties on any spanning path `Q` with `r9PathI Q = I` when all exterior degrees are `>= 1`. -/
private lemma r9_pos_ext_equalities {U : Finset W} (hU : U.card = 9)
    {R : Fin 6 → U → Prop} (hdeg : ∀ i : Fin 6, (univ.filter (R i)).card = 5)
    (hno : ¬ HasBipCycle R 6) {I : Finset U} (hI_card : I.card = 5)
    (hpos : ∀ a : Fin 6, 1 ≤ ((univ.filter (R a)) \ I).card)
    (Q : R9AltPath R 5) (hQI : r9PathI Q = I) :
    (r9PathD R Q ∪ r9PathE R Q = univ) ∧
    (∀ i ∈ r9PathD R Q ∩ r9PathE R Q, (r9ExtNbhd R Q (Q.x i)).card = 1) ∧
    ((insert (0 : Fin 6) (insert 5 (r9PathD R Q ∩ r9PathE R Q))).biUnion (fun i => r9ExtNbhd R Q (Q.x i)) = univ \ I) ∧
    ((r9ExtNbhd R Q (Q.x 0)).card + (r9ExtNbhd R Q (Q.x 5)).card + (r9PathD R Q ∩ r9PathE R Q).card = 4) := by
  obtain ⟨hdisjDE, _, _, hsum_le, hDE_eq⟩ := r9_path_disj_and_bounds5 hU hdeg hno Q
  have hO_card : (univ \ I : Finset U).card = 4 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (subset_univ _), card_univ, Fintype.card_coe, hU, hI_card]
  have hposQ : ∀ r : Fin 6, 1 ≤ (r9ExtNbhd R Q (Q.x r)).card := fun r => by simp only [r9ExtNbhd, hQI]; exact hpos _
  have hsum_ge : (r9PathD R Q ∩ r9PathE R Q).card ≤ ∑ i ∈ r9PathD R Q ∩ r9PathE R Q, (r9ExtNbhd R Q (Q.x i)).card := by
    calc _ = ∑ _i ∈ r9PathD R Q ∩ r9PathE R Q, 1 := by simp
      _ ≤ _ := sum_le_sum fun i _ => hposQ i
  have hun_le6 : (r9PathD R Q ∪ r9PathE R Q).card ≤ 6 := (card_le_univ _).trans (by rw [Fintype.card_fin])
  have hun_eq6 : (r9PathD R Q ∪ r9PathE R Q).card = 6 := by omega
  have huniv : r9PathD R Q ∪ r9PathE R Q = univ := eq_univ_of_card _ (by rw [Fintype.card_fin]; exact hun_eq6)
  have hsum_eq : ∑ i ∈ r9PathD R Q ∩ r9PathE R Q, (r9ExtNbhd R Q (Q.x i)).card = (r9PathD R Q ∩ r9PathE R Q).card := by omega
  have heach1 : ∀ i ∈ r9PathD R Q ∩ r9PathE R Q, (r9ExtNbhd R Q (Q.x i)).card = 1 := by
    intro i hi; by_contra hne1
    have hge2 : 2 ≤ (r9ExtNbhd R Q (Q.x i)).card := by have := hposQ i; omega
    have hgt : (r9PathD R Q ∩ r9PathE R Q).card < ∑ j ∈ r9PathD R Q ∩ r9PathE R Q, (r9ExtNbhd R Q (Q.x j)).card := by
      rw [← add_sum_erase _ _ hi]
      have hrest : ((r9PathD R Q ∩ r9PathE R Q).erase i).card ≤
          ∑ j ∈ (r9PathD R Q ∩ r9PathE R Q).erase i, (r9ExtNbhd R Q (Q.x j)).card := by
        calc _ = ∑ _j ∈ (r9PathD R Q ∩ r9PathE R Q).erase i, 1 := by simp
          _ ≤ _ := sum_le_sum fun j _ => hposQ j
      have := card_erase_of_mem hi; omega
    omega
  let SQ : Finset (Fin 6) := insert 0 (insert 5 (r9PathD R Q ∩ r9PathE R Q))
  have h0D : (0 : Fin 6) ∈ r9PathD R Q := mem_filter.mpr ⟨mem_univ _, by decide, Q.hL 0⟩
  have h5E : (5 : Fin 6) ∈ r9PathE R Q := mem_filter.mpr ⟨mem_univ _, by decide, Q.hR 4⟩
  have h0NotDE : (0 : Fin 6) ∉ r9PathD R Q ∩ r9PathE R Q := by intro h; have := (mem_filter.mp (mem_inter.mp h).2).2.1; simp at this
  have h5NotDE : (5 : Fin 6) ∉ r9PathD R Q ∩ r9PathE R Q := by intro h; have := (mem_filter.mp (mem_inter.mp h).1).2.1; simp at this
  have hpw : Set.PairwiseDisjoint (SQ : Set (Fin 6)) (fun i => r9ExtNbhd R Q (Q.x i)) := by
    intro a ha b hb hab
    have hlt_or : a.val < b.val ∨ b.val < a.val := by have : a.val ≠ b.val := fun h => hab (Fin.ext h); omega
    have hpair : ∀ u v : Fin 6, u ∈ SQ → v ∈ SQ → u.val < v.val →
        Disjoint (r9ExtNbhd R Q (Q.x u)) (r9ExtNbhd R Q (Q.x v)) := by
      intro u v hu hv huv
      have huD : u ∈ r9PathD R Q := by
        rcases mem_insert.mp hu with rfl | hu'
        · exact h0D
        · rcases mem_insert.mp hu' with rfl | hu''
          · have := v.isLt; simp at huv; omega
          · exact (mem_inter.mp hu'').1
      have hvE : v ∈ r9PathE R Q := by
        rcases mem_insert.mp hv with rfl | hv'
        · simp at huv
        · rcases mem_insert.mp hv' with rfl | hv''
          · exact h5E
          · exact (mem_inter.mp hv'').2
      exact hdisjDE u huD v hvE huv
    rcases hlt_or with h | h
    · exact hpair a b ha hb h
    · exact (hpair b a hb ha h).symm
  have hbi : SQ.biUnion (fun i => r9ExtNbhd R Q (Q.x i)) = univ \ I := by
    apply eq_of_subset_of_card_le
    · intro w hw; obtain ⟨i, _, hwi⟩ := mem_biUnion.mp hw
      exact mem_sdiff.mpr ⟨mem_univ _, hQI ▸ (mem_sdiff.mp hwi).2⟩
    · rw [card_biUnion hpw, hO_card]; dsimp only [SQ]
      rw [sum_insert (by simp [h0NotDE]), sum_insert h5NotDE, hsum_eq]; omega
  exact ⟨huniv, heach1, hbi, by omega⟩

/-- Helper for Case B2c (line 912): all 6 rows have `deg_I = 4` and `wstar` sees 3 distinct rows. -/
private lemma r9_caseB2c_closure_c12 {U : Finset W}
    {R : Fin 6 → U → Prop} (Q : R9AltPath R 5) (hno : ¬ HasBipCycle R 6)
    {I : Finset U} (hI_card : I.card = 5)
    {wstar : U} (hwstarI : wstar ∉ I)
    {rX rY rD : Fin 6} (hrXY : rX ≠ rY) (hrDX : rD ≠ rX) (hrDY : rD ≠ rY)
    (hRXw : R (Q.x rX) wstar) (hRYw : R (Q.x rY) wstar) (hRDw : R (Q.x rD) wstar)
    (hall_deg4 : ∀ r : Fin 6, (I.filter (R (Q.x r))).card = 4)
    (hI_deg2 : ∀ c ∈ I, 2 ≤ (univ.filter fun r : Fin 6 => R (Q.x r) c).card) :
    False := by
  have hlow_le1 : (I.filter fun c => (univ.filter fun r : Fin 6 => R (Q.x r) c).card = 2).card ≤ 1 := by
    by_contra hge2; push Not at hge2
    have hsum_rows : ∑ r : Fin 6, (I.filter (R (Q.x r))).card = 24 := by
      rw [sum_congr rfl fun r _ => hall_deg4 r]; decide
    have hsum_eq : ∑ r : Fin 6, (I.filter (R (Q.x r))).card =
        ∑ c ∈ I, (univ.filter fun r : Fin 6 => R (Q.x r) c).card := by simp_rw [card_filter]; rw [sum_comm]
    let Low := I.filter fun c => (univ.filter fun r : Fin 6 => R (Q.x r) c).card = 2
    have hge2' : 2 ≤ Low.card := hge2
    have hsum_cols : ∑ c ∈ I, (univ.filter fun r : Fin 6 => R (Q.x r) c).card ≤ 22 := by
      have hsplit := sum_sdiff (filter_subset (fun c => (univ.filter fun r : Fin 6 => R (Q.x r) c).card = 2) I)
        (f := fun c => (univ.filter fun r : Fin 6 => R (Q.x r) c).card)
      have hLow2 : ∑ c ∈ Low, (univ.filter fun r : Fin 6 => R (Q.x r) c).card = 2 * Low.card := by
        rw [sum_congr rfl fun c hc => (mem_filter.mp hc).2, sum_const, smul_eq_mul, Nat.mul_comm]
      have hRest : ∑ c ∈ I \ Low, (univ.filter fun r : Fin 6 => R (Q.x r) c).card ≤ 6 * (I \ Low).card := by
        calc _ ≤ ∑ _c ∈ I \ Low, 6 := sum_le_sum fun c _ => (card_le_univ _).trans (by rw [Fintype.card_fin])
          _ = 6 * (I \ Low).card := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
      have hsd := card_sdiff_add_card_eq_card (filter_subset (fun c => (univ.filter fun r : Fin 6 => R (Q.x r) c).card = 2) I)
      change (I \ Low).card + Low.card = I.card at hsd; rw [hI_card] at hsd
      change ∑ c ∈ I \ Low, _ + ∑ c ∈ Low, _ = _ at hsplit; omega
    omega
  let S6 : Finset U := insert wstar I
  have hS6_card : Fintype.card S6 = 6 := by rw [Fintype.card_coe, card_insert_of_notMem hwstarI, hI_card]
  have hnoS6 : ¬ HasBipCycle (fun (r : Fin 6) (c : S6) => R (Q.x r) c.1) 6 := fun h =>
    hno (h.map Q.x Subtype.val Q.hx Subtype.val_injective fun _ _ hr => hr)
  obtain ⟨H', hHsub, hnoH', hcl⟩ := exists_maximal_bip_no_cycle (by decide : 2 ≤ 6) (Fintype.card_fin 6) hS6_card
    (fun (r : Fin 6) (c : S6) => R (Q.x r) c.1) hnoS6
  have hfill_all : ∀ r : Fin 6, ∀ c : S6, c.1 ∈ I →
      3 ≤ (univ.filter fun r' : Fin 6 => R (Q.x r') c.1).card → H' r c := by
    intro r c _ hc3; by_contra hnot
    have h1 : 4 ≤ (univ.filter (H' r)).card := by
      have hle : (I.filter (R (Q.x r))).card ≤ (univ.filter (H' r)).card :=
        card_le_card_of_injOn (fun u => if hu : u ∈ I then ⟨u, mem_insert_of_mem hu⟩ else ⟨wstar, mem_insert_self _ _⟩)
          (fun u hu => by dsimp only; rw [dite_eq_left (mem_filter.mp hu).1]; exact mem_filter.mpr ⟨mem_univ _, hHsub r _ (mem_filter.mp hu).2⟩)
          (fun u1 hu1 u2 hu2 h => by dsimp only at h; rw [dite_eq_left (mem_filter.mp hu1).1, dite_eq_left (mem_filter.mp hu2).1] at h; exact congrArg Subtype.val h)
      rw [hall_deg4 r] at hle; exact hle
    have h2 : 3 ≤ (univ.filter fun r' => H' r' c).card :=
      hc3.trans (card_le_card fun r' hr' => mem_filter.mpr ⟨mem_univ _, hHsub r' c (mem_filter.mp hr').2⟩)
    have h3 := hcl r c hnot; omega
  let wS : S6 := ⟨wstar, mem_insert_self _ _⟩
  apply hnoH'
  by_cases hex_low : ∃ y0 ∈ I, (univ.filter fun r : Fin 6 => R (Q.x r) y0).card = 2
  · obtain ⟨y0, hy0I, hy0_deg⟩ := hex_low
    have hge3_ne : ∀ c ∈ I, c ≠ y0 → 3 ≤ (univ.filter fun r : Fin 6 => R (Q.x r) c).card := by
      intro c hcI hne; have h2 := hI_deg2 c hcI; by_contra hlt
      have hsub : ({c, y0} : Finset U) ⊆ I.filter fun u => (univ.filter fun r : Fin 6 => R (Q.x r) u).card = 2 := by
        intro u hu; simp only [mem_insert, mem_singleton] at hu
        rcases hu with rfl | rfl
        · exact mem_filter.mpr ⟨hcI, by omega⟩
        · exact mem_filter.mpr ⟨hy0I, hy0_deg⟩
      have := card_le_card hsub; rw [card_pair hne] at this; omega
    obtain ⟨a0, b0, hab0, hpair0⟩ := card_eq_two.mp hy0_deg
    have ha0_mem : a0 ∈ univ.filter fun r : Fin 6 => R (Q.x r) y0 := hpair0.symm ▸ mem_insert_self _ _
    have hb0_mem : b0 ∈ univ.filter fun r : Fin 6 => R (Q.x r) y0 := hpair0.symm ▸ mem_insert_of_mem (mem_singleton_self _)
    have hRa0 : R (Q.x a0) y0 := (mem_filter.mp ha0_mem).2
    have hRb0 : R (Q.x b0) y0 := (mem_filter.mp hb0_mem).2
    have hex_uv : ∃ u0 v0 : Fin 6, u0 ≠ v0 ∧ R (Q.x u0) wstar ∧ R (Q.x v0) wstar ∧
        ({u0, v0} : Finset (Fin 6)) ≠ {a0, b0} := by
      by_cases h1 : ({rX, rY} : Finset (Fin 6)) ≠ {a0, b0}
      · exact ⟨rX, rY, hrXY, hRXw, hRYw, h1⟩
      · push Not at h1
        refine ⟨rX, rD, hrDX.symm, hRXw, hRDw, fun h2 => ?_⟩
        have hrD_in : rD ∈ ({rX, rY} : Finset (Fin 6)) := h1.symm ▸ h2 ▸ mem_insert_of_mem (mem_singleton_self _)
        simp only [mem_insert, mem_singleton] at hrD_in
        rcases hrD_in with h | h <;> [exact hrDX h; exact hrDY h]
    obtain ⟨u0, v0, huv0, hRu0, hRv0, hne_pair⟩ := hex_uv
    let y0S : S6 := ⟨y0, mem_insert_of_mem hy0I⟩
    let I4 : Finset U := I.erase y0
    have hI4 : I4.card = 4 := by rw [card_erase_of_mem hy0I, hI_card]
    let eI : Fin 4 ≃ I4 := (I4.equivFinOfCardEq hI4).symm
    let cI : Fin 4 → S6 := fun j => ⟨(eI j).1, mem_insert_of_mem (erase_subset _ _ (eI j).2)⟩
    have hneI : ∀ i j : Fin 4, i ≠ j → cI i ≠ cI j := fun i j hij h => hij (eI.injective (Subtype.ext (congrArg (Subtype.val : S6 → U) h)))
    have hcI_ne_w : ∀ j : Fin 4, wS ≠ cI j := fun j h => by
      have hv : wstar = (eI j).1 := congrArg (Subtype.val : S6 → U) h
      exact hwstarI (hv ▸ erase_subset _ _ (eI j).2)
    have hcI_ne_y0 : ∀ j : Fin 4, y0S ≠ cI j := fun j h => (mem_erase.mp (eI j).2).1 (congrArg (Subtype.val : S6 → U) h).symm
    have hwy0 : wS ≠ y0S := fun h => by
      have hv : wstar = y0 := congrArg (Subtype.val : S6 → U) h
      exact hwstarI (hv ▸ hy0I)
    have hfill4 : ∀ r : Fin 6, ∀ j : Fin 4, H' r (cI j) := fun r j =>
      hfill_all r (cI j) (erase_subset _ _ (eI j).2) (hge3_ne _ (erase_subset _ _ (eI j).2) (mem_erase.mp (eI j).2).1)
    by_cases hdisj_p : Disjoint ({a0, b0} : Finset (Fin 6)) {u0, v0}
    · have hau : a0 ≠ u0 := fun h => Finset.disjoint_left.mp hdisj_p (mem_insert_self _ _) (h ▸ mem_insert_self _ _)
      have hav : a0 ≠ v0 := fun h => Finset.disjoint_left.mp hdisj_p (mem_insert_self _ _) (h ▸ mem_insert_of_mem (mem_singleton_self _))
      have hbu : b0 ≠ u0 := fun h => Finset.disjoint_left.mp hdisj_p (mem_insert_of_mem (mem_singleton_self _)) (h ▸ mem_insert_self _ _)
      have hbv : b0 ≠ v0 := fun h => Finset.disjoint_left.mp hdisj_p (mem_insert_of_mem (mem_singleton_self _)) (h ▸ mem_insert_of_mem (mem_singleton_self _))
      let R2 : Finset (Fin 6) := (((univ.erase a0).erase b0).erase u0).erase v0
      have hR2 : R2.card = 2 := by
        rw [card_erase_of_mem (mem_erase.mpr ⟨huv0.symm, mem_erase.mpr ⟨hbv.symm, mem_erase.mpr ⟨hav.symm, mem_univ _⟩⟩⟩),
            card_erase_of_mem (mem_erase.mpr ⟨hbu.symm, mem_erase.mpr ⟨hau.symm, mem_univ _⟩⟩),
            card_erase_of_mem (mem_erase.mpr ⟨hab0.symm, mem_univ _⟩),
            card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
      let eR : Fin 2 ≃ R2 := (R2.equivFinOfCardEq hR2).symm
      have hmemR : ∀ j : Fin 2, (eR j).1 ≠ v0 ∧ (eR j).1 ≠ u0 ∧ (eR j).1 ≠ b0 ∧ (eR j).1 ≠ a0 := fun j =>
        ⟨(mem_erase.mp (eR j).2).1, (mem_erase.mp (erase_subset _ _ (eR j).2)).1,
         (mem_erase.mp (erase_subset _ _ (erase_subset _ _ (eR j).2))).1,
         (mem_erase.mp (erase_subset _ _ (erase_subset _ _ (erase_subset _ _ (eR j).2)))).1⟩
      have hneR01 : (eR 0).1 ≠ (eR 1).1 := fun h => by have := eR.injective (Subtype.ext h); simp at this
      refine r9_six_cycle_from_vec a0 b0 u0 v0 (eR 0).1 (eR 1).1 y0S (cI 0) wS (cI 1) (cI 2) (cI 3)
        (r9_inj6 _ _ _ _ _ _ hab0 hau hav (hmemR 0).2.2.2.symm (hmemR 1).2.2.2.symm
          hbu hbv (hmemR 0).2.2.1.symm (hmemR 1).2.2.1.symm
          huv0 (hmemR 0).2.1.symm (hmemR 1).2.1.symm
          (hmemR 0).1.symm (hmemR 1).1.symm hneR01)
        (r9_inj6 _ _ _ _ _ _ (hcI_ne_y0 0) hwy0.symm (hcI_ne_y0 1) (hcI_ne_y0 2) (hcI_ne_y0 3)
          (hcI_ne_w 0).symm (hneI 0 1 (by decide)) (hneI 0 2 (by decide)) (hneI 0 3 (by decide))
          (hcI_ne_w 1) (hcI_ne_w 2) (hcI_ne_w 3)
          (hneI 1 2 (by decide)) (hneI 1 3 (by decide)) (hneI 2 3 (by decide)))
        ⟨hHsub _ _ hRa0, hHsub _ _ hRb0⟩ ⟨hfill4 b0 0, hfill4 u0 0⟩
        ⟨hHsub _ _ hRu0, hHsub _ _ hRv0⟩ ⟨hfill4 v0 1, hfill4 _ 1⟩
        ⟨hfill4 _ 2, hfill4 _ 2⟩ ⟨hfill4 _ 3, hfill4 a0 3⟩
    · have h3 : ∃ p1 p2 p3 : Fin 6, p1 ≠ p2 ∧ p1 ≠ p3 ∧ p2 ≠ p3 ∧
          R (Q.x p1) y0 ∧ R (Q.x p2) y0 ∧ R (Q.x p2) wstar ∧ R (Q.x p3) wstar := by
        rw [Finset.not_disjoint_iff] at hdisj_p
        obtain ⟨m, hm1, hm2⟩ := hdisj_p
        simp only [mem_insert, mem_singleton] at hm1 hm2
        rcases hm1 with h1 | h1 <;> rcases hm2 with h2 | h2
        · subst h1; subst h2; exact ⟨b0, m, v0, hab0.symm, fun h => hne_pair (by subst h; rfl), huv0, hRb0, hRa0, hRu0, hRv0⟩
        · subst h1; subst h2; exact ⟨b0, m, u0, hab0.symm, fun h => hne_pair (by subst h; exact pair_comm b0 m), huv0.symm, hRb0, hRa0, hRv0, hRu0⟩
        · subst h1; subst h2; exact ⟨a0, m, v0, hab0, fun h => hne_pair (by subst h; exact pair_comm m a0), huv0, hRa0, hRb0, hRu0, hRv0⟩
        · subst h1; subst h2; exact ⟨a0, m, u0, hab0, fun h => hne_pair (by subst h; rfl), huv0.symm, hRa0, hRb0, hRv0, hRu0⟩
      obtain ⟨p1, p2, p3, h12, h13, h23, hR1, hR2, hW2, hW3⟩ := h3
      let R3 : Finset (Fin 6) := ((univ.erase p1).erase p2).erase p3
      have hR3 : R3.card = 3 := by
        rw [card_erase_of_mem (mem_erase.mpr ⟨h23.symm, mem_erase.mpr ⟨h13.symm, mem_univ _⟩⟩),
            card_erase_of_mem (mem_erase.mpr ⟨h12.symm, mem_univ _⟩),
            card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
      let eR : Fin 3 ≃ R3 := (R3.equivFinOfCardEq hR3).symm
      have hmemR : ∀ j : Fin 3, (eR j).1 ≠ p3 ∧ (eR j).1 ≠ p2 ∧ (eR j).1 ≠ p1 := fun j =>
        ⟨(mem_erase.mp (eR j).2).1, (mem_erase.mp (erase_subset _ _ (eR j).2)).1,
         (mem_erase.mp (erase_subset _ _ (erase_subset _ _ (eR j).2))).1⟩
      have hneR : ∀ i j : Fin 3, i ≠ j → (eR i).1 ≠ (eR j).1 := fun i j hij h => hij (eR.injective (Subtype.ext h))
      refine r9_six_cycle_from_vec p1 p2 p3 (eR 0).1 (eR 1).1 (eR 2).1 y0S wS (cI 0) (cI 1) (cI 2) (cI 3)
        (r9_inj6 _ _ _ _ _ _ h12 h13 (hmemR 0).2.2.symm (hmemR 1).2.2.symm (hmemR 2).2.2.symm
          h23 (hmemR 0).2.1.symm (hmemR 1).2.1.symm (hmemR 2).2.1.symm
          (hmemR 0).1.symm (hmemR 1).1.symm (hmemR 2).1.symm
          (hneR 0 1 (by decide)) (hneR 0 2 (by decide)) (hneR 1 2 (by decide)))
        (r9_inj6 _ _ _ _ _ _ hwy0.symm (hcI_ne_y0 0) (hcI_ne_y0 1) (hcI_ne_y0 2) (hcI_ne_y0 3)
          (hcI_ne_w 0) (hcI_ne_w 1) (hcI_ne_w 2) (hcI_ne_w 3)
          (hneI 0 1 (by decide)) (hneI 0 2 (by decide)) (hneI 0 3 (by decide))
          (hneI 1 2 (by decide)) (hneI 1 3 (by decide)) (hneI 2 3 (by decide)))
        ⟨hHsub _ _ hR1, hHsub _ _ hR2⟩ ⟨hHsub _ _ hW2, hHsub _ _ hW3⟩
        ⟨hfill4 p3 0, hfill4 _ 0⟩ ⟨hfill4 _ 1, hfill4 _ 1⟩
        ⟨hfill4 _ 2, hfill4 _ 2⟩ ⟨hfill4 _ 3, hfill4 p1 3⟩
  · push Not at hex_low
    have hall_ge3 : ∀ c ∈ I, 3 ≤ (univ.filter fun r : Fin 6 => R (Q.x r) c).card := fun c hc => by
      have h2 := hI_deg2 c hc; have hne := hex_low c hc; omega
    let R4 : Finset (Fin 6) := (univ.erase rX).erase rY
    have hR4 : R4.card = 4 := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hrXY.symm, mem_univ _⟩), card_erase_of_mem (mem_univ _),
          card_univ, Fintype.card_fin]
    let eR : Fin 4 ≃ R4 := (R4.equivFinOfCardEq hR4).symm
    let eI : Fin 5 ≃ I := (I.equivFinOfCardEq hI_card).symm
    let cI : Fin 5 → S6 := fun j => ⟨(eI j).1, mem_insert_of_mem (eI j).2⟩
    have hmemR : ∀ j : Fin 4, (eR j).1 ≠ rY ∧ (eR j).1 ≠ rX := fun j =>
      ⟨(mem_erase.mp (eR j).2).1, (mem_erase.mp (erase_subset _ _ (eR j).2)).1⟩
    have hneR : ∀ i j : Fin 4, i ≠ j → (eR i).1 ≠ (eR j).1 := fun i j hij h => hij (eR.injective (Subtype.ext h))
    have hneI : ∀ i j : Fin 5, i ≠ j → cI i ≠ cI j := fun i j hij h => hij (eI.injective (Subtype.ext (congrArg (Subtype.val : S6 → U) h)))
    have hcI_ne_w : ∀ j : Fin 5, wS ≠ cI j := fun j h => by
      have hv : wstar = (eI j).1 := congrArg (Subtype.val : S6 → U) h
      exact hwstarI (hv ▸ (eI j).2)
    have hfill5 : ∀ r : Fin 6, ∀ j : Fin 5, H' r (cI j) := fun r j => hfill_all r (cI j) (eI j).2 (hall_ge3 _ (eI j).2)
    refine r9_six_cycle_from_vec rX rY (eR 0).1 (eR 1).1 (eR 2).1 (eR 3).1 wS (cI 0) (cI 1) (cI 2) (cI 3) (cI 4)
      (r9_inj6 _ _ _ _ _ _ hrXY (hmemR 0).2.symm (hmemR 1).2.symm (hmemR 2).2.symm (hmemR 3).2.symm
        (hmemR 0).1.symm (hmemR 1).1.symm (hmemR 2).1.symm (hmemR 3).1.symm
        (hneR 0 1 (by decide)) (hneR 0 2 (by decide)) (hneR 0 3 (by decide))
        (hneR 1 2 (by decide)) (hneR 1 3 (by decide)) (hneR 2 3 (by decide)))
      (r9_inj6 _ _ _ _ _ _ (hcI_ne_w 0) (hcI_ne_w 1) (hcI_ne_w 2) (hcI_ne_w 3) (hcI_ne_w 4)
        (hneI 0 1 (by decide)) (hneI 0 2 (by decide)) (hneI 0 3 (by decide)) (hneI 0 4 (by decide))
        (hneI 1 2 (by decide)) (hneI 1 3 (by decide)) (hneI 1 4 (by decide))
        (hneI 2 3 (by decide)) (hneI 2 4 (by decide)) (hneI 3 4 (by decide)))
      ⟨hHsub _ _ hRXw, hHsub _ _ hRYw⟩ ⟨hfill5 rY 0, hfill5 _ 0⟩
      ⟨hfill5 _ 1, hfill5 _ 1⟩ ⟨hfill5 _ 2, hfill5 _ 2⟩
      ⟨hfill5 _ 3, hfill5 _ 3⟩ ⟨hfill5 _ 4, hfill5 rX 4⟩

/-- Case B2 of `transpose_lemma_9_points` (lines 906-912): all exterior degrees `>= 1` and some path has a common position. -/
private lemma r9_case_common_pos {U : Finset W} (hU : U.card = 9)
    {R : Fin 6 → U → Prop} (hdeg : ∀ i : Fin 6, (univ.filter (R i)).card = 5)
    (hno : ¬ HasBipCycle R 6)
    {I : Finset U} (hI_card : I.card = 5)
    (hpos : ∀ a : Fin 6, 1 ≤ ((univ.filter (R a)) \ I).card)
    (Q0 : R9AltPath R 5) (hQ0I : r9PathI Q0 = I)
    (hcom : (r9PathD R Q0 ∩ r9PathE R Q0).Nonempty) :
    False := by
  let O : Finset U := univ \ I
  have hO_card : O.card = 4 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (subset_univ _), card_univ, Fintype.card_coe, hU, hI_card]
  have hExt_eq : ∀ Q : R9AltPath R 5, r9PathI Q = I → ∀ a : Fin 6, r9ExtNbhd R Q a = (univ.filter (R a)) \ I :=
    fun Q hQI a => by simp only [r9ExtNbhd, hQI]
  obtain ⟨c0, hc0DE⟩ := hcom
  obtain ⟨_, _, _, hsumQ0⟩ := r9_pos_ext_equalities hU hdeg hno hI_card hpos Q0 hQ0I
  have hc0_pos : 1 ≤ (r9PathD R Q0 ∩ r9PathE R Q0).card := card_pos.mpr ⟨c0, hc0DE⟩
  have hQ0a_pos : 1 ≤ (r9ExtNbhd R Q0 (Q0.x 0)).card := by rw [hExt_eq Q0 hQ0I]; exact hpos _
  have hQ0b_pos : 1 ≤ (r9ExtNbhd R Q0 (Q0.x 5)).card := by rw [hExt_eq Q0 hQ0I]; exact hpos _
  have hex_Q1 : ∃ Q1 : R9AltPath R 5, r9PathI Q1 = I ∧ (r9ExtNbhd R Q1 (Q1.x 5)).card = 1 ∧
      (r9PathD R Q1 ∩ r9PathE R Q1).Nonempty := by
    by_cases hb1 : (r9ExtNbhd R Q0 (Q0.x 5)).card = 1
    · exact ⟨Q0, hQ0I, hb1, c0, hc0DE⟩
    · have ha1 : (r9ExtNbhd R Q0 (Q0.x 0)).card = 1 := by omega
      let Q1 := r9RevPath Q0
      have hQ1I : r9PathI Q1 = I := (r9RevPath_pathI Q0).trans hQ0I
      have hQ1_5 : (r9ExtNbhd R Q1 (Q1.x 5)).card = 1 := by
        have h5 : Q1.x 5 = Q0.x 0 := by dsimp only [Q1, r9RevPath]; congr 1
        rw [h5, hExt_eq Q1 hQ1I, ← hExt_eq Q0 hQ0I]; exact ha1
      obtain ⟨hc0Lt, hRc0D⟩ := (mem_filter.mp (mem_inter.mp hc0DE).1).2
      obtain ⟨hc0Gt, hRc0E⟩ := (mem_filter.mp (mem_inter.mp hc0DE).2).2
      let c1 : Fin 6 := ⟨5 - c0.val, by omega⟩
      have hc1D : c1 ∈ r9PathD R Q1 := by
        refine mem_filter.mpr ⟨mem_univ _, by dsimp only [c1]; omega, ?_⟩
        dsimp only [Q1, r9RevPath, c1]
        convert hRc0E using 2 <;> exact Fin.ext (by dsimp only; omega)
      have hc1E : c1 ∈ r9PathE R Q1 := by
        refine mem_filter.mpr ⟨mem_univ _, by dsimp only [c1]; omega, ?_⟩
        dsimp only [Q1, r9RevPath, c1]
        convert hRc0D using 2 <;> exact Fin.ext (by dsimp only; omega)
      exact ⟨Q1, hQ1I, hQ1_5, c1, mem_inter.mpr ⟨hc1D, hc1E⟩⟩
  obtain ⟨Q1, hQ1I, hQ1_5, c1, hc1DE⟩ := hex_Q1
  obtain ⟨_, heach1_Q1, _, _⟩ := r9_pos_ext_equalities hU hdeg hno hI_card hpos Q1 hQ1I
  obtain ⟨hc1Lt, hRc1⟩ := (mem_filter.mp (mem_inter.mp hc1DE).1).2
  let Q := r9RotatePath Q1 c1 5 hc1Lt hRc1 (Q1.hR 4)
  have hQI : r9PathI Q = I := (r9RotatePath_pathI Q1 c1 5 hc1Lt hRc1 (Q1.hR 4)).trans hQ1I
  have hQ0_1 : (r9ExtNbhd R Q (Q.x 0)).card = 1 := by
    rw [r9RotatePath5_x0, hExt_eq Q hQI, ← hExt_eq Q1 hQ1I]; exact heach1_Q1 c1 hc1DE
  have hQ5_1 : (r9ExtNbhd R Q (Q.x 5)).card = 1 := by
    rw [r9RotatePath5_x5, hExt_eq Q hQI, ← hExt_eq Q1 hQ1I]; exact hQ1_5
  obtain ⟨_, heach1_Q, hbi_Q, hsum_Q⟩ := r9_pos_ext_equalities hU hdeg hno hI_card hpos Q hQI
  let Dpos : Finset (Fin 6) := insert 0 (insert 5 (r9PathD R Q ∩ r9PathE R Q))
  have h0NotDE_Q : (0 : Fin 6) ∉ r9PathD R Q ∩ r9PathE R Q := by intro h; have := (mem_filter.mp (mem_inter.mp h).2).2.1; simp at this
  have h5NotDE_Q : (5 : Fin 6) ∉ r9PathD R Q ∩ r9PathE R Q := by intro h; have := (mem_filter.mp (mem_inter.mp h).1).2.1; simp at this
  have hDpos_card : Dpos.card = 4 := by
    dsimp only [Dpos]; rw [card_insert_of_notMem (by simp [h0NotDE_Q]), card_insert_of_notMem h5NotDE_Q]; omega
  have hDpos_ext1 : ∀ r ∈ Dpos, (r9ExtNbhd R Q (Q.x r)).card = 1 := by
    intro r hr; rcases mem_insert.mp hr with rfl | hr'
    · exact hQ0_1
    · rcases mem_insert.mp hr' with rfl | hr''
      · exact hQ5_1
      · exact heach1_Q r hr''
  have hex_dRow : ∀ w ∈ O, ∃ r ∈ Dpos, w ∈ r9ExtNbhd R Q (Q.x r) := fun w hw => by
    dsimp only [O] at hw; rw [← hbi_Q] at hw; exact mem_biUnion.mp hw
  have hXY_card : (univ \ Dpos).card = 2 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (subset_univ _), card_univ, Fintype.card_fin, hDpos_card]
  obtain ⟨rX, rY, hrXY_ne, hXY_eq⟩ := card_eq_two.mp hXY_card
  have hrX_notD : rX ∉ Dpos := (mem_sdiff.mp (hXY_eq.symm ▸ mem_insert_self _ _)).2
  have hrY_notD : rY ∉ Dpos := (mem_sdiff.mp (hXY_eq.symm ▸ mem_insert_of_mem (mem_singleton_self _))).2
  have hD_miss1 : ∀ r ∈ Dpos, (I.filter fun c => ¬ R (Q.x r) c).card ≤ 1 := by
    intro r hr
    have hsd := card_inter_add_card_sdiff (univ.filter (R (Q.x r))) I; rw [hdeg (Q.x r)] at hsd
    have he1 : ((univ.filter (R (Q.x r))) \ I).card = 1 := by rw [← hExt_eq Q hQI]; exact hDpos_ext1 r hr
    have hI_hit : (I.filter (R (Q.x r))).card = 4 := by
      have hEq : I.filter (R (Q.x r)) = (univ.filter (R (Q.x r))) ∩ I := by
        ext c; simp only [mem_filter, mem_inter, mem_univ, true_and]; tauto
      rw [hEq]; omega
    have hpart := Finset.card_filter_add_card_filter_not (s := I) (p := fun c => R (Q.x r) c)
    rw [hI_card, hI_hit] at hpart; omega
  let EX := r9ExtNbhd R Q (Q.x rX)
  let EY := r9ExtNbhd R Q (Q.x rY)
  have hEX_ne : EX.Nonempty := card_pos.mp (by dsimp only [EX]; rw [hExt_eq Q hQI]; exact hpos _)
  have hEY_ne : EY.Nonempty := card_pos.mp (by dsimp only [EY]; rw [hExt_eq Q hQI]; exact hpos _)
  have hclose_D4 : ∀ (d1 d2 r1 r2 : Fin 6) (c0 c1 c2 p : U),
      d1 ∈ Dpos → d2 ∈ Dpos → d1 ≠ d2 → r1 ∉ Dpos → r2 ∉ Dpos → r1 ≠ r2 →
      p ∈ I → c0 ≠ c1 → c0 ≠ c2 → c1 ≠ c2 →
      (c0 ∈ O ∨ c0 = p) → (c1 ∈ O ∨ c1 = p) → (c2 ∈ O ∨ c2 = p) →
      R (Q.x d1) c0 → R (Q.x r1) c0 → R (Q.x r1) c1 → R (Q.x r2) c1 → R (Q.x r2) c2 → R (Q.x d2) c2 →
      False := by
    intro d1 d2 r1 r2 c0 c1 c2 p hd1 hd2 hd12 hr1 hr2 hr12 hpI h01 h02 h12 hc0 hc1 hc2 e0 e1 e2 e3 e4 e5
    obtain ⟨dx, dy, hdx_inj, hdy_inj, hdxD, hdyI, hdx0, hdx3, hdad⟩ :=
      r9_four_row_path (R := fun r c => R (Q.x r) c) hDpos_card hI_card hD_miss1 hd2 hd1 hd12.symm hpI
    apply hno
    refine HasBipCycle.map Q.x id Q.hx Function.injective_id (fun _ _ h => h) ?_
    have hne_dx : ∀ i j : Fin 4, i ≠ j → dx i ≠ dx j := fun i j hij h => hij (hdx_inj h)
    have hne_dy : ∀ i j : Fin 3, i ≠ j → dy i ≠ dy j := fun i j hij h => hij (hdy_inj h)
    have hdx_ne_r1 : ∀ i : Fin 4, dx i ≠ r1 := fun i h => hr1 (h ▸ hdxD i)
    have hdx_ne_r2 : ∀ i : Fin 4, dx i ≠ r2 := fun i h => hr2 (h ▸ hdxD i)
    have hnot_dy : ∀ (c : U), (c ∈ O ∨ c = p) → ∀ j : Fin 3, dy j ≠ c := fun c hc j hEq => by
      have hj := hdyI j; rcases hc with hO | rfl
      · exact (mem_sdiff.mp hO).2 (hEq ▸ erase_subset _ _ hj)
      · exact (mem_erase.mp hj).1 hEq
    exact r9_six_cycle_from_vec (dx 0) (dx 1) (dx 2) (dx 3) r1 r2 (dy 0) (dy 1) (dy 2) c0 c1 c2
      (r9_inj6 _ _ _ _ _ _ (hne_dx 0 1 (by decide)) (hne_dx 0 2 (by decide)) (hne_dx 0 3 (by decide)) (hdx_ne_r1 0) (hdx_ne_r2 0)
        (hne_dx 1 2 (by decide)) (hne_dx 1 3 (by decide)) (hdx_ne_r1 1) (hdx_ne_r2 1)
        (hne_dx 2 3 (by decide)) (hdx_ne_r1 2) (hdx_ne_r2 2)
        (hdx_ne_r1 3) (hdx_ne_r2 3) hr12)
      (r9_inj6 _ _ _ _ _ _ (hne_dy 0 1 (by decide)) (hne_dy 0 2 (by decide)) (hnot_dy c0 hc0 0) (hnot_dy c1 hc1 0) (hnot_dy c2 hc2 0)
        (hne_dy 1 2 (by decide)) (hnot_dy c0 hc0 1) (hnot_dy c1 hc1 1) (hnot_dy c2 hc2 1)
        (hnot_dy c0 hc0 2) (hnot_dy c1 hc1 2) (hnot_dy c2 hc2 2) h01 h02 h12)
      (hdad 0) (hdad 1) (hdad 2) ⟨hdx3.symm ▸ e0, e1⟩ ⟨e2, e3⟩ ⟨e4, hdx0.symm ▸ e5⟩
  by_cases hdist_ext : ∃ w1 ∈ EX, ∃ w2 ∈ EY, w1 ≠ w2
  · obtain ⟨w1, hw1, w2, hw2, hw12⟩ := hdist_ext
    have hw1O : w1 ∈ O := mem_sdiff.mpr ⟨mem_univ _, hQI ▸ (mem_sdiff.mp hw1).2⟩
    have hw2O : w2 ∈ O := mem_sdiff.mpr ⟨mem_univ _, hQI ▸ (mem_sdiff.mp hw2).2⟩
    by_cases hshareI : ∃ p ∈ I, R (Q.x rX) p ∧ R (Q.x rY) p
    · obtain ⟨p, hpI, hRXp, hRYp⟩ := hshareI
      obtain ⟨d1, hd1, hwd1⟩ := hex_dRow w1 hw1O
      obtain ⟨d2, hd2, hwd2⟩ := hex_dRow w2 hw2O
      have hd12 : d1 ≠ d2 := by
        intro hEq; subst hEq
        obtain ⟨u0, hu0⟩ := card_eq_one.mp (hDpos_ext1 d1 hd1)
        exact hw12 ((mem_singleton.mp (hu0 ▸ hwd1)).trans (mem_singleton.mp (hu0 ▸ hwd2)).symm)
      exact hclose_D4 d1 d2 rX rY w1 p w2 p hd1 hd2 hd12 hrX_notD hrY_notD hrXY_ne hpI
        (fun h => (mem_sdiff.mp hw1O).2 (h ▸ hpI)) hw12 (fun h => (mem_sdiff.mp hw2O).2 (h ▸ hpI))
        (Or.inl hw1O) (Or.inr rfl) (Or.inl hw2O)
        (mem_filter.mp (mem_sdiff.mp hwd1).1).2 (mem_filter.mp (mem_sdiff.mp hw1).1).2
        hRXp hRYp (mem_filter.mp (mem_sdiff.mp hw2).1).2 (mem_filter.mp (mem_sdiff.mp hwd2).1).2
    · push Not at hshareI
      have hdisjI : Disjoint (I.filter (R (Q.x rX))) (I.filter (R (Q.x rY))) := by
        rw [Finset.disjoint_left]; intro p hpX hpY
        exact hshareI p (mem_filter.mp hpX).1 (mem_filter.mp hpX).2 (mem_filter.mp hpY).2
      have hI_le5 : (I.filter (R (Q.x rX))).card + (I.filter (R (Q.x rY))).card ≤ 5 := by
        rw [← card_union_of_disjoint hdisjI]
        exact (card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))).trans hI_card.le
      have hEX_add : (I.filter (R (Q.x rX))).card + EX.card = 5 := by
        have hsd := card_inter_add_card_sdiff (univ.filter (R (Q.x rX))) I; rw [hdeg] at hsd
        have hEq : I.filter (R (Q.x rX)) = (univ.filter (R (Q.x rX))) ∩ I := by ext c; simp only [mem_filter, mem_inter, mem_univ, true_and]; tauto
        rw [hEq, show EX = (univ.filter (R (Q.x rX))) \ I from hExt_eq Q hQI _]; exact hsd
      have hEY_add : (I.filter (R (Q.x rY))).card + EY.card = 5 := by
        have hsd := card_inter_add_card_sdiff (univ.filter (R (Q.x rY))) I; rw [hdeg] at hsd
        have hEq : I.filter (R (Q.x rY)) = (univ.filter (R (Q.x rY))) ∩ I := by ext c; simp only [mem_filter, mem_inter, mem_univ, true_and]; tauto
        rw [hEq, show EY = (univ.filter (R (Q.x rY))) \ I from hExt_eq Q hQI _]; exact hsd
      have hEXEY_inter : (EX ∩ EY).Nonempty := by
        rw [← card_pos]; have hcu := card_union_add_card_inter EX EY
        have hun : (EX ∪ EY).card ≤ 4 :=
          (card_le_card (union_subset
            (fun w hw => mem_sdiff.mpr ⟨mem_univ _, hQI ▸ (mem_sdiff.mp hw).2⟩)
            (fun w hw => mem_sdiff.mpr ⟨mem_univ _, hQI ▸ (mem_sdiff.mp hw).2⟩))).trans hO_card.le
        omega
      obtain ⟨wi, hwi⟩ := hEXEY_inter
      have hwiO : wi ∈ O := mem_sdiff.mpr ⟨mem_univ _, hQI ▸ (mem_sdiff.mp (mem_inter.mp hwi).1).2⟩
      have hfinish : ∀ a b : Fin 6, a ∉ Dpos → b ∉ Dpos → a ≠ b →
          (∀ p ∈ I, ¬ (R (Q.x a) p ∧ R (Q.x b) p)) →
          wi ∈ r9ExtNbhd R Q (Q.x a) → wi ∈ r9ExtNbhd R Q (Q.x b) →
          (∃ wj ∈ r9ExtNbhd R Q (Q.x a), wj ≠ wi) → False := by
        intro a b haD hbD hab hnoSh hia hib ⟨wj, hwj, hwji⟩
        have hwjO : wj ∈ O := mem_sdiff.mpr ⟨mem_univ _, hQI ▸ (mem_sdiff.mp hwj).2⟩
        obtain ⟨dj, hdjD, hwdj⟩ := hex_dRow wj hwjO
        have hb_ne0 : b ≠ 0 := fun h => hbD (h ▸ mem_insert_self _ _)
        have hb_ne5 : b ≠ 5 := fun h => hbD (h ▸ mem_insert_of_mem (mem_insert_self _ _))
        have hb_gt0 : 0 < b.val := by have := Fin.val_ne_of_ne hb_ne0; omega
        have hb_lt5 : b.val < 5 := by have := b.isLt; have := Fin.val_ne_of_ne hb_ne5; omega
        let bL : Fin 6 := ⟨b.val - 1, by omega⟩; let bR : Fin 6 := ⟨b.val + 1, by omega⟩
        have hbL_neR : bL ≠ bR := fun h => by have := congrArg Fin.val h; dsimp only [bL, bR] at this; omega
        have hEq2 : univ \ Dpos = {a, b} :=
          (eq_of_subset_of_card_le (by intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> exact mem_sdiff.mpr ⟨mem_univ _, by assumption⟩)
            (by rw [card_pair hab, hXY_card])).symm
        have hbL_D : bL ∈ Dpos := by
          by_contra hnot
          have hm : bL ∈ ({a, b} : Finset (Fin 6)) := hEq2 ▸ mem_sdiff.mpr ⟨mem_univ _, hnot⟩
          simp only [mem_insert, mem_singleton] at hm
          have hba : bL = a := hm.resolve_right (fun h => by have := congrArg Fin.val h; dsimp only [bL] at this; omega)
          have hpI : Q.y ⟨b.val - 1, by omega⟩ ∈ I := by rw [← hQI]; exact mem_image.mpr ⟨_, mem_univ _, rfl⟩
          exact hnoSh (Q.y ⟨b.val - 1, by omega⟩) hpI
            ⟨by rw [← hba]; exact Q.hL ⟨b.val - 1, by omega⟩, by convert Q.hR ⟨b.val - 1, by omega⟩ using 2 <;> exact Fin.ext (by dsimp only; omega)⟩
        have hbR_D : bR ∈ Dpos := by
          by_contra hnot
          have hm : bR ∈ ({a, b} : Finset (Fin 6)) := hEq2 ▸ mem_sdiff.mpr ⟨mem_univ _, hnot⟩
          simp only [mem_insert, mem_singleton] at hm
          have hba : bR = a := hm.resolve_right (fun h => by have := congrArg Fin.val h; dsimp only [bR] at this; omega)
          have hpI : Q.y ⟨b.val, hb_lt5⟩ ∈ I := by rw [← hQI]; exact mem_image.mpr ⟨_, mem_univ _, rfl⟩
          exact hnoSh (Q.y ⟨b.val, hb_lt5⟩) hpI
            ⟨by rw [← hba]; exact Q.hR ⟨b.val, hb_lt5⟩, Q.hL ⟨b.val, hb_lt5⟩⟩
        by_cases hLne : bL ≠ dj
        · let p := Q.y ⟨b.val - 1, by omega⟩
          have hpI : p ∈ I := hQI ▸ mem_image.mpr ⟨_, mem_univ _, rfl⟩
          have hRb : R (Q.x b) p := by convert Q.hR ⟨b.val - 1, by omega⟩ using 2 <;> exact Fin.ext (by dsimp only; omega)
          exact hclose_D4 dj bL a b wj wi p p hdjD hbL_D hLne.symm haD hbD hab hpI
            hwji (fun h => (mem_sdiff.mp hwjO).2 (h ▸ hpI)) (fun h => (mem_sdiff.mp hwiO).2 (h ▸ hpI))
            (Or.inl hwjO) (Or.inl hwiO) (Or.inr rfl)
            (mem_filter.mp (mem_sdiff.mp hwdj).1).2 (mem_filter.mp (mem_sdiff.mp hwj).1).2
            (mem_filter.mp (mem_sdiff.mp hia).1).2 (mem_filter.mp (mem_sdiff.mp hib).1).2
            hRb (Q.hL ⟨b.val - 1, by omega⟩)
        · push Not at hLne
          have hRne : bR ≠ dj := fun h => hbL_neR (hLne.trans h.symm)
          let p := Q.y ⟨b.val, hb_lt5⟩
          have hpI : p ∈ I := hQI ▸ mem_image.mpr ⟨_, mem_univ _, rfl⟩
          exact hclose_D4 dj bR a b wj wi p p hdjD hbR_D hRne.symm haD hbD hab hpI
            hwji (fun h => (mem_sdiff.mp hwjO).2 (h ▸ hpI)) (fun h => (mem_sdiff.mp hwiO).2 (h ▸ hpI))
            (Or.inl hwjO) (Or.inl hwiO) (Or.inr rfl)
            (mem_filter.mp (mem_sdiff.mp hwdj).1).2 (mem_filter.mp (mem_sdiff.mp hwj).1).2
            (mem_filter.mp (mem_sdiff.mp hia).1).2 (mem_filter.mp (mem_sdiff.mp hib).1).2
            (Q.hL ⟨b.val, hb_lt5⟩) (Q.hR ⟨b.val, hb_lt5⟩)
      by_cases hEX2 : 2 ≤ EX.card
      · obtain ⟨wj, hwj⟩ := card_pos.mp (by rw [card_erase_of_mem (mem_inter.mp hwi).1]; omega : 0 < (EX.erase wi).card)
        exact hfinish rX rY hrX_notD hrY_notD hrXY_ne (fun p hp ⟨h1, h2⟩ => hshareI p hp h1 h2)
          (mem_inter.mp hwi).1 (mem_inter.mp hwi).2 ⟨wj, (mem_erase.mp hwj).2, (mem_erase.mp hwj).1⟩
      · have hEY2 : 2 ≤ EY.card := by omega
        obtain ⟨wj, hwj⟩ := card_pos.mp (by rw [card_erase_of_mem (mem_inter.mp hwi).2]; omega : 0 < (EY.erase wi).card)
        exact hfinish rY rX hrY_notD hrX_notD hrXY_ne.symm (fun p hp ⟨h1, h2⟩ => hshareI p hp h2 h1)
          (mem_inter.mp hwi).2 (mem_inter.mp hwi).1 ⟨wj, (mem_erase.mp hwj).2, (mem_erase.mp hwj).1⟩
  · push Not at hdist_ext
    obtain ⟨wstar, hwX⟩ := hEX_ne; obtain ⟨w2, hwY⟩ := hEY_ne
    have hw2eq : wstar = w2 := hdist_ext wstar hwX w2 hwY
    subst hw2eq
    have hEX_eq : EX = {wstar} := eq_singleton_iff_unique_mem.mpr ⟨hwX, fun w hw => hdist_ext w hw wstar hwY⟩
    have hEY_eq : EY = {wstar} := eq_singleton_iff_unique_mem.mpr ⟨hwY, fun w hw => (hdist_ext wstar hwX w hw).symm⟩
    have hwstarO : wstar ∈ O := mem_sdiff.mpr ⟨mem_univ _, hQI ▸ (mem_sdiff.mp hwX).2⟩
    obtain ⟨rD, hrDD, hwrD⟩ := hex_dRow wstar hwstarO
    have hall_deg4 : ∀ r : Fin 6, (I.filter (R (Q.x r))).card = 4 := by
      intro r
      have hext1 : (r9ExtNbhd R Q (Q.x r)).card = 1 := by
        by_cases hrD : r ∈ Dpos
        · exact hDpos_ext1 r hrD
        · have hm : r ∈ univ \ Dpos := mem_sdiff.mpr ⟨mem_univ _, hrD⟩
          rw [hXY_eq, mem_insert, mem_singleton] at hm
          rcases hm with rfl | rfl
          · change EX.card = 1; rw [hEX_eq, card_singleton]
          · change EY.card = 1; rw [hEY_eq, card_singleton]
      have hsd := card_inter_add_card_sdiff (univ.filter (R (Q.x r))) I; rw [hdeg] at hsd
      have hEq : I.filter (R (Q.x r)) = (univ.filter (R (Q.x r))) ∩ I := by ext c; simp only [mem_filter, mem_inter, mem_univ, true_and]; tauto
      rw [hEq]; rw [hExt_eq Q hQI] at hext1; omega
    have hI_deg2 : ∀ c ∈ I, 2 ≤ (univ.filter fun r : Fin 6 => R (Q.x r) c).card := by
      intro c hc; rw [← hQI] at hc; obtain ⟨k, _, rfl⟩ := mem_image.mp hc
      have hne : (⟨k.val, by omega⟩ : Fin 6) ≠ ⟨k.val + 1, by omega⟩ := fun h => by
        have := congrArg Fin.val h; dsimp only at this; omega
      have hsub : ({⟨k.val, by omega⟩, ⟨k.val + 1, by omega⟩} : Finset (Fin 6)) ⊆
          univ.filter fun r : Fin 6 => R (Q.x r) (Q.y k) := by
        intro r hr; simp only [mem_insert, mem_singleton] at hr; rcases hr with rfl | rfl
        · exact mem_filter.mpr ⟨mem_univ _, Q.hL k⟩
        · exact mem_filter.mpr ⟨mem_univ _, Q.hR k⟩
      calc 2 = _ := (card_pair hne).symm
        _ ≤ _ := card_le_card hsub
    exact r9_caseB2c_closure_c12 Q hno hI_card (mem_sdiff.mp hwstarO).2 hrXY_ne
      (fun h => hrX_notD (h ▸ hrDD)) (fun h => hrY_notD (h ▸ hrDD))
      (mem_filter.mp (mem_sdiff.mp hwX).1).2 (mem_filter.mp (mem_sdiff.mp hwY).1).2
      (mem_filter.mp (mem_sdiff.mp hwrD).1).2 hall_deg4 hI_deg2

/-- Case B1 of `transpose_lemma_9_points` (line 904): no spanning path with `I` has a common position -> exact Split! -/
private lemma r9_case_no_common_pos {U : Finset W} (hU : U.card = 9)
    {R : Fin 6 → U → Prop} (hdeg : ∀ i : Fin 6, (univ.filter (R i)).card = 5)
    (hno : ¬ HasBipCycle R 6) (P0 : R9AltPath R 5)
    (hpos : ∀ a : Fin 6, 1 ≤ ((univ.filter (R a)) \ r9PathI P0).card)
    (hcom : ∀ Q : R9AltPath R 5, r9PathI Q = r9PathI P0 → r9PathD R Q ∩ r9PathE R Q = ∅) :
    ∃ (P1U P2U : Finset U) (w0U : U),
      P1U.card = 4 ∧ P2U.card = 4 ∧ Disjoint P1U P2U ∧ w0U ∉ P1U ∧ w0U ∉ P2U ∧
      (∀ i : Fin 6, univ.filter (R i) = insert w0U P1U ∨ univ.filter (R i) = insert w0U P2U) ∧
      2 ≤ (univ.filter fun i : Fin 6 => univ.filter (R i) = insert w0U P1U).card ∧
      2 ≤ (univ.filter fun i : Fin 6 => univ.filter (R i) = insert w0U P2U).card := by
  let I : Finset U := r9PathI P0
  let O : Finset U := univ \ I
  have hI_card : I.card = 5 := by dsimp only [I, r9PathI]; rw [card_image_of_injective _ P0.hy, card_univ, Fintype.card_fin]
  have hx_bij : Function.Bijective P0.x := (Fintype.bijective_iff_injective_and_card P0.x).mpr ⟨P0.hx, by simp⟩
  have hExt_eq : ∀ Q : R9AltPath R 5, r9PathI Q = I → ∀ a : Fin 6, r9ExtNbhd R Q a = (univ.filter (R a)) \ I :=
    fun Q hQI a => by simp only [r9ExtNbhd, hQI]
  have hno_close5 : ∀ Q : R9AltPath R 5, Disjoint (r9ExtNbhd R Q (Q.x 0)) (r9ExtNbhd R Q (Q.x 5)) := fun Q => by
    rw [Finset.disjoint_left]; intro w hw0 hw5
    exact hno ((r9Path_close_cycle Q w (mem_sdiff.mp hw0).2 (mem_filter.mp (mem_sdiff.mp hw0).1).2
      (mem_filter.mp (mem_sdiff.mp hw5).1).2).map Q.x id Q.hx Function.injective_id fun _ _ h => h)
  let A := r9ExtNbhd R P0 (P0.x 0)
  let B := r9ExtNbhd R P0 (P0.x 5)
  let a := A.card
  let b := B.card
  obtain ⟨huniv0, _, hbi0, hsum0⟩ := r9_pos_ext_equalities hU hdeg hno hI_card hpos P0 rfl
  have hDE0 : r9PathD R P0 ∩ r9PathE R P0 = ∅ := hcom P0 rfl
  have hab4 : a + b = 4 := by rw [hDE0, card_empty] at hsum0; exact hsum0
  have ha_pos : 1 ≤ a := by dsimp only [a, A]; rw [hExt_eq P0 rfl]; exact hpos _
  have hb_pos : 1 ≤ b := by dsimp only [b, B]; rw [hExt_eq P0 rfl]; exact hpos _
  have hAB_disj : Disjoint A B := hno_close5 P0
  have hAB_un : A ∪ B = O := by rw [hDE0] at hbi0; simpa [A, B, O] using hbi0
  have hQ_part : ∀ Q : R9AltPath R 5, r9PathI Q = I →
      r9ExtNbhd R Q (Q.x 0) ∪ r9ExtNbhd R Q (Q.x 5) = O ∧
      Disjoint (r9ExtNbhd R Q (Q.x 0)) (r9ExtNbhd R Q (Q.x 5)) := fun Q hQI => by
    obtain ⟨_, _, hbiQ, _⟩ := r9_pos_ext_equalities hU hdeg hno hI_card hpos Q hQI
    rw [hcom Q hQI] at hbiQ; exact ⟨by simpa [O] using hbiQ, hno_close5 Q⟩
  have hQ_ext_D : ∀ Q : R9AltPath R 5, r9PathI Q = I →
      r9ExtNbhd R Q (Q.x 0) = A → r9ExtNbhd R Q (Q.x 5) = B →
      ∀ i ∈ r9PathD R Q, r9ExtNbhd R Q (Q.x i) = A := by
    intro Q hQI _ hQB i hi; obtain ⟨hiLt, hRi⟩ := (mem_filter.mp hi).2
    let Q' := r9RotatePath Q i 5 hiLt hRi (Q.hR 4)
    have hQ'I : r9PathI Q' = I := (r9RotatePath_pathI Q i 5 hiLt hRi (Q.hR 4)).trans hQI
    obtain ⟨hQ'un, hQ'disj⟩ := hQ_part Q' hQ'I
    have h1 : r9ExtNbhd R Q' (Q'.x 0) = r9ExtNbhd R Q (Q.x i) := by rw [r9RotatePath5_x0, hExt_eq Q' hQ'I, ← hExt_eq Q hQI]
    have h2 : r9ExtNbhd R Q' (Q'.x 5) = B := by rw [r9RotatePath5_x5, hExt_eq Q' hQ'I, ← hExt_eq Q hQI]; exact hQB
    rw [h1, h2] at hQ'un hQ'disj
    ext w; constructor
    · intro hw; exact (mem_union.mp (hAB_un.symm ▸ (hQ'un ▸ mem_union_left _ hw))).resolve_right (Finset.disjoint_left.mp hQ'disj hw)
    · intro hw; exact (mem_union.mp (hQ'un.symm ▸ (hAB_un ▸ mem_union_left _ hw))).resolve_right (Finset.disjoint_left.mp hAB_disj hw)
  have hQ_ext_E : ∀ Q : R9AltPath R 5, r9PathI Q = I →
      r9ExtNbhd R Q (Q.x 0) = A → r9ExtNbhd R Q (Q.x 5) = B →
      ∀ j ∈ r9PathE R Q, r9ExtNbhd R Q (Q.x j) = B := by
    intro Q hQI hQA _ j hj; obtain ⟨hjGt, hRj⟩ := (mem_filter.mp hj).2
    let Q' := r9RotatePath Q 0 j hjGt (Q.hL 0) hRj
    have hQ'I : r9PathI Q' = I := (r9RotatePath_pathI Q 0 j hjGt (Q.hL 0) hRj).trans hQI
    obtain ⟨hQ'un, hQ'disj⟩ := hQ_part Q' hQ'I
    have h1 : r9ExtNbhd R Q' (Q'.x 0) = A := by rw [r9RotatePath5_x0, hExt_eq Q' hQ'I, ← hExt_eq Q hQI]; exact hQA
    have h2 : r9ExtNbhd R Q' (Q'.x 5) = r9ExtNbhd R Q (Q.x j) := by rw [r9RotatePath5_x5, hExt_eq Q' hQ'I, ← hExt_eq Q hQI]
    rw [h1, h2] at hQ'un hQ'disj
    ext w; constructor
    · intro hw; exact (mem_union.mp (hAB_un.symm ▸ (hQ'un ▸ mem_union_right _ hw))).resolve_left (Finset.disjoint_right.mp hQ'disj hw)
    · intro hw; exact (mem_union.mp (hQ'un.symm ▸ (hAB_un ▸ mem_union_right _ hw))).resolve_left (Finset.disjoint_right.mp hAB_disj hw)
  have hExt_D : ∀ i ∈ r9PathD R P0, r9ExtNbhd R P0 (P0.x i) = A := hQ_ext_D P0 rfl rfl rfl
  have hExt_E : ∀ j ∈ r9PathE R P0, r9ExtNbhd R P0 (P0.x j) = B := hQ_ext_E P0 rfl rfl rfl
  have hAB_ne : A ≠ B := fun h => by
    obtain ⟨w, hw⟩ := card_pos.mp (by omega : 0 < A.card)
    exact Finset.disjoint_left.mp hAB_disj hw (h ▸ hw)
  have hDQ_iff : ∀ Q : R9AltPath R 5, r9PathI Q = I →
      r9ExtNbhd R Q (Q.x 0) = A → r9ExtNbhd R Q (Q.x 5) = B →
      ∀ r : Fin 6, r ∈ r9PathD R Q ↔ r9ExtNbhd R Q (Q.x r) = A := by
    intro Q hQI hQA hQB r
    obtain ⟨hunQ, _, _, _⟩ := r9_pos_ext_equalities hU hdeg hno hI_card hpos Q hQI
    constructor
    · exact hQ_ext_D Q hQI hQA hQB r
    · intro hEq
      rcases mem_union.mp (hunQ.symm ▸ mem_univ r) with hrD | hrE
      · exact hrD
      · exact (hAB_ne (hEq.symm.trans (hQ_ext_E Q hQI hQA hQB r hrE))).elim
  have hD_before_E : ∀ i ∈ r9PathD R P0, ∀ j ∈ r9PathE R P0, i.val < j.val := by
    by_contra hnot; push Not at hnot
    have hE_ne : (r9PathE R P0).Nonempty := ⟨5, mem_filter.mpr ⟨mem_univ _, by decide, P0.hR 4⟩⟩
    let jmin := (r9PathE R P0).min' hE_ne
    have hjminE : jmin ∈ r9PathE R P0 := min'_mem _ hE_ne
    obtain ⟨i0, hi0D, j0, hj0E, hji⟩ := hnot
    have hjmin_le : jmin.val ≤ j0.val := min'_le _ j0 hj0E
    have hjmin_lt_i0 : jmin.val < i0.val := by
      by_contra hge
      have hEq : jmin = i0 := Fin.ext (by omega)
      have hmem : jmin ∈ r9PathD R P0 ∩ r9PathE R P0 := mem_inter.mpr ⟨hEq ▸ hi0D, hjminE⟩
      rw [hDE0] at hmem; exact notMem_empty _ hmem
    obtain ⟨hjminGt, hRjmin⟩ := (mem_filter.mp hjminE).2
    obtain ⟨hi0Lt, hRi0⟩ := (mem_filter.mp hi0D).2
    let jm1 : Fin 6 := ⟨jmin.val - 1, by omega⟩
    have hjm1_notE : jm1 ∉ r9PathE R P0 := fun h => by
      have := min'_le _ jm1 h; change jmin.val ≤ jmin.val - 1 at this; omega
    have hjm1D : jm1 ∈ r9PathD R P0 := (mem_union.mp (huniv0.symm ▸ mem_univ jm1)).resolve_right hjm1_notE
    let Q := r9RotatePath P0 i0 5 hi0Lt hRi0 (P0.hR 4)
    have hQI : r9PathI Q = I := r9RotatePath_pathI P0 i0 5 hi0Lt hRi0 (P0.hR 4)
    have hQA : r9ExtNbhd R Q (Q.x 0) = A := by rw [r9RotatePath5_x0, hExt_eq Q hQI, ← hExt_eq P0 rfl]; exact hExt_D i0 hi0D
    have hQB : r9ExtNbhd R Q (Q.x 5) = B := by rw [r9RotatePath5_x5, hExt_eq Q hQI, ← hExt_eq P0 rfl]
    let pos : Fin 6 := ⟨i0.val - jmin.val + 1, by omega⟩
    have hQpos : Q.x pos = P0.x jm1 := by
      dsimp only [Q, r9RotatePath, r9RotX, pos, jm1]
      rw [dite_eq_left (by omega : i0.val - jmin.val + 1 ≤ i0.val)]
      congr 1; apply Fin.ext; dsimp only; omega
    have hpos_in_E : pos ∈ r9PathE R Q := by
      refine mem_filter.mpr ⟨mem_univ _, by dsimp only [pos]; omega, ?_⟩
      have hQ5 : Q.x 5 = P0.x 5 := r9RotatePath5_x5 P0 i0 5 hi0Lt hRi0 (P0.hR 4)
      have hQy : Q.y ⟨pos.val - 1, by omega⟩ = P0.y ⟨jmin.val - 1, by omega⟩ := by
        dsimp only [Q, r9RotatePath, r9RotY, pos]
        rw [dite_eq_left (by omega : i0.val - jmin.val + 1 - 1 < i0.val)]
        congr 1; apply Fin.ext; dsimp only; omega
      change R (Q.x 5) _; rw [hQ5, hQy]; exact hRjmin
    have hpos_in_D : pos ∈ r9PathD R Q := (hDQ_iff Q hQI hQA hQB pos).mpr (by
      rw [hQpos, hExt_eq Q hQI, ← hExt_eq P0 rfl]; exact hExt_D jm1 hjm1D)
    have hmem : pos ∈ r9PathD R Q ∩ r9PathE R Q := mem_inter.mpr ⟨hpos_in_D, hpos_in_E⟩
    rw [hcom Q hQI] at hmem; exact notMem_empty _ hmem
  obtain ⟨_, hD_card0, hE_card0, _, _⟩ := r9_path_disj_and_bounds5 hU hdeg hno P0
  have hD_sz : (r9PathD R P0).card = b + 1 := by change (r9PathD R P0).card + a = 5 at hD_card0; omega
  have hE_sz : (r9PathE R P0).card = a + 1 := by change (r9PathE R P0).card + b = 5 at hE_card0; omega
  have hD_seg : ∀ r : Fin 6, r ∈ r9PathD R P0 ↔ r.val ≤ b := by
    intro r; constructor
    · intro hr; by_contra hgt
      have hsub : r9PathE R P0 ⊆ univ.filter fun j : Fin 6 => r.val < j.val :=
        fun j hj => mem_filter.mpr ⟨mem_univ _, hD_before_E r hr j hj⟩
      have hle := card_le_card hsub
      have hfilt_le : (univ.filter fun j : Fin 6 => r.val < j.val).card ≤ 5 - r.val := by
        have hbij : (univ.filter fun j : Fin 6 => r.val < j.val).card = (Finset.Ioo r.val 6).card := by
          refine card_bij (fun j _ => j.val) (fun j hj => mem_Ioo.mpr ⟨(mem_filter.mp hj).2, j.isLt⟩)
            (fun _ _ _ _ h => Fin.ext h)
            (fun n hn => ⟨⟨n, (mem_Ioo.mp hn).2⟩, mem_filter.mpr ⟨mem_univ _, (mem_Ioo.mp hn).1⟩, rfl⟩)
        rw [hbij, Nat.card_Ioo]; omega
      omega
    · intro hle; by_contra hnotD
      have hrE : r ∈ r9PathE R P0 := (mem_union.mp (huniv0.symm ▸ mem_univ r)).resolve_left hnotD
      have hsub : r9PathD R P0 ⊆ univ.filter fun i : Fin 6 => i.val < r.val :=
        fun i hi => mem_filter.mpr ⟨mem_univ _, hD_before_E i hi r hrE⟩
      have hle2 := card_le_card hsub
      have hfilt_le : (univ.filter fun i : Fin 6 => i.val < r.val).card ≤ r.val := by
        have hbij : (univ.filter fun i : Fin 6 => i.val < r.val).card = (Finset.range r.val).card := by
          refine card_bij (fun i _ => i.val) (fun i hi => mem_range.mpr (mem_filter.mp hi).2)
            (fun _ _ _ _ h => Fin.ext h)
            (fun n hn => ⟨⟨n, by have := mem_range.mp hn; have := r.isLt; omega⟩, mem_filter.mpr ⟨mem_univ _, mem_range.mp hn⟩, rfl⟩)
        rw [hbij, card_range]
      omega
  have hE_seg : ∀ r : Fin 6, r ∈ r9PathE R P0 ↔ b + 1 ≤ r.val := by
    intro r; constructor
    · intro hr; by_contra hlt
      have hmem : r ∈ r9PathD R P0 ∩ r9PathE R P0 := mem_inter.mpr ⟨(hD_seg r).mpr (by omega), hr⟩
      rw [hDE0] at hmem; exact notMem_empty _ hmem
    · intro hge; exact (mem_union.mp (huniv0.symm ▸ mem_univ r)).resolve_left (fun h => by have := (hD_seg r).mp h; omega)
  let w0U : U := P0.y ⟨b, by omega⟩
  let I1 : Finset U := (univ.filter fun k : Fin 5 => k.val < b).image P0.y
  let I2 : Finset U := (univ.filter fun k : Fin 5 => b < k.val).image P0.y
  let P1U : Finset U := A ∪ I1
  let P2U : Finset U := B ∪ I2
  have hD_exact : ∀ i ∈ r9PathD R P0, univ.filter (R (P0.x i)) = insert w0U P1U := by
    intro i hi; obtain ⟨hiLt, hRi⟩ := (mem_filter.mp hi).2; have hib : i.val ≤ b := (hD_seg i).mp hi
    let Q := r9RotatePath P0 i 5 hiLt hRi (P0.hR 4)
    have hQI : r9PathI Q = I := r9RotatePath_pathI P0 i 5 hiLt hRi (P0.hR 4)
    have hQA : r9ExtNbhd R Q (Q.x 0) = A := by rw [r9RotatePath5_x0, hExt_eq Q hQI, ← hExt_eq P0 rfl]; exact hExt_D i hi
    have hQB : r9ExtNbhd R Q (Q.x 5) = B := by rw [r9RotatePath5_x5, hExt_eq Q hQI, ← hExt_eq P0 rfl]
    have hDQ_seg : ∀ r : Fin 6, r ∈ r9PathD R Q ↔ r.val ≤ b := by
      intro r; rw [hDQ_iff Q hQI hQA hQB r]
      have hsame : r9ExtNbhd R Q (Q.x r) = r9ExtNbhd R P0 (Q.x r) := by rw [hExt_eq Q hQI, ← hExt_eq P0 rfl]
      rw [hsame]; dsimp only [Q, r9RotatePath, r9RotX]
      by_cases h1 : r.val ≤ i.val
      · rw [dite_eq_left h1, hExt_D _ ((hD_seg _).mpr (by dsimp only; omega))]
        exact ⟨fun _ => by omega, fun _ => rfl⟩
      · rw [dite_eq_right h1]
        by_cases h2 : r.val < (5 : Fin 6).val
        · rw [dite_eq_left h2]
          constructor
          · intro hA; by_contra hgt; exact hAB_ne (hA.symm.trans (hExt_E r ((hE_seg r).mpr (by omega))))
          · intro hle; exact hExt_D r ((hD_seg r).mpr hle)
        · rw [dite_eq_right h2]
          have hr5 : (⟨5 + (5 : Fin 6).val - r.val, by omega⟩ : Fin 6) = 5 := Fin.ext (by dsimp only; have := r.isLt; omega)
          rw [hr5]; exact ⟨fun hBA => (hAB_ne hBA.symm).elim, fun hle => by have := r.isLt; change ¬ (r.val < 5) at h2; omega⟩
    ext u; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_union, P1U, I1, mem_image, w0U]
    by_cases huI : u ∈ I
    · rw [← hQI] at huI; obtain ⟨k, _, rfl⟩ := mem_image.mp huI
      have hQ0 : Q.x 0 = P0.x i := r9RotatePath5_x0 P0 i 5 hiLt hRi (P0.hR 4)
      have hR_iff : R (P0.x i) (Q.y k) ↔ k.val ≤ b := by
        rw [← hQ0]
        have h1 : (⟨k.val, by omega⟩ : Fin 6) ∈ r9PathD R Q ↔ R (Q.x 0) (Q.y k) := by simp [r9PathD, k.isLt]
        rw [← h1, hDQ_seg]
      rw [hR_iff]
      have hrot_le : k.val ≤ b ↔ (r9RotY 5 i.val 5 (by omega) (le_refl 5) k).val ≤ b := by
        dsimp only [r9RotY]; by_cases h1 : k.val < i.val
        · rw [dite_eq_left h1]; dsimp only; omega
        · rw [dite_eq_right h1, dite_eq_left k.isLt]
      rw [hrot_le]; constructor
      · intro hle; by_cases hEqb : (r9RotY 5 i.val 5 (by omega) (le_refl 5) k).val = b
        · left; dsimp only [Q, r9RotatePath]; congr 1; exact Fin.ext hEqb
        · right; right; exact ⟨r9RotY 5 i.val 5 (by omega) (le_refl 5) k, by omega, rfl⟩
      · rintro (hEq | hA | ⟨k', hk', hEq⟩)
        · have hEq' : P0.y (r9RotY 5 i.val 5 (by omega) (le_refl 5) k) = P0.y ⟨b, by omega⟩ := hEq
          have := congrArg Fin.val (P0.hy hEq'); dsimp only at this; omega
        · exact ((mem_sdiff.mp hA).2 (show Q.y k ∈ I by rw [← hQI]; exact mem_image.mpr ⟨k, mem_univ _, rfl⟩)).elim
        · have hEq' : P0.y (r9RotY 5 i.val 5 (by omega) (le_refl 5) k) = P0.y k' := hEq.symm
          have := congrArg Fin.val (P0.hy hEq'); omega
    · have hnotI1 : ¬ ∃ k : Fin 5, k.val < b ∧ P0.y k = u := by rintro ⟨k, _, rfl⟩; exact huI (mem_image.mpr ⟨k, mem_univ _, rfl⟩)
      have hnotw0 : u ≠ P0.y ⟨b, by omega⟩ := fun h => huI (h ▸ mem_image.mpr ⟨_, mem_univ _, rfl⟩)
      simp only [hnotw0, hnotI1, false_or, or_false]
      have hmemA : u ∈ A ↔ u ∈ r9ExtNbhd R P0 (P0.x i) := by rw [hExt_D i hi]
      rw [hmemA, hExt_eq P0 rfl, mem_sdiff, mem_filter]
      exact ⟨fun hR => ⟨⟨mem_univ _, hR⟩, huI⟩, fun h => h.1.2⟩
  have hE_exact : ∀ j ∈ r9PathE R P0, univ.filter (R (P0.x j)) = insert w0U P2U := by
    intro j hj; obtain ⟨hjGt, hRj⟩ := (mem_filter.mp hj).2; have hjb : b + 1 ≤ j.val := (hE_seg j).mp hj
    let Q := r9RotatePath P0 0 j hjGt (P0.hL 0) hRj
    have hQI : r9PathI Q = I := r9RotatePath_pathI P0 0 j hjGt (P0.hL 0) hRj
    have hQA : r9ExtNbhd R Q (Q.x 0) = A := by rw [r9RotatePath5_x0, hExt_eq Q hQI, ← hExt_eq P0 rfl]
    have hQB : r9ExtNbhd R Q (Q.x 5) = B := by rw [r9RotatePath5_x5, hExt_eq Q hQI, ← hExt_eq P0 rfl]; exact hExt_E j hj
    obtain ⟨hunQ, _, _, _⟩ := r9_pos_ext_equalities hU hdeg hno hI_card hpos Q hQI
    have hEQ_seg : ∀ r : Fin 6, r ∈ r9PathE R Q ↔ b + 1 ≤ r.val := by
      intro r
      have hnot_iff : r ∈ r9PathE R Q ↔ r ∉ r9PathD R Q := by
        constructor
        · intro hE hD; have hm : r ∈ r9PathD R Q ∩ r9PathE R Q := mem_inter.mpr ⟨hD, hE⟩
          rw [hcom Q hQI] at hm; exact notMem_empty _ hm
        · intro hnotD; exact (mem_union.mp (hunQ.symm ▸ mem_univ r)).resolve_left hnotD
      rw [hnot_iff, hDQ_iff Q hQI hQA hQB r]
      have hsame : r9ExtNbhd R Q (Q.x r) = r9ExtNbhd R P0 (Q.x r) := by rw [hExt_eq Q hQI, ← hExt_eq P0 rfl]
      rw [hsame]; dsimp only [Q, r9RotatePath, r9RotX]
      by_cases h0 : r.val ≤ (0 : Fin 6).val
      · rw [dite_eq_left h0]
        have hr0 : (⟨(0 : Fin 6).val - r.val, by omega⟩ : Fin 6) = 0 := Fin.ext (by dsimp only; omega)
        rw [hr0]; exact ⟨fun h => (h rfl).elim, fun h => by change r.val ≤ 0 at h0; omega⟩
      · rw [dite_eq_right h0]
        by_cases h1 : r.val < j.val
        · rw [dite_eq_left h1]
          constructor
          · intro hneA; by_contra hlt; exact hneA (hExt_D r ((hD_seg r).mpr (by omega)))
          · intro hge hA; exact hAB_ne (hA.symm.trans (hExt_E r ((hE_seg r).mpr hge)))
        · rw [dite_eq_right h1]
          have hB := hExt_E ⟨5 + j.val - r.val, by have := r.isLt; omega⟩ ((hE_seg _).mpr (by dsimp only; have := r.isLt; omega))
          exact ⟨fun _ => by omega, fun _ hA => hAB_ne (hA.symm.trans hB)⟩
    ext u; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_union, P2U, I2, mem_image, w0U]
    by_cases huI : u ∈ I
    · rw [← hQI] at huI; obtain ⟨k, _, rfl⟩ := mem_image.mp huI
      have hQ5 : Q.x 5 = P0.x j := r9RotatePath5_x5 P0 0 j hjGt (P0.hL 0) hRj
      have hR_iff : R (P0.x j) (Q.y k) ↔ b ≤ k.val := by
        rw [← hQ5]
        have h1 : (⟨k.val + 1, by omega⟩ : Fin 6) ∈ r9PathE R Q ↔ R (Q.x 5) (Q.y k) := by
          simp only [r9PathE, mem_filter, mem_univ, true_and]
          exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨Nat.succ_pos k.val, h⟩⟩
        rw [← h1, hEQ_seg]; dsimp only; omega
      rw [hR_iff]
      have hrot_ge : b ≤ k.val ↔ b ≤ (r9RotY 5 0 j.val (Nat.zero_le _) (by omega) k).val := by
        dsimp only [r9RotY]; rw [dite_eq_right (by omega : ¬ (k.val < 0))]
        by_cases h1 : k.val < j.val
        · rw [dite_eq_left h1]
        · rw [dite_eq_right h1]; dsimp only; have := k.isLt; omega
      rw [hrot_ge]; constructor
      · intro hge; by_cases hEqb : (r9RotY 5 0 j.val (Nat.zero_le _) (by omega) k).val = b
        · left; dsimp only [Q, r9RotatePath]; congr 1; exact Fin.ext hEqb
        · right; right; exact ⟨r9RotY 5 0 j.val (Nat.zero_le _) (by omega) k, by omega, rfl⟩
      · rintro (hEq | hB | ⟨k', hk', hEq⟩)
        · have hEq' : P0.y (r9RotY 5 0 j.val (Nat.zero_le _) (by omega) k) = P0.y ⟨b, by omega⟩ := hEq
          have := congrArg Fin.val (P0.hy hEq'); dsimp only at this; omega
        · exact ((mem_sdiff.mp hB).2 (show Q.y k ∈ I by rw [← hQI]; exact mem_image.mpr ⟨k, mem_univ _, rfl⟩)).elim
        · have hEq' : P0.y (r9RotY 5 0 j.val (Nat.zero_le _) (by omega) k) = P0.y k' := hEq.symm
          have := congrArg Fin.val (P0.hy hEq'); omega
    · have hnotI2 : ¬ ∃ k : Fin 5, b < k.val ∧ P0.y k = u := by rintro ⟨k, _, rfl⟩; exact huI (mem_image.mpr ⟨k, mem_univ _, rfl⟩)
      have hnotw0 : u ≠ P0.y ⟨b, by omega⟩ := fun h => huI (h ▸ mem_image.mpr ⟨_, mem_univ _, rfl⟩)
      simp only [hnotw0, hnotI2, false_or, or_false]
      have hmemB : u ∈ B ↔ u ∈ r9ExtNbhd R P0 (P0.x j) := by rw [hExt_E j hj]
      rw [hmemB, hExt_eq P0 rfl, mem_sdiff, mem_filter]
      exact ⟨fun hR => ⟨⟨mem_univ _, hR⟩, huI⟩, fun h => h.1.2⟩
  have hI1_card : I1.card = b := by
    rw [card_image_of_injective _ P0.hy]
    have hbij : (univ.filter fun k : Fin 5 => k.val < b).card = (Finset.range b).card := by
      refine card_bij (fun k _ => k.val) (fun k hk => mem_range.mpr (mem_filter.mp hk).2)
        (fun _ _ _ _ h => Fin.ext h)
        (fun n hn => ⟨⟨n, by have := mem_range.mp hn; omega⟩, mem_filter.mpr ⟨mem_univ _, mem_range.mp hn⟩, rfl⟩)
    rw [hbij, card_range]
  have hI2_card : I2.card = a := by
    rw [card_image_of_injective _ P0.hy]
    have hbij : (univ.filter fun k : Fin 5 => b < k.val).card = (Finset.Ioo b 5).card := by
      refine card_bij (fun k _ => k.val) (fun k hk => mem_Ioo.mpr ⟨(mem_filter.mp hk).2, k.isLt⟩)
        (fun _ _ _ _ h => Fin.ext h)
        (fun n hn => ⟨⟨n, (mem_Ioo.mp hn).2⟩, mem_filter.mpr ⟨mem_univ _, (mem_Ioo.mp hn).1⟩, rfl⟩)
    rw [hbij, Nat.card_Ioo]; omega
  have hA_disj_I1 : Disjoint A I1 := by
    rw [Finset.disjoint_left]; intro u huA hu1; obtain ⟨k, _, rfl⟩ := mem_image.mp hu1
    exact (mem_sdiff.mp huA).2 (mem_image.mpr ⟨k, mem_univ _, rfl⟩)
  have hB_disj_I2 : Disjoint B I2 := by
    rw [Finset.disjoint_left]; intro u huB hu2; obtain ⟨k, _, rfl⟩ := mem_image.mp hu2
    exact (mem_sdiff.mp huB).2 (mem_image.mpr ⟨k, mem_univ _, rfl⟩)
  have hP1U_card : P1U.card = 4 := by rw [card_union_of_disjoint hA_disj_I1, hI1_card]; exact hab4
  have hP2U_card : P2U.card = 4 := by rw [card_union_of_disjoint hB_disj_I2, hI2_card]; omega
  have hP12U_disj : Disjoint P1U P2U := by
    rw [Finset.disjoint_left]; intro u hu1 hu2
    rcases mem_union.mp hu1 with hA | hI1 <;> rcases mem_union.mp hu2 with hB | hI2
    · exact Finset.disjoint_left.mp hAB_disj hA hB
    · obtain ⟨k, _, rfl⟩ := mem_image.mp hI2; exact (mem_sdiff.mp hA).2 (mem_image.mpr ⟨k, mem_univ _, rfl⟩)
    · obtain ⟨k, _, rfl⟩ := mem_image.mp hI1; exact (mem_sdiff.mp hB).2 (mem_image.mpr ⟨k, mem_univ _, rfl⟩)
    · obtain ⟨k1, hk1, rfl⟩ := mem_image.mp hI1; obtain ⟨k2, hk2, hEq⟩ := mem_image.mp hI2
      have := congrArg Fin.val (P0.hy hEq)
      have := (mem_filter.mp hk1).2; have := (mem_filter.mp hk2).2; omega
  have hw0U_not1 : w0U ∉ P1U := by
    intro h; rcases mem_union.mp h with hA | hI1
    · exact (mem_sdiff.mp hA).2 (mem_image.mpr ⟨_, mem_univ _, rfl⟩)
    · obtain ⟨k, hk, hEq⟩ := mem_image.mp hI1
      have := congrArg Fin.val (P0.hy hEq); dsimp only at this; have := (mem_filter.mp hk).2; omega
  have hw0U_not2 : w0U ∉ P2U := by
    intro h; rcases mem_union.mp h with hB | hI2
    · exact (mem_sdiff.mp hB).2 (mem_image.mpr ⟨_, mem_univ _, rfl⟩)
    · obtain ⟨k, hk, hEq⟩ := mem_image.mp hI2
      have := congrArg Fin.val (P0.hy hEq); dsimp only at this; have := (mem_filter.mp hk).2; omega
  refine ⟨P1U, P2U, w0U, hP1U_card, hP2U_card, hP12U_disj, hw0U_not1, hw0U_not2, ?_, ?_, ?_⟩
  · intro i; obtain ⟨r, rfl⟩ := hx_bij.2 i
    rcases mem_union.mp (huniv0.symm ▸ mem_univ r) with hrD | hrE
    · exact Or.inl (hD_exact r hrD)
    · exact Or.inr (hE_exact r hrE)
  · have hle : (r9PathD R P0).card ≤ (univ.filter fun i : Fin 6 => univ.filter (R i) = insert w0U P1U).card :=
      card_le_card_of_injOn P0.x (fun r hr => mem_filter.mpr ⟨mem_univ _, hD_exact r hr⟩) (fun _ _ _ _ h => P0.hx h)
    omega
  · have hle : (r9PathE R P0).card ≤ (univ.filter fun i : Fin 6 => univ.filter (R i) = insert w0U P2U).card :=
      card_le_card_of_injOn P0.x (fun r hr => mem_filter.mpr ⟨mem_univ _, hE_exact r hr⟩) (fun _ _ _ _ h => P0.hx h)
    omega

private def r9Mem (U : Finset W) (F : Fin 6 → Finset W) (i : Fin 6) (u : U) : Prop := u.1 ∈ F i

/-- **Transpose Lemma on Nine Points (Section 3):**
    Six indexed 5-sets on a 9-element universe `U` with at least 6 elements of `U` occurring in
    `>= 2` sets force either `HasBipCycle (fun i w => w ∈ F i) 6` or a split into two 5-sets
    `insert w0 P1`, `insert w0 P2` (`P1, P2` disjoint 4-sets, `w0 ∉ P1 ∪ P2`), each occurring `>= 2` times. -/
theorem transpose_lemma_9_points {U : Finset W} (hU : U.card = 9)
    (F : Fin 6 → Finset W) (hFsub : ∀ i, F i ⊆ U) (hFcard : ∀ i, (F i).card = 5)
    (hrep : 6 ≤ (U.filter fun w => 2 ≤ (univ.filter fun i : Fin 6 => w ∈ F i).card).card) :
    HasBipCycle (fun i w => w ∈ F i) 6 ∨
    ∃ (P1 P2 : Finset W) (w0 : W),
      P1 ⊆ U ∧ P2 ⊆ U ∧ w0 ∈ U ∧ P1.card = 4 ∧ P2.card = 4 ∧
      Disjoint P1 P2 ∧ w0 ∉ P1 ∧ w0 ∉ P2 ∧ insert w0 (P1 ∪ P2) = U ∧
      (∀ i : Fin 6, F i = insert w0 P1 ∨ F i = insert w0 P2) ∧
      2 ≤ (univ.filter fun i : Fin 6 => F i = insert w0 P1).card ∧
      2 ≤ (univ.filter fun i : Fin 6 => F i = insert w0 P2).card := by
  by_cases hcyc : HasBipCycle (fun i w => w ∈ F i) 6
  · exact Or.inl hcyc
  right
  let R : Fin 6 → U → Prop := r9Mem U F
  have hno : ¬ HasBipCycle R 6 := fun h => hcyc (h.map id Subtype.val Function.injective_id Subtype.val_injective fun _ _ hr => hr)
  have hdeg : ∀ i : Fin 6, (univ.filter (R i)).card = 5 := by
    intro i
    have hbij : (univ.filter (R i)).card = (F i).card := by
      refine card_bij (fun u _ => u.1) (fun u hu => (mem_filter.mp hu).2)
        (fun _ _ _ _ h => Subtype.ext h) (fun w hw => ⟨⟨w, hFsub i hw⟩, mem_filter.mpr ⟨mem_univ _, hw⟩, rfl⟩)
    rw [hbij, hFcard i]
  have hrepU : 6 ≤ (univ.filter fun u : U => 2 ≤ (univ.filter fun i : Fin 6 => R i u).card).card := by
    have hcnt : ∀ u : U, (univ.filter fun i : Fin 6 => R i u).card = (univ.filter fun i : Fin 6 => u.1 ∈ F i).card := fun u =>
      card_bij (fun i _ => i) (fun i hi => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩)
        (fun _ _ _ _ h => h) (fun i hi => ⟨i, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩, rfl⟩)
    have hbij : (U.filter fun w => 2 ≤ (univ.filter fun i : Fin 6 => w ∈ F i).card).card =
        (univ.filter fun u : U => 2 ≤ (univ.filter fun i : Fin 6 => R i u).card).card := by
      refine card_bij (fun w hw => (⟨w, (mem_filter.mp hw).1⟩ : U))
        (fun w hw => mem_filter.mpr ⟨mem_univ _, by rw [hcnt]; exact (mem_filter.mp hw).2⟩)
        (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun u hu => ⟨u.1, mem_filter.mpr ⟨u.2, by rw [← hcnt]; exact (mem_filter.mp hu).2⟩, rfl⟩)
    omega
  have hex1 : Nonempty (R9AltPath R 1) := by
    have hinter : ((univ.filter (R 0)) ∩ (univ.filter (R 1))).Nonempty := by
      rw [← card_pos]
      have hcu := card_union_add_card_inter (univ.filter (R 0)) (univ.filter (R 1))
      have hun : ((univ.filter (R 0)) ∪ (univ.filter (R 1))).card ≤ 9 :=
        (card_le_univ _).trans (by rw [Fintype.card_coe, hU])
      rw [hdeg 0, hdeg 1] at hcu; omega
    obtain ⟨w, hw⟩ := hinter
    refine ⟨{
      x := fun r => if r.val = 0 then 0 else 1
      y := fun _ => w
      hx := fun a b h => by fin_cases a <;> fin_cases b <;> simp_all
      hy := fun a b _ => Subsingleton.elim a b
      hL := fun r => by
        have hr : r = 0 := Subsingleton.elim r 0
        subst hr; exact (mem_filter.mp (mem_inter.mp hw).1).2
      hR := fun r => by
        have hr : r = 0 := Subsingleton.elim r 0
        subst hr; exact (mem_filter.mp (mem_inter.mp hw).2).2
    }⟩
  let Slen := (Finset.range 6).filter fun s => 1 ≤ s ∧ Nonempty (R9AltPath R s)
  have h1S : 1 ∈ Slen := mem_filter.mpr ⟨mem_range.mpr (by decide), le_refl _, hex1⟩
  let s := Slen.max' ⟨1, h1S⟩
  obtain ⟨hs_lt, hs1, ⟨Praw⟩⟩ := mem_filter.mp (max'_mem Slen ⟨1, h1S⟩)
  have hs5 : s ≤ 5 := by have := mem_range.mp hs_lt; omega
  have hmax : s < 5 → ¬ Nonempty (R9AltPath R (s + 1)) := by
    intro hlt hnext
    have hmem : s + 1 ∈ Slen := mem_filter.mpr ⟨mem_range.mpr (by omega), by omega, hnext⟩
    have hle := le_max' Slen (s + 1) hmem; omega
  have hsEq : s = 5 := r9_max_path_is_spanning hU hdeg hno hs1 hs5 Praw hmax
  let P0 : R9AltPath R 5 := hsEq ▸ Praw
  have hI_card : (r9PathI P0).card = 5 := by rw [r9PathI, card_image_of_injective _ P0.hy, card_univ, Fintype.card_fin]
  by_cases hzero : ∃ a : Fin 6, ((univ.filter (R a)) \ r9PathI P0).card = 0
  · exact (r9_case_zero_ext hU hdeg hno hrepU P0 hzero).elim
  · push Not at hzero
    have hpos : ∀ a : Fin 6, 1 ≤ ((univ.filter (R a)) \ r9PathI P0).card := fun a => Nat.pos_of_ne_zero (hzero a)
    by_cases hcom : ∃ Q : R9AltPath R 5, r9PathI Q = r9PathI P0 ∧ (r9PathD R Q ∩ r9PathE R Q).Nonempty
    · obtain ⟨Q0, hQ0I, hQ0com⟩ := hcom
      exact (r9_case_common_pos hU hdeg hno hI_card hpos Q0 hQ0I hQ0com).elim
    · push Not at hcom
      obtain ⟨P1U, P2U, w0U, hP1U, hP2U, hP12U, hw1U, hw2U, hallU, hcnt1, hcnt2⟩ :=
        r9_case_no_common_pos hU hdeg hno P0 hpos hcom
      let P1 : Finset W := P1U.image Subtype.val
      let P2 : Finset W := P2U.image Subtype.val
      let w0 : W := w0U.1
      have hP1_sub : P1 ⊆ U := fun w hw => by obtain ⟨u, _, rfl⟩ := mem_image.mp hw; exact u.2
      have hP2_sub : P2 ⊆ U := fun w hw => by obtain ⟨u, _, rfl⟩ := mem_image.mp hw; exact u.2
      have hP1_card : P1.card = 4 := by rw [card_image_of_injective _ Subtype.val_injective, hP1U]
      have hP2_card : P2.card = 4 := by rw [card_image_of_injective _ Subtype.val_injective, hP2U]
      have hP12_disj : Disjoint P1 P2 := by
        rw [Finset.disjoint_left]; intro w hw1 hw2
        obtain ⟨u1, hu1, rfl⟩ := mem_image.mp hw1; obtain ⟨u2, hu2, hEq⟩ := mem_image.mp hw2
        exact Finset.disjoint_left.mp hP12U hu1 (Subtype.ext hEq ▸ hu2)
      have hw0_not1 : w0 ∉ P1 := fun h => by obtain ⟨u, hu, hEq⟩ := mem_image.mp h; exact hw1U (Subtype.ext hEq.symm ▸ hu)
      have hw0_not2 : w0 ∉ P2 := fun h => by obtain ⟨u, hu, hEq⟩ := mem_image.mp h; exact hw2U (Subtype.ext hEq.symm ▸ hu)
      have hU_eq : insert w0 (P1 ∪ P2) = U := by
        apply eq_of_subset_of_card_le (insert_subset w0U.2 (union_subset hP1_sub hP2_sub))
        have hw0_notU : w0 ∉ P1 ∪ P2 := fun h => by rcases mem_union.mp h with h1 | h2 <;> [exact hw0_not1 h1; exact hw0_not2 h2]
        rw [card_insert_of_notMem hw0_notU, card_union_of_disjoint hP12_disj, hP1_card, hP2_card, hU]
      have hFi_from_U : ∀ i : Fin 6, F i = (univ.filter (R i)).image Subtype.val := fun i => by
        ext w; simp only [mem_image, mem_filter, mem_univ, true_and, R, r9Mem]
        exact ⟨fun hw => ⟨⟨w, hFsub i hw⟩, hw, rfl⟩, fun ⟨u, hu, hEq⟩ => hEq ▸ hu⟩
      refine ⟨P1, P2, w0, hP1_sub, hP2_sub, w0U.2, hP1_card, hP2_card, hP12_disj, hw0_not1, hw0_not2, hU_eq, ?_, ?_, ?_⟩
      · intro i; rcases hallU i with h1 | h2
        · left; rw [hFi_from_U i, h1, image_insert]
        · right; rw [hFi_from_U i, h2, image_insert]
      · refine hcnt1.trans (card_le_card fun i hi => mem_filter.mpr ⟨mem_univ _, ?_⟩)
        rw [hFi_from_U i, (mem_filter.mp hi).2, image_insert]
      · refine hcnt2.trans (card_le_card fun i hi => mem_filter.mpr ⟨mem_univ _, ?_⟩)
        rw [hFi_from_U i, (mem_filter.mp hi).2, image_insert]

end TransposeNine

/-! ## Section 2: Split Bridge & Majority Family Dichotomy (§3, lines 914-916) -/

section MajorityDichotomy

variable {V : Type*} [DecidableEq V]

/-- **Split Bridge Construction (Paper lines 914, 968):**
    Given two disjoint 4-row wings `P1, P2`, shared row `w0`, and 5 labels partitioned into
    nonempty `S1, S2` (`|S1| + |S2| = 5`) complete to `insert w0 P1` and `insert w0 P2` respectively,
    any fresh label `x` seeing both `p1 ∈ P1` and `p2 ∈ P2` closes a `C_12`! -/
theorem split_bridge_cycle {R : SimpleGraph V}
    {P1 P2 S1 S2 : Finset V} {w0 x p1 p2 : V}
    (hP1 : P1.card = 4) (hP2 : P2.card = 4) (hP12 : Disjoint P1 P2)
    (hw1 : w0 ∉ P1) (hw2 : w0 ∉ P2)
    (hS12 : Disjoint S1 S2) (hS1_pos : 1 ≤ S1.card) (hS2_pos : 1 ≤ S2.card)
    (hS_sum : S1.card + S2.card = 5)
    (hdisj : Disjoint (insert w0 (P1 ∪ P2)) (insert x (S1 ∪ S2)))
    (hx1 : x ∉ S1) (hx2 : x ∉ S2)
    (hfull1 : ∀ s ∈ S1, ∀ r ∈ insert w0 P1, R.Adj s r)
    (hfull2 : ∀ s ∈ S2, ∀ r ∈ insert w0 P2, R.Adj s r)
    (hp1 : p1 ∈ P1) (hp2 : p2 ∈ P2) (hx_p1 : R.Adj x p1) (hx_p2 : R.Adj x p2) :
    cycleGraph 12 ⊑ R := by
  let t1 := S1.card
  let t2 := S2.card
  have ht1_le : t1 ≤ 4 := by omega
  have ht2_le : t2 ≤ 4 := by omega
  obtain ⟨Q1, hQ1_sub, hQ1_card⟩ := exists_subset_card_eq (s := P1.erase p1) (n := t1 - 1) (by rw [card_erase_of_mem hp1, hP1]; omega)
  obtain ⟨Q2, hQ2_sub, hQ2_card⟩ := exists_subset_card_eq (s := P2.erase p2) (n := t2 - 1) (by rw [card_erase_of_mem hp2, hP2]; omega)
  let eS1 : Fin t1 ≃ S1 := S1.equivFin.symm
  let eS2 : Fin t2 ≃ S2 := S2.equivFin.symm
  let eQ1 : Fin (t1 - 1) ≃ Q1 := (Q1.equivFinOfCardEq hQ1_card).symm
  let eQ2 : Fin (t2 - 1) ≃ Q2 := (Q2.equivFinOfCardEq hQ2_card).symm
  let a1 : Fin t1 → V := fun i => (eS1 i).1
  let a2 : Fin t2 → V := fun i => (eS2 i).1
  let b1 : Fin t1 → V := fun i => if hi : i.val < t1 - 1 then (eQ1 ⟨i.val, hi⟩).1 else p1
  let b2 : Fin t2 → V := fun i => if hi : i.val < t2 - 1 then (eQ2 ⟨i.val, hi⟩).1 else p2
  have hb1_mem : ∀ i : Fin t1, b1 i ∈ P1 := fun i => by
    dsimp only [b1]; split_ifs with hi
    · exact erase_subset _ _ (hQ1_sub (eQ1 ⟨i.val, hi⟩).2)
    · exact hp1
  have hb2_mem : ∀ i : Fin t2, b2 i ∈ P2 := fun i => by
    dsimp only [b2]; split_ifs with hi
    · exact erase_subset _ _ (hQ2_sub (eQ2 ⟨i.val, hi⟩).2)
    · exact hp2
  let Lbl : Finset V := insert x (S1 ∪ S2)
  let Row : Finset V := insert w0 (P1 ∪ P2)
  have hcyc : HasBipCycle (fun (u : Lbl) (v : Row) => R.Adj u.1 v.1) 6 := by
    let x' : Lbl := ⟨x, mem_insert_self _ _⟩
    let z' : Row := ⟨w0, mem_insert_self _ _⟩
    let a1' : Fin t1 → Lbl := fun i => ⟨a1 i, mem_insert_of_mem (mem_union_left _ (eS1 i).2)⟩
    let a2' : Fin t2 → Lbl := fun i => ⟨a2 i, mem_insert_of_mem (mem_union_right _ (eS2 i).2)⟩
    let b1' : Fin t1 → Row := fun i => ⟨b1 i, mem_insert_of_mem (mem_union_left _ (hb1_mem i))⟩
    let b2' : Fin t2 → Row := fun i => ⟨b2 i, mem_insert_of_mem (mem_union_right _ (hb2_mem i))⟩
    refine bip_cycle_of_two_odd_paths (t1 := t1) (t2 := t2) hS1_pos hS2_pos (by omega)
      x' z' a1' b1' a2' b2' ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro i j h; exact eS1.injective (Subtype.ext (congrArg (Subtype.val : Lbl → V) h))
    · intro i j h; have hv : b1 i = b1 j := congrArg (Subtype.val : Row → V) h; dsimp only [b1] at hv
      split_ifs at hv with hi hj hj
      · have := congrArg Fin.val (eQ1.injective (Subtype.ext hv)); dsimp only at this; exact Fin.ext this
      · exact ((mem_erase.mp (hQ1_sub (eQ1 ⟨i.val, hi⟩).2)).1 hv).elim
      · exact ((mem_erase.mp (hQ1_sub (eQ1 ⟨j.val, hj⟩).2)).1 hv.symm).elim
      · have := i.isLt; have := j.isLt; exact Fin.ext (by omega)
    · intro i j h; exact eS2.injective (Subtype.ext (congrArg (Subtype.val : Lbl → V) h))
    · intro i j h; have hv : b2 i = b2 j := congrArg (Subtype.val : Row → V) h; dsimp only [b2] at hv
      split_ifs at hv with hi hj hj
      · have := congrArg Fin.val (eQ2.injective (Subtype.ext hv)); dsimp only at this; exact Fin.ext this
      · exact ((mem_erase.mp (hQ2_sub (eQ2 ⟨i.val, hi⟩).2)).1 hv).elim
      · exact ((mem_erase.mp (hQ2_sub (eQ2 ⟨j.val, hj⟩).2)).1 hv.symm).elim
      · have := i.isLt; have := j.isLt; exact Fin.ext (by omega)
    · intro i h; have hv : (eS1 i).1 = x := congrArg (Subtype.val : Lbl → V) h; exact hx1 (hv ▸ (eS1 i).2)
    · intro i h; have hv : (eS2 i).1 = x := congrArg (Subtype.val : Lbl → V) h; exact hx2 (hv ▸ (eS2 i).2)
    · intro i h; have hv : b1 i = w0 := congrArg (Subtype.val : Row → V) h; exact hw1 (hv ▸ hb1_mem i)
    · intro i h; have hv : b2 i = w0 := congrArg (Subtype.val : Row → V) h; exact hw2 (hv ▸ hb2_mem i)
    · intro i j h; have hv : (eS1 i).1 = (eS2 j).1 := congrArg (Subtype.val : Lbl → V) h
      exact Finset.disjoint_left.mp hS12 (eS1 i).2 (hv ▸ (eS2 j).2)
    · intro i j h; have hv : b1 i = b2 j := congrArg (Subtype.val : Row → V) h
      exact Finset.disjoint_left.mp hP12 (hb1_mem i) (hv ▸ hb2_mem j)
    · exact hfull1 _ (eS1 _).2 w0 (mem_insert_self _ _)
    · intro i; exact hfull1 _ (eS1 i).2 _ (mem_insert_of_mem (hb1_mem i))
    · intro i; exact hfull1 _ (eS1 _).2 _ (mem_insert_of_mem (hb1_mem _))
    · dsimp only [b1', b1, x']; rw [dite_eq_right (by omega : ¬ (t1 - 1 < t1 - 1))]; exact hx_p1
    · exact hfull2 _ (eS2 _).2 w0 (mem_insert_self _ _)
    · intro i; exact hfull2 _ (eS2 i).2 _ (mem_insert_of_mem (hb2_mem i))
    · intro i; exact hfull2 _ (eS2 _).2 _ (mem_insert_of_mem (hb2_mem _))
    · dsimp only [b2', b2, x']; rw [dite_eq_right (by omega : ¬ (t2 - 1 < t2 - 1))]; exact hx_p2
  exact bip_cycle_to_cycleGraph (by decide) (show Disjoint Lbl Row from hdisj.symm) hcyc

/-- **Majority Family Dichotomy (Section 3):**
    Given disjoint `Rows` (`|Rows| = 9`) and `A` (`|A| >= 6`) where every `a ∈ A` sees `>= 5`
    rows in `R` and `R` avoids `C_12`, EITHER:
    - (Split) `Rows` splits into two disjoint 4-sets `P1, P2` plus `w0` such that every `a ∈ A`
      sees exactly `insert w0 P1` or `insert w0 P2` (`>= 2` of each), OR
    - (Ordinary) there is a 5-set `P ⊆ Rows` such that every `q ∈ Rows \ P` sees `<= 1` label of `A`. -/
theorem majority_family_dichotomy {R : SimpleGraph V}
    {Rows A : Finset V} (hRows : Rows.card = 9) (hA : 6 ≤ A.card)
    (hdisj : Disjoint Rows A)
    (hmaj : ∀ a ∈ A, 5 ≤ (Rows.filter (R.Adj a)).card)
    (hnoR : ¬ (cycleGraph 12 ⊑ R)) :
    (∃ P1 P2 : Finset V, ∃ w0 : V,
      P1 ⊆ Rows ∧ P2 ⊆ Rows ∧ w0 ∈ Rows ∧ P1.card = 4 ∧ P2.card = 4 ∧
      Disjoint P1 P2 ∧ w0 ∉ P1 ∧ w0 ∉ P2 ∧
      (∀ a ∈ A, Rows.filter (R.Adj a) = insert w0 P1 ∨ Rows.filter (R.Adj a) = insert w0 P2) ∧
      2 ≤ (A.filter fun a => Rows.filter (R.Adj a) = insert w0 P1).card ∧
      2 ≤ (A.filter fun a => Rows.filter (R.Adj a) = insert w0 P2).card) ∨
    (∃ P : Finset V, P ⊆ Rows ∧ P.card = 5 ∧
      ∀ q ∈ Rows \ P, (A.filter (R.Adj q)).card ≤ 1) := by
  by_cases h6rep : ∃ A6 ⊆ A, A6.card = 6 ∧
      6 ≤ (Rows.filter fun r => 2 ≤ (A6.filter (R.Adj r)).card).card
  · -- **Split case (line 914):** trim `A6`'s neighbourhoods to size 5 while keeping `>= 6` repeated rows!
    left
    obtain ⟨A6, hA6_sub, hA6_card, hA6_rep⟩ := h6rep
    let e6 : Fin 6 ≃ A6 := (A6.equivFinOfCardEq hA6_card).symm
    let Valid (F : Fin 6 → Finset V) : Prop :=
      (∀ i, F i ⊆ Rows.filter (R.Adj (e6 i).1)) ∧
      (∀ i, 5 ≤ (F i).card) ∧
      6 ≤ (Rows.filter fun r => 2 ≤ (univ.filter fun i : Fin 6 => r ∈ F i).card).card
    have hex_valid : ∃ n : ℕ, ∃ F : Fin 6 → Finset V, Valid F ∧ (∑ i : Fin 6, (F i).card) = n := by
      let F0 : Fin 6 → Finset V := fun i => Rows.filter (R.Adj (e6 i).1)
      refine ⟨∑ i, (F0 i).card, F0, ⟨fun _ => Subset.rfl, fun i => hmaj _ (hA6_sub (e6 i).2), ?_⟩, rfl⟩
      refine hA6_rep.trans (card_le_card fun r hr => mem_filter.mpr ⟨(mem_filter.mp hr).1, ?_⟩)
      have hcnt : (A6.filter (R.Adj r)).card = (univ.filter fun i : Fin 6 => r ∈ F0 i).card := by
        refine card_bij (fun a ha => e6.symm ⟨a, (mem_filter.mp ha).1⟩) ?_ ?_ ?_
        · intro a ha
          refine mem_filter.mpr ⟨mem_univ _, mem_filter.mpr ⟨(mem_filter.mp hr).1, ?_⟩⟩
          rw [Equiv.apply_symm_apply]; exact (mem_filter.mp ha).2.symm
        · intro a1 ha1 a2 ha2 hEq
          have := congrArg Subtype.val (e6.symm.injective hEq); exact this
        · intro i hi
          have hRi : R.Adj (e6 i).1 r := (mem_filter.mp (mem_filter.mp hi).2).2
          refine ⟨(e6 i).1, mem_filter.mpr ⟨(e6 i).2, hRi.symm⟩, ?_⟩
          simp
      rw [← hcnt]; exact (mem_filter.mp hr).2
    let nmin := Nat.find hex_valid
    obtain ⟨F, ⟨hF_sub, hF_ge5, hF_rep⟩, hF_sum⟩ := Nat.find_spec hex_valid
    have hF_min : ∀ F' : Fin 6 → Finset V, Valid F' → nmin ≤ ∑ i : Fin 6, (F' i).card :=
      fun F' hV => Nat.find_min' hex_valid ⟨F', hV, rfl⟩
    -- Prove every `F i` has exact cardinality 5!
    have hF_card5 : ∀ i : Fin 6, (F i).card = 5 := by
      intro i0; by_contra hne5
      have hge6 : 6 ≤ (F i0).card := by have := hF_ge5 i0; omega
      let Rep := Rows.filter fun r => 2 ≤ (univ.filter fun i : Fin 6 => r ∈ F i).card
      have hRep_ge6 : 6 ≤ Rep.card := hF_rep
      have heach_deg2 : ∀ r ∈ F i0, (univ.filter fun i : Fin 6 => r ∈ F i).card = 2 ∧ Rep.card = 6 := by
        intro r hr
        let F' : Fin 6 → Finset V := fun i => if i = i0 then (F i0).erase r else F i
        have hsum_lt : ∑ i : Fin 6, (F' i).card < nmin := by
          have hFsum' : ∑ i : Fin 6, (F i).card = nmin := hF_sum
          rw [← hFsum', ← add_sum_erase _ _ (mem_univ i0), ← add_sum_erase _ _ (mem_univ i0)]
          have hrest : ∑ i ∈ univ.erase i0, (F' i).card = ∑ i ∈ univ.erase i0, (F i).card :=
            sum_congr rfl fun i hi => by dsimp only [F']; rw [ite_eq_right (mem_erase.mp hi).1]
          rw [hrest]; dsimp only [F']; rw [ite_eq_left rfl, card_erase_of_mem hr]; omega
        have hnotV : ¬ Valid F' := fun hV => by have := hF_min F' hV; omega
        have hsub' : ∀ i, F' i ⊆ Rows.filter (R.Adj (e6 i).1) := fun i => by
          dsimp only [F']; split_ifs with h
          · subst h; exact (erase_subset _ _).trans (hF_sub i)
          · exact hF_sub i
        have hge5' : ∀ i, 5 ≤ (F' i).card := fun i => by
          dsimp only [F']; split_ifs with h
          · subst h; rw [card_erase_of_mem hr]; omega
          · exact hF_ge5 i
        have hrep_lt : (Rows.filter fun u => 2 ≤ (univ.filter fun i : Fin 6 => u ∈ F' i).card).card < 6 := by
          by_contra hge; push Not at hge; exact hnotV ⟨hsub', hge5', hge⟩
        -- Every `u ∈ Rep.erase r` keeps the exact same count in `F'`!
        have hsub_er : Rep.erase r ⊆ Rows.filter fun u => 2 ≤ (univ.filter fun i : Fin 6 => u ∈ F' i).card := by
          intro u hu
          have hur : u ≠ r := (mem_erase.mp hu).1
          have huR := (mem_filter.mp (mem_erase.mp hu).2).1
          have hu2 := (mem_filter.mp (mem_erase.mp hu).2).2
          refine mem_filter.mpr ⟨huR, ?_⟩
          have hEq : (univ.filter fun i : Fin 6 => u ∈ F' i) = (univ.filter fun i : Fin 6 => u ∈ F i) := by
            ext i; simp only [mem_filter, mem_univ, true_and, F']
            split_ifs with h
            · subst h; exact ⟨fun h' => erase_subset _ _ h', fun h' => mem_erase.mpr ⟨hur, h'⟩⟩
            · rfl
          rw [hEq]; exact hu2
        have hle_er := card_le_card hsub_er
        have hr_in_Rep : r ∈ Rep := by
          by_contra hnot; rw [erase_eq_of_notMem hnot] at hle_er; omega
        rw [card_erase_of_mem hr_in_Rep] at hle_er
        have hRep6 : Rep.card = 6 := by omega
        have hr_not_in : r ∉ Rows.filter fun u => 2 ≤ (univ.filter fun i : Fin 6 => u ∈ F' i).card := by
          intro hrIn
          have hsub_ins : insert r (Rep.erase r) ⊆ Rows.filter fun u => 2 ≤ (univ.filter fun i : Fin 6 => u ∈ F' i).card :=
            insert_subset hrIn hsub_er
          rw [insert_erase hr_in_Rep] at hsub_ins
          have := card_le_card hsub_ins; omega
        have hr_lt2' : (univ.filter fun i : Fin 6 => r ∈ F' i).card < 2 := by
          by_contra hge; push Not at hge
          exact hr_not_in (mem_filter.mpr ⟨(mem_filter.mp (hF_sub i0 hr)).1, hge⟩)
        have hr_er : (univ.filter fun i : Fin 6 => r ∈ F' i) = (univ.filter fun i : Fin 6 => r ∈ F i).erase i0 := by
          ext i; simp only [mem_filter, mem_erase, mem_univ, true_and, F']
          split_ifs with h
          · subst h; simp
          · exact ⟨fun hr' => ⟨h, hr'⟩, fun ⟨_, hr'⟩ => hr'⟩
        have hi0_mem : i0 ∈ univ.filter (fun i : Fin 6 => r ∈ F i) := mem_filter.mpr ⟨mem_univ _, hr⟩
        rw [hr_er, card_erase_of_mem hi0_mem] at hr_lt2'
        have hr2 := (mem_filter.mp hr_in_Rep).2
        exact ⟨by omega, hRep6⟩
      obtain ⟨r0, hr0⟩ := card_pos.mp (by omega : 0 < (F i0).card)
      have hRep6 : Rep.card = 6 := (heach_deg2 r0 hr0).2
      have hFi0_sub_Rep : F i0 ⊆ Rep := fun r hr =>
        mem_filter.mpr ⟨(mem_filter.mp (hF_sub i0 hr)).1, by rw [(heach_deg2 r hr).1]⟩
      have hFi0_eq_Rep : F i0 = Rep := eq_of_subset_of_card_le hFi0_sub_Rep (by omega)
      -- Now double-count incidences: `>= 30` on the label side, `<= 6*2 + 3*1 = 15` on the row side!
      have hsum_lbl : 30 ≤ ∑ i : Fin 6, (F i).card := by
        calc 30 = ∑ _i : Fin 6, 5 := by decide
          _ ≤ _ := sum_le_sum fun i _ => hF_ge5 i
      have hsum_eq : ∑ i : Fin 6, (F i).card = ∑ r ∈ Rows, (univ.filter fun i : Fin 6 => r ∈ F i).card := by
        have hsubR : ∀ i : Fin 6, (F i).card = (Rows.filter fun r => r ∈ F i).card := fun i => by
          congr 1; ext r; simp only [mem_filter]; exact ⟨fun h => ⟨(mem_filter.mp (hF_sub i h)).1, h⟩, fun h => h.2⟩
        simp_rw [hsubR, card_filter]; rw [sum_comm]
      have hsum_row : ∑ r ∈ Rows, (univ.filter fun i : Fin 6 => r ∈ F i).card ≤ 15 := by
        have hsplit := sum_sdiff (filter_subset (fun r => 2 ≤ (univ.filter fun i : Fin 6 => r ∈ F i).card) Rows)
          (f := fun r => (univ.filter fun i : Fin 6 => r ∈ F i).card)
        have hRep_sum : ∑ r ∈ Rep, (univ.filter fun i : Fin 6 => r ∈ F i).card = 12 := by
          have : ∑ r ∈ Rep, (univ.filter fun i : Fin 6 => r ∈ F i).card = ∑ _r ∈ Rep, 2 :=
            sum_congr rfl fun r hr => (heach_deg2 r (hFi0_eq_Rep.symm ▸ hr)).1
          rw [this, sum_const, smul_eq_mul, hRep6]
        have hRest_sum : ∑ r ∈ Rows \ Rep, (univ.filter fun i : Fin 6 => r ∈ F i).card ≤ 3 := by
          have hcard_rest : (Rows \ Rep).card = 3 := by
            have hsd := card_sdiff_add_card_eq_card (filter_subset (fun r => 2 ≤ (univ.filter fun i : Fin 6 => r ∈ F i).card) Rows)
            change (Rows \ Rep).card + Rep.card = Rows.card at hsd; omega
          calc _ ≤ ∑ _r ∈ Rows \ Rep, 1 := sum_le_sum fun r hr => by
                have hnot := (mem_sdiff.mp hr).2
                simp only [Rep, mem_filter, not_and, not_le] at hnot
                have := hnot (mem_sdiff.mp hr).1; omega
            _ = (Rows \ Rep).card * 1 := by rw [sum_const, smul_eq_mul]
            _ = 3 := by omega
        change ∑ r ∈ Rows \ Rep, _ + ∑ r ∈ Rep, _ = _ at hsplit; omega
      omega
    -- Apply `transpose_lemma_9_points` to `F`!
    rcases transpose_lemma_9_points hRows F (fun i => (hF_sub i).trans (filter_subset _ _)) hF_card5 hF_rep with
      hcycF | ⟨P1, P2, w0, hP1_sub, hP2_sub, hw0R, hP1_card, hP2_card, hP12, hw1, hw2, hRows_eq, hF_or, hc1, hc2⟩
    · exfalso; apply hnoR
      obtain ⟨xs, ys, hxs, hys, hadj⟩ := hcycF
      have hysR : ∀ j : Fin 6, ys j ∈ Rows := fun j => (mem_filter.mp (hF_sub (xs j) (hadj j).1)).1
      refine bip_cycle_to_cycleGraph (by decide) (hdisj.symm.mono_left hA6_sub)
        ⟨fun j => e6 (xs j), fun j => ⟨ys j, hysR j⟩, e6.injective.comp hxs,
          fun a b h => hys (congrArg Subtype.val h), fun j =>
            ⟨(mem_filter.mp (hF_sub _ (hadj j).1)).2, (mem_filter.mp (hF_sub _ (hadj j).2)).2⟩⟩
    · -- Let `C1, C2 ⊆ A6` be the indices with `F i = insert w0 P1` and `insert w0 P2` (`|C1| >= 2`, `|C2| >= 2`, `|C1| + |C2| = 6`).
      let C1set : Finset V := (univ.filter fun i : Fin 6 => F i = insert w0 P1).image (fun i => (e6 i).1)
      let C2set : Finset V := (univ.filter fun i : Fin 6 => F i = insert w0 P2).image (fun i => (e6 i).1)
      have he6_inj : Function.Injective (fun i : Fin 6 => (e6 i).1) := fun a b h => e6.injective (Subtype.ext h)
      have hC1_card : 2 ≤ C1set.card := by dsimp only [C1set]; rw [card_image_of_injective _ he6_inj]; exact hc1
      have hC2_card : 2 ≤ C2set.card := by dsimp only [C2set]; rw [card_image_of_injective _ he6_inj]; exact hc2
      have hC1_sub : C1set ⊆ A := fun x hx => by obtain ⟨i, _, rfl⟩ := mem_image.mp hx; exact hA6_sub (e6 i).2
      have hC2_sub : C2set ⊆ A := fun x hx => by obtain ⟨i, _, rfl⟩ := mem_image.mp hx; exact hA6_sub (e6 i).2
      have hC12_disj : Disjoint C1set C2set := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        obtain ⟨i1, hi1, rfl⟩ := mem_image.mp hx1; obtain ⟨i2, hi2, hEq⟩ := mem_image.mp hx2
        have hiEq : i1 = i2 := e6.injective (Subtype.ext hEq.symm); subst hiEq
        have hEqP : insert w0 P1 = insert w0 P2 := ((mem_filter.mp hi1).2).symm.trans (mem_filter.mp hi2).2
        obtain ⟨p, hp⟩ := card_pos.mp (by omega : 0 < P1.card)
        have hp2 : p ∈ insert w0 P2 := hEqP ▸ mem_insert_of_mem hp
        rcases mem_insert.mp hp2 with rfl | hpP2
        · exact hw1 hp
        · exact Finset.disjoint_left.mp hP12 hp hpP2
      have hC_sum : C1set.card + C2set.card = 6 := by
        have hU : (univ.filter fun i : Fin 6 => F i = insert w0 P1) ∪ (univ.filter fun i : Fin 6 => F i = insert w0 P2) = univ := by
          ext i; simp only [mem_union, mem_filter, mem_univ, true_and, iff_true]; exact hF_or i
        have hD : Disjoint (univ.filter fun i : Fin 6 => F i = insert w0 P1) (univ.filter fun i : Fin 6 => F i = insert w0 P2) := by
          rw [Finset.disjoint_left]; intro i h1 h2
          exact Finset.disjoint_left.mp hC12_disj (mem_image.mpr ⟨i, h1, rfl⟩) (mem_image.mpr ⟨i, h2, rfl⟩)
        dsimp only [C1set, C2set]
        rw [card_image_of_injective _ he6_inj, card_image_of_injective _ he6_inj,
            ← card_union_of_disjoint hD, hU, card_univ, Fintype.card_fin]
      have hfull1 : ∀ s ∈ C1set, ∀ r ∈ insert w0 P1, R.Adj s r := by
        intro s hs r hr; obtain ⟨i, hi, rfl⟩ := mem_image.mp hs
        exact (mem_filter.mp (hF_sub i ((mem_filter.mp hi).2.symm ▸ hr))).2
      have hfull2 : ∀ s ∈ C2set, ∀ r ∈ insert w0 P2, R.Adj s r := by
        intro s hs r hr; obtain ⟨i, hi, rfl⟩ := mem_image.mp hs
        exact (mem_filter.mp (hF_sub i ((mem_filter.mp hi).2.symm ▸ hr))).2
      -- No `a ∈ A` can see BOTH a row in `P1` and a row in `P2` (by `split_bridge_cycle`)!
      have hno_both : ∀ a ∈ A, ¬ ((∃ p1 ∈ P1, R.Adj a p1) ∧ (∃ p2 ∈ P2, R.Adj a p2)) := by
        intro a ha ⟨⟨p1, hp1, hap1⟩, ⟨p2, hp2, hap2⟩⟩
        -- Pick `S1 ⊆ C1set.erase a`, `S2 ⊆ C2set.erase a` with `1 <= |S1|`, `1 <= |S2|`, `|S1| + |S2| = 5`!
        have hex_S : ∃ S1 S2 : Finset V, S1 ⊆ C1set ∧ S2 ⊆ C2set ∧ a ∉ S1 ∧ a ∉ S2 ∧
            1 ≤ S1.card ∧ 1 ≤ S2.card ∧ S1.card + S2.card = 5 := by
          by_cases ha1 : a ∈ C1set
          · exact ⟨C1set.erase a, C2set, erase_subset _ _, Subset.rfl, notMem_erase _ _,
              fun h => Finset.disjoint_left.mp hC12_disj ha1 h,
              by rw [card_erase_of_mem ha1]; omega, by omega, by rw [card_erase_of_mem ha1]; omega⟩
          · by_cases ha2 : a ∈ C2set
            · exact ⟨C1set, C2set.erase a, Subset.rfl, erase_subset _ _, ha1, notMem_erase _ _,
                by omega, by rw [card_erase_of_mem ha2]; omega, by rw [card_erase_of_mem ha2]; omega⟩
            · by_cases hbig : 3 ≤ C1set.card
              · obtain ⟨x0, hx0⟩ := card_pos.mp (by omega : 0 < C1set.card)
                exact ⟨C1set.erase x0, C2set, erase_subset _ _, Subset.rfl,
                  fun h => ha1 (erase_subset _ _ h), ha2,
                  by rw [card_erase_of_mem hx0]; omega, by omega, by rw [card_erase_of_mem hx0]; omega⟩
              · obtain ⟨x0, hx0⟩ := card_pos.mp (by omega : 0 < C2set.card)
                exact ⟨C1set, C2set.erase x0, Subset.rfl, erase_subset _ _, ha1,
                  fun h => ha2 (erase_subset _ _ h),
                  by omega, by rw [card_erase_of_mem hx0]; omega, by rw [card_erase_of_mem hx0]; omega⟩
        obtain ⟨S1, S2, hS1, hS2, hna1, hna2, h1p, h2p, hsum5⟩ := hex_S
        apply hnoR
        refine split_bridge_cycle hP1_card hP2_card hP12 hw1 hw2 (hC12_disj.mono hS1 hS2) h1p h2p hsum5 ?_
          hna1 hna2 (fun s hs => hfull1 s (hS1 hs)) (fun s hs => hfull2 s (hS2 hs)) hp1 hp2 hap1 hap2
        rw [hRows_eq]
        exact hdisj.mono_right (insert_subset ha (union_subset (hS1.trans hC1_sub) (hS2.trans hC2_sub)))
      -- Therefore every `a ∈ A` has `Rows.filter (R.Adj a)` equal to `insert w0 P1` or `insert w0 P2`!
      have hall_exact : ∀ a ∈ A, Rows.filter (R.Adj a) = insert w0 P1 ∨ Rows.filter (R.Adj a) = insert w0 P2 := by
        intro a ha
        have hnb := hno_both a ha
        have h5 := hmaj a ha
        have hcard1 : (insert w0 P1).card = 5 := by rw [card_insert_of_notMem hw1, hP1_card]
        have hcard2 : (insert w0 P2).card = 5 := by rw [card_insert_of_notMem hw2, hP2_card]
        by_cases hp1 : ∃ p1 ∈ P1, R.Adj a p1
        · left
          have hsub : Rows.filter (R.Adj a) ⊆ insert w0 P1 := by
            intro r hr; obtain ⟨hrR, hRa⟩ := mem_filter.mp hr
            rw [← hRows_eq] at hrR
            rcases mem_insert.mp hrR with rfl | hrU
            · exact mem_insert_self _ _
            · rcases mem_union.mp hrU with hr1 | hr2
              · exact mem_insert_of_mem hr1
              · exact (hnb ⟨hp1, ⟨r, hr2, hRa⟩⟩).elim
          exact eq_of_subset_of_card_le hsub (by omega)
        · right
          have hsub : Rows.filter (R.Adj a) ⊆ insert w0 P2 := by
            intro r hr; obtain ⟨hrR, hRa⟩ := mem_filter.mp hr
            rw [← hRows_eq] at hrR
            rcases mem_insert.mp hrR with rfl | hrU
            · exact mem_insert_self _ _
            · rcases mem_union.mp hrU with hr1 | hr2
              · exact (hp1 ⟨r, hr1, hRa⟩).elim
              · exact mem_insert_of_mem hr2
          exact eq_of_subset_of_card_le hsub (by omega)
      refine ⟨P1, P2, w0, hP1_sub, hP2_sub, hw0R, hP1_card, hP2_card, hP12, hw1, hw2, hall_exact, ?_, ?_⟩
      · refine hC1_card.trans (card_le_card fun s hs => mem_filter.mpr ⟨hC1_sub hs, ?_⟩)
        rcases hall_exact s (hC1_sub hs) with h1 | h2
        · exact h1
        · exfalso; obtain ⟨p, hp⟩ := card_pos.mp (by omega : 0 < P1.card)
          have hmem : p ∈ insert w0 P2 := h2 ▸ mem_filter.mpr ⟨hP1_sub hp, hfull1 s hs p (mem_insert_of_mem hp)⟩
          rcases mem_insert.mp hmem with rfl | hp2
          · exact hw1 hp
          · exact Finset.disjoint_left.mp hP12 hp hp2
      · refine hC2_card.trans (card_le_card fun s hs => mem_filter.mpr ⟨hC2_sub hs, ?_⟩)
        rcases hall_exact s (hC2_sub hs) with h1 | h2
        · exfalso; obtain ⟨p, hp⟩ := card_pos.mp (by omega : 0 < P2.card)
          have hmem : p ∈ insert w0 P1 := h1 ▸ mem_filter.mpr ⟨hP2_sub hp, hfull2 s hs p (mem_insert_of_mem hp)⟩
          rcases mem_insert.mp hmem with rfl | hp1
          · exact hw2 hp
          · exact Finset.disjoint_left.mp hP12 hp1 hp
        · exact h2
  · -- **Ordinary case (line 916):** no 6-subset of `A` has `>= 6` repeated rows!
    right
    push Not at h6rep
    obtain ⟨A6, hA6_sub, hA6_card⟩ := exists_subset_card_eq hA
    let P : Finset V := Rows.filter fun r => 2 ≤ (A6.filter (R.Adj r)).card
    have hP_le5 : P.card ≤ 5 := by have h := h6rep A6 hA6_sub hA6_card; change P.card < 6 at h; omega
    have hsum_lbl : 30 ≤ ∑ a ∈ A6, (Rows.filter (R.Adj a)).card := by
      calc 30 = A6.card * 5 := by rw [hA6_card]
        _ = ∑ _a ∈ A6, 5 := by rw [sum_const, smul_eq_mul]
        _ ≤ _ := sum_le_sum fun a ha => hmaj a (hA6_sub ha)
    have hsum_eq : ∑ a ∈ A6, (Rows.filter (R.Adj a)).card = ∑ r ∈ Rows, (A6.filter (R.Adj r)).card := by
      simp_rw [card_filter]
      rw [sum_comm]
      refine sum_congr rfl fun r _ => sum_congr rfl fun a _ => ?_
      by_cases h : R.Adj a r
      · rw [ite_eq_left h, ite_eq_left h.symm]
      · rw [ite_eq_right h, ite_eq_right (fun h' => h h'.symm)]
    have hsplit_P := sum_sdiff (filter_subset (fun r => 2 ≤ (A6.filter (R.Adj r)).card) Rows)
      (f := fun r => (A6.filter (R.Adj r)).card)
    have hRest_le : ∑ r ∈ Rows \ P, (A6.filter (R.Adj r)).card ≤ (Rows \ P).card := by
      calc _ ≤ ∑ _r ∈ Rows \ P, 1 := sum_le_sum fun r hr => by
            have hnot := (mem_sdiff.mp hr).2; simp only [P, mem_filter, not_and, not_le] at hnot
            have := hnot (mem_sdiff.mp hr).1; omega
        _ = (Rows \ P).card := by simp
    have hP_le6 : ∑ r ∈ P, (A6.filter (R.Adj r)).card ≤ 6 * P.card := by
      calc _ ≤ ∑ _r ∈ P, 6 := sum_le_sum fun r _ => (card_le_card (filter_subset _ _)).trans hA6_card.le
        _ = 6 * P.card := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
    have hsd_P := card_sdiff_add_card_eq_card (filter_subset (fun r => 2 ≤ (A6.filter (R.Adj r)).card) Rows)
    change (Rows \ P).card + P.card = Rows.card at hsd_P
    change ∑ r ∈ Rows \ P, _ + ∑ r ∈ P, _ = _ at hsplit_P
    have hP_card : P.card = 5 := by omega
    have hP_sum_ge : 26 ≤ ∑ r ∈ P, (A6.filter (R.Adj r)).card := by omega
    refine ⟨P, filter_subset _ _, hP_card, fun q hq => ?_⟩
    by_contra hq2; push Not at hq2
    obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp hq2
    have hxA : x ∈ A := (mem_filter.mp hx).1; have hRqx : R.Adj q x := (mem_filter.mp hx).2
    have hyA : y ∈ A := (mem_filter.mp hy).1; have hRqy : R.Adj q y := (mem_filter.mp hy).2
    -- Pick `r0 ∈ P` minimizing `(A6.filter (R.Adj r)).card`; every `r ∈ P.erase r0` has degree `>= 4` in `A6`!
    have hP_ne : P.Nonempty := card_pos.mp (by omega)
    obtain ⟨r0, hr0P, hr0_min⟩ := exists_min_image P (fun r => (A6.filter (R.Adj r)).card) hP_ne
    have hother_ge4 : ∀ r ∈ P, r ≠ r0 → 4 ≤ (A6.filter (R.Adj r)).card := by
      intro r hr hne; by_contra hlt3
      have h1 : (A6.filter (R.Adj r)).card ≤ 3 := by omega
      have h0 : (A6.filter (R.Adj r0)).card ≤ 3 := (hr0_min r hr).trans h1
      have hsum_le24 : ∑ p ∈ P, (A6.filter (R.Adj p)).card ≤ 24 := by
        rw [← add_sum_erase _ _ hr0P, ← add_sum_erase _ _ (mem_erase.mpr ⟨hne, hr⟩)]
        have hrem : ∑ p ∈ (P.erase r0).erase r, (A6.filter (R.Adj p)).card ≤ 18 := by
          have hc : ((P.erase r0).erase r).card = 3 := by
            rw [card_erase_of_mem (mem_erase.mpr ⟨hne, hr⟩), card_erase_of_mem hr0P, hP_card]
          calc _ ≤ ∑ _p ∈ (P.erase r0).erase r, 6 := sum_le_sum fun p _ => (card_le_card (filter_subset _ _)).trans hA6_card.le
            _ = 18 := by rw [sum_const, smul_eq_mul, hc]
        omega
      omega
    obtain ⟨w1, hw1, w2, hw2, hw12⟩ := one_lt_card.mp (by have := (mem_filter.mp hr0P).2; omega : 1 < (A6.filter (R.Adj r0)).card)
    have hw1A6 : w1 ∈ A6 := (mem_filter.mp hw1).1; have hRr0w1 : R.Adj r0 w1 := (mem_filter.mp hw1).2
    have hw2A6 : w2 ∈ A6 := (mem_filter.mp hw2).1; have hRr0w2 : R.Adj r0 w2 := (mem_filter.mp hw2).2
    let K : Finset V := {x, y, w1, w2}
    have hK_sub : K ⊆ A := by
      intro v hv; simp only [K, mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl <;> first | exact hxA | exact hyA | exact hA6_sub hw1A6 | exact hA6_sub hw2A6
    have hK_le4 : K.card ≤ 4 := by
      calc K.card ≤ ({y, w1, w2} : Finset V).card + 1 := card_insert_le _ _
        _ ≤ ({w1, w2} : Finset V).card + 2 := by have := card_insert_le y ({w1, w2} : Finset V); omega
        _ ≤ 4 := by have := card_insert_le w1 ({w2} : Finset V); simp at this; omega
    have hK_diff_le2 : (K \ A6).card ≤ 2 := by
      have hsub : K \ A6 ⊆ {x, y} := by
        intro v hv; obtain ⟨hvK, hvNot⟩ := mem_sdiff.mp hv
        simp only [K, mem_insert, mem_singleton] at hvK ⊢
        rcases hvK with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact (hvNot hw1A6).elim
        · exact (hvNot hw2A6).elim
      exact (card_le_card hsub).trans (by rw [card_pair hxy])
    have hA6_sdiff_ge : 6 - K.card ≤ (A6 \ K).card := by
      have h1 := card_sdiff_add_card_inter A6 K
      have h2 := card_le_card (inter_subset_right (s₁ := A6) (s₂ := K))
      omega
    obtain ⟨S, hS_sub, hS_card⟩ := exists_subset_card_eq hA6_sdiff_ge
    let A6' : Finset V := K ∪ S
    have hKS_disj : Disjoint K S := disjoint_sdiff.mono_right hS_sub
    have hA6'_sub : A6' ⊆ A := union_subset hK_sub (hS_sub.trans (sdiff_subset.trans hA6_sub))
    have hA6'_card : A6'.card = 6 := by rw [card_union_of_disjoint hKS_disj, hS_card]; omega
    have hdrop_le2 : (A6 \ A6').card ≤ 2 := by
      have h1 : (A6 ∩ A6').card + (A6 \ A6').card = 6 := by rw [card_inter_add_card_sdiff, hA6_card]
      have h2 : (A6' ∩ A6).card + (A6' \ A6).card = 6 := by rw [card_inter_add_card_sdiff, hA6'_card]
      have h3 : A6' \ A6 ⊆ K \ A6 := by
        intro v hv; obtain ⟨hvU, hvNot⟩ := mem_sdiff.mp hv
        rcases mem_union.mp hvU with hvK | hvS
        · exact mem_sdiff.mpr ⟨hvK, hvNot⟩
        · exact (hvNot (sdiff_subset (hS_sub hvS))).elim
      have h4 := card_le_card h3
      rw [inter_comm] at h2; omega
    -- Show `insert q P` (size 6) consists entirely of repeated rows in `A6'`, contradicting `h6rep`!
    have h6_rep' : 6 ≤ (Rows.filter fun r => 2 ≤ (A6'.filter (R.Adj r)).card).card := by
      have hsub : insert q P ⊆ Rows.filter fun r => 2 ≤ (A6'.filter (R.Adj r)).card := by
        intro r hr; rcases mem_insert.mp hr with rfl | hrP
        · refine mem_filter.mpr ⟨(mem_sdiff.mp hq).1, ?_⟩
          have hp2 : ({x, y} : Finset V) ⊆ A6'.filter (R.Adj r) := by
            intro v hv; simp only [mem_insert, mem_singleton] at hv
            rcases hv with rfl | rfl
            · exact mem_filter.mpr ⟨mem_union_left _ (mem_insert_self _ _), hRqx⟩
            · exact mem_filter.mpr ⟨mem_union_left _ (mem_insert_of_mem (mem_insert_self _ _)), hRqy⟩
          exact (card_pair hxy).symm.le.trans (card_le_card hp2)
        · refine mem_filter.mpr ⟨(mem_filter.mp hrP).1, ?_⟩
          by_cases hrr0 : r = r0
          · subst hrr0
            have hp2 : ({w1, w2} : Finset V) ⊆ A6'.filter (R.Adj r) := by
              intro v hv; simp only [mem_insert, mem_singleton] at hv
              rcases hv with rfl | rfl
              · exact mem_filter.mpr ⟨mem_union_left _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))), hRr0w1⟩
              · exact mem_filter.mpr ⟨mem_union_left _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))), hRr0w2⟩
            exact (card_pair hw12).symm.le.trans (card_le_card hp2)
          · have h4 := hother_ge4 r hrP hrr0
            have hsub_keep : (A6.filter (R.Adj r)) \ (A6 \ A6') ⊆ A6'.filter (R.Adj r) := by
              intro v hv; obtain ⟨hvF, hvNot⟩ := mem_sdiff.mp hv
              obtain ⟨hvA6, hRrv⟩ := mem_filter.mp hvF
              have hvA6' : v ∈ A6' := by by_contra hn; exact hvNot (mem_sdiff.mpr ⟨hvA6, hn⟩)
              exact mem_filter.mpr ⟨hvA6', hRrv⟩
            have hle1 := card_le_card hsub_keep
            have hsub_triv : (A6.filter (R.Adj r)) ⊆ ((A6.filter (R.Adj r)) \ (A6 \ A6')) ∪ (A6 \ A6') :=
              fun v hv => by by_cases h : v ∈ A6 \ A6'; exact mem_union_right _ h; exact mem_union_left _ (mem_sdiff.mpr ⟨hv, h⟩)
            have hle3 := (card_le_card hsub_triv).trans (card_union_le _ _)
            omega
      have hcard_ins : (insert q P).card = 6 := by rw [card_insert_of_notMem (mem_sdiff.mp hq).2, hP_card]
      exact hcard_ins.symm.le.trans (card_le_card hsub)
    have := h6rep A6' hA6'_sub hA6'_card; omega

end MajorityDichotomy

/-! ## Section 3: Ordinary Ten-Paths, Four-Row Linear Forest, and Edge-Bound Rules (§3, lines 918-933) -/

section PathAndForestRules

variable {V : Type*} [DecidableEq V]

/-- Helper: close a 10-edge bipartite path on `P × L` with an outside apex `z` adjacent to both ends. -/
theorem bipPath5_with_apex_c12 {G : SimpleGraph V} {P L : Finset V} {u v z : V}
    (hu : u ∈ L) (hv : v ∈ L) (hdisj : Disjoint P L) (hzP : z ∉ P) (hzL : z ∉ L)
    (hp : HasBipPath (fun (p : P) (a : L) => G.Adj p.1 a.1) 5 ⟨u, hu⟩ ⟨v, hv⟩)
    (hzu : G.Adj z u) (hzv : G.Adj z v) :
    cycleGraph 12 ⊑ G := by
  let Pz : Finset V := insert z P
  have hcyc : HasBipCycle (fun (r : Pz) (a : L) => G.Adj r.1 a.1) 6 := by
    obtain ⟨pxs, pys, hpxs, hpys, hp0, hp5, hpadj⟩ := hp
    let xs' : Fin 6 → Pz := fun i =>
      if hi : i.val < 5 then ⟨(pxs ⟨i.val, hi⟩).1, mem_insert_of_mem (pxs ⟨i.val, hi⟩).2⟩
      else ⟨z, mem_insert_self _ _⟩
    let ys' : Fin 6 → L := fun i => pys ⟨(i.val + 1) % 6, Nat.mod_lt _ (by decide)⟩
    refine ⟨xs', ys', ?_, ?_, ?_⟩
    · intro a b hEq; have hv := congrArg (Subtype.val : Pz → V) hEq
      dsimp only [xs'] at hv; split_ifs at hv with ha hb hb <;> dsimp only at hv
      · have := congrArg Fin.val (hpxs (Subtype.ext hv)); dsimp only at this; exact Fin.ext this
      · exact (hzP (hv ▸ (pxs _).2)).elim
      · exact (hzP (hv.symm ▸ (pxs _).2)).elim
      · have := a.isLt; have := b.isLt; exact Fin.ext (by omega)
    · intro a b hEq; have hv := congrArg Fin.val (hpys hEq); dsimp only at hv
      fin_cases a <;> fin_cases b <;> simp at hv <;> rfl
    · intro i; dsimp only [xs', ys']
      fin_cases i
      · exact ⟨(hpadj 0).2, (hpadj 1).1⟩
      · exact ⟨(hpadj 1).2, (hpadj 2).1⟩
      · exact ⟨(hpadj 2).2, (hpadj 3).1⟩
      · exact ⟨(hpadj 3).2, (hpadj 4).1⟩
      · exact ⟨(hpadj 4).2, hp5.symm ▸ hzv⟩
      · exact ⟨hp0.symm ▸ hzu, (hpadj 0).1⟩
  have hdisj' : Disjoint Pz L := disjoint_insert_left.mpr ⟨hzL, hdisj⟩
  exact bip_cycle_to_cycleGraph (by decide) hdisj' hcyc

private lemma r9_ord_path_of_hall {R : SimpleGraph V}
    {P A M : Finset V} {u v : V} (huv : u ≠ v)
    (hMsub : M ⊆ (A.erase u).erase v) (hMcard : M.card = 4)
    (ord : Fin 5 → V) (hord_inj : Function.Injective ord) (hordP : ∀ i : Fin 5, ord i ∈ P)
    (h0u : R.Adj (ord 0) u) (h4v : R.Adj (ord 4) v)
    (hHall : ∀ s : Finset M, s.card ≤ (s.biUnion fun m =>
      (univ : Finset (Fin 4)).filter fun g => R.Adj (ord ⟨g.val, by omega⟩) m.1 ∧ R.Adj (ord ⟨g.val + 1, by omega⟩) m.1).card) :
    HasBipPath (fun (p : P) (a : ↥(insert u (insert v A))) => R.Adj p.1 a.1) 5
      ⟨u, mem_insert_self _ _⟩ ⟨v, mem_insert_of_mem (mem_insert_self _ _)⟩ := by
  let Lbl : Finset V := insert u (insert v A)
  let t : M → Finset (Fin 4) := fun m =>
    (univ : Finset (Fin 4)).filter fun g => R.Adj (ord ⟨g.val, by omega⟩) m.1 ∧ R.Adj (ord ⟨g.val + 1, by omega⟩) m.1
  obtain ⟨f, hf_inj, hf_mem⟩ := hall_sdr t hHall
  have hf_bij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, by rw [Fintype.card_coe, hMcard, Fintype.card_fin]⟩
  let finv : Fin 4 → M := Function.surjInv hf_bij.2
  have hfinv_spec : ∀ g : Fin 4, f (finv g) = g := Function.surjInv_eq hf_bij.2
  have hfinv_inj : Function.Injective finv := fun g1 g2 hEq => by
    have := congrArg f hEq; rwa [hfinv_spec, hfinv_spec] at this
  have hfinv_adj : ∀ g : Fin 4, R.Adj (ord ⟨g.val, by omega⟩) (finv g).1 ∧ R.Adj (ord ⟨g.val + 1, by omega⟩) (finv g).1 := by
    intro g; have hm := hf_mem (finv g); rw [hfinv_spec g] at hm; exact (mem_filter.mp hm).2
  let xs : Fin 5 → P := fun i => ⟨ord i, hordP i⟩
  let ys : Fin 6 → Lbl := fun j =>
    if h0 : j.val = 0 then ⟨u, mem_insert_self _ _⟩
    else if h5 : j.val = 5 then ⟨v, mem_insert_of_mem (mem_insert_self _ _)⟩
    else ⟨(finv ⟨j.val - 1, by have := j.isLt; omega⟩).1,
      mem_insert_of_mem (mem_insert_of_mem (erase_subset _ _ (erase_subset _ _ (hMsub (finv _).2))))⟩
  have hm_ne_uv : ∀ m : M, m.1 ≠ u ∧ m.1 ≠ v := fun m =>
    ⟨(mem_erase.mp (erase_subset _ _ (hMsub m.2))).1, (mem_erase.mp (hMsub m.2)).1⟩
  refine ⟨xs, ys, fun a b h => hord_inj (congrArg Subtype.val h), ?_, rfl, rfl, ?_⟩
  · intro a b hEq; have hv := congrArg (Subtype.val : Lbl → V) hEq; dsimp only [ys] at hv
    split_ifs at hv with ha0 ha5 hb0 hb5 hb0 hb5
    · exact Fin.ext (by omega)
    · exact (huv hv).elim
    · exact ((hm_ne_uv _).1 hv.symm).elim
    · exact (huv hv.symm).elim
    · exact Fin.ext (by omega)
    · exact ((hm_ne_uv _).2 hv.symm).elim
    · exact ((hm_ne_uv _).1 hv).elim
    · exact ((hm_ne_uv _).2 hv).elim
    · have := congrArg Fin.val (hfinv_inj (Subtype.ext hv)); dsimp only at this
      have := a.isLt; have := b.isLt; exact Fin.ext (by omega)
  · intro i; fin_cases i
    · exact ⟨h0u, (hfinv_adj 0).1⟩
    · exact ⟨(hfinv_adj 0).2, (hfinv_adj 1).1⟩
    · exact ⟨(hfinv_adj 1).2, (hfinv_adj 2).1⟩
    · exact ⟨(hfinv_adj 2).2, (hfinv_adj 3).1⟩
    · exact ⟨(hfinv_adj 3).2, h4v⟩

omit [DecidableEq V] in
private lemma r9_ord_mk_ord {P : Finset V} {q1 q2 m0 m1 m2 : V}
    (hq1 : q1 ∈ P) (hq2 : q2 ∈ P) (hm0 : m0 ∈ P) (hm1 : m1 ∈ P) (hm2 : m2 ∈ P)
    (h12 : q1 ≠ q2) (h1m0 : q1 ≠ m0) (h1m1 : q1 ≠ m1) (h1m2 : q1 ≠ m2)
    (h2m0 : q2 ≠ m0) (h2m1 : q2 ≠ m1) (h2m2 : q2 ≠ m2)
    (hm01 : m0 ≠ m1) (hm02 : m0 ≠ m2) (hm12 : m1 ≠ m2) :
    ∃ ord : Fin 5 → V, Function.Injective ord ∧ (∀ i, ord i ∈ P) ∧
      ord 0 = q1 ∧ ord 1 = m0 ∧ ord 2 = m1 ∧ ord 3 = m2 ∧ ord 4 = q2 := by
  let ord : Fin 5 → V := fun i =>
    match i with | ⟨0, _⟩ => q1 | ⟨1, _⟩ => m0 | ⟨2, _⟩ => m1 | ⟨3, _⟩ => m2 | ⟨4, _⟩ => q2
  refine ⟨ord, ?_, fun i => by fin_cases i <;> assumption, rfl, rfl, rfl, rfl, rfl⟩
  intro a b hEq; fin_cases a <;> fin_cases b <;> simp only [ord] at hEq <;>
    first | rfl | exact (h12 hEq).elim | exact (h12 hEq.symm).elim |
      exact (h1m0 hEq).elim | exact (h1m0 hEq.symm).elim |
      exact (h1m1 hEq).elim | exact (h1m1 hEq.symm).elim |
      exact (h1m2 hEq).elim | exact (h1m2 hEq.symm).elim |
      exact (h2m0 hEq).elim | exact (h2m0 hEq.symm).elim |
      exact (h2m1 hEq).elim | exact (h2m1 hEq.symm).elim |
      exact (h2m2 hEq).elim | exact (h2m2 hEq.symm).elim |
      exact (hm01 hEq).elim | exact (hm01 hEq.symm).elim |
      exact (hm02 hEq).elim | exact (hm02 hEq.symm).elim |
      exact (hm12 hEq).elim | exact (hm12 hEq.symm).elim

omit [DecidableEq V] in
private lemma r9_ord_gap_lb {R : SimpleGraph V} {P : Finset V}
    (ord : Fin 5 → V) (hord_inj : Function.Injective ord) (hordP : ∀ i, ord i ∈ P) (m : V) :
    4 - 2 * (P.filter fun p => ¬ R.Adj p m).card ≤ ((univ : Finset (Fin 4)).filter fun g =>
      R.Adj (ord ⟨g.val, by omega⟩) m ∧ R.Adj (ord ⟨g.val + 1, by omega⟩) m).card := by
  let good := (univ : Finset (Fin 4)).filter fun g => R.Adj (ord ⟨g.val, by omega⟩) m ∧ R.Adj (ord ⟨g.val + 1, by omega⟩) m
  have hbad_le : (univ \ good).card ≤ 2 * (P.filter fun p => ¬ R.Adj p m).card := by
    have hbad_sub : univ \ good ⊆ (univ.filter fun g : Fin 4 => ¬ R.Adj (ord ⟨g.val, by omega⟩) m) ∪
        (univ.filter fun g : Fin 4 => ¬ R.Adj (ord ⟨g.val + 1, by omega⟩) m) := by
      intro g hg; have hng := (mem_sdiff.mp hg).2
      simp only [good, mem_filter, mem_univ, true_and, not_and] at hng
      by_cases h1 : R.Adj (ord ⟨g.val, by omega⟩) m
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, hng h1⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h1⟩)
    have hL : (univ.filter fun g : Fin 4 => ¬ R.Adj (ord ⟨g.val, by omega⟩) m).card ≤ (P.filter fun p => ¬ R.Adj p m).card :=
      card_le_card_of_injOn (fun g : Fin 4 => ord ⟨g.val, by omega⟩)
        (fun g hg => mem_filter.mpr ⟨hordP _, (mem_filter.mp hg).2⟩)
        (fun g1 _ g2 _ h => Fin.ext (by have := congrArg Fin.val (hord_inj h); dsimp only at this; exact this))
    have hR : (univ.filter fun g : Fin 4 => ¬ R.Adj (ord ⟨g.val + 1, by omega⟩) m).card ≤ (P.filter fun p => ¬ R.Adj p m).card :=
      card_le_card_of_injOn (fun g : Fin 4 => ord ⟨g.val + 1, by omega⟩)
        (fun g hg => mem_filter.mpr ⟨hordP _, (mem_filter.mp hg).2⟩)
        (fun g1 _ g2 _ h => Fin.ext (by have := congrArg Fin.val (hord_inj h); dsimp only at this; omega))
    exact (card_le_card hbad_sub).trans ((card_union_le _ _).trans (by omega))
  have hsd := card_sdiff_add_card_eq_card (subset_univ good)
  rw [card_univ, Fintype.card_fin] at hsd; change 4 - 2 * _ ≤ good.card; omega

private lemma r9_ord_pick_P3 {P : Finset V} (hP : P.card = 5) {q1 q2 : V}
    (hq1 : q1 ∈ P) (hq2 : q2 ∈ P) (hq12 : q1 ≠ q2) :
    ∃ m0 m1 m2 : V, m0 ∈ P ∧ m1 ∈ P ∧ m2 ∈ P ∧
      q1 ≠ m0 ∧ q1 ≠ m1 ∧ q1 ≠ m2 ∧ q2 ≠ m0 ∧ q2 ≠ m1 ∧ q2 ≠ m2 ∧ m0 ≠ m1 ∧ m0 ≠ m2 ∧ m1 ≠ m2 := by
  let P3 := (P.erase q1).erase q2
  have hP3c : P3.card = 3 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hq12.symm, hq2⟩), card_erase_of_mem hq1, hP]
  let e3 : Fin 3 ≃ P3 := (P3.equivFinOfCardEq hP3c).symm
  have hm : ∀ j : Fin 3, (e3 j).1 ∈ P ∧ (e3 j).1 ≠ q2 ∧ (e3 j).1 ≠ q1 := fun j =>
    ⟨erase_subset _ _ (erase_subset _ _ (e3 j).2), (mem_erase.mp (e3 j).2).1, (mem_erase.mp (erase_subset _ _ (e3 j).2)).1⟩
  have hne : ∀ i j : Fin 3, i ≠ j → (e3 i).1 ≠ (e3 j).1 := fun i j hij h => hij (e3.injective (Subtype.ext h))
  exact ⟨(e3 0).1, (e3 1).1, (e3 2).1, (hm 0).1, (hm 1).1, (hm 2).1,
    (hm 0).2.2.symm, (hm 1).2.2.symm, (hm 2).2.2.symm,
    (hm 0).2.1.symm, (hm 1).2.1.symm, (hm 2).2.1.symm,
    hne 0 1 (by decide), hne 0 2 (by decide), hne 1 2 (by decide)⟩

private lemma r9_ord_case_le2 {R : SimpleGraph V}
    {P A M : Finset V} {u v p1 p2 : V}
    (hP : P.card = 5) (huv : u ≠ v) (hp1 : p1 ∈ P) (hp2 : p2 ∈ P) (hp12 : p1 ≠ p2)
    (hRp1 : R.Adj p1 u) (hRp2 : R.Adj p2 v)
    (hMsub : M ⊆ (A.erase u).erase v) (hMcard : M.card = 4)
    (hsum_le2 : ∑ m ∈ M, (P.filter fun p => ¬ R.Adj p m).card ≤ 2) :
    HasBipPath (fun (p : P) (a : ↥(insert u (insert v A))) => R.Adj p.1 a.1) 5
      ⟨u, mem_insert_self _ _⟩ ⟨v, mem_insert_of_mem (mem_insert_self _ _)⟩ := by
  let om (a : V) : ℕ := (P.filter fun p => ¬ R.Adj p a).card
  change ∑ m ∈ M, om m ≤ 2 at hsum_le2
  by_cases hex2 : ∃ m0 ∈ M, om m0 = 2
  · obtain ⟨m0, hm0M, hm0_2⟩ := hex2
    have hother0 : ∀ m ∈ M, m ≠ m0 → om m = 0 := by
      intro m hm hne
      have hle := add_sum_erase M om hm0M
      have hle2 := add_sum_erase (M.erase m0) om (mem_erase.mpr ⟨hne, hm⟩)
      omega
    have hm0_hit : (P.filter fun p => R.Adj p m0).card = 3 := by
      have hpart := Finset.card_filter_add_card_filter_not (s := P) (p := fun p => R.Adj p m0)
      change (P.filter fun p => R.Adj p m0).card + om m0 = P.card at hpart; omega
    let P3 := (P.erase p1).erase p2
    have hP3c : P3.card = 3 := by rw [card_erase_of_mem (mem_erase.mpr ⟨hp12.symm, hp2⟩), card_erase_of_mem hp1, hP]
    have hmem3 : ∀ q ∈ P3, q ∈ P ∧ q ≠ p2 ∧ q ≠ p1 := fun q hq =>
      ⟨erase_subset _ _ (erase_subset _ _ hq), (mem_erase.mp hq).1, (mem_erase.mp (erase_subset _ _ hq)).1⟩
    have hex_ord : ∃ ord : Fin 5 → V, Function.Injective ord ∧ (∀ i, ord i ∈ P) ∧
        ord 0 = p1 ∧ ord 4 = p2 ∧
        ∃ g0 : Fin 4, R.Adj (ord ⟨g0.val, by omega⟩) m0 ∧ R.Adj (ord ⟨g0.val + 1, by omega⟩) m0 := by
      by_cases h1 : R.Adj p1 m0
      · have hP3_hit : (P3.filter fun p => R.Adj p m0).Nonempty := by
          rw [← card_pos]
          have hsub : P.filter (fun p => R.Adj p m0) ⊆ insert p1 (insert p2 (P3.filter fun p => R.Adj p m0)) := by
            intro p hp; by_cases hp1' : p = p1
            · exact hp1' ▸ mem_insert_self _ _
            · by_cases hp2' : p = p2
              · exact hp2' ▸ mem_insert_of_mem (mem_insert_self _ _)
              · exact mem_insert_of_mem (mem_insert_of_mem (mem_filter.mpr ⟨mem_erase.mpr ⟨hp2', mem_erase.mpr ⟨hp1', (mem_filter.mp hp).1⟩⟩, (mem_filter.mp hp).2⟩))
          have hle1 := card_le_card hsub
          have hle2 := card_insert_le p1 (insert p2 (P3.filter fun p => R.Adj p m0))
          have hle3 := card_insert_le p2 (P3.filter fun p => R.Adj p m0)
          omega
        obtain ⟨q0, hq0⟩ := hP3_hit
        have hq0_P3 : q0 ∈ P3 := (mem_filter.mp hq0).1; have hq0_R : R.Adj q0 m0 := (mem_filter.mp hq0).2
        have hrem2 : (P3.erase q0).card = 2 := by rw [card_erase_of_mem hq0_P3, hP3c]
        obtain ⟨q1, q2, hq12, hrem_eq⟩ := card_eq_two.mp hrem2
        have hq1_P3 : q1 ∈ P3 := erase_subset _ _ (hrem_eq.symm ▸ mem_insert_self _ _)
        have hq2_P3 : q2 ∈ P3 := erase_subset _ _ (hrem_eq.symm ▸ mem_insert_of_mem (mem_singleton_self _))
        have hq10 : q1 ≠ q0 := (mem_erase.mp (hrem_eq.symm ▸ mem_insert_self _ _)).1
        have hq20 : q2 ≠ q0 := (mem_erase.mp (hrem_eq.symm ▸ mem_insert_of_mem (mem_singleton_self _))).1
        obtain ⟨ord, hinj, hmem, h0, h1', _, _, h4⟩ := r9_ord_mk_ord hp1 hp2
          (hmem3 q0 hq0_P3).1 (hmem3 q1 hq1_P3).1 (hmem3 q2 hq2_P3).1 hp12
          (hmem3 q0 hq0_P3).2.2.symm (hmem3 q1 hq1_P3).2.2.symm (hmem3 q2 hq2_P3).2.2.symm
          (hmem3 q0 hq0_P3).2.1.symm (hmem3 q1 hq1_P3).2.1.symm (hmem3 q2 hq2_P3).2.1.symm
          hq10.symm hq20.symm hq12
        exact ⟨ord, hinj, hmem, h0, h4, 0,
          by change R.Adj (ord 0) m0; rw [h0]; exact h1,
          by change R.Adj (ord 1) m0; rw [h1']; exact hq0_R⟩
      · have hP3_hit2 : 2 ≤ (P3.filter fun p => R.Adj p m0).card := by
          have hsub : P.filter (fun p => R.Adj p m0) ⊆ insert p2 (P3.filter fun p => R.Adj p m0) := by
            intro p hp; by_cases hp1' : p = p1
            · exact (h1 (hp1' ▸ (mem_filter.mp hp).2)).elim
            · by_cases hp2' : p = p2
              · exact hp2' ▸ mem_insert_self _ _
              · exact mem_insert_of_mem (mem_filter.mpr ⟨mem_erase.mpr ⟨hp2', mem_erase.mpr ⟨hp1', (mem_filter.mp hp).1⟩⟩, (mem_filter.mp hp).2⟩)
          have hle := (card_le_card hsub).trans (card_insert_le _ _); omega
        obtain ⟨q0, hq0, q1, hq1, hq01⟩ := one_lt_card.mp (by omega : 1 < (P3.filter fun p => R.Adj p m0).card)
        have hq0_P3 : q0 ∈ P3 := (mem_filter.mp hq0).1; have hq0_R : R.Adj q0 m0 := (mem_filter.mp hq0).2
        have hq1_P3 : q1 ∈ P3 := (mem_filter.mp hq1).1; have hq1_R : R.Adj q1 m0 := (mem_filter.mp hq1).2
        have hrem1 : ((P3.erase q0).erase q1).card = 1 := by
          rw [card_erase_of_mem (mem_erase.mpr ⟨hq01.symm, hq1_P3⟩), card_erase_of_mem hq0_P3, hP3c]
        obtain ⟨q2, hrem_eq⟩ := card_eq_one.mp hrem1
        have hq2_mem : q2 ∈ (P3.erase q0).erase q1 := hrem_eq.symm ▸ mem_singleton_self _
        have hq2_P3 : q2 ∈ P3 := erase_subset _ _ (erase_subset _ _ hq2_mem)
        have hq21 : q2 ≠ q1 := (mem_erase.mp hq2_mem).1
        have hq20 : q2 ≠ q0 := (mem_erase.mp (erase_subset _ _ hq2_mem)).1
        obtain ⟨ord, hinj, hmem, h0, h1', h2', _, h4⟩ := r9_ord_mk_ord hp1 hp2
          (hmem3 q0 hq0_P3).1 (hmem3 q1 hq1_P3).1 (hmem3 q2 hq2_P3).1 hp12
          (hmem3 q0 hq0_P3).2.2.symm (hmem3 q1 hq1_P3).2.2.symm (hmem3 q2 hq2_P3).2.2.symm
          (hmem3 q0 hq0_P3).2.1.symm (hmem3 q1 hq1_P3).2.1.symm (hmem3 q2 hq2_P3).2.1.symm
          hq01 hq20.symm hq21.symm
        exact ⟨ord, hinj, hmem, h0, h4, 1,
          by change R.Adj (ord 1) m0; rw [h1']; exact hq0_R,
          by change R.Adj (ord 2) m0; rw [h2']; exact hq1_R⟩
    obtain ⟨ord, hinj, hmem, h0, h4, g0, hg0L, hg0R⟩ := hex_ord
    refine r9_ord_path_of_hall huv hMsub hMcard ord hinj hmem (h0.symm ▸ hRp1) (h4.symm ▸ hRp2) fun s => ?_
    let gapF : M → Finset (Fin 4) := fun m =>
      (univ : Finset (Fin 4)).filter fun g => R.Adj (ord ⟨g.val, by omega⟩) m.1 ∧ R.Adj (ord ⟨g.val + 1, by omega⟩) m.1
    change s.card ≤ (s.biUnion gapF).card
    by_cases hs0 : s.card = 0
    · omega
    · by_cases hex_good : ∃ m ∈ s, m.1 ≠ m0
      · obtain ⟨m, hms, hne⟩ := hex_good
        have hm0 : om m.1 = 0 := hother0 m.1 m.2 hne
        have h4g : 4 ≤ (gapF m).card := by have := r9_ord_gap_lb (R := R) ord hinj hmem m.1; change 4 - 2 * om m.1 ≤ (gapF m).card at this; omega
        have hle1 : 4 ≤ (s.biUnion gapF).card := h4g.trans (card_le_card (subset_biUnion_of_mem gapF hms))
        have hs_le4 : s.card ≤ 4 := (card_le_univ s).trans (by rw [Fintype.card_coe, hMcard])
        omega
      · push Not at hex_good
        have hs_le1 : s.card ≤ 1 := by
          have hsub : s ⊆ {⟨m0, hm0M⟩} := fun m hm => mem_singleton.mpr (Subtype.ext (hex_good m hm))
          exact (card_le_card hsub).trans (by simp)
        obtain ⟨m, hms⟩ := card_pos.mp (by omega : 0 < s.card)
        have hm_eq : m.1 = m0 := hex_good m hms
        have hg0_in : g0 ∈ s.biUnion gapF := mem_biUnion.mpr ⟨m, hms, mem_filter.mpr ⟨mem_univ _, hm_eq ▸ hg0L, hm_eq ▸ hg0R⟩⟩
        have hpos : 1 ≤ (s.biUnion gapF).card := card_pos.mpr ⟨g0, hg0_in⟩
        omega
  · push Not at hex2
    have hall_le1 : ∀ m ∈ M, om m ≤ 1 := fun m hm => by
      have hle := add_sum_erase M om hm; have hne2 := hex2 m hm; omega
    obtain ⟨m0, m1, m2, hm0, hm1, hm2, h10, h11, h12, h20, h21, h22, hm01, hm02, hm12⟩ := r9_ord_pick_P3 hP hp1 hp2 hp12
    obtain ⟨ord, hinj, hmem, h0, _, _, _, h4⟩ := r9_ord_mk_ord hp1 hp2 hm0 hm1 hm2 hp12 h10 h11 h12 h20 h21 h22 hm01 hm02 hm12
    refine r9_ord_path_of_hall huv hMsub hMcard ord hinj hmem (h0.symm ▸ hRp1) (h4.symm ▸ hRp2) fun s => ?_
    let gapF : M → Finset (Fin 4) := fun m =>
      (univ : Finset (Fin 4)).filter fun g => R.Adj (ord ⟨g.val, by omega⟩) m.1 ∧ R.Adj (ord ⟨g.val + 1, by omega⟩) m.1
    change s.card ≤ (s.biUnion gapF).card
    by_cases hs0 : s.card = 0
    · omega
    · by_cases hex0 : ∃ m ∈ s, om m.1 = 0
      · obtain ⟨m, hms, hm0'⟩ := hex0
        have h4g : 4 ≤ (gapF m).card := by have := r9_ord_gap_lb (R := R) ord hinj hmem m.1; change 4 - 2 * om m.1 ≤ (gapF m).card at this; omega
        have hle1 : 4 ≤ (s.biUnion gapF).card := h4g.trans (card_le_card (subset_biUnion_of_mem gapF hms))
        have hs_le4 : s.card ≤ 4 := (card_le_univ s).trans (by rw [Fintype.card_coe, hMcard])
        omega
      · push Not at hex0
        have hs_le2 : s.card ≤ 2 := by
          have hsub : s.image Subtype.val ⊆ M := fun x hx => by obtain ⟨m, _, rfl⟩ := mem_image.mp hx; exact m.2
          have hsum_s : s.card ≤ ∑ x ∈ s.image Subtype.val, om x := by
            calc s.card = (s.image Subtype.val).card := (card_image_of_injective _ Subtype.val_injective).symm
              _ = ∑ _x ∈ s.image Subtype.val, 1 := by simp
              _ ≤ _ := sum_le_sum fun x hx => by
                  obtain ⟨m, hms, rfl⟩ := mem_image.mp hx; have := hex0 m hms; omega
          have hle := sum_le_sum_of_subset (f := om) hsub; omega
        obtain ⟨m, hms⟩ := card_pos.mp (by omega : 0 < s.card)
        have h2g : 2 ≤ (gapF m).card := by
          have hlb := r9_ord_gap_lb (R := R) ord hinj hmem m.1; have h1 := hall_le1 m.1 m.2
          change 4 - 2 * om m.1 ≤ (gapF m).card at hlb; omega
        exact hs_le2.trans (h2g.trans (card_le_card (subset_biUnion_of_mem gapF hms)))

private lemma r9_ord_case_eq3 {R : SimpleGraph V}
    {P A M : Finset V} {u v p1 p2 : V}
    (hP : P.card = 5) (huv : u ≠ v) (hp1 : p1 ∈ P) (hp2 : p2 ∈ P) (hp12 : p1 ≠ p2)
    (hRp1 : R.Adj p1 u) (hRp2 : R.Adj p2 v)
    (hMsub : M ⊆ (A.erase u).erase v) (hMcard : M.card = 4)
    (hall_le1 : ∀ m ∈ M, (P.filter fun p => ¬ R.Adj p m).card ≤ 1)
    (hM3 : ∑ m ∈ M, (P.filter fun p => ¬ R.Adj p m).card = 3)
    (hu_allP : ∀ p ∈ P, R.Adj p u) (hv_allP : ∀ p ∈ P, R.Adj p v) :
    HasBipPath (fun (p : P) (a : ↥(insert u (insert v A))) => R.Adj p.1 a.1) 5
      ⟨u, mem_insert_self _ _⟩ ⟨v, mem_insert_of_mem (mem_insert_self _ _)⟩ := by
  let om (a : V) : ℕ := (P.filter fun p => ¬ R.Adj p a).card
  let M1 := M.filter fun m => om m = 1
  have hM1_card : M1.card = 3 := by
    have hsplit := sum_sdiff (filter_subset (fun m => om m = 1) M) (f := om)
    have h1 : ∑ m ∈ M1, om m = M1.card := by
      rw [sum_congr rfl fun m hm => (mem_filter.mp hm).2, sum_const, smul_eq_mul, mul_one]
    have h0 : ∑ m ∈ M \ M1, om m = 0 := by
      refine sum_eq_zero fun m hm => ?_
      have hle := hall_le1 m (mem_sdiff.mp hm).1
      have hnot := (mem_sdiff.mp hm).2; simp only [M1, mem_filter, not_and] at hnot
      have := hnot (mem_sdiff.mp hm).1; change om m ≤ 1 at hle; omega
    change ∑ m ∈ M \ M1, _ + ∑ m ∈ M1, _ = _ at hsplit; change ∑ m ∈ M, om m = 3 at hM3; omega
  by_cases hsame : ∃ rstar ∈ P, ∀ m ∈ M1, ¬ R.Adj rstar m
  · obtain ⟨rstar, hrstarP, hrstar_miss⟩ := hsame
    obtain ⟨p2', hp2'⟩ := card_pos.mp (by rw [card_erase_of_mem hrstarP, hP]; omega : 0 < (P.erase rstar).card)
    have hp2'P : p2' ∈ P := erase_subset _ _ hp2'
    have hne_end : rstar ≠ p2' := (mem_erase.mp hp2').1.symm
    obtain ⟨m0, m1, m2, hm0, hm1, hm2, h10, h11, h12, h20, h21, h22, hm01, hm02, hm12⟩ := r9_ord_pick_P3 hP hrstarP hp2'P hne_end
    obtain ⟨ord, hinj, hmem, h0, _, _, _, h4⟩ := r9_ord_mk_ord hrstarP hp2'P hm0 hm1 hm2 hne_end h10 h11 h12 h20 h21 h22 hm01 hm02 hm12
    refine r9_ord_path_of_hall huv hMsub hMcard ord hinj hmem (h0.symm ▸ hu_allP rstar hrstarP) (h4.symm ▸ hv_allP p2' hp2'P) fun s => ?_
    let gapF : M → Finset (Fin 4) := fun m =>
      (univ : Finset (Fin 4)).filter fun g => R.Adj (ord ⟨g.val, by omega⟩) m.1 ∧ R.Adj (ord ⟨g.val + 1, by omega⟩) m.1
    change s.card ≤ (s.biUnion gapF).card
    by_cases hs0 : s.card = 0
    · omega
    · by_cases hex0 : ∃ m ∈ s, om m.1 = 0
      · obtain ⟨m, hms, hm0'⟩ := hex0
        have h4g : 4 ≤ (gapF m).card := by have := r9_ord_gap_lb (R := R) ord hinj hmem m.1; change 4 - 2 * om m.1 ≤ (gapF m).card at this; omega
        have hle1 : 4 ≤ (s.biUnion gapF).card := h4g.trans (card_le_card (subset_biUnion_of_mem gapF hms))
        have hs_le4 : s.card ≤ 4 := (card_le_univ s).trans (by rw [Fintype.card_coe, hMcard])
        omega
      · push Not at hex0
        have hs_le3 : s.card ≤ 3 := by
          have hsub : s.image Subtype.val ⊆ M1 := fun x hx => by
            obtain ⟨m, hms, rfl⟩ := mem_image.mp hx
            have hle := hall_le1 m.1 m.2; have := hex0 m hms; change om m.1 ≤ 1 at hle
            exact mem_filter.mpr ⟨m.2, by omega⟩
          calc s.card = (s.image Subtype.val).card := (card_image_of_injective _ Subtype.val_injective).symm
            _ ≤ M1.card := card_le_card hsub
            _ = 3 := hM1_card
        obtain ⟨m, hms⟩ := card_pos.mp (by omega : 0 < s.card)
        have hmM1 : m.1 ∈ M1 := mem_filter.mpr ⟨m.2, by have hle := hall_le1 m.1 m.2; have := hex0 m hms; change om m.1 ≤ 1 at hle; omega⟩
        have hall_ne : ∀ i : Fin 5, 0 < i.val → R.Adj (ord i) m.1 := by
          intro i hi; by_contra hnot
          have hne0 : ord i ≠ rstar := fun h => by
            have hval := congrArg Fin.val (hinj (h.trans h0.symm)); change i.val = 0 at hval; omega
          have hsub2 : ({ord i, rstar} : Finset V) ⊆ P.filter fun p => ¬ R.Adj p m.1 := by
            intro p hp; simp only [mem_insert, mem_singleton] at hp; rcases hp with rfl | rfl
            · exact mem_filter.mpr ⟨hmem i, hnot⟩
            · exact mem_filter.mpr ⟨hrstarP, hrstar_miss m.1 hmM1⟩
          have hle := card_le_card hsub2; rw [card_pair hne0] at hle
          have := (mem_filter.mp hmM1).2; change (P.filter fun p => ¬ R.Adj p m.1).card = 1 at this; omega
        have hsub3 : ({1, 2, 3} : Finset (Fin 4)) ⊆ gapF m := by
          intro g hg; simp only [mem_insert, mem_singleton] at hg
          rcases hg with rfl | rfl | rfl <;> exact mem_filter.mpr ⟨mem_univ _, hall_ne _ (by dsimp only; omega), hall_ne _ (by dsimp only; omega)⟩
        have h3 : 3 ≤ (gapF m).card := (by decide : ({1, 2, 3} : Finset (Fin 4)).card = 3).symm.le.trans (card_le_card hsub3)
        exact hs_le3.trans (h3.trans (card_le_card (subset_biUnion_of_mem gapF hms)))
  · push Not at hsame
    obtain ⟨m0, m1, m2, hm0, hm1, hm2, h10, h11, h12, h20, h21, h22, hm01, hm02, hm12⟩ := r9_ord_pick_P3 hP hp1 hp2 hp12
    obtain ⟨ord, hinj, hmem, h0, _, _, _, h4⟩ := r9_ord_mk_ord hp1 hp2 hm0 hm1 hm2 hp12 h10 h11 h12 h20 h21 h22 hm01 hm02 hm12
    refine r9_ord_path_of_hall huv hMsub hMcard ord hinj hmem (h0.symm ▸ hRp1) (h4.symm ▸ hRp2) fun s => ?_
    let gapF : M → Finset (Fin 4) := fun m =>
      (univ : Finset (Fin 4)).filter fun g => R.Adj (ord ⟨g.val, by omega⟩) m.1 ∧ R.Adj (ord ⟨g.val + 1, by omega⟩) m.1
    change s.card ≤ (s.biUnion gapF).card
    by_cases hs0 : s.card = 0
    · omega
    · by_cases hex0 : ∃ m ∈ s, om m.1 = 0
      · obtain ⟨m, hms, hm0'⟩ := hex0
        have h4g : 4 ≤ (gapF m).card := by have := r9_ord_gap_lb (R := R) ord hinj hmem m.1; change 4 - 2 * om m.1 ≤ (gapF m).card at this; omega
        have hle1 : 4 ≤ (s.biUnion gapF).card := h4g.trans (card_le_card (subset_biUnion_of_mem gapF hms))
        have hs_le4 : s.card ≤ 4 := (card_le_univ s).trans (by rw [Fintype.card_coe, hMcard])
        omega
      · push Not at hex0
        have hs_le3 : s.card ≤ 3 := by
          have hsub : s.image Subtype.val ⊆ M1 := fun x hx => by
            obtain ⟨m, hms, rfl⟩ := mem_image.mp hx
            have hle := hall_le1 m.1 m.2; have := hex0 m hms; change om m.1 ≤ 1 at hle
            exact mem_filter.mpr ⟨m.2, by omega⟩
          calc s.card = (s.image Subtype.val).card := (card_image_of_injective _ Subtype.val_injective).symm
            _ ≤ M1.card := card_le_card hsub
            _ = 3 := hM1_card
        by_cases hs_le2 : s.card ≤ 2
        · obtain ⟨m, hms⟩ := card_pos.mp (by omega : 0 < s.card)
          have h2g : 2 ≤ (gapF m).card := by
            have := r9_ord_gap_lb (R := R) ord hinj hmem m.1; have hle := hall_le1 m.1 m.2
            change 4 - 2 * om m.1 ≤ (gapF m).card at this; change om m.1 ≤ 1 at hle; omega
          exact hs_le2.trans (h2g.trans (card_le_card (subset_biUnion_of_mem gapF hms)))
        · have hs_eqM1 : s.image Subtype.val = M1 := by
            refine eq_of_subset_of_card_le (fun x hx => by
              obtain ⟨m, hms, rfl⟩ := mem_image.mp hx
              have hle := hall_le1 m.1 m.2; have := hex0 m hms; change om m.1 ≤ 1 at hle
              exact mem_filter.mpr ⟨m.2, by omega⟩) (by rw [card_image_of_injective _ Subtype.val_injective, hM1_card]; omega)
          by_contra hlt3
          let U := s.biUnion gapF
          have hU_le2 : U.card ≤ 2 := by rw [not_le] at hlt3; change U.card < s.card at hlt3; omega
          have hcompl_ge2 : 2 ≤ (univ \ U).card := by
            have hsd := card_sdiff_add_card_eq_card (subset_univ U); rw [card_univ, Fintype.card_fin] at hsd; omega
          obtain ⟨g1, hg1, g2, hg2, hg12⟩ := one_lt_card.mp (by omega : 1 < (univ \ U).card)
          have hcommon : ∃ k : Fin 5, ∀ m ∈ M1, ¬ R.Adj (ord k) m := by
            have hmiss_both : ∀ m ∈ M1, ∃ k : Fin 5,
                (k.val = g1.val ∨ k.val = g1.val + 1) ∧ (k.val = g2.val ∨ k.val = g2.val + 1) ∧ ¬ R.Adj (ord k) m := by
              intro m hm
              obtain ⟨m', hm's, rfl⟩ := mem_image.mp (hs_eqM1.symm ▸ hm)
              have hnot1 : ¬ (R.Adj (ord ⟨g1.val, by omega⟩) m'.1 ∧ R.Adj (ord ⟨g1.val + 1, by omega⟩) m'.1) := fun h =>
                (mem_sdiff.mp hg1).2 (mem_biUnion.mpr ⟨m', hm's, mem_filter.mpr ⟨mem_univ _, h⟩⟩)
              have hnot2 : ¬ (R.Adj (ord ⟨g2.val, by omega⟩) m'.1 ∧ R.Adj (ord ⟨g2.val + 1, by omega⟩) m'.1) := fun h =>
                (mem_sdiff.mp hg2).2 (mem_biUnion.mpr ⟨m', hm's, mem_filter.mpr ⟨mem_univ _, h⟩⟩)
              have hex1 : ∃ k1 : Fin 5, (k1.val = g1.val ∨ k1.val = g1.val + 1) ∧ ¬ R.Adj (ord k1) m'.1 := by
                by_cases h : R.Adj (ord ⟨g1.val, by omega⟩) m'.1
                · exact ⟨⟨g1.val + 1, by omega⟩, Or.inr rfl, fun h2 => hnot1 ⟨h, h2⟩⟩
                · exact ⟨⟨g1.val, by omega⟩, Or.inl rfl, h⟩
              have hex2 : ∃ k2 : Fin 5, (k2.val = g2.val ∨ k2.val = g2.val + 1) ∧ ¬ R.Adj (ord k2) m'.1 := by
                by_cases h : R.Adj (ord ⟨g2.val, by omega⟩) m'.1
                · exact ⟨⟨g2.val + 1, by omega⟩, Or.inr rfl, fun h2 => hnot2 ⟨h, h2⟩⟩
                · exact ⟨⟨g2.val, by omega⟩, Or.inl rfl, h⟩
              obtain ⟨k1, hk1, hR1⟩ := hex1; obtain ⟨k2, hk2, hR2⟩ := hex2
              have hk12 : k1 = k2 := by
                by_contra hne
                have hsub2 : ({ord k1, ord k2} : Finset V) ⊆ P.filter fun p => ¬ R.Adj p m'.1 := by
                  intro p hp; simp only [mem_insert, mem_singleton] at hp; rcases hp with rfl | rfl
                  · exact mem_filter.mpr ⟨hmem k1, hR1⟩
                  · exact mem_filter.mpr ⟨hmem k2, hR2⟩
                have hle := card_le_card hsub2; rw [card_pair (fun h => hne (hinj h))] at hle
                have := (mem_filter.mp hm).2; change (P.filter fun p => ¬ R.Adj p m'.1).card = 1 at this; omega
              exact ⟨k1, hk1, hk12 ▸ hk2, hR1⟩
            obtain ⟨m0', hm0'⟩ := card_pos.mp (by omega : 0 < M1.card)
            obtain ⟨k0, hk01, hk02, _⟩ := hmiss_both m0' hm0'
            refine ⟨k0, fun m hm => ?_⟩
            obtain ⟨k, hk1, hk2, hRk⟩ := hmiss_both m hm
            have hkEq : k = k0 := Fin.ext (by have : g1.val ≠ g2.val := fun h => hg12 (Fin.ext h); omega)
            exact hkEq ▸ hRk
          obtain ⟨k, hk⟩ := hcommon
          obtain ⟨m, hm, hR⟩ := hsame (ord k) (hmem k)
          exact hk m hm hR

/-- **Ordinary Ten-Path Lemma (Section 3):**
    Given a 5-set `P` and a family `A` (`|A| >= 7`) with at most 4 total red omissions on `P × A`,
    any two distinct labels `u ≠ v` with distinct red representatives `p1 ≠ p2 ∈ P` have a red
    10-edge alternating path through all 5 rows of `P` and 4 interior labels in `A \ {u, v}`! -/
theorem ordinary_ten_path {R : SimpleGraph V}
    {P A : Finset V} {u v p1 p2 : V}
    (hP : P.card = 5) (hA : 7 ≤ A.card)
    (_hdisj : Disjoint P (insert u (insert v A)))
    (hom : ((P ×ˢ A).filter fun e => ¬ R.Adj e.1 e.2).card ≤ 4)
    (huv : u ≠ v) (hp1 : p1 ∈ P) (hp2 : p2 ∈ P) (hp12 : p1 ≠ p2)
    (hRp1 : R.Adj p1 u) (hRp2 : R.Adj p2 v) :
    HasBipPath (fun (p : P) (a : ↥(insert u (insert v A))) => R.Adj p.1 a.1) 5
      ⟨u, mem_insert_self _ _⟩ ⟨v, mem_insert_of_mem (mem_insert_self _ _)⟩ := by
  let om (a : V) : ℕ := (P.filter fun p => ¬ R.Adj p a).card
  have hsum_omA : ∑ a ∈ A, om a ≤ 4 := by
    have hEq : ∑ a ∈ A, om a = ((P ×ˢ A).filter fun e => ¬ R.Adj e.1 e.2).card := by
      simp_rw [om, card_filter]; rw [sum_comm]
      have hprod : ∑ p ∈ P, ∑ a ∈ A, (if ¬ R.Adj p a then 1 else 0) =
          ∑ e ∈ P ×ˢ A, (if ¬ R.Adj e.1 e.2 then 1 else 0) :=
        (sum_product (s := P) (t := A) (f := fun e : V × V => if ¬ R.Adj e.1 e.2 then 1 else 0)).symm
      rw [hprod, ← card_filter]
    omega
  let Aint : Finset V := (A.erase u).erase v
  have hAint_ge5 : 5 ≤ Aint.card := by
    have h1 : A.card - 1 ≤ (A.erase u).card := by
      by_cases hu : u ∈ A; rw [card_erase_of_mem hu]; rw [erase_eq_of_notMem hu]; omega
    have h2 : (A.erase u).card - 1 ≤ Aint.card := by
      by_cases hv : v ∈ A.erase u; rw [card_erase_of_mem hv]; dsimp only [Aint]; rw [erase_eq_of_notMem hv]; omega
    omega
  have hM_ne : (Aint.powersetCard 4).Nonempty := by
    obtain ⟨M0, hM0s, hM0c⟩ := exists_subset_card_eq (by omega : 4 ≤ Aint.card)
    exact ⟨M0, mem_powersetCard.mpr ⟨hM0s, hM0c⟩⟩
  obtain ⟨M, hM_mem, hM_min⟩ := exists_min_image (Aint.powersetCard 4) (fun S => ∑ m ∈ S, om m) hM_ne
  obtain ⟨hMsub, hMcard⟩ := mem_powersetCard.mp hM_mem
  have hM_ext : ∀ z ∈ Aint \ M, ∀ m ∈ M, om m ≤ om z := by
    intro z hz m hm
    have hzA : z ∈ Aint := (mem_sdiff.mp hz).1; have hzM : z ∉ M := (mem_sdiff.mp hz).2
    let M' := insert z (M.erase m)
    have hM'sub : M' ⊆ Aint := insert_subset hzA ((erase_subset _ _).trans hMsub)
    have hM'card : M'.card = 4 := by
      rw [card_insert_of_notMem (fun h => hzM (erase_subset _ _ h)), card_erase_of_mem hm, hMcard]
    have hle := hM_min M' (mem_powersetCard.mpr ⟨hM'sub, hM'card⟩)
    rw [sum_insert (fun h => hzM (erase_subset _ _ h))] at hle
    have hadd := add_sum_erase M om hm; omega
  have hAint_om_le4 : ∑ a ∈ Aint, om a ≤ 4 :=
    (sum_le_sum_of_subset (s := Aint) (t := A) ((erase_subset _ _).trans (erase_subset _ _))).trans hsum_omA
  have hM_sum_le3 : ∑ m ∈ M, om m ≤ 3 := by
    obtain ⟨z0, hz0⟩ := card_pos.mp (by have hsd := card_sdiff_add_card_eq_card hMsub; omega : 0 < (Aint \ M).card)
    have hsum_ins : ∑ m ∈ M, om m + om z0 ≤ 4 := by
      have hle := sum_le_sum_of_subset (f := om) (insert_subset (mem_sdiff.mp hz0).1 hMsub)
      rw [sum_insert (mem_sdiff.mp hz0).2] at hle; omega
    by_contra hge4
    have hall0 : ∀ m ∈ M, om m = 0 := fun m hm => by have := hM_ext z0 hz0 m hm; omega
    have h0 : ∑ m ∈ M, om m = 0 := by rw [sum_congr rfl hall0, sum_const_zero]
    omega
  by_cases hsum_le2 : ∑ m ∈ M, om m ≤ 2
  · exact r9_ord_case_le2 hP huv hp1 hp2 hp12 hRp1 hRp2 hMsub hMcard hsum_le2
  · have hM3 : ∑ m ∈ M, om m = 3 := by omega
    obtain ⟨z0, hz0⟩ := card_pos.mp (by have hsd := card_sdiff_add_card_eq_card hMsub; omega : 0 < (Aint \ M).card)
    have hsum_ins : ∑ m ∈ M, om m + om z0 ≤ 4 := by
      have hle := sum_le_sum_of_subset (f := om) (insert_subset (mem_sdiff.mp hz0).1 hMsub)
      rw [sum_insert (mem_sdiff.mp hz0).2] at hle; omega
    have hall_le1 : ∀ m ∈ M, om m ≤ 1 := fun m hm => (hM_ext z0 hz0 m hm).trans (by omega)
    have hz0_ge1 : 1 ≤ om z0 := by
      by_contra h0; have hall0 : ∀ m ∈ M, om m = 0 := fun m hm => by have := hM_ext z0 hz0 m hm; omega
      have : ∑ m ∈ M, om m = 0 := by rw [sum_congr rfl hall0, sum_const_zero]
      omega
    have hAint_sum4 : ∑ a ∈ Aint, om a = 4 := by
      have hle := sum_le_sum_of_subset (f := om) (insert_subset (mem_sdiff.mp hz0).1 hMsub)
      rw [sum_insert (mem_sdiff.mp hz0).2] at hle; omega
    have hom_outside0 : ∀ a ∈ A \ Aint, om a = 0 := by
      intro a ha
      have hsplit := sum_sdiff (s₁ := Aint) (s₂ := A) ((erase_subset _ _).trans (erase_subset _ _)) (f := om)
      have hle : om a ≤ ∑ x ∈ A \ Aint, om x := single_le_sum (fun _ _ => Nat.zero_le _) ha
      omega
    have hAint_eq5 : Aint.card = 5 := by
      by_contra hne5
      have hdiff2 : 2 ≤ (Aint \ M).card := by have hsd := card_sdiff_add_card_eq_card hMsub; omega
      obtain ⟨z1, hz1, z2, hz2, hz12⟩ := one_lt_card.mp (by omega : 1 < (Aint \ M).card)
      have h1 : 1 ≤ om z1 := by
        by_contra h0; have hall0 : ∀ m ∈ M, om m = 0 := fun m hm => by have := hM_ext z1 hz1 m hm; omega
        have : ∑ m ∈ M, om m = 0 := by rw [sum_congr rfl hall0, sum_const_zero]
        omega
      have h2 : 1 ≤ om z2 := by
        by_contra h0; have hall0 : ∀ m ∈ M, om m = 0 := fun m hm => by have := hM_ext z2 hz2 m hm; omega
        have : ∑ m ∈ M, om m = 0 := by rw [sum_congr rfl hall0, sum_const_zero]
        omega
      have hsub : insert z1 (insert z2 M) ⊆ Aint := insert_subset (mem_sdiff.mp hz1).1 (insert_subset (mem_sdiff.mp hz2).1 hMsub)
      have hle := sum_le_sum_of_subset (f := om) hsub
      rw [sum_insert (fun h => by rcases mem_insert.mp h with rfl | hm; exact hz12 rfl; exact (mem_sdiff.mp hz1).2 hm),
          sum_insert (mem_sdiff.mp hz2).2] at hle
      omega
    have huA : u ∈ A := by
      by_contra hnot
      have hAint_ge6 : 6 ≤ Aint.card := by
        rw [show Aint = A.erase v by dsimp only [Aint]; rw [erase_eq_of_notMem hnot]]
        by_cases hv : v ∈ A; rw [card_erase_of_mem hv]; omega; rw [erase_eq_of_notMem hv]; omega
      omega
    have hvA : v ∈ A := by
      by_contra hnot
      have h1 : Aint = A.erase u := by dsimp only [Aint]; rw [erase_eq_of_notMem (fun h => hnot (erase_subset _ _ h))]
      rw [h1, card_erase_of_mem huA] at hAint_eq5; omega
    have hu_allP : ∀ p ∈ P, R.Adj p u := fun p hp => by
      by_contra hnot
      have h0 : om u = 0 := hom_outside0 u (mem_sdiff.mpr ⟨huA, fun h => (mem_erase.mp (erase_subset _ _ h)).1 rfl⟩)
      have hm : p ∈ P.filter fun q => ¬ R.Adj q u := mem_filter.mpr ⟨hp, hnot⟩
      rw [card_eq_zero.mp h0] at hm; exact notMem_empty _ hm
    have hv_allP : ∀ p ∈ P, R.Adj p v := fun p hp => by
      by_contra hnot
      have h0 : om v = 0 := hom_outside0 v (mem_sdiff.mpr ⟨hvA, fun h => (mem_erase.mp h).1 rfl⟩)
      have hm : p ∈ P.filter fun q => ¬ R.Adj q v := mem_filter.mpr ⟨hp, hnot⟩
      rw [card_eq_zero.mp h0] at hm; exact notMem_empty _ hm
    exact r9_ord_case_eq3 hP huv hp1 hp2 hp12 hRp1 hRp2 hMsub hMcard hall_le1 hM3 hu_allP hv_allP

/-- Immediate corollary of `ordinary_ten_path`: an outside vertex `z ∉ P ∪ A` cannot be `R`-adjacent to
    two distinct labels `u ≠ v` (`z ≠ u, z ≠ v`) that have distinct red representatives in `P` (in particular,
    two distinct labels each having `>= 2` red neighbours in `P`)! -/
theorem ordinary_outside_vertex_c12 {R : SimpleGraph V}
    {P A : Finset V} {u v z p1 p2 : V}
    (hP : P.card = 5) (hA : 7 ≤ A.card)
    (hdisj : Disjoint P (insert u (insert v A)))
    (hzP : z ∉ P) (hzL : z ∉ insert u (insert v A))
    (hom : ((P ×ˢ A).filter fun e => ¬ R.Adj e.1 e.2).card ≤ 4)
    (huv : u ≠ v) (hp1 : p1 ∈ P) (hp2 : p2 ∈ P) (hp12 : p1 ≠ p2)
    (hRp1 : R.Adj p1 u) (hRp2 : R.Adj p2 v)
    (hRzu : R.Adj z u) (hRzv : R.Adj z v) :
    cycleGraph 12 ⊑ R :=
  bipPath5_with_apex_c12 (mem_insert_self _ _) (mem_insert_of_mem (mem_insert_self _ _))
    hdisj hzP hzL (ordinary_ten_path hP hA hdisj hom huv hp1 hp2 hp12 hRp1 hRp2) hRzu hRzv

omit [DecidableEq V] in
/-- Helper: convert any nodup 12-element list `L : List V` that is a simple cycle in `G` into `cycleGraph 12 ⊑ G`. -/
private lemma cycle12_of_list {G : SimpleGraph V} (L : List V)
    (hlen : L.length = 12) (hnd : L.Nodup) (hch : L.IsChain G.Adj)
    (hwrap : G.Adj (L.getLast (by intro h; rw [h] at hlen; simp at hlen))
      (L.head (by intro h; rw [h] at hlen; simp at hlen))) :
    cycleGraph 12 ⊑ G := by
  refine (cycle_copy_iff_mod (L := 12) (by decide) G).mpr ?_
  let f : Fin 12 → V := fun i => L[i.val]'(by omega)
  refine ⟨f, ?_, ?_⟩
  · intro a b hEq
    have := (List.Nodup.getElem_inj_iff hnd).mp hEq
    exact Fin.ext this
  · intro i
    dsimp only [f]
    by_cases hlt : i.val + 1 < 12
    · have hmod : (i.val + 1) % 12 = i.val + 1 := Nat.mod_eq_of_lt hlt
      have hrel := List.isChain_iff_getElem.mp hch i.val (by omega)
      convert hrel using 2
    · have hi11 : i.val = 11 := by have := i.isLt; omega
      have hmod : (i.val + 1) % 12 = 0 := by rw [show i.val + 1 = 12 by omega, Nat.mod_self]
      have hlast : L[i.val]'(by omega) = L.getLast (by intro h; rw [h] at hlen; simp at hlen) := by
        rw [List.getLast_eq_getElem]; congr 1; omega
      have hhead : L[(i.val + 1) % 12]'(by omega) = L.head (by intro h; rw [h] at hlen; simp at hlen) := by
        rw [List.head_eq_getElem_zero]; congr 1
      rw [hlast, hhead]; exact hwrap

/-- **Four-Row Linear Forest Closure (Section 3):**
    Given a 4-set `Q` and label set `H` (`Disjoint Q H`) where each `q ∈ Q` misses `<= 1` blue
    incidence on `H` and each `h ∈ H` sees `>= 2` rows of `Q`, ANY 4 pairwise vertex-disjoint
    nonempty simple blue paths `L : Fin 4 → List V` disjoint from `Q`, with endpoints in `H` and
    total edge-length `∑ i, ((L i).length - 1) = 4`, force `cycleGraph 12 ⊑ B`! -/
theorem four_row_linear_forest_c12 {B : SimpleGraph V} {Q H : Finset V}
    (hQ : Q.card = 4) (_hdisjQH : Disjoint Q H)
    (hQmiss : ∀ q ∈ Q, (H.filter fun h => ¬ B.Adj q h).card ≤ 1)
    (hHdeg : ∀ h ∈ H, 2 ≤ (Q.filter (B.Adj h)).card)
    (L : Fin 4 → List V)
    (hne : ∀ i, L i ≠ [])
    (hnd : ∀ i, (L i).Nodup)
    (hch : ∀ i, (L i).IsChain B.Adj)
    (hhead : ∀ i, (L i).head (hne i) ∈ H)
    (hlast : ∀ i, (L i).getLast (hne i) ∈ H)
    (hdisjQ : ∀ i, ∀ x ∈ L i, x ∉ Q)
    (hpw : ∀ i j : Fin 4, i ≠ j → ∀ x ∈ L i, x ∉ L j)
    (hlen_sum : (∑ i : Fin 4, ((L i).length - 1)) = 4) :
    cycleGraph 12 ⊑ B := by
  let bad (h : V) : Finset V := Q.filter fun q => ¬ B.Adj q h
  have hbad_le2 : ∀ h ∈ H, (bad h).card ≤ 2 := by
    intro h hh
    have hpart := Finset.card_filter_add_card_filter_not (s := Q) (p := fun q => B.Adj q h)
    have hEq : (Q.filter fun q => B.Adj q h) = Q.filter (B.Adj h) := by
      ext q; simp only [mem_filter]; exact ⟨fun ⟨hq, hr⟩ => ⟨hq, hr.symm⟩, fun ⟨hq, hr⟩ => ⟨hq, hr.symm⟩⟩
    rw [hEq, hQ] at hpart; have := hHdeg h hh
    change _ + (bad h).card = 4 at hpart; omega
  -- For distinct `h1 ≠ h2 ∈ H`, `bad h1` and `bad h2` are DISJOINT (since each `q ∈ Q` misses `<= 1` of `H`)!
  have hbad_disj : ∀ h1 ∈ H, ∀ h2 ∈ H, h1 ≠ h2 → Disjoint (bad h1) (bad h2) := by
    intro h1 hh1 h2 hh2 h12; rw [Finset.disjoint_left]; intro q hq1 hq2
    have hsub : ({h1, h2} : Finset V) ⊆ H.filter fun h => ¬ B.Adj q h := by
      intro h hh; simp only [mem_insert, mem_singleton] at hh; rcases hh with rfl | rfl
      · exact mem_filter.mpr ⟨hh1, (mem_filter.mp hq1).2⟩
      · exact mem_filter.mpr ⟨hh2, (mem_filter.mp hq2).2⟩
    have hle := card_le_card hsub; rw [card_pair h12] at hle
    have := hQmiss q (mem_filter.mp hq1).1; omega
  -- At most 2 vertices in ALL of `H` have `(bad h).card = 2`, hence at most 2 indices `i : Fin 4` have
  -- a heavy endpoint (`(bad (head i)).card = 2 ∨ (bad (last i)).card = 2`)!
  let heavy : Finset (Fin 4) := univ.filter fun i =>
    (bad ((L i).head (hne i))).card = 2 ∨ (bad ((L i).getLast (hne i))).card = 2
  have hheavy_le2 : heavy.card ≤ 2 := by
    -- Each `i ∈ heavy` contributes a vertex `rep i ∈ H` with `(bad (rep i)).card = 2`, pairwise distinct across `i`!
    let rep : Fin 4 → V := fun i =>
      if (bad ((L i).head (hne i))).card = 2 then (L i).head (hne i) else (L i).getLast (hne i)
    have hrep_mem : ∀ i : Fin 4, rep i ∈ L i := fun i => by
      dsimp only [rep]; split_ifs
      · exact List.head_mem (hne i)
      · exact List.getLast_mem (hne i)
    have hrep_H : ∀ i : Fin 4, rep i ∈ H := fun i => by
      dsimp only [rep]; split_ifs
      · exact hhead i
      · exact hlast i
    have hrep_inj : Function.Injective rep := fun i j hEq => by
      by_contra hne'; exact hpw i j hne' (rep i) (hrep_mem i) (hEq ▸ hrep_mem j)
    have hrep_bad2 : ∀ i ∈ heavy, (bad (rep i)).card = 2 := fun i hi => by
      dsimp only [rep]; split_ifs with h
      · exact h
      · exact ((mem_filter.mp hi).2).resolve_left h
    have hpw_bad : Set.PairwiseDisjoint (heavy : Set (Fin 4)) (fun i => bad (rep i)) :=
      fun i _ j _ hij => hbad_disj _ (hrep_H i) _ (hrep_H j) (fun h => hij (hrep_inj h))
    have hsub : heavy.biUnion (fun i => bad (rep i)) ⊆ Q := by
      intro q hq; obtain ⟨i, _, hqi⟩ := mem_biUnion.mp hq; exact (mem_filter.mp hqi).1
    have hle := card_le_card hsub
    rw [card_biUnion hpw_bad, hQ] at hle
    have hsum : ∑ i ∈ heavy, (bad (rep i)).card = 2 * heavy.card := by
      rw [sum_congr rfl hrep_bad2, sum_const, smul_eq_mul, Nat.mul_comm]
    omega
  -- Choose a cyclic permutation `σ : Fin 4 ≃ Fin 4` so NO two heavy indices are cyclically adjacent!
  have hex_perm : ∃ σ : Fin 4 ≃ Fin 4, ∀ r : Fin 4,
      ¬ (σ r ∈ heavy ∧ σ ⟨(r.val + 1) % 4, Nat.mod_lt _ (by decide)⟩ ∈ heavy) := by
    by_cases h0 : heavy.card ≤ 1
    · refine ⟨Equiv.refl (Fin 4), fun r ⟨h1, h2⟩ => ?_⟩
      have hne' : r ≠ ⟨(r.val + 1) % 4, Nat.mod_lt _ (by decide)⟩ := by fin_cases r <;> decide
      have hle := card_le_card (show ({r, ⟨(r.val + 1) % 4, Nat.mod_lt _ (by decide)⟩} : Finset (Fin 4)) ⊆ heavy by
        intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption)
      rw [card_pair hne'] at hle; omega
    · have h2 : heavy.card = 2 := by omega
      obtain ⟨i0, i2, hi02, hEq⟩ := card_eq_two.mp h2
      have hrem : (univ \ heavy).card = 2 := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (subset_univ _), card_univ, Fintype.card_fin, h2]
      obtain ⟨i1, i3, hi13, hremEq⟩ := card_eq_two.mp hrem
      have hi1_not : i1 ∉ heavy := (mem_sdiff.mp (hremEq.symm ▸ mem_insert_self _ _)).2
      have hi3_not : i3 ∉ heavy := (mem_sdiff.mp (hremEq.symm ▸ mem_insert_of_mem (mem_singleton_self _))).2
      have hi0_in : i0 ∈ heavy := hEq.symm ▸ mem_insert_self _ _
      have hi2_in : i2 ∈ heavy := hEq.symm ▸ mem_insert_of_mem (mem_singleton_self _)
      let f : Fin 4 → Fin 4 := r9Vec4 i0 i1 i2 i3
      have hf_inj : Function.Injective f := by
        intro a b h; fin_cases a <;> fin_cases b <;> simp only [f, r9Vec4] at h <;>
          first | rfl | exact (hi02 h).elim | exact (hi02 h.symm).elim |
            exact (hi13 h).elim | exact (hi13 h.symm).elim |
            exact (hi1_not (h ▸ hi0_in)).elim | exact (hi1_not (h.symm ▸ hi0_in)).elim |
            exact (hi3_not (h ▸ hi0_in)).elim | exact (hi3_not (h.symm ▸ hi0_in)).elim |
            exact (hi1_not (h ▸ hi2_in)).elim | exact (hi1_not (h.symm ▸ hi2_in)).elim |
            exact (hi3_not (h ▸ hi2_in)).elim
      let σ : Fin 4 ≃ Fin 4 := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, rfl⟩)
      refine ⟨σ, fun r ⟨h1, h2⟩ => ?_⟩
      fin_cases r
      · exact hi1_not h2
      · exact hi1_not h1
      · exact hi3_not h2
      · exact hi3_not h1
  obtain ⟨σ, hσ_opp⟩ := hex_perm
  -- Define the 4 gap lists `t r = Q \ (bad (last (σ r)) ∪ bad (head (σ (r+1))))` and verify Hall's condition!
  let next4 (r : Fin 4) : Fin 4 := ⟨(r.val + 1) % 4, Nat.mod_lt _ (by decide)⟩
  let t : Fin 4 → Finset V := fun r =>
    Q.filter fun q => B.Adj q ((L (σ r)).getLast (hne (σ r))) ∧ B.Adj q ((L (σ (next4 r))).head (hne (σ (next4 r))))
  have ht_eq_sdiff : ∀ r : Fin 4, t r = Q \ (bad ((L (σ r)).getLast (hne (σ r))) ∪ bad ((L (σ (next4 r))).head (hne (σ (next4 r))))) := by
    intro r; ext q; simp only [t, bad, mem_filter, mem_sdiff, mem_union]
    tauto
  have ht_pos : ∀ r : Fin 4, 1 ≤ (t r).card := by
    intro r
    have h1 := hbad_le2 _ (hlast (σ r))
    have h2 := hbad_le2 _ (hhead (σ (next4 r)))
    have hnot_both2 : ¬ ((bad ((L (σ r)).getLast (hne (σ r)))).card = 2 ∧
        (bad ((L (σ (next4 r))).head (hne (σ (next4 r))))).card = 2) := fun ⟨ha, hb⟩ =>
      hσ_opp r ⟨mem_filter.mpr ⟨mem_univ _, Or.inr ha⟩, mem_filter.mpr ⟨mem_univ _, Or.inl hb⟩⟩
    have hun_le3 : (bad ((L (σ r)).getLast (hne (σ r))) ∪ bad ((L (σ (next4 r))).head (hne (σ (next4 r))))).card ≤ 3 :=
      (card_union_le _ _).trans (by omega)
    have hsub : bad ((L (σ r)).getLast (hne (σ r))) ∪ bad ((L (σ (next4 r))).head (hne (σ (next4 r)))) ⊆ Q :=
      union_subset (filter_subset _ _) (filter_subset _ _)
    have hsd := card_sdiff_add_card_eq_card hsub
    rw [← ht_eq_sdiff r, hQ] at hsd; omega
  -- For every `q ∈ Q`, `q` is excluded from AT MOST 2 gaps (and only 2 if `q`'s unique missed vertex in `H` is a singleton component)!
  have hq_excl_le2 : ∀ q ∈ Q, (univ.filter fun r : Fin 4 => q ∉ t r).card ≤ 2 := by
    intro q hq
    by_cases hex : ∃ h0 ∈ H, ¬ B.Adj q h0
    · obtain ⟨h0, hh0H, hnqh0⟩ := hex
      have huniq : ∀ h ∈ H, ¬ B.Adj q h → h = h0 := by
        intro h hh hnq; by_contra hne'
        have hsub : ({h, h0} : Finset V) ⊆ H.filter fun x => ¬ B.Adj q x := by
          intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl
          · exact mem_filter.mpr ⟨hh, hnq⟩
          · exact mem_filter.mpr ⟨hh0H, hnqh0⟩
        have hle := card_le_card hsub; rw [card_pair hne'] at hle; have := hQmiss q hq; omega
      -- At most one component `k : Fin 4` can contain `h0`, and ONLY gaps `k` and `k - 1` touch component `k`!
      by_cases hexk : ∃ k : Fin 4, h0 ∈ L (σ k)
      · obtain ⟨k, hk⟩ := hexk
        let prevk : Fin 4 := ⟨(k.val + 3) % 4, Nat.mod_lt _ (by decide)⟩
        have hsub : (univ.filter fun r : Fin 4 => q ∉ t r) ⊆ {k, prevk} := by
          intro r hr; have hnt := (mem_filter.mp hr).2
          simp only [t, mem_filter, not_and] at hnt
          have hor : ¬ B.Adj q ((L (σ r)).getLast (hne (σ r))) ∨ ¬ B.Adj q ((L (σ (next4 r))).head (hne (σ (next4 r)))) := by
            by_cases h1 : B.Adj q ((L (σ r)).getLast (hne (σ r)))
            · exact Or.inr (hnt hq h1)
            · exact Or.inl h1
          rcases hor with hL | hR
          · have heq := huniq _ (hlast (σ r)) hL
            have hrk : r = k := by
              by_contra hne'
              exact hpw (σ r) (σ k) (fun h => hne' (σ.injective h)) h0 (heq ▸ List.getLast_mem (hne (σ r))) hk
            rw [hrk]; exact mem_insert_self _ _
          · have heq := huniq _ (hhead (σ (next4 r))) hR
            have hrk : next4 r = k := by
              by_contra hne'
              exact hpw (σ (next4 r)) (σ k) (fun h => hne' (σ.injective h)) h0 (heq ▸ List.head_mem (hne (σ (next4 r)))) hk
            have hrp : r = prevk := by
              have hv := congrArg Fin.val hrk; dsimp only [next4] at hv
              fin_cases r <;> fin_cases k <;> simp [prevk] at hv ⊢
            rw [hrp]; exact mem_insert_of_mem (mem_singleton_self _)
        exact (card_le_card hsub).trans (by have := card_insert_le k ({prevk} : Finset (Fin 4)); simp at this; omega)
      · push Not at hexk
        have hempty : (univ.filter fun r : Fin 4 => q ∉ t r) = ∅ := by
          rw [filter_eq_empty_iff]; intro r _; push Not
          refine mem_filter.mpr ⟨hq, ?_, ?_⟩
          · by_contra hn; exact hexk r (huniq _ (hlast (σ r)) hn ▸ List.getLast_mem (hne (σ r)))
          · by_contra hn; exact hexk (next4 r) (huniq _ (hhead (σ (next4 r))) hn ▸ List.head_mem (hne (σ (next4 r))))
        rw [hempty, card_empty]; omega
    · push Not at hex
      have hempty : (univ.filter fun r : Fin 4 => q ∉ t r) = ∅ := by
        rw [filter_eq_empty_iff]; intro r _; push Not
        exact mem_filter.mpr ⟨hq, hex _ (hlast (σ r)), hex _ (hhead (σ (next4 r)))⟩
      rw [hempty, card_empty]; omega
  -- Verify Hall's condition `s.card <= (s.biUnion t).card` for all `s : Finset (Fin 4)`!
  have hHall : ∀ s : Finset (Fin 4), s.card ≤ (s.biUnion t).card := by
    intro s
    by_cases hs0 : s.card = 0
    · omega
    · by_cases hs1 : s.card = 1
      · obtain ⟨r, hr⟩ := card_eq_one.mp hs1; rw [hs1, hr, singleton_biUnion]; exact ht_pos r
      · by_cases hs_ge3 : 3 ≤ s.card
        · -- Every `q ∈ Q` misses `<= 2` gaps, so lies in SOME `t r` (`r ∈ s`)! Thus `s.biUnion t = Q`!
          have hQsub : Q ⊆ s.biUnion t := by
            intro q hq; by_contra hnot
            have hsub : s ⊆ univ.filter fun r : Fin 4 => q ∉ t r := fun r hr =>
              mem_filter.mpr ⟨mem_univ _, fun hqt => hnot (mem_biUnion.mpr ⟨r, hr, hqt⟩)⟩
            have hle := (card_le_card hsub).trans (hq_excl_le2 q hq); omega
          have hs_le4 : s.card ≤ 4 := (card_le_univ s).trans (by rw [Fintype.card_fin])
          exact hs_le4.trans (hQ.symm.le.trans (card_le_card hQsub))
        · -- `s.card = 2`: `s = {r1, r2}` (`r1 ≠ r2`). At most 2 rows of `Q` can miss BOTH `r1` and `r2`!
          have hs2 : s.card = 2 := by omega
          obtain ⟨r1, r2, hr12, hsEq⟩ := card_eq_two.mp hs2
          -- Any `q ∈ Q \ (t r1 ∪ t r2)` must miss a vertex in `{last(σ r1), head(σ(r1+1))}` AND in `{last(σ r2), head(σ(r2+1))}`,
          -- hence must miss a vertex `h ∈ H` shared by BOTH pairs, which can ONLY happen at a single common component!
          have hex_common : ∃ h_shared ∈ H, ∀ q ∈ Q \ (t r1 ∪ t r2), ¬ B.Adj q h_shared := by
            by_cases hne_miss : (Q \ (t r1 ∪ t r2)).Nonempty
            · obtain ⟨q0, hq0⟩ := hne_miss
              have hq0Q : q0 ∈ Q := (mem_sdiff.mp hq0).1
              have hmiss_h : ∀ q ∈ Q \ (t r1 ∪ t r2), ∃ h ∈ H, ¬ B.Adj q h ∧
                  (h = (L (σ r1)).getLast (hne (σ r1)) ∨ h = (L (σ (next4 r1))).head (hne (σ (next4 r1)))) ∧
                  (h = (L (σ r2)).getLast (hne (σ r2)) ∨ h = (L (σ (next4 r2))).head (hne (σ (next4 r2)))) := by
                intro q hq; have hqQ := (mem_sdiff.mp hq).1; have hnot := (mem_sdiff.mp hq).2
                rw [mem_union, not_or] at hnot
                have h1 : ¬ B.Adj q ((L (σ r1)).getLast (hne (σ r1))) ∨ ¬ B.Adj q ((L (σ (next4 r1))).head (hne (σ (next4 r1)))) := by
                  by_contra ha; push Not at ha; exact hnot.1 (mem_filter.mpr ⟨hqQ, ha⟩)
                have h2 : ¬ B.Adj q ((L (σ r2)).getLast (hne (σ r2))) ∨ ¬ B.Adj q ((L (σ (next4 r2))).head (hne (σ (next4 r2)))) := by
                  by_contra ha; push Not at ha; exact hnot.2 (mem_filter.mpr ⟨hqQ, ha⟩)
                have huniq : ∀ x y : V, x ∈ H → y ∈ H → ¬ B.Adj q x → ¬ B.Adj q y → x = y := by
                  intro x y hx hy hnx hny; by_contra hxy
                  have hle := card_le_card (show ({x, y} : Finset V) ⊆ H.filter fun z => ¬ B.Adj q z by
                    intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl
                    · exact mem_filter.mpr ⟨hx, hnx⟩
                    · exact mem_filter.mpr ⟨hy, hny⟩)
                  rw [card_pair hxy] at hle; have := hQmiss q hqQ; omega
                rcases h1 with h1L | h1R <;> rcases h2 with h2L | h2R
                · exact ⟨_, hlast (σ r1), h1L, Or.inl rfl, Or.inl (huniq _ _ (hlast _) (hlast _) h1L h2L)⟩
                · exact ⟨_, hlast (σ r1), h1L, Or.inl rfl, Or.inr (huniq _ _ (hlast _) (hhead _) h1L h2R)⟩
                · exact ⟨_, hhead (σ (next4 r1)), h1R, Or.inr rfl, Or.inl (huniq _ _ (hhead _) (hlast _) h1R h2L)⟩
                · exact ⟨_, hhead (σ (next4 r1)), h1R, Or.inr rfl, Or.inr (huniq _ _ (hhead _) (hhead _) h1R h2R)⟩
              obtain ⟨h0, hh0H, _, h0_1, h0_2⟩ := hmiss_h q0 hq0
              -- Notice `{r1, r2}` (`r1 ≠ r2`) can share AT MOST ONE vertex between their gap endpoint pairs!
              -- Because the 4 lists `L (σ 0..3)` are pairwise disjoint:
              -- `last(σ r1) = last(σ r2)` -> `r1 = r2` (impossible); `head(σ(r1+1)) = head(σ(r2+1))` -> `r1 = r2` (impossible)!
              -- And `last(σ r1) = head(σ(r2+1))` forces `r1 = next4 r2`, while `head(σ(r1+1)) = last(σ r2)` forces `next4 r1 = r2`!
              -- They CANNOT BOTH hold in `Fin 4` (for `0` and `2`, neither holds; for `0` and `1`, only `next4 0 = 1` holds).
              have hsame_h : ∀ q ∈ Q \ (t r1 ∪ t r2), ¬ B.Adj q h0 := by
                intro q hq
                obtain ⟨h, _, hnq, h_1, h_2⟩ := hmiss_h q hq
                have heq : h = h0 := by
                  have hnot_both : ¬ (next4 r1 = r2 ∧ next4 r2 = r1) := by
                    fin_cases r1 <;> fin_cases r2 <;> simp [next4]
                  have hne_last : (L (σ r1)).getLast (hne (σ r1)) ≠ (L (σ r2)).getLast (hne (σ r2)) := fun e =>
                    hpw (σ r1) (σ r2) (fun h' => hr12 (σ.injective h')) _ (List.getLast_mem _) (by rw [e]; exact List.getLast_mem _)
                  have hne_head : (L (σ (next4 r1))).head (hne (σ (next4 r1))) ≠ (L (σ (next4 r2))).head (hne (σ (next4 r2))) := fun e =>
                    hpw (σ (next4 r1)) (σ (next4 r2)) (fun h' => by
                      have := σ.injective h'; fin_cases r1 <;> fin_cases r2 <;> simp [next4] at this <;> exact hr12 rfl)
                      _ (List.head_mem _) (by rw [e]; exact List.head_mem _)
                  rcases h0_1 with rfl | rfl <;> rcases h0_2 with e0 | e0 <;>
                    rcases h_1 with rfl | rfl <;> rcases h_2 with e1 | e1
                  · exact (hne_last e0).elim
                  · exact (hne_last e0).elim
                  · exact (hne_last e0).elim
                  · exact (hne_last e0).elim
                  · exact (hne_last e1).elim
                  · rfl
                  · exfalso
                    have c1 : r1 = next4 r2 := by
                      by_contra hne'; exact hpw (σ r1) (σ (next4 r2)) (fun h' => hne' (σ.injective h')) _ (List.getLast_mem _) (by rw [e0]; exact List.head_mem _)
                    have c2 : next4 r1 = r2 := by
                      by_contra hne'; exact hpw (σ (next4 r1)) (σ r2) (fun h' => hne' (σ.injective h')) _ (List.head_mem _) (by rw [e1]; exact List.getLast_mem _)
                    exact hnot_both ⟨c2, c1.symm⟩
                  · exact (hne_head e1).elim
                  · exact (hne_last e1).elim
                  · exfalso
                    have c1 : next4 r1 = r2 := by
                      by_contra hne'; exact hpw (σ (next4 r1)) (σ r2) (fun h' => hne' (σ.injective h')) _ (List.head_mem _) (by rw [e0]; exact List.getLast_mem _)
                    have c2 : r1 = next4 r2 := by
                      by_contra hne'; exact hpw (σ r1) (σ (next4 r2)) (fun h' => hne' (σ.injective h')) _ (List.getLast_mem _) (by rw [e1]; exact List.head_mem _)
                    exact hnot_both ⟨c1, c2.symm⟩
                  · rfl
                  · exact (hne_head e1).elim
                  · exact (hne_head e0).elim
                  · exact (hne_head e0).elim
                  · exact (hne_head e0).elim
                  · exact (hne_head e0).elim
                exact heq ▸ hnq
              exact ⟨h0, hh0H, hsame_h⟩
            · rw [not_nonempty_iff_eq_empty] at hne_miss
              exact ⟨(L 0).head (hne 0), hhead 0, fun q hq => by rw [hne_miss] at hq; exact (notMem_empty _ hq).elim⟩
          obtain ⟨hsh, hhshH, hsh_miss⟩ := hex_common
          have hmiss_le2 : (Q \ (t r1 ∪ t r2)).card ≤ 2 :=
            (card_le_card fun q hq => mem_filter.mpr ⟨(mem_sdiff.mp hq).1, hsh_miss q hq⟩).trans (hbad_le2 hsh hhshH)
          have hsubQ : t r1 ∪ t r2 ⊆ Q := union_subset (filter_subset _ _) (filter_subset _ _)
          have hsd := card_sdiff_add_card_eq_card hsubQ
          rw [hs2, hsEq, biUnion_insert, singleton_biUnion]
          rw [hQ] at hsd; omega
  obtain ⟨q, hq_inj, hq_mem⟩ := hall_sdr t hHall
  -- Build the 12-vertex cyclic list `C = L(σ 0) ++ [q 0] ++ L(σ 1) ++ [q 1] ++ L(σ 2) ++ [q 2] ++ L(σ 3) ++ [q 3]`!
  let seg (r : Fin 4) : List V := L (σ r) ++ [q r]
  let C : List V := seg 0 ++ seg 1 ++ seg 2 ++ seg 3
  have hseg_len : ∀ r : Fin 4, (seg r).length = (L (σ r)).length + 1 := fun r => by simp [seg]
  have hL_pos : ∀ i : Fin 4, 1 ≤ (L i).length := fun i => List.length_pos_iff_ne_nil.mpr (hne i)
  have hsum_L : ∑ r : Fin 4, (L (σ r)).length = 8 := by
    have hperm : ∑ r : Fin 4, ((L (σ r)).length - 1) = 4 :=
      (Fintype.sum_equiv σ (fun r => (L (σ r)).length - 1) (fun i => (L i).length - 1) (fun _ => rfl)).trans hlen_sum
    have hadd : ∑ r : Fin 4, ((L (σ r)).length - 1 + 1) = ∑ r : Fin 4, (L (σ r)).length :=
      sum_congr rfl fun r _ => Nat.sub_add_cancel (hL_pos (σ r))
    rw [← hadd, sum_add_distrib, hperm]; decide
  have hC_len : C.length = 12 := by
    have h4 : (L (σ 0)).length + (L (σ 1)).length + (L (σ 2)).length + (L (σ 3)).length = 8 := by
      have hsum' := hsum_L
      rw [show (univ : Finset (Fin 4)) = {0, 1, 2, 3} by decide] at hsum'
      simp only [sum_insert, mem_insert, mem_singleton, Fin.reduceEq, or_self, not_false_eq_true, sum_singleton] at hsum'
      omega
    simp only [C, List.length_append, hseg_len]; omega
  have hq_in_Q : ∀ r : Fin 4, q r ∈ Q := fun r => (mem_filter.mp (hq_mem r)).1
  have hq_adj : ∀ r : Fin 4, B.Adj (q r) ((L (σ r)).getLast (hne (σ r))) ∧
      B.Adj (q r) ((L (σ (next4 r))).head (hne (σ (next4 r)))) := fun r => (mem_filter.mp (hq_mem r)).2
  have hseg_nd : ∀ r : Fin 4, (seg r).Nodup := fun r =>
    List.nodup_append.mpr ⟨hnd (σ r), List.nodup_singleton _, fun x hx y hy hEq => by
      rw [List.mem_singleton.mp hy] at hEq; exact hdisjQ (σ r) x hx (hEq ▸ hq_in_Q r)⟩
  have hseg_disj : ∀ r1 r2 : Fin 4, r1 ≠ r2 → ∀ x ∈ seg r1, x ∉ seg r2 := by
    intro r1 r2 hne' x hx1 hx2
    simp only [seg, List.mem_append, List.mem_singleton] at hx1 hx2
    rcases hx1 with h1 | rfl <;> rcases hx2 with h2 | h2
    · exact hpw (σ r1) (σ r2) (fun h => hne' (σ.injective h)) x h1 h2
    · exact hdisjQ (σ r1) x h1 (h2 ▸ hq_in_Q r2)
    · exact hdisjQ (σ r2) (q r1) h2 (hq_in_Q r1)
    · exact hne' (hq_inj h2)
  have hC_nd : C.Nodup := by
    have h01 : (seg 0 ++ seg 1).Nodup := List.nodup_append.mpr ⟨hseg_nd 0, hseg_nd 1, fun x hx y hy hEq => hseg_disj 0 1 (by decide) x hx (hEq ▸ hy)⟩
    have h012 : (seg 0 ++ seg 1 ++ seg 2).Nodup := List.nodup_append.mpr ⟨h01, hseg_nd 2, fun x hx y hy hEq => by
      rcases List.mem_append.mp hx with h0 | h1
      · exact hseg_disj 0 2 (by decide) x h0 (hEq ▸ hy)
      · exact hseg_disj 1 2 (by decide) x h1 (hEq ▸ hy)⟩
    exact List.nodup_append.mpr ⟨h012, hseg_nd 3, fun x hx y hy hEq => by
      rcases List.mem_append.mp hx with h01' | h2
      · rcases List.mem_append.mp h01' with h0 | h1
        · exact hseg_disj 0 3 (by decide) x h0 (hEq ▸ hy)
        · exact hseg_disj 1 3 (by decide) x h1 (hEq ▸ hy)
      · exact hseg_disj 2 3 (by decide) x h2 (hEq ▸ hy)⟩
  have hseg_ne : ∀ r : Fin 4, seg r ≠ [] := fun r => by simp [seg]
  have hseg_hd : ∀ r : Fin 4, (seg r).head (hseg_ne r) = (L (σ r)).head (hne (σ r)) := fun r =>
    List.head_append_of_ne_nil (hne (σ r))
  have hseg_last : ∀ r : Fin 4, (seg r).getLast (hseg_ne r) = q r := fun r => by
    simp [seg]
  have hseg_ch : ∀ r : Fin 4, (seg r).IsChain B.Adj := fun r =>
    List.isChain_append.mpr ⟨hch (σ r), List.isChain_singleton _, fun x hx y hy => by
      rw [List.getLast?_eq_some_getLast (hne (σ r)), Option.mem_def, Option.some.injEq] at hx
      rw [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
      rw [← hx, ← hy]; exact (hq_adj r).1.symm⟩
  have happ_ch : ∀ (A1 A2 : List V) (h1 : A1 ≠ []) (h2 : A2 ≠ []),
      A1.IsChain B.Adj → A2.IsChain B.Adj → B.Adj (A1.getLast h1) (A2.head h2) → (A1 ++ A2).IsChain B.Adj := by
    intro A1 A2 h1 h2 hc1 hc2 hadj
    refine List.isChain_append.mpr ⟨hc1, hc2, fun x hx y hy => ?_⟩
    rw [List.getLast?_eq_some_getLast h1, Option.mem_def, Option.some.injEq] at hx
    rw [List.head?_eq_some_head h2, Option.mem_def, Option.some.injEq] at hy
    rw [← hx, ← hy]; exact hadj
  have h01_ch : (seg 0 ++ seg 1).IsChain B.Adj :=
    happ_ch (seg 0) (seg 1) (hseg_ne 0) (hseg_ne 1) (hseg_ch 0) (hseg_ch 1)
      (by rw [hseg_last 0, hseg_hd 1]; exact (hq_adj 0).2)
  have h012_ch : (seg 0 ++ seg 1 ++ seg 2).IsChain B.Adj :=
    happ_ch (seg 0 ++ seg 1) (seg 2) (by simp [hseg_ne 0]) (hseg_ne 2) h01_ch (hseg_ch 2)
      (by rw [List.getLast_append_of_ne_nil _ (hseg_ne 1), hseg_last 1, hseg_hd 2]; exact (hq_adj 1).2)
  have hC_ch : C.IsChain B.Adj :=
    happ_ch (seg 0 ++ seg 1 ++ seg 2) (seg 3) (by simp [hseg_ne 0]) (hseg_ne 3) h012_ch (hseg_ch 3)
      (by rw [List.getLast_append_of_ne_nil _ (hseg_ne 2), hseg_last 2, hseg_hd 3]; exact (hq_adj 2).2)
  have hC_wrap : B.Adj (C.getLast (by intro h; rw [h] at hC_len; simp at hC_len))
      (C.head (by intro h; rw [h] at hC_len; simp at hC_len)) := by
    have hlastC : C.getLast (by intro h; rw [h] at hC_len; simp at hC_len) = q 3 := by
      dsimp only [C]; rw [List.getLast_append_of_ne_nil _ (hseg_ne 3), hseg_last 3]
    have hheadC : C.head (by intro h; rw [h] at hC_len; simp at hC_len) = (L (σ 0)).head (hne (σ 0)) := by
      dsimp only [C]; rw [List.head_append_of_ne_nil (by simp [hseg_ne 0]),
        List.head_append_of_ne_nil (by simp [hseg_ne 0]), List.head_append_of_ne_nil (hseg_ne 0), hseg_hd 0]
    rw [hlastC, hheadC]; exact (hq_adj 3).2
  exact cycle12_of_list C hC_len hC_nd hC_ch hC_wrap

/-- Corollary 1 of `four_row_linear_forest_c12` (Paper line 926):
    Two distinct outside vertices `z1 ≠ z2 ∉ H ∪ Q` with blue pairs `{a1, b1} ⊆ H` and `{a2, b2} ⊆ H`
    must have identical endpoint pairs `{a1, b1} = {a2, b2}` (assuming `6 <= |H|` and `¬ C_12 ⊑ B`). -/
theorem blue_weight2_pair_unique {B : SimpleGraph V} {Q H : Finset V}
    (hQ : Q.card = 4) (hH : 6 ≤ H.card) (hdisjQH : Disjoint Q H)
    (hQmiss : ∀ q ∈ Q, (H.filter fun h => ¬ B.Adj q h).card ≤ 1)
    (hHdeg : ∀ h ∈ H, 2 ≤ (Q.filter (B.Adj h)).card)
    (hnoB : ¬ (cycleGraph 12 ⊑ B))
    {z1 z2 a1 b1 a2 b2 : V} (hz12 : z1 ≠ z2)
    (hz1Q : z1 ∉ Q) (hz1H : z1 ∉ H) (hz2Q : z2 ∉ Q) (hz2H : z2 ∉ H)
    (ha1 : a1 ∈ H) (hb1 : b1 ∈ H) (hab1 : a1 ≠ b1) (hB1a : B.Adj z1 a1) (hB1b : B.Adj z1 b1)
    (ha2 : a2 ∈ H) (hb2 : b2 ∈ H) (hab2 : a2 ≠ b2) (hB2a : B.Adj z2 a2) (hB2b : B.Adj z2 b2) :
    ({a1, b1} : Finset V) = {a2, b2} := by
  by_contra hne_pair
  apply hnoB
  by_cases hdisj_p : Disjoint ({a1, b1} : Finset V) {a2, b2}
  · have hrem : 2 ≤ (H \ ({a1, b1, a2, b2} : Finset V)).card := by
      have hcard4 : ({a1, b1, a2, b2} : Finset V).card ≤ 4 := by
        calc _ ≤ ({b1, a2, b2} : Finset V).card + 1 := card_insert_le _ _
          _ ≤ ({a2, b2} : Finset V).card + 2 := by have := card_insert_le b1 ({a2, b2} : Finset V); omega
          _ ≤ 4 := by rw [card_pair hab2]
      have h1 := card_sdiff_add_card_inter H ({a1, b1, a2, b2} : Finset V)
      have h2 := card_le_card (inter_subset_right (s₁ := H) (s₂ := {a1, b1, a2, b2}))
      omega
    obtain ⟨h1, hh1, h2, hh2, hh12⟩ := one_lt_card.mp (by omega : 1 < (H \ ({a1, b1, a2, b2} : Finset V)).card)
    have hh1H : h1 ∈ H := (mem_sdiff.mp hh1).1; have hh2H : h2 ∈ H := (mem_sdiff.mp hh2).1
    have hnot1 : h1 ≠ a1 ∧ h1 ≠ b1 ∧ h1 ≠ a2 ∧ h1 ≠ b2 := by
      have h := (mem_sdiff.mp hh1).2; simp only [mem_insert, mem_singleton, not_or] at h; exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩
    have hnot2 : h2 ≠ a1 ∧ h2 ≠ b1 ∧ h2 ≠ a2 ∧ h2 ≠ b2 := by
      have h := (mem_sdiff.mp hh2).2; simp only [mem_insert, mem_singleton, not_or] at h; exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩
    have ha1a2 : a1 ≠ a2 := fun h => Finset.disjoint_left.mp hdisj_p (mem_insert_self _ _) (h ▸ mem_insert_self _ _)
    have ha1b2 : a1 ≠ b2 := fun h => Finset.disjoint_left.mp hdisj_p (mem_insert_self _ _) (h ▸ mem_insert_of_mem (mem_singleton_self _))
    have hb1a2 : b1 ≠ a2 := fun h => Finset.disjoint_left.mp hdisj_p (mem_insert_of_mem (mem_singleton_self _)) (h ▸ mem_insert_self _ _)
    have hb1b2 : b1 ≠ b2 := fun h => Finset.disjoint_left.mp hdisj_p (mem_insert_of_mem (mem_singleton_self _)) (h ▸ mem_insert_of_mem (mem_singleton_self _))
    have ha1z1 : a1 ≠ z1 := fun h => hz1H (h ▸ ha1)
    have hz1b1 : z1 ≠ b1 := fun h => hz1H (h.symm ▸ hb1)
    have ha2z2 : a2 ≠ z2 := fun h => hz2H (h ▸ ha2)
    have hz2b2 : z2 ≠ b2 := fun h => hz2H (h.symm ▸ hb2)
    let L : Fin 4 → List V := r9Vec4 [a1, z1, b1] [a2, z2, b2] [h1] [h2]
    refine four_row_linear_forest_c12 hQ hdisjQH hQmiss hHdeg L (fun i => by fin_cases i <;> simp [L, r9Vec4])
      ?_ ?_ (fun i => by fin_cases i <;> simp [L, r9Vec4, ha1, ha2, hh1H, hh2H])
      (fun i => by fin_cases i <;> simp [L, r9Vec4, hb1, hb2, hh1H, hh2H]) ?_ ?_
      (by rw [show (univ : Finset (Fin 4)) = {0, 1, 2, 3} by decide]; simp [L, r9Vec4])
    · intro i; fin_cases i <;> simp [L, r9Vec4, hab1, hab2, ha1z1, hz1b1, ha2z2, hz2b2]
    · intro i; fin_cases i <;> simp [L, r9Vec4, hB1a.symm, hB1b, hB2a.symm, hB2b]
    · intro i x hx; fin_cases i <;> simp only [L, r9Vec4, List.mem_cons, List.not_mem_nil, or_false] at hx
      · rcases hx with rfl | rfl | rfl; exact Finset.disjoint_right.mp hdisjQH ha1; exact hz1Q; exact Finset.disjoint_right.mp hdisjQH hb1
      · rcases hx with rfl | rfl | rfl; exact Finset.disjoint_right.mp hdisjQH ha2; exact hz2Q; exact Finset.disjoint_right.mp hdisjQH hb2
      · subst hx; exact Finset.disjoint_right.mp hdisjQH hh1H
      · subst hx; exact Finset.disjoint_right.mp hdisjQH hh2H
    · have h01 : ∀ x ∈ ([a1, z1, b1] : List V), x ∉ ([a2, z2, b2] : List V) := by
        intro x hx1 hx2; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx1 hx2
        rcases hx1 with rfl | rfl | rfl <;> rcases hx2 with h | h | h
        · exact ha1a2 h
        · exact hz2H (h ▸ ha1)
        · exact ha1b2 h
        · exact hz1H (h ▸ ha2)
        · exact hz12 h
        · exact hz1H (h ▸ hb2)
        · exact hb1a2 h
        · exact hz2H (h ▸ hb1)
        · exact hb1b2 h
      have h02 : ∀ x ∈ ([a1, z1, b1] : List V), x ≠ h1 := by
        intro x hx h; subst h; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with h | h | h; exact hnot1.1 h; exact hz1H (h ▸ hh1H); exact hnot1.2.1 h
      have h03 : ∀ x ∈ ([a1, z1, b1] : List V), x ≠ h2 := by
        intro x hx h; subst h; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with h | h | h; exact hnot2.1 h; exact hz1H (h ▸ hh2H); exact hnot2.2.1 h
      have h12 : ∀ x ∈ ([a2, z2, b2] : List V), x ≠ h1 := by
        intro x hx h; subst h; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with h | h | h; exact hnot1.2.2.1 h; exact hz2H (h ▸ hh1H); exact hnot1.2.2.2 h
      have h13 : ∀ x ∈ ([a2, z2, b2] : List V), x ≠ h2 := by
        intro x hx h; subst h; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with h | h | h; exact hnot2.2.2.1 h; exact hz2H (h ▸ hh2H); exact hnot2.2.2.2 h
      intro i j hij x hxi hxj
      fin_cases i <;> fin_cases j <;> simp only [L, r9Vec4] at hxi hxj
      · exact hij rfl
      · exact h01 x hxi hxj
      · exact h02 x hxi (List.mem_singleton.mp hxj)
      · exact h03 x hxi (List.mem_singleton.mp hxj)
      · exact h01 x hxj hxi
      · exact hij rfl
      · exact h12 x hxi (List.mem_singleton.mp hxj)
      · exact h13 x hxi (List.mem_singleton.mp hxj)
      · exact h02 x hxj (List.mem_singleton.mp hxi)
      · exact h12 x hxj (List.mem_singleton.mp hxi)
      · exact hij rfl
      · exact hh12 ((List.mem_singleton.mp hxi).symm.trans (List.mem_singleton.mp hxj))
      · exact h03 x hxj (List.mem_singleton.mp hxi)
      · exact h13 x hxj (List.mem_singleton.mp hxi)
      · exact hh12 ((List.mem_singleton.mp hxj).symm.trans (List.mem_singleton.mp hxi))
      · exact hij rfl
  · -- They share one vertex `m`: extract distinct `u, m, v ∈ H` with `B.Adj z1 u, B.Adj z1 m, B.Adj z2 m, B.Adj z2 v`!
    rw [Finset.not_disjoint_iff] at hdisj_p
    obtain ⟨m, hm1, hm2⟩ := hdisj_p
    have h3 : ∃ u v : V, u ∈ H ∧ m ∈ H ∧ v ∈ H ∧ u ≠ m ∧ u ≠ v ∧ m ≠ v ∧
        B.Adj z1 u ∧ B.Adj z1 m ∧ B.Adj z2 m ∧ B.Adj z2 v := by
      simp only [mem_insert, mem_singleton] at hm1 hm2
      rcases hm1 with rfl | rfl <;> rcases hm2 with h2 | h2
      · subst h2; exact ⟨b1, b2, hb1, ha1, hb2, hab1.symm, fun h => hne_pair (by subst h; rfl), hab2, hB1b, hB1a, hB2a, hB2b⟩
      · subst h2; exact ⟨b1, a2, hb1, ha1, ha2, hab1.symm, fun h => hne_pair (by subst h; exact pair_comm _ _), hab2.symm, hB1b, hB1a, hB2b, hB2a⟩
      · subst h2; exact ⟨a1, b2, ha1, hb1, hb2, hab1, fun h => hne_pair (by subst h; exact pair_comm _ _), hab2, hB1a, hB1b, hB2a, hB2b⟩
      · subst h2; exact ⟨a1, a2, ha1, hb1, ha2, hab1, fun h => hne_pair (by subst h; rfl), hab2.symm, hB1a, hB1b, hB2b, hB2a⟩
    obtain ⟨u, v, huH, hmH, hvH, hum, huv, hmv, hz1u, hz1m, hz2m, hz2v⟩ := h3
    have hrem : 3 ≤ (H \ ({u, m, v} : Finset V)).card := by
      have hcard3 : ({u, m, v} : Finset V).card ≤ 3 := by
        calc _ ≤ ({m, v} : Finset V).card + 1 := card_insert_le _ _
          _ ≤ 3 := by rw [card_pair hmv]
      have h1 := card_sdiff_add_card_inter H ({u, m, v} : Finset V)
      have h2 := card_le_card (inter_subset_right (s₁ := H) (s₂ := {u, m, v}))
      omega
    obtain ⟨S3, hS3_sub, hS3_card⟩ := exists_subset_card_eq hrem
    let e3 : Fin 3 ≃ S3 := (S3.equivFinOfCardEq hS3_card).symm
    have hs3 : ∀ j : Fin 3, (e3 j).1 ∈ H ∧ (e3 j).1 ≠ u ∧ (e3 j).1 ≠ m ∧ (e3 j).1 ≠ v := fun j => by
      have hm := hS3_sub (e3 j).2; have hn := (mem_sdiff.mp hm).2
      simp only [mem_insert, mem_singleton, not_or] at hn
      exact ⟨(mem_sdiff.mp hm).1, hn.1, hn.2.1, hn.2.2⟩
    have hne3 : ∀ i j : Fin 3, i ≠ j → (e3 i).1 ≠ (e3 j).1 := fun i j hij h => hij (e3.injective (Subtype.ext h))
    have huz1 : u ≠ z1 := fun h => hz1H (h ▸ huH)
    have huz2 : u ≠ z2 := fun h => hz2H (h ▸ huH)
    have hz1m' : z1 ≠ m := fun h => hz1H (h.symm ▸ hmH)
    have hz1v' : z1 ≠ v := fun h => hz1H (h.symm ▸ hvH)
    have hmz2 : m ≠ z2 := fun h => hz2H (h ▸ hmH)
    have hz2v' : z2 ≠ v := fun h => hz2H (h.symm ▸ hvH)
    let L : Fin 4 → List V := r9Vec4 [u, z1, m, z2, v] [(e3 0).1] [(e3 1).1] [(e3 2).1]
    refine four_row_linear_forest_c12 hQ hdisjQH hQmiss hHdeg L (fun i => by fin_cases i <;> simp [L, r9Vec4])
      ?_ ?_ (fun i => by fin_cases i <;> simp [L, r9Vec4, huH, (hs3 _).1])
      (fun i => by fin_cases i <;> simp [L, r9Vec4, hvH, (hs3 _).1]) ?_ ?_
      (by rw [show (univ : Finset (Fin 4)) = {0, 1, 2, 3} by decide]; simp [L, r9Vec4])
    · intro i; fin_cases i <;> simp [L, r9Vec4, hum, huv, hmv, hz12, huz1, huz2, hz1m', hz1v', hmz2, hz2v']
    · intro i; fin_cases i <;> simp [L, r9Vec4, hz1u.symm, hz1m, hz2m.symm, hz2v]
    · intro i x hx; fin_cases i <;> simp only [L, r9Vec4, List.mem_cons, List.not_mem_nil, or_false] at hx
      · rcases hx with rfl | rfl | rfl | rfl | rfl
        · exact Finset.disjoint_right.mp hdisjQH huH
        · exact hz1Q
        · exact Finset.disjoint_right.mp hdisjQH hmH
        · exact hz2Q
        · exact Finset.disjoint_right.mp hdisjQH hvH
      · subst hx; exact Finset.disjoint_right.mp hdisjQH (hs3 0).1
      · subst hx; exact Finset.disjoint_right.mp hdisjQH (hs3 1).1
      · subst hx; exact Finset.disjoint_right.mp hdisjQH (hs3 2).1
    · intro i j hij x hxi hxj
      fin_cases i <;> fin_cases j <;> simp only [L, r9Vec4, List.mem_cons, List.not_mem_nil, or_false] at hxi hxj <;>
        first | exact hij rfl |
          (subst hxj; rcases hxi with rfl | rfl | rfl | rfl | rfl
            <;> first | exact (hs3 _).2.1 rfl | exact hz1H (hs3 _).1 | exact (hs3 _).2.2.1 rfl | exact hz2H (hs3 _).1 | exact (hs3 _).2.2.2 rfl) |
          (subst hxi; rcases hxj with rfl | rfl | rfl | rfl | rfl
            <;> first | exact (hs3 _).2.1 rfl | exact hz1H (hs3 _).1 | exact (hs3 _).2.2.1 rfl | exact hz2H (hs3 _).1 | exact (hs3 _).2.2.2 rfl) |
          exact hne3 _ _ (by decide) (hxi.symm.trans hxj)

/-- Corollary 1b: if two distinct outside vertices `z1 ≠ z2 ∉ H ∪ Q` both have `>= 2` blue neighbours in `H`,
    then their blue neighbourhoods in `H` are IDENTICAL and have size EXACTLY 2! -/
theorem blue_two_outside_deg2 {B : SimpleGraph V} {Q H : Finset V}
    (hQ : Q.card = 4) (hH : 6 ≤ H.card) (hdisjQH : Disjoint Q H)
    (hQmiss : ∀ q ∈ Q, (H.filter fun h => ¬ B.Adj q h).card ≤ 1)
    (hHdeg : ∀ h ∈ H, 2 ≤ (Q.filter (B.Adj h)).card)
    (hnoB : ¬ (cycleGraph 12 ⊑ B))
    {z1 z2 : V} (hz12 : z1 ≠ z2)
    (hz1Q : z1 ∉ Q) (hz1H : z1 ∉ H) (hz2Q : z2 ∉ Q) (hz2H : z2 ∉ H)
    (hd1 : 2 ≤ (H.filter (B.Adj z1)).card) (hd2 : 2 ≤ (H.filter (B.Adj z2)).card) :
    H.filter (B.Adj z1) = H.filter (B.Adj z2) ∧ (H.filter (B.Adj z1)).card = 2 := by
  obtain ⟨a1, ha1, b1, hb1, hab1⟩ := one_lt_card.mp (by omega : 1 < (H.filter (B.Adj z1)).card)
  obtain ⟨a2, ha2, b2, hb2, hab2⟩ := one_lt_card.mp (by omega : 1 < (H.filter (B.Adj z2)).card)
  have hpair := blue_weight2_pair_unique hQ hH hdisjQH hQmiss hHdeg hnoB hz12 hz1Q hz1H hz2Q hz2H
    (mem_filter.mp ha1).1 (mem_filter.mp hb1).1 hab1 (mem_filter.mp ha1).2 (mem_filter.mp hb1).2
    (mem_filter.mp ha2).1 (mem_filter.mp hb2).1 hab2 (mem_filter.mp ha2).2 (mem_filter.mp hb2).2
  have h1eq : H.filter (B.Adj z1) = {a1, b1} := by
    ext x; constructor
    · intro hx; by_contra hnot
      have hxa1 : x ≠ a1 := fun h => hnot (h ▸ mem_insert_self _ _)
      have hp' := blue_weight2_pair_unique hQ hH hdisjQH hQmiss hHdeg hnoB hz12 hz1Q hz1H hz2Q hz2H
        (mem_filter.mp ha1).1 (mem_filter.mp hx).1 hxa1.symm (mem_filter.mp ha1).2 (mem_filter.mp hx).2
        (mem_filter.mp ha2).1 (mem_filter.mp hb2).1 hab2 (mem_filter.mp ha2).2 (mem_filter.mp hb2).2
      exact hnot (hpair.symm ▸ hp' ▸ mem_insert_of_mem (mem_singleton_self _))
    · intro hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
  have h2eq : H.filter (B.Adj z2) = {a2, b2} := by
    ext x; constructor
    · intro hx; by_contra hnot
      have hxa2 : x ≠ a2 := fun h => hnot (h ▸ mem_insert_self _ _)
      have hp' := blue_weight2_pair_unique hQ hH hdisjQH hQmiss hHdeg hnoB hz12 hz1Q hz1H hz2Q hz2H
        (mem_filter.mp ha1).1 (mem_filter.mp hb1).1 hab1 (mem_filter.mp ha1).2 (mem_filter.mp hb1).2
        (mem_filter.mp ha2).1 (mem_filter.mp hx).1 hxa2.symm (mem_filter.mp ha2).2 (mem_filter.mp hx).2
      exact hnot (hpair ▸ hp'.symm ▸ mem_insert_of_mem (mem_singleton_self _))
    · intro hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
  exact ⟨by rw [h1eq, h2eq, hpair], by rw [h1eq, card_pair hab1]⟩

/-- Corollary 2 of `four_row_linear_forest_c12` (Paper line 926):
    If `Y_sub` is disjoint from `H ∪ Q` (`5 <= |H|`) and every two distinct `y1, y2 ∈ Y_sub` share
    a blue neighbour `p ∉ H ∪ Q ∪ Y_sub`, then NO two disjoint blue edges exist between `H` and `Y_sub`! -/
theorem blue_cross_no_two_disjoint {B : SimpleGraph V} {Q H Y_sub : Finset V}
    (hQ : Q.card = 4) (hH : 5 ≤ H.card) (hdisjQH : Disjoint Q H)
    (hdisjHY : Disjoint H Y_sub) (hdisjQY : Disjoint Q Y_sub)
    (hQmiss : ∀ q ∈ Q, (H.filter fun h => ¬ B.Adj q h).card ≤ 1)
    (hHdeg : ∀ h ∈ H, 2 ≤ (Q.filter (B.Adj h)).card)
    (hshare : ∀ y1 ∈ Y_sub, ∀ y2 ∈ Y_sub, y1 ≠ y2 →
      ∃ p : V, p ∉ Q ∧ p ∉ H ∧ p ∉ Y_sub ∧ B.Adj p y1 ∧ B.Adj p y2)
    (hnoB : ¬ (cycleGraph 12 ⊑ B))
    {h1 h2 y1 y2 : V} (hh1 : h1 ∈ H) (hh2 : h2 ∈ H) (hh12 : h1 ≠ h2)
    (hy1 : y1 ∈ Y_sub) (hy2 : y2 ∈ Y_sub) (hy12 : y1 ≠ y2)
    (hB1 : B.Adj h1 y1) (hB2 : B.Adj h2 y2) :
    False := by
  obtain ⟨p, hpQ, hpH, hpY, hpy1, hpy2⟩ := hshare y1 hy1 y2 hy2 hy12
  have hrem : 3 ≤ ((H.erase h1).erase h2).card := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hh12.symm, hh2⟩), card_erase_of_mem hh1]; omega
  obtain ⟨S3, hS3_sub, hS3_card⟩ := exists_subset_card_eq hrem
  let e3 : Fin 3 ≃ S3 := (S3.equivFinOfCardEq hS3_card).symm
  have hs3 : ∀ j : Fin 3, (e3 j).1 ∈ H ∧ (e3 j).1 ≠ h2 ∧ (e3 j).1 ≠ h1 := fun j =>
    ⟨erase_subset _ _ (erase_subset _ _ (hS3_sub (e3 j).2)),
     (mem_erase.mp (hS3_sub (e3 j).2)).1, (mem_erase.mp (erase_subset _ _ (hS3_sub (e3 j).2))).1⟩
  have hne3 : ∀ i j : Fin 3, i ≠ j → (e3 i).1 ≠ (e3 j).1 := fun i j hij h => hij (e3.injective (Subtype.ext h))
  have hh1y1 : h1 ≠ y1 := fun h => Finset.disjoint_left.mp hdisjHY hh1 (h ▸ hy1)
  have hh1y2 : h1 ≠ y2 := fun h => Finset.disjoint_left.mp hdisjHY hh1 (h ▸ hy2)
  have hh2y1 : h2 ≠ y1 := fun h => Finset.disjoint_left.mp hdisjHY hh2 (h ▸ hy1)
  have hh2y2 : h2 ≠ y2 := fun h => Finset.disjoint_left.mp hdisjHY hh2 (h ▸ hy2)
  have hh1p : h1 ≠ p := fun h => hpH (h ▸ hh1)
  have hh2p : h2 ≠ p := fun h => hpH (h ▸ hh2)
  have hy1p : y1 ≠ p := fun h => hpY (h ▸ hy1)
  have hy2p : y2 ≠ p := fun h => hpY (h ▸ hy2)
  let L : Fin 4 → List V := r9Vec4 [h1, y1, p, y2, h2] [(e3 0).1] [(e3 1).1] [(e3 2).1]
  apply hnoB
  refine four_row_linear_forest_c12 hQ hdisjQH hQmiss hHdeg L (fun i => by fin_cases i <;> simp [L, r9Vec4])
    ?_ ?_ (fun i => by fin_cases i <;> simp [L, r9Vec4, hh1, (hs3 _).1])
    (fun i => by fin_cases i <;> simp [L, r9Vec4, hh2, (hs3 _).1]) ?_ ?_
    (by rw [show (univ : Finset (Fin 4)) = {0, 1, 2, 3} by decide]; simp [L, r9Vec4])
  · intro i; fin_cases i <;> simp [L, r9Vec4, hh12, hy12, hh1y1, hh1y2, hh2y1.symm, hh2y2.symm, hh1p, hh2p.symm, hy1p, hy2p.symm]
  · intro i; fin_cases i <;> simp [L, r9Vec4, hB1, hpy1.symm, hpy2, hB2.symm]
  · intro i x hx; fin_cases i <;> simp only [L, r9Vec4, List.mem_cons, List.not_mem_nil, or_false] at hx
    · rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact Finset.disjoint_right.mp hdisjQH hh1
      · exact Finset.disjoint_right.mp hdisjQY hy1
      · exact hpQ
      · exact Finset.disjoint_right.mp hdisjQY hy2
      · exact Finset.disjoint_right.mp hdisjQH hh2
    · subst hx; exact Finset.disjoint_right.mp hdisjQH (hs3 0).1
    · subst hx; exact Finset.disjoint_right.mp hdisjQH (hs3 1).1
    · subst hx; exact Finset.disjoint_right.mp hdisjQH (hs3 2).1
  · intro i j hij x hxi hxj
    fin_cases i <;> fin_cases j <;> simp only [L, r9Vec4, List.mem_cons, List.not_mem_nil, or_false] at hxi hxj <;>
      first | exact hij rfl |
        (subst hxj; rcases hxi with rfl | rfl | rfl | rfl | rfl
          <;> first | exact (hs3 _).2.2 rfl | exact Finset.disjoint_left.mp hdisjHY (hs3 _).1 hy1 |
            exact hpH (hs3 _).1 | exact Finset.disjoint_left.mp hdisjHY (hs3 _).1 hy2 | exact (hs3 _).2.1 rfl) |
        (subst hxi; rcases hxj with rfl | rfl | rfl | rfl | rfl
          <;> first | exact (hs3 _).2.2 rfl | exact Finset.disjoint_left.mp hdisjHY (hs3 _).1 hy1 |
            exact hpH (hs3 _).1 | exact Finset.disjoint_left.mp hdisjHY (hs3 _).1 hy2 | exact (hs3 _).2.1 rfl) |
        exact hne3 _ _ (by decide) (hxi.symm.trans hxj)

/-! ### Reusable Four-Row Forest Wrappers and Blue Internal Edge Bounds (Paper lines 928-930) -/

private lemma r9_forest_5_1_1_1 {B : SimpleGraph V} {Q H : Finset V}
    (hQ : Q.card = 4) (hdisjQH : Disjoint Q H)
    (hQmiss : ∀ q ∈ Q, (H.filter fun h => ¬ B.Adj q h).card ≤ 1)
    (hHdeg : ∀ h ∈ H, 2 ≤ (Q.filter (B.Adj h)).card)
    (A : List V) (hAlen : A.length = 5) (hAnd : A.Nodup) (hAch : A.IsChain B.Adj)
    (hAhd : A.head (by intro h; rw [h] at hAlen; simp at hAlen) ∈ H)
    (hAlt : A.getLast (by intro h; rw [h] at hAlen; simp at hAlen) ∈ H)
    (hAQ : ∀ x ∈ A, x ∉ Q)
    (hrem : 3 ≤ (H.filter fun h => h ∉ A).card) :
    cycleGraph 12 ⊑ B := by
  obtain ⟨S3, hS3_sub, hS3_card⟩ := exists_subset_card_eq hrem
  let e3 : Fin 3 ≃ S3 := (S3.equivFinOfCardEq hS3_card).symm
  have hs3 : ∀ j : Fin 3, (e3 j).1 ∈ H ∧ (e3 j).1 ∉ A := fun j => mem_filter.mp (hS3_sub (e3 j).2)
  have hne3 : ∀ i j : Fin 3, i ≠ j → (e3 i).1 ≠ (e3 j).1 := fun i j hij h => hij (e3.injective (Subtype.ext h))
  let L : Fin 4 → List V := r9Vec4 A [(e3 0).1] [(e3 1).1] [(e3 2).1]
  have hAne : A ≠ [] := by intro h; rw [h] at hAlen; simp at hAlen
  refine four_row_linear_forest_c12 hQ hdisjQH hQmiss hHdeg L
    (fun i => by fin_cases i <;> simp [L, r9Vec4, hAne])
    (fun i => by fin_cases i <;> simp [L, r9Vec4, hAnd])
    (fun i => by fin_cases i <;> simp [L, r9Vec4, hAch])
    (fun i => by fin_cases i <;> simp [L, r9Vec4, hAhd, (hs3 _).1])
    (fun i => by fin_cases i <;> simp [L, r9Vec4, hAlt, (hs3 _).1])
    (fun i x hx => by
      fin_cases i <;> simp only [L, r9Vec4] at hx
      · exact hAQ x hx
      · rw [List.mem_singleton.mp hx]; exact Finset.disjoint_right.mp hdisjQH (hs3 0).1
      · rw [List.mem_singleton.mp hx]; exact Finset.disjoint_right.mp hdisjQH (hs3 1).1
      · rw [List.mem_singleton.mp hx]; exact Finset.disjoint_right.mp hdisjQH (hs3 2).1)
    ?_ (by rw [show (univ : Finset (Fin 4)) = {0, 1, 2, 3} by decide]; simp [L, r9Vec4, hAlen])
  intro i j hij x hxi hxj
  fin_cases i <;> fin_cases j <;> simp only [L, r9Vec4] at hxi hxj <;>
    first | exact hij rfl |
      exact (hs3 _).2 (List.mem_singleton.mp hxj ▸ hxi) |
      exact (hs3 _).2 (List.mem_singleton.mp hxi ▸ hxj) |
      exact hne3 _ _ (by decide) ((List.mem_singleton.mp hxi).symm.trans (List.mem_singleton.mp hxj))

private lemma r9_forest_4_2_1_1 {B : SimpleGraph V} {Q H : Finset V}
    (hQ : Q.card = 4) (hdisjQH : Disjoint Q H)
    (hQmiss : ∀ q ∈ Q, (H.filter fun h => ¬ B.Adj q h).card ≤ 1)
    (hHdeg : ∀ h ∈ H, 2 ≤ (Q.filter (B.Adj h)).card)
    (A C : List V) (hAlen : A.length = 4) (hClen : C.length = 2)
    (hAnd : A.Nodup) (hCnd : C.Nodup) (hAch : A.IsChain B.Adj) (hCch : C.IsChain B.Adj)
    (hAhd : A.head (by intro h; rw [h] at hAlen; simp at hAlen) ∈ H)
    (hAlt : A.getLast (by intro h; rw [h] at hAlen; simp at hAlen) ∈ H)
    (hChd : C.head (by intro h; rw [h] at hClen; simp at hClen) ∈ H)
    (hClt : C.getLast (by intro h; rw [h] at hClen; simp at hClen) ∈ H)
    (hAQ : ∀ x ∈ A, x ∉ Q) (hCQ : ∀ x ∈ C, x ∉ Q)
    (hAC : ∀ x ∈ A, x ∉ C)
    (hrem : 2 ≤ (H.filter fun h => h ∉ A ∧ h ∉ C).card) :
    cycleGraph 12 ⊑ B := by
  obtain ⟨h1, hh1, h2, hh2, hh12⟩ := one_lt_card.mp (by omega : 1 < (H.filter fun h => h ∉ A ∧ h ∉ C).card)
  have h1p := mem_filter.mp hh1; have h2p := mem_filter.mp hh2
  let L : Fin 4 → List V := r9Vec4 A C [h1] [h2]
  have hAne : A ≠ [] := by intro h; rw [h] at hAlen; simp at hAlen
  have hCne : C ≠ [] := by intro h; rw [h] at hClen; simp at hClen
  refine four_row_linear_forest_c12 hQ hdisjQH hQmiss hHdeg L
    (fun i => by fin_cases i <;> simp [L, r9Vec4, hAne, hCne])
    (fun i => by fin_cases i <;> simp [L, r9Vec4, hAnd, hCnd])
    (fun i => by fin_cases i <;> simp [L, r9Vec4, hAch, hCch])
    (fun i => by fin_cases i <;> simp [L, r9Vec4, hAhd, hChd, h1p.1, h2p.1])
    (fun i => by fin_cases i <;> simp [L, r9Vec4, hAlt, hClt, h1p.1, h2p.1])
    (fun i x hx => by
      fin_cases i <;> simp only [L, r9Vec4] at hx
      · exact hAQ x hx
      · exact hCQ x hx
      · rw [List.mem_singleton.mp hx]; exact Finset.disjoint_right.mp hdisjQH h1p.1
      · rw [List.mem_singleton.mp hx]; exact Finset.disjoint_right.mp hdisjQH h2p.1)
    ?_ (by rw [show (univ : Finset (Fin 4)) = {0, 1, 2, 3} by decide]; simp [L, r9Vec4, hAlen, hClen])
  intro i j hij x hxi hxj
  fin_cases i <;> fin_cases j <;> simp only [L, r9Vec4] at hxi hxj
  · exact hij rfl
  · exact hAC x hxi hxj
  · exact h1p.2.1 (List.mem_singleton.mp hxj ▸ hxi)
  · exact h2p.2.1 (List.mem_singleton.mp hxj ▸ hxi)
  · exact hAC x hxj hxi
  · exact hij rfl
  · exact h1p.2.2 (List.mem_singleton.mp hxj ▸ hxi)
  · exact h2p.2.2 (List.mem_singleton.mp hxj ▸ hxi)
  · exact h1p.2.1 (List.mem_singleton.mp hxi ▸ hxj)
  · exact h1p.2.2 (List.mem_singleton.mp hxi ▸ hxj)
  · exact hij rfl
  · exact hh12 ((List.mem_singleton.mp hxi).symm.trans (List.mem_singleton.mp hxj))
  · exact h2p.2.1 (List.mem_singleton.mp hxi ▸ hxj)
  · exact h2p.2.2 (List.mem_singleton.mp hxi ▸ hxj)
  · exact hh12 ((List.mem_singleton.mp hxj).symm.trans (List.mem_singleton.mp hxi))
  · exact hij rfl

private lemma r9_forest_3_3_1_1 {B : SimpleGraph V} {Q H : Finset V}
    (hQ : Q.card = 4) (hdisjQH : Disjoint Q H)
    (hQmiss : ∀ q ∈ Q, (H.filter fun h => ¬ B.Adj q h).card ≤ 1)
    (hHdeg : ∀ h ∈ H, 2 ≤ (Q.filter (B.Adj h)).card)
    (A C : List V) (hAlen : A.length = 3) (hClen : C.length = 3)
    (hAnd : A.Nodup) (hCnd : C.Nodup) (hAch : A.IsChain B.Adj) (hCch : C.IsChain B.Adj)
    (hAhd : A.head (by intro h; rw [h] at hAlen; simp at hAlen) ∈ H)
    (hAlt : A.getLast (by intro h; rw [h] at hAlen; simp at hAlen) ∈ H)
    (hChd : C.head (by intro h; rw [h] at hClen; simp at hClen) ∈ H)
    (hClt : C.getLast (by intro h; rw [h] at hClen; simp at hClen) ∈ H)
    (hAQ : ∀ x ∈ A, x ∉ Q) (hCQ : ∀ x ∈ C, x ∉ Q)
    (hAC : ∀ x ∈ A, x ∉ C)
    (hrem : 2 ≤ (H.filter fun h => h ∉ A ∧ h ∉ C).card) :
    cycleGraph 12 ⊑ B := by
  obtain ⟨h1, hh1, h2, hh2, hh12⟩ := one_lt_card.mp (by omega : 1 < (H.filter fun h => h ∉ A ∧ h ∉ C).card)
  have h1p := mem_filter.mp hh1; have h2p := mem_filter.mp hh2
  let L : Fin 4 → List V := r9Vec4 A C [h1] [h2]
  have hAne : A ≠ [] := by intro h; rw [h] at hAlen; simp at hAlen
  have hCne : C ≠ [] := by intro h; rw [h] at hClen; simp at hClen
  refine four_row_linear_forest_c12 hQ hdisjQH hQmiss hHdeg L
    (fun i => by fin_cases i <;> simp [L, r9Vec4, hAne, hCne])
    (fun i => by fin_cases i <;> simp [L, r9Vec4, hAnd, hCnd])
    (fun i => by fin_cases i <;> simp [L, r9Vec4, hAch, hCch])
    (fun i => by fin_cases i <;> simp [L, r9Vec4, hAhd, hChd, h1p.1, h2p.1])
    (fun i => by fin_cases i <;> simp [L, r9Vec4, hAlt, hClt, h1p.1, h2p.1])
    (fun i x hx => by
      fin_cases i <;> simp only [L, r9Vec4] at hx
      · exact hAQ x hx
      · exact hCQ x hx
      · rw [List.mem_singleton.mp hx]; exact Finset.disjoint_right.mp hdisjQH h1p.1
      · rw [List.mem_singleton.mp hx]; exact Finset.disjoint_right.mp hdisjQH h2p.1)
    ?_ (by rw [show (univ : Finset (Fin 4)) = {0, 1, 2, 3} by decide]; simp [L, r9Vec4, hAlen, hClen])
  intro i j hij x hxi hxj
  fin_cases i <;> fin_cases j <;> simp only [L, r9Vec4] at hxi hxj
  · exact hij rfl
  · exact hAC x hxi hxj
  · exact h1p.2.1 (List.mem_singleton.mp hxj ▸ hxi)
  · exact h2p.2.1 (List.mem_singleton.mp hxj ▸ hxi)
  · exact hAC x hxj hxi
  · exact hij rfl
  · exact h1p.2.2 (List.mem_singleton.mp hxj ▸ hxi)
  · exact h2p.2.2 (List.mem_singleton.mp hxj ▸ hxi)
  · exact h1p.2.1 (List.mem_singleton.mp hxi ▸ hxj)
  · exact h1p.2.2 (List.mem_singleton.mp hxi ▸ hxj)
  · exact hij rfl
  · exact hh12 ((List.mem_singleton.mp hxi).symm.trans (List.mem_singleton.mp hxj))
  · exact h2p.2.1 (List.mem_singleton.mp hxi ▸ hxj)
  · exact h2p.2.2 (List.mem_singleton.mp hxi ▸ hxj)
  · exact hh12 ((List.mem_singleton.mp hxj).symm.trans (List.mem_singleton.mp hxi))
  · exact hij rfl

private lemma r9_forest_3_2_2_1 {B : SimpleGraph V} {Q H : Finset V}
    (hQ : Q.card = 4) (hdisjQH : Disjoint Q H)
    (hQmiss : ∀ q ∈ Q, (H.filter fun h => ¬ B.Adj q h).card ≤ 1)
    (hHdeg : ∀ h ∈ H, 2 ≤ (Q.filter (B.Adj h)).card)
    (A C D : List V) (hAlen : A.length = 3) (hClen : C.length = 2) (hDlen : D.length = 2)
    (hAnd : A.Nodup) (hCnd : C.Nodup) (hDnd : D.Nodup)
    (hAch : A.IsChain B.Adj) (hCch : C.IsChain B.Adj) (hDch : D.IsChain B.Adj)
    (hAhd : A.head (by intro h; rw [h] at hAlen; simp at hAlen) ∈ H)
    (hAlt : A.getLast (by intro h; rw [h] at hAlen; simp at hAlen) ∈ H)
    (hChd : C.head (by intro h; rw [h] at hClen; simp at hClen) ∈ H)
    (hClt : C.getLast (by intro h; rw [h] at hClen; simp at hClen) ∈ H)
    (hDhd : D.head (by intro h; rw [h] at hDlen; simp at hDlen) ∈ H)
    (hDlt : D.getLast (by intro h; rw [h] at hDlen; simp at hDlen) ∈ H)
    (hAQ : ∀ x ∈ A, x ∉ Q) (hCQ : ∀ x ∈ C, x ∉ Q) (hDQ : ∀ x ∈ D, x ∉ Q)
    (hAC : ∀ x ∈ A, x ∉ C) (hAD : ∀ x ∈ A, x ∉ D) (hCD : ∀ x ∈ C, x ∉ D)
    (hrem : 1 ≤ (H.filter fun h => h ∉ A ∧ h ∉ C ∧ h ∉ D).card) :
    cycleGraph 12 ⊑ B := by
  obtain ⟨h1, hh1⟩ := card_pos.mp (by omega : 0 < (H.filter fun h => h ∉ A ∧ h ∉ C ∧ h ∉ D).card)
  have h1p := mem_filter.mp hh1
  let L : Fin 4 → List V := r9Vec4 A C D [h1]
  have hAne : A ≠ [] := by intro h; rw [h] at hAlen; simp at hAlen
  have hCne : C ≠ [] := by intro h; rw [h] at hClen; simp at hClen
  have hDne : D ≠ [] := by intro h; rw [h] at hDlen; simp at hDlen
  refine four_row_linear_forest_c12 hQ hdisjQH hQmiss hHdeg L
    (fun i => by fin_cases i <;> simp [L, r9Vec4, hAne, hCne, hDne])
    (fun i => by fin_cases i <;> simp [L, r9Vec4, hAnd, hCnd, hDnd])
    (fun i => by fin_cases i <;> simp [L, r9Vec4, hAch, hCch, hDch])
    (fun i => by fin_cases i <;> simp [L, r9Vec4, hAhd, hChd, hDhd, h1p.1])
    (fun i => by fin_cases i <;> simp [L, r9Vec4, hAlt, hClt, hDlt, h1p.1])
    (fun i x hx => by
      fin_cases i <;> simp only [L, r9Vec4] at hx
      · exact hAQ x hx
      · exact hCQ x hx
      · exact hDQ x hx
      · rw [List.mem_singleton.mp hx]; exact Finset.disjoint_right.mp hdisjQH h1p.1)
    ?_ (by rw [show (univ : Finset (Fin 4)) = {0, 1, 2, 3} by decide]; simp [L, r9Vec4, hAlen, hClen, hDlen])
  intro i j hij x hxi hxj
  fin_cases i <;> fin_cases j <;> simp only [L, r9Vec4] at hxi hxj
  · exact hij rfl
  · exact hAC x hxi hxj
  · exact hAD x hxi hxj
  · exact h1p.2.1 (List.mem_singleton.mp hxj ▸ hxi)
  · exact hAC x hxj hxi
  · exact hij rfl
  · exact hCD x hxi hxj
  · exact h1p.2.2.1 (List.mem_singleton.mp hxj ▸ hxi)
  · exact hAD x hxj hxi
  · exact hCD x hxj hxi
  · exact hij rfl
  · exact h1p.2.2.2 (List.mem_singleton.mp hxj ▸ hxi)
  · exact h1p.2.1 (List.mem_singleton.mp hxi ▸ hxj)
  · exact h1p.2.2.1 (List.mem_singleton.mp hxi ▸ hxj)
  · exact h1p.2.2.2 (List.mem_singleton.mp hxi ▸ hxj)
  · exact hij rfl

/-- Any `P_4`-free graph on `S` has at most `S.card` edges (components are isolated vertices,
    stars, or triangles; proved cleanly by strong induction on `S.card`). -/
private lemma p4_free_edgeCount_le_card {B : SimpleGraph V} :
    ∀ n : ℕ, ∀ S : Finset V, S.card ≤ n →
      (∀ a b c d : V, a ∈ S → b ∈ S → c ∈ S → d ∈ S →
        a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
        B.Adj a b → B.Adj b c → B.Adj c d → False) →
      edgeCountIn B S ≤ S.card := by
  intro n
  induction n with
  | zero =>
    intro S hS _
    have h0 : S = ∅ := card_eq_zero.mp (by omega)
    subst h0
    have hmul := two_mul_edgeCountIn_eq_sum_degIn B ∅
    rw [sum_empty] at hmul; omega
  | succ n ih =>
    intro S hS hnoP4
    by_cases hempty : S.card = 0
    · have h0 : S = ∅ := card_eq_zero.mp hempty
      subst h0; have hmul := two_mul_edgeCountIn_eq_sum_degIn B ∅; rw [sum_empty] at hmul; omega
    · by_cases hdeg1 : ∃ v ∈ S, degIn B S v ≤ 1
      · obtain ⟨v, hvS, hvdeg⟩ := hdeg1
        have hce : (S.erase v).card = S.card - 1 := card_erase_of_mem hvS
        have hih := ih (S.erase v) (by omega) fun a b c d ha hb hc hd =>
          hnoP4 a b c d (erase_subset _ _ ha) (erase_subset _ _ hb) (erase_subset _ _ hc) (erase_subset _ _ hd)
        have hsplit := edgeCountIn_erase B hvS
        omega
      · push Not at hdeg1
        obtain ⟨v, hvS⟩ := card_pos.mp (by omega : 0 < S.card)
        have hv2 : 2 ≤ (S.filter (B.Adj v)).card := hdeg1 v hvS
        obtain ⟨u, hu, w, hw, huw⟩ := one_lt_card.mp (by omega : 1 < (S.filter (B.Adj v)).card)
        have huS : u ∈ S := (mem_filter.mp hu).1; have hvu : B.Adj v u := (mem_filter.mp hu).2
        have hwS : w ∈ S := (mem_filter.mp hw).1; have hvw : B.Adj v w := (mem_filter.mp hw).2
        have huv : u ≠ v := hvu.ne.symm; have hvw_ne : v ≠ w := hvw.ne
        -- `u` has degree `>= 2` in `S`, so it has a neighbour `x ≠ v`; if `x ≠ w`, then `x-u-v-w` is `P_4`!
        have huw_adj : B.Adj u w := by
          have hu2 : 2 ≤ (S.filter (B.Adj u)).card := hdeg1 u huS
          obtain ⟨x, hx⟩ := card_pos.mp (by
            have : ((S.filter (B.Adj u)).erase v).card = (S.filter (B.Adj u)).card - 1 :=
              card_erase_of_mem (mem_filter.mpr ⟨hvS, hvu.symm⟩)
            omega : 0 < ((S.filter (B.Adj u)).erase v).card)
          have hxv : x ≠ v := (mem_erase.mp hx).1
          have hxS : x ∈ S := (mem_filter.mp (erase_subset _ _ hx)).1
          have hux : B.Adj u x := (mem_filter.mp (erase_subset _ _ hx)).2
          by_cases hxw : x = w
          · exact hxw ▸ hux
          · exfalso
            exact hnoP4 x u v w hxS huS hvS hwS hux.ne.symm hxv hxw huv huw hvw_ne hux.symm hvu.symm hvw
        -- No vertex in `T = {u, v, w}` has any neighbour in `S \ T` (else `P_4`)!
        let T : Finset V := {u, v, w}
        have hTsub : T ⊆ S := insert_subset huS (insert_subset hvS (singleton_subset_iff.mpr hwS))
        have hTcard : T.card = 3 := by
          rw [card_insert_of_notMem (by simp [huv, huw]), card_pair hvw_ne]
        have hcross0 : crossEdges B T (S \ T) = 0 := by
          rw [crossEdges_eq_sum_degIn]
          refine sum_eq_zero fun t ht => ?_
          unfold degIn; rw [card_eq_zero, filter_eq_empty_iff]
          intro y hy hty
          have hyS : y ∈ S := (mem_sdiff.mp hy).1
          have hyT : y ∉ T := (mem_sdiff.mp hy).2
          have hyu : y ≠ u := fun h => hyT (h ▸ mem_insert_self _ _)
          have hyv : y ≠ v := fun h => hyT (h ▸ mem_insert_of_mem (mem_insert_self _ _))
          have hyw : y ≠ w := fun h => hyT (h ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
          simp only [T, mem_insert, mem_singleton] at ht
          rcases ht with h | h | h
          · rw [h] at hty; exact hnoP4 y u v w hyS huS hvS hwS hyu hyv hyw huv huw hvw_ne hty.symm hvu.symm hvw
          · rw [h] at hty; exact hnoP4 y v u w hyS hvS huS hwS hyv hyu hyw huv.symm hvw_ne huw hty.symm hvu huw_adj
          · rw [h] at hty; exact hnoP4 y w u v hyS hwS huS hvS hyw hyu hyv huw.symm hvw_ne.symm huv hty.symm huw_adj.symm hvu.symm
        have hTe : edgeCountIn B T ≤ 3 := by
          have h := edgeCountIn_le_choose_two B T; rw [hTcard] at h; omega
        have hsplit := edgeCountIn_union_disjoint B (A := T) (B := S \ T) disjoint_sdiff_self_right
        rw [union_sdiff_of_subset hTsub, hcross0] at hsplit
        have hsd := card_sdiff_add_card_eq_card hTsub
        have hih := ih (S \ T) (by omega) fun a b c d ha hb hc hd =>
          hnoP4 a b c d (sdiff_subset ha) (sdiff_subset hb) (sdiff_subset hc) (sdiff_subset hd)
        omega

/-- **Blue Internal Edge Bound (Paper line 928):**
    For `8 <= H.card` under the blue four-row condition on `(Q, H)` and `¬ C_12 ⊑ B`,
    `edgeCountIn B H ≤ H.card`. -/
theorem blue_internal_le_card {B : SimpleGraph V} {Q H : Finset V}
    (hQ : Q.card = 4) (hH : 8 ≤ H.card) (hdisjQH : Disjoint Q H)
    (hQmiss : ∀ q ∈ Q, (H.filter fun h => ¬ B.Adj q h).card ≤ 1)
    (hHdeg : ∀ h ∈ H, 2 ≤ (Q.filter (B.Adj h)).card)
    (hnoB : ¬ (cycleGraph 12 ⊑ B)) :
    edgeCountIn B H ≤ H.card := by
  have hnoP5 : ∀ v0 v1 v2 v3 v4 : V,
      v0 ∈ H → v1 ∈ H → v2 ∈ H → v3 ∈ H → v4 ∈ H →
      [v0, v1, v2, v3, v4].Nodup → [v0, v1, v2, v3, v4].IsChain B.Adj → False := by
    intro v0 v1 v2 v3 v4 h0 h1 h2 h3 h4 hnd hch
    apply hnoB
    refine r9_forest_5_1_1_1 hQ hdisjQH hQmiss hHdeg [v0, v1, v2, v3, v4] rfl hnd hch h0 h4
      (fun x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> exact Finset.disjoint_right.mp hdisjQH ‹_ ∈ H›) ?_
    have hcard5 : ({v0, v1, v2, v3, v4} : Finset V).card ≤ 5 := by
      calc _ ≤ ({v1, v2, v3, v4} : Finset V).card + 1 := card_insert_le _ _
        _ ≤ ({v2, v3, v4} : Finset V).card + 2 := by have := card_insert_le v1 ({v2, v3, v4} : Finset V); omega
        _ ≤ ({v3, v4} : Finset V).card + 3 := by have := card_insert_le v2 ({v3, v4} : Finset V); omega
        _ ≤ ({v4} : Finset V).card + 4 := by have := card_insert_le v3 ({v4} : Finset V); omega
        _ = 5 := by simp
    have hsub : H \ ({v0, v1, v2, v3, v4} : Finset V) ⊆ H.filter fun h => h ∉ [v0, v1, v2, v3, v4] := by
      intro h hh; refine mem_filter.mpr ⟨(mem_sdiff.mp hh).1, fun hm => (mem_sdiff.mp hh).2 ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      simp only [mem_insert, mem_singleton]; exact hm
    have h1' := card_sdiff_add_card_inter H ({v0, v1, v2, v3, v4} : Finset V)
    have h2' := card_le_card (inter_subset_right (s₁ := H) (s₂ := {v0, v1, v2, v3, v4}))
    have h3' := card_le_card hsub; omega
  have hnoP4P2 : ∀ a b c d e f : V,
      a ∈ H → b ∈ H → c ∈ H → d ∈ H → e ∈ H → f ∈ H →
      [a, b, c, d].Nodup → [a, b, c, d].IsChain B.Adj →
      e ≠ f → B.Adj e f → (∀ x ∈ ([a, b, c, d] : List V), x ≠ e ∧ x ≠ f) → False := by
    intro a b c d e f ha hb hc hd he hf hnd hch hef hBef hdisj
    apply hnoB
    refine r9_forest_4_2_1_1 hQ hdisjQH hQmiss hHdeg [a, b, c, d] [e, f] rfl rfl hnd
      (by simp [hef]) hch (by simp [hBef]) ha hd he hf
      (fun x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> exact Finset.disjoint_right.mp hdisjQH ‹_ ∈ H›)
      (fun x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> exact Finset.disjoint_right.mp hdisjQH ‹_ ∈ H›)
      (fun x hx1 hx2 => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx2
        rcases hx2 with rfl | rfl; exact (hdisj x hx1).1 rfl; exact (hdisj x hx1).2 rfl) ?_
    have hcard6 : ({a, b, c, d, e, f} : Finset V).card ≤ 6 := by
      calc _ ≤ ({b, c, d, e, f} : Finset V).card + 1 := card_insert_le _ _
        _ ≤ ({c, d, e, f} : Finset V).card + 2 := by have := card_insert_le b ({c, d, e, f} : Finset V); omega
        _ ≤ ({d, e, f} : Finset V).card + 3 := by have := card_insert_le c ({d, e, f} : Finset V); omega
        _ ≤ ({e, f} : Finset V).card + 4 := by have := card_insert_le d ({e, f} : Finset V); omega
        _ ≤ 6 := by rw [card_pair hef]
    have hsub : H \ ({a, b, c, d, e, f} : Finset V) ⊆ H.filter fun h => h ∉ [a, b, c, d] ∧ h ∉ [e, f] := by
      intro h hh; refine mem_filter.mpr ⟨(mem_sdiff.mp hh).1, ?_, ?_⟩
      · intro hm; apply (mem_sdiff.mp hh).2; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        simp only [mem_insert, mem_singleton]; rcases hm with rfl | rfl | rfl | rfl <;> simp
      · intro hm; apply (mem_sdiff.mp hh).2; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        simp only [mem_insert, mem_singleton]; rcases hm with rfl | rfl <;> simp
    have h1' := card_sdiff_add_card_inter H ({a, b, c, d, e, f} : Finset V)
    have h2' := card_le_card (inter_subset_right (s₁ := H) (s₂ := {a, b, c, d, e, f}))
    have h3' := card_le_card hsub; omega
  by_cases hexP4 : ∃ a b c d : V, a ∈ H ∧ b ∈ H ∧ c ∈ H ∧ d ∈ H ∧
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧ B.Adj a b ∧ B.Adj b c ∧ B.Adj c d
  · obtain ⟨a, b, c, d, ha, hb, hc, hd, hab, hac, had, hbc, hbd, hcd, hBab, hBbc, hBcd⟩ := hexP4
    let K : Finset V := {a, b, c, d}
    have hKsub : K ⊆ H := insert_subset ha (insert_subset hb (insert_subset hc (singleton_subset_iff.mpr hd)))
    have hKcard : K.card = 4 := by
      rw [card_insert_of_notMem (by simp [hab, hac, had]),
          card_insert_of_notMem (by simp [hbc, hbd]), card_pair hcd]
    have hR_no_edge : edgeCountIn B (H \ K) = 0 := by
      have hmul := two_mul_edgeCountIn_eq_sum_degIn B (H \ K)
      have h0 : ∑ x ∈ H \ K, degIn B (H \ K) x = 0 := by
        refine sum_eq_zero fun x hx => ?_
        unfold degIn; rw [card_eq_zero, filter_eq_empty_iff]
        intro y hy hBxy
        have hxK := (mem_sdiff.mp hx).2; have hyK := (mem_sdiff.mp hy).2
        simp only [K, mem_insert, mem_singleton, not_or] at hxK hyK
        exact hnoP4P2 a b c d x y ha hb hc hd (mem_sdiff.mp hx).1 (mem_sdiff.mp hy).1
          (by simp [hab, hac, had, hbc, hbd, hcd]) (by simp [hBab, hBbc, hBcd]) hBxy.ne hBxy
          (fun z hz => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
            rcases hz with rfl | rfl | rfl | rfl
            · exact ⟨Ne.symm hxK.1, Ne.symm hyK.1⟩
            · exact ⟨Ne.symm hxK.2.1, Ne.symm hyK.2.1⟩
            · exact ⟨Ne.symm hxK.2.2.1, Ne.symm hyK.2.2.1⟩
            · exact ⟨Ne.symm hxK.2.2.2, Ne.symm hyK.2.2.2⟩)
      omega
    have hR_degK_le1 : ∀ x ∈ H \ K, degIn B K x ≤ 1 := by
      intro x hx
      have hxH := (mem_sdiff.mp hx).1; have hxK := (mem_sdiff.mp hx).2
      simp only [K, mem_insert, mem_singleton, not_or] at hxK
      have hna : ¬ B.Adj x a := fun h => hnoP5 x a b c d hxH ha hb hc hd
        (by simp [hxK.1, hxK.2.1, hxK.2.2.1, hxK.2.2.2, hab, hac, had, hbc, hbd, hcd])
        (by simp [h, hBab, hBbc, hBcd])
      have hnd : ¬ B.Adj x d := fun h => hnoP5 a b c d x ha hb hc hd hxH
        (by simp [Ne.symm hxK.1, Ne.symm hxK.2.1, Ne.symm hxK.2.2.1, Ne.symm hxK.2.2.2, hab, hac, had, hbc, hbd, hcd])
        (by simp [hBab, hBbc, hBcd, h.symm])
      have hnbc : ¬ (B.Adj x b ∧ B.Adj x c) := fun ⟨h1, h2⟩ => hnoP5 a b x c d ha hb hxH hc hd
        (by simp [Ne.symm hxK.1, Ne.symm hxK.2.1, hxK.2.2.1, hxK.2.2.2, hab, hac, had, hbc, hbd, hcd])
        (by simp [hBab, h1.symm, h2, hBcd])
      have hsub : K.filter (B.Adj x) ⊆ (if B.Adj x b then {b} else {c}) := by
        intro y hy; have hyK := (mem_filter.mp hy).1; have hxy := (mem_filter.mp hy).2
        simp only [K, mem_insert, mem_singleton] at hyK
        rcases hyK with h | h | h | h
        · rw [h] at hxy; exact (hna hxy).elim
        · rw [h] at hxy ⊢; rw [ite_eq_left hxy]; exact mem_singleton_self _
        · rw [h] at hxy ⊢; rw [ite_eq_right (fun h' => hnbc ⟨h', hxy⟩)]; exact mem_singleton_self _
        · rw [h] at hxy; exact (hnd hxy).elim
      exact (card_le_card hsub).trans (by split_ifs <;> simp)
    have hcross_le : crossEdges B K (H \ K) ≤ (H \ K).card := by
      rw [crossEdges_comm, crossEdges_eq_sum_degIn]
      calc ∑ x ∈ H \ K, degIn B K x ≤ ∑ _x ∈ H \ K, 1 := sum_le_sum hR_degK_le1
        _ = (H \ K).card := by simp
    have hsplit := edgeCountIn_union_disjoint B (A := K) (B := H \ K) disjoint_sdiff_self_right
    rw [union_sdiff_of_subset hKsub, hR_no_edge] at hsplit
    have hsd := card_sdiff_add_card_eq_card hKsub
    by_cases hc0 : crossEdges B K (H \ K) = 0
    · have hKe := edgeCountIn_le_choose_two B K; rw [hKcard] at hKe; omega
    · -- Some `x0 ∈ H \ K` touches `b` or `c`, forbidding `>= 2` unordered pairs inside `K`, so `e(K) <= 4`!
      have hex_x0 : ∃ x0 ∈ H \ K, B.Adj x0 b ∨ B.Adj x0 c := by
        by_contra hall; push Not at hall
        apply hc0; rw [crossEdges_comm, crossEdges_eq_sum_degIn]
        refine sum_eq_zero fun x hx => ?_
        have hxH := (mem_sdiff.mp hx).1; have hxK := (mem_sdiff.mp hx).2
        simp only [K, mem_insert, mem_singleton, not_or] at hxK
        unfold degIn; rw [card_eq_zero, filter_eq_empty_iff]
        intro y hy hxy; simp only [K, mem_insert, mem_singleton] at hy
        rcases hy with h | h | h | h
        · rw [h] at hxy; exact hnoP5 x a b c d hxH ha hb hc hd (by simp [hxK.1, hxK.2.1, hxK.2.2.1, hxK.2.2.2, hab, hac, had, hbc, hbd, hcd]) (by simp [hxy, hBab, hBbc, hBcd])
        · rw [h] at hxy; exact (hall x hx).1 hxy
        · rw [h] at hxy; exact (hall x hx).2 hxy
        · rw [h] at hxy; exact hnoP5 a b c d x ha hb hc hd hxH (by simp [Ne.symm hxK.1, Ne.symm hxK.2.1, Ne.symm hxK.2.2.1, Ne.symm hxK.2.2.2, hab, hac, had, hbc, hbd, hcd]) (by simp [hBab, hBbc, hBcd, hxy.symm])
      obtain ⟨x0, hx0, hx0bc⟩ := hex_x0
      have hx0H := (mem_sdiff.mp hx0).1; have hx0K := (mem_sdiff.mp hx0).2
      simp only [K, mem_insert, mem_singleton, not_or] at hx0K
      have hKe4 : edgeCountIn B K ≤ 4 := by
        have hmul := two_mul_edgeCountIn B K
        -- `orderedEdgesIn B K` is a subset of `K.offDiag` (`12` pairs) missing 4 ordered pairs (`2` undirected edges)!
        have hmiss4 : ∃ p1 p2 p3 p4 : V × V, p1 ∈ K.offDiag ∧ p2 ∈ K.offDiag ∧ p3 ∈ K.offDiag ∧ p4 ∈ K.offDiag ∧
            ({p1, p2, p3, p4} : Finset (V × V)).card = 4 ∧
            ¬ B.Adj p1.1 p1.2 ∧ ¬ B.Adj p2.1 p2.2 ∧ ¬ B.Adj p3.1 p3.2 ∧ ¬ B.Adj p4.1 p4.2 := by
          rcases hx0bc with hxb | hxc
          · have hnac : ¬ B.Adj a c := fun h => hnoP5 x0 b a c d hx0H hb ha hc hd
              (by simp [hx0K.1, hx0K.2.1, hx0K.2.2.1, hx0K.2.2.2, hab.symm, hac, had, hbc, hbd, hcd]) (by simp [hxb, hBab.symm, h, hBcd])
            have hnad : ¬ B.Adj a d := fun h => hnoP5 x0 b c d a hx0H hb hc hd ha
              (by simp [hx0K.1, hx0K.2.1, hx0K.2.2.1, hx0K.2.2.2, hab.symm, hac.symm, had.symm, hbc, hbd, hcd]) (by simp [hxb, hBbc, hBcd, h.symm])
            refine ⟨(a, c), (c, a), (a, d), (d, a),
              mem_offDiag.mpr ⟨mem_insert_self _ _, mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)), hac⟩,
              mem_offDiag.mpr ⟨mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)), mem_insert_self _ _, hac.symm⟩,
              mem_offDiag.mpr ⟨mem_insert_self _ _, mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))), had⟩,
              mem_offDiag.mpr ⟨mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))), mem_insert_self _ _, had.symm⟩,
              ?_, hnac, fun h => hnac h.symm, hnad, fun h => hnad h.symm⟩
            rw [card_insert_of_notMem (by simp [hac, had, hcd]), card_insert_of_notMem (by simp [hac.symm, hcd]),
                card_pair (by simp [had])]
          · have hnbd : ¬ B.Adj b d := fun h => hnoP5 a b d c x0 ha hb hd hc hx0H
              (by simp [Ne.symm hx0K.1, Ne.symm hx0K.2.1, Ne.symm hx0K.2.2.1, Ne.symm hx0K.2.2.2, hab, hac, had, hbc, hbd, hcd.symm]) (by simp [hBab, h, hBcd.symm, hxc.symm])
            have hnad : ¬ B.Adj a d := fun h => hnoP5 d a b c x0 hd ha hb hc hx0H
              (by simp [Ne.symm hx0K.1, Ne.symm hx0K.2.1, Ne.symm hx0K.2.2.1, Ne.symm hx0K.2.2.2, hab, hac, had.symm, hbc, hbd.symm, hcd.symm]) (by simp [h.symm, hBab, hBbc, hxc.symm])
            refine ⟨(b, d), (d, b), (a, d), (d, a),
              mem_offDiag.mpr ⟨mem_insert_of_mem (mem_insert_self _ _), mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))), hbd⟩,
              mem_offDiag.mpr ⟨mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))), mem_insert_of_mem (mem_insert_self _ _), hbd.symm⟩,
              mem_offDiag.mpr ⟨mem_insert_self _ _, mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))), had⟩,
              mem_offDiag.mpr ⟨mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))), mem_insert_self _ _, had.symm⟩,
              ?_, hnbd, fun h => hnbd h.symm, hnad, fun h => hnad h.symm⟩
            rw [card_insert_of_notMem (by simp [hbd, hab.symm]), card_insert_of_notMem (by simp [had.symm, hab.symm]),
                card_pair (by simp [had])]
        obtain ⟨p1, p2, p3, p4, hp1, hp2, hp3, hp4, h4c, hna1, hna2, hna3, hna4⟩ := hmiss4
        let M4 : Finset (V × V) := {p1, p2, p3, p4}
        have hM4sub : M4 ⊆ K.offDiag := insert_subset hp1 (insert_subset hp2 (insert_subset hp3 (singleton_subset_iff.mpr hp4)))
        have hord_sub : ((K ×ˢ K).filter fun p => B.Adj p.1 p.2) ⊆ K.offDiag \ M4 := by
          intro p hp; obtain ⟨hpK, hadj⟩ := mem_filter.mp hp
          refine mem_sdiff.mpr ⟨mem_offDiag.mpr ⟨(mem_product.mp hpK).1, (mem_product.mp hpK).2, hadj.ne⟩, fun hm => ?_⟩
          simp only [M4, mem_insert, mem_singleton] at hm
          rcases hm with rfl | rfl | rfl | rfl <;> contradiction
        have hle := card_le_card hord_sub
        have hsd4 := card_sdiff_add_card_eq_card hM4sub
        have hoff : K.offDiag.card = 12 := by rw [offDiag_card, hKcard]
        have hM4c : M4.card = 4 := h4c
        change orderedEdgesIn B K ≤ (K.offDiag \ M4).card at hle
        omega
      omega
  · push Not at hexP4
    exact p4_free_edgeCount_le_card H.card H (le_refl _) fun a b c d ha hb hc hd hab hac had hbc hbd hcd h1 h2 h3 =>
      hexP4 a b c d ha hb hc hd hab hac had hbc hbd hcd h1 h2 h3

/-- Helper (Paper lines 929-930): given `z ∉ H ∪ Q` with blue pair `a ≠ b ∈ H` (`7 <= H.card`),
    NO two disjoint edges `{u1, v1}, {u2, v2}` inside `B[H]` other than `{a, b}` can exist! -/
private lemma blue_pair_no_two_disj_edges {B : SimpleGraph V} {Q H : Finset V}
    (hQ : Q.card = 4) (hH : 7 ≤ H.card) (hdisjQH : Disjoint Q H)
    (hQmiss : ∀ q ∈ Q, (H.filter fun h => ¬ B.Adj q h).card ≤ 1)
    (hHdeg : ∀ h ∈ H, 2 ≤ (Q.filter (B.Adj h)).card)
    (hnoB : ¬ (cycleGraph 12 ⊑ B))
    {z a b : V} (hzQ : z ∉ Q) (hzH : z ∉ H)
    (ha : a ∈ H) (hb : b ∈ H) (hab : a ≠ b) (hza : B.Adj z a) (hzb : B.Adj z b)
    {u1 v1 u2 v2 : V} (hu1 : u1 ∈ H) (hv1 : v1 ∈ H) (hu2 : u2 ∈ H) (hv2 : v2 ∈ H)
    (huv1 : u1 ≠ v1) (huv2 : u2 ≠ v2)
    (hdisj12 : Disjoint ({u1, v1} : Finset V) {u2, v2})
    (hB1 : B.Adj u1 v1) (hB2 : B.Adj u2 v2)
    (hne1 : ({u1, v1} : Finset V) ≠ {a, b}) (hne2 : ({u2, v2} : Finset V) ≠ {a, b}) :
    False := by
  have hz_ne_H : ∀ x ∈ H, z ≠ x := fun x hx h => hzH (h ▸ hx)
  have hu1u2 : u1 ≠ u2 := fun h => Finset.disjoint_left.mp hdisj12 (mem_insert_self _ _) (h ▸ mem_insert_self _ _)
  have hu1v2 : u1 ≠ v2 := fun h => Finset.disjoint_left.mp hdisj12 (mem_insert_self _ _) (h ▸ mem_insert_of_mem (mem_singleton_self _))
  have hv1u2 : v1 ≠ u2 := fun h => Finset.disjoint_left.mp hdisj12 (mem_insert_of_mem (mem_singleton_self _)) (h ▸ mem_insert_self _ _)
  have hv1v2 : v1 ≠ v2 := fun h => Finset.disjoint_left.mp hdisj12 (mem_insert_of_mem (mem_singleton_self _)) (h ▸ mem_insert_of_mem (mem_singleton_self _))
  -- Helper: check cardinality of `H.filter (fun h => h ∉ S)` when `S` uses `<= k` vertices of `H`.
  have hrem_lb : ∀ (U : Finset V) (k : ℕ), U.card ≤ k → H.card - k ≤ (H \ U).card := fun U k hk => by
    have h1 := card_sdiff_add_card_inter H U
    have h2 := card_le_card (inter_subset_right (s₁ := H) (s₂ := U)); omega
  -- Case split on whether `a` and `b` lie in `{u1, v1, u2, v2}`!
  -- First, a helper for the "one endpoint meets an edge, other misses all 4" case:
  have hcase_one : ∀ (p q r s y : V), p ∈ H → q ∈ H → r ∈ H → s ∈ H → y ∈ H →
      p ≠ q → r ≠ s → p ≠ r → p ≠ s → q ≠ r → q ≠ s →
      y ≠ p → y ≠ q → y ≠ r → y ≠ s →
      B.Adj z p → B.Adj z y → B.Adj p q → B.Adj r s → False := by
    intro p q r s y hp hq hr hs hy hpq hrs hpr hps hqr hqs hyp hyq hyr hys hzp hzy hBpq hBrs
    apply hnoB
    refine r9_forest_4_2_1_1 hQ hdisjQH hQmiss hHdeg [q, p, z, y] [r, s] rfl rfl
      (by simp [hpq.symm, (hz_ne_H q hq).symm, hyq.symm, (hz_ne_H p hp).symm, hyp.symm, hz_ne_H y hy])
      (by simp [hrs]) (by simp [hBpq.symm, hzp.symm, hzy]) (by simp [hBrs]) hq hy hr hs
      (fun w hw => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl | rfl | rfl; exact Finset.disjoint_right.mp hdisjQH hq; exact Finset.disjoint_right.mp hdisjQH hp; exact hzQ; exact Finset.disjoint_right.mp hdisjQH hy)
      (fun w hw => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl; exact Finset.disjoint_right.mp hdisjQH hr; exact Finset.disjoint_right.mp hdisjQH hs)
      (fun w hw1 hw2 => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw1 hw2
        rcases hw1 with rfl | rfl | rfl | rfl <;> rcases hw2 with h | h
        · exact hqr h
        · exact hqs h
        · exact hpr h
        · exact hps h
        · exact hz_ne_H r hr h
        · exact hz_ne_H s hs h
        · exact hyr h
        · exact hys h) ?_
    have hcard5 : ({q, p, y, r, s} : Finset V).card ≤ 5 := by
      calc _ ≤ ({p, y, r, s} : Finset V).card + 1 := card_insert_le _ _
        _ ≤ ({y, r, s} : Finset V).card + 2 := by have := card_insert_le p ({y, r, s} : Finset V); omega
        _ ≤ ({r, s} : Finset V).card + 3 := by have := card_insert_le y ({r, s} : Finset V); omega
        _ ≤ 5 := by rw [card_pair hrs]
    have hsub : H \ ({q, p, y, r, s} : Finset V) ⊆ H.filter fun h => h ∉ [q, p, z, y] ∧ h ∉ [r, s] := by
      intro h hh; refine mem_filter.mpr ⟨(mem_sdiff.mp hh).1, ?_, ?_⟩
      · intro hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl
        · exact (mem_sdiff.mp hh).2 (by simp)
        · exact (mem_sdiff.mp hh).2 (by simp)
        · exact hzH (mem_sdiff.mp hh).1
        · exact (mem_sdiff.mp hh).2 (by simp)
      · intro hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl <;> exact (mem_sdiff.mp hh).2 (by simp)
    have := hrem_lb ({q, p, y, r, s} : Finset V) 5 hcard5
    have := card_le_card hsub; omega
  -- Helper for the "a hits one edge, b hits the other edge" case (`P_5` via `z`):
  have hcase_both : ∀ (p q r s : V), p ∈ H → q ∈ H → r ∈ H → s ∈ H →
      p ≠ q → r ≠ s → p ≠ r → p ≠ s → q ≠ r → q ≠ s →
      B.Adj z p → B.Adj z r → B.Adj p q → B.Adj r s → False := by
    intro p q r s hp hq hr hs hpq hrs hpr hps hqr hqs hzp hzr hBpq hBrs
    apply hnoB
    refine r9_forest_5_1_1_1 hQ hdisjQH hQmiss hHdeg [q, p, z, r, s] rfl
      (by simp [hpq.symm, (hz_ne_H q hq).symm, hqr, hqs, (hz_ne_H p hp).symm, hpr, hps, hz_ne_H r hr, hz_ne_H s hs, hrs])
      (by simp [hBpq.symm, hzp.symm, hzr, hBrs]) hq hs
      (fun w hw => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl | rfl | rfl | rfl; exact Finset.disjoint_right.mp hdisjQH hq; exact Finset.disjoint_right.mp hdisjQH hp; exact hzQ; exact Finset.disjoint_right.mp hdisjQH hr; exact Finset.disjoint_right.mp hdisjQH hs) ?_
    have hcard4 : ({q, p, r, s} : Finset V).card ≤ 4 := by
      calc _ ≤ ({p, r, s} : Finset V).card + 1 := card_insert_le _ _
        _ ≤ ({r, s} : Finset V).card + 2 := by have := card_insert_le p ({r, s} : Finset V); omega
        _ ≤ 4 := by rw [card_pair hrs]
    have hsub : H \ ({q, p, r, s} : Finset V) ⊆ H.filter fun h => h ∉ [q, p, z, r, s] := by
      intro h hh; refine mem_filter.mpr ⟨(mem_sdiff.mp hh).1, fun hm => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl
      · exact (mem_sdiff.mp hh).2 (by simp)
      · exact (mem_sdiff.mp hh).2 (by simp)
      · exact hzH (mem_sdiff.mp hh).1
      · exact (mem_sdiff.mp hh).2 (by simp)
      · exact (mem_sdiff.mp hh).2 (by simp)
    have := hrem_lb ({q, p, r, s} : Finset V) 4 hcard4
    have := card_le_card hsub; omega
  -- Now dispatch all overlap possibilities of `{a, b}` with `{u1, v1, u2, v2}`!
  by_cases ha1 : a ∈ ({u1, v1} : Finset V)
  · by_cases hb2 : b ∈ ({u2, v2} : Finset V)
    · simp only [mem_insert, mem_singleton] at ha1 hb2
      rcases ha1 with ha1 | ha1 <;> rcases hb2 with hb2 | hb2
      · exact hcase_both u1 v1 u2 v2 hu1 hv1 hu2 hv2 huv1 huv2 hu1u2 hu1v2 hv1u2 hv1v2 (ha1 ▸ hza) (hb2 ▸ hzb) hB1 hB2
      · exact hcase_both u1 v1 v2 u2 hu1 hv1 hv2 hu2 huv1 huv2.symm hu1v2 hu1u2 hv1v2 hv1u2 (ha1 ▸ hza) (hb2 ▸ hzb) hB1 hB2.symm
      · exact hcase_both v1 u1 u2 v2 hv1 hu1 hu2 hv2 huv1.symm huv2 hv1u2 hv1v2 hu1u2 hu1v2 (ha1 ▸ hza) (hb2 ▸ hzb) hB1.symm hB2
      · exact hcase_both v1 u1 v2 u2 hv1 hu1 hv2 hu2 huv1.symm huv2.symm hv1v2 hv1u2 hu1v2 hu1u2 (ha1 ▸ hza) (hb2 ▸ hzb) hB1.symm hB2.symm
    · have hb1 : b ∉ ({u1, v1} : Finset V) := by
        intro hb1'; apply hne1; ext x; simp only [mem_insert, mem_singleton] at ha1 hb1' ⊢
        rcases ha1 with ha1 | ha1 <;> rcases hb1' with hb1' | hb1'
        · exact (hab (ha1.trans hb1'.symm)).elim
        · rw [ha1, hb1']
        · rw [ha1, hb1']; exact or_comm
        · exact (hab (ha1.trans hb1'.symm)).elim
      simp only [mem_insert, mem_singleton, not_or] at hb1 hb2
      simp only [mem_insert, mem_singleton] at ha1
      rcases ha1 with ha1 | ha1
      · exact hcase_one u1 v1 u2 v2 b hu1 hv1 hu2 hv2 hb huv1 huv2 hu1u2 hu1v2 hv1u2 hv1v2 hb1.1 hb1.2 hb2.1 hb2.2 (ha1 ▸ hza) hzb hB1 hB2
      · exact hcase_one v1 u1 u2 v2 b hv1 hu1 hu2 hv2 hb huv1.symm huv2 hv1u2 hv1v2 hu1u2 hu1v2 hb1.2 hb1.1 hb2.1 hb2.2 (ha1 ▸ hza) hzb hB1.symm hB2
  · by_cases ha2 : a ∈ ({u2, v2} : Finset V)
    · by_cases hb1 : b ∈ ({u1, v1} : Finset V)
      · simp only [mem_insert, mem_singleton] at ha2 hb1
        rcases ha2 with ha2 | ha2 <;> rcases hb1 with hb1 | hb1
        · exact hcase_both u2 v2 u1 v1 hu2 hv2 hu1 hv1 huv2 huv1 hu1u2.symm hv1u2.symm hu1v2.symm hv1v2.symm (ha2 ▸ hza) (hb1 ▸ hzb) hB2 hB1
        · exact hcase_both u2 v2 v1 u1 hu2 hv2 hv1 hu1 huv2 huv1.symm hv1u2.symm hu1u2.symm hv1v2.symm hu1v2.symm (ha2 ▸ hza) (hb1 ▸ hzb) hB2 hB1.symm
        · exact hcase_both v2 u2 u1 v1 hv2 hu2 hu1 hv1 huv2.symm huv1 hu1v2.symm hv1v2.symm hu1u2.symm hv1u2.symm (ha2 ▸ hza) (hb1 ▸ hzb) hB2.symm hB1
        · exact hcase_both v2 u2 v1 u1 hv2 hu2 hv1 hu1 huv2.symm huv1.symm hv1v2.symm hu1v2.symm hv1u2.symm hu1u2.symm (ha2 ▸ hza) (hb1 ▸ hzb) hB2.symm hB1.symm
      · have hb2 : b ∉ ({u2, v2} : Finset V) := by
          intro hb2'; apply hne2; ext x; simp only [mem_insert, mem_singleton] at ha2 hb2' ⊢
          rcases ha2 with ha2 | ha2 <;> rcases hb2' with hb2' | hb2'
          · exact (hab (ha2.trans hb2'.symm)).elim
          · rw [ha2, hb2']
          · rw [ha2, hb2']; exact or_comm
          · exact (hab (ha2.trans hb2'.symm)).elim
        simp only [mem_insert, mem_singleton, not_or] at hb1 hb2
        simp only [mem_insert, mem_singleton] at ha2
        rcases ha2 with ha2 | ha2
        · exact hcase_one u2 v2 u1 v1 b hu2 hv2 hu1 hv1 hb huv2 huv1 hu1u2.symm hv1u2.symm hu1v2.symm hv1v2.symm hb2.1 hb2.2 hb1.1 hb1.2 (ha2 ▸ hza) hzb hB2 hB1
        · exact hcase_one v2 u2 u1 v1 b hv2 hu2 hu1 hv1 hb huv2.symm huv1 hu1v2.symm hv1v2.symm hu1u2.symm hv1u2.symm hb2.2 hb2.1 hb1.1 hb1.2 (ha2 ▸ hza) hzb hB2.symm hB1
    · -- `a ∉ {u1, v1, u2, v2}`! Split on `b`!
      simp only [mem_insert, mem_singleton, not_or] at ha1 ha2
      by_cases hb1 : b ∈ ({u1, v1} : Finset V)
      · simp only [mem_insert, mem_singleton] at hb1
        rcases hb1 with hb1 | hb1
        · exact hcase_one u1 v1 u2 v2 a hu1 hv1 hu2 hv2 ha huv1 huv2 hu1u2 hu1v2 hv1u2 hv1v2 ha1.1 ha1.2 ha2.1 ha2.2 (hb1 ▸ hzb) hza hB1 hB2
        · exact hcase_one v1 u1 u2 v2 a hv1 hu1 hu2 hv2 ha huv1.symm huv2 hv1u2 hv1v2 hu1u2 hu1v2 ha1.2 ha1.1 ha2.1 ha2.2 (hb1 ▸ hzb) hza hB1.symm hB2
      · by_cases hb2 : b ∈ ({u2, v2} : Finset V)
        · simp only [mem_insert, mem_singleton] at hb2
          rcases hb2 with hb2 | hb2
          · exact hcase_one u2 v2 u1 v1 a hu2 hv2 hu1 hv1 ha huv2 huv1 hu1u2.symm hv1u2.symm hu1v2.symm hv1v2.symm ha2.1 ha2.2 ha1.1 ha1.2 (hb2 ▸ hzb) hza hB2 hB1
          · exact hcase_one v2 u2 u1 v1 a hv2 hu2 hu1 hv1 ha huv2.symm huv1 hu1v2.symm hv1v2.symm hu1u2.symm hv1u2.symm ha2.2 ha2.1 ha1.1 ha1.2 (hb2 ▸ hzb) hza hB2.symm hB1
        · -- Completely disjoint: `[a, z, b]`, `[u1, v1]`, `[u2, v2]`, `[h1]`!
          simp only [mem_insert, mem_singleton, not_or] at hb1 hb2
          apply hnoB
          refine r9_forest_3_2_2_1 hQ hdisjQH hQmiss hHdeg [a, z, b] [u1, v1] [u2, v2] rfl rfl rfl
            (by simp [(hz_ne_H a ha).symm, hab, hz_ne_H b hb]) (by simp [huv1]) (by simp [huv2])
            (by simp [hza.symm, hzb]) (by simp [hB1]) (by simp [hB2]) ha hb hu1 hv1 hu2 hv2
            (fun w hw => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl | rfl; exact Finset.disjoint_right.mp hdisjQH ha; exact hzQ; exact Finset.disjoint_right.mp hdisjQH hb)
            (fun w hw => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl; exact Finset.disjoint_right.mp hdisjQH hu1; exact Finset.disjoint_right.mp hdisjQH hv1)
            (fun w hw => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl; exact Finset.disjoint_right.mp hdisjQH hu2; exact Finset.disjoint_right.mp hdisjQH hv2)
            (fun w hw1 hw2 => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hw1 hw2; rcases hw1 with rfl | rfl | rfl <;> rcases hw2 with h | h; exact ha1.1 h; exact ha1.2 h; exact hz_ne_H u1 hu1 h; exact hz_ne_H v1 hv1 h; exact hb1.1 h; exact hb1.2 h)
            (fun w hw1 hw2 => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hw1 hw2; rcases hw1 with rfl | rfl | rfl <;> rcases hw2 with h | h; exact ha2.1 h; exact ha2.2 h; exact hz_ne_H u2 hu2 h; exact hz_ne_H v2 hv2 h; exact hb2.1 h; exact hb2.2 h)
            (fun w hw1 hw2 => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hw1 hw2; rcases hw1 with rfl | rfl <;> rcases hw2 with h | h; exact hu1u2 h; exact hu1v2 h; exact hv1u2 h; exact hv1v2 h) ?_
          have hcard6 : ({a, b, u1, v1, u2, v2} : Finset V).card ≤ 6 := by
            calc _ ≤ ({b, u1, v1, u2, v2} : Finset V).card + 1 := card_insert_le _ _
              _ ≤ ({u1, v1, u2, v2} : Finset V).card + 2 := by have := card_insert_le b ({u1, v1, u2, v2} : Finset V); omega
              _ ≤ ({v1, u2, v2} : Finset V).card + 3 := by have := card_insert_le u1 ({v1, u2, v2} : Finset V); omega
              _ ≤ ({u2, v2} : Finset V).card + 4 := by have := card_insert_le v1 ({u2, v2} : Finset V); omega
              _ ≤ 6 := by rw [card_pair huv2]
          have hsub : H \ ({a, b, u1, v1, u2, v2} : Finset V) ⊆ H.filter fun h => h ∉ [a, z, b] ∧ h ∉ [u1, v1] ∧ h ∉ [u2, v2] := by
            intro h hh; refine mem_filter.mpr ⟨(mem_sdiff.mp hh).1, ?_, ?_, ?_⟩
            · intro hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
              rcases hm with rfl | rfl | rfl; exact (mem_sdiff.mp hh).2 (by simp); exact hzH (mem_sdiff.mp hh).1; exact (mem_sdiff.mp hh).2 (by simp)
            · intro hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
              rcases hm with rfl | rfl <;> exact (mem_sdiff.mp hh).2 (by simp)
            · intro hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
              rcases hm with rfl | rfl <;> exact (mem_sdiff.mp hh).2 (by simp)
          have := hrem_lb ({a, b, u1, v1, u2, v2} : Finset V) 6 hcard6
          have := card_le_card hsub; omega

/-- Helper (Paper lines 929-930): given `z ∉ H ∪ Q` with blue pair `a ≠ b ∈ H` (`7 <= H.card`),
    NO `P_3` (`u-w-v`) inside `B[H]` with `w ∉ {a, b}` and `{u, v} ≠ {a, b}` can exist! -/
private lemma blue_pair_no_p3_outside {B : SimpleGraph V} {Q H : Finset V}
    (hQ : Q.card = 4) (hH : 7 ≤ H.card) (hdisjQH : Disjoint Q H)
    (hQmiss : ∀ q ∈ Q, (H.filter fun h => ¬ B.Adj q h).card ≤ 1)
    (hHdeg : ∀ h ∈ H, 2 ≤ (Q.filter (B.Adj h)).card)
    (hnoB : ¬ (cycleGraph 12 ⊑ B))
    {z a b : V} (hzQ : z ∉ Q) (hzH : z ∉ H)
    (ha : a ∈ H) (hb : b ∈ H) (hab : a ≠ b) (hza : B.Adj z a) (hzb : B.Adj z b)
    {u w v : V} (hu : u ∈ H) (hw : w ∈ H) (hv : v ∈ H)
    (huw : u ≠ w) (hwv : w ≠ v) (huv : u ≠ v)
    (hBuw : B.Adj u w) (hBwv : B.Adj w v)
    (hwa : w ≠ a) (hwb : w ≠ b) (huv_ne : ({u, v} : Finset V) ≠ {a, b}) :
    False := by
  have hz_ne_H : ∀ x ∈ H, z ≠ x := fun x hx h => hzH (h ▸ hx)
  have hrem_lb : ∀ (U : Finset V) (k : ℕ), U.card ≤ k → H.card - k ≤ (H \ U).card := fun U k hk => by
    have h1 := card_sdiff_add_card_inter H U
    have h2 := card_le_card (inter_subset_right (s₁ := H) (s₂ := U)); omega
  have hcase_touch : ∀ (y p q : V), y ∈ H → p ∈ H → q ∈ H →
      y ≠ p → y ≠ w → y ≠ q → p ≠ w → q ≠ w → p ≠ q →
      B.Adj z p → B.Adj z y → B.Adj p w → B.Adj w q → False := by
    intro y p q hy hp hq hyp hyw hyq hpw hqw hpq hzp hzy hBpw hBwq
    apply hnoB
    refine r9_forest_5_1_1_1 hQ hdisjQH hQmiss hHdeg [y, z, p, w, q] rfl
      (by simp [(hz_ne_H y hy).symm, hyp, hyw, hyq, hz_ne_H p hp, hz_ne_H w hw, hz_ne_H q hq, hpw, hpq, hqw.symm])
      (by simp [hzy.symm, hzp, hBpw, hBwq]) hy hq
      (fun t ht => by simp only [List.mem_cons, List.not_mem_nil, or_false] at ht; rcases ht with rfl | rfl | rfl | rfl | rfl; exact Finset.disjoint_right.mp hdisjQH hy; exact hzQ; exact Finset.disjoint_right.mp hdisjQH hp; exact Finset.disjoint_right.mp hdisjQH hw; exact Finset.disjoint_right.mp hdisjQH hq) ?_
    have hcard4 : ({y, p, w, q} : Finset V).card ≤ 4 := by
      calc _ ≤ ({p, w, q} : Finset V).card + 1 := card_insert_le _ _
        _ ≤ ({w, q} : Finset V).card + 2 := by have := card_insert_le p ({w, q} : Finset V); omega
        _ ≤ 4 := by rw [card_pair hqw.symm]
    have hsub : H \ ({y, p, w, q} : Finset V) ⊆ H.filter fun h => h ∉ [y, z, p, w, q] := by
      intro h hh; refine mem_filter.mpr ⟨(mem_sdiff.mp hh).1, fun hm => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl
      · exact (mem_sdiff.mp hh).2 (by simp)
      · exact hzH (mem_sdiff.mp hh).1
      · exact (mem_sdiff.mp hh).2 (by simp)
      · exact (mem_sdiff.mp hh).2 (by simp)
      · exact (mem_sdiff.mp hh).2 (by simp)
    have := hrem_lb ({y, p, w, q} : Finset V) 4 hcard4
    have := card_le_card hsub; omega
  by_cases ha_in : a ∈ ({u, v} : Finset V)
  · have hb_out : b ∉ ({u, v} : Finset V) := by
      intro hb'; apply huv_ne; ext x; simp only [mem_insert, mem_singleton] at ha_in hb' ⊢
      rcases ha_in with ha_in | ha_in <;> rcases hb' with hb' | hb'
      · exact (hab (ha_in.trans hb'.symm)).elim
      · rw [ha_in, hb']
      · rw [ha_in, hb']; exact or_comm
      · exact (hab (ha_in.trans hb'.symm)).elim
    simp only [mem_insert, mem_singleton, not_or] at hb_out
    simp only [mem_insert, mem_singleton] at ha_in
    rcases ha_in with ha_in | ha_in
    · exact hcase_touch b u v hb hu hv hb_out.1 hwb.symm hb_out.2 huw hwv.symm huv (ha_in ▸ hza) hzb hBuw hBwv
    · exact hcase_touch b v u hb hv hu hb_out.2 hwb.symm hb_out.1 hwv.symm huw huv.symm (ha_in ▸ hza) hzb hBwv.symm hBuw.symm
  · simp only [mem_insert, mem_singleton, not_or] at ha_in
    by_cases hb_in : b ∈ ({u, v} : Finset V)
    · simp only [mem_insert, mem_singleton] at hb_in
      rcases hb_in with hb_in | hb_in
      · exact hcase_touch a u v ha hu hv ha_in.1 hwa.symm ha_in.2 huw hwv.symm huv (hb_in ▸ hzb) hza hBuw hBwv
      · exact hcase_touch a v u ha hv hu ha_in.2 hwa.symm ha_in.1 hwv.symm huw huv.symm (hb_in ▸ hzb) hza hBwv.symm hBuw.symm
    · simp only [mem_insert, mem_singleton, not_or] at hb_in
      apply hnoB
      refine r9_forest_3_3_1_1 hQ hdisjQH hQmiss hHdeg [a, z, b] [u, w, v] rfl rfl
        (by simp [(hz_ne_H a ha).symm, hab, hz_ne_H b hb]) (by simp [huw, huv, hwv])
        (by simp [hza.symm, hzb]) (by simp [hBuw, hBwv]) ha hb hu hv
        (fun t ht => by simp only [List.mem_cons, List.not_mem_nil, or_false] at ht; rcases ht with rfl | rfl | rfl; exact Finset.disjoint_right.mp hdisjQH ha; exact hzQ; exact Finset.disjoint_right.mp hdisjQH hb)
        (fun t ht => by simp only [List.mem_cons, List.not_mem_nil, or_false] at ht; rcases ht with rfl | rfl | rfl; exact Finset.disjoint_right.mp hdisjQH hu; exact Finset.disjoint_right.mp hdisjQH hw; exact Finset.disjoint_right.mp hdisjQH hv)
        (fun t ht1 ht2 => by simp only [List.mem_cons, List.not_mem_nil, or_false] at ht1 ht2; rcases ht1 with rfl | rfl | rfl <;> rcases ht2 with h | h | h; exact ha_in.1 h; exact hwa.symm h; exact ha_in.2 h; exact hz_ne_H u hu h; exact hz_ne_H w hw h; exact hz_ne_H v hv h; exact hb_in.1 h; exact hwb.symm h; exact hb_in.2 h) ?_
      have hcard5 : ({a, b, u, w, v} : Finset V).card ≤ 5 := by
        calc _ ≤ ({b, u, w, v} : Finset V).card + 1 := card_insert_le _ _
          _ ≤ ({u, w, v} : Finset V).card + 2 := by have := card_insert_le b ({u, w, v} : Finset V); omega
          _ ≤ ({w, v} : Finset V).card + 3 := by have := card_insert_le u ({w, v} : Finset V); omega
          _ ≤ 5 := by rw [card_pair hwv]
      have hsub : H \ ({a, b, u, w, v} : Finset V) ⊆ H.filter fun h => h ∉ [a, z, b] ∧ h ∉ [u, w, v] := by
        intro h hh; refine mem_filter.mpr ⟨(mem_sdiff.mp hh).1, ?_, ?_⟩
        · intro hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl | rfl; exact (mem_sdiff.mp hh).2 (by simp); exact hzH (mem_sdiff.mp hh).1; exact (mem_sdiff.mp hh).2 (by simp)
        · intro hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl | rfl <;> exact (mem_sdiff.mp hh).2 (by simp)
      have := hrem_lb ({a, b, u, w, v} : Finset V) 5 hcard5
      have := card_le_card hsub; omega

/-- **Blue Internal Structure at `deg_B(z, H) >= 2` (Paper line 929):**
    If `z ∉ H ∪ Q` has `>= 2` blue neighbours in `H` (`7 <= H.card`), then there exists `c ∈ H`
    with `edgeCountIn B (H.erase c) ≤ 1`, AND `edgeCountIn B H ≤ H.card`! -/
theorem blue_deg2_star_or_tri {B : SimpleGraph V} {Q H : Finset V}
    (hQ : Q.card = 4) (hH : 7 ≤ H.card) (hdisjQH : Disjoint Q H)
    (hQmiss : ∀ q ∈ Q, (H.filter fun h => ¬ B.Adj q h).card ≤ 1)
    (hHdeg : ∀ h ∈ H, 2 ≤ (Q.filter (B.Adj h)).card)
    (hnoB : ¬ (cycleGraph 12 ⊑ B))
    {z : V} (hzQ : z ∉ Q) (hzH : z ∉ H)
    (hdz : 2 ≤ (H.filter (B.Adj z)).card) :
    (∃ c ∈ H, edgeCountIn B (H.erase c) ≤ 1) ∧ edgeCountIn B H ≤ H.card := by
  obtain ⟨a, haF, b, hbF, hab⟩ := one_lt_card.mp (by omega : 1 < (H.filter (B.Adj z)).card)
  have ha : a ∈ H := (mem_filter.mp haF).1; have hza : B.Adj z a := (mem_filter.mp haF).2
  have hb : b ∈ H := (mem_filter.mp hbF).1; have hzb : B.Adj z b := (mem_filter.mp hbF).2
  let H0 : Finset V := (H.erase a).erase b
  have hmem0 : ∀ x ∈ H0, x ∈ H ∧ x ≠ b ∧ x ≠ a := fun x hx =>
    ⟨erase_subset _ _ (erase_subset _ _ hx), (mem_erase.mp hx).1, (mem_erase.mp (erase_subset _ _ hx)).1⟩
  have hne_pair_of_out : ∀ x y : V, x ∉ ({a, b} : Finset V) → ({x, y} : Finset V) ≠ {a, b} := by
    intro x y hx hEq; exact hx (hEq ▸ mem_insert_self _ _)
  by_cases hex0 : ∃ x ∈ H0, ∃ y ∈ H0, B.Adj x y
  · obtain ⟨x, hx0, y, hy0, hBxy⟩ := hex0
    have hx := hmem0 x hx0; have hy := hmem0 y hy0
    have hxy_ne_ab : ({x, y} : Finset V) ≠ {a, b} := hne_pair_of_out x y (by simp [hx.2.1, hx.2.2])
    -- EVERY edge in `H.erase a` must be `{x, y}`!
    have he_erase_a : edgeCountIn B (H.erase a) ≤ 1 := by
      have hmul := two_mul_edgeCountIn B (H.erase a)
      have hsub : ((H.erase a ×ˢ H.erase a).filter fun p => B.Adj p.1 p.2) ⊆ {(x, y), (y, x)} := by
        intro p hp; obtain ⟨hpP, hBp⟩ := mem_filter.mp hp
        obtain ⟨hp1, hp2⟩ := mem_product.mp hpP
        have hp1H := erase_subset _ _ hp1; have hp1a := (mem_erase.mp hp1).1
        have hp2H := erase_subset _ _ hp2; have hp2a := (mem_erase.mp hp2).1
        have hp_ne_ab : ({p.1, p.2} : Finset V) ≠ {a, b} := fun hEq => by
          have ha_in : a ∈ ({p.1, p.2} : Finset V) := hEq.symm ▸ mem_insert_self _ _
          simp only [mem_insert, mem_singleton] at ha_in
          rcases ha_in with h | h; exact hp1a h.symm; exact hp2a h.symm
        by_cases h1x : p.1 = x
        · by_cases h2y : p.2 = y
          · exact mem_insert.mpr (Or.inl (Prod.ext h1x h2y))
          · exfalso; subst h1x
            exact blue_pair_no_p3_outside hQ hH hdisjQH hQmiss hHdeg hnoB hzQ hzH ha hb hab hza hzb
              hy.1 hx.1 hp2H hBxy.ne.symm hBp.ne (Ne.symm h2y) hBxy.symm hBp hx.2.2 hx.2.1
              (hne_pair_of_out y p.2 (by simp [hy.2.1, hy.2.2]))
        · by_cases h1y : p.1 = y
          · by_cases h2x : p.2 = x
            · exact mem_insert.mpr (Or.inr (mem_singleton.mpr (Prod.ext h1y h2x)))
            · exfalso; subst h1y
              exact blue_pair_no_p3_outside hQ hH hdisjQH hQmiss hHdeg hnoB hzQ hzH ha hb hab hza hzb
                hx.1 hy.1 hp2H hBxy.ne hBp.ne (Ne.symm h2x) hBxy hBp hy.2.2 hy.2.1
                (hne_pair_of_out x p.2 (by simp [hx.2.1, hx.2.2]))
          · by_cases h2x : p.2 = x
            · exfalso; subst h2x
              exact blue_pair_no_p3_outside hQ hH hdisjQH hQmiss hHdeg hnoB hzQ hzH ha hb hab hza hzb
                hy.1 hx.1 hp1H hBxy.ne.symm hBp.ne.symm (Ne.symm h1y) hBxy.symm hBp.symm hx.2.2 hx.2.1
                (hne_pair_of_out y p.1 (by simp [hy.2.1, hy.2.2]))
            · by_cases h2y : p.2 = y
              · exfalso; subst h2y
                exact blue_pair_no_p3_outside hQ hH hdisjQH hQmiss hHdeg hnoB hzQ hzH ha hb hab hza hzb
                  hx.1 hy.1 hp1H hBxy.ne hBp.ne.symm (Ne.symm h1x) hBxy hBp.symm hy.2.2 hy.2.1
                  (hne_pair_of_out x p.1 (by simp [hx.2.1, hx.2.2]))
              · exfalso
                exact blue_pair_no_two_disj_edges hQ hH hdisjQH hQmiss hHdeg hnoB hzQ hzH ha hb hab hza hzb
                  hx.1 hy.1 hp1H hp2H hBxy.ne hBp.ne
                  (Finset.disjoint_left.mpr fun w hw1 hw2 => by
                    simp only [mem_insert, mem_singleton] at hw1 hw2
                    rcases hw1 with rfl | rfl <;> rcases hw2 with h | h; exact h1x h.symm; exact h2x h.symm; exact h1y h.symm; exact h2y h.symm)
                  hBxy hBp hxy_ne_ab hp_ne_ab
      have hle := card_le_card hsub; have hle2 : ({(x, y), (y, x)} : Finset (V × V)).card ≤ 2 := card_le_two
      change orderedEdgesIn B (H.erase a) ≤ _ at hle; omega
    have hsplit := edgeCountIn_erase B ha
    have hda := degIn_le_card_sub_one B H ha
    exact ⟨⟨a, ha, he_erase_a⟩, by omega⟩
  · push Not at hex0
    have hH0_e : edgeCountIn B H0 = 0 := by
      have hmul := two_mul_edgeCountIn_eq_sum_degIn B H0
      have h0 : ∑ x ∈ H0, degIn B H0 x = 0 := sum_eq_zero fun x hx => by
        unfold degIn; rw [card_eq_zero, filter_eq_empty_iff]; intro y hy hB; exact hex0 x hx y hy hB
      omega
    by_cases ha1 : edgeCountIn B (H.erase a) ≤ 1
    · have hsplit := edgeCountIn_erase B ha; have hda := degIn_le_card_sub_one B H ha
      exact ⟨⟨a, ha, ha1⟩, by omega⟩
    · -- `2 <= edgeCountIn B (H.erase a) = edgeCountIn B H0 + degIn B (H.erase a) b = degIn B H0 b`!
      have hb_in : b ∈ H.erase a := mem_erase.mpr ⟨hab.symm, hb⟩
      have hsplit_a := edgeCountIn_erase B (S := H.erase a) hb_in
      change edgeCountIn B (H.erase a) = edgeCountIn B H0 + degIn B (H.erase a) b at hsplit_a
      have hb_deg2 : 2 ≤ (H0.filter (B.Adj b)).card := by
        rw [← degIn_erase_self] at hsplit_a; change _ = _ + (H0.filter (B.Adj b)).card at hsplit_a; omega
      obtain ⟨x1, hx1F, x2, hx2F, hx12⟩ := one_lt_card.mp (by omega : 1 < (H0.filter (B.Adj b)).card)
      have hx1 := hmem0 x1 (mem_filter.mp hx1F).1; have hbx1 := (mem_filter.mp hx1F).2
      have hx2 := hmem0 x2 (mem_filter.mp hx2F).1; have hbx2 := (mem_filter.mp hx2F).2
      -- `a` has NO blue neighbour in `H0`!
      have ha_deg0 : degIn B H0 a = 0 := by
        unfold degIn; rw [card_eq_zero, filter_eq_empty_iff]
        intro y hy0 hBay
        have hy := hmem0 y hy0
        by_cases hyx1 : y = x1
        · subst hyx1
          exact blue_pair_no_two_disj_edges hQ hH hdisjQH hQmiss hHdeg hnoB hzQ hzH ha hb hab hza hzb
            ha hy.1 hb hx2.1 hy.2.2.symm hx2.2.1.symm
            (Finset.disjoint_left.mpr fun w hw1 hw2 => by
              simp only [mem_insert, mem_singleton] at hw1 hw2
              rcases hw1 with rfl | rfl <;> rcases hw2 with h | h
              · exact hab h
              · exact hx2.2.2 h.symm
              · exact hy.2.1 h
              · exact hx12 h)
            hBay hbx2 (hne_pair_of_out y a (by simp [hy.2.1, hy.2.2]) ∘ (pair_comm _ _).trans)
            (hne_pair_of_out x2 b (by simp [hx2.2.1, hx2.2.2]) ∘ (pair_comm _ _).trans)
        · exact blue_pair_no_two_disj_edges hQ hH hdisjQH hQmiss hHdeg hnoB hzQ hzH ha hb hab hza hzb
            ha hy.1 hb hx1.1 hy.2.2.symm hx1.2.1.symm
            (Finset.disjoint_left.mpr fun w hw1 hw2 => by
              simp only [mem_insert, mem_singleton] at hw1 hw2
              rcases hw1 with rfl | rfl <;> rcases hw2 with h | h
              · exact hab h
              · exact hx1.2.2 h.symm
              · exact hy.2.1 h
              · exact hyx1 h)
            hBay hbx1 (hne_pair_of_out y a (by simp [hy.2.1, hy.2.2]) ∘ (pair_comm _ _).trans)
            (hne_pair_of_out x1 b (by simp [hx1.2.1, hx1.2.2]) ∘ (pair_comm _ _).trans)
      have ha_in : a ∈ H.erase b := mem_erase.mpr ⟨hab, ha⟩
      have hsplit_b := edgeCountIn_erase B (S := H.erase b) ha_in
      have hH0eq : (H.erase b).erase a = H0 := erase_right_comm
      rw [hH0eq, hH0_e, ← degIn_erase_self, hH0eq, ha_deg0] at hsplit_b
      have hsplit := edgeCountIn_erase B hb; have hdb := degIn_le_card_sub_one B H hb
      exact ⟨⟨b, hb, by omega⟩, by omega⟩

/-- **Blue Internal Edge Bounds at `deg_B(z, H) >= 3` and `>= 4` (Paper line 930):**
    If `z ∉ H ∪ Q` has `d = deg_B(z, H)` (`7 <= H.card`), then:
    - `3 ≤ d → edgeCountIn B H ≤ 3`;
    - `4 ≤ d → edgeCountIn B H ≤ 1`. -/
theorem blue_deg3_and_4_internal {B : SimpleGraph V} {Q H : Finset V}
    (hQ : Q.card = 4) (hH : 7 ≤ H.card) (hdisjQH : Disjoint Q H)
    (hQmiss : ∀ q ∈ Q, (H.filter fun h => ¬ B.Adj q h).card ≤ 1)
    (hHdeg : ∀ h ∈ H, 2 ≤ (Q.filter (B.Adj h)).card)
    (hnoB : ¬ (cycleGraph 12 ⊑ B))
    {z : V} (hzQ : z ∉ Q) (hzH : z ∉ H) :
    (3 ≤ (H.filter (B.Adj z)).card → edgeCountIn B H ≤ 3) ∧
    (4 ≤ (H.filter (B.Adj z)).card → edgeCountIn B H ≤ 1) := by
  let N : Finset V := H.filter (B.Adj z)
  -- Key step: if `3 ≤ N.card`, then NO two disjoint edges exist in `B[H]`, AND every `P_3` (`u-w-v`)
  -- satisfies `w ∈ N` AND `∀ a ∈ N.erase w, ∀ b ∈ N.erase w, a ≠ b → {u, v} = {a, b}`!
  have hno_disj : 3 ≤ N.card → ∀ u1 v1 u2 v2 : V, u1 ∈ H → v1 ∈ H → u2 ∈ H → v2 ∈ H →
      u1 ≠ v1 → u2 ≠ v2 → Disjoint ({u1, v1} : Finset V) {u2, v2} → B.Adj u1 v1 → B.Adj u2 v2 → False := by
    intro hN3 u1 v1 u2 v2 hu1 hv1 hu2 hv2 huv1 huv2 hdisj12 hB1 hB2
    obtain ⟨S3, hS3_sub, hS3_card⟩ := exists_subset_card_eq hN3
    let e3 : Fin 3 ≃ S3 := (S3.equivFinOfCardEq hS3_card).symm
    let p0 := (e3 0).1; let p1 := (e3 1).1; let p2 := (e3 2).1
    have hp01 : p0 ≠ p1 := fun h => (by decide : (0 : Fin 3) ≠ 1) (e3.injective (Subtype.ext h))
    have hp02 : p0 ≠ p2 := fun h => (by decide : (0 : Fin 3) ≠ 2) (e3.injective (Subtype.ext h))
    have hp12 : p1 ≠ p2 := fun h => (by decide : (1 : Fin 3) ≠ 2) (e3.injective (Subtype.ext h))
    have hp_mem : ∀ j : Fin 3, (e3 j).1 ∈ H ∧ B.Adj z (e3 j).1 := fun j => mem_filter.mp (hS3_sub (e3 j).2)
    -- Among the 3 distinct pairs `{p0, p1}, {p0, p2}, {p1, p2}`, at least one avoids BOTH `{u1, v1}` and `{u2, v2}`!
    have hex_pair : ∃ a b : V, a ∈ H ∧ b ∈ H ∧ a ≠ b ∧ B.Adj z a ∧ B.Adj z b ∧
        ({u1, v1} : Finset V) ≠ {a, b} ∧ ({u2, v2} : Finset V) ≠ {a, b} := by
      by_cases c01 : ({u1, v1} : Finset V) ≠ {p0, p1} ∧ ({u2, v2} : Finset V) ≠ {p0, p1}
      · exact ⟨p0, p1, (hp_mem 0).1, (hp_mem 1).1, hp01, (hp_mem 0).2, (hp_mem 1).2, c01.1, c01.2⟩
      · by_cases c02 : ({u1, v1} : Finset V) ≠ {p0, p2} ∧ ({u2, v2} : Finset V) ≠ {p0, p2}
        · exact ⟨p0, p2, (hp_mem 0).1, (hp_mem 2).1, hp02, (hp_mem 0).2, (hp_mem 2).2, c02.1, c02.2⟩
        · by_cases c12 : ({u1, v1} : Finset V) ≠ {p1, p2} ∧ ({u2, v2} : Finset V) ≠ {p1, p2}
          · exact ⟨p1, p2, (hp_mem 1).1, (hp_mem 2).1, hp12, (hp_mem 1).2, (hp_mem 2).2, c12.1, c12.2⟩
          · exfalso
            have hne_pairs : ({p0, p1} : Finset V) ≠ {p0, p2} ∧ ({p0, p1} : Finset V) ≠ {p1, p2} ∧ ({p0, p2} : Finset V) ≠ {p1, p2} := by
              refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
              · have : p1 ∈ ({p0, p2} : Finset V) := h ▸ mem_insert_of_mem (mem_singleton_self _)
                simp only [mem_insert, mem_singleton] at this; rcases this with h' | h'; exact hp01 h'.symm; exact hp12 h'
              · have : p0 ∈ ({p1, p2} : Finset V) := h ▸ mem_insert_self _ _
                simp only [mem_insert, mem_singleton] at this; rcases this with h' | h'; exact hp01 h'; exact hp02 h'
              · have : p0 ∈ ({p1, p2} : Finset V) := h ▸ mem_insert_self _ _
                simp only [mem_insert, mem_singleton] at this; rcases this with h' | h'; exact hp01 h'; exact hp02 h'
            have h01' : ({u1, v1} : Finset V) = {p0, p1} ∨ ({u2, v2} : Finset V) = {p0, p1} := by by_contra h; push Not at h; exact c01 h
            have h02' : ({u1, v1} : Finset V) = {p0, p2} ∨ ({u2, v2} : Finset V) = {p0, p2} := by by_contra h; push Not at h; exact c02 h
            have h12' : ({u1, v1} : Finset V) = {p1, p2} ∨ ({u2, v2} : Finset V) = {p1, p2} := by by_contra h; push Not at h; exact c12 h
            rcases h01' with h1 | h1 <;> rcases h02' with h2 | h2 <;> rcases h12' with h3 | h3
            · exact hne_pairs.1 (h1.symm.trans h2)
            · exact hne_pairs.1 (h1.symm.trans h2)
            · exact hne_pairs.2.1 (h1.symm.trans h3)
            · exact hne_pairs.2.2 (h2.symm.trans h3)
            · exact hne_pairs.2.2 (h2.symm.trans h3)
            · exact hne_pairs.2.1 (h1.symm.trans h3)
            · exact hne_pairs.1 (h1.symm.trans h2)
            · exact hne_pairs.1 (h1.symm.trans h2)
    obtain ⟨a, b, ha, hb, hab, hza, hzb, hne1, hne2⟩ := hex_pair
    exact blue_pair_no_two_disj_edges hQ hH hdisjQH hQmiss hHdeg hnoB hzQ hzH ha hb hab hza hzb
      hu1 hv1 hu2 hv2 huv1 huv2 hdisj12 hB1 hB2 hne1 hne2
  have hp3_lock : 3 ≤ N.card → ∀ u w v : V, u ∈ H → w ∈ H → v ∈ H →
      u ≠ w → w ≠ v → u ≠ v → B.Adj u w → B.Adj w v →
      w ∈ N ∧ ∀ a ∈ N.erase w, ∀ b ∈ N.erase w, a ≠ b → ({u, v} : Finset V) = {a, b} := by
    intro hN3 u w v hu hw hv huw hwv huv hBuw hBwv
    have hpair_lock : ∀ a ∈ N.erase w, ∀ b ∈ N.erase w, a ≠ b → ({u, v} : Finset V) = {a, b} := by
      intro a haN b hbN hab; by_contra hne
      have ha' := mem_filter.mp (erase_subset _ _ haN); have hb' := mem_filter.mp (erase_subset _ _ hbN)
      exact blue_pair_no_p3_outside hQ hH hdisjQH hQmiss hHdeg hnoB hzQ hzH ha'.1 hb'.1 hab ha'.2 hb'.2
        hu hw hv huw hwv huv hBuw hBwv (mem_erase.mp haN).1.symm (mem_erase.mp hbN).1.symm hne
    have hwN : w ∈ N := by
      by_contra hwnot
      have hcard3 : 3 ≤ (N.erase w).card := by rw [erase_eq_of_notMem hwnot]; exact hN3
      obtain ⟨S3, hS3_sub, hS3_card⟩ := exists_subset_card_eq hcard3
      let e3 : Fin 3 ≃ S3 := (S3.equivFinOfCardEq hS3_card).symm
      have h01 := hpair_lock (e3 0).1 (hS3_sub (e3 0).2) (e3 1).1 (hS3_sub (e3 1).2)
        (fun h => (by decide : (0 : Fin 3) ≠ 1) (e3.injective (Subtype.ext h)))
      have h02 := hpair_lock (e3 0).1 (hS3_sub (e3 0).2) (e3 2).1 (hS3_sub (e3 2).2)
        (fun h => (by decide : (0 : Fin 3) ≠ 2) (e3.injective (Subtype.ext h)))
      have h1in : (e3 1).1 ∈ ({(e3 0).1, (e3 2).1} : Finset V) := (h01.symm.trans h02) ▸ mem_insert_of_mem (mem_singleton_self _)
      simp only [mem_insert, mem_singleton] at h1in
      rcases h1in with h | h
      · exact (by decide : (1 : Fin 3) ≠ 0) (e3.injective (Subtype.ext h))
      · exact (by decide : (1 : Fin 3) ≠ 2) (e3.injective (Subtype.ext h))
    exact ⟨hwN, hpair_lock⟩
  -- Helper: if `2 <= edgeCountIn B H`, every edge `(x, y)` lies in some `P_3` (when no two disjoint edges exist)!
  have hedge_in_p3 : 3 ≤ N.card → 2 ≤ edgeCountIn B H → ∀ x ∈ H, ∀ y ∈ H, B.Adj x y →
      ∃ u w v : V, u ∈ H ∧ w ∈ H ∧ v ∈ H ∧ u ≠ w ∧ w ≠ v ∧ u ≠ v ∧ B.Adj u w ∧ B.Adj w v ∧
        x ∈ ({u, w, v} : Finset V) ∧ y ∈ ({u, w, v} : Finset V) := by
    intro hN3 he2 x hx y hy hBxy
    have hmul := two_mul_edgeCountIn B H
    have hge4 : 4 ≤ ((H ×ˢ H).filter fun p => B.Adj p.1 p.2).card := by change 4 ≤ orderedEdgesIn B H; omega
    have hsub2 : ({(x, y), (y, x)} : Finset (V × V)) ⊆ (H ×ˢ H).filter fun p => B.Adj p.1 p.2 := by
      intro p hp; simp only [mem_insert, mem_singleton] at hp; rcases hp with rfl | rfl
      · exact mem_filter.mpr ⟨mem_product.mpr ⟨hx, hy⟩, hBxy⟩
      · exact mem_filter.mpr ⟨mem_product.mpr ⟨hy, hx⟩, hBxy.symm⟩
    have hdiff_pos : 0 < (((H ×ˢ H).filter fun p => B.Adj p.1 p.2) \ {(x, y), (y, x)}).card := by
      have hsd := card_sdiff_add_card_eq_card hsub2
      have hle2 : ({(x, y), (y, x)} : Finset (V × V)).card ≤ 2 := card_le_two; omega
    obtain ⟨⟨a, b⟩, habM⟩ := card_pos.mp hdiff_pos
    have habP := mem_filter.mp (mem_sdiff.mp habM).1
    have haH := (mem_product.mp habP.1).1; have hbH := (mem_product.mp habP.1).2; have hBab := habP.2
    have hnot_eq : (a, b) ≠ (x, y) ∧ (a, b) ≠ (y, x) := by
      have h := (mem_sdiff.mp habM).2; simp only [mem_insert, mem_singleton, not_or] at h; exact h
    by_cases hax : a = x
    · subst hax; have hby : b ≠ y := fun h => hnot_eq.1 (Prod.ext rfl h)
      exact ⟨y, a, b, hy, haH, hbH, hBxy.ne.symm, hBab.ne, hby.symm, hBxy.symm, hBab, by simp, by simp⟩
    · by_cases hay : a = y
      · subst hay; have hbx : b ≠ x := fun h => hnot_eq.2 (Prod.ext rfl h)
        exact ⟨x, a, b, hx, haH, hbH, hBxy.ne, hBab.ne, hbx.symm, hBxy, hBab, by simp, by simp⟩
      · by_cases hbx : b = x
        · subst hbx; exact ⟨y, b, a, hy, hbH, haH, hBxy.ne.symm, hBab.ne.symm, Ne.symm hay, hBxy.symm, hBab.symm, by simp, by simp⟩
        · by_cases hby : b = y
          · subst hby; exact ⟨x, b, a, hx, hbH, haH, hBxy.ne, hBab.ne.symm, Ne.symm hax, hBxy, hBab.symm, by simp, by simp⟩
          · exfalso
            exact hno_disj hN3 x y a b hx hy haH hbH hBxy.ne hBab.ne
              (Finset.disjoint_left.mpr fun t ht1 ht2 => by
                simp only [mem_insert, mem_singleton] at ht1 ht2
                rcases ht1 with rfl | rfl <;> rcases ht2 with h | h; exact hax h.symm; exact hbx h.symm; exact hay h.symm; exact hby h.symm)
              hBxy hBab
  constructor
  · intro hN3
    change 3 ≤ N.card at hN3
    by_cases he1 : edgeCountIn B H ≤ 1
    · omega
    · by_cases hN4 : 4 ≤ N.card
      · exfalso
        have hmul := two_mul_edgeCountIn B H
        obtain ⟨⟨x, y⟩, hxyM⟩ := card_pos.mp (by change 0 < orderedEdgesIn B H; omega : 0 < ((H ×ˢ H).filter fun p => B.Adj p.1 p.2).card)
        have hxyP := mem_filter.mp hxyM
        obtain ⟨u, w, v, hu, hw, hv, huw, hwv, huv, hBuw, hBwv, _, _⟩ :=
          hedge_in_p3 hN3 (by omega) x (mem_product.mp hxyP.1).1 y (mem_product.mp hxyP.1).2 hxyP.2
        obtain ⟨hwN, hlock⟩ := hp3_lock hN3 u w v hu hw hv huw hwv huv hBuw hBwv
        have her3 : 3 ≤ (N.erase w).card := by rw [card_erase_of_mem hwN]; omega
        obtain ⟨S3, hS3_sub, hS3_card⟩ := exists_subset_card_eq her3
        let e3 : Fin 3 ≃ S3 := (S3.equivFinOfCardEq hS3_card).symm
        have h01 := hlock (e3 0).1 (hS3_sub (e3 0).2) (e3 1).1 (hS3_sub (e3 1).2)
          (fun h => (by decide : (0 : Fin 3) ≠ 1) (e3.injective (Subtype.ext h)))
        have h02 := hlock (e3 0).1 (hS3_sub (e3 0).2) (e3 2).1 (hS3_sub (e3 2).2)
          (fun h => (by decide : (0 : Fin 3) ≠ 2) (e3.injective (Subtype.ext h)))
        have h1in : (e3 1).1 ∈ ({(e3 0).1, (e3 2).1} : Finset V) := (h01.symm.trans h02) ▸ mem_insert_of_mem (mem_singleton_self _)
        simp only [mem_insert, mem_singleton] at h1in
        rcases h1in with h | h
        · exact (by decide : (1 : Fin 3) ≠ 0) (e3.injective (Subtype.ext h))
        · exact (by decide : (1 : Fin 3) ≠ 2) (e3.injective (Subtype.ext h))
      · -- `N.card = 3`, and EVERY edge `(x, y)` of `B[H]` has `x ∈ N ∧ y ∈ N`, so `edgeCountIn B H <= edgeCountIn B N <= 3`!
        have hN_eq3 : N.card = 3 := by omega
        have hsubN : ((H ×ˢ H).filter fun p => B.Adj p.1 p.2) ⊆ (N ×ˢ N).filter fun p => B.Adj p.1 p.2 := by
          intro p hp; obtain ⟨hpH, hBp⟩ := mem_filter.mp hp
          obtain ⟨u, w, v, hu, hw, hv, huw, hwv, huv, hBuw, hBwv, hp1, hp2⟩ :=
            hedge_in_p3 hN3 (by omega) p.1 (mem_product.mp hpH).1 p.2 (mem_product.mp hpH).2 hBp
          obtain ⟨hwN, hlock⟩ := hp3_lock hN3 u w v hu hw hv huw hwv huv hBuw hBwv
          have her2 : (N.erase w).card = 2 := by rw [card_erase_of_mem hwN, hN_eq3]
          obtain ⟨a, b, hab, heqab⟩ := card_eq_two.mp her2
          have haN : a ∈ N.erase w := heqab.symm ▸ mem_insert_self _ _
          have hbN : b ∈ N.erase w := heqab.symm ▸ mem_insert_of_mem (mem_singleton_self _)
          have huvEq := hlock a haN b hbN hab
          have hallN : ∀ t ∈ ({u, w, v} : Finset V), t ∈ N := fun t ht => by
            simp only [mem_insert, mem_singleton] at ht
            rcases ht with rfl | rfl | rfl
            · have : t ∈ ({a, b} : Finset V) := huvEq ▸ mem_insert_self _ _
              simp only [mem_insert, mem_singleton] at this; rcases this with rfl | rfl; exact erase_subset _ _ haN; exact erase_subset _ _ hbN
            · exact hwN
            · have : t ∈ ({a, b} : Finset V) := huvEq ▸ mem_insert_of_mem (mem_singleton_self _)
              simp only [mem_insert, mem_singleton] at this; rcases this with rfl | rfl; exact erase_subset _ _ haN; exact erase_subset _ _ hbN
          exact mem_filter.mpr ⟨mem_product.mpr ⟨hallN p.1 hp1, hallN p.2 hp2⟩, hBp⟩
        have h1 := two_mul_edgeCountIn B H; have h2 := two_mul_edgeCountIn B N
        have hle := card_le_card hsubN; change orderedEdgesIn B H ≤ orderedEdgesIn B N at hle
        have h3 := edgeCountIn_le_choose_two B N; rw [hN_eq3] at h3; omega
  · intro hN4
    change 4 ≤ N.card at hN4
    by_contra hgt1
    have hmul := two_mul_edgeCountIn B H
    obtain ⟨⟨x, y⟩, hxyM⟩ := card_pos.mp (by change 0 < orderedEdgesIn B H; omega : 0 < ((H ×ˢ H).filter fun p => B.Adj p.1 p.2).card)
    have hxyP := mem_filter.mp hxyM
    obtain ⟨u, w, v, hu, hw, hv, huw, hwv, huv, hBuw, hBwv, _, _⟩ :=
      hedge_in_p3 (by omega) (by omega) x (mem_product.mp hxyP.1).1 y (mem_product.mp hxyP.1).2 hxyP.2
    obtain ⟨hwN, hlock⟩ := hp3_lock (by omega) u w v hu hw hv huw hwv huv hBuw hBwv
    have her3 : 3 ≤ (N.erase w).card := by rw [card_erase_of_mem hwN]; omega
    obtain ⟨S3, hS3_sub, hS3_card⟩ := exists_subset_card_eq her3
    let e3 : Fin 3 ≃ S3 := (S3.equivFinOfCardEq hS3_card).symm
    have h01 := hlock (e3 0).1 (hS3_sub (e3 0).2) (e3 1).1 (hS3_sub (e3 1).2)
      (fun h => (by decide : (0 : Fin 3) ≠ 1) (e3.injective (Subtype.ext h)))
    have h02 := hlock (e3 0).1 (hS3_sub (e3 0).2) (e3 2).1 (hS3_sub (e3 2).2)
      (fun h => (by decide : (0 : Fin 3) ≠ 2) (e3.injective (Subtype.ext h)))
    have h1in : (e3 1).1 ∈ ({(e3 0).1, (e3 2).1} : Finset V) := (h01.symm.trans h02) ▸ mem_insert_of_mem (mem_singleton_self _)
    simp only [mem_insert, mem_singleton] at h1in
    rcases h1in with h | h
    · exact (by decide : (1 : Fin 3) ≠ 0) (e3.injective (Subtype.ext h))
    · exact (by decide : (1 : Fin 3) ≠ 2) (e3.injective (Subtype.ext h))

/-! ### Section 3C: Dummy-Row Bipartite Closures and Red Path/Edge Bounds on `(H, P, Q)` (Paper line 932) -/

private def r9Vec7 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 : α) : Fin 7 → α
  | ⟨0, _⟩ => a0 | ⟨1, _⟩ => a1 | ⟨2, _⟩ => a2 | ⟨3, _⟩ => a3
  | ⟨4, _⟩ => a4 | ⟨5, _⟩ => a5 | ⟨6, _⟩ => a6

private lemma r9_inj7 {α : Type*} {a0 a1 a2 a3 a4 a5 a6 : α}
    (h01 : a0 ≠ a1) (h02 : a0 ≠ a2) (h03 : a0 ≠ a3) (h04 : a0 ≠ a4) (h05 : a0 ≠ a5) (h06 : a0 ≠ a6)
    (h12 : a1 ≠ a2) (h13 : a1 ≠ a3) (h14 : a1 ≠ a4) (h15 : a1 ≠ a5) (h16 : a1 ≠ a6)
    (h23 : a2 ≠ a3) (h24 : a2 ≠ a4) (h25 : a2 ≠ a5) (h26 : a2 ≠ a6)
    (h34 : a3 ≠ a4) (h35 : a3 ≠ a5) (h36 : a3 ≠ a6)
    (h45 : a4 ≠ a5) (h46 : a4 ≠ a6) (h56 : a5 ≠ a6) :
    Function.Injective (r9Vec7 a0 a1 a2 a3 a4 a5 a6) := by
  intro i j h; fin_cases i <;> fin_cases j <;> simp only [r9Vec7] at h <;>
    first | rfl | exact (h01 h).elim | exact (h01 h.symm).elim | exact (h02 h).elim | exact (h02 h.symm).elim |
      exact (h03 h).elim | exact (h03 h.symm).elim | exact (h04 h).elim | exact (h04 h.symm).elim |
      exact (h05 h).elim | exact (h05 h.symm).elim | exact (h06 h).elim | exact (h06 h.symm).elim |
      exact (h12 h).elim | exact (h12 h.symm).elim | exact (h13 h).elim | exact (h13 h.symm).elim |
      exact (h14 h).elim | exact (h14 h.symm).elim | exact (h15 h).elim | exact (h15 h.symm).elim |
      exact (h16 h).elim | exact (h16 h.symm).elim | exact (h23 h).elim | exact (h23 h.symm).elim |
      exact (h24 h).elim | exact (h24 h.symm).elim | exact (h25 h).elim | exact (h25 h.symm).elim |
      exact (h26 h).elim | exact (h26 h.symm).elim | exact (h34 h).elim | exact (h34 h.symm).elim |
      exact (h35 h).elim | exact (h35 h.symm).elim | exact (h36 h).elim | exact (h36 h.symm).elim |
      exact (h45 h).elim | exact (h45 h.symm).elim | exact (h46 h).elim | exact (h46 h.symm).elim |
      exact (h56 h).elim | exact (h56 h.symm).elim

/-- Helper: pair inequality lifts to subtypes. -/
private lemma r9_pair_sub_ne {S : Finset V} {a b c d : S}
    (h : ({a.1, b.1} : Finset V) ≠ {c.1, d.1}) : ({a, b} : Finset S) ≠ {c, d} := fun hEq =>
  h (by simpa [Finset.image_insert, Finset.image_singleton] using congrArg (Finset.image Subtype.val) hEq)

/-- One-dummy-row bipartite relation on `(Option P) × S` (`none` sees only `u, v`). -/
private def r9Aug1 (P : Finset V) {S : Finset V} (R : SimpleGraph V) (u v : S) : Option P → S → Prop
  | some p, s => R.Adj p.1 s.1
  | none, s => s = u ∨ s = v

omit [DecidableEq V] in
/-- Convert `HasBipCycle (r9Aug1 P R u v) 6` into a 10-edge bipartite path on `P × S` from `u` to `v`. -/
theorem bip_cycle_6_one_dummy_to_path {R : SimpleGraph V} {P S : Finset V}
    (hP : P.card = 5) {u v : S} (_huv : u ≠ v)
    (hcyc : HasBipCycle (r9Aug1 P R u v) 6) :
    HasBipPath (fun (p : P) (a : S) => R.Adj p.1 a.1) 5 u v := by
  obtain ⟨xs, ys, hxs, hys, hadj⟩ := hcyc
  have hcardOpt : Fintype.card (Option P) = 6 := by rw [Fintype.card_option, Fintype.card_coe, hP]
  have hbij : Function.Bijective xs :=
    (Fintype.bijective_iff_injective_and_card xs).mpr ⟨hxs, by rw [Fintype.card_fin, hcardOpt]⟩
  obtain ⟨i0, hi0⟩ := hbij.2 none
  let rxs : Fin 6 → Option P := fun j => xs ⟨(i0.val + 1 + j.val) % 6, Nat.mod_lt _ (by decide)⟩
  let rys : Fin 6 → S := fun j => ys ⟨(i0.val + j.val) % 6, Nat.mod_lt _ (by decide)⟩
  have hrxs_inj : Function.Injective rxs := fun a b hEq => by
    have hv := congrArg Fin.val (hxs hEq); dsimp only at hv
    have := a.isLt; have := b.isLt; have := i0.isLt; exact Fin.ext (by omega)
  have hrys_inj : Function.Injective rys := fun a b hEq => by
    have hv := congrArg Fin.val (hys hEq); dsimp only at hv
    have := a.isLt; have := b.isLt; have := i0.isLt; exact Fin.ext (by omega)
  have hrxs5 : rxs 5 = none := by
    have hmod : (⟨(i0.val + 1 + (5 : Fin 6).val) % 6, Nat.mod_lt _ (by decide)⟩ : Fin 6) = i0 :=
      Fin.ext (by dsimp only; have := i0.isLt; omega)
    change xs ⟨(i0.val + 1 + (5 : Fin 6).val) % 6, _⟩ = none
    rw [hmod, hi0]
  have hradj : ∀ j : Fin 6, r9Aug1 P R u v (rxs j) (rys j) ∧
      r9Aug1 P R u v (rxs j) (rys ⟨(j.val + 1) % 6, Nat.mod_lt _ (by decide)⟩) := fun j => by
    dsimp only [rxs, rys]
    have hstep1 := (hadj ⟨(i0.val + j.val) % 6, Nat.mod_lt _ (by decide)⟩).2
    have hstep2 := (hadj ⟨(i0.val + (j.val + 1) % 6) % 6, Nat.mod_lt _ (by decide)⟩).1
    have hidx1 : (⟨((i0.val + j.val) % 6 + 1) % 6, Nat.mod_lt _ (by decide)⟩ : Fin 6) =
        ⟨(i0.val + 1 + j.val) % 6, Nat.mod_lt _ (by decide)⟩ :=
      Fin.ext (by dsimp only; have := j.isLt; have := i0.isLt; omega)
    have hidx2 : (⟨(i0.val + (j.val + 1) % 6) % 6, Nat.mod_lt _ (by decide)⟩ : Fin 6) =
        ⟨(i0.val + 1 + j.val) % 6, Nat.mod_lt _ (by decide)⟩ :=
      Fin.ext (by dsimp only; have := j.isLt; have := i0.isLt; omega)
    rw [hidx1] at hstep1
    refine ⟨hstep1, ?_⟩
    convert hstep2 using 2 <;> exact hidx2.symm
  have hends : (rys 0 = u ∧ rys 5 = v) ∨ (rys 0 = v ∧ rys 5 = u) := by
    have h5 := hradj 5; rw [hrxs5] at h5
    have h5L : rys 5 = u ∨ rys 5 = v := h5.1
    have h5R : rys 0 = u ∨ rys 0 = v := h5.2
    have hne05 : rys 0 ≠ rys 5 := fun h => (by decide : (0 : Fin 6) ≠ 5) (hrys_inj h)
    rcases h5R with h0 | h0 <;> rcases h5L with h5' | h5'
    · exact (hne05 (h0.trans h5'.symm)).elim
    · exact Or.inl ⟨h0, h5'⟩
    · exact Or.inr ⟨h0, h5'⟩
    · exact (hne05 (h0.trans h5'.symm)).elim
  have hne_none : ∀ i : Fin 5, (rxs ⟨i.val, by omega⟩).isSome := fun i => by
    cases h : rxs ⟨i.val, by omega⟩ with
    | none =>
      exfalso; have := hrxs_inj (h.trans hrxs5.symm)
      have hv := congrArg Fin.val this; dsimp only at hv; have := i.isLt; omega
    | some _ => rfl
  let pxs : Fin 5 → P := fun i => (rxs ⟨i.val, by omega⟩).get (hne_none i)
  have hpxs_eq : ∀ i : Fin 5, rxs ⟨i.val, by omega⟩ = some (pxs i) := fun i => (Option.some_get (hne_none i)).symm
  have hpxs_inj : Function.Injective pxs := fun a b hEq => by
    have h := hrxs_inj ((hpxs_eq a).trans ((congrArg some hEq).trans (hpxs_eq b).symm))
    have hv := congrArg Fin.val h; dsimp only at hv; exact Fin.ext hv
  have hpadj : ∀ i : Fin 5, R.Adj (pxs i).1 (rys ⟨i.val, by omega⟩).1 ∧ R.Adj (pxs i).1 (rys ⟨i.val + 1, by omega⟩).1 := by
    intro i
    have h := hradj ⟨i.val, by omega⟩
    rw [hpxs_eq i] at h
    have hm : (⟨(i.val + 1) % 6, Nat.mod_lt _ (by decide)⟩ : Fin 6) = ⟨i.val + 1, by omega⟩ :=
      Fin.ext (by dsimp only; have := i.isLt; omega)
    rw [hm] at h; exact h
  rcases hends with ⟨h0, h5⟩ | ⟨h0, h5⟩
  · exact ⟨pxs, rys, hpxs_inj, hrys_inj, h0, h5, hpadj⟩
  · let pxs' : Fin 5 → P := fun i => pxs ⟨4 - i.val, by omega⟩
    let rys' : Fin 6 → S := fun j => rys ⟨5 - j.val, by omega⟩
    refine ⟨pxs', rys', ?_, ?_, h5, h0, ?_⟩
    · intro a b hEq; have hv := congrArg Fin.val (hpxs_inj hEq); dsimp only at hv; have := a.isLt; have := b.isLt; exact Fin.ext (by omega)
    · intro a b hEq; have hv := congrArg Fin.val (hrys_inj hEq); dsimp only at hv; have := a.isLt; have := b.isLt; exact Fin.ext (by omega)
    · intro i
      have h := hpadj ⟨4 - i.val, by omega⟩
      have h1 : (⟨5 - i.val, by omega⟩ : Fin 6) = ⟨4 - i.val + 1, by omega⟩ := Fin.ext (by dsimp only; have := i.isLt; omega)
      have h2 : (⟨5 - (i.val + 1), by omega⟩ : Fin 6) = ⟨4 - i.val, by omega⟩ := Fin.ext (by dsimp only; have := i.isLt; omega)
      exact ⟨by dsimp only [pxs', rys']; rw [h1]; exact h.2, by dsimp only [pxs', rys']; rw [h2]; exact h.1⟩

/-- Two-dummy-row bipartite relation on `(P ⊕ Fin 2) × S` (`inr 0` sees `{u1, v1}`, `inr 1` sees `{u2, v2}`). -/
private def r9Aug2 (P : Finset V) {S : Finset V} (R : SimpleGraph V) (u1 v1 u2 v2 : S) : (P ⊕ Fin 2) → S → Prop
  | Sum.inl p, s => R.Adj p.1 s.1
  | Sum.inr ⟨0, _⟩, s => s = u1 ∨ s = v1
  | Sum.inr ⟨1, _⟩, s => s = u2 ∨ s = v2

omit [DecidableEq V] in
/-- Convert `HasBipCycle (r9Aug2 P R u1 v1 u2 v2) 7` into `cycleGraph 12 ⊑ R`! -/
theorem bip_cycle_7_two_dummies_to_c12 {R : SimpleGraph V} {P S : Finset V}
    (hP : P.card = 5) (hdisj : Disjoint P S)
    {u1 v1 u2 v2 : S} (hR1 : R.Adj u1.1 v1.1) (hR2 : R.Adj u2.1 v2.1)
    (hcyc : HasBipCycle (r9Aug2 P R u1 v1 u2 v2) 7) :
    cycleGraph 12 ⊑ R := by
  obtain ⟨xs, ys, hxs, hys, hadj⟩ := hcyc
  have hcardSum : Fintype.card (P ⊕ Fin 2) = 7 := by rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_fin, hP]
  have hbij : Function.Bijective xs :=
    (Fintype.bijective_iff_injective_and_card xs).mpr ⟨hxs, by rw [Fintype.card_fin, hcardSum]⟩
  let mkBlk (x : P ⊕ Fin 2) (y : S) : List V := match x with | Sum.inl p => [p.1, y.1] | Sum.inr _ => [y.1]
  let blk (i : Fin 7) : List V := mkBlk (xs i) (ys i)
  let C : List V := blk 0 ++ blk 1 ++ blk 2 ++ blk 3 ++ blk 4 ++ blk 5 ++ blk 6
  have hmk_ne : ∀ (x : P ⊕ Fin 2) (y : S), mkBlk x y ≠ [] := fun x y => by cases x <;> simp [mkBlk]
  have hblk_ne : ∀ i : Fin 7, blk i ≠ [] := fun i => hmk_ne (xs i) (ys i)
  have hmk_last : ∀ (x : P ⊕ Fin 2) (y : S), (mkBlk x y).getLast (hmk_ne x y) = y.1 := fun x y => by cases x <;> rfl
  have hblk_last : ∀ i : Fin 7, (blk i).getLast (hblk_ne i) = (ys i).1 := fun i => hmk_last (xs i) (ys i)
  have hblk_len_sum : ∑ i : Fin 7, (blk i).length = 12 := by
    have hsplit : ∑ i : Fin 7, (blk i).length =
        ∑ i : Fin 7, (1 + if (xs i).isLeft then 1 else 0) :=
      sum_congr rfl fun i _ => by dsimp only [blk, mkBlk]; cases xs i <;> simp
    rw [hsplit, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one, ← card_filter]
    have hcardL : (univ.filter fun i : Fin 7 => (xs i).isLeft = true).card = 5 := by
      have hbijL : (univ : Finset P).card = (univ.filter fun i : Fin 7 => (xs i).isLeft = true).card := by
        refine card_bij (fun p _ => Function.surjInv hbij.2 (Sum.inl p)) ?_ ?_ ?_
        · intro p _; exact mem_filter.mpr ⟨mem_univ _, by rw [Function.surjInv_eq hbij.2]; rfl⟩
        · intro p1 _ p2 _ hEq
          have h := congrArg xs hEq
          rw [Function.surjInv_eq hbij.2, Function.surjInv_eq hbij.2] at h
          exact Sum.inl.inj h
        · intro i hi
          cases hx : xs i with
          | inr _ => exfalso; have := (mem_filter.mp hi).2; rw [hx] at this; exact Bool.noConfusion this
          | inl p =>
            refine ⟨p, mem_univ _, hxs ?_⟩
            rw [Function.surjInv_eq hbij.2, hx]
      rw [← hbijL, card_univ, Fintype.card_coe, hP]
    have hcardL' : (univ.filter fun i : Fin 7 => (xs i).isLeft).card = 5 := hcardL
    omega
  have hC_len : C.length = 12 := by
    have hsum' := hblk_len_sum
    rw [show (univ : Finset (Fin 7)) = {0, 1, 2, 3, 4, 5, 6} by decide] at hsum'
    simp only [sum_insert, mem_insert, mem_singleton, Fin.reduceEq, or_self, not_false_eq_true, sum_singleton] at hsum'
    simp only [C, List.length_append]; omega
  have hblk_nd : ∀ i : Fin 7, (blk i).Nodup := fun i => by
    dsimp only [blk, mkBlk]; cases xs i with
    | inr _ => exact List.nodup_singleton _
    | inl p =>
      rw [List.nodup_cons, List.mem_singleton]
      exact ⟨fun heq => Finset.disjoint_left.mp hdisj p.2 (heq ▸ (ys i).2), List.nodup_singleton _⟩
  have hblk_disj : ∀ i j : Fin 7, i ≠ j → ∀ x ∈ blk i, x ∉ blk j := by
    intro i j hij x hxi hxj
    dsimp only [blk, mkBlk] at hxi hxj
    cases hi : xs i with
    | inr _ =>
      rw [hi] at hxi; rw [List.mem_singleton.mp hxi] at hxj
      cases hj : xs j with
      | inr _ => rw [hj] at hxj; exact hij (hys (Subtype.ext (List.mem_singleton.mp hxj)))
      | inl pj =>
        rw [hj] at hxj; simp only [List.mem_cons, List.not_mem_nil, or_false] at hxj
        rcases hxj with h | h
        · exact Finset.disjoint_right.mp hdisj (ys i).2 (h ▸ pj.2)
        · exact hij (hys (Subtype.ext h))
    | inl pi =>
      rw [hi] at hxi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hxi
      cases hj : xs j with
      | inr _ =>
        rw [hj] at hxj; rw [List.mem_singleton.mp hxj] at hxi
        rcases hxi with h | h
        · exact Finset.disjoint_left.mp hdisj pi.2 (h.symm ▸ (ys j).2)
        · exact hij (hys (Subtype.ext h.symm))
      | inl pj =>
        rw [hj] at hxj; simp only [List.mem_cons, List.not_mem_nil, or_false] at hxj
        rcases hxi with rfl | rfl <;> rcases hxj with h | h
        · exact hij (hxs (hi.trans ((congrArg Sum.inl (Subtype.ext h)).trans hj.symm)))
        · exact Finset.disjoint_left.mp hdisj pi.2 (h ▸ (ys j).2)
        · exact Finset.disjoint_right.mp hdisj (ys i).2 (h ▸ pj.2)
        · exact hij (hys (Subtype.ext h))
  have hC_nd : C.Nodup := by
    have h01 : (blk 0 ++ blk 1).Nodup := List.nodup_append.mpr ⟨hblk_nd 0, hblk_nd 1, fun x hx y hy hEq => hblk_disj 0 1 (by decide) x hx (hEq ▸ hy)⟩
    have h02 : (blk 0 ++ blk 1 ++ blk 2).Nodup := List.nodup_append.mpr ⟨h01, hblk_nd 2, fun x hx y hy hEq => by
      rcases List.mem_append.mp hx with h | h; exact hblk_disj 0 2 (by decide) x h (hEq ▸ hy); exact hblk_disj 1 2 (by decide) x h (hEq ▸ hy)⟩
    have h03 : (blk 0 ++ blk 1 ++ blk 2 ++ blk 3).Nodup := List.nodup_append.mpr ⟨h02, hblk_nd 3, fun x hx y hy hEq => by
      rcases List.mem_append.mp hx with h | h
      · rcases List.mem_append.mp h with h' | h'; exact hblk_disj 0 3 (by decide) x h' (hEq ▸ hy); exact hblk_disj 1 3 (by decide) x h' (hEq ▸ hy)
      · exact hblk_disj 2 3 (by decide) x h (hEq ▸ hy)⟩
    have h04 : (blk 0 ++ blk 1 ++ blk 2 ++ blk 3 ++ blk 4).Nodup := List.nodup_append.mpr ⟨h03, hblk_nd 4, fun x hx y hy hEq => by
      rcases List.mem_append.mp hx with h | h
      · rcases List.mem_append.mp h with h1 | h1
        · rcases List.mem_append.mp h1 with h2 | h2; exact hblk_disj 0 4 (by decide) x h2 (hEq ▸ hy); exact hblk_disj 1 4 (by decide) x h2 (hEq ▸ hy)
        · exact hblk_disj 2 4 (by decide) x h1 (hEq ▸ hy)
      · exact hblk_disj 3 4 (by decide) x h (hEq ▸ hy)⟩
    have h05 : (blk 0 ++ blk 1 ++ blk 2 ++ blk 3 ++ blk 4 ++ blk 5).Nodup := List.nodup_append.mpr ⟨h04, hblk_nd 5, fun x hx y hy hEq => by
      rcases List.mem_append.mp hx with h | h
      · rcases List.mem_append.mp h with h1 | h1
        · rcases List.mem_append.mp h1 with h2 | h2
          · rcases List.mem_append.mp h2 with h3 | h3; exact hblk_disj 0 5 (by decide) x h3 (hEq ▸ hy); exact hblk_disj 1 5 (by decide) x h3 (hEq ▸ hy)
          · exact hblk_disj 2 5 (by decide) x h2 (hEq ▸ hy)
        · exact hblk_disj 3 5 (by decide) x h1 (hEq ▸ hy)
      · exact hblk_disj 4 5 (by decide) x h (hEq ▸ hy)⟩
    exact List.nodup_append.mpr ⟨h05, hblk_nd 6, fun x hx y hy hEq => by
      rcases List.mem_append.mp hx with h | h
      · rcases List.mem_append.mp h with h1 | h1
        · rcases List.mem_append.mp h1 with h2 | h2
          · rcases List.mem_append.mp h2 with h3 | h3
            · rcases List.mem_append.mp h3 with h4 | h4; exact hblk_disj 0 6 (by decide) x h4 (hEq ▸ hy); exact hblk_disj 1 6 (by decide) x h4 (hEq ▸ hy)
            · exact hblk_disj 2 6 (by decide) x h3 (hEq ▸ hy)
          · exact hblk_disj 3 6 (by decide) x h2 (hEq ▸ hy)
        · exact hblk_disj 4 6 (by decide) x h1 (hEq ▸ hy)
      · exact hblk_disj 5 6 (by decide) x h (hEq ▸ hy)⟩
  have hblk_ch : ∀ i : Fin 7, (blk i).IsChain R.Adj := fun i => by
    have h := (hadj i).1
    dsimp only [blk, mkBlk]; cases hi : xs i with
    | inr _ => exact List.isChain_singleton _
    | inl p => rw [hi] at h; exact List.isChain_cons_cons.mpr ⟨h, List.isChain_singleton _⟩
  have hblk_link : ∀ i : Fin 7,
      R.Adj ((blk i).getLast (hblk_ne i)) ((blk ⟨(i.val + 1) % 7, Nat.mod_lt _ (by decide)⟩).head (hblk_ne _)) := by
    intro i; rw [hblk_last i]
    let j : Fin 7 := ⟨(i.val + 1) % 7, Nat.mod_lt _ (by decide)⟩
    have hne_y : ys i ≠ ys j := fun heq => by
      have hv := congrArg Fin.val (hys heq); dsimp only [j] at hv; have := i.isLt; omega
    have h1 := (hadj i).2
    have h2 := (hadj j).1
    have hstep : ∀ (x : P ⊕ Fin 2), r9Aug2 P R u1 v1 u2 v2 x (ys i) → r9Aug2 P R u1 v1 u2 v2 x (ys j) →
        R.Adj (ys i).1 ((mkBlk x (ys j)).head (hmk_ne x (ys j))) := by
      intro x hx1 hx2
      cases x with
      | inl p => exact hx1.symm
      | inr d =>
        dsimp only [mkBlk, List.head_cons]
        fin_cases d
        · rcases hx1 with ha | ha <;> rcases hx2 with hb | hb
          · exact (hne_y (ha.trans hb.symm)).elim
          · rw [ha, hb]; exact hR1
          · rw [ha, hb]; exact hR1.symm
          · exact (hne_y (ha.trans hb.symm)).elim
        · rcases hx1 with ha | ha <;> rcases hx2 with hb | hb
          · exact (hne_y (ha.trans hb.symm)).elim
          · rw [ha, hb]; exact hR2
          · rw [ha, hb]; exact hR2.symm
          · exact (hne_y (ha.trans hb.symm)).elim
    exact hstep (xs j) h1 h2
  have happ_ch : ∀ (A1 A2 : List V) (h1 : A1 ≠ []) (h2 : A2 ≠ []),
      A1.IsChain R.Adj → A2.IsChain R.Adj → R.Adj (A1.getLast h1) (A2.head h2) → (A1 ++ A2).IsChain R.Adj := by
    intro A1 A2 h1 h2 hc1 hc2 hlink
    refine List.isChain_append.mpr ⟨hc1, hc2, fun x hx y hy => ?_⟩
    rw [List.getLast?_eq_some_getLast h1, Option.mem_def, Option.some.injEq] at hx
    rw [List.head?_eq_some_head h2, Option.mem_def, Option.some.injEq] at hy
    rw [← hx, ← hy]; exact hlink
  have hc01 : (blk 0 ++ blk 1).IsChain R.Adj :=
    happ_ch _ _ (hblk_ne 0) (hblk_ne 1) (hblk_ch 0) (hblk_ch 1) (hblk_link 0)
  have hc02 : (blk 0 ++ blk 1 ++ blk 2).IsChain R.Adj :=
    happ_ch _ _ (by simp [hblk_ne 0]) (hblk_ne 2) hc01 (hblk_ch 2) (by rw [List.getLast_append_of_ne_nil _ (hblk_ne 1)]; exact hblk_link 1)
  have hc03 : (blk 0 ++ blk 1 ++ blk 2 ++ blk 3).IsChain R.Adj :=
    happ_ch _ _ (by simp [hblk_ne 0]) (hblk_ne 3) hc02 (hblk_ch 3) (by rw [List.getLast_append_of_ne_nil _ (hblk_ne 2)]; exact hblk_link 2)
  have hc04 : (blk 0 ++ blk 1 ++ blk 2 ++ blk 3 ++ blk 4).IsChain R.Adj :=
    happ_ch _ _ (by simp [hblk_ne 0]) (hblk_ne 4) hc03 (hblk_ch 4) (by rw [List.getLast_append_of_ne_nil _ (hblk_ne 3)]; exact hblk_link 3)
  have hc05 : (blk 0 ++ blk 1 ++ blk 2 ++ blk 3 ++ blk 4 ++ blk 5).IsChain R.Adj :=
    happ_ch _ _ (by simp [hblk_ne 0]) (hblk_ne 5) hc04 (hblk_ch 5) (by rw [List.getLast_append_of_ne_nil _ (hblk_ne 4)]; exact hblk_link 4)
  have hC_ch : C.IsChain R.Adj :=
    happ_ch _ _ (by simp [hblk_ne 0]) (hblk_ne 6) hc05 (hblk_ch 6) (by rw [List.getLast_append_of_ne_nil _ (hblk_ne 5)]; exact hblk_link 5)
  have hC_wrap : R.Adj (C.getLast (by intro h; rw [h] at hC_len; simp at hC_len))
      (C.head (by intro h; rw [h] at hC_len; simp at hC_len)) := by
    have hlastC : C.getLast (by intro h; rw [h] at hC_len; simp at hC_len) = (blk 6).getLast (hblk_ne 6) := by
      dsimp only [C]; rw [List.getLast_append_of_ne_nil _ (hblk_ne 6)]
    have hheadC : C.head (by intro h; rw [h] at hC_len; simp at hC_len) = (blk 0).head (hblk_ne 0) := by
      dsimp only [C]
      rw [List.head_append_of_ne_nil (by simp [hblk_ne 0]), List.head_append_of_ne_nil (by simp [hblk_ne 0]),
          List.head_append_of_ne_nil (by simp [hblk_ne 0]), List.head_append_of_ne_nil (by simp [hblk_ne 0]),
          List.head_append_of_ne_nil (by simp [hblk_ne 0]), List.head_append_of_ne_nil (hblk_ne 0)]
    rw [hlastC, hheadC]; exact hblk_link 6
  exact cycle12_of_list C hC_len hC_nd hC_ch hC_wrap

/-- On `(Option P) × S` (`|P| = 5`, `|S| = 6`), if 4 rows of `P \ {p_exc}` are full, `none` sees `u ≠ v`,
    and `p_exc` sees `>= 3` vertices of `S`, then `HasBipCycle H' 6`. -/
private lemma r9_bip_cycle_6_of_4_full_and_1_deg3 {P S : Finset V}
    (hP : P.card = 5) (hS : S.card = 6)
    {H' : Option P → S → Prop} {u v : S} (huv : u ≠ v)
    (hnu : H' none u) (hnv : H' none v)
    (p_exc : P) (hfull : ∀ p : P, p ≠ p_exc → ∀ s : S, H' (some p) s)
    (hdeg3 : 3 ≤ (univ.filter (H' (some p_exc))).card) :
    HasBipCycle H' 6 := by
  let P4 : Finset P := univ.erase p_exc
  have hP4c : P4.card = 4 := by rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_coe, hP]
  let ef : Fin 4 ≃ P4 := (P4.equivFinOfCardEq hP4c).symm
  let f (j : Fin 4) : Option P := some (ef j).1
  have hf_full : ∀ j : Fin 4, ∀ s : S, H' (f j) s := fun j s => hfull _ (mem_erase.mp (ef j).2).1 s
  have hf_ne_exc : ∀ j : Fin 4, f j ≠ some p_exc := fun j h => (mem_erase.mp (ef j).2).1 (Option.some.inj h)
  have hf_ne_none : ∀ j : Fin 4, f j ≠ none := fun _ h => by simp [f] at h
  have hf_inj : ∀ i j : Fin 4, i ≠ j → f i ≠ f j := fun i j hij h => hij (ef.injective (Subtype.ext (Option.some.inj h)))
  let T : Finset S := univ.filter (H' (some p_exc))
  have hT3 : 3 ≤ T.card := hdeg3
  have hT_out : (T \ {u, v}).Nonempty := by
    rw [← card_pos]
    have h1 := card_sdiff_add_card_inter T ({u, v} : Finset S)
    have h2 := (card_le_card (inter_subset_right (s₁ := T) (s₂ := {u, v}))).trans (card_pair huv).le
    omega
  obtain ⟨w1, hw1⟩ := hT_out
  have hw1T : H' (some p_exc) w1 := (mem_filter.mp (mem_sdiff.mp hw1).1).2
  have hw1u : w1 ≠ u := fun h => (mem_sdiff.mp hw1).2 (h ▸ mem_insert_self _ _)
  have hw1v : w1 ≠ v := fun h => (mem_sdiff.mp hw1).2 (h ▸ mem_insert_of_mem (mem_singleton_self _))
  have hT2 : (T.erase w1).Nonempty := card_pos.mp (by rw [card_erase_of_mem (mem_sdiff.mp hw1).1]; omega)
  obtain ⟨w2, hw2⟩ := hT2
  have hw21 : w2 ≠ w1 := (mem_erase.mp hw2).1
  have hw2T : H' (some p_exc) w2 := (mem_filter.mp (erase_subset _ _ hw2)).2
  by_cases hw2_uv : w2 = u ∨ w2 = v
  · have hcase : ∀ (a b : S), a ≠ b → w1 ≠ a → w1 ≠ b → H' none a → H' none b → H' (some p_exc) b → HasBipCycle H' 6 := by
      intro a b hab hw1a hw1b hna hnb hpb
      let Rem : Finset S := univ \ {a, b, w1}
      have hRemc : Rem.card = 3 := by
        have h3 : ({a, b, w1} : Finset S).card = 3 := by
          rw [card_insert_of_notMem (by simp [hab, hw1a.symm]), card_pair hw1b.symm]
        have hsd := card_sdiff_add_card_eq_card (subset_univ ({a, b, w1} : Finset S))
        rw [card_univ, Fintype.card_coe, hS, h3] at hsd; change Rem.card + 3 = 6 at hsd; omega
      let er : Fin 3 ≃ Rem := (Rem.equivFinOfCardEq hRemc).symm
      have hr : ∀ j : Fin 3, (er j).1 ≠ a ∧ (er j).1 ≠ b ∧ (er j).1 ≠ w1 := fun j => by
        have h := (mem_sdiff.mp (er j).2).2; simp only [mem_insert, mem_singleton, not_or] at h; exact ⟨h.1, h.2.1, h.2.2⟩
      have hr_inj : ∀ i j : Fin 3, i ≠ j → (er i).1 ≠ (er j).1 := fun i j hij h => hij (er.injective (Subtype.ext h))
      refine r9_six_cycle_from_vec
        none (some p_exc) (f 0) (f 1) (f 2) (f 3)
        b w1 (er 0).1 (er 1).1 (er 2).1 a
        (r9_inj6 _ _ _ _ _ _ (by simp) (hf_ne_none 0).symm (hf_ne_none 1).symm (hf_ne_none 2).symm (hf_ne_none 3).symm
          (hf_ne_exc 0).symm (hf_ne_exc 1).symm (hf_ne_exc 2).symm (hf_ne_exc 3).symm
          (hf_inj 0 1 (by decide)) (hf_inj 0 2 (by decide)) (hf_inj 0 3 (by decide))
          (hf_inj 1 2 (by decide)) (hf_inj 1 3 (by decide)) (hf_inj 2 3 (by decide)))
        (r9_inj6 _ _ _ _ _ _ hw1b.symm (hr 0).2.1.symm (hr 1).2.1.symm (hr 2).2.1.symm hab.symm
          (hr 0).2.2.symm (hr 1).2.2.symm (hr 2).2.2.symm hw1a
          (hr_inj 0 1 (by decide)) (hr_inj 0 2 (by decide)) (hr 0).1
          (hr_inj 1 2 (by decide)) (hr 1).1 (hr 2).1)
        ⟨hnb, hpb⟩ ⟨hw1T, hf_full 0 _⟩ ⟨hf_full 0 _, hf_full 1 _⟩ ⟨hf_full 1 _, hf_full 2 _⟩
        ⟨hf_full 2 _, hf_full 3 _⟩ ⟨hf_full 3 _, hna⟩
    rcases hw2_uv with rfl | rfl
    · exact hcase v w2 huv.symm hw1v hw1u hnv hnu hw2T
    · exact hcase u w2 huv hw1u hw1v hnu hnv hw2T
  · push Not at hw2_uv
    let Rem : Finset S := univ \ {u, v, w1, w2}
    have hRemc : Rem.card = 2 := by
      have h4 : ({u, v, w1, w2} : Finset S).card = 4 := by
        rw [card_insert_of_notMem (by simp [huv, hw1u.symm, hw2_uv.1.symm]),
            card_insert_of_notMem (by simp [hw1v.symm, hw2_uv.2.symm]), card_pair hw21.symm]
      have hsd := card_sdiff_add_card_eq_card (subset_univ ({u, v, w1, w2} : Finset S))
      rw [card_univ, Fintype.card_coe, hS, h4] at hsd; change Rem.card + 4 = 6 at hsd; omega
    let er : Fin 2 ≃ Rem := (Rem.equivFinOfCardEq hRemc).symm
    have hr : ∀ j : Fin 2, (er j).1 ≠ u ∧ (er j).1 ≠ v ∧ (er j).1 ≠ w1 ∧ (er j).1 ≠ w2 := fun j => by
      have h := (mem_sdiff.mp (er j).2).2; simp only [mem_insert, mem_singleton, not_or] at h; exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩
    have hr01 : (er 0).1 ≠ (er 1).1 := fun h => (by decide : (0 : Fin 2) ≠ 1) (er.injective (Subtype.ext h))
    refine r9_six_cycle_from_vec
      none (f 0) (some p_exc) (f 1) (f 2) (f 3)
      v w1 w2 (er 0).1 (er 1).1 u
      (r9_inj6 _ _ _ _ _ _ (hf_ne_none 0).symm (by simp) (hf_ne_none 1).symm (hf_ne_none 2).symm (hf_ne_none 3).symm
        (hf_ne_exc 0) (hf_inj 0 1 (by decide)) (hf_inj 0 2 (by decide)) (hf_inj 0 3 (by decide))
        (hf_ne_exc 1).symm (hf_ne_exc 2).symm (hf_ne_exc 3).symm
        (hf_inj 1 2 (by decide)) (hf_inj 1 3 (by decide)) (hf_inj 2 3 (by decide)))
      (r9_inj6 _ _ _ _ _ _ hw1v.symm hw2_uv.2.symm (hr 0).2.1.symm (hr 1).2.1.symm huv.symm
        hw21.symm (hr 0).2.2.1.symm (hr 1).2.2.1.symm hw1u
        (hr 0).2.2.2.symm (hr 1).2.2.2.symm hw2_uv.1
        hr01 (hr 0).1 (hr 1).1)
      ⟨hnv, hf_full 0 _⟩ ⟨hf_full 0 _, hw1T⟩ ⟨hw2T, hf_full 1 _⟩ ⟨hf_full 1 _, hf_full 2 _⟩
      ⟨hf_full 2 _, hf_full 3 _⟩ ⟨hf_full 3 _, hnu⟩

/-- Helper: 7-cycle from `r9Vec7` arrays (`x_i` sees `y_i` and `y_{i+1}`, encoded by shifting `ys` by 1). -/
private lemma r9_seven_cycle_from_vec {A B : Type*} {R : A → B → Prop}
    {x0 x1 x2 x3 x4 x5 x6 : A} {y0 y1 y2 y3 y4 y5 y6 : B}
    (hx : Function.Injective (r9Vec7 x0 x1 x2 x3 x4 x5 x6))
    (hy : Function.Injective (r9Vec7 y0 y1 y2 y3 y4 y5 y6))
    (h0a : R x0 y0) (h0b : R x0 y1) (h1a : R x1 y1) (h1b : R x1 y2)
    (h2a : R x2 y2) (h2b : R x2 y3) (h3a : R x3 y3) (h3b : R x3 y4)
    (h4a : R x4 y4) (h4b : R x4 y5) (h5a : R x5 y5) (h5b : R x5 y6)
    (h6a : R x6 y6) (h6b : R x6 y0) : HasBipCycle R 7 :=
  ⟨r9Vec7 x0 x1 x2 x3 x4 x5 x6, r9Vec7 y1 y2 y3 y4 y5 y6 y0, hx,
    fun a b hEq => by
      have h : r9Vec7 y0 y1 y2 y3 y4 y5 y6 ⟨(a.val + 1) % 7, Nat.mod_lt _ (by decide)⟩ =
          r9Vec7 y0 y1 y2 y3 y4 y5 y6 ⟨(b.val + 1) % 7, Nat.mod_lt _ (by decide)⟩ := by
        fin_cases a <;> fin_cases b <;> exact hEq
      have hv := congrArg Fin.val (hy h); dsimp only at hv; have := a.isLt; have := b.isLt; exact Fin.ext (by omega),
    fun i => by
      fin_cases i
      · exact ⟨h0b, h1a⟩
      · exact ⟨h1b, h2a⟩
      · exact ⟨h2b, h3a⟩
      · exact ⟨h3b, h4a⟩
      · exact ⟨h4b, h5a⟩
      · exact ⟨h5b, h6a⟩
      · exact ⟨h6b, h0a⟩⟩

private lemma r9_bip7_shape_P4 {A B : Type*} [Fintype B] [DecidableEq B] {H' : A → B → Prop}
    (hB : Fintype.card B = 7)
    {r0 r1 r2 : A} {f : Fin 4 → A}
    (hr01 : r0 ≠ r1) (hr02 : r0 ≠ r2) (hr12 : r1 ≠ r2)
    (hf_inj : ∀ i j : Fin 4, i ≠ j → f i ≠ f j)
    (hfr : ∀ j : Fin 4, f j ≠ r0 ∧ f j ≠ r1 ∧ f j ≠ r2)
    (hf_full : ∀ j : Fin 4, ∀ b : B, H' (f j) b)
    {a b c d : B} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (h0a : H' r0 a) (h0b : H' r0 b) (h1b : H' r1 b) (h1c : H' r1 c) (h2c : H' r2 c) (h2d : H' r2 d) :
    HasBipCycle H' 7 := by
  let Rem : Finset B := univ \ {a, b, c, d}
  have hRemc : Rem.card = 3 := by
    have h4 : ({a, b, c, d} : Finset B).card = 4 := by
      rw [card_insert_of_notMem (by simp [hab, hac, had]), card_insert_of_notMem (by simp [hbc, hbd]), card_pair hcd]
    have hsd := card_sdiff_add_card_eq_card (subset_univ ({a, b, c, d} : Finset B))
    rw [card_univ, hB, h4] at hsd; change Rem.card + 4 = 7 at hsd; omega
  let er : Fin 3 ≃ Rem := (Rem.equivFinOfCardEq hRemc).symm
  have hr : ∀ j : Fin 3, (er j).1 ≠ a ∧ (er j).1 ≠ b ∧ (er j).1 ≠ c ∧ (er j).1 ≠ d := fun j => by
    have h := (mem_sdiff.mp (er j).2).2; simp only [mem_insert, mem_singleton, not_or] at h; exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩
  have hri : ∀ i j : Fin 3, i ≠ j → (er i).1 ≠ (er j).1 := fun i j hij h => hij (er.injective (Subtype.ext h))
  refine r9_seven_cycle_from_vec
    (r9_inj7 hr01 hr02 (hfr 0).1.symm (hfr 1).1.symm (hfr 2).1.symm (hfr 3).1.symm
      hr12 (hfr 0).2.1.symm (hfr 1).2.1.symm (hfr 2).2.1.symm (hfr 3).2.1.symm
      (hfr 0).2.2.symm (hfr 1).2.2.symm (hfr 2).2.2.symm (hfr 3).2.2.symm
      (hf_inj 0 1 (by decide)) (hf_inj 0 2 (by decide)) (hf_inj 0 3 (by decide))
      (hf_inj 1 2 (by decide)) (hf_inj 1 3 (by decide)) (hf_inj 2 3 (by decide)))
    (r9_inj7 hab hac had (hr 0).1.symm (hr 1).1.symm (hr 2).1.symm
      hbc hbd (hr 0).2.1.symm (hr 1).2.1.symm (hr 2).2.1.symm
      hcd (hr 0).2.2.1.symm (hr 1).2.2.1.symm (hr 2).2.2.1.symm
      (hr 0).2.2.2.symm (hr 1).2.2.2.symm (hr 2).2.2.2.symm
      (hri 0 1 (by decide)) (hri 0 2 (by decide)) (hri 1 2 (by decide)))
    h0a h0b h1b h1c h2c h2d (hf_full 0 _) (hf_full 0 _) (hf_full 1 _) (hf_full 1 _) (hf_full 2 _) (hf_full 2 _) (hf_full 3 _) (hf_full 3 _)

private lemma r9_bip7_shape_P3P2 {A B : Type*} [Fintype B] [DecidableEq B] {H' : A → B → Prop}
    (hB : Fintype.card B = 7)
    {r0 r1 r2 : A} {f : Fin 4 → A}
    (hr01 : r0 ≠ r1) (hr02 : r0 ≠ r2) (hr12 : r1 ≠ r2)
    (hf_inj : ∀ i j : Fin 4, i ≠ j → f i ≠ f j)
    (hfr : ∀ j : Fin 4, f j ≠ r0 ∧ f j ≠ r1 ∧ f j ≠ r2)
    (hf_full : ∀ j : Fin 4, ∀ b : B, H' (f j) b)
    {a b c d e : B}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e)
    (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e)
    (h0a : H' r0 a) (h0b : H' r0 b) (h1b : H' r1 b) (h1c : H' r1 c) (h2d : H' r2 d) (h2e : H' r2 e) :
    HasBipCycle H' 7 := by
  let Rem : Finset B := univ \ {a, b, c, d, e}
  have hRemc : Rem.card = 2 := by
    have h5 : ({a, b, c, d, e} : Finset B).card = 5 := by
      rw [card_insert_of_notMem (by simp [hab, hac, had, hae]),
          card_insert_of_notMem (by simp [hbc, hbd, hbe]),
          card_insert_of_notMem (by simp [hcd, hce]), card_pair hde]
    have hsd := card_sdiff_add_card_eq_card (subset_univ ({a, b, c, d, e} : Finset B))
    rw [card_univ, hB, h5] at hsd; change Rem.card + 5 = 7 at hsd; omega
  let er : Fin 2 ≃ Rem := (Rem.equivFinOfCardEq hRemc).symm
  have hr : ∀ j : Fin 2, (er j).1 ≠ a ∧ (er j).1 ≠ b ∧ (er j).1 ≠ c ∧ (er j).1 ≠ d ∧ (er j).1 ≠ e := fun j => by
    have h := (mem_sdiff.mp (er j).2).2; simp only [mem_insert, mem_singleton, not_or] at h; exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
  have hr01' : (er 0).1 ≠ (er 1).1 := fun h => (by decide : (0 : Fin 2) ≠ 1) (er.injective (Subtype.ext h))
  refine r9_seven_cycle_from_vec
    (r9_inj7 hr01 (hfr 0).1.symm hr02 (hfr 1).1.symm (hfr 2).1.symm (hfr 3).1.symm
      (hfr 0).2.1.symm hr12 (hfr 1).2.1.symm (hfr 2).2.1.symm (hfr 3).2.1.symm
      (hfr 0).2.2 (hf_inj 0 1 (by decide)) (hf_inj 0 2 (by decide)) (hf_inj 0 3 (by decide))
      (hfr 1).2.2.symm (hfr 2).2.2.symm (hfr 3).2.2.symm
      (hf_inj 1 2 (by decide)) (hf_inj 1 3 (by decide)) (hf_inj 2 3 (by decide)))
    (r9_inj7 hab hac had hae (hr 0).1.symm (hr 1).1.symm
      hbc hbd hbe (hr 0).2.1.symm (hr 1).2.1.symm
      hcd hce (hr 0).2.2.1.symm (hr 1).2.2.1.symm
      hde (hr 0).2.2.2.1.symm (hr 1).2.2.2.1.symm
      (hr 0).2.2.2.2.symm (hr 1).2.2.2.2.symm hr01')
    h0a h0b h1b h1c (hf_full 0 _) (hf_full 0 _) h2d h2e (hf_full 1 _) (hf_full 1 _) (hf_full 2 _) (hf_full 2 _) (hf_full 3 _) (hf_full 3 _)

private lemma r9_bip7_shape_3P2 {A B : Type*} [Fintype B] [DecidableEq B] {H' : A → B → Prop}
    (hB : Fintype.card B = 7)
    {r0 r1 r2 : A} {f : Fin 4 → A}
    (hr01 : r0 ≠ r1) (hr02 : r0 ≠ r2) (hr12 : r1 ≠ r2)
    (hf_inj : ∀ i j : Fin 4, i ≠ j → f i ≠ f j)
    (hfr : ∀ j : Fin 4, f j ≠ r0 ∧ f j ≠ r1 ∧ f j ≠ r2)
    (hf_full : ∀ j : Fin 4, ∀ b : B, H' (f j) b)
    {a b c d e g : B}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e) (hag : a ≠ g)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e) (hbg : b ≠ g)
    (hcd : c ≠ d) (hce : c ≠ e) (hcg : c ≠ g)
    (hde : d ≠ e) (hdg : d ≠ g) (heg : e ≠ g)
    (h0a : H' r0 a) (h0b : H' r0 b) (h1c : H' r1 c) (h1d : H' r1 d) (h2e : H' r2 e) (h2g : H' r2 g) :
    HasBipCycle H' 7 := by
  let Rem : Finset B := univ \ {a, b, c, d, e, g}
  have hRemc : Rem.card = 1 := by
    have h6 : ({a, b, c, d, e, g} : Finset B).card = 6 := by
      rw [card_insert_of_notMem (by simp [hab, hac, had, hae, hag]),
          card_insert_of_notMem (by simp [hbc, hbd, hbe, hbg]),
          card_insert_of_notMem (by simp [hcd, hce, hcg]),
          card_insert_of_notMem (by simp [hde, hdg]), card_pair heg]
    have hsd := card_sdiff_add_card_eq_card (subset_univ ({a, b, c, d, e, g} : Finset B))
    rw [card_univ, hB, h6] at hsd; change Rem.card + 6 = 7 at hsd; omega
  obtain ⟨x0, hx0⟩ := card_pos.mp (by omega : 0 < Rem.card)
  have hx0' : x0 ≠ a ∧ x0 ≠ b ∧ x0 ≠ c ∧ x0 ≠ d ∧ x0 ≠ e ∧ x0 ≠ g := by
    have h := (mem_sdiff.mp hx0).2; simp only [mem_insert, mem_singleton, not_or] at h
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩
  refine r9_seven_cycle_from_vec
    (r9_inj7 (hfr 0).1.symm hr01 (hfr 1).1.symm hr02 (hfr 2).1.symm (hfr 3).1.symm
      (hfr 0).2.1 (hf_inj 0 1 (by decide)) (hfr 0).2.2 (hf_inj 0 2 (by decide)) (hf_inj 0 3 (by decide))
      (hfr 1).2.1.symm hr12 (hfr 2).2.1.symm (hfr 3).2.1.symm
      (hfr 1).2.2 (hf_inj 1 2 (by decide)) (hf_inj 1 3 (by decide))
      (hfr 2).2.2.symm (hfr 3).2.2.symm (hf_inj 2 3 (by decide)))
    (r9_inj7 hab hac had hae hag hx0'.1.symm
      hbc hbd hbe hbg hx0'.2.1.symm
      hcd hce hcg hx0'.2.2.1.symm
      hde hdg hx0'.2.2.2.1.symm
      heg hx0'.2.2.2.2.1.symm hx0'.2.2.2.2.2.symm)
    h0a h0b (hf_full 0 _) (hf_full 0 _) h1c h1d (hf_full 1 _) (hf_full 1 _) h2e h2g (hf_full 2 _) (hf_full 2 _) (hf_full 3 _) (hf_full 3 _)

/-- On `(P ⊕ Fin 2) × S` (`|P| = 5`, `|S| = 7`), if 4 rows `P \ {p_exc}` are full, `inr 0` sees `{u1, v1}`,
    `inr 1` sees `{u2, v2}` (`{u1, v1} ≠ {u2, v2}`), and `T = N(inl p_exc)` has `3 <= |T|` and is NOT equal to
    `{u1, v1} ∪ {u2, v2}` when they intersect, then `HasBipCycle H' 7`! -/
private lemma r9_bip_cycle_7_of_4_full_and_3_edges {P S : Finset V}
    (hP : P.card = 5) (hS : S.card = 7)
    {H' : (P ⊕ Fin 2) → S → Prop} {u1 v1 u2 v2 : S}
    (huv1 : u1 ≠ v1) (huv2 : u2 ≠ v2) (hne12 : ({u1, v1} : Finset S) ≠ {u2, v2})
    (h0u : H' (Sum.inr 0) u1) (h0v : H' (Sum.inr 0) v1)
    (h1u : H' (Sum.inr 1) u2) (h1v : H' (Sum.inr 1) v2)
    (p_exc : P) (hfull : ∀ p : P, p ≠ p_exc → ∀ s : S, H' (Sum.inl p) s)
    (hdeg3 : 3 ≤ (univ.filter (H' (Sum.inl p_exc))).card)
    (hnot_tri : ¬ (¬ Disjoint ({u1, v1} : Finset S) {u2, v2} ∧
      univ.filter (H' (Sum.inl p_exc)) = {u1, v1} ∪ {u2, v2})) :
    HasBipCycle H' 7 := by
  let P4 : Finset P := univ.erase p_exc
  have hP4c : P4.card = 4 := by rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_coe, hP]
  let ef : Fin 4 ≃ P4 := (P4.equivFinOfCardEq hP4c).symm
  let f (j : Fin 4) : P ⊕ Fin 2 := Sum.inl (ef j).1
  have hf_full : ∀ j : Fin 4, ∀ s : S, H' (f j) s := fun j s => hfull _ (mem_erase.mp (ef j).2).1 s
  have hf_inj : ∀ i j : Fin 4, i ≠ j → f i ≠ f j := fun i j hij h => hij (ef.injective (Subtype.ext (Sum.inl.inj h)))
  have hB7 : Fintype.card S = 7 := by rw [Fintype.card_coe, hS]
  let d0 : P ⊕ Fin 2 := Sum.inr 0; let d1 : P ⊕ Fin 2 := Sum.inr 1; let pe : P ⊕ Fin 2 := Sum.inl p_exc
  have hfr_d01p : ∀ j : Fin 4, f j ≠ d0 ∧ f j ≠ d1 ∧ f j ≠ pe := fun j =>
    ⟨fun h => by simp [f, d0] at h, fun h => by simp [f, d1] at h, fun h => (mem_erase.mp (ef j).2).1 (Sum.inl.inj h)⟩
  have hd01 : d0 ≠ d1 := fun h => (by decide : (0 : Fin 2) ≠ 1) (Sum.inr.inj h)
  have hd0p : d0 ≠ pe := fun h => by simp [d0, pe] at h
  have hd1p : d1 ≠ pe := fun h => by simp [d1, pe] at h
  let T : Finset S := univ.filter (H' pe)
  have hT3 : 3 ≤ T.card := hdeg3
  by_cases hdisj : Disjoint ({u1, v1} : Finset S) {u2, v2}
  · have hu1u2 : u1 ≠ u2 := fun h => Finset.disjoint_left.mp hdisj (mem_insert_self _ _) (h ▸ mem_insert_self _ _)
    have hu1v2 : u1 ≠ v2 := fun h => Finset.disjoint_left.mp hdisj (mem_insert_self _ _) (h ▸ mem_insert_of_mem (mem_singleton_self _))
    have hv1u2 : v1 ≠ u2 := fun h => Finset.disjoint_left.mp hdisj (mem_insert_of_mem (mem_singleton_self _)) (h ▸ mem_insert_self _ _)
    have hv1v2 : v1 ≠ v2 := fun h => Finset.disjoint_left.mp hdisj (mem_insert_of_mem (mem_singleton_self _)) (h ▸ mem_insert_of_mem (mem_singleton_self _))
    -- Helper: if `w1 ∈ {a, b}` and `w2 ∈ {c, d}` (both in `T`), build `P_4`!
    have hlink_both : ∀ (a b c d : S) (rA rB : P ⊕ Fin 2),
        rA ≠ rB → rA ≠ pe → rB ≠ pe → (∀ j : Fin 4, f j ≠ rA ∧ f j ≠ rB ∧ f j ≠ pe) →
        a ≠ b → c ≠ d → a ≠ c → a ≠ d → b ≠ c → b ≠ d →
        H' rA a → H' rA b → H' rB c → H' rB d → H' pe b → H' pe c → HasBipCycle H' 7 := by
      intro a b c d rA rB hrAB hrAp hrBp hfr' hab hcd hac had hbc hbd hAa hAb hBc hBd hpb hpc
      exact r9_bip7_shape_P4 hB7 hrAp hrAB hrBp.symm hf_inj (fun j => ⟨(hfr' j).1, (hfr' j).2.2, (hfr' j).2.1⟩) hf_full
        hab hac had hbc hbd hcd hAa hAb hpb hpc hBc hBd
    -- Helper: if `w1 ∈ {a, b}` and `w2 ∉ {a, b, c, d}`, build `P_3 + P_2`!
    have hlink_one : ∀ (a b c d z : S) (rA rB : P ⊕ Fin 2),
        rA ≠ rB → rA ≠ pe → rB ≠ pe → (∀ j : Fin 4, f j ≠ rA ∧ f j ≠ rB ∧ f j ≠ pe) →
        a ≠ b → c ≠ d → a ≠ c → a ≠ d → b ≠ c → b ≠ d →
        z ≠ a → z ≠ b → z ≠ c → z ≠ d →
        H' rA a → H' rA b → H' rB c → H' rB d → H' pe b → H' pe z → HasBipCycle H' 7 := by
      intro a b c d z rA rB hrAB hrAp hrBp hfr' hab hcd hac had hbc hbd hza hzb hzc hzd hAa hAb hBc hBd hpb hpz
      exact r9_bip7_shape_P3P2 hB7 hrAp hrAB hrBp.symm hf_inj (fun j => ⟨(hfr' j).1, (hfr' j).2.2, (hfr' j).2.1⟩) hf_full
        hab hza.symm hac had hzb.symm hbc hbd hzc hzd hcd hAa hAb hpb hpz hBc hBd
    by_cases hex1 : ∃ w1 ∈ T, w1 ∈ ({u1, v1} : Finset S)
    · obtain ⟨w1, hw1T, hw1_in⟩ := hex1
      have hT_out1 : (T \ {u1, v1}).Nonempty := card_pos.mp (by
        have h1 := card_sdiff_add_card_inter T ({u1, v1} : Finset S)
        have h2 := (card_le_card (inter_subset_right (s₁ := T) (s₂ := {u1, v1}))).trans (card_pair huv1).le; omega)
      obtain ⟨w2, hw2⟩ := hT_out1
      have hw2T : H' pe w2 := (mem_filter.mp (mem_sdiff.mp hw2).1).2
      have hw2_out1 : w2 ≠ u1 ∧ w2 ≠ v1 := by
        have h := (mem_sdiff.mp hw2).2; simp only [mem_insert, mem_singleton, not_or] at h; exact h
      have hw1H : H' pe w1 := (mem_filter.mp hw1T).2
      by_cases hw2_in2 : w2 ∈ ({u2, v2} : Finset S)
      · simp only [mem_insert, mem_singleton] at hw1_in hw2_in2
        rcases hw1_in with h1 | h1 <;> rcases hw2_in2 with h2 | h2
        · exact hlink_both v1 u1 u2 v2 d0 d1 hd01 hd0p hd1p hfr_d01p huv1.symm huv2 hv1u2 hv1v2 hu1u2 hu1v2 h0v h0u h1u h1v (h1 ▸ hw1H) (h2 ▸ hw2T)
        · exact hlink_both v1 u1 v2 u2 d0 d1 hd01 hd0p hd1p hfr_d01p huv1.symm huv2.symm hv1v2 hv1u2 hu1v2 hu1u2 h0v h0u h1v h1u (h1 ▸ hw1H) (h2 ▸ hw2T)
        · exact hlink_both u1 v1 u2 v2 d0 d1 hd01 hd0p hd1p hfr_d01p huv1 huv2 hu1u2 hu1v2 hv1u2 hv1v2 h0u h0v h1u h1v (h1 ▸ hw1H) (h2 ▸ hw2T)
        · exact hlink_both u1 v1 v2 u2 d0 d1 hd01 hd0p hd1p hfr_d01p huv1 huv2.symm hu1v2 hu1u2 hv1v2 hv1u2 h0u h0v h1v h1u (h1 ▸ hw1H) (h2 ▸ hw2T)
      · simp only [mem_insert, mem_singleton, not_or] at hw2_in2
        simp only [mem_insert, mem_singleton] at hw1_in
        rcases hw1_in with h1 | h1
        · exact hlink_one v1 u1 u2 v2 w2 d0 d1 hd01 hd0p hd1p hfr_d01p huv1.symm huv2 hv1u2 hv1v2 hu1u2 hu1v2 hw2_out1.2 hw2_out1.1 hw2_in2.1 hw2_in2.2 h0v h0u h1u h1v (h1 ▸ hw1H) hw2T
        · exact hlink_one u1 v1 u2 v2 w2 d0 d1 hd01 hd0p hd1p hfr_d01p huv1 huv2 hu1u2 hu1v2 hv1u2 hv1v2 hw2_out1.1 hw2_out1.2 hw2_in2.1 hw2_in2.2 h0u h0v h1u h1v (h1 ▸ hw1H) hw2T
    · push Not at hex1
      by_cases hex2 : ∃ w1 ∈ T, w1 ∈ ({u2, v2} : Finset S)
      · obtain ⟨w1, hw1T, hw1_in⟩ := hex2
        have hT_out2 : (T \ {u2, v2}).Nonempty := card_pos.mp (by
          have h1 := card_sdiff_add_card_inter T ({u2, v2} : Finset S)
          have h2 := (card_le_card (inter_subset_right (s₁ := T) (s₂ := {u2, v2}))).trans (card_pair huv2).le; omega)
        obtain ⟨w2, hw2⟩ := hT_out2
        have hw2T : H' pe w2 := (mem_filter.mp (mem_sdiff.mp hw2).1).2
        have hw2_out1 : w2 ≠ u1 ∧ w2 ≠ v1 := by
          have h := hex1 w2 (mem_sdiff.mp hw2).1; simp only [mem_insert, mem_singleton, not_or] at h; exact h
        have hw2_out2 : w2 ≠ u2 ∧ w2 ≠ v2 := by
          have h := (mem_sdiff.mp hw2).2; simp only [mem_insert, mem_singleton, not_or] at h; exact h
        have hw1H : H' pe w1 := (mem_filter.mp hw1T).2
        have hfr_d10p : ∀ j : Fin 4, f j ≠ d1 ∧ f j ≠ d0 ∧ f j ≠ pe := fun j => ⟨(hfr_d01p j).2.1, (hfr_d01p j).1, (hfr_d01p j).2.2⟩
        simp only [mem_insert, mem_singleton] at hw1_in
        rcases hw1_in with h1 | h1
        · exact hlink_one v2 u2 u1 v1 w2 d1 d0 hd01.symm hd1p hd0p hfr_d10p huv2.symm huv1 hu1v2.symm hv1v2.symm hu1u2.symm hv1u2.symm hw2_out2.2 hw2_out2.1 hw2_out1.1 hw2_out1.2 h1v h1u h0u h0v (h1 ▸ hw1H) hw2T
        · exact hlink_one u2 v2 u1 v1 w2 d1 d0 hd01.symm hd1p hd0p hfr_d10p huv2 huv1 hu1u2.symm hv1u2.symm hu1v2.symm hv1v2.symm hw2_out2.1 hw2_out2.2 hw2_out1.1 hw2_out1.2 h1u h1v h0u h0v (h1 ▸ hw1H) hw2T
      · push Not at hex2
        obtain ⟨w1, hw1, w2, hw2, hw12⟩ := one_lt_card.mp (by omega : 1 < T.card)
        have hw1_1 : w1 ≠ u1 ∧ w1 ≠ v1 := by have h := hex1 w1 hw1; simp only [mem_insert, mem_singleton, not_or] at h; exact h
        have hw1_2 : w1 ≠ u2 ∧ w1 ≠ v2 := by have h := hex2 w1 hw1; simp only [mem_insert, mem_singleton, not_or] at h; exact h
        have hw2_1 : w2 ≠ u1 ∧ w2 ≠ v1 := by have h := hex1 w2 hw2; simp only [mem_insert, mem_singleton, not_or] at h; exact h
        have hw2_2 : w2 ≠ u2 ∧ w2 ≠ v2 := by have h := hex2 w2 hw2; simp only [mem_insert, mem_singleton, not_or] at h; exact h
        exact r9_bip7_shape_3P2 hB7 hd01 hd0p hd1p hf_inj hfr_d01p hf_full
          huv1 hu1u2 hu1v2 hw1_1.1.symm hw2_1.1.symm hv1u2 hv1v2 hw1_1.2.symm hw2_1.2.symm
          huv2 hw1_2.1.symm hw2_2.1.symm hw1_2.2.symm hw2_2.2.symm hw12
          h0u h0v h1u h1v (mem_filter.mp hw1).2 (mem_filter.mp hw2).2
  · -- `{u1, v1}` and `{u2, v2}` intersect at a unique vertex `m`: extract distinct `a, m, b`!
    rw [Finset.not_disjoint_iff] at hdisj
    obtain ⟨m, hm1, hm2⟩ := hdisj
    have htri : ∃ a b : S, a ≠ m ∧ m ≠ b ∧ a ≠ b ∧
        ({u1, v1} : Finset S) ∪ {u2, v2} = {a, m, b} ∧
        H' d0 a ∧ H' d0 m ∧ H' d1 m ∧ H' d1 b := by
      simp only [mem_insert, mem_singleton] at hm1 hm2
      rcases hm1 with h1 | h1 <;> rcases hm2 with h2 | h2
      · refine ⟨v1, v2, h1.symm ▸ huv1.symm, h2.symm ▸ huv2, fun h => hne12 (by rw [← h1, ← h2, h]), ?_, h0v, h1 ▸ h0u, h2 ▸ h1u, h1v⟩
        ext x; simp only [mem_union, mem_insert, mem_singleton]; rw [← h1, ← h2]; tauto
      · refine ⟨v1, u2, h1.symm ▸ huv1.symm, h2.symm ▸ huv2.symm, fun h => hne12 (by rw [← h1, ← h2, h]; exact pair_comm _ _), ?_, h0v, h1 ▸ h0u, h2 ▸ h1v, h1u⟩
        ext x; simp only [mem_union, mem_insert, mem_singleton]; rw [← h1, ← h2]; tauto
      · refine ⟨u1, v2, h1.symm ▸ huv1, h2.symm ▸ huv2, fun h => hne12 (by rw [← h1, ← h2, h]; exact pair_comm _ _), ?_, h0u, h1 ▸ h0v, h2 ▸ h1u, h1v⟩
        ext x; simp only [mem_union, mem_insert, mem_singleton]; rw [← h1, ← h2]; tauto
      · refine ⟨u1, u2, h1.symm ▸ huv1, h2.symm ▸ huv2.symm, fun h => hne12 (by rw [← h1, ← h2, h]), ?_, h0u, h1 ▸ h0v, h2 ▸ h1v, h1u⟩
        ext x; simp only [mem_union, mem_insert, mem_singleton]; rw [← h1, ← h2]; tauto
    obtain ⟨a, b, ham, hmb, hab, hunionEq, hda, hdm, h1m, h1b⟩ := htri
    have hT_ne_tri : T ≠ {a, m, b} := fun hEq => hnot_tri ⟨Finset.not_disjoint_iff.mpr ⟨m, hm1, hm2⟩, by rw [hunionEq]; exact hEq⟩
    have hex_z : ∃ z ∈ T, z ∉ ({a, m, b} : Finset S) := by
      by_contra hall; push Not at hall
      have hcard3 : ({a, m, b} : Finset S).card = 3 := by
        rw [card_insert_of_notMem (by simp [ham, hab]), card_pair hmb]
      exact hT_ne_tri (eq_of_subset_of_card_le hall (by rw [hcard3]; exact hdeg3))
    obtain ⟨z, hzT, hz_out⟩ := hex_z
    have hz_ne : z ≠ a ∧ z ≠ m ∧ z ≠ b := by simp only [mem_insert, mem_singleton, not_or] at hz_out; exact ⟨hz_out.1, hz_out.2.1, hz_out.2.2⟩
    have hzH : H' pe z := (mem_filter.mp hzT).2
    have hT_rem : ((T.erase m).erase z).Nonempty := card_pos.mp (by
      have h1 : T.card - 1 ≤ (T.erase m).card := by by_cases hmT : m ∈ T; rw [card_erase_of_mem hmT]; rw [erase_eq_of_notMem hmT]; omega
      have h2 : (T.erase m).card - 1 ≤ ((T.erase m).erase z).card := by
        rw [card_erase_of_mem (mem_erase.mpr ⟨hz_ne.2.1, hzT⟩)]
      omega)
    obtain ⟨w, hw⟩ := hT_rem
    have hwz : w ≠ z := (mem_erase.mp hw).1
    have hwm : w ≠ m := (mem_erase.mp (erase_subset _ _ hw)).1
    have hwH : H' pe w := (mem_filter.mp (erase_subset _ _ (erase_subset _ _ hw))).2
    by_cases hwa : w = a
    · exact r9_bip7_shape_P4 hB7 hd0p.symm hd1p.symm hd01 hf_inj
        (fun j => ⟨(hfr_d01p j).2.2, (hfr_d01p j).1, (hfr_d01p j).2.1⟩) hf_full
        hz_ne.1 hz_ne.2.1 hz_ne.2.2 ham hab hmb hzH (hwa ▸ hwH) hda hdm h1m h1b
    · by_cases hwb : w = b
      · exact r9_bip7_shape_P4 hB7 hd01 hd0p hd1p hf_inj hfr_d01p hf_full
          ham hab hz_ne.1.symm hmb hz_ne.2.1.symm hz_ne.2.2.symm hda hdm h1m h1b (hwb ▸ hwH) hzH
      · exact r9_bip7_shape_P3P2 hB7 hd01 hd0p hd1p hf_inj hfr_d01p hf_full
          ham hab hz_ne.1.symm (Ne.symm hwa) hmb hz_ne.2.1.symm hwm.symm hz_ne.2.2.symm (Ne.symm hwb) hwz.symm
          hda hdm h1m h1b hzH hwH

/-- **Red Ten-Path Lemma on `(H, P, Q)` (Paper line 932):**
    Works for ALL `7 <= H.card`! Any two distinct `u ≠ v ∈ H` have a red 10-edge path on `P × H`! -/
theorem red_ten_path_on_H {R B : SimpleGraph V} (hRB : Disjoint R B)
    {P Q H : Finset V} (hP : P.card = 5) (hQ : Q.card = 4) (hH : 7 ≤ H.card)
    (hPQ : Disjoint P Q) (hPH_disj : Disjoint P H) (hQH : Disjoint Q H)
    (hPH : ∀ p ∈ P, ∀ h ∈ H, R.Adj p h ∨ B.Adj p h)
    (hQmiss : ∀ q ∈ Q, (H.filter fun h => ¬ B.Adj q h).card ≤ 1)
    (hHdegQ : ∀ h ∈ H, 2 ≤ (Q.filter (B.Adj h)).card)
    (hPdegR : ∀ p ∈ P, 3 ≤ (H.filter (R.Adj p)).card)
    (hHdegP : ∀ h ∈ H, 2 ≤ (P.filter (R.Adj h)).card)
    (hnoB : ¬ (cycleGraph 12 ⊑ B))
    {u v : V} (hu : u ∈ H) (hv : v ∈ H) (huv : u ≠ v) :
    HasBipPath (fun (p : P) (a : H) => R.Adj p.1 a.1) 5 ⟨u, hu⟩ ⟨v, hv⟩ := by
  have hB_iff : ∀ p ∈ P, ∀ h ∈ H, B.Adj p h ↔ ¬ R.Adj p h := fun p hp h hh =>
    ⟨fun hB hR => hRB.le_bot (⟨hR, hB⟩ : (R ⊓ B).Adj p h), fun hR => (hPH p hp h hh).resolve_left hR⟩
  have hlift : ∀ (S : Finset V) (hSH : S ⊆ H) (huS : u ∈ S) (hvS : v ∈ S),
      HasBipPath (fun (p : P) (a : S) => R.Adj p.1 a.1) 5 ⟨u, huS⟩ ⟨v, hvS⟩ →
      HasBipPath (fun (p : P) (a : H) => R.Adj p.1 a.1) 5 ⟨u, hu⟩ ⟨v, hv⟩ := by
    intro S hSH huS hvS ⟨pxs, pys, hpxs, hpys, h0, h5, hadj⟩
    refine ⟨pxs, fun j => ⟨(pys j).1, hSH (pys j).2⟩, hpxs,
      fun a b h => hpys (Subtype.ext (congrArg (Subtype.val : H → V) h)),
      Subtype.ext (congrArg (Subtype.val : S → V) h0), Subtype.ext (congrArg (Subtype.val : S → V) h5), hadj⟩
  let Brows : Finset V := P.filter fun p => 2 ≤ (H.filter fun h => ¬ R.Adj p h).card
  by_cases hB1 : Brows.card ≤ 1
  · -- Type I: pick `p_exc ∈ P` so all 4 rows in `P.erase p_exc` miss `<= 1` of `H`!
    have hex_pexc : ∃ p_exc ∈ P, ∀ p ∈ P, p ≠ p_exc → (H.filter fun h => ¬ R.Adj p h).card ≤ 1 := by
      by_cases h0 : Brows.card = 0
      · obtain ⟨p0, hp0⟩ := card_pos.mp (by omega : 0 < P.card)
        exact ⟨p0, hp0, fun p hp _ => by
          by_contra hgt; have hm : p ∈ Brows := mem_filter.mpr ⟨hp, by omega⟩
          rw [card_eq_zero.mp h0] at hm; exact notMem_empty _ hm⟩
      · obtain ⟨p0, hp0Eq⟩ := card_eq_one.mp (by omega : Brows.card = 1)
        have hp0 : p0 ∈ P := (mem_filter.mp (hp0Eq.symm ▸ mem_singleton_self _)).1
        exact ⟨p0, hp0, fun p hp hne => by
          by_contra hgt; have hm : p ∈ Brows := mem_filter.mpr ⟨hp, by omega⟩
          rw [hp0Eq, mem_singleton] at hm; exact hne hm⟩
    obtain ⟨p_exc, hp_excP, hreg⟩ := hex_pexc
    obtain ⟨T3, hT3sub, hT3c⟩ := exists_subset_card_eq (hPdegR p_exc hp_excP)
    let Base : Finset V := insert u (insert v T3)
    have hBaseH : Base ⊆ H := insert_subset hu (insert_subset hv (hT3sub.trans (filter_subset _ _)))
    have hBaseLe5 : Base.card ≤ 5 := by
      calc Base.card ≤ (insert v T3).card + 1 := card_insert_le _ _
        _ ≤ T3.card + 2 := by have := card_insert_le v T3; omega
        _ = 5 := by omega
    have hrem : 6 - Base.card ≤ (H \ Base).card := by
      have hsd := card_sdiff_add_card_eq_card hBaseH; omega
    obtain ⟨Pad, hPad_sub, hPad_c⟩ := exists_subset_card_eq hrem
    let S : Finset V := Base ∪ Pad
    have hSH : S ⊆ H := union_subset hBaseH (hPad_sub.trans sdiff_subset)
    have hScard : S.card = 6 := by
      rw [card_union_of_disjoint (Finset.disjoint_left.mpr fun x hx1 hx2 => (mem_sdiff.mp (hPad_sub hx2)).2 hx1)]
      omega
    have huS : u ∈ S := mem_union_left _ (mem_insert_self _ _)
    have hvS : v ∈ S := mem_union_left _ (mem_insert_of_mem (mem_insert_self _ _))
    refine hlift S hSH huS hvS (bip_cycle_6_one_dummy_to_path hP (fun h => huv (congrArg Subtype.val h)) ?_)
    by_contra hno
    have hcardOpt : Fintype.card (Option P) = 6 := by rw [Fintype.card_option, Fintype.card_coe, hP]
    have hcardS : Fintype.card S = 6 := by rw [Fintype.card_coe, hScard]
    obtain ⟨H', hsub, hno', hcl⟩ := exists_maximal_bip_no_cycle (by decide) hcardOpt hcardS (r9Aug1 P R ⟨u, huS⟩ ⟨v, hvS⟩) hno
    -- Every `s : S` has `deg >= 2` in `H'`, and every `p ≠ p_exc` has `deg >= 5` in `H'`, so `5 + 2 = 7 > 6` fills all `p ≠ p_exc`!
    have hs_deg2 : ∀ s : S, 2 ≤ (univ.filter fun x : Option P => H' x s).card := fun s => by
      have hle : (P.filter (R.Adj s.1)).card ≤ (univ.filter fun x : Option P => H' x s).card :=
        card_le_card_of_injOn (fun p => if hp : p ∈ P then some ⟨p, hp⟩ else none)
          (fun p hp => by
            have hpP := (mem_filter.mp hp).1; have hRp := (mem_filter.mp hp).2
            dsimp only; rw [dite_eq_left hpP]; exact mem_filter.mpr ⟨mem_univ _, hsub _ _ hRp.symm⟩)
          (fun p1 hp1 p2 hp2 hEq => by
            dsimp only at hEq; rw [dite_eq_left (mem_filter.mp hp1).1, dite_eq_left (mem_filter.mp hp2).1] at hEq
            exact congrArg Subtype.val (Option.some.inj hEq))
      exact (hHdegP s.1 (hSH s.2)).trans hle
    have hfull : ∀ p : P, p ≠ ⟨p_exc, hp_excP⟩ → ∀ s : S, H' (some p) s := fun p hpne s => by
      by_contra hnot
      have hp5 : 5 ≤ (univ.filter (H' (some p))).card := by
        have hmiss : (univ.filter fun t : S => ¬ H' (some p) t).card ≤ 1 := by
          have hle : (univ.filter fun t : S => ¬ H' (some p) t).card ≤ (H.filter fun h => ¬ R.Adj p.1 h).card :=
            card_le_card_of_injOn Subtype.val
              (fun t ht => mem_filter.mpr ⟨hSH t.2, fun hR => (mem_filter.mp ht).2 (hsub _ _ hR)⟩)
              (fun _ _ _ _ h => Subtype.ext h)
          exact hle.trans (hreg p.1 p.2 fun h => hpne (Subtype.ext h))
        have hpart := Finset.card_filter_add_card_filter_not (s := (univ : Finset S)) (p := H' (some p))
        rw [card_univ, hcardS] at hpart; omega
      have h1 := hcl (some p) s hnot; have h2 := hs_deg2 s; omega
    have hdeg3 : 3 ≤ (univ.filter (H' (some ⟨p_exc, hp_excP⟩))).card := by
      have hle : T3.card ≤ (univ.filter (H' (some ⟨p_exc, hp_excP⟩))).card :=
        card_le_card_of_injOn (fun x => if hx : x ∈ S then ⟨x, hx⟩ else ⟨u, huS⟩)
          (fun x hx => by
            have hxS : x ∈ S := mem_union_left _ (mem_insert_of_mem (mem_insert_of_mem hx))
            dsimp only; rw [dite_eq_left hxS]
            exact mem_filter.mpr ⟨mem_univ _, hsub _ _ (mem_filter.mp (hT3sub hx)).2⟩)
          (fun x1 hx1 x2 hx2 hEq => by
            have h1 : x1 ∈ S := mem_union_left _ (mem_insert_of_mem (mem_insert_of_mem hx1))
            have h2 : x2 ∈ S := mem_union_left _ (mem_insert_of_mem (mem_insert_of_mem hx2))
            dsimp only at hEq; rw [dite_eq_left h1, dite_eq_left h2] at hEq
            exact congrArg Subtype.val hEq)
      omega
    exact hno' (r9_bip_cycle_6_of_4_full_and_1_deg3 hP hScard (fun h => huv (congrArg Subtype.val h))
      (hsub _ _ (Or.inl rfl)) (hsub _ _ (Or.inr rfl)) ⟨p_exc, hp_excP⟩ hfull hdeg3)
  · -- Type II: `2 <= Brows.card`, so every `p ∈ Brows` misses the SAME 2-set `{a0, b0} ⊆ H`!
    obtain ⟨p1, hp1B, p2, hp2B, hp12⟩ := one_lt_card.mp (by omega : 1 < Brows.card)
    have hp1P : p1 ∈ P := (mem_filter.mp hp1B).1; have hp2P : p2 ∈ P := (mem_filter.mp hp2B).1
    have hBdeg_eq : ∀ p ∈ P, H.filter (B.Adj p) = H.filter fun h => ¬ R.Adj p h := fun p hp => by
      ext h; simp only [mem_filter]; exact and_congr_right fun hh => hB_iff p hp h hh
    have hpair12 := blue_two_outside_deg2 hQ (by omega) hQH hQmiss hHdegQ hnoB hp12
      (Finset.disjoint_left.mp hPQ hp1P) (Finset.disjoint_left.mp hPH_disj hp1P)
      (Finset.disjoint_left.mp hPQ hp2P) (Finset.disjoint_left.mp hPH_disj hp2P)
      (by rw [hBdeg_eq p1 hp1P]; exact (mem_filter.mp hp1B).2)
      (by rw [hBdeg_eq p2 hp2P]; exact (mem_filter.mp hp2B).2)
    obtain ⟨a0, b0, hab0, hpair_eq⟩ := card_eq_two.mp hpair12.2
    have hallB : ∀ p ∈ Brows, (H.filter fun h => ¬ R.Adj p h) = {a0, b0} := fun p hpB => by
      have hpP := (mem_filter.mp hpB).1
      rw [← hBdeg_eq p hpP]
      by_cases hpp1 : p = p1
      · rw [hpp1, hpair_eq]
      · have h := blue_two_outside_deg2 hQ (by omega) hQH hQmiss hHdegQ hnoB hpp1
          (Finset.disjoint_left.mp hPQ hpP) (Finset.disjoint_left.mp hPH_disj hpP)
          (Finset.disjoint_left.mp hPQ hp1P) (Finset.disjoint_left.mp hPH_disj hp1P)
          (by rw [hBdeg_eq p hpP]; exact (mem_filter.mp hpB).2)
          (by rw [hBdeg_eq p1 hp1P]; exact (mem_filter.mp hp1B).2)
        rw [h.1, hpair_eq]
    by_cases huv_ab : ({u, v} : Finset V) = {a0, b0}
    · -- `{u, v} = {a0, b0}`: take ANY 6-subset `S ⊆ H` containing `{u, v}`; in `H'`, all 5 rows fill (`5+2=7`, `4+3=7`)!
      have hrem : 4 ≤ (H \ {u, v}).card := by
        have hsd := card_sdiff_add_card_eq_card (insert_subset hu (singleton_subset_iff.mpr hv))
        rw [card_pair huv] at hsd; omega
      obtain ⟨Pad, hPad_sub, hPad_c⟩ := exists_subset_card_eq hrem
      let S : Finset V := {u, v} ∪ Pad
      have hSH : S ⊆ H := union_subset (insert_subset hu (singleton_subset_iff.mpr hv)) (hPad_sub.trans sdiff_subset)
      have hScard : S.card = 6 := by
        rw [card_union_of_disjoint (Finset.disjoint_left.mpr fun x hx1 hx2 => (mem_sdiff.mp (hPad_sub hx2)).2 hx1),
            card_pair huv, hPad_c]
      have huS : u ∈ S := mem_union_left _ (mem_insert_self _ _)
      have hvS : v ∈ S := mem_union_left _ (mem_insert_of_mem (mem_singleton_self _))
      refine hlift S hSH huS hvS (bip_cycle_6_one_dummy_to_path hP (fun h => huv (congrArg Subtype.val h)) ?_)
      by_contra hno
      have hcardOpt : Fintype.card (Option P) = 6 := by rw [Fintype.card_option, Fintype.card_coe, hP]
      have hcardS : Fintype.card S = 6 := by rw [Fintype.card_coe, hScard]
      obtain ⟨H', hsub, hno', hcl⟩ := exists_maximal_bip_no_cycle (by decide) hcardOpt hcardS (r9Aug1 P R ⟨u, huS⟩ ⟨v, hvS⟩) hno
      have hs_deg2 : ∀ s : S, 2 ≤ (univ.filter fun x : Option P => H' x s).card := fun s => by
        have hle : (P.filter (R.Adj s.1)).card ≤ (univ.filter fun x : Option P => H' x s).card :=
          card_le_card_of_injOn (fun p => if hp : p ∈ P then some ⟨p, hp⟩ else none)
            (fun p hp => by dsimp only; rw [dite_eq_left (mem_filter.mp hp).1]; exact mem_filter.mpr ⟨mem_univ _, hsub _ _ (mem_filter.mp hp).2.symm⟩)
            (fun p1 hp1 p2 hp2 hEq => by dsimp only at hEq; rw [dite_eq_left (mem_filter.mp hp1).1, dite_eq_left (mem_filter.mp hp2).1] at hEq; exact congrArg Subtype.val (Option.some.inj hEq))
        exact (hHdegP s.1 (hSH s.2)).trans hle
      have h_uv_deg3 : ∀ s : S, (s = ⟨u, huS⟩ ∨ s = ⟨v, hvS⟩) → 3 ≤ (univ.filter fun x : Option P => H' x s).card := fun s hs => by
        have hle : (P.filter (R.Adj s.1)).card ≤ ((univ.filter fun x : Option P => H' x s).erase none).card :=
          card_le_card_of_injOn (fun p => if hp : p ∈ P then some ⟨p, hp⟩ else none)
            (fun p hp => by dsimp only; rw [dite_eq_left (mem_filter.mp hp).1]; exact mem_erase.mpr ⟨by simp, mem_filter.mpr ⟨mem_univ _, hsub _ _ (mem_filter.mp hp).2.symm⟩⟩)
            (fun p1 hp1 p2 hp2 hEq => by dsimp only at hEq; rw [dite_eq_left (mem_filter.mp hp1).1, dite_eq_left (mem_filter.mp hp2).1] at hEq; exact congrArg Subtype.val (Option.some.inj hEq))
        have hnone_in : none ∈ univ.filter fun x : Option P => H' x s := mem_filter.mpr ⟨mem_univ _, hsub _ _ hs⟩
        rw [card_erase_of_mem hnone_in] at hle
        have h2 := hHdegP s.1 (hSH s.2); have hpos : 0 < (univ.filter fun x : Option P => H' x s).card := card_pos.mpr ⟨none, hnone_in⟩
        omega
      have hfull_all : ∀ p : P, ∀ s : S, H' (some p) s := fun p s => by
        by_contra hnot
        by_cases hpB : p.1 ∈ Brows
        · have hs_in : s.1 ∈ ({u, v} : Finset V) := by
            have hmiss : ¬ R.Adj p.1 s.1 := fun hR => hnot (hsub _ _ hR)
            have hm : s.1 ∈ H.filter fun h => ¬ R.Adj p.1 h := mem_filter.mpr ⟨hSH s.2, hmiss⟩
            rw [hallB p.1 hpB, ← huv_ab] at hm; exact hm
          have hp4 : 4 ≤ (univ.filter (H' (some p))).card := by
            have hmiss : (univ.filter fun t : S => ¬ H' (some p) t).card ≤ 2 := by
              have hle : (univ.filter fun t : S => ¬ H' (some p) t).card ≤ (H.filter fun h => ¬ R.Adj p.1 h).card :=
                card_le_card_of_injOn Subtype.val (fun t ht => mem_filter.mpr ⟨hSH t.2, fun hR => (mem_filter.mp ht).2 (hsub _ _ hR)⟩) (fun _ _ _ _ h => Subtype.ext h)
              rw [hallB p.1 hpB, card_pair hab0] at hle; exact hle
            have hpart := Finset.card_filter_add_card_filter_not (s := (univ : Finset S)) (p := H' (some p))
            rw [card_univ, hcardS] at hpart; omega
          have hs3 : 3 ≤ (univ.filter fun x : Option P => H' x s).card :=
            h_uv_deg3 s (by simp only [mem_insert, mem_singleton] at hs_in; rcases hs_in with h | h; exact Or.inl (Subtype.ext h); exact Or.inr (Subtype.ext h))
          have := hcl (some p) s hnot; omega
        · have hp_le1 : (H.filter fun h => ¬ R.Adj p.1 h).card ≤ 1 := by
            by_contra hgt; exact hpB (mem_filter.mpr ⟨p.2, by omega⟩)
          have hp5 : 5 ≤ (univ.filter (H' (some p))).card := by
            have hmiss : (univ.filter fun t : S => ¬ H' (some p) t).card ≤ 1 := by
              have hle : (univ.filter fun t : S => ¬ H' (some p) t).card ≤ (H.filter fun h => ¬ R.Adj p.1 h).card :=
                card_le_card_of_injOn Subtype.val (fun t ht => mem_filter.mpr ⟨hSH t.2, fun hR => (mem_filter.mp ht).2 (hsub _ _ hR)⟩) (fun _ _ _ _ h => Subtype.ext h)
              exact hle.trans hp_le1
            have hpart := Finset.card_filter_add_card_filter_not (s := (univ : Finset S)) (p := H' (some p))
            rw [card_univ, hcardS] at hpart; omega
          have := hcl (some p) s hnot; have := hs_deg2 s; omega
      exact hno' (r9_bip_cycle_6_of_4_full_and_1_deg3 hP hScard (fun h => huv (congrArg Subtype.val h))
        (hsub _ _ (Or.inl rfl)) (hsub _ _ (Or.inr rfl)) ⟨p1, hp1P⟩ (fun p _ s => hfull_all p s)
        (by rw [filter_true_of_mem (fun s _ => hfull_all ⟨p1, hp1P⟩ s), card_univ, hcardS]; omega))
    · -- `{u, v} ≠ {a0, b0}`: pick `x_drop ∈ {a0, b0} \ {u, v}`, take `S ⊆ H.erase x_drop` of size 6 containing `{u, v}`!
      have hex_drop : ∃ x_drop : V, x_drop ∈ ({a0, b0} : Finset V) ∧ x_drop ∉ ({u, v} : Finset V) := by
        by_contra hall; push Not at hall
        exact huv_ab (eq_of_subset_of_card_le hall (by rw [card_pair hab0, card_pair huv])).symm
      obtain ⟨x_drop, hx_ab, hx_notuv⟩ := hex_drop
      have hx_inH : x_drop ∈ H := by
        have hm : x_drop ∈ H.filter (B.Adj p1) := hpair_eq.symm ▸ hx_ab
        exact (mem_filter.mp hm).1
      have hrem : 4 ≤ ((H.erase x_drop) \ {u, v}).card := by
        have huv_sub : ({u, v} : Finset V) ⊆ H.erase x_drop := by
          intro x hx; refine mem_erase.mpr ⟨fun h => hx_notuv (h ▸ hx), ?_⟩
          simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
        have hsd := card_sdiff_add_card_eq_card huv_sub
        rw [card_erase_of_mem hx_inH, card_pair huv] at hsd; omega
      obtain ⟨Pad, hPad_sub, hPad_c⟩ := exists_subset_card_eq hrem
      let S : Finset V := {u, v} ∪ Pad
      have hS_sub_er : S ⊆ H.erase x_drop := union_subset
        (fun x hx => mem_erase.mpr ⟨fun h => hx_notuv (h ▸ hx), by simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption⟩)
        (hPad_sub.trans sdiff_subset)
      have hSH : S ⊆ H := hS_sub_er.trans (erase_subset _ _)
      have hScard : S.card = 6 := by
        rw [card_union_of_disjoint (Finset.disjoint_left.mpr fun x hx1 hx2 => (mem_sdiff.mp (hPad_sub hx2)).2 hx1),
            card_pair huv, hPad_c]
      have huS : u ∈ S := mem_union_left _ (mem_insert_self _ _)
      have hvS : v ∈ S := mem_union_left _ (mem_insert_of_mem (mem_singleton_self _))
      refine hlift S hSH huS hvS (bip_cycle_6_one_dummy_to_path hP (fun h => huv (congrArg Subtype.val h)) ?_)
      by_contra hno
      have hcardOpt : Fintype.card (Option P) = 6 := by rw [Fintype.card_option, Fintype.card_coe, hP]
      have hcardS : Fintype.card S = 6 := by rw [Fintype.card_coe, hScard]
      obtain ⟨H', hsub, hno', hcl⟩ := exists_maximal_bip_no_cycle (by decide) hcardOpt hcardS (r9Aug1 P R ⟨u, huS⟩ ⟨v, hvS⟩) hno
      have hs_deg2 : ∀ s : S, 2 ≤ (univ.filter fun x : Option P => H' x s).card := fun s => by
        have hle : (P.filter (R.Adj s.1)).card ≤ (univ.filter fun x : Option P => H' x s).card :=
          card_le_card_of_injOn (fun p => if hp : p ∈ P then some ⟨p, hp⟩ else none)
            (fun p hp => by dsimp only; rw [dite_eq_left (mem_filter.mp hp).1]; exact mem_filter.mpr ⟨mem_univ _, hsub _ _ (mem_filter.mp hp).2.symm⟩)
            (fun p1 hp1 p2 hp2 hEq => by dsimp only at hEq; rw [dite_eq_left (mem_filter.mp hp1).1, dite_eq_left (mem_filter.mp hp2).1] at hEq; exact congrArg Subtype.val (Option.some.inj hEq))
        exact (hHdegP s.1 (hSH s.2)).trans hle
      have hfull_all : ∀ p : P, ∀ s : S, H' (some p) s := fun p s => by
        by_contra hnot
        have hp_miss1 : (S.filter fun h => ¬ R.Adj p.1 h).card ≤ 1 := by
          by_cases hpB : p.1 ∈ Brows
          · have hsub1 : (S.filter fun h => ¬ R.Adj p.1 h) ⊆ ({a0, b0} : Finset V).erase x_drop := by
              intro h hh; obtain ⟨hhS, hnR⟩ := mem_filter.mp hh
              have hne : h ≠ x_drop := (mem_erase.mp (hS_sub_er hhS)).1
              have hab_m : h ∈ ({a0, b0} : Finset V) := (hallB p.1 hpB) ▸ mem_filter.mpr ⟨hSH hhS, hnR⟩
              exact mem_erase.mpr ⟨hne, hab_m⟩
            exact (card_le_card hsub1).trans (by rw [card_erase_of_mem hx_ab, card_pair hab0])
          · have hle1 : (H.filter fun h => ¬ R.Adj p.1 h).card ≤ 1 := by
              by_contra hgt; exact hpB (mem_filter.mpr ⟨p.2, by omega⟩)
            exact (card_le_card fun h hh => mem_filter.mpr ⟨hSH (mem_filter.mp hh).1, (mem_filter.mp hh).2⟩).trans hle1
        have hp5 : 5 ≤ (univ.filter (H' (some p))).card := by
          have hmiss : (univ.filter fun t : S => ¬ H' (some p) t).card ≤ 1 := by
            have hle : (univ.filter fun t : S => ¬ H' (some p) t).card ≤ (S.filter fun h => ¬ R.Adj p.1 h).card :=
              card_le_card_of_injOn Subtype.val (fun t ht => mem_filter.mpr ⟨t.2, fun hR => (mem_filter.mp ht).2 (hsub _ _ hR)⟩) (fun _ _ _ _ h => Subtype.ext h)
            exact hle.trans hp_miss1
          have hpart := Finset.card_filter_add_card_filter_not (s := (univ : Finset S)) (p := H' (some p))
          rw [card_univ, hcardS] at hpart; omega
        have := hcl (some p) s hnot; have := hs_deg2 s; omega
      exact hno' (r9_bip_cycle_6_of_4_full_and_1_deg3 hP hScard (fun h => huv (congrArg Subtype.val h))
        (hsub _ _ (Or.inl rfl)) (hsub _ _ (Or.inr rfl)) ⟨p1, hp1P⟩ (fun p _ s => hfull_all p s)
        (by rw [filter_true_of_mem (fun s _ => hfull_all ⟨p1, hp1P⟩ s), card_univ, hcardS]; omega))

/-- Corollary: any outside vertex `z ∉ P ∪ H` has at most 1 red edge into `H`! -/
theorem red_outside_deg_le_one_on_H {R B : SimpleGraph V} (hRB : Disjoint R B)
    {P Q H : Finset V} (hP : P.card = 5) (hQ : Q.card = 4) (hH : 7 ≤ H.card)
    (hPQ : Disjoint P Q) (hPH_disj : Disjoint P H) (hQH : Disjoint Q H)
    (hPH : ∀ p ∈ P, ∀ h ∈ H, R.Adj p h ∨ B.Adj p h)
    (hQmiss : ∀ q ∈ Q, (H.filter fun h => ¬ B.Adj q h).card ≤ 1)
    (hHdegQ : ∀ h ∈ H, 2 ≤ (Q.filter (B.Adj h)).card)
    (hPdegR : ∀ p ∈ P, 3 ≤ (H.filter (R.Adj p)).card)
    (hHdegP : ∀ h ∈ H, 2 ≤ (P.filter (R.Adj h)).card)
    (hnoR : ¬ (cycleGraph 12 ⊑ R)) (hnoB : ¬ (cycleGraph 12 ⊑ B))
    {z : V} (hzP : z ∉ P) (hzH : z ∉ H) :
    (H.filter (R.Adj z)).card ≤ 1 := by
  by_contra hgt1
  obtain ⟨u, hu, v, hv, huv⟩ := one_lt_card.mp (by omega : 1 < (H.filter (R.Adj z)).card)
  exact hnoR (bipPath5_with_apex_c12 (mem_filter.mp hu).1 (mem_filter.mp hv).1 hPH_disj hzP hzH
    (red_ten_path_on_H hRB hP hQ hH hPQ hPH_disj hQH hPH hQmiss hHdegQ hPdegR hHdegP hnoB
      (mem_filter.mp hu).1 (mem_filter.mp hv).1 huv)
    (mem_filter.mp hu).2 (mem_filter.mp hv).2)

/-- Core two-dummy closure for Type I (`4` rows miss `<= 1` of `H`, `p_exc` has red neighbours `T_exc`):
    any two distinct red edges `e1, e2` inside `H` (`7 <= |H|`) either force `cycleGraph 12 ⊑ R` OR
    intersect AND have `e1 ∪ e2 = T_exc`! -/
private lemma red_two_edges_typeI {R : SimpleGraph V} {P H : Finset V}
    (hP : P.card = 5) (hH : 7 ≤ H.card) (hPH_disj : Disjoint P H)
    (hHdegP : ∀ h ∈ H, 2 ≤ (P.filter (R.Adj h)).card)
    (hnoR : ¬ (cycleGraph 12 ⊑ R))
    {p_exc : V} (hp_exc : p_exc ∈ P)
    (hreg : ∀ p ∈ P, p ≠ p_exc → (H.filter fun h => ¬ R.Adj p h).card ≤ 1)
    (hdeg3 : 3 ≤ (H.filter (R.Adj p_exc)).card)
    {u1 v1 u2 v2 : V} (hu1 : u1 ∈ H) (hv1 : v1 ∈ H) (hu2 : u2 ∈ H) (hv2 : v2 ∈ H)
    (hR1 : R.Adj u1 v1) (hR2 : R.Adj u2 v2) (hne12 : ({u1, v1} : Finset V) ≠ {u2, v2}) :
    ¬ Disjoint ({u1, v1} : Finset V) {u2, v2} ∧ H.filter (R.Adj p_exc) = {u1, v1} ∪ {u2, v2} := by
  by_contra hnot
  let T := H.filter (R.Adj p_exc)
  let E : Finset V := {u1, v1} ∪ {u2, v2}
  -- Choose a 3-subset `T3 ⊆ T` such that `¬ (¬ Disjoint {u1, v1} {u2, v2} ∧ T3 = E)` AND `|(E ∪ T3)| <= 7`!
  have hex_T3 : ∃ T3 : Finset V, T3 ⊆ T ∧ T3.card = 3 ∧ (E ∪ T3).card ≤ 7 ∧
      ¬ (¬ Disjoint ({u1, v1} : Finset V) {u2, v2} ∧ T3 = E) := by
    by_cases hdisj : Disjoint ({u1, v1} : Finset V) {u2, v2}
    · obtain ⟨T3, hT3s, hT3c⟩ := exists_subset_card_eq hdeg3
      have hEc : E.card ≤ 4 := (card_union_le _ _).trans (by rw [card_pair hR1.ne, card_pair hR2.ne])
      exact ⟨T3, hT3s, hT3c, (card_union_le _ _).trans (by omega), fun h => h.1 hdisj⟩
    · have hE3 : E.card = 3 := by
        rw [Finset.not_disjoint_iff] at hdisj; obtain ⟨m, hm1, hm2⟩ := hdisj
        have h1 := card_union_add_card_inter ({u1, v1} : Finset V) {u2, v2}
        have hinter_ge1 : 1 ≤ (({u1, v1} : Finset V) ∩ {u2, v2}).card := card_pos.mpr ⟨m, mem_inter.mpr ⟨hm1, hm2⟩⟩
        have hinter_le1 : (({u1, v1} : Finset V) ∩ {u2, v2}).card ≤ 1 := by
          by_contra hge2
          have hEq1 : ({u1, v1} : Finset V) ∩ {u2, v2} = {u1, v1} := eq_of_subset_of_card_le inter_subset_left (by rw [card_pair hR1.ne]; omega)
          have hEq2 : ({u1, v1} : Finset V) ∩ {u2, v2} = {u2, v2} := eq_of_subset_of_card_le inter_subset_right (by rw [card_pair hR2.ne]; omega)
          exact hne12 (hEq1.symm.trans hEq2)
        rw [card_pair hR1.ne, card_pair hR2.ne] at h1; change E.card + _ = _ at h1; omega
      have hT_ne_E : T ≠ E := fun hEq => hnot ⟨hdisj, hEq⟩
      have hex_z : ∃ z ∈ T, z ∉ E := by
        by_contra hall; push Not at hall
        exact hT_ne_E (eq_of_subset_of_card_le hall (by rw [hE3]; exact hdeg3))
      obtain ⟨z, hzT, hzE⟩ := hex_z
      obtain ⟨T2, hT2s, hT2c⟩ := exists_subset_card_eq (by rw [card_erase_of_mem hzT]; change 3 ≤ T.card at hdeg3; omega : 2 ≤ (T.erase z).card)
      let T3 := insert z T2
      have hT3s : T3 ⊆ T := insert_subset hzT (hT2s.trans (erase_subset _ _))
      have hT3c : T3.card = 3 := by rw [card_insert_of_notMem (fun h => (mem_erase.mp (hT2s h)).1 rfl), hT2c]
      refine ⟨T3, hT3s, hT3c, (card_union_le _ _).trans (by omega), fun h => hzE (h.2 ▸ mem_insert_self _ _)⟩
  obtain ⟨T3, hT3sub, hT3c, hET_le7, hnot_tri3⟩ := hex_T3
  have hET_H : E ∪ T3 ⊆ H := union_subset
    (union_subset (insert_subset hu1 (singleton_subset_iff.mpr hv1)) (insert_subset hu2 (singleton_subset_iff.mpr hv2)))
    (hT3sub.trans (filter_subset _ _))
  have hrem : 7 - (E ∪ T3).card ≤ (H \ (E ∪ T3)).card := by
    have hsd := card_sdiff_add_card_eq_card hET_H; omega
  obtain ⟨Pad, hPad_sub, hPad_c⟩ := exists_subset_card_eq hrem
  let S : Finset V := (E ∪ T3) ∪ Pad
  have hSH : S ⊆ H := union_subset hET_H (hPad_sub.trans sdiff_subset)
  have hScard : S.card = 7 := by
    rw [card_union_of_disjoint (Finset.disjoint_left.mpr fun x hx1 hx2 => (mem_sdiff.mp (hPad_sub hx2)).2 hx1)]
    omega
  have hu1S : u1 ∈ S := mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_insert_self _ _)))
  have hv1S : v1 ∈ S := mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_insert_of_mem (mem_singleton_self _))))
  have hu2S : u2 ∈ S := mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_insert_self _ _)))
  have hv2S : v2 ∈ S := mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_insert_of_mem (mem_singleton_self _))))
  apply hnoR
  refine bip_cycle_7_two_dummies_to_c12 hP (Disjoint.mono_right hSH hPH_disj) (u1 := ⟨u1, hu1S⟩) (v1 := ⟨v1, hv1S⟩)
    (u2 := ⟨u2, hu2S⟩) (v2 := ⟨v2, hv2S⟩) hR1 hR2 ?_
  by_contra hno
  have hcardSum : Fintype.card (P ⊕ Fin 2) = 7 := by rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_fin, hP]
  have hcardS : Fintype.card S = 7 := by rw [Fintype.card_coe, hScard]
  obtain ⟨H', hsub, hno', hcl⟩ := exists_maximal_bip_no_cycle (by decide) hcardSum hcardS
    (r9Aug2 P R ⟨u1, hu1S⟩ ⟨v1, hv1S⟩ ⟨u2, hu2S⟩ ⟨v2, hv2S⟩) hno
  have hs_deg2 : ∀ s : S, 2 ≤ (univ.filter fun x : P ⊕ Fin 2 => H' x s).card := fun s => by
    have hle : (P.filter (R.Adj s.1)).card ≤ (univ.filter fun x : P ⊕ Fin 2 => H' x s).card :=
      card_le_card_of_injOn (fun p => if hp : p ∈ P then Sum.inl ⟨p, hp⟩ else Sum.inr 0)
        (fun p hp => by dsimp only; rw [dite_eq_left (mem_filter.mp hp).1]; exact mem_filter.mpr ⟨mem_univ _, hsub _ _ (mem_filter.mp hp).2.symm⟩)
        (fun p1 hp1 p2 hp2 hEq => by dsimp only at hEq; rw [dite_eq_left (mem_filter.mp hp1).1, dite_eq_left (mem_filter.mp hp2).1] at hEq; exact congrArg Subtype.val (Sum.inl.inj hEq))
    exact (hHdegP s.1 (hSH s.2)).trans hle
  have hfull : ∀ p : P, p ≠ ⟨p_exc, hp_exc⟩ → ∀ s : S, H' (Sum.inl p) s := fun p hpne s => by
    by_contra hnot
    have hp6 : 6 ≤ (univ.filter (H' (Sum.inl p))).card := by
      have hmiss : (univ.filter fun t : S => ¬ H' (Sum.inl p) t).card ≤ 1 := by
        have hle : (univ.filter fun t : S => ¬ H' (Sum.inl p) t).card ≤ (H.filter fun h => ¬ R.Adj p.1 h).card :=
          card_le_card_of_injOn Subtype.val (fun t ht => mem_filter.mpr ⟨hSH t.2, fun hR => (mem_filter.mp ht).2 (hsub _ _ hR)⟩) (fun _ _ _ _ h => Subtype.ext h)
        exact hle.trans (hreg p.1 p.2 fun h => hpne (Subtype.ext h))
      have hpart := Finset.card_filter_add_card_filter_not (s := (univ : Finset S)) (p := H' (Sum.inl p))
      rw [card_univ, hcardS] at hpart; omega
    have := hcl (Sum.inl p) s hnot; have := hs_deg2 s; omega
  have hT3_in_H' : ∀ x ∈ T3, ∃ s : S, s.1 = x ∧ H' (Sum.inl ⟨p_exc, hp_exc⟩) s := fun x hx =>
    ⟨⟨x, mem_union_left _ (mem_union_right _ hx)⟩, rfl, hsub _ _ (mem_filter.mp (hT3sub hx)).2⟩
  have hdeg3' : 3 ≤ (univ.filter (H' (Sum.inl ⟨p_exc, hp_exc⟩))).card := by
    have hle : T3.card ≤ (univ.filter (H' (Sum.inl ⟨p_exc, hp_exc⟩))).card :=
      card_le_card_of_injOn (fun x => if hx : x ∈ S then ⟨x, hx⟩ else ⟨u1, hu1S⟩)
        (fun x hx => by
          have hxS : x ∈ S := mem_union_left _ (mem_union_right _ hx)
          dsimp only; rw [dite_eq_left hxS]; exact mem_filter.mpr ⟨mem_univ _, hsub _ _ (mem_filter.mp (hT3sub hx)).2⟩)
        (fun x1 hx1 x2 hx2 hEq => by
          dsimp only at hEq
          rw [dite_eq_left (mem_union_left _ (mem_union_right _ hx1)), dite_eq_left (mem_union_left _ (mem_union_right _ hx2))] at hEq
          exact congrArg Subtype.val hEq)
    omega
  have hne12S : ({(⟨u1, hu1S⟩ : S), ⟨v1, hv1S⟩} : Finset S) ≠ {⟨u2, hu2S⟩, ⟨v2, hv2S⟩} :=
    r9_pair_sub_ne hne12
  have hnot_tri' : ¬ (¬ Disjoint ({(⟨u1, hu1S⟩ : S), ⟨v1, hv1S⟩} : Finset S) {⟨u2, hu2S⟩, ⟨v2, hv2S⟩} ∧
      univ.filter (H' (Sum.inl ⟨p_exc, hp_exc⟩)) = {⟨u1, hu1S⟩, ⟨v1, hv1S⟩} ∪ {⟨u2, hu2S⟩, ⟨v2, hv2S⟩}) := by
    intro ⟨hnd, hEqS⟩
    apply hnot_tri3
    refine ⟨fun hdisjV => hnd (Finset.disjoint_left.mpr fun s hs1 hs2 =>
      Finset.disjoint_left.mp hdisjV
        (show s.1 ∈ ({u1, v1} : Finset V) by simp only [mem_insert, mem_singleton] at hs1 ⊢; rcases hs1 with h | h <;> (have hv := congrArg (Subtype.val : S → V) h; dsimp only at hv; rw [hv]; simp))
        (show s.1 ∈ ({u2, v2} : Finset V) by simp only [mem_insert, mem_singleton] at hs2 ⊢; rcases hs2 with h | h <;> (have hv := congrArg (Subtype.val : S → V) h; dsimp only at hv; rw [hv]; simp))), ?_⟩
    have hsub3 : T3 ⊆ E := fun x hx => by
      obtain ⟨s, rfl, hsH'⟩ := hT3_in_H' x hx
      have hsE : s ∈ ({(⟨u1, hu1S⟩ : S), ⟨v1, hv1S⟩} : Finset S) ∪ {⟨u2, hu2S⟩, ⟨v2, hv2S⟩} :=
        hEqS ▸ mem_filter.mpr ⟨mem_univ _, hsH'⟩
      simp only [mem_union, mem_insert, mem_singleton] at hsE
      rcases hsE with (h | h) | (h | h) <;>
        (have hv := congrArg (Subtype.val : S → V) h; dsimp only at hv; rw [hv]; simp [E])
    have hE3 : E.card ≤ 3 := by
      rw [Finset.not_disjoint_iff] at hnd; obtain ⟨m, hm1, hm2⟩ := hnd
      have h1 := card_union_add_card_inter ({u1, v1} : Finset V) {u2, v2}
      have hi : 1 ≤ (({u1, v1} : Finset V) ∩ {u2, v2}).card := card_pos.mpr ⟨m.1, mem_inter.mpr
        ⟨by simp only [mem_insert, mem_singleton] at hm1 ⊢; rcases hm1 with h | h <;> (have hv := congrArg (Subtype.val : S → V) h; dsimp only at hv; rw [hv]; simp),
         by simp only [mem_insert, mem_singleton] at hm2 ⊢; rcases hm2 with h | h <;> (have hv := congrArg (Subtype.val : S → V) h; dsimp only at hv; rw [hv]; simp)⟩⟩
      rw [card_pair hR1.ne, card_pair hR2.ne] at h1; change E.card + _ = _ at h1; omega
    exact eq_of_subset_of_card_le hsub3 (by omega)
  exact hno' (r9_bip_cycle_7_of_4_full_and_3_edges hP hScard (fun h => hR1.ne (congrArg Subtype.val h))
    (fun h => hR2.ne (congrArg Subtype.val h)) hne12S
    (hsub _ _ (Or.inl rfl)) (hsub _ _ (Or.inr rfl)) (hsub _ _ (Or.inl rfl)) (hsub _ _ (Or.inr rfl))
    ⟨p_exc, hp_exc⟩ hfull hdeg3' hnot_tri')

/-- Core two-dummy closure for Type II (`8 <= |H|`, every `p ∈ P` misses `<= 1` OR misses `{a0, b0}`):
    forces `edgeCountIn R H ≤ 1`! -/
private lemma red_internal_le_1_typeII {R : SimpleGraph V} {P H : Finset V}
    (hP : P.card = 5) (hH : 8 ≤ H.card) (hPH_disj : Disjoint P H)
    (hHdegP : ∀ h ∈ H, 2 ≤ (P.filter (R.Adj h)).card)
    (hnoR : ¬ (cycleGraph 12 ⊑ R))
    {a0 b0 : V} (ha0 : a0 ∈ H) (hb0 : b0 ∈ H) (hab0 : a0 ≠ b0)
    (hpair : ∀ p ∈ P, (H.filter fun h => ¬ R.Adj p h).card ≤ 1 ∨ (H.filter fun h => ¬ R.Adj p h) = {a0, b0}) :
    edgeCountIn R H ≤ 1 := by
  by_contra hgt1
  have hmul := two_mul_edgeCountIn R H
  have hge4 : 4 ≤ ((H ×ˢ H).filter fun p => R.Adj p.1 p.2).card := by change 4 ≤ orderedEdgesIn R H; omega
  obtain ⟨⟨u1, v1⟩, h1M⟩ := card_pos.mp (by omega : 0 < ((H ×ˢ H).filter fun p => R.Adj p.1 p.2).card)
  have h1P := mem_filter.mp h1M; dsimp only at h1P
  have hu1 : u1 ∈ H := (mem_product.mp h1P.1).1; have hv1 : v1 ∈ H := (mem_product.mp h1P.1).2; have hR1 : R.Adj u1 v1 := h1P.2
  have hsub2 : ({(u1, v1), (v1, u1)} : Finset (V × V)) ⊆ (H ×ˢ H).filter fun p => R.Adj p.1 p.2 := by
    intro p hp; simp only [mem_insert, mem_singleton] at hp; rcases hp with rfl | rfl
    · exact mem_filter.mpr ⟨mem_product.mpr ⟨hu1, hv1⟩, hR1⟩
    · exact mem_filter.mpr ⟨mem_product.mpr ⟨hv1, hu1⟩, hR1.symm⟩
  obtain ⟨⟨u2, v2⟩, h2M⟩ := card_pos.mp (by
    have hsd := card_sdiff_add_card_eq_card hsub2; have hle2 : ({(u1, v1), (v1, u1)} : Finset (V × V)).card ≤ 2 := card_le_two; omega
    : 0 < (((H ×ˢ H).filter fun p => R.Adj p.1 p.2) \ {(u1, v1), (v1, u1)}).card)
  have h2P := mem_filter.mp (mem_sdiff.mp h2M).1; dsimp only at h2P
  have hu2 : u2 ∈ H := (mem_product.mp h2P.1).1; have hv2 : v2 ∈ H := (mem_product.mp h2P.1).2; have hR2 : R.Adj u2 v2 := h2P.2
  have hne12 : ({u1, v1} : Finset V) ≠ {u2, v2} := fun hEq => by
    have hnot := (mem_sdiff.mp h2M).2; simp only [mem_insert, mem_singleton, not_or] at hnot
    have hu2in : u2 ∈ ({u1, v1} : Finset V) := hEq ▸ mem_insert_self _ _
    have hv2in : v2 ∈ ({u1, v1} : Finset V) := hEq ▸ mem_insert_of_mem (mem_singleton_self _)
    simp only [mem_insert, mem_singleton] at hu2in hv2in
    rcases hu2in with h1 | h1 <;> rcases hv2in with h2 | h2
    · exact hR2.ne (h1.trans h2.symm)
    · exact hnot.1 (Prod.ext h1 h2)
    · exact hnot.2 (Prod.ext h1 h2)
    · exact hR2.ne (h1.trans h2.symm)
  let E : Finset V := {u1, v1} ∪ {u2, v2}
  have hEH : E ⊆ H := union_subset (insert_subset hu1 (singleton_subset_iff.mpr hv1)) (insert_subset hu2 (singleton_subset_iff.mpr hv2))
  have hEc : E.card ≤ 4 := (card_union_le _ _).trans (by rw [card_pair hR1.ne, card_pair hR2.ne])
  obtain ⟨p0, hp0P⟩ := card_pos.mp (by omega : 0 < P.card)
  -- Helper: given `S ⊆ H` (`|S| = 7`, `E ⊆ S`) where `H'` has all 5 rows full -> `cycleGraph 12 ⊑ R`!
  have hclose_full : ∀ (S : Finset V) (hSH : S ⊆ H) (hSc : S.card = 7) (hES : E ⊆ S),
      (∀ (H' : (P ⊕ Fin 2) → S → Prop),
        (∀ a b, r9Aug2 P R ⟨u1, hES (mem_union_left _ (mem_insert_self _ _))⟩ ⟨v1, hES (mem_union_left _ (mem_insert_of_mem (mem_singleton_self _)))⟩
          ⟨u2, hES (mem_union_right _ (mem_insert_self _ _))⟩ ⟨v2, hES (mem_union_right _ (mem_insert_of_mem (mem_singleton_self _)))⟩ a b → H' a b) →
        (∀ a b, ¬ H' a b → (univ.filter (H' a)).card + (univ.filter fun x => H' x b).card ≤ 7) →
        ∀ p : P, ∀ s : S, H' (Sum.inl p) s) →
      False := by
    intro S hSH hSc hES hfill
    have hu1S : u1 ∈ S := hES (mem_union_left _ (mem_insert_self _ _))
    have hv1S : v1 ∈ S := hES (mem_union_left _ (mem_insert_of_mem (mem_singleton_self _)))
    have hu2S : u2 ∈ S := hES (mem_union_right _ (mem_insert_self _ _))
    have hv2S : v2 ∈ S := hES (mem_union_right _ (mem_insert_of_mem (mem_singleton_self _)))
    apply hnoR
    refine bip_cycle_7_two_dummies_to_c12 hP (Disjoint.mono_right hSH hPH_disj)
      (u1 := ⟨u1, hu1S⟩) (v1 := ⟨v1, hv1S⟩) (u2 := ⟨u2, hu2S⟩) (v2 := ⟨v2, hv2S⟩) hR1 hR2 ?_
    by_contra hno
    have hcardSum : Fintype.card (P ⊕ Fin 2) = 7 := by rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_fin, hP]
    have hcardS : Fintype.card S = 7 := by rw [Fintype.card_coe, hSc]
    obtain ⟨H', hsub, hno', hcl⟩ := exists_maximal_bip_no_cycle (by decide) hcardSum hcardS
      (r9Aug2 P R ⟨u1, hu1S⟩ ⟨v1, hv1S⟩ ⟨u2, hu2S⟩ ⟨v2, hv2S⟩) hno
    have hfull := hfill H' hsub hcl
    have hne12S : ({(⟨u1, hu1S⟩ : S), ⟨v1, hv1S⟩} : Finset S) ≠ {⟨u2, hu2S⟩, ⟨v2, hv2S⟩} :=
      r9_pair_sub_ne hne12
    have hnot_tri' : ¬ (¬ Disjoint ({(⟨u1, hu1S⟩ : S), ⟨v1, hv1S⟩} : Finset S) {⟨u2, hu2S⟩, ⟨v2, hv2S⟩} ∧
        univ.filter (H' (Sum.inl ⟨p0, hp0P⟩)) = {⟨u1, hu1S⟩, ⟨v1, hv1S⟩} ∪ {⟨u2, hu2S⟩, ⟨v2, hv2S⟩}) := by
      intro ⟨_, hEq⟩
      have h7 : (univ.filter (H' (Sum.inl ⟨p0, hp0P⟩))).card = 7 := by
        rw [filter_true_of_mem (fun s _ => hfull ⟨p0, hp0P⟩ s), card_univ, hcardS]
      have hle4 : (({(⟨u1, hu1S⟩ : S), ⟨v1, hv1S⟩} : Finset S) ∪ {⟨u2, hu2S⟩, ⟨v2, hv2S⟩}).card ≤ 4 :=
        (card_union_le _ _).trans (by have := card_le_two (a := (⟨u1, hu1S⟩ : S)) (b := ⟨v1, hv1S⟩); have := card_le_two (a := (⟨u2, hu2S⟩ : S)) (b := ⟨v2, hv2S⟩); omega)
      rw [hEq] at h7; omega
    exact hno' (r9_bip_cycle_7_of_4_full_and_3_edges hP hSc (fun h => hR1.ne (congrArg Subtype.val h))
      (fun h => hR2.ne (congrArg Subtype.val h)) hne12S
      (hsub _ _ (Or.inl rfl)) (hsub _ _ (Or.inr rfl)) (hsub _ _ (Or.inl rfl)) (hsub _ _ (Or.inr rfl))
      ⟨p0, hp0P⟩ (fun p _ s => hfull p s)
      (by rw [filter_true_of_mem (fun s _ => hfull ⟨p0, hp0P⟩ s), card_univ, hcardS]; omega) hnot_tri')
  by_cases hab_inE : a0 ∈ E ∧ b0 ∈ E
  · -- Take any 7-subset `S ⊆ H` containing `E`; both `a0, b0 ∈ E` have degree `>= 3` (including dummy contacts)!
    have hrem : 7 - E.card ≤ (H \ E).card := by have hsd := card_sdiff_add_card_eq_card hEH; omega
    obtain ⟨Pad, hPad_sub, hPad_c⟩ := exists_subset_card_eq hrem
    let S : Finset V := E ∪ Pad
    have hSH : S ⊆ H := union_subset hEH (hPad_sub.trans sdiff_subset)
    have hSc : S.card = 7 := by
      rw [card_union_of_disjoint (Finset.disjoint_left.mpr fun x hx1 hx2 => (mem_sdiff.mp (hPad_sub hx2)).2 hx1)]; omega
    refine hclose_full S hSH hSc subset_union_left fun H' hsub hcl p s => ?_
    by_contra hnot
    have hcardS : Fintype.card S = 7 := by rw [Fintype.card_coe, hSc]
    have hs_deg2 : 2 ≤ (univ.filter fun x : P ⊕ Fin 2 => H' x s).card := by
      have hle : (P.filter (R.Adj s.1)).card ≤ (univ.filter fun x : P ⊕ Fin 2 => H' x s).card :=
        card_le_card_of_injOn (fun q => if hq : q ∈ P then Sum.inl ⟨q, hq⟩ else Sum.inr 0)
          (fun q hq => by dsimp only; rw [dite_eq_left (mem_filter.mp hq).1]; exact mem_filter.mpr ⟨mem_univ _, hsub _ _ (mem_filter.mp hq).2.symm⟩)
          (fun q1 hq1 q2 hq2 hEq => by dsimp only at hEq; rw [dite_eq_left (mem_filter.mp hq1).1, dite_eq_left (mem_filter.mp hq2).1] at hEq; exact congrArg Subtype.val (Sum.inl.inj hEq))
      exact (hHdegP s.1 (hSH s.2)).trans hle
    rcases hpair p.1 p.2 with hle1 | hEq_ab
    · have hp6 : 6 ≤ (univ.filter (H' (Sum.inl p))).card := by
        have hmiss : (univ.filter fun t : S => ¬ H' (Sum.inl p) t).card ≤ 1 := by
          have hle : (univ.filter fun t : S => ¬ H' (Sum.inl p) t).card ≤ (H.filter fun h => ¬ R.Adj p.1 h).card :=
            card_le_card_of_injOn Subtype.val (fun t ht => mem_filter.mpr ⟨hSH t.2, fun hR => (mem_filter.mp ht).2 (hsub _ _ hR)⟩) (fun _ _ _ _ h => Subtype.ext h)
          exact hle.trans hle1
        have hpart := Finset.card_filter_add_card_filter_not (s := (univ : Finset S)) (p := H' (Sum.inl p))
        rw [card_univ, hcardS] at hpart; omega
      have := hcl (Sum.inl p) s hnot; omega
    · have hs_inE : s.1 ∈ E := by
        have hm : s.1 ∈ H.filter fun h => ¬ R.Adj p.1 h := mem_filter.mpr ⟨hSH s.2, fun hR => hnot (hsub _ _ hR)⟩
        rw [hEq_ab] at hm; simp only [mem_insert, mem_singleton] at hm
        rcases hm with rfl | rfl; exact hab_inE.1; exact hab_inE.2
      have hex_d : ∃ d : Fin 2, H' (Sum.inr d) s := by
        simp only [E, mem_union, mem_insert, mem_singleton] at hs_inE
        rcases hs_inE with (h | h) | (h | h)
        · exact ⟨0, hsub _ _ (Or.inl (Subtype.ext h))⟩
        · exact ⟨0, hsub _ _ (Or.inr (Subtype.ext h))⟩
        · exact ⟨1, hsub _ _ (Or.inl (Subtype.ext h))⟩
        · exact ⟨1, hsub _ _ (Or.inr (Subtype.ext h))⟩
      obtain ⟨d, hd⟩ := hex_d
      have hs3 : 3 ≤ (univ.filter fun x : P ⊕ Fin 2 => H' x s).card := by
        have hle : (P.filter (R.Adj s.1)).card ≤ ((univ.filter fun x : P ⊕ Fin 2 => H' x s).erase (Sum.inr d)).card :=
          card_le_card_of_injOn (fun q => if hq : q ∈ P then Sum.inl ⟨q, hq⟩ else Sum.inr d)
            (fun q hq => by dsimp only; rw [dite_eq_left (mem_filter.mp hq).1]; exact mem_erase.mpr ⟨by simp, mem_filter.mpr ⟨mem_univ _, hsub _ _ (mem_filter.mp hq).2.symm⟩⟩)
            (fun q1 hq1 q2 hq2 hEq => by dsimp only at hEq; rw [dite_eq_left (mem_filter.mp hq1).1, dite_eq_left (mem_filter.mp hq2).1] at hEq; exact congrArg Subtype.val (Sum.inl.inj hEq))
        have hdin : Sum.inr d ∈ univ.filter fun x : P ⊕ Fin 2 => H' x s := mem_filter.mpr ⟨mem_univ _, hd⟩
        rw [card_erase_of_mem hdin] at hle
        have h2 := hHdegP s.1 (hSH s.2); have hpos : 0 < (univ.filter fun x : P ⊕ Fin 2 => H' x s).card := card_pos.mpr ⟨Sum.inr d, hdin⟩
        omega
      have hp5 : 5 ≤ (univ.filter (H' (Sum.inl p))).card := by
        have hmiss : (univ.filter fun t : S => ¬ H' (Sum.inl p) t).card ≤ 2 := by
          have hle : (univ.filter fun t : S => ¬ H' (Sum.inl p) t).card ≤ (H.filter fun h => ¬ R.Adj p.1 h).card :=
            card_le_card_of_injOn Subtype.val (fun t ht => mem_filter.mpr ⟨hSH t.2, fun hR => (mem_filter.mp ht).2 (hsub _ _ hR)⟩) (fun _ _ _ _ h => Subtype.ext h)
          rw [hEq_ab, card_pair hab0] at hle; exact hle
        have hpart := Finset.card_filter_add_card_filter_not (s := (univ : Finset S)) (p := H' (Sum.inl p))
        rw [card_univ, hcardS] at hpart; omega
      have := hcl (Sum.inl p) s hnot; omega
  · -- Drop `x_drop ∈ {a0, b0} \ E`, take 7-subset `S ⊆ H.erase x_drop` containing `E`; all 5 rows miss `<= 1` on `S`!
    have hex_drop : ∃ x_drop ∈ ({a0, b0} : Finset V), x_drop ∉ E := by
      by_cases ha : a0 ∈ E
      · exact ⟨b0, mem_insert_of_mem (mem_singleton_self _), fun hb => hab_inE ⟨ha, hb⟩⟩
      · exact ⟨a0, mem_insert_self _ _, ha⟩
    obtain ⟨x_drop, hx_ab, hx_notE⟩ := hex_drop
    have hxH : x_drop ∈ H := by simp only [mem_insert, mem_singleton] at hx_ab; rcases hx_ab with rfl | rfl <;> assumption
    have hE_er : E ⊆ H.erase x_drop := fun x hx => mem_erase.mpr ⟨fun h => hx_notE (h ▸ hx), hEH hx⟩
    have hrem : 7 - E.card ≤ ((H.erase x_drop) \ E).card := by
      have hsd := card_sdiff_add_card_eq_card hE_er; rw [card_erase_of_mem hxH] at hsd; omega
    obtain ⟨Pad, hPad_sub, hPad_c⟩ := exists_subset_card_eq hrem
    let S : Finset V := E ∪ Pad
    have hS_er : S ⊆ H.erase x_drop := union_subset hE_er (hPad_sub.trans sdiff_subset)
    have hSH : S ⊆ H := hS_er.trans (erase_subset _ _)
    have hSc : S.card = 7 := by
      rw [card_union_of_disjoint (Finset.disjoint_left.mpr fun x hx1 hx2 => (mem_sdiff.mp (hPad_sub hx2)).2 hx1)]; omega
    refine hclose_full S hSH hSc subset_union_left fun H' hsub hcl p s => ?_
    by_contra hnot
    have hcardS : Fintype.card S = 7 := by rw [Fintype.card_coe, hSc]
    have hs_deg2 : 2 ≤ (univ.filter fun x : P ⊕ Fin 2 => H' x s).card := by
      have hle : (P.filter (R.Adj s.1)).card ≤ (univ.filter fun x : P ⊕ Fin 2 => H' x s).card :=
        card_le_card_of_injOn (fun q => if hq : q ∈ P then Sum.inl ⟨q, hq⟩ else Sum.inr 0)
          (fun q hq => by dsimp only; rw [dite_eq_left (mem_filter.mp hq).1]; exact mem_filter.mpr ⟨mem_univ _, hsub _ _ (mem_filter.mp hq).2.symm⟩)
          (fun q1 hq1 q2 hq2 hEq => by dsimp only at hEq; rw [dite_eq_left (mem_filter.mp hq1).1, dite_eq_left (mem_filter.mp hq2).1] at hEq; exact congrArg Subtype.val (Sum.inl.inj hEq))
      exact (hHdegP s.1 (hSH s.2)).trans hle
    have hp_miss1 : (S.filter fun h => ¬ R.Adj p.1 h).card ≤ 1 := by
      rcases hpair p.1 p.2 with hle1 | hEq_ab
      · exact (card_le_card fun h hh => mem_filter.mpr ⟨hSH (mem_filter.mp hh).1, (mem_filter.mp hh).2⟩).trans hle1
      · have hsub1 : (S.filter fun h => ¬ R.Adj p.1 h) ⊆ ({a0, b0} : Finset V).erase x_drop := fun h hh =>
          mem_erase.mpr ⟨(mem_erase.mp (hS_er (mem_filter.mp hh).1)).1, hEq_ab ▸ mem_filter.mpr ⟨hSH (mem_filter.mp hh).1, (mem_filter.mp hh).2⟩⟩
        exact (card_le_card hsub1).trans (by rw [card_erase_of_mem hx_ab, card_pair hab0])
    have hp6 : 6 ≤ (univ.filter (H' (Sum.inl p))).card := by
      have hmiss : (univ.filter fun t : S => ¬ H' (Sum.inl p) t).card ≤ 1 := by
        have hle : (univ.filter fun t : S => ¬ H' (Sum.inl p) t).card ≤ (S.filter fun h => ¬ R.Adj p.1 h).card :=
          card_le_card_of_injOn Subtype.val (fun t ht => mem_filter.mpr ⟨t.2, fun hR => (mem_filter.mp ht).2 (hsub _ _ hR)⟩) (fun _ _ _ _ h => Subtype.ext h)
        exact hle.trans hp_miss1
      have hpart := Finset.card_filter_add_card_filter_not (s := (univ : Finset S)) (p := H' (Sum.inl p))
      rw [card_univ, hcardS] at hpart; omega
    have := hcl (Sum.inl p) s hnot; omega

/-- **Red Internal Edge Bound (Paper line 932, general `8 <= |H|`):** `edgeCountIn R H ≤ 3`! -/
theorem red_internal_le_3 {R B : SimpleGraph V} (hRB : Disjoint R B)
    {P Q H : Finset V} (hP : P.card = 5) (hQ : Q.card = 4) (hH : 8 ≤ H.card)
    (hPQ : Disjoint P Q) (hPH_disj : Disjoint P H) (hQH : Disjoint Q H)
    (hPH : ∀ p ∈ P, ∀ h ∈ H, R.Adj p h ∨ B.Adj p h)
    (hQmiss : ∀ q ∈ Q, (H.filter fun h => ¬ B.Adj q h).card ≤ 1)
    (hHdegQ : ∀ h ∈ H, 2 ≤ (Q.filter (B.Adj h)).card)
    (hPdegR : ∀ p ∈ P, 3 ≤ (H.filter (R.Adj p)).card)
    (hHdegP : ∀ h ∈ H, 2 ≤ (P.filter (R.Adj h)).card)
    (hnoR : ¬ (cycleGraph 12 ⊑ R)) (hnoB : ¬ (cycleGraph 12 ⊑ B)) :
    edgeCountIn R H ≤ 3 := by
  have hB_iff : ∀ p ∈ P, ∀ h ∈ H, B.Adj p h ↔ ¬ R.Adj p h := fun p hp h hh =>
    ⟨fun hB hR => hRB.le_bot (⟨hR, hB⟩ : (R ⊓ B).Adj p h), fun hR => (hPH p hp h hh).resolve_left hR⟩
  let Brows : Finset V := P.filter fun p => 2 ≤ (H.filter fun h => ¬ R.Adj p h).card
  by_cases hB1 : Brows.card ≤ 1
  · have hex_pexc : ∃ p_exc ∈ P, ∀ p ∈ P, p ≠ p_exc → (H.filter fun h => ¬ R.Adj p h).card ≤ 1 := by
      by_cases h0 : Brows.card = 0
      · obtain ⟨p0, hp0⟩ := card_pos.mp (by omega : 0 < P.card)
        exact ⟨p0, hp0, fun p hp _ => by by_contra hgt; have hm : p ∈ Brows := mem_filter.mpr ⟨hp, by omega⟩; rw [card_eq_zero.mp h0] at hm; exact notMem_empty _ hm⟩
      · obtain ⟨p0, hp0Eq⟩ := card_eq_one.mp (by omega : Brows.card = 1)
        exact ⟨p0, (mem_filter.mp (hp0Eq.symm ▸ mem_singleton_self _)).1, fun p hp hne => by
          by_contra hgt; have hm : p ∈ Brows := mem_filter.mpr ⟨hp, by omega⟩; rw [hp0Eq, mem_singleton] at hm; exact hne hm⟩
    obtain ⟨p_exc, hp_excP, hreg⟩ := hex_pexc
    by_cases he1 : edgeCountIn R H ≤ 1
    · omega
    · -- Every edge `(x, y)` pairs with some distinct edge `(a, b)`, forcing `x, y ∈ T = H.filter (R.Adj p_exc)` AND `|T| = 3`!
      let T := H.filter (R.Adj p_exc)
      have hmul := two_mul_edgeCountIn R H
      have hge4 : 4 ≤ ((H ×ˢ H).filter fun p => R.Adj p.1 p.2).card := by change 4 ≤ orderedEdgesIn R H; omega
      have hsubT : ((H ×ˢ H).filter fun p => R.Adj p.1 p.2) ⊆ (T ×ˢ T).filter fun p => R.Adj p.1 p.2 := by
        intro ⟨x, y⟩ hxy
        have hxyP := mem_filter.mp hxy; dsimp only at hxyP
        have hx : x ∈ H := (mem_product.mp hxyP.1).1; have hy : y ∈ H := (mem_product.mp hxyP.1).2; have hRxy : R.Adj x y := hxyP.2
        have hsub2 : ({(x, y), (y, x)} : Finset (V × V)) ⊆ (H ×ˢ H).filter fun p => R.Adj p.1 p.2 := by
          intro p hp; simp only [mem_insert, mem_singleton] at hp; rcases hp with rfl | rfl
          · exact mem_filter.mpr ⟨mem_product.mpr ⟨hx, hy⟩, hRxy⟩
          · exact mem_filter.mpr ⟨mem_product.mpr ⟨hy, hx⟩, hRxy.symm⟩
        obtain ⟨⟨a, b⟩, habM⟩ := card_pos.mp (by
          have hsd := card_sdiff_add_card_eq_card hsub2; have hle2 : ({(x, y), (y, x)} : Finset (V × V)).card ≤ 2 := card_le_two; omega
          : 0 < (((H ×ˢ H).filter fun p => R.Adj p.1 p.2) \ {(x, y), (y, x)}).card)
        have habP := mem_filter.mp (mem_sdiff.mp habM).1; dsimp only at habP
        have ha : a ∈ H := (mem_product.mp habP.1).1; have hb : b ∈ H := (mem_product.mp habP.1).2; have hRab : R.Adj a b := habP.2
        have hne12 : ({x, y} : Finset V) ≠ {a, b} := fun hEq => by
          have hnot := (mem_sdiff.mp habM).2; simp only [mem_insert, mem_singleton, not_or] at hnot
          have hain : a ∈ ({x, y} : Finset V) := hEq ▸ mem_insert_self _ _
          have hbin : b ∈ ({x, y} : Finset V) := hEq ▸ mem_insert_of_mem (mem_singleton_self _)
          simp only [mem_insert, mem_singleton] at hain hbin
          rcases hain with h1 | h1 <;> rcases hbin with h2 | h2
          · exact hRab.ne (h1.trans h2.symm)
          · exact hnot.1 (Prod.ext h1 h2)
          · exact hnot.2 (Prod.ext h1 h2)
          · exact hRab.ne (h1.trans h2.symm)
        have hEqT := (red_two_edges_typeI hP (by omega) hPH_disj hHdegP hnoR hp_excP hreg (hPdegR p_exc hp_excP) hx hy ha hb hRxy hRab hne12).2
        refine mem_filter.mpr ⟨mem_product.mpr ⟨?_, ?_⟩, hRxy⟩
        · change x ∈ H.filter (R.Adj p_exc); rw [hEqT]; exact mem_union_left _ (mem_insert_self _ _)
        · change y ∈ H.filter (R.Adj p_exc); rw [hEqT]; exact mem_union_left _ (mem_insert_of_mem (mem_singleton_self _))
      -- Also `T.card = 3` (take any two distinct edges)!
      obtain ⟨⟨x, y⟩, hxy⟩ := card_pos.mp (by omega : 0 < ((H ×ˢ H).filter fun p => R.Adj p.1 p.2).card)
      have hxyP := mem_filter.mp hxy; dsimp only at hxyP
      have hx : x ∈ H := (mem_product.mp hxyP.1).1; have hy : y ∈ H := (mem_product.mp hxyP.1).2; have hRxy : R.Adj x y := hxyP.2
      have hsub2 : ({(x, y), (y, x)} : Finset (V × V)) ⊆ (H ×ˢ H).filter fun p => R.Adj p.1 p.2 := by
        intro p hp; simp only [mem_insert, mem_singleton] at hp; rcases hp with rfl | rfl
        · exact mem_filter.mpr ⟨mem_product.mpr ⟨hx, hy⟩, hRxy⟩
        · exact mem_filter.mpr ⟨mem_product.mpr ⟨hy, hx⟩, hRxy.symm⟩
      obtain ⟨⟨a, b⟩, habM⟩ := card_pos.mp (by
        have hsd := card_sdiff_add_card_eq_card hsub2; have hle2 : ({(x, y), (y, x)} : Finset (V × V)).card ≤ 2 := card_le_two; omega
        : 0 < (((H ×ˢ H).filter fun p => R.Adj p.1 p.2) \ {(x, y), (y, x)}).card)
      have habP := mem_filter.mp (mem_sdiff.mp habM).1; dsimp only at habP
      have ha : a ∈ H := (mem_product.mp habP.1).1; have hb : b ∈ H := (mem_product.mp habP.1).2; have hRab : R.Adj a b := habP.2
      have hne12 : ({x, y} : Finset V) ≠ {a, b} := fun hEq => by
        have hnot := (mem_sdiff.mp habM).2; simp only [mem_insert, mem_singleton, not_or] at hnot
        have hain : a ∈ ({x, y} : Finset V) := hEq ▸ mem_insert_self _ _
        have hbin : b ∈ ({x, y} : Finset V) := hEq ▸ mem_insert_of_mem (mem_singleton_self _)
        simp only [mem_insert, mem_singleton] at hain hbin
        rcases hain with h1 | h1 <;> rcases hbin with h2 | h2
        · exact hRab.ne (h1.trans h2.symm)
        · exact hnot.1 (Prod.ext h1 h2)
        · exact hnot.2 (Prod.ext h1 h2)
        · exact hRab.ne (h1.trans h2.symm)
      have htri := red_two_edges_typeI hP (by omega) hPH_disj hHdegP hnoR hp_excP hreg (hPdegR p_exc hp_excP) hx hy ha hb hRxy hRab hne12
      have hTc : T.card ≤ 3 := by
        rw [Finset.not_disjoint_iff] at htri; obtain ⟨⟨m, hm1, hm2⟩, hEqT⟩ := htri
        have h1 := card_union_add_card_inter ({x, y} : Finset V) {a, b}
        have hi : 1 ≤ (({x, y} : Finset V) ∩ {a, b}).card := card_pos.mpr ⟨m, mem_inter.mpr ⟨hm1, hm2⟩⟩
        rw [card_pair hRxy.ne, card_pair hRab.ne] at h1; change (H.filter (R.Adj p_exc)).card ≤ 3; rw [hEqT]; omega
      have h1 := two_mul_edgeCountIn R H; have h2 := two_mul_edgeCountIn R T
      have hle := card_le_card hsubT; change orderedEdgesIn R H ≤ orderedEdgesIn R T at hle
      have h3 := edgeCountIn_le_choose_two R T
      have h3' : T.card * (T.card - 1) ≤ 6 := by
        have hle2 : T.card - 1 ≤ 2 := by omega
        exact Nat.mul_le_mul hTc hle2
      omega
  · -- Type II: `edgeCountIn R H <= 1 <= 3`!
    obtain ⟨p1, hp1B, p2, hp2B, hp12⟩ := one_lt_card.mp (by omega : 1 < Brows.card)
    have hp1P : p1 ∈ P := (mem_filter.mp hp1B).1; have hp2P : p2 ∈ P := (mem_filter.mp hp2B).1
    have hBdeg_eq : ∀ p ∈ P, H.filter (B.Adj p) = H.filter fun h => ¬ R.Adj p h := fun p hp => by
      ext h; simp only [mem_filter]; exact and_congr_right fun hh => hB_iff p hp h hh
    have hpair12 := blue_two_outside_deg2 hQ (by omega) hQH hQmiss hHdegQ hnoB hp12
      (Finset.disjoint_left.mp hPQ hp1P) (Finset.disjoint_left.mp hPH_disj hp1P)
      (Finset.disjoint_left.mp hPQ hp2P) (Finset.disjoint_left.mp hPH_disj hp2P)
      (by rw [hBdeg_eq p1 hp1P]; exact (mem_filter.mp hp1B).2)
      (by rw [hBdeg_eq p2 hp2P]; exact (mem_filter.mp hp2B).2)
    obtain ⟨a0, b0, hab0, hpair_eq⟩ := card_eq_two.mp hpair12.2
    have ha0 : a0 ∈ H := (mem_filter.mp (hpair_eq.symm ▸ mem_insert_self _ _)).1
    have hb0 : b0 ∈ H := (mem_filter.mp (hpair_eq.symm ▸ mem_insert_of_mem (mem_singleton_self _))).1
    have h1 := red_internal_le_1_typeII hP hH hPH_disj hHdegP hnoR ha0 hb0 hab0 fun p hp => by
      by_cases hpB : p ∈ Brows
      · right; rw [← hBdeg_eq p hp]
        by_cases hpp1 : p = p1
        · rw [hpp1, hpair_eq]
        · have h := blue_two_outside_deg2 hQ (by omega) hQH hQmiss hHdegQ hnoB hpp1
            (Finset.disjoint_left.mp hPQ hp) (Finset.disjoint_left.mp hPH_disj hp)
            (Finset.disjoint_left.mp hPQ hp1P) (Finset.disjoint_left.mp hPH_disj hp1P)
            (by rw [hBdeg_eq p hp]; exact (mem_filter.mp hpB).2)
            (by rw [hBdeg_eq p1 hp1P]; exact (mem_filter.mp hp1B).2)
          rw [h.1, hpair_eq]
      · left; by_contra hgt; exact hpB (mem_filter.mpr ⟨hp, by omega⟩)
    omega

/-- **Stronger Red Bound (`<= 1`) when an outside label `z ∉ P ∪ Q ∪ H` has `>= 2` blue edges into `H` (`8 <= |H|`, Paper line 932).** -/
theorem red_internal_le_1_of_outside_blue2 {R B : SimpleGraph V} (hRB : Disjoint R B)
    {P Q H : Finset V} (hP : P.card = 5) (hQ : Q.card = 4) (hH : 8 ≤ H.card)
    (hPQ : Disjoint P Q) (hPH_disj : Disjoint P H) (hQH : Disjoint Q H)
    (hPH : ∀ p ∈ P, ∀ h ∈ H, R.Adj p h ∨ B.Adj p h)
    (hQmiss : ∀ q ∈ Q, (H.filter fun h => ¬ B.Adj q h).card ≤ 1)
    (hHdegQ : ∀ h ∈ H, 2 ≤ (Q.filter (B.Adj h)).card)
    (hHdegP : ∀ h ∈ H, 2 ≤ (P.filter (R.Adj h)).card)
    (hnoR : ¬ (cycleGraph 12 ⊑ R)) (hnoB : ¬ (cycleGraph 12 ⊑ B))
    {z : V} (hzP : z ∉ P) (hzQ : z ∉ Q) (hzH : z ∉ H)
    (hdz : 2 ≤ (H.filter (B.Adj z)).card) :
    edgeCountIn R H ≤ 1 := by
  have hB_iff : ∀ p ∈ P, ∀ h ∈ H, B.Adj p h ↔ ¬ R.Adj p h := fun p hp h hh =>
    ⟨fun hB hR => hRB.le_bot (⟨hR, hB⟩ : (R ⊓ B).Adj p h), fun hR => (hPH p hp h hh).resolve_left hR⟩
  have hBdeg_eq : ∀ p ∈ P, H.filter (B.Adj p) = H.filter fun h => ¬ R.Adj p h := fun p hp => by
    ext h; simp only [mem_filter]; exact and_congr_right fun hh => hB_iff p hp h hh
  by_cases hex2 : ∃ p1 ∈ P, 2 ≤ (H.filter fun h => ¬ R.Adj p1 h).card
  · obtain ⟨p1, hp1P, hp1_2⟩ := hex2
    have hp1z : p1 ≠ z := fun h => hzP (h ▸ hp1P)
    have hpair1 := blue_two_outside_deg2 hQ (by omega) hQH hQmiss hHdegQ hnoB
      hp1z (Finset.disjoint_left.mp hPQ hp1P) (Finset.disjoint_left.mp hPH_disj hp1P)
      hzQ hzH (by rw [hBdeg_eq p1 hp1P]; exact hp1_2) hdz
    obtain ⟨a0, b0, hab0, hpair_eq⟩ := card_eq_two.mp hpair1.2
    have ha0 : a0 ∈ H := (mem_filter.mp (hpair_eq.symm ▸ mem_insert_self _ _)).1
    have hb0 : b0 ∈ H := (mem_filter.mp (hpair_eq.symm ▸ mem_insert_of_mem (mem_singleton_self _))).1
    exact red_internal_le_1_typeII hP hH hPH_disj hHdegP hnoR ha0 hb0 hab0 fun p hp => by
      by_cases h2 : 2 ≤ (H.filter fun h => ¬ R.Adj p h).card
      · right; rw [← hBdeg_eq p hp]
        have hpz : p ≠ z := fun h => hzP (h ▸ hp)
        have h := blue_two_outside_deg2 hQ (by omega) hQH hQmiss hHdegQ hnoB
          hpz (Finset.disjoint_left.mp hPQ hp) (Finset.disjoint_left.mp hPH_disj hp)
          hzQ hzH (by rw [hBdeg_eq p hp]; exact h2) hdz
        rw [h.1, ← hpair1.1, hpair_eq]
      · left; omega
  · push Not at hex2
    obtain ⟨a0, ha0, b0, hb0, hab0⟩ := one_lt_card.mp (by omega : 1 < H.card)
    exact red_internal_le_1_typeII hP hH hPH_disj hHdegP hnoR ha0 hb0 hab0 fun p hp => Or.inl (by have := hex2 p hp; omega)

/-- **Stronger Red Bound (`<= 1`) at `7 <= |H|` when 4 rows of `P \ {p5}` miss `<= 1` and `p5` has `>= 4` red edges into `H`!**
    (Covers BOTH Ordinary `h = 7` where all 5 rows miss `<= 1` AND Split `h = 7` where 4 rows are full and `w` sees `>= 4`!) -/
theorem red_internal_le_1_of_4_reg_and_deg4 {R : SimpleGraph V} {P H : Finset V}
    (hP : P.card = 5) (hH : 7 ≤ H.card) (hPH_disj : Disjoint P H)
    (hHdegP : ∀ h ∈ H, 2 ≤ (P.filter (R.Adj h)).card)
    (hnoR : ¬ (cycleGraph 12 ⊑ R))
    {p5 : V} (hp5 : p5 ∈ P)
    (hreg : ∀ p ∈ P, p ≠ p5 → (H.filter fun h => ¬ R.Adj p h).card ≤ 1)
    (hdeg4 : 4 ≤ (H.filter (R.Adj p5)).card) :
    edgeCountIn R H ≤ 1 := by
  by_contra hgt1
  have hmul := two_mul_edgeCountIn R H
  have hge4 : 4 ≤ ((H ×ˢ H).filter fun p => R.Adj p.1 p.2).card := by change 4 ≤ orderedEdgesIn R H; omega
  obtain ⟨⟨u1, v1⟩, h1M⟩ := card_pos.mp (by omega : 0 < ((H ×ˢ H).filter fun p => R.Adj p.1 p.2).card)
  have h1P := mem_filter.mp h1M; dsimp only at h1P
  have hu1 : u1 ∈ H := (mem_product.mp h1P.1).1; have hv1 : v1 ∈ H := (mem_product.mp h1P.1).2; have hR1 : R.Adj u1 v1 := h1P.2
  have hsub2 : ({(u1, v1), (v1, u1)} : Finset (V × V)) ⊆ (H ×ˢ H).filter fun p => R.Adj p.1 p.2 := by
    intro p hp; simp only [mem_insert, mem_singleton] at hp; rcases hp with rfl | rfl
    · exact mem_filter.mpr ⟨mem_product.mpr ⟨hu1, hv1⟩, hR1⟩
    · exact mem_filter.mpr ⟨mem_product.mpr ⟨hv1, hu1⟩, hR1.symm⟩
  obtain ⟨⟨u2, v2⟩, h2M⟩ := card_pos.mp (by
    have hsd := card_sdiff_add_card_eq_card hsub2; have hle2 : ({(u1, v1), (v1, u1)} : Finset (V × V)).card ≤ 2 := card_le_two; omega
    : 0 < (((H ×ˢ H).filter fun p => R.Adj p.1 p.2) \ {(u1, v1), (v1, u1)}).card)
  have h2P := mem_filter.mp (mem_sdiff.mp h2M).1; dsimp only at h2P
  have hu2 : u2 ∈ H := (mem_product.mp h2P.1).1; have hv2 : v2 ∈ H := (mem_product.mp h2P.1).2; have hR2 : R.Adj u2 v2 := h2P.2
  have hne12 : ({u1, v1} : Finset V) ≠ {u2, v2} := fun hEq => by
    have hnot := (mem_sdiff.mp h2M).2; simp only [mem_insert, mem_singleton, not_or] at hnot
    have hu2in : u2 ∈ ({u1, v1} : Finset V) := hEq ▸ mem_insert_self _ _
    have hv2in : v2 ∈ ({u1, v1} : Finset V) := hEq ▸ mem_insert_of_mem (mem_singleton_self _)
    simp only [mem_insert, mem_singleton] at hu2in hv2in
    rcases hu2in with h1 | h1 <;> rcases hv2in with h2 | h2
    · exact hR2.ne (h1.trans h2.symm)
    · exact hnot.1 (Prod.ext h1 h2)
    · exact hnot.2 (Prod.ext h1 h2)
    · exact hR2.ne (h1.trans h2.symm)
  have htri := red_two_edges_typeI hP hH hPH_disj hHdegP hnoR hp5 hreg (by omega) hu1 hv1 hu2 hv2 hR1 hR2 hne12
  rw [Finset.not_disjoint_iff] at htri; obtain ⟨⟨m, hm1, hm2⟩, hEqT⟩ := htri
  have h1 := card_union_add_card_inter ({u1, v1} : Finset V) {u2, v2}
  have hi : 1 ≤ (({u1, v1} : Finset V) ∩ {u2, v2}).card := card_pos.mpr ⟨m, mem_inter.mpr ⟨hm1, hm2⟩⟩
  rw [card_pair hR1.ne, card_pair hR2.ne] at h1; rw [hEqT] at hdeg4; omega

end PathAndForestRules

/-! ## Section 4: Counting Argument for `h >= 8` (Paper lines 934-943) -/

section CountingH8

variable {V : Type*} [DecidableEq V]

/-- Pairwise disjoint `R, B, G` covering all off-diagonal pairs of `S` partition `S.offDiag`. -/
private lemma three_color_edge_sum {R B G : SimpleGraph V}
    (hRB : Disjoint R B) (hRG : Disjoint R G) (hBG : Disjoint B G)
    {S : Finset V} (hcov : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → R.Adj u v ∨ B.Adj u v ∨ G.Adj u v) :
    2 * (edgeCountIn R S + edgeCountIn B S + edgeCountIn G S) = S.card * (S.card - 1) := by
  let ER := (S ×ˢ S).filter fun p => R.Adj p.1 p.2
  let EB := (S ×ˢ S).filter fun p => B.Adj p.1 p.2
  let EG := (S ×ˢ S).filter fun p => G.Adj p.1 p.2
  have hdRB : Disjoint ER EB := Finset.disjoint_left.mpr fun p h1 h2 =>
    hRB.le_bot (⟨(mem_filter.mp h1).2, (mem_filter.mp h2).2⟩ : (R ⊓ B).Adj p.1 p.2)
  have hdRG : Disjoint ER EG := Finset.disjoint_left.mpr fun p h1 h2 =>
    hRG.le_bot (⟨(mem_filter.mp h1).2, (mem_filter.mp h2).2⟩ : (R ⊓ G).Adj p.1 p.2)
  have hdBG : Disjoint EB EG := Finset.disjoint_left.mpr fun p h1 h2 =>
    hBG.le_bot (⟨(mem_filter.mp h1).2, (mem_filter.mp h2).2⟩ : (B ⊓ G).Adj p.1 p.2)
  have hunion : (ER ∪ EB) ∪ EG = S.offDiag := by
    ext ⟨u, v⟩; simp only [ER, EB, EG, mem_union, mem_filter, mem_product, mem_offDiag]
    constructor
    · rintro ((⟨⟨hu, hv⟩, h⟩ | ⟨⟨hu, hv⟩, h⟩) | ⟨⟨hu, hv⟩, h⟩) <;> exact ⟨hu, hv, h.ne⟩
    · rintro ⟨hu, hv, huv⟩
      rcases hcov u hu v hv huv with h | h | h
      · exact Or.inl (Or.inl ⟨⟨hu, hv⟩, h⟩)
      · exact Or.inl (Or.inr ⟨⟨hu, hv⟩, h⟩)
      · exact Or.inr ⟨⟨hu, hv⟩, h⟩
  have hcard : ER.card + EB.card + EG.card = S.card * (S.card - 1) := by
    rw [← card_union_of_disjoint hdRB, ← card_union_of_disjoint (disjoint_union_left.mpr ⟨hdRG, hdBG⟩), hunion, offDiag_card]
    have hmul : S.card * S.card - S.card = S.card * (S.card - 1) := by rw [Nat.mul_sub_one]
    exact hmul
  have hR := two_mul_edgeCountIn R S; have hB := two_mul_edgeCountIn B S; have hG := two_mul_edgeCountIn G S
  change 2 * edgeCountIn R S = ER.card at hR
  change 2 * edgeCountIn B S = EB.card at hB
  change 2 * edgeCountIn G S = EG.card at hG
  omega

/-- Disjoint `R, B` have `2 * (e_R(S) + e_B(S)) <= |S| * (|S| - 1)`. -/
private lemma disjoint_two_edge_sum_le {R B : SimpleGraph V} (hRB : Disjoint R B) (S : Finset V) :
    2 * (edgeCountIn R S + edgeCountIn B S) ≤ S.card * (S.card - 1) := by
  let ER := (S ×ˢ S).filter fun p => R.Adj p.1 p.2
  let EB := (S ×ˢ S).filter fun p => B.Adj p.1 p.2
  have hdRB : Disjoint ER EB := Finset.disjoint_left.mpr fun p h1 h2 =>
    hRB.le_bot (⟨(mem_filter.mp h1).2, (mem_filter.mp h2).2⟩ : (R ⊓ B).Adj p.1 p.2)
  have hsub : ER ∪ EB ⊆ S.offDiag := fun p hp => by
    rcases mem_union.mp hp with h | h <;>
      exact mem_offDiag.mpr ⟨(mem_product.mp (mem_filter.mp h).1).1, (mem_product.mp (mem_filter.mp h).1).2, (mem_filter.mp h).2.ne⟩
  have hle := card_le_card hsub
  rw [card_union_of_disjoint hdRB, offDiag_card, ← Nat.mul_sub_one] at hle
  have hR := two_mul_edgeCountIn R S; have hB := two_mul_edgeCountIn B S
  change 2 * edgeCountIn R S = ER.card at hR; change 2 * edgeCountIn B S = EB.card at hB
  omega

/-- Helper for Subcase 2b of `counting_h_ge_8` (Paper line 940):
    `H` (`|H| = 8`) misses `<= 2` green edges internally, disjoint `Y4` (`|Y4| = 4`) has each `y ∈ Y4` green to `>= 6` of `H`
    -> `cycleGraph 12 ⊑ G` by ordinary Bondy-Chvatal closure on `H ∪ Y4`! -/
private lemma counting_case_h8_uexc4 {G : SimpleGraph V} {H Y4 : Finset V}
    (hH : H.card = 8) (hY4 : Y4.card = 4) (hdisj : Disjoint H Y4)
    (hH_miss2 : 26 ≤ edgeCountIn G H)
    (hY4_deg : ∀ y ∈ Y4, 6 ≤ degIn G H y) :
    cycleGraph 12 ⊑ G := by
  by_contra hnoG
  let W : Finset V := H ∪ Y4
  have hWc : W.card = 12 := by rw [card_union_of_disjoint hdisj, hH, hY4]
  let GW : SimpleGraph W := G.induce (W : Set V)
  have hnoGW : ¬ (cycleGraph 12 ⊑ GW) := fun h => by
    obtain ⟨v, hinj, hadj⟩ := (cycle_copy_iff_mod (by decide) GW).mp h
    exact hnoG ((cycle_copy_iff_mod (by decide) G).mpr ⟨fun i => (v i).1, fun a b hEq => hinj (Subtype.ext hEq), hadj⟩)
  have hcardW : Fintype.card W = 12 := by rw [Fintype.card_coe, hWc]
  obtain ⟨K, hle, hnoK, hcl⟩ := exists_maximal_no_ham_cycle (n := 12) (by decide) hcardW GW hnoGW
  -- Helper: relate `degIn G S w` to `degIn K univ ⟨w, _⟩` for `S ⊆ W`.
  have hdeg_ge : ∀ (w : W) (S : Finset V), S ⊆ W → degIn G S w.1 ≤ degIn K univ w := fun w S hSW => by
    unfold degIn
    refine card_le_card_of_injOn (fun x => if hx : x ∈ W then ⟨x, hx⟩ else w) ?_ ?_
    · intro x hx; have hxS := (mem_filter.mp hx).1; have hGx := (mem_filter.mp hx).2
      dsimp only; rw [dite_eq_left (hSW hxS)]; exact mem_filter.mpr ⟨mem_univ _, hle hGx⟩
    · intro x1 hx1 x2 hx2 hEq; dsimp only at hEq
      rw [dite_eq_left (hSW (mem_filter.mp hx1).1), dite_eq_left (hSW (mem_filter.mp hx2).1)] at hEq
      exact congrArg Subtype.val hEq
  -- Notice `H` misses `<= 2` undirected green edges (`28 - 26 = 2`), so `(H.offDiag.filter fun p => ¬ G.Adj p.1 p.2).card ≤ 4`!
  let MissH : Finset (V × V) := H.offDiag.filter fun p => ¬ G.Adj p.1 p.2
  have hMissH_le4 : MissH.card ≤ 4 := by
    have hG2 := two_mul_edgeCountIn G H
    have hpart := Finset.card_filter_add_card_filter_not (s := H.offDiag) (p := fun p : V × V => G.Adj p.1 p.2)
    have hEqG : (H.offDiag.filter fun p : V × V => G.Adj p.1 p.2).card = orderedEdgesIn G H := by
      unfold orderedEdgesIn; congr 1; ext p; simp only [mem_filter, mem_offDiag, mem_product]
      exact ⟨fun ⟨⟨h1, h2, _⟩, h⟩ => ⟨⟨h1, h2⟩, h⟩, fun ⟨⟨h1, h2⟩, h⟩ => ⟨⟨h1, h2, h.ne⟩, h⟩⟩
    rw [hEqG, offDiag_card, hH] at hpart; change orderedEdgesIn G H + MissH.card = 56 at hpart; omega
  have hdegH_miss : ∀ h ∈ H, degIn G H h + ((H.erase h).filter fun x => ¬ G.Adj h x).card = 7 := fun h hh => by
    have hpart := Finset.card_filter_add_card_filter_not (s := H.erase h) (p := G.Adj h)
    rw [card_erase_of_mem hh, hH] at hpart
    rw [← degIn_erase_self G H h]; exact hpart
  have hmiss_le2 : ∀ h ∈ H, ((H.erase h).filter fun x => ¬ G.Adj h x).card ≤ 2 := fun h hh => by
    have hinj1 : ((H.erase h).filter fun x => ¬ G.Adj h x).card ≤ (MissH.filter fun p => p.1 = h).card :=
      card_le_card_of_injOn (fun x => (h, x))
        (fun x hx => mem_filter.mpr ⟨mem_filter.mpr ⟨mem_offDiag.mpr ⟨hh, erase_subset _ _ (mem_filter.mp hx).1, (mem_erase.mp (mem_filter.mp hx).1).1.symm⟩, (mem_filter.mp hx).2⟩, rfl⟩)
        (fun _ _ _ _ hEq => (Prod.mk.inj hEq).2)
    have hinj2 : ((H.erase h).filter fun x => ¬ G.Adj h x).card ≤ (MissH.filter fun p => p.2 = h).card :=
      card_le_card_of_injOn (fun x => (x, h))
        (fun x hx => mem_filter.mpr ⟨mem_filter.mpr ⟨mem_offDiag.mpr ⟨erase_subset _ _ (mem_filter.mp hx).1, hh, (mem_erase.mp (mem_filter.mp hx).1).1⟩, fun hG => (mem_filter.mp hx).2 hG.symm⟩, rfl⟩)
        (fun _ _ _ _ hEq => (Prod.mk.inj hEq).1)
    have hd : Disjoint (MissH.filter fun p => p.1 = h) (MissH.filter fun p => p.2 = h) :=
      Finset.disjoint_left.mpr fun p h1 h2 => (mem_offDiag.mp (mem_filter.mp (mem_filter.mp h1).1).1).2.2 ((mem_filter.mp h1).2.trans (mem_filter.mp h2).2.symm)
    have hle := card_le_card (union_subset (filter_subset (fun p : V × V => p.1 = h) MissH) (filter_subset (fun p : V × V => p.2 = h) MissH))
    rw [card_union_of_disjoint hd] at hle; omega
  -- Every vertex of `W` has `deg_K w >= 6`!
  have hall_ge6 : ∀ w : W, 6 ≤ degIn K univ w := by
    intro w
    rcases mem_union.mp w.2 with hwH | hwY
    · by_contra hlt6
      have hdegH5 : degIn G H w.1 ≤ 5 := (hdeg_ge w H subset_union_left).trans (by omega)
      have hm_eq2 : ((H.erase w.1).filter fun x => ¬ G.Adj w.1 x).card = 2 := by
        have := hdegH_miss w.1 hwH; have := hmiss_le2 w.1 hwH; omega
      obtain ⟨a, b, hab, hmeq⟩ := card_eq_two.mp hm_eq2
      have haM : a ∈ (H.erase w.1).filter fun x => ¬ G.Adj w.1 x := hmeq.symm ▸ mem_insert_self _ _
      have hbM : b ∈ (H.erase w.1).filter fun x => ¬ G.Adj w.1 x := hmeq.symm ▸ mem_insert_of_mem (mem_singleton_self _)
      have haH : a ∈ H := erase_subset _ _ (mem_filter.mp haM).1; have haw : a ≠ w.1 := (mem_erase.mp (mem_filter.mp haM).1).1
      have hbH : b ∈ H := erase_subset _ _ (mem_filter.mp hbM).1; have hbw : b ≠ w.1 := (mem_erase.mp (mem_filter.mp hbM).1).1
      have hGwa : ¬ G.Adj w.1 a := (mem_filter.mp haM).2; have hGwb : ¬ G.Adj w.1 b := (mem_filter.mp hbM).2
      -- Those 4 ordered pairs `(w,a),(a,w),(w,b),(b,w)` exhaust ALL of `MissH`!
      have h4sub : ({(w.1, a), (a, w.1), (w.1, b), (b, w.1)} : Finset (V × V)) ⊆ MissH := by
        intro p hp; simp only [mem_insert, mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl
        · exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨hwH, haH, haw.symm⟩, hGwa⟩
        · exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨haH, hwH, haw⟩, fun h => hGwa h.symm⟩
        · exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨hwH, hbH, hbw.symm⟩, hGwb⟩
        · exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨hbH, hwH, hbw⟩, fun h => hGwb h.symm⟩
      have h4card : ({(w.1, a), (a, w.1), (w.1, b), (b, w.1)} : Finset (V × V)).card = 4 := by
        rw [card_insert_of_notMem (by simp [haw.symm, hbw.symm, hab]), card_insert_of_notMem (by simp [haw, hab]),
            card_pair (by simp [hbw.symm])]
      have hMiss_eq : MissH = {(w.1, a), (a, w.1), (w.1, b), (b, w.1)} :=
        (eq_of_subset_of_card_le h4sub (by omega)).symm
      -- Hence `degIn G H a = 6` and `degIn G H b = 6`!
      have ha_degH : degIn G H a = 6 := by
        have hm1 : ((H.erase a).filter fun x => ¬ G.Adj a x).card ≤ 1 := by
          have hsub1 : (H.erase a).filter (fun x => ¬ G.Adj a x) ⊆ {w.1} := fun x hx => by
            have hpm : (a, x) ∈ MissH := mem_filter.mpr ⟨mem_offDiag.mpr ⟨haH, erase_subset _ _ (mem_filter.mp hx).1, (mem_erase.mp (mem_filter.mp hx).1).1.symm⟩, (mem_filter.mp hx).2⟩
            rw [hMiss_eq] at hpm; simp only [mem_insert, mem_singleton, Prod.mk.injEq] at hpm
            rcases hpm with ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩
            · exact (haw h).elim
            · exact mem_singleton_self _
            · exact (haw h).elim
            · exact (hab h).elim
          exact (card_le_card hsub1).trans (by simp)
        have := hdegH_miss a haH; have : w.1 ∈ (H.erase a).filter fun x => ¬ G.Adj a x := mem_filter.mpr ⟨mem_erase.mpr ⟨haw.symm, hwH⟩, fun h => hGwa h.symm⟩
        have hpos := card_pos.mpr ⟨w.1, this⟩; omega
      have hb_degH : degIn G H b = 6 := by
        have hm1 : ((H.erase b).filter fun x => ¬ G.Adj b x).card ≤ 1 := by
          have hsub1 : (H.erase b).filter (fun x => ¬ G.Adj b x) ⊆ {w.1} := fun x hx => by
            have hpm : (b, x) ∈ MissH := mem_filter.mpr ⟨mem_offDiag.mpr ⟨hbH, erase_subset _ _ (mem_filter.mp hx).1, (mem_erase.mp (mem_filter.mp hx).1).1.symm⟩, (mem_filter.mp hx).2⟩
            rw [hMiss_eq] at hpm; simp only [mem_insert, mem_singleton, Prod.mk.injEq] at hpm
            rcases hpm with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩
            · exact (hbw h).elim
            · exact (hab.symm h).elim
            · exact (hbw h).elim
            · exact mem_singleton_self _
          exact (card_le_card hsub1).trans (by simp)
        have := hdegH_miss b hbH; have : w.1 ∈ (H.erase b).filter fun x => ¬ G.Adj b x := mem_filter.mpr ⟨mem_erase.mpr ⟨hbw.symm, hwH⟩, fun h => hGwb h.symm⟩
        have hpos := card_pos.mpr ⟨w.1, this⟩; omega
      -- Moreover `degIn G Y4 w.1 = 0`, because `degIn G H w.1 = 5` and `degIn K univ w <= 5`!
      have hw_Y4_0 : degIn G Y4 w.1 = 0 := by
        have hsum : degIn G H w.1 + degIn G Y4 w.1 = degIn G W w.1 := by
          unfold degIn; dsimp only [W]; rw [filter_union, card_union_of_disjoint (Finset.disjoint_left.mpr fun x h1 h2 =>
            Finset.disjoint_left.mp hdisj (mem_filter.mp h1).1 (mem_filter.mp h2).1)]
        have h5 : degIn G H w.1 = 5 := by have := hdegH_miss w.1 hwH; omega
        have := hdeg_ge w W (subset_refl W); omega
      -- Some `y0 ∈ Y4` must be green to `a` or `b` (else `y0` misses all 3 of `{w.1, a, b}`, so `degIn G H y0 <= 5 < 6`)!
      obtain ⟨y0, hy0Y⟩ := card_pos.mp (by omega : 0 < Y4.card)
      have hy0_ab : G.Adj a y0 ∨ G.Adj b y0 := by
        by_contra hno; push Not at hno
        have hw0 : ¬ G.Adj w.1 y0 := fun h => by
          have : y0 ∈ Y4.filter (G.Adj w.1) := mem_filter.mpr ⟨hy0Y, h⟩
          rw [card_eq_zero.mp hw_Y4_0] at this; exact notMem_empty _ this
        have hsub5 : H.filter (G.Adj y0) ⊆ H \ {w.1, a, b} := fun x hx => by
          refine mem_sdiff.mpr ⟨(mem_filter.mp hx).1, fun hm => ?_⟩
          simp only [mem_insert, mem_singleton] at hm
          rcases hm with rfl | rfl | rfl
          · exact hw0 (mem_filter.mp hx).2.symm
          · exact hno.1 (mem_filter.mp hx).2.symm
          · exact hno.2 (mem_filter.mp hx).2.symm
        have h3 : ({w.1, a, b} : Finset V).card = 3 := by rw [card_insert_of_notMem (by simp [haw.symm, hbw.symm]), card_pair hab]
        have hsd := card_sdiff_add_card_eq_card (insert_subset hwH (insert_subset haH (singleton_subset_iff.mpr hbH)))
        have hle := card_le_card hsub5; have h6 := hY4_deg y0 hy0Y; change 6 ≤ (H.filter (G.Adj y0)).card at h6; omega
      -- Now for whichever `c ∈ {a, b}` sees `y0`, `degIn K univ c >= 7`!
      have hclose_c : ∀ (c : V) (hcH : c ∈ H), c ≠ w.1 → ¬ G.Adj w.1 c → degIn G H c = 6 → G.Adj c y0 → False := by
        intro c hcH hcw hGwc hc6 hcy0
        let cw : W := ⟨c, mem_union_left _ hcH⟩
        have hcK7 : 7 ≤ degIn K univ cw := by
          have hsum : degIn G H c + degIn G Y4 c = degIn G W c := by
            unfold degIn; dsimp only [W]; rw [filter_union, card_union_of_disjoint (Finset.disjoint_left.mpr fun x h1 h2 =>
              Finset.disjoint_left.mp hdisj (mem_filter.mp h1).1 (mem_filter.mp h2).1)]
          have hy1 : 1 ≤ degIn G Y4 c := card_pos.mpr ⟨y0, mem_filter.mpr ⟨hy0Y, hcy0⟩⟩
          have hcw_le := hdeg_ge cw W (subset_refl W); change degIn G W c ≤ degIn K univ cw at hcw_le; omega
        have hwK5 : 5 ≤ degIn K univ w := by
          have h5 : degIn G H w.1 = 5 := by have := hdegH_miss w.1 hwH; omega
          exact h5.symm.le.trans (hdeg_ge w H subset_union_left)
        have hKwc : K.Adj w cw := by
          by_contra hnot; have := hcl w cw (fun h => hcw (congrArg Subtype.val h).symm) hnot; omega
        -- `w` ALREADY sees 5 vertices of `H` in `G` (none equal to `c`), PLUS `cw` in `K`, so `degIn K univ w >= 6`!
        have hwK6 : 6 ≤ degIn K univ w := by
          have h5 : degIn G H w.1 = 5 := by have := hdegH_miss w.1 hwH; omega
          have hle5 : (H.filter (G.Adj w.1)).card ≤ ((univ.filter (K.Adj w)).erase cw).card :=
            card_le_card_of_injOn (fun x => if hx : x ∈ W then ⟨x, hx⟩ else w)
              (fun x hx => by
                have hxH := (mem_filter.mp hx).1; have hGx := (mem_filter.mp hx).2
                dsimp only; rw [dite_eq_left (mem_union_left _ hxH)]
                exact mem_erase.mpr ⟨fun h => hGwc (by have hv := congrArg Subtype.val h; dsimp only [cw] at hv; rwa [hv] at hGx), mem_filter.mpr ⟨mem_univ _, hle hGx⟩⟩)
              (fun x1 hx1 x2 hx2 hEq => by
                dsimp only at hEq; rw [dite_eq_left (mem_union_left _ (mem_filter.mp hx1).1), dite_eq_left (mem_union_left _ (mem_filter.mp hx2).1)] at hEq
                exact congrArg Subtype.val hEq)
          have hcin : cw ∈ univ.filter (K.Adj w) := mem_filter.mpr ⟨mem_univ _, hKwc⟩
          rw [card_erase_of_mem hcin] at hle5
          have hpos : 0 < (univ.filter (K.Adj w)).card := card_pos.mpr ⟨cw, hcin⟩
          change degIn G H w.1 ≤ _ at hle5; change 6 ≤ (univ.filter (K.Adj w)).card; omega
        omega
      rcases hy0_ab with hay0 | hby0
      · exact hclose_c a haH haw hGwa ha_degH hay0
      · exact hclose_c b hbH hbw hGwb hb_degH hby0
    · exact (hY4_deg w.1 hwY).trans (hdeg_ge w H subset_union_left)
  exact hnoK (ordinary_ham_complete (n := 12) (by decide) hcardW fun u v huv => by
    by_contra hnot; have := hcl u v huv hnot; have := hall_ge6 u; have := hall_ge6 v; omega)

/-- Helper for Subcase 2c of `counting_h_ge_8` (Paper line 942):
    On `H × Z` (`|H| = 8, |Z| = 6`), if `Y_sub ⊆ Z` (`|Z \ Y_sub| <= 1`), every `y ∈ Y_sub` misses `<= 2` green edges to `H`,
    and every `z ∈ Z` misses `<= 4` green edges to `H`, then `cycleGraph 12 ⊑ G`! -/
private lemma counting_case_h8_bip {G : SimpleGraph V} {H Z Y_sub : Finset V}
    (hH : H.card = 8) (hZ : Z.card = 6) (hdisj : Disjoint H Z)
    (hYsub : Y_sub ⊆ Z) (hYexc : (Z \ Y_sub).card ≤ 1)
    (hYloss : ∀ y ∈ Y_sub, (H.filter fun h => ¬ G.Adj h y).card ≤ 2)
    (hZloss : ∀ z ∈ Z, (H.filter fun h => ¬ G.Adj h z).card ≤ 4) :
    cycleGraph 12 ⊑ G := by
  let lossH (h : V) : ℕ := (Z.filter fun z => ¬ G.Adj h z).card
  let lossZ (z : V) : ℕ := (H.filter fun h => ¬ G.Adj h z).card
  have hsum_eq : ∑ h ∈ H, lossH h = ∑ z ∈ Z, lossZ z := by
    simp_rw [lossH, lossZ, card_filter]; exact sum_comm
  have hL_le14 : ∑ h ∈ H, lossH h ≤ 14 := by
    rw [hsum_eq, ← sum_sdiff hYsub]
    have h1 : ∑ y ∈ Y_sub, lossZ y ≤ 2 * Y_sub.card :=
      (sum_le_sum fun y hy => hYloss y hy).trans (by rw [sum_const, smul_eq_mul]; omega)
    have h2 : ∑ z ∈ Z \ Y_sub, lossZ z ≤ 4 * (Z \ Y_sub).card :=
      (sum_le_sum fun z hz => hZloss z (sdiff_subset hz)).trans (by rw [sum_const, smul_eq_mul]; omega)
    have hsd := card_sdiff_add_card_eq_card hYsub; omega
  -- Pick `h1 ∈ H` maximizing `lossH`, then `h2 ∈ H.erase h1` maximizing `lossH`!
  obtain ⟨h1, hh1H, hh1_max⟩ := exists_max_image H lossH (card_pos.mp (by omega))
  obtain ⟨h2, hh2E, hh2_max⟩ := exists_max_image (H.erase h1) lossH (card_pos.mp (by rw [card_erase_of_mem hh1H, hH]; decide))
  have hh2H : h2 ∈ H := erase_subset _ _ hh2E; have hh21 : h2 ≠ h1 := (mem_erase.mp hh2E).1
  let H' : Finset V := (H.erase h1).erase h2
  have hH'sub : H' ⊆ H := (erase_subset _ _).trans (erase_subset _ _)
  have hH'card : H'.card = 6 := by rw [card_erase_of_mem hh2E, card_erase_of_mem hh1H, hH]
  have hH'_le4 : ∀ x ∈ H', lossH x ≤ 4 := fun x hx => by
    have hxH : x ∈ H := hH'sub hx
    have hx2 : x ≠ h2 := (mem_erase.mp hx).1; have hx1 : x ≠ h1 := (mem_erase.mp (erase_subset _ _ hx)).1
    have hsub3 : ({h1, h2, x} : Finset V) ⊆ H := insert_subset hh1H (insert_subset hh2H (singleton_subset_iff.mpr hxH))
    have hle := sum_le_sum_of_subset (f := lossH) hsub3
    rw [sum_insert (by simp [hh21.symm, hx1.symm]), sum_insert (by simp [hx2.symm]), sum_singleton] at hle
    have hle1 : lossH x ≤ lossH h1 := hh1_max x hxH
    have hle2 : lossH x ≤ lossH h2 := hh2_max x (erase_subset _ _ hx)
    omega
  by_contra hnoG
  have hno6 : ¬ HasBipCycle (fun (x : H') (z : Z) => G.Adj x.1 z.1) 6 := fun h =>
    hnoG (bip_cycle_to_cycleGraph (by decide) (Disjoint.mono_left hH'sub hdisj) h)
  have hcardH' : Fintype.card H' = 6 := by rw [Fintype.card_coe, hH'card]
  have hcardZ : Fintype.card Z = 6 := by rw [Fintype.card_coe, hZ]
  obtain ⟨K, hsub, hnoK, hcl⟩ := exists_maximal_bip_no_cycle (by decide) hcardH' hcardZ
    (fun (x : H') (z : Z) => G.Adj x.1 z.1) hno6
  have hmissK_x : ∀ x : H', (univ.filter fun z : Z => ¬ K x z).card ≤ lossH x.1 := fun x =>
    card_le_card_of_injOn Subtype.val (fun z hz => mem_filter.mpr ⟨z.2, fun hG => (mem_filter.mp hz).2 (hsub x z hG)⟩)
      (fun _ _ _ _ h => Subtype.ext h)
  have hmissK_z : ∀ z : Z, (univ.filter fun x : H' => ¬ K x z).card ≤ lossZ z.1 := fun z =>
    card_le_card_of_injOn Subtype.val (fun x hx => mem_filter.mpr ⟨hH'sub x.2, fun hG => (mem_filter.mp hx).2 (hsub x z hG)⟩)
      (fun _ _ _ _ h => Subtype.ext h)
  have hmiss_sum_ge6 : ∀ (x : H') (z : Z), ¬ K x z →
      6 ≤ (univ.filter fun z' : Z => ¬ K x z').card + (univ.filter fun x' : H' => ¬ K x' z).card := fun x z hnot => by
    have h1 := Finset.card_filter_add_card_filter_not (s := (univ : Finset Z)) (p := K x)
    have h2 := Finset.card_filter_add_card_filter_not (s := (univ : Finset H')) (p := fun x' => K x' z)
    rw [card_univ, hcardZ] at h1; rw [card_univ, hcardH'] at h2
    have h3 := hcl x z hnot; omega
  -- Step 1: Every `y ∈ Y_sub` is FULL to `H'` in `K`!
  have hY_full : ∀ (x : H') (z : Z), z.1 ∈ Y_sub → K x z := fun x z hzY => by
    by_contra hnot
    have hm_z_le2 : (univ.filter fun x' : H' => ¬ K x' z).card ≤ 2 := (hmissK_z z).trans (hYloss z.1 hzY)
    have hm_x_le4 : (univ.filter fun z' : Z => ¬ K x z').card ≤ 4 := (hmissK_x x).trans (hH'_le4 x.1 x.2)
    have hsum6 := hmiss_sum_ge6 x z hnot
    have hm_z_eq2 : (univ.filter fun x' : H' => ¬ K x' z).card = 2 := by omega
    obtain ⟨x1, x2, hx12, hxeq⟩ := card_eq_two.mp hm_z_eq2
    have hx1_mem : x1 ∈ (univ : Finset H').filter (fun x' => ¬ K x' z) := hxeq.symm ▸ mem_insert_self x1 {x2}
    have hx2_mem : x2 ∈ (univ : Finset H').filter (fun x' => ¬ K x' z) := hxeq.symm ▸ mem_insert_of_mem (mem_singleton_self x2)
    have hx1_not : ¬ K x1 z := (mem_filter.mp hx1_mem).2
    have hx2_not : ¬ K x2 z := (mem_filter.mp hx2_mem).2
    have h1ge4 : 4 ≤ lossH x1.1 := by have := hmiss_sum_ge6 x1 z hx1_not; have := hmissK_x x1; omega
    have h2ge4 : 4 ≤ lossH x2.1 := by have := hmiss_sum_ge6 x2 z hx2_not; have := hmissK_x x2; omega
    have hh1ge4 : 4 ≤ lossH h1 := h1ge4.trans (hh1_max x1.1 (hH'sub x1.2))
    have hh2ge4 : 4 ≤ lossH h2 := h1ge4.trans (hh2_max x1.1 (erase_subset _ _ x1.2))
    have hx1_ne1 : x1.1 ≠ h1 := (mem_erase.mp (erase_subset _ _ x1.2)).1
    have hx1_ne2 : x1.1 ≠ h2 := (mem_erase.mp x1.2).1
    have hx2_ne1 : x2.1 ≠ h1 := (mem_erase.mp (erase_subset _ _ x2.2)).1
    have hx2_ne2 : x2.1 ≠ h2 := (mem_erase.mp x2.2).1
    have hx12v : x1.1 ≠ x2.1 := fun h => hx12 (Subtype.ext h)
    have hsub4 : ({h1, h2, x1.1, x2.1} : Finset V) ⊆ H :=
      insert_subset hh1H (insert_subset hh2H (insert_subset (hH'sub x1.2) (singleton_subset_iff.mpr (hH'sub x2.2))))
    have hle := sum_le_sum_of_subset (f := lossH) hsub4
    rw [sum_insert (by simp [hh21.symm, hx1_ne1.symm, hx2_ne1.symm]),
        sum_insert (by simp [hx1_ne2.symm, hx2_ne2.symm]), sum_insert (by simp [hx12v]), sum_singleton] at hle
    omega
  -- Step 2: Every `x : H'` now misses `<= 1` vertex of `Z` in `K` (only `Z \ Y_sub`), and every `z : Z` misses `<= 4` (`1 + 4 = 5 < 6`)!
  exact hnoK (bip_ham_complete (by decide) hcardH' hcardZ fun x z => by
    by_contra hnot
    have hmx1 : (univ.filter fun z' : Z => ¬ K x z').card ≤ 1 := by
      have hle : (univ.filter fun z' : Z => ¬ K x z').card ≤ (Z \ Y_sub).card :=
        card_le_card_of_injOn Subtype.val
          (fun z' hz' => mem_sdiff.mpr ⟨z'.2, fun hy => (mem_filter.mp hz').2 (hY_full x z' hy)⟩)
          (fun _ _ _ _ h => Subtype.ext h)
      exact hle.trans hYexc
    have hmz4 : (univ.filter fun x' : H' => ¬ K x' z).card ≤ 4 := (hmissK_z z).trans (hZloss z.1 z.2)
    have := hmiss_sum_ge6 x z hnot; omega)

/-- **Counting Theorem for `h >= 8` (Section 3):**
    Given `(H, P, Q)` with `8 <= |H|`, `|H| + |Z| = 14`, `edgeCountIn G (H ∪ Z) <= 56`,
    red/blue hypotheses on `(H, P, Q)`, and `Y_sub ⊆ Z` (`|Z \ Y_sub| <= 1`) pairwise sharing
    a blue neighbour in `P`, forces `C_12` in `R`, `B`, or `G`! -/
theorem counting_h_ge_8 {R B G : SimpleGraph V}
    (hRB : Disjoint R B) (hRG : Disjoint R G) (hBG : Disjoint B G)
    {P Q H Z Y_sub : Finset V}
    (hP : P.card = 5) (hQ : Q.card = 4) (hH : 8 ≤ H.card) (hHZ_card : H.card + Z.card = 14)
    (hPQ : Disjoint P Q) (hPH_disj : Disjoint P H) (hPZ : Disjoint P Z)
    (hQH : Disjoint Q H) (hQZ : Disjoint Q Z) (hHZ_disj : Disjoint H Z)
    (hPH : ∀ p ∈ P, ∀ h ∈ H, R.Adj p h ∨ B.Adj p h)
    (hQmiss : ∀ q ∈ Q, (H.filter fun h => ¬ B.Adj q h).card ≤ 1)
    (hHdegQ : ∀ h ∈ H, 2 ≤ (Q.filter (B.Adj h)).card)
    (hPdegR : ∀ p ∈ P, 3 ≤ (H.filter (R.Adj p)).card)
    (hHdegP : ∀ h ∈ H, 2 ≤ (P.filter (R.Adj h)).card)
    (hcov : ∀ u ∈ H ∪ Z, ∀ v ∈ H ∪ Z, u ≠ v → R.Adj u v ∨ B.Adj u v ∨ G.Adj u v)
    (hG56 : edgeCountIn G (H ∪ Z) ≤ 56)
    (hYsub : Y_sub ⊆ Z) (hYexc : (Z \ Y_sub).card ≤ 1)
    (hshare : ∀ y1 ∈ Y_sub, ∀ y2 ∈ Y_sub, y1 ≠ y2 → ∃ p ∈ P, B.Adj p y1 ∧ B.Adj p y2) :
    cycleGraph 12 ⊑ R ∨ cycleGraph 12 ⊑ B ∨ cycleGraph 12 ⊑ G := by
  by_cases hR : cycleGraph 12 ⊑ R
  · exact Or.inl hR
  by_cases hB : cycleGraph 12 ⊑ B
  · exact Or.inr (Or.inl hB)
  by_cases hG : cycleGraph 12 ⊑ G
  · exact Or.inr (Or.inr hG)
  exfalso
  have hnoR : ¬ (cycleGraph 12 ⊑ R) := hR
  have hnoB : ¬ (cycleGraph 12 ⊑ B) := hB
  have hnoG : ¬ (cycleGraph 12 ⊑ G) := hG
  have hHZ14 : (H ∪ Z).card = 14 := by rw [card_union_of_disjoint hHZ_disj, hHZ_card]
  have hsum91 := three_color_edge_sum hRB hRG hBG hcov
  rw [hHZ14] at hsum91
  have hng35 : 35 ≤ edgeCountIn R (H ∪ Z) + edgeCountIn B (H ∪ Z) := by omega
  have hR_split := edgeCountIn_union_disjoint R hHZ_disj
  have hB_split := edgeCountIn_union_disjoint B hHZ_disj
  have hR_H3 : edgeCountIn R H ≤ 3 :=
    red_internal_le_3 hRB hP hQ hH hPQ hPH_disj hQH hPH hQmiss hHdegQ hPdegR hHdegP hnoR hnoB
  have hB_Hle : edgeCountIn B H ≤ H.card :=
    blue_internal_le_card hQ hH hQH hQmiss hHdegQ hnoB
  have hR_deg1 : ∀ z ∈ Z, degIn R H z ≤ 1 := fun z hz =>
    red_outside_deg_le_one_on_H hRB hP hQ (by omega) hPQ hPH_disj hQH hPH hQmiss hHdegQ hPdegR hHdegP hnoR hnoB
      (Finset.disjoint_right.mp hPZ hz) (Finset.disjoint_right.mp hHZ_disj hz)
  have hR_cross : crossEdges R H Z ≤ Z.card := by
    rw [crossEdges_comm, crossEdges_eq_sum_degIn]
    exact (sum_le_sum hR_deg1).trans (by simp)
  have hZ_rb := disjoint_two_edge_sum_le hRB Z
  -- Blue star property on `H × Y_sub`: if `y* ∈ Y_sub` has `2 <= degIn B H y*`, all other `y ∈ Y_sub` have `degIn B H y = 0`!
  have hY_no_disj : ∀ y1 ∈ Y_sub, ∀ y2 ∈ Y_sub, y1 ≠ y2 → ∀ h1 ∈ H, ∀ h2 ∈ H, h1 ≠ h2 → ¬ (B.Adj h1 y1 ∧ B.Adj h2 y2) := by
    intro y1 hy1 y2 hy2 hy12 h1 hh1 h2 hh2 hh12 ⟨hB1, hB2⟩
    exact blue_cross_no_two_disjoint hQ (by omega) hQH (Disjoint.mono_right hYsub hHZ_disj)
      (Disjoint.mono_right hYsub hQZ) hQmiss hHdegQ
      (fun a ha b hb hab => by
        obtain ⟨p, hpP, hpa, hpb⟩ := hshare a ha b hb hab
        exact ⟨p, Finset.disjoint_left.mp hPQ hpP, Finset.disjoint_left.mp hPH_disj hpP,
          Finset.disjoint_left.mp (Disjoint.mono_right hYsub hPZ) hpP, hpa, hpb⟩)
      hnoB hh1 hh2 hh12 hy1 hy2 hy12 hB1 hB2
  have hY_star_deg0 : ∀ y0 ∈ Y_sub, 2 ≤ degIn B H y0 → ∀ y ∈ Y_sub, y ≠ y0 → degIn B H y = 0 := by
    intro y0 hy0 hd2 y hy hyne
    unfold degIn; rw [card_eq_zero, filter_eq_empty_iff]
    intro h2 hh2 hByh2
    obtain ⟨h1, hh1⟩ := card_pos.mp (by
      have h1 : (H.filter (B.Adj y0)).card - 1 ≤ ((H.filter (B.Adj y0)).erase h2).card := by
        by_cases hm : h2 ∈ H.filter (B.Adj y0); rw [card_erase_of_mem hm]; rw [erase_eq_of_notMem hm]; omega
      change 2 ≤ (H.filter (B.Adj y0)).card at hd2; omega : 0 < ((H.filter (B.Adj y0)).erase h2).card)
    exact hY_no_disj y0 hy0 y hy hyne.symm h1 (mem_filter.mp (erase_subset _ _ hh1)).1 h2 hh2
      (mem_erase.mp hh1).1 ⟨(mem_filter.mp (erase_subset _ _ hh1)).2.symm, hByh2.symm⟩
  -- Also if ANY `z0 ∈ Z` has `3 <= degIn B H z0`, every other `z ∈ Z.erase z0` has `degIn B H z <= 1`!
  have hZ_deg3_other1 : ∀ z0 ∈ Z, 3 ≤ degIn B H z0 → ∀ z ∈ Z, z ≠ z0 → degIn B H z ≤ 1 := by
    intro z0 hz0 hd3 z hz hne; by_contra hgt1
    have hgt1' : 2 ≤ (H.filter (B.Adj z)).card := by change ¬ (H.filter (B.Adj z)).card ≤ 1 at hgt1; omega
    have hd3' : 2 ≤ (H.filter (B.Adj z0)).card := by change 3 ≤ (H.filter (B.Adj z0)).card at hd3; omega
    have h2 := (blue_two_outside_deg2 hQ (by omega) hQH hQmiss hHdegQ hnoB hne.symm
      (Finset.disjoint_right.mp hQZ hz0) (Finset.disjoint_right.mp hHZ_disj hz0)
      (Finset.disjoint_right.mp hQZ hz) (Finset.disjoint_right.mp hHZ_disj hz) hd3' hgt1').2
    change (H.filter (B.Adj z0)).card ≥ 3 at hd3; omega
  -- Split on `Z.card <= 5` vs `Z.card = 6` (`H.card = 8`)!
  by_cases hZ5 : Z.card ≤ 5
  · -- Prove `edgeCountIn B H + crossEdges B H Z <= 16`!
    have hB_comb16 : edgeCountIn B H + crossEdges B H Z ≤ 16 := by
      by_cases hex4 : ∃ z0 ∈ Z, 4 ≤ degIn B H z0
      · obtain ⟨z0, hz0, hd4⟩ := hex4
        have hBH1 : edgeCountIn B H ≤ 1 := (blue_deg3_and_4_internal hQ (by omega) hQH hQmiss hHdegQ hnoB
          (Finset.disjoint_right.mp hQZ hz0) (Finset.disjoint_right.mp hHZ_disj hz0)).2 hd4
        have hcross_le : crossEdges B H Z ≤ H.card + (Z.card - 1) := by
          rw [crossEdges_comm, crossEdges_eq_sum_degIn, ← add_sum_erase Z (degIn B H) hz0]
          have h0 : degIn B H z0 ≤ H.card := card_le_card (filter_subset _ _)
          have hr : ∑ z ∈ Z.erase z0, degIn B H z ≤ (Z.erase z0).card :=
            (sum_le_sum fun z hz => hZ_deg3_other1 z0 hz0 (by omega) z (erase_subset _ _ hz) (mem_erase.mp hz).1).trans (by simp)
          rw [card_erase_of_mem hz0] at hr; omega
        omega
      · push Not at hex4
        by_cases hex3 : ∃ z0 ∈ Z, degIn B H z0 = 3
        · obtain ⟨z0, hz0, hd3⟩ := hex3
          have hd3' : 3 ≤ (H.filter (B.Adj z0)).card := by change (H.filter (B.Adj z0)).card = 3 at hd3; omega
          have hBH3 : edgeCountIn B H ≤ 3 := (blue_deg3_and_4_internal hQ (by omega) hQH hQmiss hHdegQ hnoB
            (Finset.disjoint_right.mp hQZ hz0) (Finset.disjoint_right.mp hHZ_disj hz0)).1 hd3'
          have hcross_le : crossEdges B H Z ≤ 3 + (Z.card - 1) := by
            rw [crossEdges_comm, crossEdges_eq_sum_degIn, ← add_sum_erase Z (degIn B H) hz0]
            have hr : ∑ z ∈ Z.erase z0, degIn B H z ≤ (Z.erase z0).card :=
              (sum_le_sum fun z hz => hZ_deg3_other1 z0 hz0 (by omega) z (erase_subset _ _ hz) (mem_erase.mp hz).1).trans (by simp)
            rw [card_erase_of_mem hz0] at hr; omega
          omega
        · -- Every `z ∈ Z` has `degIn B H z <= 2`, and at most 2 vertices of `Z` have `= 2` (`<= 1` in `Y_sub`, `<= 1` in `Z \ Y_sub`)!
          push Not at hex3
          have hall_le2 : ∀ z ∈ Z, degIn B H z ≤ 2 := fun z hz => by have := hex4 z hz; have := hex3 z hz; omega
          have hY_sum : ∑ y ∈ Y_sub, degIn B H y ≤ Y_sub.card + 1 := by
            by_cases hex2 : ∃ y0 ∈ Y_sub, 2 ≤ degIn B H y0
            · obtain ⟨y0, hy0, hd2⟩ := hex2
              rw [← add_sum_erase Y_sub (degIn B H) hy0]
              have h0 : ∑ y ∈ Y_sub.erase y0, degIn B H y = 0 :=
                sum_eq_zero fun y hy => hY_star_deg0 y0 hy0 hd2 y (erase_subset _ _ hy) (mem_erase.mp hy).1
              have hle2 := hall_le2 y0 (hYsub hy0); have hpos : 1 ≤ Y_sub.card := card_pos.mpr ⟨y0, hy0⟩; omega
            · push Not at hex2
              exact (sum_le_sum fun y hy => by have := hex2 y hy; omega : ∑ y ∈ Y_sub, degIn B H y ≤ ∑ _y ∈ Y_sub, 1).trans (by simp)
          have hexc_sum : ∑ z ∈ Z \ Y_sub, degIn B H z ≤ 2 * (Z \ Y_sub).card :=
            (sum_le_sum fun z hz => hall_le2 z (sdiff_subset hz)).trans (by rw [sum_const, smul_eq_mul]; omega)
          have hcross_le : crossEdges B H Z ≤ Z.card + 2 := by
            rw [crossEdges_comm, crossEdges_eq_sum_degIn, ← sum_sdiff hYsub]
            have hsd := card_sdiff_add_card_eq_card hYsub; omega
          omega
    have hZprod : Z.card * (Z.card - 1) ≤ 20 := by
      have h1 : Z.card - 1 ≤ 4 := by omega
      exact Nat.mul_le_mul hZ5 h1
    omega
  · -- Case 2: `Z.card = 6, H.card = 8`!
    have hZ6 : Z.card = 6 := by omega
    have hH8 : H.card = 8 := by omega
    by_cases hexY2 : ∃ y0 ∈ Y_sub, 2 ≤ degIn B H y0
    · -- Subcase 2a: `y0 ∈ Y_sub` has `degIn B H y0 >= 2` -> `e_R(H) <= 1` and `e_B(H) + cross B H Z <= 12`!
      obtain ⟨y0, hy0Y, hd2⟩ := hexY2
      have hy0Z : y0 ∈ Z := hYsub hy0Y
      have hRH1 : edgeCountIn R H ≤ 1 :=
        red_internal_le_1_of_outside_blue2 hRB hP hQ hH hPQ hPH_disj hQH hPH hQmiss hHdegQ hHdegP hnoR hnoB
          (Finset.disjoint_right.mp hPZ hy0Z) (Finset.disjoint_right.mp hQZ hy0Z)
          (Finset.disjoint_right.mp hHZ_disj hy0Z) hd2
      have hY_sum : ∑ y ∈ Y_sub, degIn B H y = degIn B H y0 := by
        rw [← add_sum_erase Y_sub (degIn B H) hy0Y]
        have h0 : ∑ y ∈ Y_sub.erase y0, degIn B H y = 0 :=
          sum_eq_zero fun y hy => hY_star_deg0 y0 hy0Y hd2 y (erase_subset _ _ hy) (mem_erase.mp hy).1
        omega
      have hB_comb12 : edgeCountIn B H + crossEdges B H Z ≤ 12 := by
        rw [crossEdges_comm, crossEdges_eq_sum_degIn, ← sum_sdiff hYsub, hY_sum]
        by_cases hd4 : 4 ≤ degIn B H y0
        · have hBH1 := (blue_deg3_and_4_internal hQ (by omega) hQH hQmiss hHdegQ hnoB
            (Finset.disjoint_right.mp hQZ hy0Z) (Finset.disjoint_right.mp hHZ_disj hy0Z)).2 hd4
          have h0 : degIn B H y0 ≤ 8 := (card_le_card (filter_subset _ _)).trans (by omega)
          have hexc1 : ∑ z ∈ Z \ Y_sub, degIn B H z ≤ (Z \ Y_sub).card :=
            (sum_le_sum fun z hz => hZ_deg3_other1 y0 hy0Z (by omega) z (sdiff_subset hz)
              (fun h => (mem_sdiff.mp hz).2 (h ▸ hy0Y))).trans (by simp)
          omega
        · by_cases hd3 : degIn B H y0 = 3
          · have hd3' : 3 ≤ (H.filter (B.Adj y0)).card := by change (H.filter (B.Adj y0)).card = 3 at hd3; omega
            have hBH3 := (blue_deg3_and_4_internal hQ (by omega) hQH hQmiss hHdegQ hnoB
              (Finset.disjoint_right.mp hQZ hy0Z) (Finset.disjoint_right.mp hHZ_disj hy0Z)).1 hd3'
            have hexc1 : ∑ z ∈ Z \ Y_sub, degIn B H z ≤ (Z \ Y_sub).card :=
              (sum_le_sum fun z hz => hZ_deg3_other1 y0 hy0Z (by omega) z (sdiff_subset hz)
                (fun h => (mem_sdiff.mp hz).2 (h ▸ hy0Y))).trans (by simp)
            omega
          · have hd2eq : degIn B H y0 = 2 := by omega
            have hexc2 : ∑ z ∈ Z \ Y_sub, degIn B H z ≤ 2 * (Z \ Y_sub).card :=
              (sum_le_sum (g := fun _ => 2) fun z hz => by
                by_contra hgt2
                have hgt2' : 2 ≤ (H.filter (B.Adj z)).card := by change ¬ (H.filter (B.Adj z)).card ≤ 2 at hgt2; omega
                have h2 := (blue_two_outside_deg2 hQ (by omega) hQH hQmiss hHdegQ hnoB
                  (fun h : z = y0 => (mem_sdiff.mp hz).2 (h ▸ hy0Y))
                  (Finset.disjoint_right.mp hQZ (sdiff_subset hz)) (Finset.disjoint_right.mp hHZ_disj (sdiff_subset hz))
                  (Finset.disjoint_right.mp hQZ hy0Z) (Finset.disjoint_right.mp hHZ_disj hy0Z) hgt2' hd2).2
                change ¬ (H.filter (B.Adj z)).card ≤ 2 at hgt2; omega).trans (by rw [sum_const, smul_eq_mul]; omega)
            omega
      rw [hZ6] at hZ_rb; omega
    · push Not at hexY2
      have hY_B1 : ∀ y ∈ Y_sub, degIn B H y ≤ 1 := fun y hy => by have := hexY2 y hy; omega
      by_cases hexU4 : ∃ u ∈ Z \ Y_sub, 4 ≤ degIn B H u
      · -- Subcase 2b: `u ∈ Z \ Y_sub` has `degIn B H u >= 4` -> ordinary closure on `H ∪ Y4`!
        obtain ⟨u, huS, hd4⟩ := hexU4
        have huZ : u ∈ Z := sdiff_subset huS
        have hBH1 : edgeCountIn B H ≤ 1 := (blue_deg3_and_4_internal hQ (by omega) hQH hQmiss hHdegQ hnoB
          (Finset.disjoint_right.mp hQZ huZ) (Finset.disjoint_right.mp hHZ_disj huZ)).2 hd4
        have hu2 : 2 ≤ (H.filter (B.Adj u)).card := by change 4 ≤ (H.filter (B.Adj u)).card at hd4; omega
        have hRH1 : edgeCountIn R H ≤ 1 := red_internal_le_1_of_outside_blue2 hRB hP hQ hH hPQ hPH_disj hQH hPH
          hQmiss hHdegQ hHdegP hnoR hnoB (Finset.disjoint_right.mp hPZ huZ)
          (Finset.disjoint_right.mp hQZ huZ) (Finset.disjoint_right.mp hHZ_disj huZ) hu2
        have hsumH := three_color_edge_sum hRB hRG hBG (S := H)
          fun a ha b hb hab => hcov a (mem_union_left _ ha) b (mem_union_left _ hb) hab
        rw [hH8] at hsumH
        have hYsub_ge5 : 5 ≤ Y_sub.card := by have hsd := card_sdiff_add_card_eq_card hYsub; omega
        obtain ⟨Y4, hY4sub, hY4c⟩ := exists_subset_card_eq (by omega : 4 ≤ Y_sub.card)
        refine hnoG (counting_case_h8_uexc4 hH8 hY4c (Disjoint.mono_right (hY4sub.trans hYsub) hHZ_disj) (by omega) ?_)
        intro y hy4
        have hyY : y ∈ Y_sub := hY4sub hy4; have hyZ : y ∈ Z := hYsub hyY
        have hmiss_sub : (H.filter fun h => ¬ G.Adj y h) ⊆ (H.filter (R.Adj y)) ∪ (H.filter (B.Adj y)) := by
          intro h hh; have hhH := (mem_filter.mp hh).1; have hnG := (mem_filter.mp hh).2
          have hyh : y ≠ h := fun e => Finset.disjoint_right.mp hHZ_disj hyZ (e ▸ hhH)
          rcases hcov y (mem_union_right _ hyZ) h (mem_union_left _ hhH) hyh with hR | hB | hG
          · exact mem_union_left _ (mem_filter.mpr ⟨hhH, hR⟩)
          · exact mem_union_right _ (mem_filter.mpr ⟨hhH, hB⟩)
          · exact (hnG hG).elim
        have hle := (card_le_card hmiss_sub).trans (card_union_le _ _)
        have hR1 := hR_deg1 y hyZ; have hB1 := hY_B1 y hyY
        have hpart := Finset.card_filter_add_card_filter_not (s := H) (p := G.Adj y)
        change degIn G H y + (H.filter fun h => ¬ G.Adj y h).card = H.card at hpart
        change (H.filter (R.Adj y)).card ≤ 1 at hR1; change (H.filter (B.Adj y)).card ≤ 1 at hB1; omega
      · -- Subcase 2c: `∀ y ∈ Y_sub, loss y <= 2`, `∀ z ∈ Z, loss z <= 4` -> bipartite closure on `6 × 6`!
        push Not at hexU4
        have hmiss_bound : ∀ z ∈ Z, (H.filter fun h => ¬ G.Adj h z).card ≤ degIn R H z + degIn B H z := fun z hz => by
          have hsub : (H.filter fun h => ¬ G.Adj h z) ⊆ (H.filter (R.Adj z)) ∪ (H.filter (B.Adj z)) := by
            intro h hh; have hhH := (mem_filter.mp hh).1; have hnG := (mem_filter.mp hh).2
            have hhz : h ≠ z := fun e => Finset.disjoint_left.mp hHZ_disj hhH (e ▸ hz)
            rcases hcov h (mem_union_left _ hhH) z (mem_union_right _ hz) hhz with hR | hB | hG
            · exact mem_union_left _ (mem_filter.mpr ⟨hhH, hR.symm⟩)
            · exact mem_union_right _ (mem_filter.mpr ⟨hhH, hB.symm⟩)
            · exact (hnG hG).elim
          exact (card_le_card hsub).trans (card_union_le _ _)
        exact hnoG (counting_case_h8_bip hH8 hZ6 hHZ_disj hYsub hYexc
          (fun y hy => (hmiss_bound y (hYsub hy)).trans (by have := hR_deg1 y (hYsub hy); have := hY_B1 y hy; omega))
          (fun z hz => (hmiss_bound z hz).trans (by
            have hR1 := hR_deg1 z hz
            by_cases hzY : z ∈ Y_sub
            · have := hY_B1 z hzY; omega
            · have := hexU4 z (mem_sdiff.mpr ⟨hz, hzY⟩); omega)))

end CountingH8

/-! ## Section 5: Seven-Label Closures (Paper lines 944-955) -/

section SevenLabelClosures

variable {V : Type*} [DecidableEq V]

/-- **Seven-by-Seven Orientation Green Closure (Section 3):**
    If missing green edges across disjoint 7-sets `A, B` can be oriented with outdegree `<= 1`
    at every vertex (`¬ G.Adj a b → b = outA a ∨ a = outB b`), then `cycleGraph 12 ⊑ G`! -/
theorem seven_by_seven_orientation_green_c12 {G : SimpleGraph V} {A B : Finset V}
    (hA : A.card = 7) (hB : B.card = 7) (hdisj : Disjoint A B)
    (outA outB : V → V)
    (horient : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b → b = outA a ∨ a = outB b) :
    cycleGraph 12 ⊑ G := by
  let inA (a : V) : ℕ := (B.filter fun b => ¬ G.Adj a b ∧ a = outB b).card
  let inB (b : V) : ℕ := (A.filter fun a => ¬ G.Adj a b ∧ b = outA a).card
  have hsum_inA : ∑ a ∈ A, inA a ≤ 7 := by
    have hEq : ∑ a ∈ A, inA a = ∑ b ∈ B, (A.filter fun a => ¬ G.Adj a b ∧ a = outB b).card := by
      simp_rw [inA, card_filter]; exact sum_comm
    rw [hEq]
    calc ∑ b ∈ B, (A.filter fun a => ¬ G.Adj a b ∧ a = outB b).card
        ≤ ∑ _b ∈ B, 1 := sum_le_sum fun b _ =>
          (card_le_card fun a ha => mem_singleton.mpr (mem_filter.mp ha).2.2).trans (by simp)
      _ = 7 := by rw [sum_const, smul_eq_mul, hB, mul_one]
  have hsum_inB : ∑ b ∈ B, inB b ≤ 7 := by
    have hEq : ∑ b ∈ B, inB b = ∑ a ∈ A, (B.filter fun b => ¬ G.Adj a b ∧ b = outA a).card := by
      simp_rw [inB, card_filter]; exact sum_comm
    rw [hEq]
    calc ∑ a ∈ A, (B.filter fun b => ¬ G.Adj a b ∧ b = outA a).card
        ≤ ∑ _a ∈ A, 1 := sum_le_sum fun a _ =>
          (card_le_card fun b hb => mem_singleton.mpr (mem_filter.mp hb).2.2).trans (by simp)
      _ = 7 := by rw [sum_const, smul_eq_mul, hA, mul_one]
  obtain ⟨aMax, haMax, haMax_ge⟩ := exists_max_image A inA (card_pos.mp (by omega))
  obtain ⟨bMax, hbMax, hbMax_ge⟩ := exists_max_image B inB (card_pos.mp (by omega))
  let A' : Finset V := A.erase aMax
  let B' : Finset V := B.erase bMax
  have hA'c : A'.card = 6 := by rw [card_erase_of_mem haMax, hA]
  have hB'c : B'.card = 6 := by rw [card_erase_of_mem hbMax, hB]
  have hA'_loss4 : ∀ a ∈ A', (B'.filter fun b => ¬ G.Adj a b).card ≤ 4 := fun a ha => by
    have haA : a ∈ A := erase_subset _ _ ha; have hne : a ≠ aMax := (mem_erase.mp ha).1
    have hle2 : inA a + inA aMax ≤ 7 := by
      have := sum_le_sum_of_subset (f := inA) (insert_subset haA (singleton_subset_iff.mpr haMax))
      rw [sum_insert (by simp [hne]), sum_singleton] at this; omega
    have hin3 : inA a ≤ 3 := by have := haMax_ge a haA; omega
    have hsub : B'.filter (fun b => ¬ G.Adj a b) ⊆ insert (outA a) (B.filter fun b => ¬ G.Adj a b ∧ a = outB b) := by
      intro b hb; have hbB : b ∈ B := erase_subset _ _ (mem_filter.mp hb).1; have hnG := (mem_filter.mp hb).2
      rcases horient a haA b hbB hnG with rfl | h2
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_filter.mpr ⟨hbB, hnG, h2⟩)
    exact (card_le_card hsub).trans ((card_insert_le _ _).trans (by change inA a + 1 ≤ 4; omega))
  have hB'_loss4 : ∀ b ∈ B', (A'.filter fun a => ¬ G.Adj a b).card ≤ 4 := fun b hb => by
    have hbB : b ∈ B := erase_subset _ _ hb; have hne : b ≠ bMax := (mem_erase.mp hb).1
    have hle2 : inB b + inB bMax ≤ 7 := by
      have := sum_le_sum_of_subset (f := inB) (insert_subset hbB (singleton_subset_iff.mpr hbMax))
      rw [sum_insert (by simp [hne]), sum_singleton] at this; omega
    have hin3 : inB b ≤ 3 := by have := hbMax_ge b hbB; omega
    have hsub : A'.filter (fun a => ¬ G.Adj a b) ⊆ insert (outB b) (A.filter fun a => ¬ G.Adj a b ∧ b = outA a) := by
      intro a ha; have haA : a ∈ A := erase_subset _ _ (mem_filter.mp ha).1; have hnG := (mem_filter.mp ha).2
      rcases horient a haA b hbB hnG with h1 | rfl
      · exact mem_insert_of_mem (mem_filter.mpr ⟨haA, hnG, h1⟩)
      · exact mem_insert_self _ _
    exact (card_le_card hsub).trans ((card_insert_le _ _).trans (by change inB b + 1 ≤ 4; omega))
  by_contra hnoG
  have hno6 : ¬ HasBipCycle (fun (a : A') (b : B') => G.Adj a.1 b.1) 6 := fun h =>
    hnoG (bip_cycle_to_cycleGraph (by decide) (Disjoint.mono (erase_subset _ _) (erase_subset _ _) hdisj) h)
  have hcardA' : Fintype.card A' = 6 := by rw [Fintype.card_coe, hA'c]
  have hcardB' : Fintype.card B' = 6 := by rw [Fintype.card_coe, hB'c]
  obtain ⟨K, hsub, hnoK, hcl⟩ := exists_maximal_bip_no_cycle (by decide) hcardA' hcardB'
    (fun (a : A') (b : B') => G.Adj a.1 b.1) hno6
  let missA (a : A') : ℕ := (univ.filter fun b : B' => ¬ K a b).card
  let missB (b : B') : ℕ := (univ.filter fun a : A' => ¬ K a b).card
  have hmissA_le4 : ∀ a : A', missA a ≤ 4 := fun a => by
    dsimp only [missA]
    exact (card_le_card_of_injOn (s := univ.filter fun b : B' => ¬ K a b) Subtype.val
      (fun b hb => mem_filter.mpr ⟨b.2, fun hG => (mem_filter.mp hb).2 (hsub a b hG)⟩)
      (fun _ _ _ _ h => Subtype.ext h)).trans (hA'_loss4 a.1 a.2)
  have hmissB_le4 : ∀ b : B', missB b ≤ 4 := fun b => by
    dsimp only [missB]
    exact (card_le_card_of_injOn (s := univ.filter fun a : A' => ¬ K a b) Subtype.val
      (fun a ha => mem_filter.mpr ⟨a.2, fun hG => (mem_filter.mp ha).2 (hsub a b hG)⟩)
      (fun _ _ _ _ h => Subtype.ext h)).trans (hB'_loss4 b.1 b.2)
  have hmiss_sum6 : ∀ (a : A') (b : B'), ¬ K a b → 6 ≤ missA a + missB b := fun a b hnot => by
    have h1 := Finset.card_filter_add_card_filter_not (s := (univ : Finset B')) (p := K a)
    have h2 := Finset.card_filter_add_card_filter_not (s := (univ : Finset A')) (p := fun a' => K a' b)
    rw [card_univ, hcardB'] at h1; rw [card_univ, hcardA'] at h2
    have h3 := hcl a b hnot; change _ + missA a = 6 at h1; change _ + missB b = 6 at h2; omega
  let M : Finset (A' × B') := (univ ×ˢ univ).filter fun p => ¬ K p.1 p.2
  have hM_pos : M.Nonempty := by
    by_contra hempty; rw [not_nonempty_iff_eq_empty] at hempty
    exact hnoK (bip_ham_complete (by decide) hcardA' hcardB' fun a b => by
      by_contra hnot
      have hm : (a, b) ∈ M := mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩, hnot⟩
      rw [hempty] at hm; exact notMem_empty _ hm)
  let Apos : Finset A' := univ.filter fun a => 1 ≤ missA a
  let Bpos : Finset B' := univ.filter fun b => 1 ≤ missB b
  have hApos_ge2 : ∀ a ∈ Apos, 2 ≤ missA a := fun a ha => by
    have hpos : 0 < (univ.filter fun b : B' => ¬ K a b).card := by
      have := (mem_filter.mp ha).2; change 1 ≤ (univ.filter fun b : B' => ¬ K a b).card at this; omega
    obtain ⟨b, hb⟩ := card_pos.mp hpos
    have := hmiss_sum6 a b (mem_filter.mp hb).2; have := hmissB_le4 b; omega
  have hBpos_ge2 : ∀ b ∈ Bpos, 2 ≤ missB b := fun b hb => by
    have hpos : 0 < (univ.filter fun a : A' => ¬ K a b).card := by
      have := (mem_filter.mp hb).2; change 1 ≤ (univ.filter fun a : A' => ¬ K a b).card at this; omega
    obtain ⟨a, ha⟩ := card_pos.mp hpos
    have := hmiss_sum6 a b (mem_filter.mp ha).2; have := hmissA_le4 a; omega
  have hsumA_M : ∑ a ∈ Apos, missA a = M.card := by
    have hEq : ∑ a : A', missA a = M.card := by
      simp_rw [missA, card_filter]
      calc ∑ a : A', ∑ b : B', (if ¬ K a b then 1 else 0)
          = ∑ p ∈ (univ : Finset A') ×ˢ (univ : Finset B'), (if ¬ K p.1 p.2 then 1 else 0) :=
            (Finset.sum_product (s := (univ : Finset A')) (t := (univ : Finset B')) (f := fun p : A' × B' => if ¬ K p.1 p.2 then 1 else 0)).symm
        _ = M.card := (card_filter _ _).symm
    rw [← hEq]; refine sum_subset (subset_univ _) fun a _ ha => ?_
    simp only [Apos, mem_filter, mem_univ, true_and] at ha; omega
  have hsumB_M : ∑ b ∈ Bpos, missB b = M.card := by
    have hEq : ∑ b : B', missB b = M.card := by
      simp_rw [missB, card_filter]; rw [sum_comm]
      calc ∑ a : A', ∑ b : B', (if ¬ K a b then 1 else 0)
          = ∑ p ∈ (univ : Finset A') ×ˢ (univ : Finset B'), (if ¬ K p.1 p.2 then 1 else 0) :=
            (Finset.sum_product (s := (univ : Finset A')) (t := (univ : Finset B')) (f := fun p : A' × B' => if ¬ K p.1 p.2 then 1 else 0)).symm
        _ = M.card := (card_filter _ _).symm
    rw [← hEq]; refine sum_subset (subset_univ _) fun b _ hb => ?_
    simp only [Bpos, mem_filter, mem_univ, true_and] at hb; omega
  -- Orientation upper bound: `M.card <= Apos.card + Bpos.card`!
  have hM_le_orient : M.card ≤ Apos.card + Bpos.card := by
    let M1 := M.filter fun p => p.2.1 = outA p.1.1
    let M2 := M.filter fun p => p.1.1 = outB p.2.1
    have hMsub : M ⊆ M1 ∪ M2 := fun p hp => by
      have hnK := (mem_filter.mp hp).2
      have hnG : ¬ G.Adj p.1.1 p.2.1 := fun hG => hnK (hsub p.1 p.2 hG)
      rcases horient p.1.1 (erase_subset _ _ p.1.2) p.2.1 (erase_subset _ _ p.2.2) hnG with h1 | h2
      · exact mem_union_left _ (mem_filter.mpr ⟨hp, h1⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hp, h2⟩)
    have hM1_le : M1.card ≤ Apos.card :=
      card_le_card_of_injOn Prod.fst
        (fun p hp => mem_filter.mpr ⟨mem_univ _, card_pos.mpr ⟨p.2, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp (mem_filter.mp hp).1).2⟩⟩⟩)
        (fun p1 hp1 p2 hp2 hEq => Prod.ext hEq (Subtype.ext (by
          rw [(mem_filter.mp hp1).2, (mem_filter.mp hp2).2, congrArg Subtype.val hEq])))
    have hM2_le : M2.card ≤ Bpos.card :=
      card_le_card_of_injOn Prod.snd
        (fun p hp => mem_filter.mpr ⟨mem_univ _, card_pos.mpr ⟨p.1, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp (mem_filter.mp hp).1).2⟩⟩⟩)
        (fun p1 hp1 p2 hp2 hEq => Prod.ext (Subtype.ext (by
          rw [(mem_filter.mp hp1).2, (mem_filter.mp hp2).2, congrArg Subtype.val hEq])) hEq)
    exact (card_le_card hMsub).trans ((card_union_le _ _).trans (by omega))
  -- Now `2 * Apos.card <= M.card`, `2 * Bpos.card <= M.card`, and `M.card <= Apos.card + Bpos.card` force ALL active degrees `= 2`!
  have h2A : 2 * Apos.card ≤ M.card := by
    rw [← hsumA_M]; calc 2 * Apos.card = ∑ _a ∈ Apos, 2 := by rw [sum_const, smul_eq_mul]; omega
      _ ≤ ∑ a ∈ Apos, missA a := sum_le_sum hApos_ge2
  have h2B : 2 * Bpos.card ≤ M.card := by
    rw [← hsumB_M]; calc 2 * Bpos.card = ∑ _b ∈ Bpos, 2 := by rw [sum_const, smul_eq_mul]; omega
      _ ≤ ∑ b ∈ Bpos, missB b := sum_le_sum hBpos_ge2
  obtain ⟨⟨a0, b0⟩, h0M⟩ := hM_pos
  have hnK0 : ¬ K a0 b0 := (mem_filter.mp h0M).2
  have ha0P : a0 ∈ Apos := mem_filter.mpr ⟨mem_univ _, card_pos.mpr ⟨b0, mem_filter.mpr ⟨mem_univ _, hnK0⟩⟩⟩
  have hb0P : b0 ∈ Bpos := mem_filter.mpr ⟨mem_univ _, card_pos.mpr ⟨a0, mem_filter.mpr ⟨mem_univ _, hnK0⟩⟩⟩
  have hma0 : missA a0 = 2 := by
    have hsp := add_sum_erase Apos missA ha0P
    have hr : 2 * (Apos.erase a0).card ≤ ∑ a ∈ Apos.erase a0, missA a :=
      (by rw [sum_const, smul_eq_mul]; omega : 2 * (Apos.erase a0).card = ∑ _a ∈ Apos.erase a0, 2).trans_le
        (sum_le_sum fun a ha => hApos_ge2 a (erase_subset _ _ ha))
    rw [card_erase_of_mem ha0P] at hr; have hpos : 1 ≤ Apos.card := card_pos.mpr ⟨a0, ha0P⟩
    have := hApos_ge2 a0 ha0P; omega
  have hmb0 : missB b0 = 2 := by
    have hsp := add_sum_erase Bpos missB hb0P
    have hr : 2 * (Bpos.erase b0).card ≤ ∑ b ∈ Bpos.erase b0, missB b :=
      (by rw [sum_const, smul_eq_mul]; omega : 2 * (Bpos.erase b0).card = ∑ _b ∈ Bpos.erase b0, 2).trans_le
        (sum_le_sum fun b hb => hBpos_ge2 b (erase_subset _ _ hb))
    rw [card_erase_of_mem hb0P] at hr; have hpos : 1 ≤ Bpos.card := card_pos.mpr ⟨b0, hb0P⟩
    have := hBpos_ge2 b0 hb0P; omega
  have := hmiss_sum6 a0 b0 hnK0; omega

/-- Corollary of `seven_by_seven_orientation_green_c12`: on disjoint 7-sets `A, B` covered by `R, B', G`,
    if every `b ∈ B` has `<= 1` `R`-neighbour in `A` and every `a ∈ A` has `<= 1` `B'`-neighbour in `B`,
    then `cycleGraph 12 ⊑ G`! -/
theorem seven_by_seven_deg1_green_c12 {R B' G : SimpleGraph V} {A B : Finset V}
    (hA : A.card = 7) (hB : B.card = 7) (hdisj : Disjoint A B)
    (hcov : ∀ a ∈ A, ∀ b ∈ B, R.Adj a b ∨ B'.Adj a b ∨ G.Adj a b)
    (hR1 : ∀ b ∈ B, (A.filter (R.Adj b)).card ≤ 1)
    (hB1 : ∀ a ∈ A, (B.filter (B'.Adj a)).card ≤ 1) :
    cycleGraph 12 ⊑ G := by
  let outA (a : V) : V := if h : (B.filter (B'.Adj a)).Nonempty then h.choose else a
  let outB (b : V) : V := if h : (A.filter (R.Adj b)).Nonempty then h.choose else b
  refine seven_by_seven_orientation_green_c12 hA hB hdisj outA outB fun a ha b hb hnG => ?_
  rcases hcov a ha b hb with hR | hB' | hG
  · right
    have hne : (A.filter (R.Adj b)).Nonempty := ⟨a, mem_filter.mpr ⟨ha, hR.symm⟩⟩
    dsimp only [outB]; rw [dite_eq_left hne]
    by_contra hne'
    have hle := card_le_card (insert_subset (mem_filter.mpr ⟨ha, hR.symm⟩) (singleton_subset_iff.mpr hne.choose_spec))
    rw [card_pair hne'] at hle; have := hR1 b hb; omega
  · left
    have hne : (B.filter (B'.Adj a)).Nonempty := ⟨b, mem_filter.mpr ⟨hb, hB'⟩⟩
    dsimp only [outA]; rw [dite_eq_left hne]
    by_contra hne'
    have hle := card_le_card (insert_subset (mem_filter.mpr ⟨hb, hB'⟩) (singleton_subset_iff.mpr hne.choose_spec))
    rw [card_pair hne'] at hle; have := hB1 a ha; omega
  · exact (hnG hG).elim

/-- **Seven-Label Closure, Part 1 (Paper line 948, NO internal red bound needed!):**
    Disjoint `H` (`|H| = 7`) and `Bset` (`|Bset| = 6`) covered by `R, B, G`, each `b ∈ Bset` has `<= 1` `R`-edge to `H`,
    and `crossEdges B H Bset <= 1` -> `cycleGraph 12 ⊑ G`! -/
theorem seven_label_closure_one_blue {R B G : SimpleGraph V} {H Bset : Finset V}
    (hH : H.card = 7) (hB : Bset.card = 6) (hdisj : Disjoint H Bset)
    (hcov : ∀ h ∈ H, ∀ b ∈ Bset, R.Adj h b ∨ B.Adj h b ∨ G.Adj h b)
    (hR1 : ∀ b ∈ Bset, (H.filter (R.Adj b)).card ≤ 1)
    (hB_le1 : crossEdges B H Bset ≤ 1) :
    cycleGraph 12 ⊑ G := by
  let lossH (h : V) : ℕ := (Bset.filter fun b => ¬ G.Adj h b).card
  let lossB (b : V) : ℕ := (H.filter fun h => ¬ G.Adj h b).card
  have hlossB_le : ∀ b ∈ Bset, lossB b ≤ (H.filter (R.Adj b)).card + degIn B H b := fun b hb => by
    have hsub : H.filter (fun h => ¬ G.Adj h b) ⊆ (H.filter (R.Adj b)) ∪ (H.filter (B.Adj b)) := fun h hh => by
      have hhH := (mem_filter.mp hh).1; have hnG := (mem_filter.mp hh).2
      rcases hcov h hhH b hb with hR | hB' | hG
      · exact mem_union_left _ (mem_filter.mpr ⟨hhH, hR.symm⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hhH, hB'.symm⟩)
      · exact (hnG hG).elim
    exact (card_le_card hsub).trans (card_union_le _ _)
  have hsum_le7 : ∑ h ∈ H, lossH h ≤ 7 := by
    have hEq : ∑ h ∈ H, lossH h = ∑ b ∈ Bset, lossB b := by simp_rw [lossH, lossB, card_filter]; exact sum_comm
    rw [hEq]
    calc ∑ b ∈ Bset, lossB b ≤ ∑ b ∈ Bset, ((H.filter (R.Adj b)).card + degIn B H b) := sum_le_sum hlossB_le
      _ = ∑ b ∈ Bset, (H.filter (R.Adj b)).card + ∑ b ∈ Bset, degIn B H b := sum_add_distrib
      _ ≤ 6 + 1 := by
        have h1 : ∑ b ∈ Bset, (H.filter (R.Adj b)).card ≤ 6 :=
          (sum_le_sum hR1).trans (by rw [sum_const, smul_eq_mul, hB, mul_one])
        have h2 : ∑ b ∈ Bset, degIn B H b = crossEdges B H Bset := by rw [crossEdges_comm, crossEdges_eq_sum_degIn]
        omega
  have hlossB_le2 : ∀ b ∈ Bset, lossB b ≤ 2 := fun b hb => by
    have h1 := hlossB_le b hb; have h2 := hR1 b hb
    have h3 : degIn B H b ≤ crossEdges B H Bset := by
      rw [crossEdges_comm, crossEdges_eq_sum_degIn]; exact single_le_sum (fun _ _ => Nat.zero_le _) hb
    omega
  obtain ⟨hMax, hhMax, hhMax_ge⟩ := exists_max_image H lossH (card_pos.mp (by omega))
  let H' : Finset V := H.erase hMax
  have hH'c : H'.card = 6 := by rw [card_erase_of_mem hhMax, hH]
  have hH'_le3 : ∀ x ∈ H', lossH x ≤ 3 := fun x hx => by
    have hxH : x ∈ H := erase_subset _ _ hx; have hne : x ≠ hMax := (mem_erase.mp hx).1
    have hle := sum_le_sum_of_subset (f := lossH) (insert_subset hxH (singleton_subset_iff.mpr hhMax))
    rw [sum_insert (by simp [hne]), sum_singleton] at hle
    have := hhMax_ge x hxH; omega
  by_contra hnoG
  have hno6 : ¬ HasBipCycle (fun (x : H') (b : Bset) => G.Adj x.1 b.1) 6 := fun h =>
    hnoG (bip_cycle_to_cycleGraph (by decide) (Disjoint.mono_left (erase_subset _ _) hdisj) h)
  have hcardH' : Fintype.card H' = 6 := by rw [Fintype.card_coe, hH'c]
  have hcardB : Fintype.card Bset = 6 := by rw [Fintype.card_coe, hB]
  obtain ⟨K, hsub, hnoK, hcl⟩ := exists_maximal_bip_no_cycle (by decide) hcardH' hcardB
    (fun (x : H') (b : Bset) => G.Adj x.1 b.1) hno6
  exact hnoK (bip_ham_complete (by decide) hcardH' hcardB fun x b => by
    by_contra hnot
    have hmx : (univ.filter fun b' : Bset => ¬ K x b').card ≤ 3 :=
      (card_le_card_of_injOn (s := univ.filter fun b' : Bset => ¬ K x b') Subtype.val
        (fun b' hb' => mem_filter.mpr ⟨b'.2, fun hG => (mem_filter.mp hb').2 (hsub x b' hG)⟩)
        (fun _ _ _ _ h => Subtype.ext h)).trans (hH'_le3 x.1 x.2)
    have hmb : (univ.filter fun x' : H' => ¬ K x' b).card ≤ 2 :=
      (card_le_card_of_injOn (s := univ.filter fun x' : H' => ¬ K x' b) Subtype.val
        (fun x' hx' => mem_filter.mpr ⟨erase_subset _ _ x'.2, fun hG => (mem_filter.mp hx').2 (hsub x' b hG)⟩)
        (fun _ _ _ _ h => Subtype.ext h)).trans (hlossB_le2 b.1 b.2)
    have h1 := Finset.card_filter_add_card_filter_not (s := (univ : Finset Bset)) (p := K x)
    have h2 := Finset.card_filter_add_card_filter_not (s := (univ : Finset H')) (p := fun x' => K x' b)
    rw [card_univ, hcardB] at h1; rw [card_univ, hcardH'] at h2
    have h3 := hcl x b hnot; omega)

/-- Helper for Case 1 of `seven_label_closure_star_in_B` (Paper line 952):
    `H` (`|H| = 7`), `c ∈ H`, `H' = H.erase c` (`|H'| = 6`, missing `<= 2` green edges internally),
    disjoint `B'` (`|B'| = 5`, each `b ∈ B'` missing `<= 1` green edge to `H`), and `2 <= degIn G (H ∪ B') c`
    -> `cycleGraph 12 ⊑ G` by ordinary Bondy-Chvatal closure on `H ∪ B'`! -/
private lemma seven_label_star_case_deg2 {G : SimpleGraph V} {H B' : Finset V} {c : V}
    (hH : H.card = 7) (hB' : B'.card = 5) (hdisj : Disjoint H B') (hcH : c ∈ H)
    (hH'_e : 13 ≤ edgeCountIn G (H.erase c))
    (hB'_miss1 : ∀ b ∈ B', (H.filter fun h => ¬ G.Adj b h).card ≤ 1)
    (hc_deg2 : 2 ≤ degIn G (H ∪ B') c) :
    cycleGraph 12 ⊑ G := by
  by_contra hnoG
  let W : Finset V := H ∪ B'
  let H' : Finset V := H.erase c
  have hH'c : H'.card = 6 := by rw [card_erase_of_mem hcH, hH]
  have hWc : W.card = 12 := by rw [card_union_of_disjoint hdisj, hH, hB']
  let GW : SimpleGraph W := G.induce (W : Set V)
  have hnoGW : ¬ (cycleGraph 12 ⊑ GW) := fun h => by
    obtain ⟨v, hinj, hadj⟩ := (cycle_copy_iff_mod (by decide) GW).mp h
    exact hnoG ((cycle_copy_iff_mod (by decide) G).mpr ⟨fun i => (v i).1, fun a b hEq => hinj (Subtype.ext hEq), hadj⟩)
  have hcardW : Fintype.card W = 12 := by rw [Fintype.card_coe, hWc]
  obtain ⟨K, hle, hnoK, hcl⟩ := exists_maximal_no_ham_cycle (n := 12) (by decide) hcardW GW hnoGW
  have hdeg_ge : ∀ (w : W) (S : Finset V), S ⊆ W → degIn G S w.1 ≤ degIn K univ w := fun w S hSW => by
    unfold degIn
    refine card_le_card_of_injOn (fun x => if hx : x ∈ W then ⟨x, hx⟩ else w) ?_ ?_
    · intro x hx; dsimp only; rw [dite_eq_left (hSW (mem_filter.mp hx).1)]; exact mem_filter.mpr ⟨mem_univ _, hle (mem_filter.mp hx).2⟩
    · intro x1 hx1 x2 hx2 hEq; dsimp only at hEq
      rw [dite_eq_left (hSW (mem_filter.mp hx1).1), dite_eq_left (hSW (mem_filter.mp hx2).1)] at hEq
      exact congrArg Subtype.val hEq
  -- Step 1: Every pair of distinct `x, y ∈ H'` is adjacent in `K`!
  let MissH' : Finset (V × V) := H'.offDiag.filter fun p => ¬ G.Adj p.1 p.2
  have hMissH'_le4 : MissH'.card ≤ 4 := by
    have hG2 := two_mul_edgeCountIn G H'
    have hpart := Finset.card_filter_add_card_filter_not (s := H'.offDiag) (p := fun p : V × V => G.Adj p.1 p.2)
    have hEqG : (H'.offDiag.filter fun p : V × V => G.Adj p.1 p.2).card = orderedEdgesIn G H' := by
      unfold orderedEdgesIn; congr 1; ext p; simp only [mem_filter, mem_offDiag, mem_product]
      exact ⟨fun ⟨⟨h1, h2, _⟩, h⟩ => ⟨⟨h1, h2⟩, h⟩, fun ⟨⟨h1, h2⟩, h⟩ => ⟨⟨h1, h2, h.ne⟩, h⟩⟩
    have hH'_e' : 13 ≤ edgeCountIn G H' := hH'_e
    rw [hEqG, offDiag_card, hH'c] at hpart; change orderedEdgesIn G H' + MissH'.card = 30 at hpart; omega
  have hH'_clique : ∀ (x y : W), x.1 ∈ H' → y.1 ∈ H' → x ≠ y → K.Adj x y := by
    intro x y hxH' hyH' hxy
    by_contra hnotK
    have hxyv : x.1 ≠ y.1 := fun h => hxy (Subtype.ext h)
    have hnG : ¬ G.Adj x.1 y.1 := fun h => hnotK (hle h)
    -- Sum of internal missing degrees of `x, y` in `H'` is `<= 3` (since `MissH'.card <= 4` and `(x,y),(y,x) ∈ MissH'`)!
    have hmx_my_le3 : ((H'.erase x.1).filter fun z => ¬ G.Adj x.1 z).card +
        ((H'.erase y.1).filter fun z => ¬ G.Adj y.1 z).card ≤ 3 := by
      let Sx := (H'.erase x.1).filter fun z => ¬ G.Adj x.1 z
      let Sy := (H'.erase y.1).filter fun z => ¬ G.Adj y.1 z
      -- Map `Sx.erase y.1` to `(x, z)` and `(z, x)`, and `Sy.erase x.1` to `(y, w)` and `(w, y)` inside `Rem := MissH' \ {(x, y), (y, x)}` (size `<= 2`).
      -- Since both sets inject disjointly into `Rem`, `2 * |Sx.erase y| + 2 * |Sy.erase x| <= 2`, so `|Sx| + |Sy| <= 3`.
      let Rem := MissH' \ {(x.1, y.1), (y.1, x.1)}
      have hRem_le2 : Rem.card ≤ 2 := by
        have hsub2 : ({(x.1, y.1), (y.1, x.1)} : Finset (V × V)) ⊆ MissH' := by
          intro p hp; simp only [mem_insert, mem_singleton] at hp; rcases hp with rfl | rfl
          · exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨hxH', hyH', hxyv⟩, hnG⟩
          · exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨hyH', hxH', hxyv.symm⟩, fun h => hnG h.symm⟩
        have hsd := card_sdiff_add_card_eq_card hsub2
        have h2c : ({(x.1, y.1), (y.1, x.1)} : Finset (V × V)).card = 2 := card_pair (fun h => hxyv (Prod.mk.inj h).1)
        change Rem.card + ({(x.1, y.1), (y.1, x.1)} : Finset (V × V)).card = MissH'.card at hsd; omega
      have hy_in_Sx : y.1 ∈ Sx := mem_filter.mpr ⟨mem_erase.mpr ⟨hxyv.symm, hyH'⟩, hnG⟩
      have hx_in_Sy : x.1 ∈ Sy := mem_filter.mpr ⟨mem_erase.mpr ⟨hxyv, hxH'⟩, fun h => hnG h.symm⟩
      -- Map `Sx.erase y.1` into `Rem` via BOTH `(x, z)` and `(z, x)` (disjoint!) AND `Sy.erase x.1` into `Rem` via `(y, w)` and `(w, y)`!
      let Ax := (Sx.erase y.1).image (fun z => (x.1, z)) ∪ (Sx.erase y.1).image (fun z => (z, x.1))
      let Ay := (Sy.erase x.1).image (fun w => (y.1, w)) ∪ (Sy.erase x.1).image (fun w => (w, y.1))
      have hAx_c : Ax.card = 2 * (Sx.erase y.1).card := by
        rw [card_union_of_disjoint (Finset.disjoint_left.mpr fun p h1 h2 => by
          obtain ⟨z1, hz1, rfl⟩ := mem_image.mp h1; obtain ⟨z2, hz2, hEq⟩ := mem_image.mp h2
          exact (mem_erase.mp (mem_filter.mp (erase_subset _ _ hz2)).1).1 (Prod.mk.inj hEq).1),
          card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
          card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)]; omega
      have hAy_c : Ay.card = 2 * (Sy.erase x.1).card := by
        rw [card_union_of_disjoint (Finset.disjoint_left.mpr fun p h1 h2 => by
          obtain ⟨w1, hw1, rfl⟩ := mem_image.mp h1; obtain ⟨w2, hw2, hEq⟩ := mem_image.mp h2
          exact (mem_erase.mp (mem_filter.mp (erase_subset _ _ hw2)).1).1 (Prod.mk.inj hEq).1),
          card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
          card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)]; omega
      have hAx_sub : Ax ⊆ Rem := fun p hp => by
        rcases mem_union.mp hp with h | h <;> obtain ⟨z, hz, rfl⟩ := mem_image.mp h
        · have hzy := (mem_erase.mp hz).1; have hzF := mem_filter.mp (erase_subset _ _ hz)
          exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_offDiag.mpr ⟨hxH', erase_subset _ _ hzF.1, (mem_erase.mp hzF.1).1.symm⟩, hzF.2⟩,
            by simp [hzy, hxyv]⟩
        · have hzy := (mem_erase.mp hz).1; have hzF := mem_filter.mp (erase_subset _ _ hz)
          exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_offDiag.mpr ⟨erase_subset _ _ hzF.1, hxH', (mem_erase.mp hzF.1).1⟩, fun hG => hzF.2 hG.symm⟩,
            by simp [hzy, (mem_erase.mp hzF.1).1]⟩
      have hAy_sub : Ay ⊆ Rem := fun p hp => by
        rcases mem_union.mp hp with h | h <;> obtain ⟨w, hw, rfl⟩ := mem_image.mp h
        · have hwx := (mem_erase.mp hw).1; have hwF := mem_filter.mp (erase_subset _ _ hw)
          exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_offDiag.mpr ⟨hyH', erase_subset _ _ hwF.1, (mem_erase.mp hwF.1).1.symm⟩, hwF.2⟩,
            by simp [hwx, hxyv.symm]⟩
        · have hwx := (mem_erase.mp hw).1; have hwF := mem_filter.mp (erase_subset _ _ hw)
          exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_offDiag.mpr ⟨erase_subset _ _ hwF.1, hyH', (mem_erase.mp hwF.1).1⟩, fun hG => hwF.2 hG.symm⟩,
            by simp [hwx, (mem_erase.mp hwF.1).1]⟩
      have hdisj_xy : Disjoint Ax Ay := Finset.disjoint_left.mpr fun p h1 h2 => by
        rcases mem_union.mp h1 with h1' | h1' <;> obtain ⟨z, hz, rfl⟩ := mem_image.mp h1' <;>
          rcases mem_union.mp h2 with h2' | h2' <;> obtain ⟨w, hw, hEq⟩ := mem_image.mp h2'
        · exact hxyv (Prod.mk.inj hEq).1.symm
        · exact (mem_erase.mp hz).1 (Prod.mk.inj hEq).2.symm
        · exact (mem_erase.mp hz).1 (Prod.mk.inj hEq).1.symm
        · exact hxyv (Prod.mk.inj hEq).2.symm
      have hle := card_le_card (union_subset hAx_sub hAy_sub)
      rw [card_union_of_disjoint hdisj_xy, hAx_c, hAy_c, card_erase_of_mem hy_in_Sx, card_erase_of_mem hx_in_Sy] at hle
      have hpos1 : 1 ≤ Sx.card := card_pos.mpr ⟨y.1, hy_in_Sx⟩
      have hpos2 : 1 ≤ Sy.card := card_pos.mpr ⟨x.1, hx_in_Sy⟩
      change Sx.card + Sy.card ≤ 3; omega
    -- Sum of `B'`-missing degrees of `x, y` is `<= 5` (each `b ∈ B'` misses `<= 1` of `H`, so can't miss BOTH `x, y`)!
    have hB'_miss_sum : (B'.filter fun b => ¬ G.Adj x.1 b).card + (B'.filter fun b => ¬ G.Adj y.1 b).card ≤ 5 := by
      have hd : Disjoint (B'.filter fun b => ¬ G.Adj x.1 b) (B'.filter fun b => ¬ G.Adj y.1 b) :=
        Finset.disjoint_left.mpr fun b h1 h2 => by
          have hbB' := (mem_filter.mp h1).1
          have hsub2 : ({x.1, y.1} : Finset V) ⊆ H.filter fun h => ¬ G.Adj b h := fun t ht => by
            simp only [mem_insert, mem_singleton] at ht; rcases ht with rfl | rfl
            · exact mem_filter.mpr ⟨erase_subset _ _ hxH', fun h => (mem_filter.mp h1).2 h.symm⟩
            · exact mem_filter.mpr ⟨erase_subset _ _ hyH', fun h => (mem_filter.mp h2).2 h.symm⟩
          have hle := card_le_card hsub2; rw [card_pair hxyv] at hle; have := hB'_miss1 b hbB'; omega
      rw [← card_union_of_disjoint hd]
      exact (card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))).trans (by omega)
    have hx_sum : degIn G H' x.1 + ((H'.erase x.1).filter fun z => ¬ G.Adj x.1 z).card = 5 := by
      rw [← degIn_erase_self G H' x.1]
      have h := Finset.card_filter_add_card_filter_not (s := H'.erase x.1) (p := G.Adj x.1)
      rw [card_erase_of_mem hxH', hH'c] at h; exact h
    have hy_sum : degIn G H' y.1 + ((H'.erase y.1).filter fun z => ¬ G.Adj y.1 z).card = 5 := by
      rw [← degIn_erase_self G H' y.1]
      have h := Finset.card_filter_add_card_filter_not (s := H'.erase y.1) (p := G.Adj y.1)
      rw [card_erase_of_mem hyH', hH'c] at h; exact h
    have hx_B : degIn G B' x.1 + (B'.filter fun b => ¬ G.Adj x.1 b).card = 5 := by
      have h := Finset.card_filter_add_card_filter_not (s := B') (p := G.Adj x.1); rw [hB'] at h; exact h
    have hy_B : degIn G B' y.1 + (B'.filter fun b => ¬ G.Adj y.1 b).card = 5 := by
      have h := Finset.card_filter_add_card_filter_not (s := B') (p := G.Adj y.1); rw [hB'] at h; exact h
    have hdisjH'B' : Disjoint H' B' := Disjoint.mono_left (erase_subset _ _) hdisj
    have hxK : degIn G H' x.1 + degIn G B' x.1 ≤ degIn K univ x := by
      have hEq : degIn G H' x.1 + degIn G B' x.1 = degIn G (H' ∪ B') x.1 := by
        unfold degIn; rw [filter_union, card_union_of_disjoint (Finset.disjoint_left.mpr fun z h1 h2 =>
          Finset.disjoint_left.mp hdisjH'B' (mem_filter.mp h1).1 (mem_filter.mp h2).1)]
      rw [hEq]; exact hdeg_ge x (H' ∪ B') (union_subset ((erase_subset _ _).trans subset_union_left) subset_union_right)
    have hyK : degIn G H' y.1 + degIn G B' y.1 ≤ degIn K univ y := by
      have hEq : degIn G H' y.1 + degIn G B' y.1 = degIn G (H' ∪ B') y.1 := by
        unfold degIn; rw [filter_union, card_union_of_disjoint (Finset.disjoint_left.mpr fun z h1 h2 =>
          Finset.disjoint_left.mp hdisjH'B' (mem_filter.mp h1).1 (mem_filter.mp h2).1)]
      rw [hEq]; exact hdeg_ge y (H' ∪ B') (union_subset ((erase_subset _ _).trans subset_union_left) subset_union_right)
    have := hcl x y hxy hnotK; omega
  -- Helper: any `x : W` with `x.1 ∈ H'` has `degIn K univ x >= 5`, and `>= 6` if it sees `>= 1` vertex of `B'` in `G`!
  have hH'_degK_lb : ∀ (x : W), x.1 ∈ H' → 5 + degIn G B' x.1 ≤ degIn K univ x := fun x hxH' => by
    let S1 : Finset W := univ.filter fun w => w.1 ∈ H'.erase x.1
    let S2 : Finset W := univ.filter fun w => w.1 ∈ B' ∧ G.Adj x.1 w.1
    have hdisj12 : Disjoint S1 S2 := Finset.disjoint_left.mpr fun w h1 h2 =>
      Finset.disjoint_left.mp hdisj (erase_subset _ _ (erase_subset _ _ (mem_filter.mp h1).2)) (mem_filter.mp h2).2.1
    have hsubK : S1 ∪ S2 ⊆ univ.filter (K.Adj x) := fun w hw => by
      rcases mem_union.mp hw with h1 | h2
      · have hwE := (mem_filter.mp h1).2
        exact mem_filter.mpr ⟨mem_univ _, hH'_clique x w hxH' (erase_subset _ _ hwE) (fun h => (mem_erase.mp hwE).1 (congrArg Subtype.val h).symm)⟩
      · exact mem_filter.mpr ⟨mem_univ _, hle (mem_filter.mp h2).2.2⟩
    have hS1c : S1.card = 5 := by
      have hbij : S1.card = (H'.erase x.1).card :=
        card_bij (fun w _ => w.1) (fun w hw => (mem_filter.mp hw).2) (fun _ _ _ _ h => Subtype.ext h)
          (fun z hz => ⟨⟨z, mem_union_left _ (erase_subset _ _ (erase_subset _ _ hz))⟩, mem_filter.mpr ⟨mem_univ _, hz⟩, rfl⟩)
      rw [hbij, card_erase_of_mem hxH', hH'c]
    have hS2c : S2.card = degIn G B' x.1 :=
      card_bij (fun w _ => w.1) (fun w hw => mem_filter.mpr (mem_filter.mp hw).2) (fun _ _ _ _ h => Subtype.ext h)
        (fun z hz => ⟨⟨z, mem_union_right _ (mem_filter.mp hz).1⟩, mem_filter.mpr ⟨mem_univ _, mem_filter.mp hz⟩, rfl⟩)
    have hle' := card_le_card hsubK; rw [card_union_of_disjoint hdisj12, hS1c, hS2c] at hle'; exact hle'
  -- Helper: any `b : W` (`b.1 ∈ B'`) missing `x : W` (`x.1 ∈ H'`) in `G` sees ALL 6 of `H.erase x.1` in `G` -> `degIn K univ b >= 6`!
  have hb_degK6 : ∀ (b : W), b.1 ∈ B' → 6 ≤ degIn K univ b := fun b hbB' => by
    have h1 := hB'_miss1 b.1 hbB'
    have hpart := Finset.card_filter_add_card_filter_not (s := H) (p := G.Adj b.1)
    rw [hH] at hpart; have h6 : 6 ≤ degIn G H b.1 := by change (H.filter (G.Adj b.1)).card ≥ 6; omega
    exact h6.trans (hdeg_ge b H subset_union_left)
  -- Step 2: Every `x : W` (`x.1 ∈ H'`) with `1 <= degIn G B' x.1` is FULL to `B'` in `K` (hence `degIn K univ x >= 10`)!
  have hH'_full_B' : ∀ (x : W), x.1 ∈ H' → 1 ≤ degIn G B' x.1 → ∀ (b : W), b.1 ∈ B' → K.Adj x b := fun x hxH' hpos b hbB' => by
    by_contra hnot
    have hne : x ≠ b := fun h => Finset.disjoint_left.mp hdisj (erase_subset _ _ hxH') (h ▸ hbB')
    have hx6 : 6 ≤ degIn K univ x := by have := hH'_degK_lb x hxH'; omega
    have hb6 := hb_degK6 b hbB'
    have := hcl x b hne hnot; omega
  have hH'_deg10 : ∀ (x : W), x.1 ∈ H' → 1 ≤ degIn G B' x.1 → 10 ≤ degIn K univ x := fun x hxH' hpos => by
    let S1 : Finset W := univ.filter fun w => w.1 ∈ H'.erase x.1
    let S2 : Finset W := univ.filter fun w => w.1 ∈ B'
    have hdisj12 : Disjoint S1 S2 := Finset.disjoint_left.mpr fun w h1 h2 =>
      Finset.disjoint_left.mp hdisj (erase_subset _ _ (erase_subset _ _ (mem_filter.mp h1).2)) (mem_filter.mp h2).2
    have hsubK : S1 ∪ S2 ⊆ univ.filter (K.Adj x) := fun w hw => by
      rcases mem_union.mp hw with h1 | h2
      · have hwE := (mem_filter.mp h1).2
        exact mem_filter.mpr ⟨mem_univ _, hH'_clique x w hxH' (erase_subset _ _ hwE) (fun h => (mem_erase.mp hwE).1 (congrArg Subtype.val h).symm)⟩
      · exact mem_filter.mpr ⟨mem_univ _, hH'_full_B' x hxH' hpos w (mem_filter.mp h2).2⟩
    have hS1c : S1.card = 5 := by
      have hbij : S1.card = (H'.erase x.1).card :=
        card_bij (fun w _ => w.1) (fun w hw => (mem_filter.mp hw).2) (fun _ _ _ _ h => Subtype.ext h)
          (fun z hz => ⟨⟨z, mem_union_left _ (erase_subset _ _ (erase_subset _ _ hz))⟩, mem_filter.mpr ⟨mem_univ _, hz⟩, rfl⟩)
      rw [hbij, card_erase_of_mem hxH', hH'c]
    have hS2c : S2.card = 5 := by
      have hbij : S2.card = B'.card :=
        card_bij (fun w _ => w.1) (fun w hw => (mem_filter.mp hw).2) (fun _ _ _ _ h => Subtype.ext h)
          (fun z hz => ⟨⟨z, mem_union_right _ hz⟩, mem_filter.mpr ⟨mem_univ _, hz⟩, rfl⟩)
      rw [hbij, hB']
    have hle' := card_le_card hsubK; rw [card_union_of_disjoint hdisj12, hS1c, hS2c] at hle'; exact hle'
  -- Step 3: Split on whether some `x_bad ∈ H'` misses all 5 of `B'` in `G`!
  let cw : W := ⟨c, mem_union_left _ hcH⟩
  have hcw2 : 2 ≤ degIn K univ cw := hc_deg2.trans (hdeg_ge cw W (subset_refl W))
  have hall_ge6 : ∀ w : W, 6 ≤ degIn K univ w := by
    by_cases hex0 : ∃ xb ∈ H', degIn G B' xb = 0
    · obtain ⟨xb, hxbH', hxb0⟩ := hex0
      -- Every `b ∈ B'` misses `xb` in `G`, hence is green to ALL of `H.erase xb` (including `c` and all 5 of `H'.erase xb`)!
      have hB'_all_other : ∀ b ∈ B', ∀ h ∈ H, h ≠ xb → G.Adj b h := fun b hbB' h hh hne => by
        by_contra hnot
        have hxb_miss : ¬ G.Adj b xb := fun hG => by
          have : b ∈ B'.filter (G.Adj xb) := mem_filter.mpr ⟨hbB', hG.symm⟩
          rw [card_eq_zero.mp hxb0] at this; exact notMem_empty _ this
        have hsub2 : ({h, xb} : Finset V) ⊆ H.filter fun t => ¬ G.Adj b t := fun t ht => by
          simp only [mem_insert, mem_singleton] at ht; rcases ht with rfl | rfl
          · exact mem_filter.mpr ⟨hh, hnot⟩
          · exact mem_filter.mpr ⟨erase_subset _ _ hxbH', hxb_miss⟩
        have hle := card_le_card hsub2; rw [card_pair hne] at hle; have := hB'_miss1 b hbB'; omega
      -- So every `x : W` (`x.1 ∈ H'.erase xb`) has `degIn G B' x.1 = 5 >= 1` -> `degIn K univ x >= 10`!
      -- Thus `cw` joins all 5 of `H'.erase xb` (`10 + 2 >= 12`), AND `cw` sees all 5 of `B'` in `G` -> `degIn K univ cw >= 10`!
      have hcw_adj_other : ∀ (x : W), x.1 ∈ H'.erase xb → K.Adj cw x := fun x hxE => by
        by_contra hnot
        have hxH' : x.1 ∈ H' := erase_subset _ _ hxE; have hne_xb : x.1 ≠ xb := (mem_erase.mp hxE).1
        have hpos : 1 ≤ degIn G B' x.1 := by
          obtain ⟨b0, hb0⟩ := card_pos.mp (by omega : 0 < B'.card)
          exact card_pos.mpr ⟨b0, mem_filter.mpr ⟨hb0, (hB'_all_other b0 hb0 x.1 (erase_subset _ _ hxH') hne_xb).symm⟩⟩
        have hx10 := hH'_deg10 x hxH' hpos
        have hcw_ne : cw ≠ x := fun h => (mem_erase.mp hxH').1 (congrArg Subtype.val h).symm
        have := hcl cw x hcw_ne hnot; omega
      have hcw10 : 10 ≤ degIn K univ cw := by
        let S1 : Finset W := univ.filter fun w => w.1 ∈ H'.erase xb
        let S2 : Finset W := univ.filter fun w => w.1 ∈ B'
        have hdisj12 : Disjoint S1 S2 := Finset.disjoint_left.mpr fun w h1 h2 =>
          Finset.disjoint_left.mp hdisj (erase_subset _ _ (erase_subset _ _ (mem_filter.mp h1).2)) (mem_filter.mp h2).2
        have hsubK : S1 ∪ S2 ⊆ univ.filter (K.Adj cw) := fun w hw => by
          rcases mem_union.mp hw with h1 | h2
          · exact mem_filter.mpr ⟨mem_univ _, hcw_adj_other w (mem_filter.mp h1).2⟩
          · exact mem_filter.mpr ⟨mem_univ _, hle (hB'_all_other w.1 (mem_filter.mp h2).2 c hcH (mem_erase.mp hxbH').1.symm).symm⟩
        have hS1c : S1.card = 5 := by
          have hbij : S1.card = (H'.erase xb).card :=
            card_bij (fun w _ => w.1) (fun w hw => (mem_filter.mp hw).2) (fun _ _ _ _ h => Subtype.ext h)
              (fun z hz => ⟨⟨z, mem_union_left _ (erase_subset _ _ (erase_subset _ _ hz))⟩, mem_filter.mpr ⟨mem_univ _, hz⟩, rfl⟩)
          rw [hbij, card_erase_of_mem hxbH', hH'c]
        have hS2c : S2.card = 5 := by
          have hbij : S2.card = B'.card :=
            card_bij (fun w _ => w.1) (fun w hw => (mem_filter.mp hw).2) (fun _ _ _ _ h => Subtype.ext h)
              (fun z hz => ⟨⟨z, mem_union_right _ hz⟩, mem_filter.mpr ⟨mem_univ _, hz⟩, rfl⟩)
          rw [hbij, hB']
        have hle' := card_le_card hsubK; rw [card_union_of_disjoint hdisj12, hS1c, hS2c] at hle'; exact hle'
      -- Now `cw` ALSO joins `⟨xb, _⟩` (`10 + 5 = 15 >= 12`), raising `degIn K univ xb >= 6`!
      have hxb_deg6 : ∀ (x : W), x.1 = xb → 6 ≤ degIn K univ x := fun x hxEq => by
        have hxH' : x.1 ∈ H' := hxEq ▸ hxbH'
        have hx5 : 5 ≤ degIn K univ x := by have := hH'_degK_lb x hxH'; omega
        have hKcx : K.Adj cw x := by
          by_contra hnot
          have hne : cw ≠ x := fun h => (mem_erase.mp hxH').1 (congrArg Subtype.val h).symm
          have := hcl cw x hne hnot; omega
        let S1 : Finset W := insert cw (univ.filter fun w => w.1 ∈ H'.erase x.1)
        have hsubK : S1 ⊆ univ.filter (K.Adj x) := fun w hw => by
          rcases mem_insert.mp hw with rfl | h1
          · exact mem_filter.mpr ⟨mem_univ _, hKcx.symm⟩
          · have hwE := (mem_filter.mp h1).2
            exact mem_filter.mpr ⟨mem_univ _, hH'_clique x w hxH' (erase_subset _ _ hwE) (fun h => (mem_erase.mp hwE).1 (congrArg Subtype.val h).symm)⟩
        have hcw_not : cw ∉ (univ : Finset W).filter fun w => w.1 ∈ H'.erase x.1 := fun hm =>
          (mem_erase.mp (erase_subset _ _ (mem_filter.mp hm).2)).1 rfl
        have hS1c : S1.card = 6 := by
          rw [card_insert_of_notMem hcw_not]
          have hbij : ((univ : Finset W).filter fun w => w.1 ∈ H'.erase x.1).card = (H'.erase x.1).card :=
            card_bij (fun w _ => w.1) (fun w hw => (mem_filter.mp hw).2) (fun _ _ _ _ h => Subtype.ext h)
              (fun z hz => ⟨⟨z, mem_union_left _ (erase_subset _ _ (erase_subset _ _ hz))⟩, mem_filter.mpr ⟨mem_univ _, hz⟩, rfl⟩)
          rw [hbij, card_erase_of_mem hxH', hH'c]
        exact hS1c.symm.le.trans (card_le_card hsubK)
      intro w
      rcases mem_union.mp w.2 with hwH | hwB'
      · by_cases hwc : w.1 = c
        · have : w = cw := Subtype.ext hwc; rw [this]; omega
        · have hwH' : w.1 ∈ H' := mem_erase.mpr ⟨hwc, hwH⟩
          by_cases hwxb : w.1 = xb
          · exact hxb_deg6 w hwxb
          · have hpos : 1 ≤ degIn G B' w.1 := by
              obtain ⟨b0, hb0⟩ := card_pos.mp (by omega : 0 < B'.card)
              exact card_pos.mpr ⟨b0, mem_filter.mpr ⟨hb0, (hB'_all_other b0 hb0 w.1 hwH hwxb).symm⟩⟩
            have := hH'_deg10 w hwH' hpos; omega
      · exact hb_degK6 w hwB'
    · push Not at hex0
      -- Every `x ∈ H'` has `1 <= degIn G B' x` -> `degIn K univ x >= 10` -> `cw` joins ALL 6 of `H'` (`10 + 2 >= 12`) -> `degIn K univ cw >= 6`!
      have hcw_H' : ∀ (x : W), x.1 ∈ H' → K.Adj cw x := fun x hxH' => by
        by_contra hnot
        have hpos : 1 ≤ degIn G B' x.1 := by have := hex0 x.1 hxH'; omega
        have hx10 := hH'_deg10 x hxH' hpos
        have hne : cw ≠ x := fun h => (mem_erase.mp hxH').1 (congrArg Subtype.val h).symm
        have := hcl cw x hne hnot; omega
      have hcw6 : 6 ≤ degIn K univ cw := by
        have hle : H'.card ≤ (univ.filter (K.Adj cw)).card :=
          card_le_card_of_injOn (fun z => if hz : z ∈ W then ⟨z, hz⟩ else cw)
            (fun z hz => by dsimp only; rw [dite_eq_left (mem_union_left _ (erase_subset _ _ hz))]; exact mem_filter.mpr ⟨mem_univ _, hcw_H' _ hz⟩)
            (fun z1 hz1 z2 hz2 hEq => by
              dsimp only at hEq; rw [dite_eq_left (mem_union_left _ (erase_subset _ _ hz1)), dite_eq_left (mem_union_left _ (erase_subset _ _ hz2))] at hEq
              exact congrArg Subtype.val hEq)
        rw [hH'c] at hle; exact hle
      intro w
      rcases mem_union.mp w.2 with hwH | hwB'
      · by_cases hwc : w.1 = c
        · have : w = cw := Subtype.ext hwc; rw [this]; exact hcw6
        · have hwH' : w.1 ∈ H' := mem_erase.mpr ⟨hwc, hwH⟩
          have hpos : 1 ≤ degIn G B' w.1 := by have := hex0 w.1 hwH'; omega
          have := hH'_deg10 w hwH' hpos; omega
      · exact hb_degK6 w hwB'
  exact hnoK (ordinary_ham_complete (n := 12) (by decide) hcardW fun u v huv => by
    by_contra hnot; have := hcl u v huv hnot; have := hall_ge6 u; have := hall_ge6 v; omega)

/-- **Seven-Label Closure, Part 2 (Paper lines 950-954):**
    Disjoint `H` (`|H| = 7`), `Bset` (`|Bset| = 6`), `Q` (`|Q| = 4`), `u ∉ H ∪ Bset ∪ Q`, blue 4-row on `(Q, H)`,
    `edgeCountIn R H <= 1`, every `v ∈ insert u Bset` has `<= 1` `R`-edge to `H`, all blue `H, Bset` links meet `b0 ∈ Bset`
    with `2 <= degIn B H b0`, and `¬ C_12 ⊑ B` -> `cycleGraph 12 ⊑ G`! -/
theorem seven_label_closure_star_in_B {R B G : SimpleGraph V}
    (hRB : Disjoint R B) (hRG : Disjoint R G) (hBG : Disjoint B G)
    {Q H Bset : Finset V} {u b0 : V}
    (hQ : Q.card = 4) (hH : H.card = 7) (hB : Bset.card = 6)
    (hQH : Disjoint Q H) (hQB : Disjoint Q Bset) (hHB : Disjoint H Bset)
    (huQ : u ∉ Q) (huH : u ∉ H) (huB : u ∉ Bset)
    (hQmiss : ∀ q ∈ Q, (H.filter fun h => ¬ B.Adj q h).card ≤ 1)
    (hHdegQ : ∀ h ∈ H, 2 ≤ (Q.filter (B.Adj h)).card)
    (hcovH : ∀ x ∈ H, ∀ y ∈ H, x ≠ y → R.Adj x y ∨ B.Adj x y ∨ G.Adj x y)
    (hcov_cross : ∀ h ∈ H, ∀ v ∈ insert u Bset, R.Adj h v ∨ B.Adj h v ∨ G.Adj h v)
    (hR_int : edgeCountIn R H ≤ 1)
    (hR_out : ∀ v ∈ insert u Bset, (H.filter (R.Adj v)).card ≤ 1)
    (hb0 : b0 ∈ Bset) (hb0_deg2 : 2 ≤ (H.filter (B.Adj b0)).card)
    (hb0_star : ∀ b ∈ Bset, b ≠ b0 → ∀ h ∈ H, ¬ B.Adj b h)
    (hnoB : ¬ (cycleGraph 12 ⊑ B)) :
    cycleGraph 12 ⊑ G := by
  let B' : Finset V := Bset.erase b0
  have hB'c : B'.card = 5 := by rw [card_erase_of_mem hb0, hB]
  have hHB' : Disjoint H B' := Disjoint.mono_right (erase_subset _ _) hHB
  obtain ⟨⟨c, hcH, hBc1⟩, _⟩ := blue_deg2_star_or_tri hQ (by omega) hQH hQmiss hHdegQ hnoB
    (Finset.disjoint_right.mp hQB hb0) (Finset.disjoint_right.mp hHB hb0) hb0_deg2
  let H' : Finset V := H.erase c
  have hH'c : H'.card = 6 := by rw [card_erase_of_mem hcH, hH]
  have hB'_miss1 : ∀ b ∈ B', (H.filter fun h => ¬ G.Adj b h).card ≤ 1 := fun b hb => by
    have hbB : b ∈ Bset := erase_subset _ _ hb; have hne : b ≠ b0 := (mem_erase.mp hb).1
    have hsub : H.filter (fun h => ¬ G.Adj b h) ⊆ H.filter (R.Adj b) := fun h hh => by
      have hhH := (mem_filter.mp hh).1; have hnG := (mem_filter.mp hh).2
      rcases hcov_cross h hhH b (mem_insert_of_mem hbB) with hR | hB' | hG
      · exact mem_filter.mpr ⟨hhH, hR.symm⟩
      · exact (hb0_star b hbB hne h hhH hB'.symm).elim
      · exact (hnG hG.symm).elim
    exact (card_le_card hsub).trans (hR_out b (mem_insert_of_mem hbB))
  by_cases hc2 : 2 ≤ degIn G (H ∪ B') c
  · have hH'_e : 13 ≤ edgeCountIn G H' := by
      have hsum := three_color_edge_sum hRB hRG hBG (S := H') fun x hx y hy hxy =>
        hcovH x (erase_subset _ _ hx) y (erase_subset _ _ hy) hxy
      rw [hH'c] at hsum
      have hR1 : edgeCountIn R H' ≤ 1 := (edgeCountIn_mono_set R (erase_subset _ _)).trans hR_int
      have hB1 : edgeCountIn B H' ≤ 1 := hBc1
      omega
    exact seven_label_star_case_deg2 hH hB'c hHB' hcH hH'_e hB'_miss1 hc2
  · -- Case 2: `degIn G (H ∪ B') c <= 1` -> `degIn B H b0 = 2`, `degIn B H u <= 2`, bipartite closure on `H' × (insert u B')`!
    have hc_le1 : degIn G H' c + degIn G B' c ≤ 1 := by
      have h1 : degIn G (H' ∪ B') c = degIn G H' c + degIn G B' c := by
        unfold degIn; rw [filter_union, card_union_of_disjoint (Finset.disjoint_left.mpr fun x h1 h2 =>
          Finset.disjoint_left.mp hHB' (erase_subset _ _ (mem_filter.mp h1).1) (mem_filter.mp h2).1)]
      have h2 : degIn G (H' ∪ B') c ≤ degIn G (H ∪ B') c :=
        card_le_card fun x hx => mem_filter.mpr ⟨Finset.union_subset_union (erase_subset c H) Subset.rfl (mem_filter.mp hx).1, (mem_filter.mp hx).2⟩
      omega
    -- `degIn R H' c <= 1`, so `degIn B H' c >= 6 - 1 - 1 = 4`, forcing `edgeCountIn B H >= 4`!
    have hcR_le1 : degIn R H' c ≤ 1 := by
      have h1 := edgeCountIn_erase R hcH; rw [← degIn_erase_self R H c] at h1
      change edgeCountIn R H = edgeCountIn R H' + degIn R H' c at h1; omega
    have hcB_ge4 : 4 ≤ degIn B H' c := by
      have hsub : H' ⊆ (H'.filter (R.Adj c)) ∪ ((H'.filter (B.Adj c)) ∪ (H'.filter (G.Adj c))) := fun x hx => by
        rcases hcovH c hcH x (erase_subset _ _ hx) (mem_erase.mp hx).1.symm with hR | hB' | hG
        · exact mem_union_left _ (mem_filter.mpr ⟨hx, hR⟩)
        · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hx, hB'⟩))
        · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hx, hG⟩))
      have hle := card_le_card hsub
      have hu1 := card_union_le (H'.filter (R.Adj c)) ((H'.filter (B.Adj c)) ∪ (H'.filter (G.Adj c)))
      have hu2 := card_union_le (H'.filter (B.Adj c)) (H'.filter (G.Adj c))
      change (H'.filter (R.Adj c) ∪ (H'.filter (B.Adj c) ∪ H'.filter (G.Adj c))).card ≤ degIn R H' c + _ at hu1
      change (H'.filter (B.Adj c) ∪ H'.filter (G.Adj c)).card ≤ degIn B H' c + degIn G H' c at hu2
      omega
    have heBH_ge4 : 4 ≤ edgeCountIn B H := by
      have h1 := edgeCountIn_erase B hcH; rw [← degIn_erase_self B H c] at h1
      change edgeCountIn B H = edgeCountIn B H' + degIn B H' c at h1; omega
    have hb0_eq2 : (H.filter (B.Adj b0)).card = 2 := by
      by_contra hne2
      have h3 := (blue_deg3_and_4_internal hQ (by omega) hQH hQmiss hHdegQ hnoB
        (Finset.disjoint_right.mp hQB hb0) (Finset.disjoint_right.mp hHB hb0)).1 (by omega)
      omega
    have hu_B_le2 : (H.filter (B.Adj u)).card ≤ 2 := by
      by_contra hgt2
      have h2 := (blue_two_outside_deg2 hQ (by omega) hQH hQmiss hHdegQ hnoB
        (fun h : u = b0 => huB (h ▸ hb0)) huQ huH (Finset.disjoint_right.mp hQB hb0) (Finset.disjoint_right.mp hHB hb0)
        (by omega) hb0_deg2).2
      omega
    have hu_miss3 : (H'.filter fun h => ¬ G.Adj h u).card ≤ 3 := by
      have hsub : H'.filter (fun h => ¬ G.Adj h u) ⊆ (H.filter (R.Adj u)) ∪ (H.filter (B.Adj u)) := fun h hh => by
        have hhH := erase_subset _ _ (mem_filter.mp hh).1; have hnG := (mem_filter.mp hh).2
        rcases hcov_cross h hhH u (mem_insert_self _ _) with hR | hB' | hG
        · exact mem_union_left _ (mem_filter.mpr ⟨hhH, hR.symm⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨hhH, hB'.symm⟩)
        · exact (hnG hG).elim
      have hle := (card_le_card hsub).trans (card_union_le _ _)
      have hR1 := hR_out u (mem_insert_self _ _); omega
    -- At least 4 of `B'` miss `c` in `G`, hence are FULL green to `H'`! Thus AT MOST 1 of `B'` misses ANY edge to `H'`!
    let B'bad : Finset V := B'.filter fun b => ¬ ∀ h ∈ H', G.Adj h b
    have hB'bad_le1 : B'bad.card ≤ 1 := by
      have hsub : B'bad ⊆ B'.filter (G.Adj c) := fun b hb => by
        have hbB' := (mem_filter.mp hb).1; have hnotall := (mem_filter.mp hb).2; push Not at hnotall
        obtain ⟨h0, hh0H', hnG0⟩ := hnotall
        refine mem_filter.mpr ⟨hbB', ?_⟩; by_contra hnGc
        have hsub2 : ({c, h0} : Finset V) ⊆ H.filter fun h => ¬ G.Adj b h := fun t ht => by
          simp only [mem_insert, mem_singleton] at ht; rcases ht with rfl | rfl
          · exact mem_filter.mpr ⟨hcH, fun h => hnGc h.symm⟩
          · exact mem_filter.mpr ⟨erase_subset _ _ hh0H', fun h => hnG0 h.symm⟩
        have hle := card_le_card hsub2; rw [card_pair (mem_erase.mp hh0H').1.symm] at hle
        have := hB'_miss1 b hbB'; omega
      have hle := card_le_card hsub; change B'bad.card ≤ degIn G B' c at hle; omega
    let B6 : Finset V := insert u B'
    have hB6c : B6.card = 6 := by rw [card_insert_of_notMem (fun h => huB (erase_subset _ _ h)), hB'c]
    have hH'B6 : Disjoint H' B6 := disjoint_insert_right.mpr ⟨fun h => huH (erase_subset _ _ h), Disjoint.mono_left (erase_subset _ _) hHB'⟩
    by_contra hnoG
    have hno6 : ¬ HasBipCycle (fun (x : H') (v : B6) => G.Adj x.1 v.1) 6 := fun h =>
      hnoG (bip_cycle_to_cycleGraph (by decide) hH'B6 h)
    have hcardH' : Fintype.card H' = 6 := by rw [Fintype.card_coe, hH'c]
    have hcardB6 : Fintype.card B6 = 6 := by rw [Fintype.card_coe, hB6c]
    obtain ⟨K, hsub, hnoK, hcl⟩ := exists_maximal_bip_no_cycle (by decide) hcardH' hcardB6
      (fun (x : H') (v : B6) => G.Adj x.1 v.1) hno6
    exact hnoK (bip_ham_complete (by decide) hcardH' hcardB6 fun x v => by
      by_contra hnot
      -- `x` misses `<= 2` in `B6` (only `u` and `B'bad`!), and `v` misses `<= 3` in `H'`!
      have hmx2 : (univ.filter fun v' : B6 => ¬ K x v').card ≤ 2 := by
        have hle : (univ.filter fun v' : B6 => ¬ K x v').card ≤ (insert u B'bad).card :=
          card_le_card_of_injOn Subtype.val
            (fun v' hv' => by
              have hnG : ¬ G.Adj x.1 v'.1 := fun hG => (mem_filter.mp hv').2 (hsub x v' hG)
              rcases mem_insert.mp v'.2 with hvu | hvB'
              · exact hvu ▸ mem_insert_self _ _
              · exact mem_insert_of_mem (mem_filter.mpr ⟨hvB', fun hall => hnG (hall x.1 x.2)⟩))
            (fun _ _ _ _ h => Subtype.ext h)
        exact hle.trans ((card_insert_le _ _).trans (by omega))
      have hmv3 : (univ.filter fun x' : H' => ¬ K x' v).card ≤ 3 := by
        have hle : (univ.filter fun x' : H' => ¬ K x' v).card ≤ (H'.filter fun h => ¬ G.Adj h v.1).card :=
          card_le_card_of_injOn Subtype.val (fun x' hx' => mem_filter.mpr ⟨x'.2, fun hG => (mem_filter.mp hx').2 (hsub x' v hG)⟩)
            (fun _ _ _ _ h => Subtype.ext h)
        rcases mem_insert.mp v.2 with hvu | hvB'
        · rw [hvu] at hle; exact hle.trans hu_miss3
        · have h1 : (H'.filter fun h => ¬ G.Adj h v.1).card ≤ (H.filter fun h => ¬ G.Adj v.1 h).card :=
            card_le_card fun h hh => mem_filter.mpr ⟨erase_subset _ _ (mem_filter.mp hh).1, fun hG => (mem_filter.mp hh).2 hG.symm⟩
          have := hB'_miss1 v.1 hvB'; omega
      have h1 := Finset.card_filter_add_card_filter_not (s := (univ : Finset B6)) (p := K x)
      have h2 := Finset.card_filter_add_card_filter_not (s := (univ : Finset H')) (p := fun x' => K x' v)
      rw [card_univ, hcardB6] at h1; rw [card_univ, hcardH'] at h2
      have h3 := hcl x v hnot; omega)

end SevenLabelClosures

/-! ## Section 6: Split Majority Families (Paper lines 966-983) -/

section SplitMajority

variable {V : Type*} [DecidableEq V]

omit [DecidableEq V] in
/-- Any bipartite relation on `S × T` with no two vertex-disjoint edges is either empty or a star. -/
private lemma bip_no_two_disj_is_star {S T : Finset V} {Adj : V → V → Prop}
    (hnd : ∀ s1 ∈ S, ∀ s2 ∈ S, s1 ≠ s2 → ∀ t1 ∈ T, ∀ t2 ∈ T, t1 ≠ t2 → ¬ (Adj s1 t1 ∧ Adj s2 t2)) :
    (∀ s ∈ S, ∀ t ∈ T, ¬ Adj s t) ∨
    (∃ s0 ∈ S, ∀ s ∈ S, s ≠ s0 → ∀ t ∈ T, ¬ Adj s t) ∨
    (∃ t0 ∈ T, ∀ t ∈ T, t ≠ t0 → ∀ s ∈ S, ¬ Adj s t) := by
  by_cases hem : ∀ s ∈ S, ∀ t ∈ T, ¬ Adj s t
  · exact Or.inl hem
  push Not at hem
  obtain ⟨s0, hs0, t0, ht0, h0⟩ := hem
  by_cases hs : ∃ s1 ∈ S, s1 ≠ s0 ∧ ∃ t1 ∈ T, Adj s1 t1
  · obtain ⟨s1, hs1, hs10, t1, ht1, h1⟩ := hs
    have ht10 : t1 = t0 := by
      by_contra hne; exact hnd s0 hs0 s1 hs1 hs10.symm t0 ht0 t1 ht1 (Ne.symm hne) ⟨h0, h1⟩
    rw [ht10] at h1
    refine Or.inr (Or.inr ⟨t0, ht0, fun t ht htt0 s hs hst => ?_⟩)
    by_cases hss0 : s = s0
    · rw [hss0] at hst; exact hnd s0 hs0 s1 hs1 hs10.symm t ht t0 ht0 htt0 ⟨hst, h1⟩
    · exact hnd s0 hs0 s hs (Ne.symm hss0) t0 ht0 t ht htt0.symm ⟨h0, hst⟩
  · push Not at hs
    exact Or.inr (Or.inl ⟨s0, hs0, fun s hsm hne t ht => hs s hsm hne t ht⟩)

/-- A `6 × 6` bipartite graph in `G` where every vertex misses `<= 2` neighbours contains `cycleGraph 12 ⊑ G`. -/
private lemma bip_6x6_miss2_c12 {G : SimpleGraph V} {A B : Finset V}
    (hA : A.card = 6) (hB : B.card = 6) (hdisj : Disjoint A B)
    (hmA : ∀ a ∈ A, (B.filter fun b => ¬ G.Adj a b).card ≤ 2)
    (hmB : ∀ b ∈ B, (A.filter fun a => ¬ G.Adj a b).card ≤ 2) :
    cycleGraph 12 ⊑ G := by
  by_contra hnoG
  have hno6 : ¬ HasBipCycle (fun (a : A) (b : B) => G.Adj a.1 b.1) 6 := fun h =>
    hnoG (bip_cycle_to_cycleGraph (by decide) hdisj h)
  have hcardA : Fintype.card A = 6 := by rw [Fintype.card_coe, hA]
  have hcardB : Fintype.card B = 6 := by rw [Fintype.card_coe, hB]
  obtain ⟨K, hsub, hnoK, hcl⟩ := exists_maximal_bip_no_cycle (by decide) hcardA hcardB
    (fun (a : A) (b : B) => G.Adj a.1 b.1) hno6
  exact hnoK (bip_ham_complete (by decide) hcardA hcardB fun a b => by
    by_contra hnot
    have hma : (univ.filter fun b' : B => ¬ K a b').card ≤ 2 :=
      (card_le_card_of_injOn (s := univ.filter fun b' : B => ¬ K a b') Subtype.val
        (fun b' hb' => mem_filter.mpr ⟨b'.2, fun hG => (mem_filter.mp hb').2 (hsub a b' hG)⟩)
        (fun _ _ _ _ h => Subtype.ext h)).trans (hmA a.1 a.2)
    have hmb : (univ.filter fun a' : A => ¬ K a' b).card ≤ 2 :=
      (card_le_card_of_injOn (s := univ.filter fun a' : A => ¬ K a' b) Subtype.val
        (fun a' ha' => mem_filter.mpr ⟨a'.2, fun hG => (mem_filter.mp ha').2 (hsub a' b hG)⟩)
        (fun _ _ _ _ h => Subtype.ext h)).trans (hmB b.1 b.2)
    have h1 := Finset.card_filter_add_card_filter_not (s := (univ : Finset B)) (p := K a)
    have h2 := Finset.card_filter_add_card_filter_not (s := (univ : Finset A)) (p := fun a' => K a' b)
    rw [card_univ, hcardB] at h1; rw [card_univ, hcardA] at h2
    have h3 := hcl a b hnot; omega)

/-- Four full rows plus a fifth row `w` of degree `>= 3` on `L` (`|L| >= 6`) yields a `C`-coloured 10-path
    between ANY two distinct labels `u ≠ v ∈ L`. -/
private lemma split_4full_ten_path {C : SimpleGraph V} {P L : Finset V} {w : V}
    (hP : P.card = 5) (hwP : w ∈ P) (hL : 6 ≤ L.card)
    (hfull : ∀ p ∈ P.erase w, ∀ x ∈ L, C.Adj p x)
    (hw3 : 3 ≤ (L.filter (C.Adj w)).card)
    {u v : V} (hu : u ∈ L) (hv : v ∈ L) (huv : u ≠ v) :
    HasBipPath (fun (p : P) (a : L) => C.Adj p.1 a.1) 5 ⟨u, hu⟩ ⟨v, hv⟩ := by
  obtain ⟨N3, hN3sub, hN3c⟩ := exists_subset_card_eq hw3
  have hN3L : N3 ⊆ L := hN3sub.trans (filter_subset _ _)
  let Base : Finset V := insert u (insert v N3)
  have hBaseL : Base ⊆ L := insert_subset hu (insert_subset hv hN3L)
  have hBase_le5 : Base.card ≤ 5 := (card_insert_le _ _).trans (by have := card_insert_le v N3; omega)
  have hrem : 6 - Base.card ≤ (L \ Base).card := by have := card_sdiff_add_card_eq_card hBaseL; omega
  obtain ⟨Pad, hPad_sub, hPad_c⟩ := exists_subset_card_eq hrem
  let S : Finset V := Base ∪ Pad
  have hSL : S ⊆ L := union_subset hBaseL (hPad_sub.trans sdiff_subset)
  have hSc : S.card = 6 := by
    rw [card_union_of_disjoint (Disjoint.mono_right hPad_sub disjoint_sdiff_self_right), hPad_c]; omega
  have huS : u ∈ S := mem_union_left _ (mem_insert_self _ _)
  have hvS : v ∈ S := mem_union_left _ (mem_insert_of_mem (mem_insert_self _ _))
  have hdeg3S : 3 ≤ (univ.filter (r9Aug1 P C ⟨u, huS⟩ ⟨v, hvS⟩ (some ⟨w, hwP⟩))).card := by
    have hle : N3.card ≤ (univ.filter (r9Aug1 P C ⟨u, huS⟩ ⟨v, hvS⟩ (some ⟨w, hwP⟩))).card :=
      card_le_card_of_injOn (fun x => if hx : x ∈ S then ⟨x, hx⟩ else ⟨u, huS⟩)
        (fun x hx => by
          have hxS : x ∈ S := mem_union_left _ (mem_insert_of_mem (mem_insert_of_mem hx))
          dsimp only; rw [dite_eq_left hxS]; exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp (hN3sub hx)).2⟩)
        (fun x1 hx1 x2 hx2 hEq => by
          dsimp only at hEq
          rw [dite_eq_left (mem_union_left _ (mem_insert_of_mem (mem_insert_of_mem hx1))),
              dite_eq_left (mem_union_left _ (mem_insert_of_mem (mem_insert_of_mem hx2)))] at hEq
          exact congrArg Subtype.val hEq)
    omega
  have hcyc := r9_bip_cycle_6_of_4_full_and_1_deg3 hP hSc (u := (⟨u, huS⟩ : S)) (v := ⟨v, hvS⟩)
    (fun h => huv (congrArg Subtype.val h)) (Or.inl rfl) (Or.inr rfl) ⟨w, hwP⟩
    (fun p hp s => hfull p.1 (mem_erase.mpr ⟨fun h => hp (Subtype.ext h), p.2⟩) s.1 (hSL s.2)) hdeg3S
  obtain ⟨xs, ys, hxs, hys, hy0, hy5, hadj⟩ :=
    bip_cycle_6_one_dummy_to_path hP (fun h => huv (congrArg Subtype.val h)) hcyc
  refine ⟨xs, fun i => ⟨(ys i).1, hSL (ys i).2⟩, hxs,
    fun a b hEq => hys (Subtype.ext (congrArg (Subtype.val : L → V) hEq)),
    Subtype.ext (congrArg (Subtype.val : S → V) hy0), Subtype.ext (congrArg (Subtype.val : S → V) hy5), hadj⟩

/-- In a split majority family with `¬ C_12 ⊑ R`, no `y ∈ Y` sees both `P1` and `P2` in `R`. -/
private lemma split_no_bridge {R : SimpleGraph V}
    {Rows Y A P1 P2 : Finset V} {w : V}
    (hRows : Rows.card = 9) (hdisj : Disjoint Rows Y)
    (hAsub : A ⊆ Y) (hA7 : 7 ≤ A.card)
    (hP1sub : P1 ⊆ Rows) (hP2sub : P2 ⊆ Rows) (hwRows : w ∈ Rows)
    (hP1 : P1.card = 4) (hP2 : P2.card = 4) (hP12 : Disjoint P1 P2)
    (hw1 : w ∉ P1) (hw2 : w ∉ P2)
    (hsplit : ∀ a ∈ A, Rows.filter (R.Adj a) = insert w P1 ∨ Rows.filter (R.Adj a) = insert w P2)
    (hA1_ge2 : 2 ≤ (A.filter fun a => Rows.filter (R.Adj a) = insert w P1).card)
    (hA2_ge2 : 2 ≤ (A.filter fun a => Rows.filter (R.Adj a) = insert w P2).card)
    (hnoR : ¬ (cycleGraph 12 ⊑ R))
    {y p1 p2 : V} (hy : y ∈ Y) (hp1 : p1 ∈ P1) (hp2 : p2 ∈ P2)
    (hRp1 : R.Adj y p1) (hRp2 : R.Adj y p2) :
    False := by
  let A1 := A.filter fun a => Rows.filter (R.Adj a) = insert w P1
  let A2 := A.filter fun a => Rows.filter (R.Adj a) = insert w P2
  have hdisj12 : Disjoint A1 A2 := Finset.disjoint_left.mpr fun a h1 h2 => by
    have hEq := (mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2
    have hm : p1 ∈ insert w P2 := hEq ▸ mem_insert_of_mem hp1
    rcases mem_insert.mp hm with rfl | hm2
    · exact hw1 hp1
    · exact Finset.disjoint_left.mp hP12 hp1 hm2
  have hsum : A1.card + A2.card = A.card := by
    rw [← card_union_of_disjoint hdisj12]; congr 1; ext a
    simp only [A1, A2, mem_union, mem_filter]
    exact ⟨fun h => h.elim And.left And.left, fun ha => (hsplit a ha).imp (And.intro ha) (And.intro ha)⟩
  have hyA1 : y ∉ A1 := fun hm => by
    have hEq := (mem_filter.mp hm).2
    have hmem : p2 ∈ insert w P1 := hEq ▸ mem_filter.mpr ⟨hP2sub hp2, hRp2⟩
    rcases mem_insert.mp hmem with rfl | hm1
    · exact hw2 hp2
    · exact Finset.disjoint_left.mp hP12 hm1 hp2
  have hyA2 : y ∉ A2 := fun hm => by
    have hEq := (mem_filter.mp hm).2
    have hmem : p1 ∈ insert w P2 := hEq ▸ mem_filter.mpr ⟨hP1sub hp1, hRp1⟩
    rcases mem_insert.mp hmem with rfl | hm2
    · exact hw1 hp1
    · exact Finset.disjoint_left.mp hP12 hp1 hm2
  let k1 : ℕ := min 4 A1.card
  have hk1_eq : k1 = min 4 A1.card := rfl
  have hA1_2 : 2 ≤ A1.card := hA1_ge2
  have hA2_2 : 2 ≤ A2.card := hA2_ge2
  obtain ⟨S1, hS1sub, hS1c⟩ := exists_subset_card_eq (Nat.min_le_right 4 A1.card : k1 ≤ A1.card)
  obtain ⟨S2, hS2sub, hS2c⟩ := exists_subset_card_eq (by omega : 5 - k1 ≤ A2.card)
  have hS1A : S1 ⊆ A := hS1sub.trans (filter_subset _ _)
  have hS2A : S2 ⊆ A := hS2sub.trans (filter_subset _ _)
  have hdisj_all : Disjoint (insert w (P1 ∪ P2)) (insert y (S1 ∪ S2)) :=
    Disjoint.mono (insert_subset hwRows (union_subset hP1sub hP2sub))
      (insert_subset hy (union_subset (hS1A.trans hAsub) (hS2A.trans hAsub))) hdisj
  have _ := hRows
  exact hnoR (split_bridge_cycle hP1 hP2 hP12 hw1 hw2
    (Disjoint.mono hS1sub hS2sub hdisj12) (by omega) (by omega)
    (by omega) hdisj_all
    (fun h => hyA1 (hS1sub h)) (fun h => hyA2 (hS2sub h))
    (fun s hs r hr => (mem_filter.mp ((mem_filter.mp (hS1sub hs)).2.symm ▸ hr)).2)
    (fun s hs r hr => (mem_filter.mp ((mem_filter.mp (hS2sub hs)).2.symm ▸ hr)).2)
    hp1 hp2 hRp1 hRp2)

/-- No two disjoint own-wing blue edges exist within `Xown × Pown` (Paper line 970, same-side). -/
private lemma split_own_wing_blue_no_two_disj_same {B : SimpleGraph V}
    {Pown Popp Xown Xopp Aown : Finset V}
    (hPown : Pown.card = 4) (hPopp : Popp.card = 4) (hPdisj : Disjoint Pown Popp)
    (hXdisj : Disjoint Xown Xopp) (hPX : Disjoint (Pown ∪ Popp) (Xown ∪ Xopp))
    (hXopp2 : 2 ≤ Xopp.card)
    (hfull_own : ∀ x ∈ Xown, ∀ q ∈ Popp, B.Adj x q)
    (hfull_opp : ∀ z ∈ Xopp, ∀ p ∈ Pown, B.Adj z p)
    (hAsub : Aown ⊆ Xown) (hA2 : 2 ≤ Aown.card) (hAnoB : ∀ a ∈ Aown, ∀ p ∈ Pown, ¬ B.Adj a p)
    (hnoB : ¬ (cycleGraph 12 ⊑ B))
    {x x' p p' : V} (hx : x ∈ Xown) (hx' : x' ∈ Xown) (hxx' : x ≠ x')
    (hp : p ∈ Pown) (hp' : p' ∈ Pown) (hpp' : p ≠ p')
    (hB1 : B.Adj x p) (hB2 : B.Adj x' p') :
    False := by
  have hxA : x ∉ Aown := fun hm => hAnoB x hm p hp hB1
  have hx'A : x' ∉ Aown := fun hm => hAnoB x' hm p' hp' hB2
  have hA_in : Aown ⊆ (Xown.erase x).erase x' := fun a ha =>
    mem_erase.mpr ⟨fun h => hx'A (h ▸ ha), mem_erase.mpr ⟨fun h => hxA (h ▸ ha), hAsub ha⟩⟩
  have hXrem2 : 2 ≤ ((Xown.erase x).erase x').card := hA2.trans (card_le_card hA_in)
  have hPrem2 : ((Pown.erase p).erase p').card = 2 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hpp'.symm, hp'⟩), card_erase_of_mem hp, hPown]
  obtain ⟨r1, r2, hr12, hrEq⟩ := card_eq_two.mp hPrem2
  have hr1E : r1 ∈ (Pown.erase p).erase p' := hrEq.symm ▸ mem_insert_self _ _
  have hr2E : r2 ∈ (Pown.erase p).erase p' := hrEq.symm ▸ mem_insert_of_mem (mem_singleton_self _)
  have hr1P : r1 ∈ Pown := erase_subset _ _ (erase_subset _ _ hr1E)
  have hr2P : r2 ∈ Pown := erase_subset _ _ (erase_subset _ _ hr2E)
  have hr1p : r1 ≠ p := (mem_erase.mp (erase_subset _ _ hr1E)).1
  have hr1p' : r1 ≠ p' := (mem_erase.mp hr1E).1
  have hr2p : r2 ≠ p := (mem_erase.mp (erase_subset _ _ hr2E)).1
  have hr2p' : r2 ≠ p' := (mem_erase.mp hr2E).1
  have hne_PP : ∀ a ∈ Pown, ∀ b ∈ Popp, a ≠ b := fun a ha b hb h => Finset.disjoint_left.mp hPdisj ha (h ▸ hb)
  have hne_XX : ∀ a ∈ Xown, ∀ b ∈ Xopp, a ≠ b := fun a ha b hb h => Finset.disjoint_left.mp hXdisj ha (h ▸ hb)
  have hne_PX1 : ∀ a ∈ Pown, ∀ b ∈ Xown, a ≠ b := fun a ha b hb h => Finset.disjoint_left.mp hPX (mem_union_left _ ha) (h ▸ mem_union_left _ hb)
  have hne_PX2 : ∀ a ∈ Pown, ∀ b ∈ Xopp, a ≠ b := fun a ha b hb h => Finset.disjoint_left.mp hPX (mem_union_left _ ha) (h ▸ mem_union_right _ hb)
  have hne_QX1 : ∀ a ∈ Popp, ∀ b ∈ Xown, a ≠ b := fun a ha b hb h => Finset.disjoint_left.mp hPX (mem_union_right _ ha) (h ▸ mem_union_left _ hb)
  have hne_QX2 : ∀ a ∈ Popp, ∀ b ∈ Xopp, a ≠ b := fun a ha b hb h => Finset.disjoint_left.mp hPX (mem_union_right _ ha) (h ▸ mem_union_right _ hb)
  by_cases hXopp3 : 3 ≤ Xopp.card
  · obtain ⟨y0, hy0E⟩ := card_pos.mp (by omega : 0 < ((Xown.erase x).erase x').card)
    have hy0X : y0 ∈ Xown := erase_subset _ _ (erase_subset _ _ hy0E)
    have hy0x : y0 ≠ x := (mem_erase.mp (erase_subset _ _ hy0E)).1
    have hy0x' : y0 ≠ x' := (mem_erase.mp hy0E).1
    obtain ⟨Q2, hQ2s, hQ2c⟩ := exists_subset_card_eq (by omega : 2 ≤ Popp.card)
    obtain ⟨q0, q1, hq01, hqEq⟩ := card_eq_two.mp hQ2c
    have hq0 : q0 ∈ Popp := hQ2s (hqEq.symm ▸ mem_insert_self _ _)
    have hq1 : q1 ∈ Popp := hQ2s (hqEq.symm ▸ mem_insert_of_mem (mem_singleton_self _))
    obtain ⟨Z3, hZ3s, hZ3c⟩ := exists_subset_card_eq hXopp3
    obtain ⟨z0, z1, z2, hz01, hz02, hz12, hzEq⟩ := card_eq_three.mp hZ3c
    have hz0 : z0 ∈ Xopp := hZ3s (hzEq.symm ▸ mem_insert_self _ _)
    have hz1 : z1 ∈ Xopp := hZ3s (hzEq.symm ▸ mem_insert_of_mem (mem_insert_self _ _))
    have hz2 : z2 ∈ Xopp := hZ3s (hzEq.symm ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
    let L : List V := [p, x, q0, y0, q1, x', p', z0, r1, z1, r2, z2]
    have hnd : L.Nodup := by
      simp only [L, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
      refine ⟨⟨hne_PX1 p hp x hx, hne_PP p hp q0 hq0, hne_PX1 p hp y0 hy0X, hne_PP p hp q1 hq1, hne_PX1 p hp x' hx',
               hpp', hne_PX2 p hp z0 hz0, hr1p.symm, hne_PX2 p hp z1 hz1, hr2p.symm, hne_PX2 p hp z2 hz2⟩,
              ⟨(hne_QX1 q0 hq0 x hx).symm, hy0x.symm, (hne_QX1 q1 hq1 x hx).symm, hxx', (hne_PX1 p' hp' x hx).symm,
               hne_XX x hx z0 hz0, (hne_PX1 r1 hr1P x hx).symm, hne_XX x hx z1 hz1, (hne_PX1 r2 hr2P x hx).symm, hne_XX x hx z2 hz2⟩,
              ⟨hne_QX1 q0 hq0 y0 hy0X, hq01, hne_QX1 q0 hq0 x' hx', (hne_PP p' hp' q0 hq0).symm, hne_QX2 q0 hq0 z0 hz0,
               (hne_PP r1 hr1P q0 hq0).symm, hne_QX2 q0 hq0 z1 hz1, (hne_PP r2 hr2P q0 hq0).symm, hne_QX2 q0 hq0 z2 hz2⟩,
              ⟨(hne_QX1 q1 hq1 y0 hy0X).symm, hy0x', (hne_PX1 p' hp' y0 hy0X).symm, hne_XX y0 hy0X z0 hz0,
               (hne_PX1 r1 hr1P y0 hy0X).symm, hne_XX y0 hy0X z1 hz1, (hne_PX1 r2 hr2P y0 hy0X).symm, hne_XX y0 hy0X z2 hz2⟩,
              ⟨hne_QX1 q1 hq1 x' hx', (hne_PP p' hp' q1 hq1).symm, hne_QX2 q1 hq1 z0 hz0, (hne_PP r1 hr1P q1 hq1).symm,
               hne_QX2 q1 hq1 z1 hz1, (hne_PP r2 hr2P q1 hq1).symm, hne_QX2 q1 hq1 z2 hz2⟩,
              ⟨(hne_PX1 p' hp' x' hx').symm, hne_XX x' hx' z0 hz0, (hne_PX1 r1 hr1P x' hx').symm, hne_XX x' hx' z1 hz1,
               (hne_PX1 r2 hr2P x' hx').symm, hne_XX x' hx' z2 hz2⟩,
              ⟨hne_PX2 p' hp' z0 hz0, hr1p'.symm, hne_PX2 p' hp' z1 hz1, hr2p'.symm, hne_PX2 p' hp' z2 hz2⟩,
              ⟨(hne_PX2 r1 hr1P z0 hz0).symm, hz01, (hne_PX2 r2 hr2P z0 hz0).symm, hz02⟩,
              ⟨hne_PX2 r1 hr1P z1 hz1, hr12, hne_PX2 r1 hr1P z2 hz2⟩,
              ⟨(hne_PX2 r2 hr2P z1 hz1).symm, hz12⟩,
              hne_PX2 r2 hr2P z2 hz2⟩
    have hch : L.IsChain B.Adj := by
      simp only [L, List.isChain_cons_cons, List.isChain_singleton, and_true]
      exact ⟨hB1.symm, hfull_own x hx q0 hq0, (hfull_own y0 hy0X q0 hq0).symm, hfull_own y0 hy0X q1 hq1,
        (hfull_own x' hx' q1 hq1).symm, hB2, (hfull_opp z0 hz0 p' hp').symm, hfull_opp z0 hz0 r1 hr1P,
        (hfull_opp z1 hz1 r1 hr1P).symm, hfull_opp z1 hz1 r2 hr2P, (hfull_opp z2 hz2 r2 hr2P).symm⟩
    exact hnoB (cycle12_of_list L rfl hnd hch (hfull_opp z2 hz2 p hp))
  · obtain ⟨Y2, hY2s, hY2c⟩ := exists_subset_card_eq hXrem2
    obtain ⟨y0, y1, hy01, hyEq⟩ := card_eq_two.mp hY2c
    have hy0E : y0 ∈ (Xown.erase x).erase x' := hY2s (hyEq.symm ▸ mem_insert_self _ _)
    have hy1E : y1 ∈ (Xown.erase x).erase x' := hY2s (hyEq.symm ▸ mem_insert_of_mem (mem_singleton_self _))
    have hy0X : y0 ∈ Xown := erase_subset _ _ (erase_subset _ _ hy0E)
    have hy1X : y1 ∈ Xown := erase_subset _ _ (erase_subset _ _ hy1E)
    have hy0x : y0 ≠ x := (mem_erase.mp (erase_subset _ _ hy0E)).1
    have hy0x' : y0 ≠ x' := (mem_erase.mp hy0E).1
    have hy1x : y1 ≠ x := (mem_erase.mp (erase_subset _ _ hy1E)).1
    have hy1x' : y1 ≠ x' := (mem_erase.mp hy1E).1
    obtain ⟨Q3, hQ3s, hQ3c⟩ := exists_subset_card_eq (by omega : 3 ≤ Popp.card)
    obtain ⟨q0, q1, q2, hq01, hq02, hq12, hqEq⟩ := card_eq_three.mp hQ3c
    have hq0 : q0 ∈ Popp := hQ3s (hqEq.symm ▸ mem_insert_self _ _)
    have hq1 : q1 ∈ Popp := hQ3s (hqEq.symm ▸ mem_insert_of_mem (mem_insert_self _ _))
    have hq2 : q2 ∈ Popp := hQ3s (hqEq.symm ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
    obtain ⟨Z2, hZ2s, hZ2c⟩ := exists_subset_card_eq hXopp2
    obtain ⟨z0, z1, hz01, hzEq⟩ := card_eq_two.mp hZ2c
    have hz0 : z0 ∈ Xopp := hZ2s (hzEq.symm ▸ mem_insert_self _ _)
    have hz1 : z1 ∈ Xopp := hZ2s (hzEq.symm ▸ mem_insert_of_mem (mem_singleton_self _))
    let L : List V := [p, x, q0, y0, q1, y1, q2, x', p', z0, r1, z1]
    have hnd : L.Nodup := by
      simp only [L, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
      refine ⟨⟨hne_PX1 p hp x hx, hne_PP p hp q0 hq0, hne_PX1 p hp y0 hy0X, hne_PP p hp q1 hq1, hne_PX1 p hp y1 hy1X,
               hne_PP p hp q2 hq2, hne_PX1 p hp x' hx', hpp', hne_PX2 p hp z0 hz0, hr1p.symm, hne_PX2 p hp z1 hz1⟩,
              ⟨(hne_QX1 q0 hq0 x hx).symm, hy0x.symm, (hne_QX1 q1 hq1 x hx).symm, hy1x.symm, (hne_QX1 q2 hq2 x hx).symm,
               hxx', (hne_PX1 p' hp' x hx).symm, hne_XX x hx z0 hz0, (hne_PX1 r1 hr1P x hx).symm, hne_XX x hx z1 hz1⟩,
              ⟨hne_QX1 q0 hq0 y0 hy0X, hq01, hne_QX1 q0 hq0 y1 hy1X, hq02, hne_QX1 q0 hq0 x' hx',
               (hne_PP p' hp' q0 hq0).symm, hne_QX2 q0 hq0 z0 hz0, (hne_PP r1 hr1P q0 hq0).symm, hne_QX2 q0 hq0 z1 hz1⟩,
              ⟨(hne_QX1 q1 hq1 y0 hy0X).symm, hy01, (hne_QX1 q2 hq2 y0 hy0X).symm, hy0x', (hne_PX1 p' hp' y0 hy0X).symm,
               hne_XX y0 hy0X z0 hz0, (hne_PX1 r1 hr1P y0 hy0X).symm, hne_XX y0 hy0X z1 hz1⟩,
              ⟨hne_QX1 q1 hq1 y1 hy1X, hq12, hne_QX1 q1 hq1 x' hx', (hne_PP p' hp' q1 hq1).symm, hne_QX2 q1 hq1 z0 hz0,
               (hne_PP r1 hr1P q1 hq1).symm, hne_QX2 q1 hq1 z1 hz1⟩,
              ⟨(hne_QX1 q2 hq2 y1 hy1X).symm, hy1x', (hne_PX1 p' hp' y1 hy1X).symm, hne_XX y1 hy1X z0 hz0,
               (hne_PX1 r1 hr1P y1 hy1X).symm, hne_XX y1 hy1X z1 hz1⟩,
              ⟨hne_QX1 q2 hq2 x' hx', (hne_PP p' hp' q2 hq2).symm, hne_QX2 q2 hq2 z0 hz0, (hne_PP r1 hr1P q2 hq2).symm,
               hne_QX2 q2 hq2 z1 hz1⟩,
              ⟨(hne_PX1 p' hp' x' hx').symm, hne_XX x' hx' z0 hz0, (hne_PX1 r1 hr1P x' hx').symm, hne_XX x' hx' z1 hz1⟩,
              ⟨hne_PX2 p' hp' z0 hz0, hr1p'.symm, hne_PX2 p' hp' z1 hz1⟩,
              ⟨(hne_PX2 r1 hr1P z0 hz0).symm, hz01⟩,
              hne_PX2 r1 hr1P z1 hz1⟩
    have hch : L.IsChain B.Adj := by
      simp only [L, List.isChain_cons_cons, List.isChain_singleton, and_true]
      exact ⟨hB1.symm, hfull_own x hx q0 hq0, (hfull_own y0 hy0X q0 hq0).symm, hfull_own y0 hy0X q1 hq1,
        (hfull_own y1 hy1X q1 hq1).symm, hfull_own y1 hy1X q2 hq2, (hfull_own x' hx' q2 hq2).symm, hB2,
        (hfull_opp z0 hz0 p' hp').symm, hfull_opp z0 hz0 r1 hr1P, (hfull_opp z1 hz1 r1 hr1P).symm⟩
    exact hnoB (cycle12_of_list L rfl hnd hch (hfull_opp z1 hz1 p hp))

/-- No two opposite-wing own-wing blue edges exist (`X1 × P1` and `X2 × P2`, Paper line 970). -/
private lemma split_own_wing_blue_no_opp {B : SimpleGraph V}
    {P1 P2 X1 X2 A1 A2 : Finset V}
    (hP1 : P1.card = 4) (hP2 : P2.card = 4) (hPdisj : Disjoint P1 P2)
    (hXdisj : Disjoint X1 X2) (hPX : Disjoint (P1 ∪ P2) (X1 ∪ X2))
    (hfull12 : ∀ x ∈ X1, ∀ q ∈ P2, B.Adj x q)
    (hfull21 : ∀ y ∈ X2, ∀ p ∈ P1, B.Adj y p)
    (hA1s : A1 ⊆ X1) (hA1c : 2 ≤ A1.card) (hA1noB : ∀ a ∈ A1, ∀ p ∈ P1, ¬ B.Adj a p)
    (hA2s : A2 ⊆ X2) (hA2c : 2 ≤ A2.card) (hA2noB : ∀ a ∈ A2, ∀ q ∈ P2, ¬ B.Adj a q)
    (hnoB : ¬ (cycleGraph 12 ⊑ B))
    {x p1 y p2 : V} (hx : x ∈ X1) (hp1 : p1 ∈ P1) (hB1 : B.Adj x p1)
    (hy : y ∈ X2) (hp2 : p2 ∈ P2) (hB2 : B.Adj y p2) :
    False := by
  have hxA1 : x ∉ A1 := fun hm => hA1noB x hm p1 hp1 hB1
  have hyA2 : y ∉ A2 := fun hm => hA2noB y hm p2 hp2 hB2
  obtain ⟨X1sub, hX1s, hX1c⟩ := exists_subset_card_eq (by
    have hsub : A1 ⊆ X1.erase x := fun a ha => mem_erase.mpr ⟨fun h => hxA1 (h ▸ ha), hA1s ha⟩
    exact hA1c.trans (card_le_card hsub) : 2 ≤ (X1.erase x).card)
  obtain ⟨x1, x2, hx12, hxEq⟩ := card_eq_two.mp hX1c
  have hx1E := hX1s (hxEq.symm ▸ mem_insert_self _ _)
  have hx2E := hX1s (hxEq.symm ▸ mem_insert_of_mem (mem_singleton_self _))
  obtain ⟨X2sub, hX2s, hX2c⟩ := exists_subset_card_eq (by
    have hsub : A2 ⊆ X2.erase y := fun a ha => mem_erase.mpr ⟨fun h => hyA2 (h ▸ ha), hA2s ha⟩
    exact hA2c.trans (card_le_card hsub) : 2 ≤ (X2.erase y).card)
  obtain ⟨y1, y2, hy12, hyEq⟩ := card_eq_two.mp hX2c
  have hy1E := hX2s (hyEq.symm ▸ mem_insert_self _ _)
  have hy2E := hX2s (hyEq.symm ▸ mem_insert_of_mem (mem_singleton_self _))
  obtain ⟨R2, hR2s, hR2c⟩ := exists_subset_card_eq (by rw [card_erase_of_mem hp1, hP1]; decide : 2 ≤ (P1.erase p1).card)
  obtain ⟨r1, r2, hr12, hrEq⟩ := card_eq_two.mp hR2c
  have hr1E := hR2s (hrEq.symm ▸ mem_insert_self _ _)
  have hr2E := hR2s (hrEq.symm ▸ mem_insert_of_mem (mem_singleton_self _))
  obtain ⟨Q2, hQ2s, hQ2c⟩ := exists_subset_card_eq (by rw [card_erase_of_mem hp2, hP2]; decide : 2 ≤ (P2.erase p2).card)
  obtain ⟨q1, q2, hq12, hqEq⟩ := card_eq_two.mp hQ2c
  have hq1E := hQ2s (hqEq.symm ▸ mem_insert_self _ _)
  have hq2E := hQ2s (hqEq.symm ▸ mem_insert_of_mem (mem_singleton_self _))
  have hx1 : x1 ∈ X1 := erase_subset _ _ hx1E; have hx2 : x2 ∈ X1 := erase_subset _ _ hx2E
  have hy1 : y1 ∈ X2 := erase_subset _ _ hy1E; have hy2 : y2 ∈ X2 := erase_subset _ _ hy2E
  have hr1 : r1 ∈ P1 := erase_subset _ _ hr1E; have hr2 : r2 ∈ P1 := erase_subset _ _ hr2E
  have hq1 : q1 ∈ P2 := erase_subset _ _ hq1E; have hq2 : q2 ∈ P2 := erase_subset _ _ hq2E
  have hne_PP : ∀ a ∈ P1, ∀ b ∈ P2, a ≠ b := fun a ha b hb h => Finset.disjoint_left.mp hPdisj ha (h ▸ hb)
  have hne_XX : ∀ a ∈ X1, ∀ b ∈ X2, a ≠ b := fun a ha b hb h => Finset.disjoint_left.mp hXdisj ha (h ▸ hb)
  have hne_P1X1 : ∀ a ∈ P1, ∀ b ∈ X1, a ≠ b := fun a ha b hb h => Finset.disjoint_left.mp hPX (mem_union_left _ ha) (h ▸ mem_union_left _ hb)
  have hne_P1X2 : ∀ a ∈ P1, ∀ b ∈ X2, a ≠ b := fun a ha b hb h => Finset.disjoint_left.mp hPX (mem_union_left _ ha) (h ▸ mem_union_right _ hb)
  have hne_P2X1 : ∀ a ∈ P2, ∀ b ∈ X1, a ≠ b := fun a ha b hb h => Finset.disjoint_left.mp hPX (mem_union_right _ ha) (h ▸ mem_union_left _ hb)
  have hne_P2X2 : ∀ a ∈ P2, ∀ b ∈ X2, a ≠ b := fun a ha b hb h => Finset.disjoint_left.mp hPX (mem_union_right _ ha) (h ▸ mem_union_right _ hb)
  let L : List V := [p1, x, q1, x1, q2, x2, p2, y, r1, y1, r2, y2]
  have hnd : L.Nodup := by
    simp only [L, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
    refine ⟨⟨hne_P1X1 p1 hp1 x hx, hne_PP p1 hp1 q1 hq1, hne_P1X1 p1 hp1 x1 hx1, hne_PP p1 hp1 q2 hq2, hne_P1X1 p1 hp1 x2 hx2,
             hne_PP p1 hp1 p2 hp2, hne_P1X2 p1 hp1 y hy, (mem_erase.mp hr1E).1.symm, hne_P1X2 p1 hp1 y1 hy1,
             (mem_erase.mp hr2E).1.symm, hne_P1X2 p1 hp1 y2 hy2⟩,
            ⟨(hne_P2X1 q1 hq1 x hx).symm, (mem_erase.mp hx1E).1.symm, (hne_P2X1 q2 hq2 x hx).symm, (mem_erase.mp hx2E).1.symm,
             (hne_P2X1 p2 hp2 x hx).symm, hne_XX x hx y hy, (hne_P1X1 r1 hr1 x hx).symm, hne_XX x hx y1 hy1,
             (hne_P1X1 r2 hr2 x hx).symm, hne_XX x hx y2 hy2⟩,
            ⟨hne_P2X1 q1 hq1 x1 hx1, hq12, hne_P2X1 q1 hq1 x2 hx2, (mem_erase.mp hq1E).1, hne_P2X2 q1 hq1 y hy,
             (hne_PP r1 hr1 q1 hq1).symm, hne_P2X2 q1 hq1 y1 hy1, (hne_PP r2 hr2 q1 hq1).symm, hne_P2X2 q1 hq1 y2 hy2⟩,
            ⟨(hne_P2X1 q2 hq2 x1 hx1).symm, hx12, (hne_P2X1 p2 hp2 x1 hx1).symm, hne_XX x1 hx1 y hy,
             (hne_P1X1 r1 hr1 x1 hx1).symm, hne_XX x1 hx1 y1 hy1, (hne_P1X1 r2 hr2 x1 hx1).symm, hne_XX x1 hx1 y2 hy2⟩,
            ⟨hne_P2X1 q2 hq2 x2 hx2, (mem_erase.mp hq2E).1, hne_P2X2 q2 hq2 y hy, (hne_PP r1 hr1 q2 hq2).symm,
             hne_P2X2 q2 hq2 y1 hy1, (hne_PP r2 hr2 q2 hq2).symm, hne_P2X2 q2 hq2 y2 hy2⟩,
            ⟨(hne_P2X1 p2 hp2 x2 hx2).symm, hne_XX x2 hx2 y hy, (hne_P1X1 r1 hr1 x2 hx2).symm, hne_XX x2 hx2 y1 hy1,
             (hne_P1X1 r2 hr2 x2 hx2).symm, hne_XX x2 hx2 y2 hy2⟩,
            ⟨hne_P2X2 p2 hp2 y hy, (hne_PP r1 hr1 p2 hp2).symm, hne_P2X2 p2 hp2 y1 hy1, (hne_PP r2 hr2 p2 hp2).symm,
             hne_P2X2 p2 hp2 y2 hy2⟩,
            ⟨(hne_P1X2 r1 hr1 y hy).symm, (mem_erase.mp hy1E).1.symm, (hne_P1X2 r2 hr2 y hy).symm, (mem_erase.mp hy2E).1.symm⟩,
            ⟨hne_P1X2 r1 hr1 y1 hy1, hr12, hne_P1X2 r1 hr1 y2 hy2⟩,
            ⟨(hne_P1X2 r2 hr2 y1 hy1).symm, hy12⟩,
            hne_P1X2 r2 hr2 y2 hy2⟩
  have hch : L.IsChain B.Adj := by
    simp only [L, List.isChain_cons_cons, List.isChain_singleton, and_true]
    exact ⟨hB1.symm, hfull12 x hx q1 hq1, (hfull12 x1 hx1 q1 hq1).symm, hfull12 x1 hx1 q2 hq2,
      (hfull12 x2 hx2 q2 hq2).symm, hfull12 x2 hx2 p2 hp2, hB2.symm, hfull21 y hy r1 hr1,
      (hfull21 y1 hy1 r1 hr1).symm, hfull21 y1 hy1 r2 hr2, (hfull21 y2 hy2 r2 hr2).symm⟩
  exact hnoB (cycle12_of_list L rfl hnd hch (hfull21 y2 hy2 p1 hp1))

/-- Unified Subbranch A1 of split majority (Paper lines 976-978):
    `H` (`|H| >= 7`), `X2` (`|H| + |X2| = 13`, `2 <= |X2|`), `x_disc ∉ H ∪ X2`, `Y = insert x_disc (H ∪ X2)`.
    `P4 × H` full `R`, `deg_R(w, H) >= 3`, `Q4 × H` full `B`, `X2 × P4` full `B`, `X2 × Q4` full `R`. -/
private lemma split_branch_A1_unified {R B G : SimpleGraph V}
    (hRB : Disjoint R B) (hRG : Disjoint R G) (hBG : Disjoint B G)
    {P4 Q4 H X2 : Finset V} {w x_disc : V}
    (hP4 : P4.card = 4) (hQ4 : Q4.card = 4) (hH7 : 7 ≤ H.card) (hHX13 : H.card + X2.card = 13)
    (hPQ : Disjoint P4 Q4) (hwP : w ∉ P4) (hwQ : w ∉ Q4)
    (hHX : Disjoint H X2) (hxdH : x_disc ∉ H) (hxdX : x_disc ∉ X2)
    (hRowsY : Disjoint (insert w (P4 ∪ Q4)) (insert x_disc (H ∪ X2)))
    (hP4H : ∀ p ∈ P4, ∀ h ∈ H, R.Adj p h)
    (hwH3 : 3 ≤ (H.filter (R.Adj w)).card)
    (hwHcov : ∀ h ∈ H, R.Adj w h ∨ B.Adj w h)
    (hQ4H : ∀ q ∈ Q4, ∀ h ∈ H, B.Adj q h)
    (hX2P4 : ∀ y ∈ X2, ∀ p ∈ P4, B.Adj y p)
    (hX2Q4 : ∀ y ∈ X2, ∀ q ∈ Q4, R.Adj y q)
    (hwX2cov : ∀ y ∈ X2, R.Adj w y ∨ B.Adj w y)
    (hYcov : ∀ u ∈ insert x_disc (H ∪ X2), ∀ v ∈ insert x_disc (H ∪ X2), u ≠ v → R.Adj u v ∨ B.Adj u v ∨ G.Adj u v)
    (hG56 : edgeCountIn G (insert x_disc (H ∪ X2)) ≤ 56) :
    cycleGraph 12 ⊑ R ∨ cycleGraph 12 ⊑ B ∨ cycleGraph 12 ⊑ G := by
  let P5 : Finset V := insert w P4
  let Z : Finset V := insert x_disc X2
  have hP5c : P5.card = 5 := by rw [card_insert_of_notMem hwP, hP4]
  have hZc : Z.card = X2.card + 1 := card_insert_of_notMem hxdX
  have hHZ_eq : H ∪ Z = insert x_disc (H ∪ X2) := by
    ext v; simp only [Z, mem_union, mem_insert]; tauto
  have hHZ_disj : Disjoint H Z := disjoint_insert_right.mpr ⟨hxdH, hHX⟩
  have hP5Q4 : Disjoint P5 Q4 := disjoint_insert_left.mpr ⟨hwQ, hPQ⟩
  have hP5H : Disjoint P5 H := Disjoint.mono (insert_subset (mem_insert_self _ _) (subset_union_left.trans (subset_insert _ _)))
    (subset_union_left.trans (subset_insert _ _)) hRowsY
  have hP5Z : Disjoint P5 Z := Disjoint.mono (insert_subset (mem_insert_self _ _) (subset_union_left.trans (subset_insert _ _)))
    (insert_subset (mem_insert_self _ _) (subset_union_right.trans (subset_insert _ _))) hRowsY
  have hQ4H_disj : Disjoint Q4 H := Disjoint.mono (subset_union_right.trans (subset_insert _ _))
    (subset_union_left.trans (subset_insert _ _)) hRowsY
  have hQ4Z_disj : Disjoint Q4 Z := Disjoint.mono (subset_union_right.trans (subset_insert _ _))
    (insert_subset (mem_insert_self _ _) (subset_union_right.trans (subset_insert _ _))) hRowsY
  have hPH_cov : ∀ p ∈ P5, ∀ h ∈ H, R.Adj p h ∨ B.Adj p h := fun p hp h hh => by
    rcases mem_insert.mp hp with rfl | hp4
    · exact hwHcov h hh
    · exact Or.inl (hP4H p hp4 h hh)
  have hQmiss : ∀ q ∈ Q4, (H.filter fun h => ¬ B.Adj q h).card ≤ 1 := fun q hq => by
    have : H.filter (fun h => ¬ B.Adj q h) = ∅ := filter_eq_empty_iff.mpr fun h hh => not_not.mpr (hQ4H q hq h hh)
    rw [this]; simp
  have hHdegQ : ∀ h ∈ H, 2 ≤ (Q4.filter (B.Adj h)).card := fun h hh => by
    have hEq : Q4.filter (B.Adj h) = Q4 := filter_true_of_mem fun q hq => (hQ4H q hq h hh).symm
    rw [hEq, hQ4]; decide
  have hPdegR : ∀ p ∈ P5, 3 ≤ (H.filter (R.Adj p)).card := fun p hp => by
    rcases mem_insert.mp hp with rfl | hp4
    · exact hwH3
    · have hEq : H.filter (R.Adj p) = H := filter_true_of_mem fun h hh => hP4H p hp4 h hh
      rw [hEq]; omega
  have hHdegP : ∀ h ∈ H, 2 ≤ (P5.filter (R.Adj h)).card := fun h hh => by
    have hsub : P4 ⊆ P5.filter (R.Adj h) := fun p hp => mem_filter.mpr ⟨mem_insert_of_mem hp, (hP4H p hp h hh).symm⟩
    have := card_le_card hsub; rw [hP4] at this; omega
  obtain ⟨p0, hp0P4⟩ := card_pos.mp (by omega : 0 < P4.card)
  by_cases hH8 : 8 ≤ H.card
  · exact counting_h_ge_8 hRB hRG hBG hP5c hQ4 hH8 (by omega) hP5Q4 hP5H hP5Z hQ4H_disj hQ4Z_disj hHZ_disj
      hPH_cov hQmiss hHdegQ hPdegR hHdegP (hHZ_eq.symm ▸ hYcov) (hHZ_eq.symm ▸ hG56)
      (subset_insert x_disc X2)
      (by have : Z \ X2 = {x_disc} := by ext v; simp only [Z, mem_sdiff, mem_insert, mem_singleton]; exact ⟨fun ⟨h1, h2⟩ => h1.resolve_right h2, fun h => ⟨Or.inl h, fun hm => hxdX (h ▸ hm)⟩⟩
          rw [this]; simp)
      (fun y1 hy1 y2 hy2 _ => ⟨p0, mem_insert_of_mem hp0P4, (hX2P4 y1 hy1 p0 hp0P4).symm, (hX2P4 y2 hy2 p0 hp0P4).symm⟩)
  · have hH7eq : H.card = 7 := by omega
    have hX2_6 : X2.card = 6 := by omega
    by_cases hR : cycleGraph 12 ⊑ R
    · exact Or.inl hR
    by_cases hB : cycleGraph 12 ⊑ B
    · exact Or.inr (Or.inl hB)
    right; right
    have hR_out : ∀ v ∈ Z, (H.filter (R.Adj v)).card ≤ 1 := fun v hv =>
      red_outside_deg_le_one_on_H hRB hP5c hQ4 hH7 hP5Q4 hP5H hQ4H_disj hPH_cov hQmiss hHdegQ hPdegR hHdegP hR hB
        (Finset.disjoint_right.mp hP5Z hv) (Finset.disjoint_right.mp hHZ_disj hv)
    have hB_no_disj : ∀ h1 ∈ H, ∀ h2 ∈ H, h1 ≠ h2 → ∀ y1 ∈ X2, ∀ y2 ∈ X2, y1 ≠ y2 → ¬ (B.Adj h1 y1 ∧ B.Adj h2 y2) := by
      intro h1 hh1 h2 hh2 hh12 y1 hy1 y2 hy2 hy12 ⟨hB1, hB2⟩
      exact blue_cross_no_two_disjoint hQ4 (by omega) hQ4H_disj hHX (Disjoint.mono_right (subset_insert _ _) hQ4Z_disj)
        hQmiss hHdegQ
        (fun a ha b hb _ => ⟨p0, Finset.disjoint_left.mp hPQ hp0P4, Finset.disjoint_left.mp hP5H (mem_insert_of_mem hp0P4),
          Finset.disjoint_left.mp hP5Z (mem_insert_of_mem hp0P4) ∘ mem_insert_of_mem,
          (hX2P4 a ha p0 hp0P4).symm, (hX2P4 b hb p0 hp0P4).symm⟩)
        hB hh1 hh2 hh12 hy1 hy2 hy12 hB1 hB2
    have hcov_cross : ∀ h ∈ H, ∀ v ∈ Z, R.Adj h v ∨ B.Adj h v ∨ G.Adj h v := fun h hh v hv =>
      hYcov h (mem_insert_of_mem (mem_union_left _ hh)) v (hHZ_eq ▸ mem_union_right _ hv)
        (fun e => Finset.disjoint_left.mp hHZ_disj hh (e ▸ hv))
    -- Shared helper when a `B`-star across `H × X2` is centered at `b0 ∈ X2` with `2 <= degIn B H b0`:
    have hstar_b0 : ∀ b0 ∈ X2, (∀ b ∈ X2, b ≠ b0 → ∀ h ∈ H, ¬ B.Adj b h) → cycleGraph 12 ⊑ G := fun b0 hb0 hstar => by
      by_cases hd2 : 2 ≤ (H.filter (B.Adj b0)).card
      · have hwB2 : (H.filter (B.Adj w)).card ≤ 2 := by
          by_contra hgt2
          have h2 := (blue_two_outside_deg2 hQ4 (by omega) hQ4H_disj hQmiss hHdegQ hB
            (fun h : w = b0 => Finset.disjoint_left.mp hRowsY (mem_insert_self _ _) (h ▸ mem_insert_of_mem (mem_union_right _ hb0)))
            hwQ (Finset.disjoint_left.mp hP5H (mem_insert_self _ _))
            (Finset.disjoint_right.mp hQ4Z_disj (mem_insert_of_mem hb0)) (Finset.disjoint_right.mp hHX hb0)
            (by omega) hd2).2
          omega
        have hwR4 : 4 ≤ (H.filter (R.Adj w)).card := by
          have hsub : H ⊆ H.filter (R.Adj w) ∪ H.filter (B.Adj w) := fun h hh =>
            (hwHcov h hh).elim (fun hr => mem_union_left _ (mem_filter.mpr ⟨hh, hr⟩))
              (fun hb => mem_union_right _ (mem_filter.mpr ⟨hh, hb⟩))
          have hle := (card_le_card hsub).trans (card_union_le _ _); omega
        have hR_int : edgeCountIn R H ≤ 1 :=
          red_internal_le_1_of_4_reg_and_deg4 hP5c hH7 hP5H hHdegP hR (mem_insert_self w P4)
            (fun p hp hpw => by
              have hp4 : p ∈ P4 := (mem_insert.mp hp).resolve_left hpw
              have : H.filter (fun h => ¬ R.Adj p h) = ∅ := filter_eq_empty_iff.mpr fun h hh => not_not.mpr (hP4H p hp4 h hh)
              rw [this]; simp) hwR4
        exact seven_label_closure_star_in_B hRB hRG hBG hQ4 hH7eq hX2_6 hQ4H_disj
          (Disjoint.mono_right (subset_insert _ _) hQ4Z_disj) hHX
          (Finset.disjoint_right.mp hQ4Z_disj (mem_insert_self _ _)) hxdH hxdX
          hQmiss hHdegQ
          (fun x hx y hy hxy => hYcov x (mem_insert_of_mem (mem_union_left _ hx)) y (mem_insert_of_mem (mem_union_left _ hy)) hxy)
          hcov_cross hR_int hR_out hb0 hd2 hstar hB
      · refine seven_label_closure_one_blue hH7eq hX2_6 hHX
          (fun h hh b hb => hcov_cross h hh b (mem_insert_of_mem hb))
          (fun b hb => hR_out b (mem_insert_of_mem hb)) ?_
        rw [crossEdges_comm, crossEdges_eq_sum_degIn, ← add_sum_erase X2 (degIn B H) hb0]
        have h0 : ∑ b ∈ X2.erase b0, degIn B H b = 0 := sum_eq_zero fun b hb => by
          unfold degIn; rw [card_eq_zero, filter_eq_empty_iff]
          exact fun h hh => hstar b (erase_subset _ _ hb) (mem_erase.mp hb).1 h hh
        change (H.filter (B.Adj b0)).card + _ ≤ 1; omega
    by_cases hwB3 : 3 ≤ (X2.filter (B.Adj w)).card
    · -- Subcase (i): `deg_B(w, X2) >= 3` -> every `h ∈ H` has `deg_B(h, X2) <= 1`!
      have hH_B1 : ∀ h ∈ H, (X2.filter (B.Adj h)).card ≤ 1 := fun h hh => by
        by_contra hgt1
        obtain ⟨S2, hS2s, hS2c⟩ := exists_subset_card_eq (by omega : 2 ≤ (X2.filter (B.Adj h)).card)
        obtain ⟨y1, y2, hy12, hyEq⟩ := card_eq_two.mp hS2c
        have hy1F := mem_filter.mp (hS2s (hyEq.symm ▸ mem_insert_self _ _))
        have hy2F := mem_filter.mp (hS2s (hyEq.symm ▸ mem_insert_of_mem (mem_singleton_self _)))
        have hp := split_4full_ten_path hP5c (mem_insert_self w P4) (by omega)
          (fun p hp y hy => (hX2P4 y hy p ((mem_insert.mp (erase_subset _ _ hp)).resolve_left (mem_erase.mp hp).1)).symm)
          hwB3 hy1F.1 hy2F.1 hy12
        exact hB (bipPath5_with_apex_c12 hy1F.1 hy2F.1 (Disjoint.mono_right (subset_insert _ _) hP5Z)
          (Finset.disjoint_right.mp hP5H hh) (Finset.disjoint_left.mp hHX hh) hp hy1F.2 hy2F.2)
      rcases bip_no_two_disj_is_star hB_no_disj with hem | ⟨h0, hh0, hstarH⟩ | ⟨b0, hb0, hstarB⟩
      · refine seven_label_closure_one_blue hH7eq hX2_6 hHX
          (fun h hh b hb => hcov_cross h hh b (mem_insert_of_mem hb))
          (fun b hb => hR_out b (mem_insert_of_mem hb)) ?_
        rw [crossEdges_eq_sum_degIn, sum_eq_zero fun h hh => by unfold degIn; rw [card_eq_zero, filter_eq_empty_iff]; exact hem h hh]
        exact Nat.zero_le 1
      · refine seven_label_closure_one_blue hH7eq hX2_6 hHX
          (fun h hh b hb => hcov_cross h hh b (mem_insert_of_mem hb))
          (fun b hb => hR_out b (mem_insert_of_mem hb)) ?_
        rw [crossEdges_eq_sum_degIn, ← add_sum_erase H (degIn B X2) hh0]
        have hsum0 : ∑ h ∈ H.erase h0, degIn B X2 h = 0 := sum_eq_zero fun h hh => by
          unfold degIn; rw [card_eq_zero, filter_eq_empty_iff]; exact hstarH h (erase_subset _ _ hh) (mem_erase.mp hh).1
        have := hH_B1 h0 hh0; change (X2.filter (B.Adj h0)).card + _ ≤ 1; omega
      · exact hstar_b0 b0 hb0 (fun b hb hne h hh hBb => hstarB b hb hne h hh hBb.symm)
    · -- Subcase (ii): `deg_R(w, X2) >= 4 >= 3` -> `crossEdges R H X2 <= 1`!
      have hwR3 : 3 ≤ (X2.filter (R.Adj w)).card := by
        have hsub : X2 ⊆ X2.filter (R.Adj w) ∪ X2.filter (B.Adj w) := fun y hy =>
          (hwX2cov y hy).elim (fun hr => mem_union_left _ (mem_filter.mpr ⟨hy, hr⟩))
            (fun hb => mem_union_right _ (mem_filter.mpr ⟨hy, hb⟩))
        have hle := (card_le_card hsub).trans (card_union_le _ _); omega
      let Q5 : Finset V := insert w Q4
      have hQ5c : Q5.card = 5 := by rw [card_insert_of_notMem hwQ, hQ4]
      have hQ5X2 : Disjoint Q5 X2 := Disjoint.mono (insert_subset (mem_insert_self _ _) (subset_union_right.trans (subset_insert _ _)))
        (subset_union_right.trans (subset_insert _ _)) hRowsY
      have hQ5H : Disjoint Q5 H := Disjoint.mono (insert_subset (mem_insert_self _ _) (subset_union_right.trans (subset_insert _ _)))
        (subset_union_left.trans (subset_insert _ _)) hRowsY
      have hH_R1 : ∀ h ∈ H, (X2.filter (R.Adj h)).card ≤ 1 := fun h hh => by
        by_contra hgt1
        obtain ⟨S2, hS2s, hS2c⟩ := exists_subset_card_eq (by omega : 2 ≤ (X2.filter (R.Adj h)).card)
        obtain ⟨y1, y2, hy12, hyEq⟩ := card_eq_two.mp hS2c
        have hy1F := mem_filter.mp (hS2s (hyEq.symm ▸ mem_insert_self _ _))
        have hy2F := mem_filter.mp (hS2s (hyEq.symm ▸ mem_insert_of_mem (mem_singleton_self _)))
        have hp := split_4full_ten_path hQ5c (mem_insert_self w Q4) (by omega)
          (fun q hq y hy => (hX2Q4 y hy q ((mem_insert.mp (erase_subset _ _ hq)).resolve_left (mem_erase.mp hq).1)).symm)
          hwR3 hy1F.1 hy2F.1 hy12
        exact hR (bipPath5_with_apex_c12 hy1F.1 hy2F.1 hQ5X2 (Finset.disjoint_right.mp hQ5H hh)
          (Finset.disjoint_left.mp hHX hh) hp hy1F.2 hy2F.2)
      have hR_no_disj : ∀ h1 ∈ H, ∀ h2 ∈ H, h1 ≠ h2 → ∀ y1 ∈ X2, ∀ y2 ∈ X2, y1 ≠ y2 → ¬ (R.Adj h1 y1 ∧ R.Adj h2 y2) := by
        intro h1 hh1 h2 hh2 hh12 y1 hy1 y2 hy2 hy12 ⟨hR1, hR2⟩
        obtain ⟨q0, hq0⟩ := card_pos.mp (by omega : 0 < Q4.card)
        obtain ⟨p1', p2', p3', p4', hp12, hp13, hp14, hp23, hp24, hp34, hP4eq⟩ := card_eq_four.mp hP4
        have hp1m : p1' ∈ P4 := hP4eq.symm ▸ mem_insert_self _ _
        have hp2m : p2' ∈ P4 := hP4eq.symm ▸ mem_insert_of_mem (mem_insert_self _ _)
        have hp3m : p3' ∈ P4 := hP4eq.symm ▸ mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))
        have hp4m : p4' ∈ P4 := hP4eq.symm ▸ mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
        have hHrem5 : ((H.erase h1).erase h2).card = 5 := by
          rw [card_erase_of_mem (mem_erase.mpr ⟨hh12.symm, hh2⟩), card_erase_of_mem hh1, hH7eq]
        obtain ⟨A3, hA3s, hA3c⟩ := exists_subset_card_eq (by omega : 3 ≤ ((H.erase h1).erase h2).card)
        obtain ⟨a0, a1, a2, ha01, ha02, ha12, haEq⟩ := card_eq_three.mp hA3c
        have ha0E := hA3s (haEq.symm ▸ mem_insert_self _ _)
        have ha1E := hA3s (haEq.symm ▸ mem_insert_of_mem (mem_insert_self _ _))
        have ha2E := hA3s (haEq.symm ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
        have ha0 : a0 ∈ H := erase_subset _ _ (erase_subset _ _ ha0E)
        have ha1 : a1 ∈ H := erase_subset _ _ (erase_subset _ _ ha1E)
        have ha2 : a2 ∈ H := erase_subset _ _ (erase_subset _ _ ha2E)
        have hne_QP : ∀ q ∈ Q4, ∀ p ∈ P4, q ≠ p := fun q hq p hp h => Finset.disjoint_left.mp hPQ hp (h ▸ hq)
        have hne_QH : ∀ q ∈ Q4, ∀ h ∈ H, q ≠ h := fun q hq h hh e => Finset.disjoint_left.mp hQ4H_disj hq (e ▸ hh)
        have hne_QX : ∀ q ∈ Q4, ∀ y ∈ X2, q ≠ y := fun q hq y hy e => Finset.disjoint_left.mp hQ4Z_disj hq (e ▸ mem_insert_of_mem hy)
        have hne_PH : ∀ p ∈ P4, ∀ h ∈ H, p ≠ h := fun p hp h hh e => Finset.disjoint_left.mp hP5H (mem_insert_of_mem hp) (e ▸ hh)
        have hne_PX : ∀ p ∈ P4, ∀ y ∈ X2, p ≠ y := fun p hp y hy e => Finset.disjoint_left.mp hP5Z (mem_insert_of_mem hp) (e ▸ mem_insert_of_mem hy)
        have hne_HX : ∀ h ∈ H, ∀ y ∈ X2, h ≠ y := fun h hh y hy e => Finset.disjoint_left.mp hHX hh (e ▸ hy)
        let L : List V := [y1, q0, y2, h2, p1', a0, p2', a1, p3', a2, p4', h1]
        have hnd : L.Nodup := by
          simp only [L, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
          refine ⟨⟨(hne_QX q0 hq0 y1 hy1).symm, hy12, (hne_HX h2 hh2 y1 hy1).symm, (hne_PX p1' hp1m y1 hy1).symm,
                   (hne_HX a0 ha0 y1 hy1).symm, (hne_PX p2' hp2m y1 hy1).symm, (hne_HX a1 ha1 y1 hy1).symm,
                   (hne_PX p3' hp3m y1 hy1).symm, (hne_HX a2 ha2 y1 hy1).symm, (hne_PX p4' hp4m y1 hy1).symm,
                   (hne_HX h1 hh1 y1 hy1).symm⟩,
                  ⟨hne_QX q0 hq0 y2 hy2, hne_QH q0 hq0 h2 hh2, hne_QP q0 hq0 p1' hp1m, hne_QH q0 hq0 a0 ha0,
                   hne_QP q0 hq0 p2' hp2m, hne_QH q0 hq0 a1 ha1, hne_QP q0 hq0 p3' hp3m, hne_QH q0 hq0 a2 ha2,
                   hne_QP q0 hq0 p4' hp4m, hne_QH q0 hq0 h1 hh1⟩,
                  ⟨(hne_HX h2 hh2 y2 hy2).symm, (hne_PX p1' hp1m y2 hy2).symm, (hne_HX a0 ha0 y2 hy2).symm,
                   (hne_PX p2' hp2m y2 hy2).symm, (hne_HX a1 ha1 y2 hy2).symm, (hne_PX p3' hp3m y2 hy2).symm,
                   (hne_HX a2 ha2 y2 hy2).symm, (hne_PX p4' hp4m y2 hy2).symm, (hne_HX h1 hh1 y2 hy2).symm⟩,
                  ⟨(hne_PH p1' hp1m h2 hh2).symm, (mem_erase.mp ha0E).1.symm, (hne_PH p2' hp2m h2 hh2).symm,
                   (mem_erase.mp ha1E).1.symm, (hne_PH p3' hp3m h2 hh2).symm, (mem_erase.mp ha2E).1.symm,
                   (hne_PH p4' hp4m h2 hh2).symm, hh12.symm⟩,
                  ⟨hne_PH p1' hp1m a0 ha0, hp12, hne_PH p1' hp1m a1 ha1, hp13, hne_PH p1' hp1m a2 ha2, hp14, hne_PH p1' hp1m h1 hh1⟩,
                  ⟨(hne_PH p2' hp2m a0 ha0).symm, ha01, (hne_PH p3' hp3m a0 ha0).symm, ha02, (hne_PH p4' hp4m a0 ha0).symm,
                   (mem_erase.mp (erase_subset _ _ ha0E)).1⟩,
                  ⟨hne_PH p2' hp2m a1 ha1, hp23, hne_PH p2' hp2m a2 ha2, hp24, hne_PH p2' hp2m h1 hh1⟩,
                  ⟨(hne_PH p3' hp3m a1 ha1).symm, ha12, (hne_PH p4' hp4m a1 ha1).symm, (mem_erase.mp (erase_subset _ _ ha1E)).1⟩,
                  ⟨hne_PH p3' hp3m a2 ha2, hp34, hne_PH p3' hp3m h1 hh1⟩,
                  ⟨(hne_PH p4' hp4m a2 ha2).symm, (mem_erase.mp (erase_subset _ _ ha2E)).1⟩,
                  hne_PH p4' hp4m h1 hh1⟩
        have hch : L.IsChain R.Adj := by
          simp only [L, List.isChain_cons_cons, List.isChain_singleton, and_true]
          exact ⟨hX2Q4 y1 hy1 q0 hq0, (hX2Q4 y2 hy2 q0 hq0).symm, hR2.symm, (hP4H p1' hp1m h2 hh2).symm,
            hP4H p1' hp1m a0 ha0, (hP4H p2' hp2m a0 ha0).symm, hP4H p2' hp2m a1 ha1, (hP4H p3' hp3m a1 ha1).symm,
            hP4H p3' hp3m a2 ha2, (hP4H p4' hp4m a2 ha2).symm, hP4H p4' hp4m h1 hh1⟩
        exact hR (cycle12_of_list L rfl hnd hch hR1)
      rcases bip_no_two_disj_is_star hB_no_disj with hem | ⟨h0, hh0, hstarH⟩ | ⟨b0, hb0, hstarB⟩
      · refine seven_label_closure_one_blue hH7eq hX2_6 hHX
          (fun h hh b hb => hcov_cross h hh b (mem_insert_of_mem hb))
          (fun b hb => hR_out b (mem_insert_of_mem hb)) ?_
        rw [crossEdges_eq_sum_degIn, sum_eq_zero fun h hh => by unfold degIn; rw [card_eq_zero, filter_eq_empty_iff]; exact hem h hh]
        exact Nat.zero_le 1
      · -- Drop `h0`: `H' = H.erase h0` vs `X2` has 0 `B`-edges and `<= 1` `R`-edge per vertex (`G` misses `<= 1` per vertex)!
        let H' := H.erase h0
        have hH'c : H'.card = 6 := by rw [card_erase_of_mem hh0, hH7eq]
        refine bip_6x6_miss2_c12 hH'c hX2_6 (Disjoint.mono_left (erase_subset _ _) hHX) (fun h hh => ?_) (fun b hb => ?_)
        · have hsub : X2.filter (fun b => ¬ G.Adj h b) ⊆ X2.filter (R.Adj h) := fun b hb => by
            have hbX := (mem_filter.mp hb).1; have hnG := (mem_filter.mp hb).2
            rcases hcov_cross h (erase_subset _ _ hh) b (mem_insert_of_mem hbX) with hRh | hBh | hGh
            · exact mem_filter.mpr ⟨hbX, hRh⟩
            · exact (hstarH h (erase_subset _ _ hh) (mem_erase.mp hh).1 b hbX hBh).elim
            · exact (hnG hGh).elim
          exact ((card_le_card hsub).trans (hH_R1 h (erase_subset _ _ hh))).trans (by decide)
        · have hsub : H'.filter (fun h => ¬ G.Adj h b) ⊆ H.filter (R.Adj b) := fun h hh => by
            have hhE := (mem_filter.mp hh).1; have hnG := (mem_filter.mp hh).2
            rcases hcov_cross h (erase_subset _ _ hhE) b (mem_insert_of_mem hb) with hRh | hBh | hGh
            · exact mem_filter.mpr ⟨erase_subset _ _ hhE, hRh.symm⟩
            · exact (hstarH h (erase_subset _ _ hhE) (mem_erase.mp hhE).1 b hb hBh).elim
            · exact (hnG hGh).elim
          exact ((card_le_card hsub).trans (hR_out b (mem_insert_of_mem hb))).trans (by decide)
      · exact hstar_b0 b0 hb0 (fun b hb hne h hh hBb => hstarB b hb hne h hh hBb.symm)

/-- Helper for Branch B (`|X_i| = 7`, Paper line 980):
    On `X` (`|X| = 7`), with `Pown, Popp, {w}` disjoint of sizes `4, 4, 1`, `X × Popp` full `B`,
    `∀ x ∈ X, 1 <= deg_R(x, Pown)`, and own-wing blue edges in `X × Pown` forming a star:
    either every pair of `X` has a `B`-10-path on `(insert p_b Popp) × X` (for some `p_b ∈ insert w Pown`),
    or every pair of `X` has an `R`-10-path on `(insert w Pown) × X`. -/
private lemma split_seven_ten_paths {R B : SimpleGraph V}
    {Pown Popp X : Finset V} {w : V}
    (hPown : Pown.card = 4) (hPopp : Popp.card = 4) (hX : X.card = 7)
    (hPQ : Disjoint Pown Popp) (hwP : w ∉ Pown) (hwQ : w ∉ Popp)
    (hfullB : ∀ x ∈ X, ∀ q ∈ Popp, B.Adj x q)
    (hcov : ∀ r ∈ insert w Pown, ∀ x ∈ X, R.Adj r x ∨ B.Adj r x)
    (hdegR1 : ∀ x ∈ X, 1 ≤ (Pown.filter (R.Adj x)).card)
    (hBstar : (∀ x ∈ X, ∀ p ∈ Pown, ¬ B.Adj x p) ∨
      (∃ x0 ∈ X, ∀ x ∈ X, x ≠ x0 → ∀ p ∈ Pown, ¬ B.Adj x p) ∨
      (∃ p0 ∈ Pown, ∀ p ∈ Pown, p ≠ p0 → ∀ x ∈ X, ¬ B.Adj x p)) :
    (∃ P5 : Finset V, P5 ⊆ insert w (Pown ∪ Popp) ∧ P5.card = 5 ∧
      ∀ u (hu : u ∈ X) v (hv : v ∈ X), u ≠ v → HasBipPath (fun (p : P5) (a : X) => B.Adj p.1 a.1) 5 ⟨u, hu⟩ ⟨v, hv⟩) ∨
    (∃ P5 : Finset V, P5 ⊆ insert w (Pown ∪ Popp) ∧ P5.card = 5 ∧
      ∀ u (hu : u ∈ X) v (hv : v ∈ X), u ≠ v → HasBipPath (fun (p : P5) (a : X) => R.Adj p.1 a.1) 5 ⟨u, hu⟩ ⟨v, hv⟩) := by
  by_cases hexB3 : ∃ pb ∈ insert w Pown, 3 ≤ (X.filter (B.Adj pb)).card
  · obtain ⟨pb, hpb, hdeg3⟩ := hexB3
    let P5 := insert pb Popp
    have hpbQ : pb ∉ Popp := by
      rcases mem_insert.mp hpb with rfl | h4
      · exact hwQ
      · exact Finset.disjoint_left.mp hPQ h4
    have hP5c : P5.card = 5 := by rw [card_insert_of_notMem hpbQ, hPopp]
    refine Or.inl ⟨P5, insert_subset (by rcases mem_insert.mp hpb with rfl | h4; exact mem_insert_self _ _; exact mem_insert_of_mem (mem_union_left _ h4))
      (subset_union_right.trans (subset_insert _ _)), hP5c, fun u hu v hv huv => ?_⟩
    exact split_4full_ten_path hP5c (mem_insert_self pb Popp) (by omega)
      (fun p hp x hx => (hfullB x hx p ((mem_insert.mp (erase_subset _ _ hp)).resolve_left (mem_erase.mp hp).1)).symm)
      hdeg3 hu hv huv
  · push Not at hexB3
    let P5 := insert w Pown
    have hP5c : P5.card = 5 := by rw [card_insert_of_notMem hwP, hPown]
    have hR5 : ∀ p ∈ P5, 5 ≤ (X.filter (R.Adj p)).card := fun p hp => by
      have hB2 : (X.filter (B.Adj p)).card ≤ 2 := by have := hexB3 p hp; omega
      have hsub : X ⊆ X.filter (R.Adj p) ∪ X.filter (B.Adj p) := fun x hx =>
        (hcov p hp x hx).elim (fun hr => mem_union_left _ (mem_filter.mpr ⟨hx, hr⟩))
          (fun hb => mem_union_right _ (mem_filter.mpr ⟨hx, hb⟩))
      have hle := (card_le_card hsub).trans (card_union_le _ _); omega
    refine Or.inr ⟨P5, insert_subset (mem_insert_self _ _) (subset_union_left.trans (subset_insert _ _)), hP5c,
      fun u hu v hv huv => ?_⟩
    -- Helper: lift a `HasBipCycle (r9Aug1 P5 R u v) 6` on any 6-subset `S ⊆ X` containing `u, v` to a path on `X`.
    have hlift : ∀ (S : Finset V) (hSX : S ⊆ X) (hSc : S.card = 6) (huS : u ∈ S) (hvS : v ∈ S),
        HasBipCycle (r9Aug1 P5 R ⟨u, huS⟩ ⟨v, hvS⟩) 6 →
        HasBipPath (fun (p : P5) (a : X) => R.Adj p.1 a.1) 5 ⟨u, hu⟩ ⟨v, hv⟩ := fun S hSX _ huS hvS hcyc => by
      obtain ⟨xs, ys, hxs, hys, hy0, hy5, hadj⟩ :=
        bip_cycle_6_one_dummy_to_path hP5c (fun h => huv (congrArg Subtype.val h)) hcyc
      exact ⟨xs, fun i => ⟨(ys i).1, hSX (ys i).2⟩, hxs,
        fun a b hEq => hys (Subtype.ext (congrArg (Subtype.val : X → V) hEq)),
        Subtype.ext (congrArg (Subtype.val : S → V) hy0), Subtype.ext (congrArg (Subtype.val : S → V) hy5), hadj⟩
    have hdrop_any : ∀ (z : V) (hzX : z ∈ X) (hzu : z ≠ u) (hzv : z ≠ v),
        let S := X.erase z
        S ⊆ X ∧ S.card = 6 ∧ u ∈ S ∧ v ∈ S := fun z hzX hzu hzv =>
      ⟨erase_subset _ _, by rw [card_erase_of_mem hzX, hX], mem_erase.mpr ⟨hzu.symm, hu⟩, mem_erase.mpr ⟨hzv.symm, hv⟩⟩
    obtain ⟨z0, hz0E⟩ := card_pos.mp (by rw [card_erase_of_mem (mem_erase.mpr ⟨huv.symm, hv⟩), card_erase_of_mem hu, hX]; decide : 0 < ((X.erase u).erase v).card)
    have hz0X : z0 ∈ X := erase_subset _ _ (erase_subset _ _ hz0E)
    have hz0u : z0 ≠ u := (mem_erase.mp (erase_subset _ _ hz0E)).1
    have hz0v : z0 ≠ v := (mem_erase.mp hz0E).1
    rcases hBstar with hem | ⟨x0, hx0X, hstarX⟩ | ⟨p0, hp0P, hstarP⟩
    · -- Empty blue star -> `Pown × X` FULL red, `deg_R(w, X) >= 5 >= 3` -> `split_4full_ten_path`!
      exact split_4full_ten_path hP5c (mem_insert_self w Pown) (by omega)
        (fun p hp x hx => by
          have hp4 : p ∈ Pown := (mem_insert.mp (erase_subset _ _ hp)).resolve_left (mem_erase.mp hp).1
          exact (hcov p (erase_subset _ _ hp) x hx).resolve_right (fun hB => hem x hx p hp4 hB.symm))
        (by have := hR5 w (mem_insert_self w Pown); omega) hu hv huv
    · -- Blue star centered at `x0 ∈ X`!
      by_cases hx0uv : x0 = u ∨ x0 = v
      · -- Drop `z0`: on `S = X.erase z0`, every `p ∈ Pown` misses `<= 1` (`x0`), every `s ∈ S` has `deg >= 2` (since `x0 ∈ {u, v}` sees `none`!)!
        obtain ⟨hSX, hSc, huS, hvS⟩ := hdrop_any z0 hz0X hz0u hz0v
        let S := X.erase z0
        refine hlift S hSX hSc huS hvS ?_
        by_contra hno6
        have hcardO : Fintype.card (Option P5) = 6 := by rw [Fintype.card_option, Fintype.card_coe, hP5c]
        have hcardS : Fintype.card S = 6 := by rw [Fintype.card_coe, hSc]
        obtain ⟨K, hsub, hnoK, hcl⟩ := exists_maximal_bip_no_cycle (by decide) hcardO hcardS
          (r9Aug1 P5 R ⟨u, huS⟩ ⟨v, hvS⟩) hno6
        have hPown_full : ∀ (p : P5), p ≠ ⟨w, mem_insert_self w Pown⟩ → ∀ s : S, K (some p) s := fun p hpw s => by
          by_contra hnot
          have hp4 : p.1 ∈ Pown := (mem_insert.mp p.2).resolve_left (fun h => hpw (Subtype.ext h))
          have hp_deg5 : 5 ≤ (univ.filter (K (some p))).card := by
            have hle : (S.erase x0).card ≤ (univ.filter (K (some p))).card :=
              card_le_card_of_injOn (fun x => if hx : x ∈ S then ⟨x, hx⟩ else ⟨u, huS⟩)
                (fun x hx => by
                  have hxS : x ∈ S := erase_subset _ _ hx; have hxx0 : x ≠ x0 := (mem_erase.mp hx).1
                  dsimp only; rw [dite_eq_left hxS]
                  exact mem_filter.mpr ⟨mem_univ _, hsub (some p) ⟨x, hxS⟩
                    ((hcov p.1 p.2 x (hSX hxS)).resolve_right fun hB => hstarX x (hSX hxS) hxx0 p.1 hp4 hB.symm)⟩)
                (fun x1 hx1 x2 hx2 hEq => by
                  dsimp only at hEq; rw [dite_eq_left (erase_subset _ _ hx1), dite_eq_left (erase_subset _ _ hx2)] at hEq
                  exact congrArg Subtype.val hEq)
            have hx0S : x0 ∈ S := hx0uv.elim (fun h => h ▸ huS) (fun h => h ▸ hvS)
            rw [card_erase_of_mem hx0S, hSc] at hle; exact hle
          have hs_deg2 : 2 ≤ (univ.filter fun o : Option P5 => K o s).card := by
            by_cases hsx0 : s.1 = x0
            · obtain ⟨p1, hp1F⟩ := card_pos.mp (by have := hdegR1 s.1 (hSX s.2); omega : 0 < (Pown.filter (R.Adj s.1)).card)
              have hp1P : p1 ∈ P5 := mem_insert_of_mem (mem_filter.mp hp1F).1
              have hsub2 : ({none, some ⟨p1, hp1P⟩} : Finset (Option P5)) ⊆ univ.filter fun o => K o s := by
                intro o ho; simp only [mem_insert, mem_singleton] at ho; rcases ho with rfl | rfl
                · refine mem_filter.mpr ⟨mem_univ _, hsub none s ?_⟩
                  rcases hx0uv with h | h
                  · exact Or.inl (Subtype.ext (hsx0.trans h))
                  · exact Or.inr (Subtype.ext (hsx0.trans h))
                · exact mem_filter.mpr ⟨mem_univ _, hsub (some ⟨p1, hp1P⟩) s (mem_filter.mp hp1F).2.symm⟩
              exact (by rw [card_pair (by simp)] : 2 = ({none, some ⟨p1, hp1P⟩} : Finset (Option P5)).card).le.trans (card_le_card hsub2)
            · have hle : Pown.card ≤ (univ.filter fun o : Option P5 => K o s).card :=
                card_le_card_of_injOn (fun q => if hq : q ∈ P5 then some ⟨q, hq⟩ else none)
                  (fun q hq => by
                    dsimp only; rw [dite_eq_left (mem_insert_of_mem hq)]
                    exact mem_filter.mpr ⟨mem_univ _, hsub (some ⟨q, mem_insert_of_mem hq⟩) s
                      ((hcov q (mem_insert_of_mem hq) s.1 (hSX s.2)).resolve_right fun hB => hstarX s.1 (hSX s.2) hsx0 q hq hB.symm)⟩)
                  (fun q1 hq1 q2 hq2 hEq => by
                    dsimp only at hEq; rw [dite_eq_left (mem_insert_of_mem hq1), dite_eq_left (mem_insert_of_mem hq2)] at hEq
                    exact congrArg Subtype.val (Option.some.inj hEq))
              rw [hPown] at hle; omega
          have := hcl (some p) s hnot; omega
        have hw_deg3 : 3 ≤ (univ.filter (K (some ⟨w, mem_insert_self w Pown⟩))).card := by
          have h4 : 4 ≤ (S.filter (R.Adj w)).card := by
            have h1 := hR5 w (mem_insert_self w Pown)
            have hsub : X.filter (R.Adj w) ⊆ insert z0 (S.filter (R.Adj w)) := fun x hx => by
              by_cases hxz : x = z0
              · exact hxz ▸ mem_insert_self _ _
              · exact mem_insert_of_mem (mem_filter.mpr ⟨mem_erase.mpr ⟨hxz, (mem_filter.mp hx).1⟩, (mem_filter.mp hx).2⟩)
            have hle := (card_le_card hsub).trans (card_insert_le _ _); omega
          have hle : (S.filter (R.Adj w)).card ≤ (univ.filter (K (some ⟨w, mem_insert_self w Pown⟩))).card :=
            card_le_card_of_injOn (fun x => if hx : x ∈ S then ⟨x, hx⟩ else ⟨u, huS⟩)
              (fun x hx => by
                dsimp only; rw [dite_eq_left (mem_filter.mp hx).1]
                exact mem_filter.mpr ⟨mem_univ _, hsub _ _ (mem_filter.mp hx).2⟩)
              (fun x1 hx1 x2 hx2 hEq => by
                dsimp only at hEq; rw [dite_eq_left (mem_filter.mp hx1).1, dite_eq_left (mem_filter.mp hx2).1] at hEq
                exact congrArg Subtype.val hEq)
          omega
        exact hnoK (r9_bip_cycle_6_of_4_full_and_1_deg3 hP5c hSc (u := (⟨u, huS⟩ : S)) (v := ⟨v, hvS⟩)
          (fun h => huv (congrArg Subtype.val h)) (hsub none ⟨u, huS⟩ (Or.inl rfl)) (hsub none ⟨v, hvS⟩ (Or.inr rfl))
          ⟨w, mem_insert_self w Pown⟩ hPown_full hw_deg3)
      · -- Drop `x0`: `S = X.erase x0` has `Pown × S` FULL red and `deg_R(w, S) >= 4 >= 3`!
        push Not at hx0uv
        obtain ⟨hSX, hSc, huS, hvS⟩ := hdrop_any x0 hx0X hx0uv.1 hx0uv.2
        let S := X.erase x0
        have hwS3 : 3 ≤ (S.filter (R.Adj w)).card := by
          have h1 := hR5 w (mem_insert_self w Pown)
          have hsub : X.filter (R.Adj w) ⊆ insert x0 (S.filter (R.Adj w)) := fun x hx => by
            by_cases hxx : x = x0
            · exact hxx ▸ mem_insert_self _ _
            · exact mem_insert_of_mem (mem_filter.mpr ⟨mem_erase.mpr ⟨hxx, (mem_filter.mp hx).1⟩, (mem_filter.mp hx).2⟩)
          have hle := (card_le_card hsub).trans (card_insert_le _ _); omega
        have hSc' : 6 ≤ S.card := by change 6 ≤ (X.erase x0).card; omega
        obtain ⟨xs, ys, hxs, hys, hy0, hy5, hadj⟩ := split_4full_ten_path hP5c (mem_insert_self w Pown) hSc'
          (fun p hp x hx => by
            have hp4 : p ∈ Pown := (mem_insert.mp (erase_subset _ _ hp)).resolve_left (mem_erase.mp hp).1
            exact (hcov p (erase_subset _ _ hp) x (hSX hx)).resolve_right fun hB => hstarX x (hSX hx) (mem_erase.mp hx).1 p hp4 hB.symm)
          hwS3 huS hvS huv
        exact ⟨xs, fun i => ⟨(ys i).1, hSX (ys i).2⟩, hxs,
          fun a b hEq => hys (Subtype.ext (congrArg (Subtype.val : X → V) hEq)),
          Subtype.ext (congrArg (Subtype.val : S → V) hy0), Subtype.ext (congrArg (Subtype.val : S → V) hy5), hadj⟩
    · -- Blue star centered at `p0 ∈ Pown`: drop `z0`, `3 + 4 = 7 > 6` fills ALL 5 rows of `P5`!
      obtain ⟨hSX, hSc, huS, hvS⟩ := hdrop_any z0 hz0X hz0u hz0v
      let S := X.erase z0
      refine hlift S hSX hSc huS hvS ?_
      by_contra hno6
      have hcardO : Fintype.card (Option P5) = 6 := by rw [Fintype.card_option, Fintype.card_coe, hP5c]
      have hcardS : Fintype.card S = 6 := by rw [Fintype.card_coe, hSc]
      obtain ⟨K, hsub, hnoK, hcl⟩ := exists_maximal_bip_no_cycle (by decide) hcardO hcardS
        (r9Aug1 P5 R ⟨u, huS⟩ ⟨v, hvS⟩) hno6
      have hall_full : ∀ (p : P5) (s : S), K (some p) s := fun p s => by
        by_contra hnot
        have hp_deg4 : 4 ≤ (univ.filter (K (some p))).card := by
          have h4 : 4 ≤ (S.filter (R.Adj p.1)).card := by
            have h1 := hR5 p.1 p.2
            have hsub' : X.filter (R.Adj p.1) ⊆ insert z0 (S.filter (R.Adj p.1)) := fun x hx => by
              by_cases hxz : x = z0
              · exact hxz ▸ mem_insert_self _ _
              · exact mem_insert_of_mem (mem_filter.mpr ⟨mem_erase.mpr ⟨hxz, (mem_filter.mp hx).1⟩, (mem_filter.mp hx).2⟩)
            have hle := (card_le_card hsub').trans (card_insert_le _ _); omega
          have hle : (S.filter (R.Adj p.1)).card ≤ (univ.filter (K (some p))).card :=
            card_le_card_of_injOn (fun x => if hx : x ∈ S then ⟨x, hx⟩ else ⟨u, huS⟩)
              (fun x hx => by
                dsimp only; rw [dite_eq_left (mem_filter.mp hx).1]
                exact mem_filter.mpr ⟨mem_univ _, hsub _ _ (mem_filter.mp hx).2⟩)
              (fun x1 hx1 x2 hx2 hEq => by
                dsimp only at hEq; rw [dite_eq_left (mem_filter.mp hx1).1, dite_eq_left (mem_filter.mp hx2).1] at hEq
                exact congrArg Subtype.val hEq)
          omega
        have hs_deg3 : 3 ≤ (univ.filter fun o : Option P5 => K o s).card := by
          have hle : (Pown.erase p0).card ≤ (univ.filter fun o : Option P5 => K o s).card :=
            card_le_card_of_injOn (fun q => if hq : q ∈ P5 then some ⟨q, hq⟩ else none)
              (fun q hq => by
                have hq4 : q ∈ Pown := erase_subset _ _ hq
                dsimp only; rw [dite_eq_left (mem_insert_of_mem hq4)]
                exact mem_filter.mpr ⟨mem_univ _, hsub (some ⟨q, mem_insert_of_mem hq4⟩) s
                  ((hcov q (mem_insert_of_mem hq4) s.1 (hSX s.2)).resolve_right fun hB =>
                    hstarP q hq4 (mem_erase.mp hq).1 s.1 (hSX s.2) hB.symm)⟩)
              (fun q1 hq1 q2 hq2 hEq => by
                dsimp only at hEq
                rw [dite_eq_left (mem_insert_of_mem (erase_subset _ _ hq1)), dite_eq_left (mem_insert_of_mem (erase_subset _ _ hq2))] at hEq
                exact congrArg Subtype.val (Option.some.inj hEq))
          rw [card_erase_of_mem hp0P, hPown] at hle; exact hle
        have := hcl (some p) s hnot; omega
      exact hnoK (r9_bip_cycle_6_of_4_full_and_1_deg3 hP5c hSc (u := (⟨u, huS⟩ : S)) (v := ⟨v, hvS⟩)
        (fun h => huv (congrArg Subtype.val h)) (hsub none ⟨u, huS⟩ (Or.inl rfl)) (hsub none ⟨v, hvS⟩ (Or.inr rfl))
        ⟨w, mem_insert_self w Pown⟩ (fun p _ s => hall_full p s)
        (by rw [filter_true_of_mem fun s _ => hall_full _ s, card_univ, hcardS]; decide))

/-- Helper for Branch B (`7 + 7`): if `X1 × P1` is full `R` and `X2 × P2` has an own-wing blue star
    with `∀ y ∈ X2, 1 <= deg_R(y, P2)`, then there are NO two disjoint `R`-links across `X1, X2`. -/
private lemma split_77_no_two_disj_R_ordered {R B : SimpleGraph V}
    {P1 P2 X1 X2 : Finset V}
    (hP1 : P1.card = 4) (hP2 : P2.card = 4) (hX1 : X1.card = 7) (hX2 : X2.card = 7)
    (hPdisj : Disjoint P1 P2) (hXdisj : Disjoint X1 X2) (hPX : Disjoint (P1 ∪ P2) (X1 ∪ X2))
    (hfullR1 : ∀ x ∈ X1, ∀ p ∈ P1, R.Adj x p)
    (hcov2 : ∀ q ∈ P2, ∀ y ∈ X2, R.Adj q y ∨ B.Adj q y)
    (hdegR2 : ∀ y ∈ X2, 1 ≤ (P2.filter (R.Adj y)).card)
    (hBstar2 : (∀ y ∈ X2, ∀ q ∈ P2, ¬ B.Adj y q) ∨
      (∃ y0 ∈ X2, ∀ y ∈ X2, y ≠ y0 → ∀ q ∈ P2, ¬ B.Adj y q) ∨
      (∃ q0 ∈ P2, ∀ q ∈ P2, q ≠ q0 → ∀ y ∈ X2, ¬ B.Adj y q))
    (hnoR : ¬ (cycleGraph 12 ⊑ R))
    {x1 x2 y1 y2 : V} (hx1 : x1 ∈ X1) (hx2 : x2 ∈ X1) (hx12 : x1 ≠ x2)
    (hy1 : y1 ∈ X2) (hy2 : y2 ∈ X2) (hy12 : y1 ≠ y2)
    (hR1 : R.Adj x1 y1) (hR2 : R.Adj x2 y2) :
    False := by
  -- Find a 4-edge `R`-path `y1 - q0 - b0 - q1 - y2` inside `X2 × P2`.
  have hex_path2 : ∃ q0 ∈ P2, ∃ q1 ∈ P2, q0 ≠ q1 ∧ ∃ b0 ∈ (X2.erase y1).erase y2,
      R.Adj y1 q0 ∧ R.Adj q0 b0 ∧ R.Adj b0 q1 ∧ R.Adj q1 y2 := by
    rcases hBstar2 with hem | ⟨y0, _, hstarY⟩ | ⟨qStar, hqStarP, hstarQ⟩
    · obtain ⟨Q2, hQ2s, hQ2c⟩ := exists_subset_card_eq (by omega : 2 ≤ P2.card)
      obtain ⟨q0, q1, hq01, hqEq⟩ := card_eq_two.mp hQ2c
      have hq0 : q0 ∈ P2 := hQ2s (hqEq.symm ▸ mem_insert_self _ _)
      have hq1 : q1 ∈ P2 := hQ2s (hqEq.symm ▸ mem_insert_of_mem (mem_singleton_self _))
      obtain ⟨b0, hb0E⟩ := card_pos.mp (by rw [card_erase_of_mem (mem_erase.mpr ⟨hy12.symm, hy2⟩), card_erase_of_mem hy1, hX2]; decide : 0 < ((X2.erase y1).erase y2).card)
      have hb0 : b0 ∈ X2 := erase_subset _ _ (erase_subset _ _ hb0E)
      have hRall : ∀ q ∈ P2, ∀ y ∈ X2, R.Adj q y := fun q hq y hy => (hcov2 q hq y hy).resolve_right fun hB => hem y hy q hq hB.symm
      exact ⟨q0, hq0, q1, hq1, hq01, b0, hb0E, (hRall q0 hq0 y1 hy1).symm, hRall q0 hq0 b0 hb0, (hRall q1 hq1 b0 hb0).symm, hRall q1 hq1 y2 hy2⟩
    · have hrem4 : 0 < (((X2.erase y1).erase y2).erase y0).card := by
        have h1 : ((X2.erase y1).erase y2).card = 5 := by rw [card_erase_of_mem (mem_erase.mpr ⟨hy12.symm, hy2⟩), card_erase_of_mem hy1, hX2]
        have h2 : ((X2.erase y1).erase y2).card - 1 ≤ (((X2.erase y1).erase y2).erase y0).card := by
          by_cases hm : y0 ∈ (X2.erase y1).erase y2; rw [card_erase_of_mem hm]; rw [erase_eq_of_notMem hm]; omega
        omega
      obtain ⟨b0, hb0E0⟩ := card_pos.mp hrem4
      have hb0E : b0 ∈ (X2.erase y1).erase y2 := erase_subset _ _ hb0E0
      have hb0X : b0 ∈ X2 := erase_subset _ _ (erase_subset _ _ hb0E)
      have hb0_full : ∀ q ∈ P2, R.Adj b0 q := fun q hq =>
        ((hcov2 q hq b0 hb0X).resolve_right fun hB => hstarY b0 hb0X (mem_erase.mp hb0E0).1 q hq hB.symm).symm
      by_cases hy10 : y1 = y0
      · obtain ⟨q0, hq0F⟩ := card_pos.mp (by have := hdegR2 y1 hy1; omega : 0 < (P2.filter (R.Adj y1)).card)
        have hq0P := (mem_filter.mp hq0F).1
        obtain ⟨q1, hq1E⟩ := card_pos.mp (by rw [card_erase_of_mem hq0P, hP2]; decide : 0 < (P2.erase q0).card)
        have hq1P : q1 ∈ P2 := erase_subset _ _ hq1E
        have hy2q1 : R.Adj q1 y2 := (hcov2 q1 hq1P y2 hy2).resolve_right fun hB =>
          hstarY y2 hy2 (fun h => hy12 (hy10.trans h.symm)) q1 hq1P hB.symm
        exact ⟨q0, hq0P, q1, hq1P, (mem_erase.mp hq1E).1.symm, b0, hb0E, (mem_filter.mp hq0F).2, (hb0_full q0 hq0P).symm, hb0_full q1 hq1P, hy2q1⟩
      · obtain ⟨q1, hq1F⟩ := card_pos.mp (by have := hdegR2 y2 hy2; omega : 0 < (P2.filter (R.Adj y2)).card)
        have hq1P := (mem_filter.mp hq1F).1
        obtain ⟨q0, hq0E⟩ := card_pos.mp (by rw [card_erase_of_mem hq1P, hP2]; decide : 0 < (P2.erase q1).card)
        have hq0P : q0 ∈ P2 := erase_subset _ _ hq0E
        have hy1q0 : R.Adj y1 q0 := ((hcov2 q0 hq0P y1 hy1).resolve_right fun hB => hstarY y1 hy1 hy10 q0 hq0P hB.symm).symm
        exact ⟨q0, hq0P, q1, hq1P, (mem_erase.mp hq0E).1, b0, hb0E, hy1q0, (hb0_full q0 hq0P).symm, hb0_full q1 hq1P, (mem_filter.mp hq1F).2.symm⟩
    · obtain ⟨Q2, hQ2s, hQ2c⟩ := exists_subset_card_eq (by rw [card_erase_of_mem hqStarP, hP2]; decide : 2 ≤ (P2.erase qStar).card)
      obtain ⟨q0, q1, hq01, hqEq⟩ := card_eq_two.mp hQ2c
      have hq0E := hQ2s (hqEq.symm ▸ mem_insert_self _ _); have hq1E := hQ2s (hqEq.symm ▸ mem_insert_of_mem (mem_singleton_self _))
      have hq0 : q0 ∈ P2 := erase_subset _ _ hq0E; have hq1 : q1 ∈ P2 := erase_subset _ _ hq1E
      obtain ⟨b0, hb0E⟩ := card_pos.mp (by rw [card_erase_of_mem (mem_erase.mpr ⟨hy12.symm, hy2⟩), card_erase_of_mem hy1, hX2]; decide : 0 < ((X2.erase y1).erase y2).card)
      have hb0 : b0 ∈ X2 := erase_subset _ _ (erase_subset _ _ hb0E)
      have hq0R : ∀ y ∈ X2, R.Adj q0 y := fun y hy => (hcov2 q0 hq0 y hy).resolve_right fun hB => hstarQ q0 hq0 (mem_erase.mp hq0E).1 y hy hB.symm
      have hq1R : ∀ y ∈ X2, R.Adj q1 y := fun y hy => (hcov2 q1 hq1 y hy).resolve_right fun hB => hstarQ q1 hq1 (mem_erase.mp hq1E).1 y hy hB.symm
      exact ⟨q0, hq0, q1, hq1, hq01, b0, hb0E, (hq0R y1 hy1).symm, hq0R b0 hb0, (hq1R b0 hb0).symm, hq1R y2 hy2⟩
  obtain ⟨q0, hq0, q1, hq1, hq01, b0, hb0E, hRq0, hRqb0, hRb0q1, hRq1⟩ := hex_path2
  have hb0 : b0 ∈ X2 := erase_subset _ _ (erase_subset _ _ hb0E)
  obtain ⟨P3, hP3s, hP3c⟩ := exists_subset_card_eq (by omega : 3 ≤ P1.card)
  obtain ⟨p0, p1, p2, hp01, hp02, hp12, hpEq⟩ := card_eq_three.mp hP3c
  have hp0 : p0 ∈ P1 := hP3s (hpEq.symm ▸ mem_insert_self _ _)
  have hp1 : p1 ∈ P1 := hP3s (hpEq.symm ▸ mem_insert_of_mem (mem_insert_self _ _))
  have hp2 : p2 ∈ P1 := hP3s (hpEq.symm ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
  obtain ⟨A2, hA2s, hA2c⟩ := exists_subset_card_eq (by rw [card_erase_of_mem (mem_erase.mpr ⟨hx12.symm, hx2⟩), card_erase_of_mem hx1, hX1]; decide : 2 ≤ ((X1.erase x1).erase x2).card)
  obtain ⟨a0, a1, ha01, haEq⟩ := card_eq_two.mp hA2c
  have ha0E := hA2s (haEq.symm ▸ mem_insert_self _ _); have ha1E := hA2s (haEq.symm ▸ mem_insert_of_mem (mem_singleton_self _))
  have ha0 : a0 ∈ X1 := erase_subset _ _ (erase_subset _ _ ha0E)
  have ha1 : a1 ∈ X1 := erase_subset _ _ (erase_subset _ _ ha1E)
  have hne_PP : ∀ a ∈ P1, ∀ b ∈ P2, a ≠ b := fun a ha b hb h => Finset.disjoint_left.mp hPdisj ha (h ▸ hb)
  have hne_XX : ∀ a ∈ X1, ∀ b ∈ X2, a ≠ b := fun a ha b hb h => Finset.disjoint_left.mp hXdisj ha (h ▸ hb)
  have hne_P1X1 : ∀ a ∈ P1, ∀ b ∈ X1, a ≠ b := fun a ha b hb h => Finset.disjoint_left.mp hPX (mem_union_left _ ha) (h ▸ mem_union_left _ hb)
  have hne_P1X2 : ∀ a ∈ P1, ∀ b ∈ X2, a ≠ b := fun a ha b hb h => Finset.disjoint_left.mp hPX (mem_union_left _ ha) (h ▸ mem_union_right _ hb)
  have hne_P2X1 : ∀ a ∈ P2, ∀ b ∈ X1, a ≠ b := fun a ha b hb h => Finset.disjoint_left.mp hPX (mem_union_right _ ha) (h ▸ mem_union_left _ hb)
  have hne_P2X2 : ∀ a ∈ P2, ∀ b ∈ X2, a ≠ b := fun a ha b hb h => Finset.disjoint_left.mp hPX (mem_union_right _ ha) (h ▸ mem_union_right _ hb)
  let L : List V := [x1, p0, a0, p1, a1, p2, x2, y2, q1, b0, q0, y1]
  have hnd : L.Nodup := by
    simp only [L, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
    refine ⟨⟨(hne_P1X1 p0 hp0 x1 hx1).symm, (mem_erase.mp (erase_subset _ _ ha0E)).1.symm, (hne_P1X1 p1 hp1 x1 hx1).symm,
             (mem_erase.mp (erase_subset _ _ ha1E)).1.symm, (hne_P1X1 p2 hp2 x1 hx1).symm, hx12, hne_XX x1 hx1 y2 hy2,
             (hne_P2X1 q1 hq1 x1 hx1).symm, hne_XX x1 hx1 b0 hb0, (hne_P2X1 q0 hq0 x1 hx1).symm, hne_XX x1 hx1 y1 hy1⟩,
            ⟨hne_P1X1 p0 hp0 a0 ha0, hp01, hne_P1X1 p0 hp0 a1 ha1, hp02, hne_P1X1 p0 hp0 x2 hx2, hne_P1X2 p0 hp0 y2 hy2,
             hne_PP p0 hp0 q1 hq1, hne_P1X2 p0 hp0 b0 hb0, hne_PP p0 hp0 q0 hq0, hne_P1X2 p0 hp0 y1 hy1⟩,
            ⟨(hne_P1X1 p1 hp1 a0 ha0).symm, ha01, (hne_P1X1 p2 hp2 a0 ha0).symm, (mem_erase.mp ha0E).1, hne_XX a0 ha0 y2 hy2,
             (hne_P2X1 q1 hq1 a0 ha0).symm, hne_XX a0 ha0 b0 hb0, (hne_P2X1 q0 hq0 a0 ha0).symm, hne_XX a0 ha0 y1 hy1⟩,
            ⟨hne_P1X1 p1 hp1 a1 ha1, hp12, hne_P1X1 p1 hp1 x2 hx2, hne_P1X2 p1 hp1 y2 hy2, hne_PP p1 hp1 q1 hq1,
             hne_P1X2 p1 hp1 b0 hb0, hne_PP p1 hp1 q0 hq0, hne_P1X2 p1 hp1 y1 hy1⟩,
            ⟨(hne_P1X1 p2 hp2 a1 ha1).symm, (mem_erase.mp ha1E).1, hne_XX a1 ha1 y2 hy2, (hne_P2X1 q1 hq1 a1 ha1).symm,
             hne_XX a1 ha1 b0 hb0, (hne_P2X1 q0 hq0 a1 ha1).symm, hne_XX a1 ha1 y1 hy1⟩,
            ⟨hne_P1X1 p2 hp2 x2 hx2, hne_P1X2 p2 hp2 y2 hy2, hne_PP p2 hp2 q1 hq1, hne_P1X2 p2 hp2 b0 hb0,
             hne_PP p2 hp2 q0 hq0, hne_P1X2 p2 hp2 y1 hy1⟩,
            ⟨hne_XX x2 hx2 y2 hy2, (hne_P2X1 q1 hq1 x2 hx2).symm, hne_XX x2 hx2 b0 hb0, (hne_P2X1 q0 hq0 x2 hx2).symm,
             hne_XX x2 hx2 y1 hy1⟩,
            ⟨(hne_P2X2 q1 hq1 y2 hy2).symm, (mem_erase.mp hb0E).1.symm, (hne_P2X2 q0 hq0 y2 hy2).symm, hy12.symm⟩,
            ⟨hne_P2X2 q1 hq1 b0 hb0, hq01.symm, hne_P2X2 q1 hq1 y1 hy1⟩,
            ⟨(hne_P2X2 q0 hq0 b0 hb0).symm, (mem_erase.mp (erase_subset _ _ hb0E)).1⟩,
            hne_P2X2 q0 hq0 y1 hy1⟩
  have hch : L.IsChain R.Adj := by
    simp only [L, List.isChain_cons_cons, List.isChain_singleton, and_true]
    exact ⟨hfullR1 x1 hx1 p0 hp0, (hfullR1 a0 ha0 p0 hp0).symm, hfullR1 a0 ha0 p1 hp1, (hfullR1 a1 ha1 p1 hp1).symm,
      hfullR1 a1 ha1 p2 hp2, (hfullR1 x2 hx2 p2 hp2).symm, hR2, hRq1.symm, hRb0q1.symm, hRqb0.symm, hRq0.symm⟩
  exact hnoR (cycle12_of_list L rfl hnd hch hR1.symm)

/-- Branch B of split majority (`|X1| = |X2| = 7`, Paper lines 980-982). -/
private lemma split_branch_B_77 {R B G : SimpleGraph V}
    {P1 P2 X1 X2 A1 A2 : Finset V} {w : V}
    (hP1 : P1.card = 4) (hP2 : P2.card = 4) (hX1 : X1.card = 7) (hX2 : X2.card = 7)
    (hPdisj : Disjoint P1 P2) (hw1 : w ∉ P1) (hw2 : w ∉ P2)
    (hXdisj : Disjoint X1 X2) (hRowsY : Disjoint (insert w (P1 ∪ P2)) (X1 ∪ X2))
    (hcross : ∀ r ∈ insert w (P1 ∪ P2), ∀ y ∈ X1 ∪ X2, R.Adj r y ∨ B.Adj r y)
    (hYcov : ∀ u ∈ X1 ∪ X2, ∀ v ∈ X1 ∪ X2, u ≠ v → R.Adj u v ∨ B.Adj u v ∨ G.Adj u v)
    (hfull12 : ∀ x ∈ X1, ∀ q ∈ P2, B.Adj x q)
    (hfull21 : ∀ y ∈ X2, ∀ p ∈ P1, B.Adj y p)
    (hA1s : A1 ⊆ X1) (hA1c : 2 ≤ A1.card) (hA1noB : ∀ a ∈ A1, ∀ p ∈ P1, ¬ B.Adj a p)
    (hA2s : A2 ⊆ X2) (hA2c : 2 ≤ A2.card) (hA2noB : ∀ a ∈ A2, ∀ q ∈ P2, ¬ B.Adj a q)
    (hdegR1 : ∀ x ∈ X1, 1 ≤ (P1.filter (R.Adj x)).card)
    (hdegR2 : ∀ y ∈ X2, 1 ≤ (P2.filter (R.Adj y)).card) :
    cycleGraph 12 ⊑ R ∨ cycleGraph 12 ⊑ B ∨ cycleGraph 12 ⊑ G := by
  by_cases hR : cycleGraph 12 ⊑ R
  · exact Or.inl hR
  by_cases hB : cycleGraph 12 ⊑ B
  · exact Or.inr (Or.inl hB)
  right; right
  have hPX : Disjoint (P1 ∪ P2) (X1 ∪ X2) := Disjoint.mono_left (subset_insert _ _) hRowsY
  have hBstar1 := bip_no_two_disj_is_star (S := X1) (T := P1) (Adj := B.Adj) fun x1 hx1 x2 hx2 hxx p1 hp1 p2 hp2 hpp ⟨h1, h2⟩ =>
    split_own_wing_blue_no_two_disj_same hP1 hP2 hPdisj hXdisj hPX (by omega) hfull12 hfull21 hA1s hA1c hA1noB hB hx1 hx2 hxx hp1 hp2 hpp h1 h2
  have hBstar2 := bip_no_two_disj_is_star (S := X2) (T := P2) (Adj := B.Adj) fun y1 hy1 y2 hy2 hyy q1 hq1 q2 hq2 hqq ⟨h1, h2⟩ =>
    split_own_wing_blue_no_two_disj_same hP2 hP1 hPdisj.symm hXdisj.symm (by rw [union_comm P2 P1, union_comm X2 X1]; exact hPX)
      (by omega) hfull21 hfull12 hA2s hA2c hA2noB hB hy1 hy2 hyy hq1 hq2 hqq h1 h2
  have htp1 := split_seven_ten_paths hP1 hP2 hX1 hPdisj hw1 hw2 hfull12
    (fun r hr x hx => hcross r (by rcases mem_insert.mp hr with rfl | h4; exact mem_insert_self _ _; exact mem_insert_of_mem (mem_union_left _ h4)) x (mem_union_left _ hx))
    hdegR1 hBstar1
  have htp2 := split_seven_ten_paths hP2 hP1 hX2 hPdisj.symm hw2 hw1 hfull21
    (fun r hr y hy => hcross r (by rcases mem_insert.mp hr with rfl | h4; exact mem_insert_self _ _; exact mem_insert_of_mem (mem_union_right _ h4)) y (mem_union_right _ hy))
    hdegR2 hBstar2
  -- Helper: ten-paths in color `C` on `L` inside `insert w (P1 ∪ P2)` force every outside vertex in `Other` to have `<= 1` `C`-edge to `L`.
  have hdeg1_of_tp : ∀ {C : SimpleGraph V} {L Other P5 : Finset V},
      Disjoint P5 L → Disjoint P5 Other → Disjoint L Other → ¬ (cycleGraph 12 ⊑ C) →
      (∀ u (hu : u ∈ L) v (hv : v ∈ L), u ≠ v → HasBipPath (fun (p : P5) (a : L) => C.Adj p.1 a.1) 5 ⟨u, hu⟩ ⟨v, hv⟩) →
      ∀ z ∈ Other, (L.filter (C.Adj z)).card ≤ 1 := by
    intro C L Other P5 hPL hPO hLO hnoC htp z hz
    by_contra hgt1
    obtain ⟨S2, hS2s, hS2c⟩ := exists_subset_card_eq (by omega : 2 ≤ (L.filter (C.Adj z)).card)
    obtain ⟨u, v, huv, hEq⟩ := card_eq_two.mp hS2c
    have huF := mem_filter.mp (hS2s (hEq.symm ▸ mem_insert_self _ _))
    have hvF := mem_filter.mp (hS2s (hEq.symm ▸ mem_insert_of_mem (mem_singleton_self _)))
    exact hnoC (bipPath5_with_apex_c12 huF.1 hvF.1 hPL (Finset.disjoint_right.mp hPO hz) (Finset.disjoint_right.mp hLO hz)
      (htp u huF.1 v hvF.1 huv) huF.2 hvF.2)
  have hRows_X1 : Disjoint (insert w (P1 ∪ P2)) X1 := Disjoint.mono_right subset_union_left hRowsY
  have hRows_X2 : Disjoint (insert w (P1 ∪ P2)) X2 := Disjoint.mono_right subset_union_right hRowsY
  have hcov12 : ∀ a ∈ X1, ∀ b ∈ X2, R.Adj a b ∨ B.Adj a b ∨ G.Adj a b := fun a ha b hb =>
    hYcov a (mem_union_left _ ha) b (mem_union_right _ hb) (fun h => Finset.disjoint_left.mp hXdisj ha (h ▸ hb))
  -- Shared closure when BOTH sides have 10-paths in the SAME colour `C` (and `C'` is the other of `R, B`):
  have hsame_color : ∀ {C C' : SimpleGraph V},
      (∀ x ∈ X1, ∀ y ∈ X2, C.Adj x y ∨ C'.Adj x y ∨ G.Adj x y) →
      (∀ y ∈ X2, (X1.filter (C.Adj y)).card ≤ 1) →
      (∀ x ∈ X1, (X2.filter (C.Adj x)).card ≤ 1) →
      (∀ x1 ∈ X1, ∀ x2 ∈ X1, x1 ≠ x2 → ∀ y1 ∈ X2, ∀ y2 ∈ X2, y1 ≠ y2 → ¬ (C.Adj x1 y1 ∧ C.Adj x2 y2)) →
      (∀ x1 ∈ X1, ∀ x2 ∈ X1, x1 ≠ x2 → ∀ y1 ∈ X2, ∀ y2 ∈ X2, y1 ≠ y2 → ¬ (C'.Adj x1 y1 ∧ C'.Adj x2 y2)) →
      cycleGraph 12 ⊑ G := by
    intro C C' hcovC hC_y1 hC_x1 hC_nd hC'_nd
    -- Drop center of `C'`-star from its side and any 1 vertex from the other side -> `6 × 6` missing `<= 1` edge per vertex!
    have hdrop : ∀ (x0 : V) (hx0 : x0 ∈ X1) (y0 : V) (hy0 : y0 ∈ X2),
        (∀ x ∈ X1.erase x0, ∀ y ∈ X2.erase y0, ¬ C'.Adj x y) → cycleGraph 12 ⊑ G := fun x0 hx0 y0 hy0 hnoC' => by
      refine bip_6x6_miss2_c12 (by rw [card_erase_of_mem hx0, hX1]) (by rw [card_erase_of_mem hy0, hX2])
        (Disjoint.mono (erase_subset _ _) (erase_subset _ _) hXdisj) (fun x hx => ?_) (fun y hy => ?_)
      · have hsub : (X2.erase y0).filter (fun y => ¬ G.Adj x y) ⊆ X2.filter (C.Adj x) := fun y hy => by
          have hyE := (mem_filter.mp hy).1; have hnG := (mem_filter.mp hy).2
          rcases hcovC x (erase_subset _ _ hx) y (erase_subset _ _ hyE) with hC | hC' | hG
          · exact mem_filter.mpr ⟨erase_subset _ _ hyE, hC⟩
          · exact (hnoC' x hx y hyE hC').elim
          · exact (hnG hG).elim
        exact ((card_le_card hsub).trans (hC_x1 x (erase_subset _ _ hx))).trans (by decide)
      · have hsub : (X1.erase x0).filter (fun x => ¬ G.Adj x y) ⊆ X1.filter (C.Adj y) := fun x hx => by
          have hxE := (mem_filter.mp hx).1; have hnG := (mem_filter.mp hx).2
          rcases hcovC x (erase_subset _ _ hxE) y (erase_subset _ _ hy) with hC | hC' | hG
          · exact mem_filter.mpr ⟨erase_subset _ _ hxE, hC.symm⟩
          · exact (hnoC' x hxE y hy hC').elim
          · exact (hnG hG).elim
        exact ((card_le_card hsub).trans (hC_y1 y (erase_subset _ _ hy))).trans (by decide)
    have _ := hC_nd
    obtain ⟨x_any, hx_any⟩ := card_pos.mp (by omega : 0 < X1.card)
    obtain ⟨y_any, hy_any⟩ := card_pos.mp (by omega : 0 < X2.card)
    rcases bip_no_two_disj_is_star hC'_nd with hem | ⟨x0, hx0, hstX⟩ | ⟨y0, hy0, hstY⟩
    · exact hdrop x_any hx_any y_any hy_any fun x hx y hy => hem x (erase_subset _ _ hx) y (erase_subset _ _ hy)
    · exact hdrop x0 hx0 y_any hy_any fun x hx y hy => hstX x (erase_subset _ _ hx) (mem_erase.mp hx).1 y (erase_subset _ _ hy)
    · exact hdrop x_any hx_any y0 hy0 fun x hx y hy => hstY y (erase_subset _ _ hy) (mem_erase.mp hy).1 x (erase_subset _ _ hx)
  -- No two disjoint `B`-links across `X1, X2`:
  have hB_nd : ∀ x1 ∈ X1, ∀ x2 ∈ X1, x1 ≠ x2 → ∀ y1 ∈ X2, ∀ y2 ∈ X2, y1 ≠ y2 → ¬ (B.Adj x1 y1 ∧ B.Adj x2 y2) := by
    intro x1 hx1 x2 hx2 hx12 y1 hy1 y2 hy2 hy12 ⟨hB1, hB2⟩
    obtain ⟨Q2, hQ2s, hQ2c⟩ := exists_subset_card_eq (by omega : 2 ≤ P2.card)
    obtain ⟨p0, p1, hp01, hpEq⟩ := card_eq_two.mp hQ2c
    have hp0 : p0 ∈ P2 := hQ2s (hpEq.symm ▸ mem_insert_self _ _)
    have hp1 : p1 ∈ P2 := hQ2s (hpEq.symm ▸ mem_insert_of_mem (mem_singleton_self _))
    obtain ⟨a0, ha0E⟩ := card_pos.mp (by rw [card_erase_of_mem (mem_erase.mpr ⟨hx12.symm, hx2⟩), card_erase_of_mem hx1, hX1]; decide : 0 < ((X1.erase x1).erase x2).card)
    have ha0 : a0 ∈ X1 := erase_subset _ _ (erase_subset _ _ ha0E)
    obtain ⟨P3, hP3s, hP3c⟩ := exists_subset_card_eq (by omega : 3 ≤ P1.card)
    obtain ⟨q0, q1, q2, hq01, hq02, hq12, hqEq⟩ := card_eq_three.mp hP3c
    have hq0 : q0 ∈ P1 := hP3s (hqEq.symm ▸ mem_insert_self _ _)
    have hq1 : q1 ∈ P1 := hP3s (hqEq.symm ▸ mem_insert_of_mem (mem_insert_self _ _))
    have hq2 : q2 ∈ P1 := hP3s (hqEq.symm ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
    obtain ⟨B2, hB2s, hB2c⟩ := exists_subset_card_eq (by rw [card_erase_of_mem (mem_erase.mpr ⟨hy12.symm, hy2⟩), card_erase_of_mem hy1, hX2]; decide : 2 ≤ ((X2.erase y1).erase y2).card)
    obtain ⟨b0, b1, hb01, hbEq⟩ := card_eq_two.mp hB2c
    have hb0E := hB2s (hbEq.symm ▸ mem_insert_self _ _); have hb1E := hB2s (hbEq.symm ▸ mem_insert_of_mem (mem_singleton_self _))
    have hb0 : b0 ∈ X2 := erase_subset _ _ (erase_subset _ _ hb0E); have hb1 : b1 ∈ X2 := erase_subset _ _ (erase_subset _ _ hb1E)
    have hne_PP : ∀ a ∈ P1, ∀ b ∈ P2, a ≠ b := fun a ha b hb h => Finset.disjoint_left.mp hPdisj ha (h ▸ hb)
    have hne_XX : ∀ a ∈ X1, ∀ b ∈ X2, a ≠ b := fun a ha b hb h => Finset.disjoint_left.mp hXdisj ha (h ▸ hb)
    have hne_P1X1 : ∀ a ∈ P1, ∀ b ∈ X1, a ≠ b := fun a ha b hb h => Finset.disjoint_left.mp hPX (mem_union_left _ ha) (h ▸ mem_union_left _ hb)
    have hne_P1X2 : ∀ a ∈ P1, ∀ b ∈ X2, a ≠ b := fun a ha b hb h => Finset.disjoint_left.mp hPX (mem_union_left _ ha) (h ▸ mem_union_right _ hb)
    have hne_P2X1 : ∀ a ∈ P2, ∀ b ∈ X1, a ≠ b := fun a ha b hb h => Finset.disjoint_left.mp hPX (mem_union_right _ ha) (h ▸ mem_union_left _ hb)
    have hne_P2X2 : ∀ a ∈ P2, ∀ b ∈ X2, a ≠ b := fun a ha b hb h => Finset.disjoint_left.mp hPX (mem_union_right _ ha) (h ▸ mem_union_right _ hb)
    let L : List V := [x1, p0, a0, p1, x2, y2, q0, b0, q1, b1, q2, y1]
    have hnd : L.Nodup := by
      simp only [L, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
      refine ⟨⟨(hne_P2X1 p0 hp0 x1 hx1).symm, (mem_erase.mp (erase_subset _ _ ha0E)).1.symm, (hne_P2X1 p1 hp1 x1 hx1).symm,
               hx12, hne_XX x1 hx1 y2 hy2, (hne_P1X1 q0 hq0 x1 hx1).symm, hne_XX x1 hx1 b0 hb0,
               (hne_P1X1 q1 hq1 x1 hx1).symm, hne_XX x1 hx1 b1 hb1, (hne_P1X1 q2 hq2 x1 hx1).symm, hne_XX x1 hx1 y1 hy1⟩,
              ⟨hne_P2X1 p0 hp0 a0 ha0, hp01, hne_P2X1 p0 hp0 x2 hx2, hne_P2X2 p0 hp0 y2 hy2, (hne_PP q0 hq0 p0 hp0).symm,
               hne_P2X2 p0 hp0 b0 hb0, (hne_PP q1 hq1 p0 hp0).symm, hne_P2X2 p0 hp0 b1 hb1, (hne_PP q2 hq2 p0 hp0).symm, hne_P2X2 p0 hp0 y1 hy1⟩,
              ⟨(hne_P2X1 p1 hp1 a0 ha0).symm, (mem_erase.mp ha0E).1, hne_XX a0 ha0 y2 hy2, (hne_P1X1 q0 hq0 a0 ha0).symm,
               hne_XX a0 ha0 b0 hb0, (hne_P1X1 q1 hq1 a0 ha0).symm, hne_XX a0 ha0 b1 hb1, (hne_P1X1 q2 hq2 a0 ha0).symm, hne_XX a0 ha0 y1 hy1⟩,
              ⟨hne_P2X1 p1 hp1 x2 hx2, hne_P2X2 p1 hp1 y2 hy2, (hne_PP q0 hq0 p1 hp1).symm, hne_P2X2 p1 hp1 b0 hb0,
               (hne_PP q1 hq1 p1 hp1).symm, hne_P2X2 p1 hp1 b1 hb1, (hne_PP q2 hq2 p1 hp1).symm, hne_P2X2 p1 hp1 y1 hy1⟩,
              ⟨hne_XX x2 hx2 y2 hy2, (hne_P1X1 q0 hq0 x2 hx2).symm, hne_XX x2 hx2 b0 hb0, (hne_P1X1 q1 hq1 x2 hx2).symm,
               hne_XX x2 hx2 b1 hb1, (hne_P1X1 q2 hq2 x2 hx2).symm, hne_XX x2 hx2 y1 hy1⟩,
              ⟨(hne_P1X2 q0 hq0 y2 hy2).symm, (mem_erase.mp hb0E).1.symm, (hne_P1X2 q1 hq1 y2 hy2).symm,
               (mem_erase.mp hb1E).1.symm, (hne_P1X2 q2 hq2 y2 hy2).symm, hy12.symm⟩,
              ⟨hne_P1X2 q0 hq0 b0 hb0, hq01, hne_P1X2 q0 hq0 b1 hb1, hq02, hne_P1X2 q0 hq0 y1 hy1⟩,
              ⟨(hne_P1X2 q1 hq1 b0 hb0).symm, hb01, (hne_P1X2 q2 hq2 b0 hb0).symm, (mem_erase.mp (erase_subset _ _ hb0E)).1⟩,
              ⟨hne_P1X2 q1 hq1 b1 hb1, hq12, hne_P1X2 q1 hq1 y1 hy1⟩,
              ⟨(hne_P1X2 q2 hq2 b1 hb1).symm, (mem_erase.mp (erase_subset _ _ hb1E)).1⟩,
              hne_P1X2 q2 hq2 y1 hy1⟩
    have hch : L.IsChain B.Adj := by
      simp only [L, List.isChain_cons_cons, List.isChain_singleton, and_true]
      exact ⟨hfull12 x1 hx1 p0 hp0, (hfull12 a0 ha0 p0 hp0).symm, hfull12 a0 ha0 p1 hp1, (hfull12 x2 hx2 p1 hp1).symm,
        hB2, hfull21 y2 hy2 q0 hq0, (hfull21 b0 hb0 q0 hq0).symm, hfull21 b0 hb0 q1 hq1, (hfull21 b1 hb1 q1 hq1).symm,
        hfull21 b1 hb1 q2 hq2, (hfull21 y1 hy1 q2 hq2).symm⟩
    exact hB (cycle12_of_list L rfl hnd hch hB1.symm)
  -- No two disjoint `R`-links across `X1, X2`:
  have hR_nd : ∀ x1 ∈ X1, ∀ x2 ∈ X1, x1 ≠ x2 → ∀ y1 ∈ X2, ∀ y2 ∈ X2, y1 ≠ y2 → ¬ (R.Adj x1 y1 ∧ R.Adj x2 y2) := by
    intro x1 hx1 x2 hx2 hx12 y1 hy1 y2 hy2 hy12 ⟨hR1, hR2⟩
    by_cases hex1 : ∃ x ∈ X1, ∃ p ∈ P1, B.Adj x p
    · obtain ⟨x0, hx0, p0, hp0, hB0⟩ := hex1
      have hfullR2 : ∀ y ∈ X2, ∀ q ∈ P2, R.Adj y q := fun y hy q hq =>
        ((hcross q (mem_insert_of_mem (mem_union_right _ hq)) y (mem_union_right _ hy)).resolve_right fun hBy =>
          split_own_wing_blue_no_opp hP1 hP2 hPdisj hXdisj hPX hfull12 hfull21 hA1s hA1c hA1noB hA2s hA2c hA2noB hB hx0 hp0 hB0 hy hq hBy.symm).symm
      exact split_77_no_two_disj_R_ordered hP2 hP1 hX2 hX1 hPdisj.symm hXdisj.symm
        (by rw [union_comm P2 P1, union_comm X2 X1]; exact hPX) hfullR2
        (fun p hp x hx => hcross p (mem_insert_of_mem (mem_union_left _ hp)) x (mem_union_left _ hx))
        hdegR1 hBstar1 hR hy1 hy2 hy12 hx1 hx2 hx12 hR1.symm hR2.symm
    · push Not at hex1
      have hfullR1 : ∀ x ∈ X1, ∀ p ∈ P1, R.Adj x p := fun x hx p hp =>
        ((hcross p (mem_insert_of_mem (mem_union_left _ hp)) x (mem_union_left _ hx)).resolve_right fun hBx => hex1 x hx p hp hBx.symm).symm
      exact split_77_no_two_disj_R_ordered hP1 hP2 hX1 hX2 hPdisj hXdisj hPX hfullR1
        (fun q hq y hy => hcross q (mem_insert_of_mem (mem_union_right _ hq)) y (mem_union_right _ hy))
        hdegR2 hBstar2 hR hx1 hx2 hx12 hy1 hy2 hy12 hR1 hR2
  have hRows_X1' : Disjoint (insert w (P2 ∪ P1)) X1 := by rw [union_comm P2 P1]; exact hRows_X1
  have hRows_X2' : Disjoint (insert w (P2 ∪ P1)) X2 := by rw [union_comm P2 P1]; exact hRows_X2
  rcases htp1 with ⟨P5_1, hP5_1s, _, h1⟩ | ⟨P5_1, hP5_1s, _, h1⟩ <;>
    rcases htp2 with ⟨P5_2, hP5_2s, _, h2⟩ | ⟨P5_2, hP5_2s, _, h2⟩
  · -- Both `B`:
    exact hsame_color (C := B) (C' := R) (fun a ha b hb => (hcov12 a ha b hb).elim (Or.inr ∘ Or.inl) (fun h => h.elim Or.inl (Or.inr ∘ Or.inr)))
      (hdeg1_of_tp (Disjoint.mono_left hP5_1s hRows_X1) (Disjoint.mono_left hP5_1s hRows_X2) hXdisj hB h1)
      (hdeg1_of_tp (Disjoint.mono_left hP5_2s hRows_X2') (Disjoint.mono_left hP5_2s hRows_X1') hXdisj.symm hB h2) hB_nd hR_nd
  · -- `X1` is `B`, `X2` is `R`: `seven_by_seven_deg1_green_c12`!
    exact seven_by_seven_deg1_green_c12 (R := B) (B' := R) hX1 hX2 hXdisj
      (fun a ha b hb => (hcov12 a ha b hb).elim (Or.inr ∘ Or.inl) (fun h => h.elim Or.inl (Or.inr ∘ Or.inr)))
      (hdeg1_of_tp (Disjoint.mono_left hP5_1s hRows_X1) (Disjoint.mono_left hP5_1s hRows_X2) hXdisj hB h1)
      (hdeg1_of_tp (Disjoint.mono_left hP5_2s hRows_X2') (Disjoint.mono_left hP5_2s hRows_X1') hXdisj.symm hR h2)
  · -- `X1` is `R`, `X2` is `B`: `seven_by_seven_deg1_green_c12`!
    exact seven_by_seven_deg1_green_c12 (R := R) (B' := B) hX1 hX2 hXdisj hcov12
      (hdeg1_of_tp (Disjoint.mono_left hP5_1s hRows_X1) (Disjoint.mono_left hP5_1s hRows_X2) hXdisj hR h1)
      (hdeg1_of_tp (Disjoint.mono_left hP5_2s hRows_X2') (Disjoint.mono_left hP5_2s hRows_X1') hXdisj.symm hB h2)
  · -- Both `R`:
    exact hsame_color (C := R) (C' := B) hcov12
      (hdeg1_of_tp (Disjoint.mono_left hP5_1s hRows_X1) (Disjoint.mono_left hP5_1s hRows_X2) hXdisj hR h1)
      (hdeg1_of_tp (Disjoint.mono_left hP5_2s hRows_X2') (Disjoint.mono_left hP5_2s hRows_X1') hXdisj.symm hR h2) hR_nd hB_nd

/-- Ordered split majority handler (`F2.card <= F1.card`, Paper lines 966-983). -/
private lemma host_R9_split_ordered {R B G : SimpleGraph V}
    (hRB : Disjoint R B) (hRG : Disjoint R G) (hBG : Disjoint B G)
    {Rows Y A1 A2 P1 P2 : Finset V} {w : V}
    (hRows_eq : insert w (P1 ∪ P2) = Rows) (hY : Y.card = 14) (hdisj : Disjoint Rows Y)
    (hcross : ∀ r ∈ Rows, ∀ y ∈ Y, R.Adj r y ∨ B.Adj r y)
    (hYcov : ∀ u ∈ Y, ∀ v ∈ Y, u ≠ v → R.Adj u v ∨ B.Adj u v ∨ G.Adj u v)
    (hG56 : edgeCountIn G Y ≤ 56)
    (hP1 : P1.card = 4) (hP2 : P2.card = 4) (hP12 : Disjoint P1 P2)
    (hw1 : w ∉ P1) (hw2 : w ∉ P2)
    (hA1sub : A1 ⊆ Y) (hA2sub : A2 ⊆ Y) (hA1c : 2 ≤ A1.card) (hA2c : 2 ≤ A2.card)
    (hA1full : ∀ a ∈ A1, ∀ p ∈ P1, R.Adj a p)
    (hA2full : ∀ a ∈ A2, ∀ q ∈ P2, R.Adj a q)
    (hno_bridge : ∀ y ∈ Y, ∀ p1 ∈ P1, ∀ p2 ∈ P2, ¬ (R.Adj y p1 ∧ R.Adj y p2))
    (hF_ord : (Y.filter fun y => (P2.filter (R.Adj y)).Nonempty).card ≤
      (Y.filter fun y => (P1.filter (R.Adj y)).Nonempty).card) :
    cycleGraph 12 ⊑ R ∨ cycleGraph 12 ⊑ B ∨ cycleGraph 12 ⊑ G := by
  let F1 := Y.filter fun y => (P1.filter (R.Adj y)).Nonempty
  let F2 := Y.filter fun y => (P2.filter (R.Adj y)).Nonempty
  let F0 := Y \ (F1 ∪ F2)
  let X1 := F1 ∪ F0
  let X2 := F2
  have hF12 : Disjoint F1 F2 := Finset.disjoint_left.mpr fun y h1 h2 => by
    obtain ⟨p1, hp1⟩ := (mem_filter.mp h1).2; obtain ⟨p2, hp2⟩ := (mem_filter.mp h2).2
    exact hno_bridge y (mem_filter.mp h1).1 p1 (mem_filter.mp hp1).1 p2 (mem_filter.mp hp2).1
      ⟨(mem_filter.mp hp1).2, (mem_filter.mp hp2).2⟩
  have hXdisj : Disjoint X1 X2 := disjoint_union_left.mpr ⟨hF12, Disjoint.mono_right subset_union_right disjoint_sdiff_self_left⟩
  have hXunion : X1 ∪ X2 = Y := by
    ext y; simp only [X1, X2, F0, mem_union, mem_sdiff]
    constructor
    · rintro ((h | ⟨h, _⟩) | h); exact (mem_filter.mp h).1; exact h; exact (mem_filter.mp h).1
    · intro hy; by_cases h1 : y ∈ F1; exact Or.inl (Or.inl h1)
      by_cases h2 : y ∈ F2; exact Or.inr h2
      exact Or.inl (Or.inr ⟨hy, fun hm => hm.elim h1 h2⟩)
  have hXsum : X1.card + X2.card = 14 := by rw [← card_union_of_disjoint hXdisj, hXunion, hY]
  have hF1_le_X1 : F1.card ≤ X1.card := card_le_card subset_union_left
  have hX2F2 : X2.card = F2.card := rfl
  have hX1_ge7 : 7 ≤ X1.card := by change F2.card ≤ F1.card at hF_ord; omega
  have hA1X1 : A1 ⊆ X1 := fun a ha => by
    obtain ⟨p0, hp0⟩ := card_pos.mp (by omega : 0 < P1.card)
    exact mem_union_left _ (mem_filter.mpr ⟨hA1sub ha, p0, mem_filter.mpr ⟨hp0, hA1full a ha p0 hp0⟩⟩)
  have hA2X2 : A2 ⊆ X2 := fun a ha => by
    obtain ⟨q0, hq0⟩ := card_pos.mp (by omega : 0 < P2.card)
    exact mem_filter.mpr ⟨hA2sub ha, q0, mem_filter.mpr ⟨hq0, hA2full a ha q0 hq0⟩⟩
  have hX2_ge2 : 2 ≤ X2.card := hA2c.trans (card_le_card hA2X2)
  have hP1sub : P1 ⊆ Rows := hRows_eq ▸ subset_union_left.trans (subset_insert _ _)
  have hP2sub : P2 ⊆ Rows := hRows_eq ▸ subset_union_right.trans (subset_insert _ _)
  have hwRows : w ∈ Rows := hRows_eq ▸ mem_insert_self _ _
  have hfull12 : ∀ x ∈ X1, ∀ q ∈ P2, B.Adj x q := fun x hx q hq => by
    have hxY : x ∈ Y := hXunion ▸ mem_union_left _ hx
    have hxF2 : x ∉ F2 := Finset.disjoint_left.mp hXdisj hx
    exact ((hcross q (hP2sub hq) x hxY).resolve_left fun hR => hxF2 (mem_filter.mpr ⟨hxY, q, mem_filter.mpr ⟨hq, hR.symm⟩⟩)).symm
  have hfull21 : ∀ y ∈ X2, ∀ p ∈ P1, B.Adj y p := fun y hy p hp => by
    have hyY : y ∈ Y := hXunion ▸ mem_union_right _ hy
    have hyF1 : y ∉ F1 := Finset.disjoint_right.mp hF12 hy
    exact ((hcross p (hP1sub hp) y hyY).resolve_left fun hR => hyF1 (mem_filter.mpr ⟨hyY, p, mem_filter.mpr ⟨hp, hR.symm⟩⟩)).symm
  have hA1noB : ∀ a ∈ A1, ∀ p ∈ P1, ¬ B.Adj a p := fun a ha p hp hB => SimpleGraph.disjoint_left.mp hRB a p (hA1full a ha p hp) hB
  have hA2noB : ∀ a ∈ A2, ∀ q ∈ P2, ¬ B.Adj a q := fun a ha q hq hB => SimpleGraph.disjoint_left.mp hRB a q (hA2full a ha q hq) hB
  have hRows_X : Disjoint (insert w (P1 ∪ P2)) (X1 ∪ X2) := by rw [hRows_eq, hXunion]; exact hdisj
  have hPX : Disjoint (P1 ∪ P2) (X1 ∪ X2) := Disjoint.mono_left (subset_insert _ _) hRows_X
  by_cases hX1_8 : 8 ≤ X1.card
  · -- Branch A: `8 <= X1.card`!
    by_cases hR : cycleGraph 12 ⊑ R
    · exact Or.inl hR
    by_cases hB : cycleGraph 12 ⊑ B
    · exact Or.inr (Or.inl hB)
    by_cases hex_disc : ∃ x_disc ∈ X1, 2 ≤ (P1.filter (B.Adj x_disc)).card
    · -- Subbranch A1: discard `x_disc`, `H := X1.erase x_disc` is FULL red to `P1`, `X2` is FULL red to `P2`!
      obtain ⟨x_disc, hx_disc, hxd2⟩ := hex_disc
      let H := X1.erase x_disc
      have hH7 : 7 ≤ H.card := by rw [card_erase_of_mem hx_disc]; omega
      have hHX13 : H.card + X2.card = 13 := by rw [card_erase_of_mem hx_disc]; omega
      have hY_eq : insert x_disc (H ∪ X2) = Y := by
        rw [← hXunion]; ext v; simp only [H, mem_insert, mem_union, mem_erase]
        constructor
        · rintro (rfl | ⟨_, h⟩ | h); exact Or.inl hx_disc; exact Or.inl h; exact Or.inr h
        · rintro (h | h); by_cases e : v = x_disc; exact Or.inl e; exact Or.inr (Or.inl ⟨e, h⟩); exact Or.inr (Or.inr h)
      have hP1H : ∀ p ∈ P1, ∀ h ∈ H, R.Adj p h := fun p hp h hh => by
        have hhX := erase_subset _ _ hh; have hne := (mem_erase.mp hh).1
        refine (hcross p (hP1sub hp) h (hXunion ▸ mem_union_left _ hhX)).resolve_right fun hBh => ?_
        obtain ⟨p', hp'E⟩ := card_pos.mp (by
          have h1 : (P1.filter (B.Adj x_disc)).card - 1 ≤ ((P1.filter (B.Adj x_disc)).erase p).card := by
            by_cases hm : p ∈ P1.filter (B.Adj x_disc); rw [card_erase_of_mem hm]; rw [erase_eq_of_notMem hm]; omega
          omega : 0 < ((P1.filter (B.Adj x_disc)).erase p).card)
        exact split_own_wing_blue_no_two_disj_same hP1 hP2 hP12 hXdisj hPX hX2_ge2 hfull12 hfull21 hA1X1 hA1c hA1noB hB
          hx_disc hhX hne.symm (mem_filter.mp (erase_subset _ _ hp'E)).1 hp (mem_erase.mp hp'E).1
          (mem_filter.mp (erase_subset _ _ hp'E)).2 hBh.symm
      have hX2P2 : ∀ y ∈ X2, ∀ q ∈ P2, R.Adj y q := fun y hy q hq => by
        obtain ⟨p1, hp1F⟩ := card_pos.mp (by omega : 0 < (P1.filter (B.Adj x_disc)).card)
        exact ((hcross q (hP2sub hq) y (hXunion ▸ mem_union_right _ hy)).resolve_right fun hBy =>
          split_own_wing_blue_no_opp hP1 hP2 hP12 hXdisj hPX hfull12 hfull21 hA1X1 hA1c hA1noB hA2X2 hA2c hA2noB hB
            hx_disc (mem_filter.mp hp1F).1 (mem_filter.mp hp1F).2 hy hq hBy.symm).symm
      have hRows_ins : Disjoint (insert w (P1 ∪ P2)) (insert x_disc (H ∪ X2)) := by rw [hRows_eq, hY_eq]; exact hdisj
      by_cases hwR3 : 3 ≤ (H.filter (R.Adj w)).card
      · exact split_branch_A1_unified hRB hRG hBG hP1 hP2 hH7 hHX13 hP12 hw1 hw2
          (Disjoint.mono_left (erase_subset _ _) hXdisj) (notMem_erase _ _) (Finset.disjoint_left.mp hXdisj hx_disc)
          hRows_ins hP1H hwR3 (fun h hh => hcross w hwRows h (hXunion ▸ mem_union_left _ (erase_subset _ _ hh)))
          (fun q hq h hh => (hfull12 h (erase_subset _ _ hh) q hq).symm)
          hfull21 hX2P2 (fun y hy => hcross w hwRows y (hXunion ▸ mem_union_right _ hy))
          (hY_eq.symm ▸ hYcov) (hY_eq.symm ▸ hG56)
      · have hwB3 : 3 ≤ (H.filter (B.Adj w)).card := by
          have hsub : H ⊆ H.filter (R.Adj w) ∪ H.filter (B.Adj w) := fun h hh =>
            (hcross w hwRows h (hXunion ▸ mem_union_left _ (erase_subset _ _ hh))).elim
              (fun hr => mem_union_left _ (mem_filter.mpr ⟨hh, hr⟩)) (fun hb => mem_union_right _ (mem_filter.mpr ⟨hh, hb⟩))
          have hle := (card_le_card hsub).trans (card_union_le _ _); omega
        have hres := split_branch_A1_unified hRB.symm hBG hRG hP2 hP1 hH7 hHX13 hP12.symm hw2 hw1
          (Disjoint.mono_left (erase_subset _ _) hXdisj) (notMem_erase _ _) (Finset.disjoint_left.mp hXdisj hx_disc)
          (by rw [union_comm P2 P1]; exact hRows_ins)
          (fun q hq h hh => (hfull12 h (erase_subset _ _ hh) q hq).symm) hwB3
          (fun h hh => (hcross w hwRows h (hXunion ▸ mem_union_left _ (erase_subset _ _ hh))).symm)
          hP1H hX2P2 hfull21 (fun y hy => (hcross w hwRows y (hXunion ▸ mem_union_right _ hy)).symm)
          (fun u hu v hv huv => (hYcov u (hY_eq ▸ hu) v (hY_eq ▸ hv) huv).elim (Or.inr ∘ Or.inl) (fun h => h.elim Or.inl (Or.inr ∘ Or.inr)))
          (hY_eq.symm ▸ hG56)
        rcases hres with h | h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
    · -- Subbranch A2: `∀ x ∈ X1, deg_B(x, P1) <= 1`!
      push Not at hex_disc
      have hX1_B1 : ∀ x ∈ X1, (P1.filter (B.Adj x)).card ≤ 1 := fun x hx => by have := hex_disc x hx; omega
      have hX1_R3 : ∀ x ∈ X1, 3 ≤ (P1.filter (R.Adj x)).card := fun x hx => by
        have hsub : P1 ⊆ P1.filter (R.Adj x) ∪ P1.filter (B.Adj x) := fun p hp =>
          (hcross p (hP1sub hp) x (hXunion ▸ mem_union_left _ hx)).elim
            (fun hr => mem_union_left _ (mem_filter.mpr ⟨hp, hr.symm⟩)) (fun hb => mem_union_right _ (mem_filter.mpr ⟨hp, hb.symm⟩))
        have hle := (card_le_card hsub).trans (card_union_le _ _); have := hX1_B1 x hx; omega
      let P5 := insert w P1
      have hP5c : P5.card = 5 := by rw [card_insert_of_notMem hw1, hP1]
      have hP5_P2 : Disjoint P5 P2 := disjoint_insert_left.mpr ⟨hw2, hP12⟩
      have hP5X1 : Disjoint P5 X1 := Disjoint.mono (insert_subset (mem_insert_self _ _) (subset_union_left.trans (subset_insert _ _))) subset_union_left hRows_X
      have hP5X2 : Disjoint P5 X2 := Disjoint.mono (insert_subset (mem_insert_self _ _) (subset_union_left.trans (subset_insert _ _))) subset_union_right hRows_X
      have hP2X1 : Disjoint P2 X1 := Disjoint.mono (subset_union_right.trans (subset_insert _ _)) subset_union_left hRows_X
      have hP2X2 : Disjoint P2 X2 := Disjoint.mono (subset_union_right.trans (subset_insert _ _)) subset_union_right hRows_X
      by_cases hex_sw : ∃ p_sw ∈ P5, 3 ≤ (X1.filter (B.Adj p_sw)).card
      · -- Switch colours `(R, B) -> (B, R)` on `P' = insert p_sw P2, Q' = P5.erase p_sw`!
        obtain ⟨p_sw, hp_sw, hsw3⟩ := hex_sw
        let P' := insert p_sw P2
        let Q' := P5.erase p_sw
        have hp_sw_P2 : p_sw ∉ P2 := Finset.disjoint_left.mp hP5_P2 hp_sw
        have hP'c : P'.card = 5 := by rw [card_insert_of_notMem hp_sw_P2, hP2]
        have hQ'c : Q'.card = 4 := by rw [card_erase_of_mem hp_sw, hP5c]
        have hP'Q' : Disjoint P' Q' := disjoint_insert_left.mpr ⟨notMem_erase _ _, Disjoint.mono_right (erase_subset _ _) hP5_P2.symm⟩
        have hP'sub : P' ⊆ Rows := insert_subset (by rcases mem_insert.mp hp_sw with rfl | h4; exact hwRows; exact hP1sub h4) hP2sub
        have hQ'sub : Q' ⊆ Rows := (erase_subset _ _).trans (insert_subset hwRows hP1sub)
        have hQ'miss : ∀ q ∈ Q', (X1.filter fun h => ¬ R.Adj q h).card ≤ 1 := fun q hq => by
          have hsub : X1.filter (fun h => ¬ R.Adj q h) ⊆ X1.filter (B.Adj q) := fun h hh =>
            mem_filter.mpr ⟨(mem_filter.mp hh).1, (hcross q (hQ'sub hq) h (hXunion ▸ mem_union_left _ (mem_filter.mp hh).1)).resolve_left (mem_filter.mp hh).2⟩
          refine (card_le_card hsub).trans ?_
          by_contra hgt1
          have h2 := (blue_two_outside_deg2 hP2 (by omega) hP2X1
            (fun r hr => by have : X1.filter (fun h => ¬ B.Adj r h) = ∅ := filter_eq_empty_iff.mpr fun h hh => not_not.mpr (hfull12 h hh r hr).symm; rw [this]; simp)
            (fun h hh => by have : P2.filter (B.Adj h) = P2 := filter_true_of_mem fun r hr => hfull12 h hh r hr; rw [this, hP2]; decide)
            hB (mem_erase.mp hq).1.symm hp_sw_P2 (Finset.disjoint_left.mp hP5X1 hp_sw)
            (Finset.disjoint_left.mp hP5_P2 (erase_subset _ _ hq)) (Finset.disjoint_left.mp hP5X1 (erase_subset _ _ hq))
            (by omega) (by omega)).2
          omega
        have hX1degQ' : ∀ x ∈ X1, 2 ≤ (Q'.filter (R.Adj x)).card := fun x hx => by
          have hsub : (P1.filter (R.Adj x)).erase p_sw ⊆ Q'.filter (R.Adj x) := fun p hp =>
            mem_filter.mpr ⟨mem_erase.mpr ⟨(mem_erase.mp hp).1, mem_insert_of_mem (mem_filter.mp (erase_subset _ _ hp)).1⟩,
              (mem_filter.mp (erase_subset _ _ hp)).2⟩
          have h1 : (P1.filter (R.Adj x)).card - 1 ≤ ((P1.filter (R.Adj x)).erase p_sw).card := by
            by_cases hm : p_sw ∈ P1.filter (R.Adj x); rw [card_erase_of_mem hm]; rw [erase_eq_of_notMem hm]; omega
          have := hX1_R3 x hx; have := card_le_card hsub; omega
        have hBstar2 := bip_no_two_disj_is_star (S := X2) (T := P2) (Adj := B.Adj) fun y1 hy1 y2 hy2 hyy q1 hq1 q2 hq2 hqq ⟨h1, h2⟩ =>
          split_own_wing_blue_no_two_disj_same hP2 hP1 hP12.symm hXdisj.symm (by rw [union_comm P2 P1, union_comm X2 X1]; exact hPX)
            (by omega) hfull21 hfull12 hA2X2 hA2c hA2noB hB hy1 hy2 hyy hq1 hq2 hqq h1 h2
        have hex_Ysub : ∃ Y_sub ⊆ X2, (X2 \ Y_sub).card ≤ 1 ∧ ∀ y1 ∈ Y_sub, ∀ y2 ∈ Y_sub, y1 ≠ y2 → ∃ p ∈ P', R.Adj p y1 ∧ R.Adj p y2 := by
          rcases hBstar2 with hem | ⟨y0, hy0, hstY⟩ | ⟨q0, hq0, hstQ⟩
          · obtain ⟨q1, hq1⟩ := card_pos.mp (by omega : 0 < P2.card)
            exact ⟨X2, Subset.rfl, by simp, fun y1 hy1 y2 hy2 _ => ⟨q1, mem_insert_of_mem hq1,
              (hcross q1 (hP2sub hq1) y1 (hXunion ▸ mem_union_right _ hy1)).resolve_right fun hBy => hem y1 hy1 q1 hq1 hBy.symm,
              (hcross q1 (hP2sub hq1) y2 (hXunion ▸ mem_union_right _ hy2)).resolve_right fun hBy => hem y2 hy2 q1 hq1 hBy.symm⟩⟩
          · obtain ⟨q1, hq1⟩ := card_pos.mp (by omega : 0 < P2.card)
            refine ⟨X2.erase y0, erase_subset _ _, ?_, fun y1 hy1 y2 hy2 _ => ⟨q1, mem_insert_of_mem hq1,
              (hcross q1 (hP2sub hq1) y1 (hXunion ▸ mem_union_right _ (erase_subset _ _ hy1))).resolve_right fun hBy =>
                hstY y1 (erase_subset _ _ hy1) (mem_erase.mp hy1).1 q1 hq1 hBy.symm,
              (hcross q1 (hP2sub hq1) y2 (hXunion ▸ mem_union_right _ (erase_subset _ _ hy2))).resolve_right fun hBy =>
                hstY y2 (erase_subset _ _ hy2) (mem_erase.mp hy2).1 q1 hq1 hBy.symm⟩⟩
            have hsd := card_sdiff_add_card_eq_card (erase_subset y0 X2); rw [card_erase_of_mem hy0] at hsd; omega
          · obtain ⟨q1, hq1E⟩ := card_pos.mp (by rw [card_erase_of_mem hq0, hP2]; decide : 0 < (P2.erase q0).card)
            have hq1 := erase_subset _ _ hq1E
            exact ⟨X2, Subset.rfl, by simp, fun y1 hy1 y2 hy2 _ => ⟨q1, mem_insert_of_mem hq1,
              (hcross q1 (hP2sub hq1) y1 (hXunion ▸ mem_union_right _ hy1)).resolve_right fun hBy => hstQ q1 hq1 (mem_erase.mp hq1E).1 y1 hy1 hBy.symm,
              (hcross q1 (hP2sub hq1) y2 (hXunion ▸ mem_union_right _ hy2)).resolve_right fun hBy => hstQ q1 hq1 (mem_erase.mp hq1E).1 y2 hy2 hBy.symm⟩⟩
        obtain ⟨Y_sub, hYsub, hYexc, hshare⟩ := hex_Ysub
        have hres := counting_h_ge_8 hRB.symm hBG hRG hP'c hQ'c hX1_8 hXsum hP'Q'
          (Disjoint.mono hP'sub (hXunion ▸ subset_union_left) hdisj) (Disjoint.mono hP'sub (hXunion ▸ subset_union_right) hdisj)
          (Disjoint.mono hQ'sub (hXunion ▸ subset_union_left) hdisj) (Disjoint.mono hQ'sub (hXunion ▸ subset_union_right) hdisj)
          hXdisj (fun p hp x hx => (hcross p (hP'sub hp) x (hXunion ▸ mem_union_left _ hx)).symm)
          hQ'miss hX1degQ'
          (fun p hp => by
            rcases mem_insert.mp hp with rfl | hp2
            · exact hsw3
            · have : X1.filter (B.Adj p) = X1 := filter_true_of_mem fun x hx => (hfull12 x hx p hp2).symm; rw [this]; omega)
          (fun x hx => by
            have hsub : P2 ⊆ P'.filter (B.Adj x) := fun q hq => mem_filter.mpr ⟨mem_insert_of_mem hq, hfull12 x hx q hq⟩
            have := card_le_card hsub; rw [hP2] at this; omega)
          (fun u hu v hv huv => (hYcov u (hXunion ▸ hu) v (hXunion ▸ hv) huv).elim (Or.inr ∘ Or.inl) (fun h => h.elim Or.inl (Or.inr ∘ Or.inr)))
          (hXunion.symm ▸ hG56) hYsub hYexc hshare
        rcases hres with h | h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      · -- Keep `(R, B)` directly on `P5 = insert w P1, Q = P2`!
        push Not at hex_sw
        obtain ⟨p0, hp0⟩ := card_pos.mp (by omega : 0 < P1.card)
        exact counting_h_ge_8 hRB hRG hBG hP5c hP2 hX1_8 hXsum hP5_P2 hP5X1 hP5X2 hP2X1 hP2X2 hXdisj
          (fun p hp x hx => hcross p (by rcases mem_insert.mp hp with rfl | h4; exact hwRows; exact hP1sub h4) x (hXunion ▸ mem_union_left _ hx))
          (fun q hq => by have : X1.filter (fun h => ¬ B.Adj q h) = ∅ := filter_eq_empty_iff.mpr fun h hh => not_not.mpr (hfull12 h hh q hq).symm; rw [this]; simp)
          (fun h hh => by have : P2.filter (B.Adj h) = P2 := filter_true_of_mem fun q hq => hfull12 h hh q hq; rw [this, hP2]; decide)
          (fun p hp => by
            have hB2 : (X1.filter (B.Adj p)).card ≤ 2 := by have := hex_sw p hp; omega
            have hsub : X1 ⊆ X1.filter (R.Adj p) ∪ X1.filter (B.Adj p) := fun x hx =>
              (hcross p (by rcases mem_insert.mp hp with rfl | h4; exact hwRows; exact hP1sub h4) x (hXunion ▸ mem_union_left _ hx)).elim
                (fun hr => mem_union_left _ (mem_filter.mpr ⟨hx, hr⟩)) (fun hb => mem_union_right _ (mem_filter.mpr ⟨hx, hb⟩))
            have hle := (card_le_card hsub).trans (card_union_le _ _); omega)
          (fun x hx => by
            have hsub : P1.filter (R.Adj x) ⊆ P5.filter (R.Adj x) := fun p hp => mem_filter.mpr ⟨mem_insert_of_mem (mem_filter.mp hp).1, (mem_filter.mp hp).2⟩
            have := card_le_card hsub; have := hX1_R3 x hx; omega)
          (hXunion.symm ▸ hYcov) (hXunion.symm ▸ hG56) Subset.rfl (by simp)
          (fun y1 hy1 y2 hy2 _ => ⟨p0, mem_insert_of_mem hp0, (hfull21 y1 hy1 p0 hp0).symm, (hfull21 y2 hy2 p0 hp0).symm⟩)
  · -- Branch B: `X1.card = 7, X2.card = 7`, so `F0 = ∅` and `X1 = F1, X2 = F2`!
    have hX1_7 : X1.card = 7 := by omega
    have hX2_7 : X2.card = 7 := by omega
    have hF1_eq : F1 = X1 := eq_of_subset_of_card_le subset_union_left (by change F2.card ≤ F1.card at hF_ord; omega)
    exact split_branch_B_77 hP1 hP2 hX1_7 hX2_7 hP12 hw1 hw2 hXdisj hRows_X
      (fun r hr y hy => hcross r (hRows_eq ▸ hr) y (hXunion ▸ hy)) (hXunion.symm ▸ hYcov)
      hfull12 hfull21 hA1X1 hA1c hA1noB hA2X2 hA2c hA2noB
      (fun x hx => card_pos.mpr (mem_filter.mp (show x ∈ F1 from hF1_eq.symm ▸ hx)).2)
      (fun y hy => card_pos.mpr (mem_filter.mp hy).2)

/-- **Split Majority Family Theorem (Section 3).** -/
private lemma host_R9_split {R B G : SimpleGraph V}
    (hRB : Disjoint R B) (hRG : Disjoint R G) (hBG : Disjoint B G)
    {Rows Y A P1 P2 : Finset V} {w : V}
    (hRows : Rows.card = 9) (hY : Y.card = 14) (hdisj : Disjoint Rows Y)
    (hcross : ∀ r ∈ Rows, ∀ y ∈ Y, R.Adj r y ∨ B.Adj r y)
    (hYcov : ∀ u ∈ Y, ∀ v ∈ Y, u ≠ v → R.Adj u v ∨ B.Adj u v ∨ G.Adj u v)
    (hG56 : edgeCountIn G Y ≤ 56)
    (hAsub : A ⊆ Y) (hA7 : 7 ≤ A.card)
    (hP1sub : P1 ⊆ Rows) (hP2sub : P2 ⊆ Rows) (hwRows : w ∈ Rows)
    (hP1 : P1.card = 4) (hP2 : P2.card = 4) (hP12 : Disjoint P1 P2)
    (hw1 : w ∉ P1) (hw2 : w ∉ P2)
    (hsplit : ∀ a ∈ A, Rows.filter (R.Adj a) = insert w P1 ∨ Rows.filter (R.Adj a) = insert w P2)
    (hA1_ge2 : 2 ≤ (A.filter fun a => Rows.filter (R.Adj a) = insert w P1).card)
    (hA2_ge2 : 2 ≤ (A.filter fun a => Rows.filter (R.Adj a) = insert w P2).card) :
    cycleGraph 12 ⊑ R ∨ cycleGraph 12 ⊑ B ∨ cycleGraph 12 ⊑ G := by
  by_cases hR : cycleGraph 12 ⊑ R
  · exact Or.inl hR
  have hRows_eq : insert w (P1 ∪ P2) = Rows :=
    eq_of_subset_of_card_le (insert_subset hwRows (union_subset hP1sub hP2sub))
      (by rw [card_insert_of_notMem (fun h => (mem_union.mp h).elim hw1 hw2), card_union_of_disjoint hP12, hP1, hP2, hRows])
  let A1 := A.filter fun a => Rows.filter (R.Adj a) = insert w P1
  let A2 := A.filter fun a => Rows.filter (R.Adj a) = insert w P2
  have hA1full : ∀ a ∈ A1, ∀ p ∈ P1, R.Adj a p := fun a ha p hp =>
    (mem_filter.mp ((mem_filter.mp ha).2.symm ▸ mem_insert_of_mem hp)).2
  have hA2full : ∀ a ∈ A2, ∀ q ∈ P2, R.Adj a q := fun a ha q hq =>
    (mem_filter.mp ((mem_filter.mp ha).2.symm ▸ mem_insert_of_mem hq)).2
  have hnb : ∀ y ∈ Y, ∀ p1 ∈ P1, ∀ p2 ∈ P2, ¬ (R.Adj y p1 ∧ R.Adj y p2) := fun y hy p1 hp1 p2 hp2 ⟨h1, h2⟩ =>
    split_no_bridge hRows hdisj hAsub hA7 hP1sub hP2sub hwRows hP1 hP2 hP12 hw1 hw2 hsplit hA1_ge2 hA2_ge2 hR hy hp1 hp2 h1 h2
  by_cases hord : (Y.filter fun y => (P2.filter (R.Adj y)).Nonempty).card ≤
      (Y.filter fun y => (P1.filter (R.Adj y)).Nonempty).card
  · exact host_R9_split_ordered hRB hRG hBG hRows_eq hY hdisj hcross hYcov hG56 hP1 hP2 hP12 hw1 hw2
      ((filter_subset _ _).trans hAsub) ((filter_subset _ _).trans hAsub) hA1_ge2 hA2_ge2 hA1full hA2full hnb hord
  · exact host_R9_split_ordered hRB hRG hBG (by rw [union_comm P2 P1]; exact hRows_eq) hY hdisj hcross hYcov hG56
      hP2 hP1 hP12.symm hw2 hw1 ((filter_subset _ _).trans hAsub) ((filter_subset _ _).trans hAsub) hA2_ge2 hA1_ge2
      hA2full hA1full (fun y hy p2 hp2 p1 hp1 ⟨h1, h2⟩ => hnb y hy p1 hp1 p2 hp2 ⟨h2, h1⟩) (by omega)

end SplitMajority

/-! ## Section 7: Ordinary Majority Families and Main Theorem `host_R9` (Paper lines 956-965) -/

section OrdinaryAndTop

variable {V : Type*} [DecidableEq V]

/-- In an ordinary majority family `(A, P, Q = Rows \ P)`, the total number of missing red edges
    across `P × A` is at most `4`. -/
private lemma ordinary_omissions_le_4 {R : SimpleGraph V} {Rows P A : Finset V}
    (hRows : Rows.card = 9) (hPsub : P ⊆ Rows) (hP : P.card = 5)
    (hmaj : ∀ a ∈ A, 5 ≤ (Rows.filter (R.Adj a)).card)
    (hQ1 : ∀ q ∈ Rows \ P, (A.filter (R.Adj q)).card ≤ 1) :
    ((P ×ˢ A).filter fun e => ¬ R.Adj e.1 e.2).card ≤ 4 := by
  let Q := Rows \ P
  have hQc : Q.card = 4 := by have := card_sdiff_add_card_eq_card hPsub; change Q.card + P.card = Rows.card at this; omega
  have hdisjPQ : Disjoint P Q := disjoint_sdiff_self_right
  have hPQ_eq : P ∪ Q = Rows := union_sdiff_of_subset hPsub
  have hper_a : ∀ a ∈ A, (P.filter fun p => ¬ R.Adj p a).card ≤ (Q.filter (R.Adj a)).card := fun a ha => by
    have hsplit : (Rows.filter (R.Adj a)).card = (P.filter (R.Adj a)).card + (Q.filter (R.Adj a)).card := by
      rw [← hPQ_eq, filter_union, card_union_of_disjoint (Finset.disjoint_left.mpr fun r h1 h2 =>
        Finset.disjoint_left.mp hdisjPQ (mem_filter.mp h1).1 (mem_filter.mp h2).1)]
    have hpart := Finset.card_filter_add_card_filter_not (s := P) (p := fun p => R.Adj p a)
    have hsym : (P.filter fun p => R.Adj p a) = P.filter (R.Adj a) := by
      ext p; simp only [mem_filter]; exact ⟨fun ⟨hp, h⟩ => ⟨hp, h.symm⟩, fun ⟨hp, h⟩ => ⟨hp, h.symm⟩⟩
    rw [hsym, hP] at hpart; have := hmaj a ha; omega
  have hprod : ((P ×ˢ A).filter fun e => ¬ R.Adj e.1 e.2).card = ∑ a ∈ A, (P.filter fun p => ¬ R.Adj p a).card := by
    rw [card_filter, Finset.sum_product_right]
    refine sum_congr rfl fun a _ => ?_
    rw [card_filter]
  have hQsum : ∑ a ∈ A, (Q.filter (R.Adj a)).card = ∑ q ∈ Q, (A.filter (R.Adj q)).card := by
    simp_rw [card_filter]; rw [sum_comm]
    refine sum_congr rfl fun q _ => sum_congr rfl fun a _ => ?_
    exact if_congr ⟨fun h => h.symm, fun h => h.symm⟩ rfl rfl
  calc ((P ×ˢ A).filter fun e => ¬ R.Adj e.1 e.2).card
      = ∑ a ∈ A, (P.filter fun p => ¬ R.Adj p a).card := hprod
    _ ≤ ∑ a ∈ A, (Q.filter (R.Adj a)).card := sum_le_sum hper_a
    _ = ∑ q ∈ Q, (A.filter (R.Adj q)).card := hQsum
    _ ≤ ∑ _q ∈ Q, 1 := sum_le_sum hQ1
    _ = 4 := by rw [sum_const, smul_eq_mul, hQc, mul_one]

/-- Helper for Ordinary `h = 7` (Paper line 963): under `¬ C_12 ⊑ B`, there is a 5-row subset `P5 ⊆ P ∪ Q`
    giving a blue 10-path between ANY two distinct labels of `Bset` (`|Bset| = 6`). -/
private lemma ordinary_case_h7_bset_ten_paths {R B : SimpleGraph V}
    {P Q H Bset : Finset V}
    (hP : P.card = 5) (hQ : Q.card = 4) (hH : H.card = 7) (hBset : Bset.card = 6)
    (hPQ : Disjoint P Q) (hHB : Disjoint H Bset) (hRowsY : Disjoint (P ∪ Q) (H ∪ Bset))
    (hcross : ∀ r ∈ P ∪ Q, ∀ y ∈ H ∪ Bset, R.Adj r y ∨ B.Adj r y)
    (hQmiss : ∀ q ∈ Q, (H.filter fun h => ¬ B.Adj q h).card ≤ 1)
    (hBset_R4 : ∀ b ∈ Bset, ((P ∪ Q).filter (R.Adj b)).card ≤ 4)
    (hBset_r1 : ∀ b ∈ Bset, (P.filter (R.Adj b)).card ≤ 1)
    (hnoB : ¬ (cycleGraph 12 ⊑ B)) :
    ∃ P5 : Finset V, P5 ⊆ P ∪ Q ∧ P5.card = 5 ∧
      ∀ u (hu : u ∈ Bset) v (hv : v ∈ Bset), u ≠ v →
        HasBipPath (fun (p : P5) (a : Bset) => B.Adj p.1 a.1) 5 ⟨u, hu⟩ ⟨v, hv⟩ := by
  have hBset_P4 : ∀ b ∈ Bset, 4 ≤ (P.filter (B.Adj b)).card := fun b hb => by
    have hsub : P ⊆ P.filter (R.Adj b) ∪ P.filter (B.Adj b) := fun p hp =>
      (hcross p (mem_union_left _ hp) b (mem_union_right _ hb)).elim
        (fun hr => mem_union_left _ (mem_filter.mpr ⟨hp, hr.symm⟩))
        (fun hb' => mem_union_right _ (mem_filter.mpr ⟨hp, hb'.symm⟩))
    have hle := (card_le_card hsub).trans (card_union_le _ _); have := hBset_r1 b hb; omega
  -- Step 1: No two disjoint blue edges across `Bset × Q`!
  have hBQ_nd : ∀ b1 ∈ Bset, ∀ b2 ∈ Bset, b1 ≠ b2 → ∀ q1 ∈ Q, ∀ q2 ∈ Q, q1 ≠ q2 → ¬ (B.Adj b1 q1 ∧ B.Adj b2 q2) := by
    intro b1 hb1 b2 hb2 hb12 q1 hq1 q2 hq2 hq12 ⟨hB1, hB2⟩
    obtain ⟨b3, hb3E⟩ := card_pos.mp (by rw [card_erase_of_mem (mem_erase.mpr ⟨hb12.symm, hb2⟩), card_erase_of_mem hb1, hBset]; decide : 0 < ((Bset.erase b1).erase b2).card)
    have hb3 : b3 ∈ Bset := erase_subset _ _ (erase_subset _ _ hb3E)
    have hb31 : b3 ≠ b1 := (mem_erase.mp (erase_subset _ _ hb3E)).1
    have hb32 : b3 ≠ b2 := (mem_erase.mp hb3E).1
    have hshare_ge3 : ∀ x ∈ Bset, ∀ y ∈ Bset, 3 ≤ (P.filter (B.Adj x) ∩ P.filter (B.Adj y)).card := fun x hx y hy => by
      have h1 := card_union_add_card_inter (P.filter (B.Adj x)) (P.filter (B.Adj y))
      have hu : (P.filter (B.Adj x) ∪ P.filter (B.Adj y)).card ≤ 5 := (card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))).trans (by omega)
      have := hBset_P4 x hx; have := hBset_P4 y hy; omega
    obtain ⟨p1, hp1I⟩ := card_pos.mp (by have := hshare_ge3 b1 hb1 b3 hb3; omega : 0 < (P.filter (B.Adj b1) ∩ P.filter (B.Adj b3)).card)
    have hp1P : p1 ∈ P := (mem_filter.mp (mem_inter.mp hp1I).1).1
    have hb1p1 : B.Adj b1 p1 := (mem_filter.mp (mem_inter.mp hp1I).1).2
    have hb3p1 : B.Adj b3 p1 := (mem_filter.mp (mem_inter.mp hp1I).2).2
    obtain ⟨p2, hp2E⟩ := card_pos.mp (by
      have h3 := hshare_ge3 b3 hb3 b2 hb2
      have h1 : (P.filter (B.Adj b3) ∩ P.filter (B.Adj b2)).card - 1 ≤ ((P.filter (B.Adj b3) ∩ P.filter (B.Adj b2)).erase p1).card := by
        by_cases hm : p1 ∈ P.filter (B.Adj b3) ∩ P.filter (B.Adj b2); rw [card_erase_of_mem hm]; rw [erase_eq_of_notMem hm]; omega
      omega : 0 < ((P.filter (B.Adj b3) ∩ P.filter (B.Adj b2)).erase p1).card)
    have hp2I := erase_subset _ _ hp2E; have hp21 : p2 ≠ p1 := (mem_erase.mp hp2E).1
    have hp2P : p2 ∈ P := (mem_filter.mp (mem_inter.mp hp2I).1).1
    have hb3p2 : B.Adj b3 p2 := (mem_filter.mp (mem_inter.mp hp2I).1).2
    have hb2p2 : B.Adj b2 p2 := (mem_filter.mp (mem_inter.mp hp2I).2).2
    have hQrem2 : ((Q.erase q1).erase q2).card = 2 := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hq12.symm, hq2⟩), card_erase_of_mem hq1, hQ]
    obtain ⟨q3, q4, hq34, hqEq⟩ := card_eq_two.mp hQrem2
    have hq3E : q3 ∈ (Q.erase q1).erase q2 := hqEq.symm ▸ mem_insert_self _ _
    have hq4E : q4 ∈ (Q.erase q1).erase q2 := hqEq.symm ▸ mem_insert_of_mem (mem_singleton_self _)
    have hq3 : q3 ∈ Q := erase_subset _ _ (erase_subset _ _ hq3E)
    have hq4 : q4 ∈ Q := erase_subset _ _ (erase_subset _ _ hq4E)
    have hpickH : ∀ (S : Finset V) (_hSH : S ⊆ H) (hS3 : 3 ≤ S.card) (r1 r2 : V), r1 ∈ Q → r2 ∈ Q →
        ∃ h ∈ S, B.Adj r1 h ∧ B.Adj r2 h := fun S hSH hS3 r1 r2 hr1 hr2 => by
      have hsub : S \ (H.filter (fun h => ¬ B.Adj r1 h) ∪ H.filter (fun h => ¬ B.Adj r2 h)) ⊆ S.filter fun h => B.Adj r1 h ∧ B.Adj r2 h := fun h hh => by
        have hhS := (mem_sdiff.mp hh).1; have hnm := (mem_sdiff.mp hh).2
        refine mem_filter.mpr ⟨hhS, ?_, ?_⟩
        · by_contra h1; exact hnm (mem_union_left _ (mem_filter.mpr ⟨hSH hhS, h1⟩))
        · by_contra h2; exact hnm (mem_union_right _ (mem_filter.mpr ⟨hSH hhS, h2⟩))
      have hbad2 : (H.filter (fun h => ¬ B.Adj r1 h) ∪ H.filter (fun h => ¬ B.Adj r2 h)).card ≤ 2 :=
        (card_union_le _ _).trans (by have := hQmiss r1 hr1; have := hQmiss r2 hr2; omega)
      have hpos : 0 < (S.filter fun h => B.Adj r1 h ∧ B.Adj r2 h).card := by
        have h1 : S.card - (H.filter (fun h => ¬ B.Adj r1 h) ∪ H.filter (fun h => ¬ B.Adj r2 h)).card ≤
            (S \ (H.filter (fun h => ¬ B.Adj r1 h) ∪ H.filter (fun h => ¬ B.Adj r2 h))).card := le_card_sdiff _ _
        have h2 := card_le_card hsub; omega
      obtain ⟨h, hhF⟩ := card_pos.mp hpos; exact ⟨h, (mem_filter.mp hhF).1, (mem_filter.mp hhF).2⟩
    obtain ⟨h1, hh1, hq1h1, hq3h1⟩ := hpickH H Subset.rfl (by omega) q1 q3 hq1 hq3
    obtain ⟨h2, hh2E, hq3h2, hq4h2⟩ := hpickH (H.erase h1) (erase_subset _ _) (by rw [card_erase_of_mem hh1, hH]; decide) q3 q4 hq3 hq4
    have hh2 : h2 ∈ H := erase_subset _ _ hh2E; have hh21 : h2 ≠ h1 := (mem_erase.mp hh2E).1
    obtain ⟨h3, hh3E, hq4h3, hq2h3⟩ := hpickH ((H.erase h1).erase h2) ((erase_subset _ _).trans (erase_subset _ _))
      (by rw [card_erase_of_mem hh2E, card_erase_of_mem hh1, hH]; decide) q4 q2 hq4 hq2
    have hh3 : h3 ∈ H := erase_subset _ _ (erase_subset _ _ hh3E)
    have hne_PQ : ∀ p ∈ P, ∀ q ∈ Q, p ≠ q := fun p hp q hq h => Finset.disjoint_left.mp hPQ hp (h ▸ hq)
    have hne_HB : ∀ h ∈ H, ∀ b ∈ Bset, h ≠ b := fun h hh b hb e => Finset.disjoint_left.mp hHB hh (e ▸ hb)
    have hne_PH : ∀ p ∈ P, ∀ h ∈ H, p ≠ h := fun p hp h hh e => Finset.disjoint_left.mp hRowsY (mem_union_left _ hp) (e ▸ mem_union_left _ hh)
    have hne_PB : ∀ p ∈ P, ∀ b ∈ Bset, p ≠ b := fun p hp b hb e => Finset.disjoint_left.mp hRowsY (mem_union_left _ hp) (e ▸ mem_union_right _ hb)
    have hne_QH : ∀ q ∈ Q, ∀ h ∈ H, q ≠ h := fun q hq h hh e => Finset.disjoint_left.mp hRowsY (mem_union_right _ hq) (e ▸ mem_union_left _ hh)
    have hne_QB : ∀ q ∈ Q, ∀ b ∈ Bset, q ≠ b := fun q hq b hb e => Finset.disjoint_left.mp hRowsY (mem_union_right _ hq) (e ▸ mem_union_right _ hb)
    let L : List V := [b1, p1, b3, p2, b2, q2, h3, q4, h2, q3, h1, q1]
    have hnd : L.Nodup := by
      simp only [L, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
      refine ⟨⟨(hne_PB p1 hp1P b1 hb1).symm, hb31.symm, (hne_PB p2 hp2P b1 hb1).symm, hb12, (hne_QB q2 hq2 b1 hb1).symm,
               (hne_HB h3 hh3 b1 hb1).symm, (hne_QB q4 hq4 b1 hb1).symm, (hne_HB h2 hh2 b1 hb1).symm, (hne_QB q3 hq3 b1 hb1).symm,
               (hne_HB h1 hh1 b1 hb1).symm, (hne_QB q1 hq1 b1 hb1).symm⟩,
              ⟨hne_PB p1 hp1P b3 hb3, hp21.symm, hne_PB p1 hp1P b2 hb2, hne_PQ p1 hp1P q2 hq2, hne_PH p1 hp1P h3 hh3,
               hne_PQ p1 hp1P q4 hq4, hne_PH p1 hp1P h2 hh2, hne_PQ p1 hp1P q3 hq3, hne_PH p1 hp1P h1 hh1, hne_PQ p1 hp1P q1 hq1⟩,
              ⟨(hne_PB p2 hp2P b3 hb3).symm, hb32, (hne_QB q2 hq2 b3 hb3).symm, (hne_HB h3 hh3 b3 hb3).symm, (hne_QB q4 hq4 b3 hb3).symm,
               (hne_HB h2 hh2 b3 hb3).symm, (hne_QB q3 hq3 b3 hb3).symm, (hne_HB h1 hh1 b3 hb3).symm, (hne_QB q1 hq1 b3 hb3).symm⟩,
              ⟨hne_PB p2 hp2P b2 hb2, hne_PQ p2 hp2P q2 hq2, hne_PH p2 hp2P h3 hh3, hne_PQ p2 hp2P q4 hq4, hne_PH p2 hp2P h2 hh2,
               hne_PQ p2 hp2P q3 hq3, hne_PH p2 hp2P h1 hh1, hne_PQ p2 hp2P q1 hq1⟩,
              ⟨(hne_QB q2 hq2 b2 hb2).symm, (hne_HB h3 hh3 b2 hb2).symm, (hne_QB q4 hq4 b2 hb2).symm, (hne_HB h2 hh2 b2 hb2).symm,
               (hne_QB q3 hq3 b2 hb2).symm, (hne_HB h1 hh1 b2 hb2).symm, (hne_QB q1 hq1 b2 hb2).symm⟩,
              ⟨hne_QH q2 hq2 h3 hh3, (mem_erase.mp hq4E).1.symm, hne_QH q2 hq2 h2 hh2, (mem_erase.mp hq3E).1.symm,
               hne_QH q2 hq2 h1 hh1, hq12.symm⟩,
              ⟨(hne_QH q4 hq4 h3 hh3).symm, (mem_erase.mp hh3E).1, (hne_QH q3 hq3 h3 hh3).symm, (mem_erase.mp (erase_subset _ _ hh3E)).1,
               (hne_QH q1 hq1 h3 hh3).symm⟩,
              ⟨hne_QH q4 hq4 h2 hh2, hq34.symm, hne_QH q4 hq4 h1 hh1, (mem_erase.mp (erase_subset _ _ hq4E)).1⟩,
              ⟨(hne_QH q3 hq3 h2 hh2).symm, hh21, (hne_QH q1 hq1 h2 hh2).symm⟩,
              ⟨hne_QH q3 hq3 h1 hh1, (mem_erase.mp (erase_subset _ _ hq3E)).1⟩,
              (hne_QH q1 hq1 h1 hh1).symm⟩
    have hch : L.IsChain B.Adj := by
      simp only [L, List.isChain_cons_cons, List.isChain_singleton, and_true]
      exact ⟨hb1p1, hb3p1.symm, hb3p2, hb2p2.symm, hB2, hq2h3, hq4h3.symm, hq4h2, hq3h2.symm, hq3h1, hq1h1.symm⟩
    exact hnoB (cycle12_of_list L rfl hnd hch hB1.symm)
  -- Helper: if `P5 ⊆ P ∪ Q` (`|P5| = 5`) misses `<= 1` blue edge to `Bset` (all within one vertex `bStar ∈ Bset`), `P5` works!
  have htp_of_miss1 : ∀ (P5 : Finset V), P5 ⊆ P ∪ Q → P5.card = 5 →
      ∀ bStar ∈ Bset, (∀ b ∈ Bset.erase bStar, ∀ p ∈ P5, B.Adj b p) → (P5.filter fun p => ¬ B.Adj bStar p).card ≤ 1 →
      ∃ P5' : Finset V, P5' ⊆ P ∪ Q ∧ P5'.card = 5 ∧
        ∀ u (hu : u ∈ Bset) v (hv : v ∈ Bset), u ≠ v → HasBipPath (fun (p : P5') (a : Bset) => B.Adj p.1 a.1) 5 ⟨u, hu⟩ ⟨v, hv⟩ := by
    intro P5 hP5s hP5c bStar hbStar hfull_other hmiss1
    refine ⟨P5, hP5s, hP5c, fun u hu v hv huv => ?_⟩
    have hex_p0 : ∃ p0 ∈ P5, ∀ p ∈ P5.erase p0, B.Adj bStar p := by
      by_cases hem : (P5.filter fun p => ¬ B.Adj bStar p).Nonempty
      · obtain ⟨p0, hp0F⟩ := hem
        refine ⟨p0, (mem_filter.mp hp0F).1, fun p hp => ?_⟩
        by_contra hnot
        have hsub2 : ({p0, p} : Finset V) ⊆ P5.filter fun r => ¬ B.Adj bStar r :=
          insert_subset hp0F (singleton_subset_iff.mpr (mem_filter.mpr ⟨erase_subset _ _ hp, hnot⟩))
        have hle := card_le_card hsub2; rw [card_pair (mem_erase.mp hp).1.symm] at hle; omega
      · rw [not_nonempty_iff_eq_empty, filter_eq_empty_iff] at hem
        obtain ⟨p0, hp0⟩ := card_pos.mp (by omega : 0 < P5.card)
        exact ⟨p0, hp0, fun p hp => not_not.mp (hem (erase_subset _ _ hp))⟩
    obtain ⟨p0, hp0, hp0_other⟩ := hex_p0
    refine split_4full_ten_path hP5c hp0 (by omega) (fun p hp b hb => ?_) ?_ hu hv huv
    · by_cases hbb : b = bStar
      · rw [hbb]; exact (hp0_other p hp).symm
      · exact (hfull_other b (mem_erase.mpr ⟨hbb, hb⟩) p (erase_subset _ _ hp)).symm
    · have hsub : Bset.erase bStar ⊆ Bset.filter (B.Adj p0) := fun b hb =>
        mem_filter.mpr ⟨erase_subset _ _ hb, (hfull_other b hb p0 hp0).symm⟩
      have hle := card_le_card hsub; rw [card_erase_of_mem hbStar, hBset] at hle; omega
  -- Helper for Case 1: if `∀ b ∈ Bset.erase bStar, ∀ q ∈ Q, ¬ B.Adj b q`, then `P` works via `htp_of_miss1`!
  have hcase_bStar : ∀ bStar ∈ Bset, (∀ b ∈ Bset.erase bStar, ∀ q ∈ Q, ¬ B.Adj b q) →
      ∃ P5 : Finset V, P5 ⊆ P ∪ Q ∧ P5.card = 5 ∧
        ∀ u (hu : u ∈ Bset) v (hv : v ∈ Bset), u ≠ v → HasBipPath (fun (p : P5) (a : Bset) => B.Adj p.1 a.1) 5 ⟨u, hu⟩ ⟨v, hv⟩ := by
    intro bStar hbStar hnoBQ
    refine htp_of_miss1 P subset_union_left hP bStar hbStar (fun b hb p hp => ?_) ?_
    · have hbB : b ∈ Bset := erase_subset _ _ hb
      have hRQ4 : (Q.filter (R.Adj b)).card = 4 := by
        rw [filter_true_of_mem fun q hq => ((hcross q (mem_union_right _ hq) b (mem_union_right _ hbB)).resolve_right fun hB => hnoBQ b hb q hq hB.symm).symm, hQ]
      have hsplit : ((P ∪ Q).filter (R.Adj b)).card = (P.filter (R.Adj b)).card + (Q.filter (R.Adj b)).card := by
        rw [filter_union, card_union_of_disjoint (Finset.disjoint_left.mpr fun r h1 h2 =>
          Finset.disjoint_left.mp hPQ (mem_filter.mp h1).1 (mem_filter.mp h2).1)]
      have hRP0 : (P.filter (R.Adj b)).card = 0 := by have := hBset_R4 b hbB; omega
      exact ((hcross p (mem_union_left _ hp) b (mem_union_right _ hbB)).resolve_left fun hR => by
        have hm : p ∈ P.filter (R.Adj b) := mem_filter.mpr ⟨hp, hR.symm⟩
        rw [card_eq_zero.mp hRP0] at hm; exact notMem_empty _ hm).symm
    · have hsub : P.filter (fun p => ¬ B.Adj bStar p) ⊆ P.filter (R.Adj bStar) := fun p hp =>
        mem_filter.mpr ⟨(mem_filter.mp hp).1, ((hcross p (mem_union_left _ (mem_filter.mp hp).1) bStar (mem_union_right _ hbStar)).resolve_right
          fun hB => (mem_filter.mp hp).2 hB.symm).symm⟩
      exact (card_le_card hsub).trans (hBset_r1 bStar hbStar)
  obtain ⟨b_any, hb_any⟩ := card_pos.mp (by omega : 0 < Bset.card)
  rcases bip_no_two_disj_is_star hBQ_nd with hem | ⟨b0, hb0, hstB⟩ | ⟨q0, hq0, hstQ⟩
  · exact hcase_bStar b_any hb_any fun b hb q hq => hem b (erase_subset _ _ hb) q hq
  · exact hcase_bStar b0 hb0 fun b hb q hq => hstB b (erase_subset _ _ hb) (mem_erase.mp hb).1 q hq
  · -- Centered at `q0 ∈ Q`: every `b ∈ Bset` misses `<= 1` of `P6 := insert q0 P` in `B`!
    let P6 := insert q0 P
    have hq0P : q0 ∉ P := Finset.disjoint_right.mp hPQ hq0
    have hP6c : P6.card = 6 := by rw [card_insert_of_notMem hq0P, hP]
    have hP6sub : P6 ⊆ P ∪ Q := insert_subset (mem_union_right _ hq0) subset_union_left
    have hP6_miss1 : ∀ b ∈ Bset, (P6.filter fun p => ¬ B.Adj b p).card ≤ 1 := fun b hb => by
      have hdisj6 : Disjoint P6 (Q.erase q0) := disjoint_insert_left.mpr ⟨notMem_erase _ _, Disjoint.mono_right (erase_subset _ _) hPQ⟩
      have hunion6 : P6 ∪ Q.erase q0 = P ∪ Q := by
        ext r; simp only [P6, mem_union, mem_insert, mem_erase]
        constructor
        · rintro ((rfl | h) | ⟨_, h⟩); exact Or.inr hq0; exact Or.inl h; exact Or.inr h
        · rintro (h | h); exact Or.inl (Or.inr h)
          by_cases e : r = q0; exact Or.inl (Or.inl e); exact Or.inr ⟨e, h⟩
      have hQrem3 : ((Q.erase q0).filter (R.Adj b)).card = 3 := by
        rw [filter_true_of_mem fun q hq => ((hcross q (mem_union_right _ (erase_subset _ _ hq)) b (mem_union_right _ hb)).resolve_right
          fun hB => hstQ q (erase_subset _ _ hq) (mem_erase.mp hq).1 b hb hB.symm).symm, card_erase_of_mem hq0, hQ]
      have hsplit : ((P ∪ Q).filter (R.Adj b)).card = (P6.filter (R.Adj b)).card + ((Q.erase q0).filter (R.Adj b)).card := by
        rw [← hunion6, filter_union, card_union_of_disjoint (Finset.disjoint_left.mpr fun r h1 h2 =>
          Finset.disjoint_left.mp hdisj6 (mem_filter.mp h1).1 (mem_filter.mp h2).1)]
      have hsub : P6.filter (fun p => ¬ B.Adj b p) ⊆ P6.filter (R.Adj b) := fun p hp =>
        mem_filter.mpr ⟨(mem_filter.mp hp).1, ((hcross p (hP6sub (mem_filter.mp hp).1) b (mem_union_right _ hb)).resolve_right
          fun hB => (mem_filter.mp hp).2 hB.symm).symm⟩
      have := hBset_R4 b hb; have := card_le_card hsub; omega
    by_cases hall2 : ∀ p ∈ P6, 2 ≤ (Bset.filter (B.Adj p)).card
    · exfalso
      have hno6 : ¬ HasBipCycle (fun (p : P6) (b : Bset) => B.Adj p.1 b.1) 6 := fun h =>
        hnoB (bip_cycle_to_cycleGraph (by decide) (Disjoint.mono hP6sub subset_union_right hRowsY) h)
      have hcardP6 : Fintype.card P6 = 6 := by rw [Fintype.card_coe, hP6c]
      have hcardB : Fintype.card Bset = 6 := by rw [Fintype.card_coe, hBset]
      obtain ⟨K, hsub, hnoK, hcl⟩ := exists_maximal_bip_no_cycle (by decide) hcardP6 hcardB
        (fun (p : P6) (b : Bset) => B.Adj p.1 b.1) hno6
      exact hnoK (bip_ham_complete (by decide) hcardP6 hcardB fun p b => by
        by_contra hnot
        have hp2 : 2 ≤ (univ.filter (K p)).card := by
          have hle : (Bset.filter (B.Adj p.1)).card ≤ (univ.filter (K p)).card :=
            card_le_card_of_injOn (fun x => if hx : x ∈ Bset then ⟨x, hx⟩ else b)
              (fun x hx => by dsimp only; rw [dite_eq_left (mem_filter.mp hx).1]; exact mem_filter.mpr ⟨mem_univ _, hsub p _ (mem_filter.mp hx).2⟩)
              (fun x1 hx1 x2 hx2 hEq => by dsimp only at hEq; rw [dite_eq_left (mem_filter.mp hx1).1, dite_eq_left (mem_filter.mp hx2).1] at hEq; exact congrArg Subtype.val hEq)
          have := hall2 p.1 p.2; omega
        have hb5 : 5 ≤ (univ.filter fun p' : P6 => K p' b).card := by
          have hm1 : (univ.filter fun p' : P6 => ¬ K p' b).card ≤ 1 :=
            (card_le_card_of_injOn (s := univ.filter fun p' : P6 => ¬ K p' b) Subtype.val
              (fun p' hp' => mem_filter.mpr ⟨p'.2, fun hB => (mem_filter.mp hp').2 (hsub p' b hB.symm)⟩)
              (fun _ _ _ _ h => Subtype.ext h)).trans (hP6_miss1 b.1 b.2)
          have hpart := Finset.card_filter_add_card_filter_not (s := (univ : Finset P6)) (p := fun p' => K p' b)
          rw [card_univ, hcardP6] at hpart; omega
        have := hcl p b hnot; omega)
    · push Not at hall2
      obtain ⟨p0, hp0P6, hp0_lt2⟩ := hall2
      let P5 := P6.erase p0
      have hP5c : P5.card = 5 := by rw [card_erase_of_mem hp0P6, hP6c]
      have hP5sub : P5 ⊆ P ∪ Q := (erase_subset _ _).trans hP6sub
      have hex_bStar : ∃ bStar ∈ Bset, ∀ b ∈ Bset.erase bStar, ¬ B.Adj p0 b := by
        by_cases hem : (Bset.filter (B.Adj p0)).Nonempty
        · obtain ⟨bStar, hbStarF⟩ := hem
          refine ⟨bStar, (mem_filter.mp hbStarF).1, fun b hb hBb => ?_⟩
          have hsub2 : ({bStar, b} : Finset V) ⊆ Bset.filter (B.Adj p0) :=
            insert_subset hbStarF (singleton_subset_iff.mpr (mem_filter.mpr ⟨erase_subset _ _ hb, hBb⟩))
          have hle := card_le_card hsub2; rw [card_pair (mem_erase.mp hb).1.symm] at hle; omega
        · rw [not_nonempty_iff_eq_empty, filter_eq_empty_iff] at hem
          exact ⟨b_any, hb_any, fun b hb => hem (erase_subset _ _ hb)⟩
      obtain ⟨bStar, hbStar, hno_p0⟩ := hex_bStar
      refine htp_of_miss1 P5 hP5sub hP5c bStar hbStar (fun b hb p hp => ?_) ?_
      · by_contra hnot
        have hsub2 : ({p0, p} : Finset V) ⊆ P6.filter fun r => ¬ B.Adj b r :=
          insert_subset (mem_filter.mpr ⟨hp0P6, fun hB => hno_p0 b hb hB.symm⟩)
            (singleton_subset_iff.mpr (mem_filter.mpr ⟨erase_subset _ _ hp, hnot⟩))
        have hle := card_le_card hsub2; rw [card_pair (mem_erase.mp hp).1.symm] at hle
        have := hP6_miss1 b (erase_subset _ _ hb); omega
      · exact (card_le_card fun p hp => mem_filter.mpr ⟨erase_subset _ _ (mem_filter.mp hp).1, (mem_filter.mp hp).2⟩).trans (hP6_miss1 bStar hbStar)

/-- **Ordinary Majority Family Theorem (`|A| >= 8`, Paper lines 960-965).** -/
private lemma host_R9_ordinary {R B G : SimpleGraph V}
    (hRB : Disjoint R B) (hRG : Disjoint R G) (hBG : Disjoint B G)
    {Rows Y A P : Finset V}
    (hRows : Rows.card = 9) (hY : Y.card = 14) (hdisj : Disjoint Rows Y)
    (hcross : ∀ r ∈ Rows, ∀ y ∈ Y, R.Adj r y ∨ B.Adj r y)
    (hYcov : ∀ u ∈ Y, ∀ v ∈ Y, u ≠ v → R.Adj u v ∨ B.Adj u v ∨ G.Adj u v)
    (hG56 : edgeCountIn G Y ≤ 56)
    (hAsub : A ⊆ Y) (hA8 : 8 ≤ A.card)
    (hmaj : ∀ a ∈ A, 5 ≤ (Rows.filter (R.Adj a)).card)
    (hA_max : ∀ y ∈ Y \ A, (Rows.filter (R.Adj y)).card ≤ 4)
    (hPsub : P ⊆ Rows) (hP : P.card = 5)
    (hQ1 : ∀ q ∈ Rows \ P, (A.filter (R.Adj q)).card ≤ 1) :
    cycleGraph 12 ⊑ R ∨ cycleGraph 12 ⊑ B ∨ cycleGraph 12 ⊑ G := by
  by_cases hR : cycleGraph 12 ⊑ R
  · exact Or.inl hR
  let Q := Rows \ P
  have hQc : Q.card = 4 := by have := card_sdiff_add_card_eq_card hPsub; change Q.card + P.card = Rows.card at this; omega
  have hPQ : Disjoint P Q := disjoint_sdiff_self_right
  have hPQ_eq : P ∪ Q = Rows := union_sdiff_of_subset hPsub
  have hom4 := ordinary_omissions_le_4 hRows hPsub hP hmaj hQ1
  let Y_r2 := Y.filter fun y => 2 ≤ (P.filter (R.Adj y)).card
  let H := Y.filter fun y => 2 ≤ (P.filter (R.Adj y)).card ∧ 2 ≤ (Q.filter (B.Adj y)).card
  have hH_Yr2 : H ⊆ Y_r2 := fun y hy => mem_filter.mpr ⟨(mem_filter.mp hy).1, (mem_filter.mp hy).2.1⟩
  have hH_Y : H ⊆ Y := filter_subset _ _
  -- Every `q ∈ Q` has `<= 1` red neighbour in `Y_r2` (by `ordinary_outside_vertex_c12`)!
  have hYr2_Q1 : ∀ q ∈ Q, (Y_r2.filter (R.Adj q)).card ≤ 1 := fun q hq => by
    by_contra hgt1
    obtain ⟨S2, hS2s, hS2c⟩ := exists_subset_card_eq (by omega : 2 ≤ (Y_r2.filter (R.Adj q)).card)
    obtain ⟨u, v, huv, hEq⟩ := card_eq_two.mp hS2c
    have huF := mem_filter.mp (hS2s (hEq.symm ▸ mem_insert_self _ _))
    have hvF := mem_filter.mp (hS2s (hEq.symm ▸ mem_insert_of_mem (mem_singleton_self _)))
    have hu2 := (mem_filter.mp huF.1).2; have hv2 := (mem_filter.mp hvF.1).2
    obtain ⟨p1, hp1F⟩ := card_pos.mp (by omega : 0 < (P.filter (R.Adj u)).card)
    obtain ⟨p2, hp2E⟩ := card_pos.mp (by
      have h1 : (P.filter (R.Adj v)).card - 1 ≤ ((P.filter (R.Adj v)).erase p1).card := by
        by_cases hm : p1 ∈ P.filter (R.Adj v); rw [card_erase_of_mem hm]; rw [erase_eq_of_notMem hm]; omega
      omega : 0 < ((P.filter (R.Adj v)).erase p1).card)
    have hdisj_ins : Disjoint P (insert u (insert v A)) :=
      Disjoint.mono hPsub (insert_subset (mem_filter.mp huF.1).1 (insert_subset (mem_filter.mp hvF.1).1 hAsub)) hdisj
    exact hR (ordinary_outside_vertex_c12 hP (by omega) hdisj_ins (Finset.disjoint_right.mp hPQ hq)
      (fun hm => Finset.disjoint_left.mp hdisj (sdiff_subset hq)
        ((insert_subset (mem_filter.mp huF.1).1 (insert_subset (mem_filter.mp hvF.1).1 hAsub)) hm))
      hom4 huv (mem_filter.mp hp1F).1 (mem_filter.mp (erase_subset _ _ hp2E)).1 (mem_erase.mp hp2E).1.symm
      (mem_filter.mp hp1F).2.symm (mem_filter.mp (erase_subset _ _ hp2E)).2.symm huF.2 hvF.2)
  have hQ_r_b : ∀ y ∈ Y, (Q.filter (R.Adj y)).card + (Q.filter (B.Adj y)).card = 4 := fun y hy => by
    have hdisjRB : Disjoint (Q.filter (R.Adj y)) (Q.filter (B.Adj y)) := Finset.disjoint_left.mpr fun q h1 h2 =>
      SimpleGraph.disjoint_left.mp hRB y q (mem_filter.mp h1).2 (mem_filter.mp h2).2
    have hunion : Q.filter (R.Adj y) ∪ Q.filter (B.Adj y) = Q := by
      ext q; simp only [mem_union, mem_filter]
      exact ⟨fun h => h.elim And.left And.left, fun hq => (hcross q (sdiff_subset hq) y hy).imp (fun h => ⟨hq, h.symm⟩) (fun h => ⟨hq, h.symm⟩)⟩
    rw [← card_union_of_disjoint hdisjRB, hunion, hQc]
  -- `(Y_r2 \ H).card <= 1`!
  have hYr2_H_le1 : (Y_r2 \ H).card ≤ 1 := by
    have h3 : 3 * (Y_r2 \ H).card ≤ ∑ y ∈ Y_r2 \ H, (Q.filter (R.Adj y)).card := by
      calc 3 * (Y_r2 \ H).card = ∑ _y ∈ Y_r2 \ H, 3 := by rw [sum_const, smul_eq_mul]; omega
        _ ≤ ∑ y ∈ Y_r2 \ H, (Q.filter (R.Adj y)).card := sum_le_sum fun y hy => by
          have hy2 := mem_filter.mp (mem_sdiff.mp hy).1; have hnotH := (mem_sdiff.mp hy).2
          have hb1 : (Q.filter (B.Adj y)).card ≤ 1 := by
            by_contra hgt; exact hnotH (mem_filter.mpr ⟨hy2.1, hy2.2, by omega⟩)
          have := hQ_r_b y hy2.1; omega
    have hle4 : ∑ y ∈ Y_r2 \ H, (Q.filter (R.Adj y)).card ≤ 4 := by
      calc ∑ y ∈ Y_r2 \ H, (Q.filter (R.Adj y)).card ≤ ∑ y ∈ Y_r2, (Q.filter (R.Adj y)).card := sum_le_sum_of_subset sdiff_subset
        _ = ∑ q ∈ Q, (Y_r2.filter (R.Adj q)).card := by
          simp_rw [card_filter]; rw [sum_comm]
          exact sum_congr rfl fun q _ => sum_congr rfl fun y _ => if_congr ⟨fun h => h.symm, fun h => h.symm⟩ rfl rfl
        _ ≤ ∑ _q ∈ Q, 1 := sum_le_sum hYr2_Q1
        _ = 4 := by rw [sum_const, smul_eq_mul, hQc, mul_one]
    omega
  -- `(A \ H).card <= 1`!
  have hA_H_le1 : (A \ H).card ≤ 1 := by
    have h3 : 3 * (A \ H).card ≤ ∑ a ∈ A \ H, (Q.filter (R.Adj a)).card := by
      calc 3 * (A \ H).card = ∑ _a ∈ A \ H, 3 := by rw [sum_const, smul_eq_mul]; omega
        _ ≤ ∑ a ∈ A \ H, (Q.filter (R.Adj a)).card := sum_le_sum fun a ha => by
          have haA := (mem_sdiff.mp ha).1; have hnotH := (mem_sdiff.mp ha).2
          have hsplit : (Rows.filter (R.Adj a)).card = (P.filter (R.Adj a)).card + (Q.filter (R.Adj a)).card := by
            rw [← hPQ_eq, filter_union, card_union_of_disjoint (Finset.disjoint_left.mpr fun r h1 h2 =>
              Finset.disjoint_left.mp hPQ (mem_filter.mp h1).1 (mem_filter.mp h2).1)]
          have hmajA := hmaj a haA; have hrb := hQ_r_b a (hAsub haA)
          by_cases hr2 : 2 ≤ (P.filter (R.Adj a)).card
          · have hb1 : (Q.filter (B.Adj a)).card ≤ 1 := by
              by_contra hgt; exact hnotH (mem_filter.mpr ⟨hAsub haA, hr2, by omega⟩)
            omega
          · have hQ4 : (Q.filter (R.Adj a)).card ≤ 4 := (card_le_card (filter_subset _ _)).trans (by omega)
            omega
    have hle4 : ∑ a ∈ A \ H, (Q.filter (R.Adj a)).card ≤ 4 := by
      calc ∑ a ∈ A \ H, (Q.filter (R.Adj a)).card ≤ ∑ a ∈ A, (Q.filter (R.Adj a)).card := sum_le_sum_of_subset sdiff_subset
        _ = ∑ q ∈ Q, (A.filter (R.Adj q)).card := by
          simp_rw [card_filter]; rw [sum_comm]
          exact sum_congr rfl fun q _ => sum_congr rfl fun a _ => if_congr ⟨fun h => h.symm, fun h => h.symm⟩ rfl rfl
        _ ≤ ∑ _q ∈ Q, 1 := sum_le_sum hQ1
        _ = 4 := by rw [sum_const, smul_eq_mul, hQc, mul_one]
    omega
  have hAH_ge7 : 7 ≤ (A ∩ H).card := by
    have h1 := card_sdiff_add_card_inter A H; omega
  have hH_ge7 : 7 ≤ H.card := hAH_ge7.trans (card_le_card inter_subset_right)
  have hQmiss : ∀ q ∈ Q, (H.filter fun h => ¬ B.Adj q h).card ≤ 1 := fun q hq => by
    have hsub : H.filter (fun h => ¬ B.Adj q h) ⊆ Y_r2.filter (R.Adj q) := fun h hh =>
      mem_filter.mpr ⟨hH_Yr2 (mem_filter.mp hh).1,
        (hcross q (sdiff_subset hq) h (hH_Y (mem_filter.mp hh).1)).resolve_right (mem_filter.mp hh).2⟩
    exact (card_le_card hsub).trans (hYr2_Q1 q hq)
  have hPdegR : ∀ p ∈ P, 3 ≤ (H.filter (R.Adj p)).card := fun p hp => by
    have hm4 : ((A ∩ H).filter fun h => ¬ R.Adj p h).card ≤ 4 := by
      have hle : ((A ∩ H).filter fun h => ¬ R.Adj p h).card ≤ ((P ×ˢ A).filter fun e => ¬ R.Adj e.1 e.2).card :=
        card_le_card_of_injOn (fun h => (p, h))
          (fun h hh => mem_filter.mpr ⟨mem_product.mpr ⟨hp, (mem_inter.mp (mem_filter.mp hh).1).1⟩, (mem_filter.mp hh).2⟩)
          (fun _ _ _ _ hEq => (Prod.mk.inj hEq).2)
      omega
    have hpart := Finset.card_filter_add_card_filter_not (s := A ∩ H) (p := R.Adj p)
    have hsub : (A ∩ H).filter (R.Adj p) ⊆ H.filter (R.Adj p) := fun h hh =>
      mem_filter.mpr ⟨(mem_inter.mp (mem_filter.mp hh).1).2, (mem_filter.mp hh).2⟩
    have := card_le_card hsub; omega
  have hHdegQ : ∀ h ∈ H, 2 ≤ (Q.filter (B.Adj h)).card := fun h hh => (mem_filter.mp hh).2.2
  have hHdegP : ∀ h ∈ H, 2 ≤ (P.filter (R.Adj h)).card := fun h hh => (mem_filter.mp hh).2.1
  by_cases hH8 : 8 ≤ H.card
  · -- `8 <= H.card` -> direct call to `counting_h_ge_8`!
    let Z := Y \ H
    let Y_sub := Z.filter fun y => (P.filter (R.Adj y)).card ≤ 1
    have hHZ_disj : Disjoint H Z := disjoint_sdiff_self_right
    have hHZ_eq : H ∪ Z = Y := union_sdiff_of_subset hH_Y
    have hHZ_card : H.card + Z.card = 14 := by rw [← card_union_of_disjoint hHZ_disj, hHZ_eq, hY]
    have hYexc : (Z \ Y_sub).card ≤ 1 := by
      have hsub : Z \ Y_sub ⊆ Y_r2 \ H := fun y hy => by
        have hyZ := (mem_sdiff.mp hy).1; have hny := (mem_sdiff.mp hy).2
        have hyY := (mem_sdiff.mp hyZ).1; have hnotH := (mem_sdiff.mp hyZ).2
        have hr2 : 2 ≤ (P.filter (R.Adj y)).card := by
          by_contra hlt; exact hny (mem_filter.mpr ⟨hyZ, by omega⟩)
        exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨hyY, hr2⟩, hnotH⟩
      exact (card_le_card hsub).trans hYr2_H_le1
    have hshare : ∀ y1 ∈ Y_sub, ∀ y2 ∈ Y_sub, y1 ≠ y2 → ∃ p ∈ P, B.Adj p y1 ∧ B.Adj p y2 := fun y1 hy1 y2 hy2 _ => by
      have hP4 : ∀ y ∈ Y_sub, 4 ≤ (P.filter (B.Adj y)).card := fun y hy => by
        have hyY : y ∈ Y := sdiff_subset (mem_filter.mp hy).1; have hr1 := (mem_filter.mp hy).2
        have hsub : P ⊆ P.filter (R.Adj y) ∪ P.filter (B.Adj y) := fun p hp =>
          (hcross p (hPsub hp) y hyY).elim (fun hr => mem_union_left _ (mem_filter.mpr ⟨hp, hr.symm⟩))
            (fun hb => mem_union_right _ (mem_filter.mpr ⟨hp, hb.symm⟩))
        have hle := (card_le_card hsub).trans (card_union_le _ _); omega
      have h1 := card_union_add_card_inter (P.filter (B.Adj y1)) (P.filter (B.Adj y2))
      have hu : (P.filter (B.Adj y1) ∪ P.filter (B.Adj y2)).card ≤ 5 :=
        (card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))).trans (by omega)
      have hpos : 0 < (P.filter (B.Adj y1) ∩ P.filter (B.Adj y2)).card := by have := hP4 y1 hy1; have := hP4 y2 hy2; omega
      obtain ⟨p, hpI⟩ := card_pos.mp hpos
      exact ⟨p, (mem_filter.mp (mem_inter.mp hpI).1).1, (mem_filter.mp (mem_inter.mp hpI).1).2.symm, (mem_filter.mp (mem_inter.mp hpI).2).2.symm⟩
    exact counting_h_ge_8 hRB hRG hBG hP hQc hH8 hHZ_card hPQ
      (Disjoint.mono hPsub hH_Y hdisj) (Disjoint.mono hPsub sdiff_subset hdisj)
      (Disjoint.mono sdiff_subset hH_Y hdisj) (Disjoint.mono sdiff_subset sdiff_subset hdisj) hHZ_disj
      (fun p hp h hh => hcross p (hPsub hp) h (hH_Y hh)) hQmiss hHdegQ hPdegR hHdegP
      (hHZ_eq.symm ▸ hYcov) (hHZ_eq.symm ▸ hG56) (filter_subset _ _) hYexc hshare
  · -- `H.card = 7`, so `A.card = 8`, `H ⊆ A`, `A = insert u H`, `Bset := Y \ A` (`|Bset| = 6`)!
    by_cases hB : cycleGraph 12 ⊑ B
    · exact Or.inr (Or.inl hB)
    right; right
    have hH7 : H.card = 7 := by omega
    have hAH_eq7 : (A ∩ H).card = 7 := by have := card_le_card (inter_subset_right : A ∩ H ⊆ H); omega
    have hA_eq8 : A.card = 8 := by have := card_sdiff_add_card_inter A H; omega
    have hHA : H ⊆ A := by
      have hEq : A ∩ H = H := eq_of_subset_of_card_le inter_subset_right (by omega)
      rw [← hEq]; exact inter_subset_left
    have hAH_diff1 : (A \ H).card = 1 := by have := card_sdiff_add_card_eq_card hHA; omega
    obtain ⟨u, huEq⟩ := card_eq_one.mp hAH_diff1
    have hu_in_diff : u ∈ A \ H := huEq.symm ▸ mem_singleton_self u
    have huA : u ∈ A := (mem_sdiff.mp hu_in_diff).1
    have huH : u ∉ H := (mem_sdiff.mp hu_in_diff).2
    let Bset := Y \ A
    have hBset_c : Bset.card = 6 := by have := card_sdiff_add_card_eq_card hAsub; change Bset.card + A.card = Y.card at this; omega
    have hHB : Disjoint H Bset := Disjoint.mono_left hHA disjoint_sdiff_self_right
    have huB : u ∉ Bset := fun h => (mem_sdiff.mp h).2 huA
    have hu_Q3 : 3 ≤ (Q.filter (R.Adj u)).card := by
      have hsplit : (Rows.filter (R.Adj u)).card = (P.filter (R.Adj u)).card + (Q.filter (R.Adj u)).card := by
        rw [← hPQ_eq, filter_union, card_union_of_disjoint (Finset.disjoint_left.mpr fun r h1 h2 =>
          Finset.disjoint_left.mp hPQ (mem_filter.mp h1).1 (mem_filter.mp h2).1)]
      have hmajU := hmaj u huA; have hrb := hQ_r_b u (hAsub huA)
      by_cases hr2 : 2 ≤ (P.filter (R.Adj u)).card
      · have hb1 : (Q.filter (B.Adj u)).card ≤ 1 := by
          by_contra hgt; exact huH (mem_filter.mpr ⟨hAsub huA, hr2, by omega⟩)
        omega
      · have hQ4 : (Q.filter (R.Adj u)).card ≤ 4 := (card_le_card (filter_subset _ _)).trans (by omega)
        omega
    -- Total red edges between `Q` and `H` is `<= 1`, so total red omissions on `P × H` is `<= 1`!
    have hPH_om1 : ((P ×ˢ H).filter fun e => ¬ R.Adj e.1 e.2).card ≤ 1 := by
      have hQH_sum1 : ∑ h ∈ H, (Q.filter (R.Adj h)).card ≤ 1 := by
        have hu_sum : (Q.filter (R.Adj u)).card + ∑ h ∈ H, (Q.filter (R.Adj h)).card = ∑ a ∈ A, (Q.filter (R.Adj a)).card := by
          have hA_eq : insert u H = A := by
            ext x; simp only [mem_insert]
            constructor
            · rintro (rfl | hx); exact huA; exact hHA hx
            · intro hx; by_cases hxH : x ∈ H; exact Or.inr hxH
              have hm : x ∈ A \ H := mem_sdiff.mpr ⟨hx, hxH⟩; rw [huEq] at hm; exact Or.inl (mem_singleton.mp hm)
          rw [← hA_eq, sum_insert huH]
        have hAsum4 : ∑ a ∈ A, (Q.filter (R.Adj a)).card ≤ 4 := by
          have hEq : ∑ a ∈ A, (Q.filter (R.Adj a)).card = ∑ q ∈ Q, (A.filter (R.Adj q)).card := by
            simp_rw [card_filter]; rw [sum_comm]
            exact sum_congr rfl fun q _ => sum_congr rfl fun a _ => if_congr ⟨fun h => h.symm, fun h => h.symm⟩ rfl rfl
          rw [hEq]; exact (sum_le_sum hQ1).trans (by rw [sum_const, smul_eq_mul, hQc, mul_one])
        omega
      have hper_h : ∀ h ∈ H, (P.filter fun p => ¬ R.Adj p h).card ≤ (Q.filter (R.Adj h)).card := fun h hh => by
        have hsplit : (Rows.filter (R.Adj h)).card = (P.filter (R.Adj h)).card + (Q.filter (R.Adj h)).card := by
          rw [← hPQ_eq, filter_union, card_union_of_disjoint (Finset.disjoint_left.mpr fun r h1 h2 =>
            Finset.disjoint_left.mp hPQ (mem_filter.mp h1).1 (mem_filter.mp h2).1)]
        have hpart := Finset.card_filter_add_card_filter_not (s := P) (p := fun p => R.Adj p h)
        have hsym : (P.filter fun p => R.Adj p h) = P.filter (R.Adj h) := by
          ext p; simp only [mem_filter]; exact ⟨fun ⟨hp, h'⟩ => ⟨hp, h'.symm⟩, fun ⟨hp, h'⟩ => ⟨hp, h'.symm⟩⟩
        rw [hsym, hP] at hpart; have := hmaj h (hHA hh); omega
      have hprod : ((P ×ˢ H).filter fun e => ¬ R.Adj e.1 e.2).card = ∑ h ∈ H, (P.filter fun p => ¬ R.Adj p h).card := by
        rw [card_filter, Finset.sum_product_right]; exact sum_congr rfl fun h _ => (card_filter _ _).symm
      exact (hprod ▸ sum_le_sum hper_h).trans hQH_sum1
    have hP_miss1 : ∀ p ∈ P, (H.filter fun h => ¬ R.Adj p h).card ≤ 1 := fun p hp => by
      have hle : (H.filter fun h => ¬ R.Adj p h).card ≤ ((P ×ˢ H).filter fun e => ¬ R.Adj e.1 e.2).card :=
        card_le_card_of_injOn (fun h => (p, h))
          (fun h hh => mem_filter.mpr ⟨mem_product.mpr ⟨hp, (mem_filter.mp hh).1⟩, (mem_filter.mp hh).2⟩)
          (fun _ _ _ _ hEq => (Prod.mk.inj hEq).2)
      omega
    obtain ⟨p5, hp5⟩ := card_pos.mp (by omega : 0 < P.card)
    have hR_int : edgeCountIn R H ≤ 1 :=
      red_internal_le_1_of_4_reg_and_deg4 hP hH_ge7 (Disjoint.mono hPsub hH_Y hdisj) hHdegP hR hp5
        (fun p hp _ => hP_miss1 p hp)
        (by have hpart := Finset.card_filter_add_card_filter_not (s := H) (p := R.Adj p5); have := hP_miss1 p5 hp5; omega)
    have hR_out : ∀ v ∈ insert u Bset, (H.filter (R.Adj v)).card ≤ 1 := fun v hv => by
      have hvY : v ∈ Y := (mem_insert.mp hv).elim (fun h => h ▸ hAsub huA) (fun h => sdiff_subset h)
      have hvH : v ∉ H := (mem_insert.mp hv).elim (fun h => h ▸ huH) (fun h => Finset.disjoint_right.mp hHB h)
      exact red_outside_deg_le_one_on_H hRB hP hQc hH_ge7 hPQ (Disjoint.mono hPsub hH_Y hdisj)
        (Disjoint.mono sdiff_subset hH_Y hdisj) (fun p hp h hh => hcross p (hPsub hp) h (hH_Y hh))
        hQmiss hHdegQ hPdegR hHdegP hR hB (Finset.disjoint_right.mp (Disjoint.mono_left hPsub hdisj) hvY) hvH
    have hBset_r1 : ∀ b ∈ Bset, (P.filter (R.Adj b)).card ≤ 1 := fun b hb => by
      by_contra hgt1
      have hbY : b ∈ Y := sdiff_subset hb
      have hbH : b ∉ H := Finset.disjoint_right.mp hHB hb
      have hbB1 : (Q.filter (B.Adj b)).card ≤ 1 := by
        by_contra hgt; exact hbH (mem_filter.mpr ⟨hbY, by omega, by omega⟩)
      have hrb := hQ_r_b b hbY
      have hsplit : (Rows.filter (R.Adj b)).card = (P.filter (R.Adj b)).card + (Q.filter (R.Adj b)).card := by
        rw [← hPQ_eq, filter_union, card_union_of_disjoint (Finset.disjoint_left.mpr fun r h1 h2 =>
          Finset.disjoint_left.mp hPQ (mem_filter.mp h1).1 (mem_filter.mp h2).1)]
      have := hA_max b hb; omega
    obtain ⟨P5, hP5sub, _, hBset_tp⟩ := ordinary_case_h7_bset_ten_paths hP hQc hH7 hBset_c hPQ hHB
      (Disjoint.mono (hPQ_eq.symm ▸ Subset.rfl) (union_subset hH_Y sdiff_subset) hdisj)
      (fun r hr y hy => hcross r (hPQ_eq ▸ hr) y ((union_subset hH_Y sdiff_subset) hy))
      hQmiss (fun b hb => hPQ_eq.symm ▸ hA_max b hb) hBset_r1 hB
    have hH_B1 : ∀ h ∈ H, (Bset.filter (B.Adj h)).card ≤ 1 := fun h hh => by
      by_contra hgt1
      obtain ⟨S2, hS2s, hS2c⟩ := exists_subset_card_eq (by omega : 2 ≤ (Bset.filter (B.Adj h)).card)
      obtain ⟨y1, y2, hy12, hyEq⟩ := card_eq_two.mp hS2c
      have hy1F := mem_filter.mp (hS2s (hyEq.symm ▸ mem_insert_self _ _))
      have hy2F := mem_filter.mp (hS2s (hyEq.symm ▸ mem_insert_of_mem (mem_singleton_self _)))
      have hP5Rows : P5 ⊆ Rows := hPQ_eq ▸ hP5sub
      exact hB (bipPath5_with_apex_c12 hy1F.1 hy2F.1 (Disjoint.mono hP5Rows sdiff_subset hdisj)
        (Finset.disjoint_right.mp (Disjoint.mono_left hP5Rows hdisj) (hH_Y hh))
        (Finset.disjoint_left.mp hHB hh) (hBset_tp y1 hy1F.1 y2 hy2F.1 hy12) hy1F.2 hy2F.2)
    have hB_no_disj : ∀ h1 ∈ H, ∀ h2 ∈ H, h1 ≠ h2 → ∀ b1 ∈ Bset, ∀ b2 ∈ Bset, b1 ≠ b2 → ¬ (B.Adj h1 b1 ∧ B.Adj h2 b2) := by
      intro h1 hh1 h2 hh2 hh12 b1 hb1 b2 hb2 hb12 ⟨hB1, hB2⟩
      exact blue_cross_no_two_disjoint hQc (by omega) (Disjoint.mono sdiff_subset hH_Y hdisj) hHB
        (Disjoint.mono sdiff_subset sdiff_subset hdisj) hQmiss hHdegQ
        (fun a ha b hb _ => by
          have hP4 : ∀ y ∈ Bset, 4 ≤ (P.filter (B.Adj y)).card := fun y hy => by
            have hsub : P ⊆ P.filter (R.Adj y) ∪ P.filter (B.Adj y) := fun p hp =>
              (hcross p (hPsub hp) y (sdiff_subset hy)).elim (fun hr => mem_union_left _ (mem_filter.mpr ⟨hp, hr.symm⟩))
                (fun hb' => mem_union_right _ (mem_filter.mpr ⟨hp, hb'.symm⟩))
            have hle := (card_le_card hsub).trans (card_union_le _ _); have := hBset_r1 y hy; omega
          have h1 := card_union_add_card_inter (P.filter (B.Adj a)) (P.filter (B.Adj b))
          have hu : (P.filter (B.Adj a) ∪ P.filter (B.Adj b)).card ≤ 5 :=
            (card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))).trans (by omega)
          obtain ⟨p, hpI⟩ := card_pos.mp (by have := hP4 a ha; have := hP4 b hb; omega : 0 < (P.filter (B.Adj a) ∩ P.filter (B.Adj b)).card)
          have hpP := (mem_filter.mp (mem_inter.mp hpI).1).1
          exact ⟨p, Finset.disjoint_left.mp hPQ hpP, Finset.disjoint_left.mp (Disjoint.mono hPsub hH_Y hdisj) hpP,
            Finset.disjoint_left.mp (Disjoint.mono hPsub sdiff_subset hdisj) hpP,
            (mem_filter.mp (mem_inter.mp hpI).1).2.symm, (mem_filter.mp (mem_inter.mp hpI).2).2.symm⟩)
        hB hh1 hh2 hh12 hb1 hb2 hb12 hB1 hB2
    have hcov_cross : ∀ h ∈ H, ∀ v ∈ insert u Bset, R.Adj h v ∨ B.Adj h v ∨ G.Adj h v := fun h hh v hv => by
      have hvY : v ∈ Y := (mem_insert.mp hv).elim (fun e => e ▸ hAsub huA) (fun e => sdiff_subset e)
      have hne : h ≠ v := (mem_insert.mp hv).elim (fun e hEq => huH (e ▸ hEq ▸ hh)) (fun e hEq => Finset.disjoint_left.mp hHB hh (hEq ▸ e))
      exact hYcov h (hH_Y hh) v hvY hne
    rcases bip_no_two_disj_is_star hB_no_disj with hem | ⟨h0, hh0, hstarH⟩ | ⟨b0, hb0, hstarB⟩
    · refine seven_label_closure_one_blue hH7 hBset_c hHB
        (fun h hh b hb => hcov_cross h hh b (mem_insert_of_mem hb))
        (fun b hb => hR_out b (mem_insert_of_mem hb)) ?_
      rw [crossEdges_eq_sum_degIn, sum_eq_zero fun h hh => by unfold degIn; rw [card_eq_zero, filter_eq_empty_iff]; exact hem h hh]
      exact Nat.zero_le 1
    · refine seven_label_closure_one_blue hH7 hBset_c hHB
        (fun h hh b hb => hcov_cross h hh b (mem_insert_of_mem hb))
        (fun b hb => hR_out b (mem_insert_of_mem hb)) ?_
      rw [crossEdges_eq_sum_degIn, ← add_sum_erase H (degIn B Bset) hh0]
      have hsum0 : ∑ h ∈ H.erase h0, degIn B Bset h = 0 := sum_eq_zero fun h hh => by
        unfold degIn; rw [card_eq_zero, filter_eq_empty_iff]; exact hstarH h (erase_subset _ _ hh) (mem_erase.mp hh).1
      have := hH_B1 h0 hh0; change (Bset.filter (B.Adj h0)).card + _ ≤ 1; omega
    · by_cases hd2 : 2 ≤ (H.filter (B.Adj b0)).card
      · exact seven_label_closure_star_in_B hRB hRG hBG hQc hH7 hBset_c
          (Disjoint.mono sdiff_subset hH_Y hdisj) (Disjoint.mono sdiff_subset sdiff_subset hdisj) hHB
          (Finset.disjoint_right.mp (Disjoint.mono_left sdiff_subset hdisj) (hAsub huA)) huH huB
          hQmiss hHdegQ (fun x hx y hy hxy => hYcov x (hH_Y hx) y (hH_Y hy) hxy) hcov_cross
          hR_int hR_out hb0 hd2 (fun b hb hne h hh hBb => hstarB b hb hne h hh hBb.symm) hB
      · refine seven_label_closure_one_blue hH7 hBset_c hHB
          (fun h hh b hb => hcov_cross h hh b (mem_insert_of_mem hb))
          (fun b hb => hR_out b (mem_insert_of_mem hb)) ?_
        rw [crossEdges_comm, crossEdges_eq_sum_degIn, ← add_sum_erase Bset (degIn B H) hb0]
        have hsum0 : ∑ b ∈ Bset.erase b0, degIn B H b = 0 := sum_eq_zero fun b hb => by
          unfold degIn; rw [card_eq_zero, filter_eq_empty_iff]
          exact fun h hh hBb => hstarB b (erase_subset _ _ hb) (mem_erase.mp hb).1 h hh hBb.symm
        change (H.filter (B.Adj b0)).card + _ ≤ 1; omega

/-- **Rooted Nine-Row Theorem (`R9`, Section 3):**
    Given disjoint `Rows` (`|Rows| = 9`) and `Y` (`|Y| = 14`) with every `Rows × Y` edge in `R ∪ B`,
    every pair in `Y` in `R ∪ B ∪ G`, and `edgeCountIn G Y <= 56`, proves `cycleGraph 12` appears in `R`, `B`, or `G`. -/
theorem host_R9 {R B G : SimpleGraph V}
    (hRB : Disjoint R B) (hRG : Disjoint R G) (hBG : Disjoint B G)
    {Rows Y : Finset V} (hRows : Rows.card = 9) (hY : Y.card = 14)
    (hdisj : Disjoint Rows Y)
    (hcross : ∀ r ∈ Rows, ∀ y ∈ Y, R.Adj r y ∨ B.Adj r y)
    (hYcov : ∀ u ∈ Y, ∀ v ∈ Y, u ≠ v → R.Adj u v ∨ B.Adj u v ∨ G.Adj u v)
    (hG56 : edgeCountIn G Y ≤ 56) :
    cycleGraph 12 ⊑ R ∨ cycleGraph 12 ⊑ B ∨ cycleGraph 12 ⊑ G := by
  by_cases hR : cycleGraph 12 ⊑ R
  · exact Or.inl hR
  by_cases hB : cycleGraph 12 ⊑ B
  · exact Or.inr (Or.inl hB)
  have hsum9 : ∀ y ∈ Y, (Rows.filter (R.Adj y)).card + (Rows.filter (B.Adj y)).card = 9 := fun y hy => by
    have hdisjRB : Disjoint (Rows.filter (R.Adj y)) (Rows.filter (B.Adj y)) := Finset.disjoint_left.mpr fun r h1 h2 =>
      SimpleGraph.disjoint_left.mp hRB y r (mem_filter.mp h1).2 (mem_filter.mp h2).2
    have hunion : Rows.filter (R.Adj y) ∪ Rows.filter (B.Adj y) = Rows := by
      ext r; simp only [mem_union, mem_filter]
      exact ⟨fun h => h.elim And.left And.left, fun hr => (hcross r hr y hy).imp (fun h => ⟨hr, h.symm⟩) (fun h => ⟨hr, h.symm⟩)⟩
    rw [← card_union_of_disjoint hdisjRB, hunion, hRows]
  let AR := Y.filter fun y => 5 ≤ (Rows.filter (R.Adj y)).card
  let AB := Y.filter fun y => 5 ≤ (Rows.filter (B.Adj y)).card
  have hAR_AB_disj : Disjoint AR AB := Finset.disjoint_left.mpr fun y h1 h2 => by
    have h9 := hsum9 y (mem_filter.mp h1).1; have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
  have hAR_AB_union : AR ∪ AB = Y := by
    ext y; simp only [AR, AB, mem_union, mem_filter]
    exact ⟨fun h => h.elim And.left And.left, fun hy => by have := hsum9 y hy; by_cases h5 : 5 ≤ (Rows.filter (R.Adj y)).card; exact Or.inl ⟨hy, h5⟩; exact Or.inr ⟨hy, by omega⟩⟩
  have hcard_sum : AR.card + AB.card = 14 := by rw [← card_union_of_disjoint hAR_AB_disj, hAR_AB_union, hY]
  have hARsub : AR ⊆ Y := filter_subset _ _
  have hABsub : AB ⊆ Y := filter_subset _ _
  have hswap : cycleGraph 12 ⊑ B ∨ cycleGraph 12 ⊑ R ∨ cycleGraph 12 ⊑ G →
      cycleGraph 12 ⊑ R ∨ cycleGraph 12 ⊑ B ∨ cycleGraph 12 ⊑ G := fun h =>
    h.elim (Or.inr ∘ Or.inl) (fun h' => h'.elim Or.inl (Or.inr ∘ Or.inr))
  by_cases hAR8 : 8 ≤ AR.card
  · rcases majority_family_dichotomy hRows (by omega) (Disjoint.mono_right hARsub hdisj)
      (fun a ha => (mem_filter.mp ha).2) hR with
      ⟨P1, P2, w0, hP1s, hP2s, hw0, hP1, hP2, hP12, hw1, hw2, hsp, hA1, hA2⟩ | ⟨P, hPs, hP, hQ1⟩
    · exact host_R9_split hRB hRG hBG hRows hY hdisj hcross hYcov hG56 hARsub (by omega)
        hP1s hP2s hw0 hP1 hP2 hP12 hw1 hw2 hsp hA1 hA2
    · exact host_R9_ordinary hRB hRG hBG hRows hY hdisj hcross hYcov hG56 hARsub hAR8
        (fun a ha => (mem_filter.mp ha).2)
        (fun y hy => by have hyY := (mem_sdiff.mp hy).1; have hnot := (mem_sdiff.mp hy).2; by_contra hgt; exact hnot (mem_filter.mpr ⟨hyY, by omega⟩))
        hPs hP hQ1
  · by_cases hAB8 : 8 ≤ AB.card
    · refine hswap ?_
      rcases majority_family_dichotomy (R := B) hRows (by omega) (Disjoint.mono_right hABsub hdisj)
        (fun a ha => (mem_filter.mp ha).2) hB with
        ⟨P1, P2, w0, hP1s, hP2s, hw0, hP1, hP2, hP12, hw1, hw2, hsp, hA1, hA2⟩ | ⟨P, hPs, hP, hQ1⟩
      · exact host_R9_split hRB.symm hBG hRG hRows hY hdisj (fun r hr y hy => (hcross r hr y hy).symm)
          (fun u hu v hv huv => (hYcov u hu v hv huv).elim (Or.inr ∘ Or.inl) (fun h => h.elim Or.inl (Or.inr ∘ Or.inr)))
          hG56 hABsub (by omega) hP1s hP2s hw0 hP1 hP2 hP12 hw1 hw2 hsp hA1 hA2
      · exact host_R9_ordinary hRB.symm hBG hRG hRows hY hdisj (fun r hr y hy => (hcross r hr y hy).symm)
          (fun u hu v hv huv => (hYcov u hu v hv huv).elim (Or.inr ∘ Or.inl) (fun h => h.elim Or.inl (Or.inr ∘ Or.inr)))
          hG56 hABsub hAB8 (fun a ha => (mem_filter.mp ha).2)
          (fun y hy => by have hyY := (mem_sdiff.mp hy).1; have hnot := (mem_sdiff.mp hy).2; by_contra hgt; exact hnot (mem_filter.mpr ⟨hyY, by omega⟩))
          hPs hP hQ1
    · -- `AR.card = 7` and `AB.card = 7`!
      have hAR7 : AR.card = 7 := by omega
      have hAB7 : AB.card = 7 := by omega
      rcases majority_family_dichotomy hRows (by omega) (Disjoint.mono_right hARsub hdisj)
        (fun a ha => (mem_filter.mp ha).2) hR with
        ⟨P1, P2, w0, hP1s, hP2s, hw0, hP1, hP2, hP12, hw1, hw2, hsp, hA1, hA2⟩ | ⟨PR, hPRs, hPR, hQR1⟩
      · exact host_R9_split hRB hRG hBG hRows hY hdisj hcross hYcov hG56 hARsub (by omega)
          hP1s hP2s hw0 hP1 hP2 hP12 hw1 hw2 hsp hA1 hA2
      rcases majority_family_dichotomy (R := B) hRows (by omega) (Disjoint.mono_right hABsub hdisj)
        (fun a ha => (mem_filter.mp ha).2) hB with
        ⟨P1, P2, w0, hP1s, hP2s, hw0, hP1, hP2, hP12, hw1, hw2, hsp, hA1, hA2⟩ | ⟨PB, hPBs, hPB, hQB1⟩
      · exact hswap (host_R9_split hRB.symm hBG hRG hRows hY hdisj (fun r hr y hy => (hcross r hr y hy).symm)
          (fun u hu v hv huv => (hYcov u hu v hv huv).elim (Or.inr ∘ Or.inl) (fun h => h.elim Or.inl (Or.inr ∘ Or.inr)))
          hG56 hABsub (by omega) hP1s hP2s hw0 hP1 hP2 hP12 hw1 hw2 hsp hA1 hA2)
      -- Both `AR` (in `R`, `PR`) and `AB` (in `B`, `PB`) are ordinary -> `seven_by_seven_deg1_green_c12`!
      have hdeg1_ord : ∀ {C : SimpleGraph V} {Aset Oset Pset : Finset V},
          Aset ⊆ Y → Oset ⊆ Y → Disjoint Aset Oset → Aset.card = 7 → Pset ⊆ Rows → Pset.card = 5 →
          (∀ a ∈ Aset, 5 ≤ (Rows.filter (C.Adj a)).card) → (∀ q ∈ Rows \ Pset, (Aset.filter (C.Adj q)).card ≤ 1) →
          ¬ (cycleGraph 12 ⊑ C) → ∀ z ∈ Oset, (Aset.filter (C.Adj z)).card ≤ 1 := by
        intro C Aset Oset Pset hAs hOs hAO hA7 hPs hP5 hmajC hQC1 hnoC z hz
        have hom4 := ordinary_omissions_le_4 hRows hPs hP5 hmajC hQC1
        by_contra hgt1
        obtain ⟨S2, hS2s, hS2c⟩ := exists_subset_card_eq (by omega : 2 ≤ (Aset.filter (C.Adj z)).card)
        obtain ⟨u, v, huv, hEq⟩ := card_eq_two.mp hS2c
        have huF := mem_filter.mp (hS2s (hEq.symm ▸ mem_insert_self _ _))
        have hvF := mem_filter.mp (hS2s (hEq.symm ▸ mem_insert_of_mem (mem_singleton_self _)))
        have hdisj_ins : Disjoint Pset (insert u (insert v Aset)) :=
          Disjoint.mono hPs (insert_subset (hAs huF.1) (insert_subset (hAs hvF.1) hAs)) hdisj
        -- Total omissions on `Pset × {u, v}` is `<= 4`, so `deg_C(u, Pset) + deg_C(v, Pset) >= 6` (both `>= 1` and at least one `>= 2`)!
        have hdeg_pair : ∀ w ∈ Aset, 1 ≤ (Pset.filter (C.Adj w)).card := fun w hw => by
          have h1 : (Pset.filter fun p => ¬ C.Adj p w).card ≤ 4 :=
            (card_le_card_of_injOn (fun p => (p, w)) (fun p hp => mem_filter.mpr ⟨mem_product.mpr ⟨(mem_filter.mp hp).1, hw⟩, (mem_filter.mp hp).2⟩)
              (fun _ _ _ _ h => (Prod.mk.inj h).1)).trans hom4
          have hpart := Finset.card_filter_add_card_filter_not (s := Pset) (p := fun p => C.Adj p w)
          have hsym : (Pset.filter fun p => C.Adj p w) = Pset.filter (C.Adj w) := by
            ext p; simp only [mem_filter]; exact ⟨fun ⟨hp, h⟩ => ⟨hp, h.symm⟩, fun ⟨hp, h⟩ => ⟨hp, h.symm⟩⟩
          rw [hsym, hP5] at hpart; omega
        have hsum_deg : 6 ≤ (Pset.filter (C.Adj u)).card + (Pset.filter (C.Adj v)).card := by
          have hdisj_uv : Disjoint ((Pset.filter fun p => ¬ C.Adj p u).image fun p => (p, u))
              ((Pset.filter fun p => ¬ C.Adj p v).image fun p => (p, v)) := Finset.disjoint_left.mpr fun e h1 h2 => by
            obtain ⟨_, _, rfl⟩ := mem_image.mp h1; obtain ⟨_, _, hEq'⟩ := mem_image.mp h2; exact huv (Prod.mk.inj hEq').2.symm
          have hsub4 : (Pset.filter fun p => ¬ C.Adj p u).image (fun p => (p, u)) ∪
              (Pset.filter fun p => ¬ C.Adj p v).image (fun p => (p, v)) ⊆ (Pset ×ˢ Aset).filter fun e => ¬ C.Adj e.1 e.2 := by
            refine union_subset (fun e he => ?_) (fun e he => ?_)
            · obtain ⟨p, hp, rfl⟩ := mem_image.mp he; exact mem_filter.mpr ⟨mem_product.mpr ⟨(mem_filter.mp hp).1, huF.1⟩, (mem_filter.mp hp).2⟩
            · obtain ⟨p, hp, rfl⟩ := mem_image.mp he; exact mem_filter.mpr ⟨mem_product.mpr ⟨(mem_filter.mp hp).1, hvF.1⟩, (mem_filter.mp hp).2⟩
          have hle := card_le_card hsub4
          rw [card_union_of_disjoint hdisj_uv, card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1),
              card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)] at hle
          have hpu := Finset.card_filter_add_card_filter_not (s := Pset) (p := fun p => C.Adj p u)
          have hpv := Finset.card_filter_add_card_filter_not (s := Pset) (p := fun p => C.Adj p v)
          have hsu : (Pset.filter fun p => C.Adj p u) = Pset.filter (C.Adj u) := by ext p; simp only [mem_filter]; exact ⟨fun ⟨hp, h⟩ => ⟨hp, h.symm⟩, fun ⟨hp, h⟩ => ⟨hp, h.symm⟩⟩
          have hsv : (Pset.filter fun p => C.Adj p v) = Pset.filter (C.Adj v) := by ext p; simp only [mem_filter]; exact ⟨fun ⟨hp, h⟩ => ⟨hp, h.symm⟩, fun ⟨hp, h⟩ => ⟨hp, h.symm⟩⟩
          rw [hsu, hP5] at hpu; rw [hsv, hP5] at hpv; omega
        have hex_reps : ∃ p1 ∈ Pset, ∃ p2 ∈ Pset, p1 ≠ p2 ∧ C.Adj p1 u ∧ C.Adj p2 v := by
          by_cases hu2 : 2 ≤ (Pset.filter (C.Adj u)).card
          · obtain ⟨p2, hp2F⟩ := card_pos.mp (by have := hdeg_pair v hvF.1; omega : 0 < (Pset.filter (C.Adj v)).card)
            obtain ⟨p1, hp1E⟩ := card_pos.mp (by
              have h1 : (Pset.filter (C.Adj u)).card - 1 ≤ ((Pset.filter (C.Adj u)).erase p2).card := by
                by_cases hm : p2 ∈ Pset.filter (C.Adj u); rw [card_erase_of_mem hm]; rw [erase_eq_of_notMem hm]; omega
              omega : 0 < ((Pset.filter (C.Adj u)).erase p2).card)
            exact ⟨p1, (mem_filter.mp (erase_subset _ _ hp1E)).1, p2, (mem_filter.mp hp2F).1, (mem_erase.mp hp1E).1,
              (mem_filter.mp (erase_subset _ _ hp1E)).2.symm, (mem_filter.mp hp2F).2.symm⟩
          · obtain ⟨p1, hp1F⟩ := card_pos.mp (by have := hdeg_pair u huF.1; omega : 0 < (Pset.filter (C.Adj u)).card)
            obtain ⟨p2, hp2E⟩ := card_pos.mp (by
              have h1 : (Pset.filter (C.Adj v)).card - 1 ≤ ((Pset.filter (C.Adj v)).erase p1).card := by
                by_cases hm : p1 ∈ Pset.filter (C.Adj v); rw [card_erase_of_mem hm]; rw [erase_eq_of_notMem hm]; omega
              omega : 0 < ((Pset.filter (C.Adj v)).erase p1).card)
            exact ⟨p1, (mem_filter.mp hp1F).1, p2, (mem_filter.mp (erase_subset _ _ hp2E)).1, (mem_erase.mp hp2E).1.symm,
              (mem_filter.mp hp1F).2.symm, (mem_filter.mp (erase_subset _ _ hp2E)).2.symm⟩
        obtain ⟨p1, hp1, p2, hp2, hp12, hCp1, hCp2⟩ := hex_reps
        have hz_not_ins : z ∉ insert u (insert v Aset) := fun hm => by
          simp only [mem_insert] at hm
          rcases hm with rfl | rfl | hmA
          · exact Finset.disjoint_left.mp hAO huF.1 hz
          · exact Finset.disjoint_left.mp hAO hvF.1 hz
          · exact Finset.disjoint_left.mp hAO hmA hz
        exact hnoC (ordinary_outside_vertex_c12 hP5 (by omega) hdisj_ins
          (Finset.disjoint_right.mp (Disjoint.mono_left hPs hdisj) (hOs hz)) hz_not_ins
          hom4 huv hp1 hp2 hp12 hCp1 hCp2 huF.2 hvF.2)
      exact Or.inr (Or.inr (seven_by_seven_deg1_green_c12 hAR7 hAB7 hAR_AB_disj
        (fun a ha b hb => hYcov a (filter_subset _ _ ha) b (filter_subset _ _ hb) (fun h => Finset.disjoint_left.mp hAR_AB_disj ha (h ▸ hb)))
        (hdeg1_ord (filter_subset _ _) (filter_subset _ _) hAR_AB_disj hAR7 hPRs hPR (fun a ha => (mem_filter.mp ha).2) hQR1 hR)
        (hdeg1_ord (filter_subset _ _) (filter_subset _ _) hAR_AB_disj.symm hAB7 hPBs hPB (fun a ha => (mem_filter.mp ha).2) hQB1 hB)))

end OrdinaryAndTop

end
end C1
