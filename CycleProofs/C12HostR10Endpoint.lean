module

public import CycleProofs.C12HostR10Base

@[expose] public section

/-!
# C12HostR10Endpoint: Five-Row `7`-Set Endpoint Lemma (`§4.2.1`)

Proves `C1.endpoint_lemma_5_13` completely analytically with zero computer certificates.
-/

open SimpleGraph Finset

namespace C1

section R10Endpoint

variable {α β : Type*}

/-- Helper: build `EndAdj F u v` from `Fin 5 → α` and `Fin 6 → β`. -/
private lemma endAdj_of_fin5 [Fintype α] (hA5 : Fintype.card α = 5) {F : α → Finset β} {u v : β} (huv : u ≠ v)
    (xs : Fin 5 → α) (ys : Fin 6 → β)
    (hxs : Function.Injective xs) (hys : Function.Injective ys)
    (h0 : ys ⟨0, by decide⟩ = u) (h5 : ys ⟨5, by decide⟩ = v)
    (hinc : ∀ r : Fin 5, ys ⟨r.val, by omega⟩ ∈ F (xs r) ∧ ys ⟨r.val + 1, by omega⟩ ∈ F (xs r)) :
    EndAdj F u v :=
  ⟨huv, fun r => xs ⟨r.val, by omega⟩, fun r => ys ⟨r.val, by omega⟩,
    fun _ _ h => Fin.ext (by have := congrArg Fin.val (hxs h); dsimp only at this; exact this),
    fun _ _ h => Fin.ext (by have := congrArg Fin.val (hys h); dsimp only at this; exact this),
    h0, by convert h5 using 2 <;> exact Fin.ext (by dsimp only; omega), fun r => hinc ⟨r.val, by omega⟩⟩

/-- Fast injectivity via pairwise-disjoint predicate parts (`p < q` half-matrix only). -/
private lemma inj_of_disj_parts {ι : Type*} {m : ℕ} (f : ι → β) (S : Fin m → β → Prop)
    (hdisj : ∀ p q : Fin m, p.val < q.val → ∀ x, S p x → ¬ S q x)
    (tag : ι → Fin m) (hmem : ∀ i, S (tag i) (f i))
    (hdiag : ∀ i j, tag i = tag j → f i = f j → i = j) : Function.Injective f := fun a b hab => by
  by_cases ht : tag a = tag b
  · exact hdiag a b ht hab
  · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne ht) with hlt | hgt
    · exact (hdisj _ _ hlt (f a) (hmem a) (hab ▸ hmem b)).elim
    · exact (hdisj _ _ hgt (f b) (hmem b) (hab.symm ▸ hmem a)).elim

private def tag5 (c : ℕ) (i : Fin 6) : Fin 5 :=
  if i.val = 0 then ⟨0, by decide⟩ else if i.val < c then ⟨1, by decide⟩
  else if i.val = c then ⟨2, by decide⟩ else if i.val < 5 then ⟨3, by decide⟩ else ⟨4, by decide⟩

private lemma tag5_cases {c : ℕ} (hc1 : 1 ≤ c) (hc4 : c ≤ 4) {a b : Fin 6} (ht : tag5 c a = tag5 c b) :
    (a.val = 0 ∧ b.val = 0) ∨
    (a.val ≠ 0 ∧ a.val < c ∧ b.val ≠ 0 ∧ b.val < c) ∨
    (a.val = c ∧ b.val = c) ∨
    (c < a.val ∧ a.val < 5 ∧ c < b.val ∧ b.val < 5) ∨
    (a.val = 5 ∧ b.val = 5) := by
  have ha := a.isLt; have hb := b.isLt
  have hval := congrArg Fin.val ht
  dsimp only [tag5] at hval
  split_ifs at hval <;> dsimp only at hval <;> omega

private def tag6 (c : ℕ) (i : Fin 6) : Fin 6 :=
  if i.val = 0 then ⟨0, by decide⟩ else if i.val = 1 then ⟨1, by decide⟩
  else if i.val ≤ c then ⟨2, by decide⟩ else if i.val = c + 1 then ⟨3, by decide⟩
  else if i.val < 5 then ⟨4, by decide⟩ else ⟨5, by decide⟩

private lemma tag6_cases {c : ℕ} (hc1 : 1 ≤ c) (hc2 : c ≤ 2) {a b : Fin 6} (ht : tag6 c a = tag6 c b) :
    (a.val = 0 ∧ b.val = 0) ∨
    (a.val = 1 ∧ b.val = 1) ∨
    (2 ≤ a.val ∧ a.val ≤ c ∧ 2 ≤ b.val ∧ b.val ≤ c) ∨
    (a.val = c + 1 ∧ b.val = c + 1) ∨
    (c + 1 < a.val ∧ a.val < 5 ∧ c + 1 < b.val ∧ b.val < 5) ∨
    (a.val = 5 ∧ b.val = 5) := by
  have ha := a.isLt; have hb := b.isLt
  have hval := congrArg Fin.val ht
  dsimp only [tag6] at hval
  split_ifs at hval <;> dsimp only at hval <;> omega

/-- Helper for `clique7_of_two_overlap2`: `EndAdj F j1 e2`. -/
private lemma clique7_j1_e2 [Fintype α] [DecidableEq α] [DecidableEq β]
    (hA5 : Fintype.card α = 5) (F : α → Finset β)
    {X1 X2 : Finset α} (hDX : Disjoint X1 X2) (hUX : X1 ∪ X2 = univ)
    (hc1 : 3 ≤ X1.card) (hc2 : 1 ≤ X2.card)
    {E1 E2 : Finset β} {j1 j2 e2 : β} (hj12 : j1 ≠ j2)
    (hE1 : E1.card = 5) (hE2 : E2.card = 5) (hDE : Disjoint E1 E2)
    (hj1E1 : j1 ∉ E1) (hj2E1 : j2 ∉ E1) (hj1E2 : j1 ∉ E2) (hj2E2 : j2 ∉ E2) (he2 : e2 ∈ E2)
    (hF1 : ∀ i ∈ X1, F i = insert j1 (insert j2 E1))
    (hF2 : ∀ i ∈ X2, F i = insert j1 (insert j2 E2)) :
    EndAdj F j1 e2 := by
  classical
  have hsumX : X1.card + X2.card = 5 := by rw [← card_union_of_disjoint hDX, hUX, card_univ, hA5]
  let eX1 : Fin X1.card ≃ X1 := (X1.equivFin).symm
  let eX2 : Fin X2.card ≃ X2 := (X2.equivFin).symm
  let xs : Fin 5 → α := fun r =>
    if hr : r.val < X1.card then (eX1 ⟨r.val, hr⟩).1 else (eX2 ⟨r.val - X1.card, by omega⟩).1
  have hxs : Function.Injective xs := by
    intro a b hab; dsimp only [xs] at hab
    by_cases ha : a.val < X1.card <;> by_cases hb : b.val < X1.card
    · rw [dite_eq_left ha, dite_eq_left hb] at hab
      have := congrArg Fin.val (eX1.injective (Subtype.ext hab)); dsimp only at this; exact Fin.ext this
    · rw [dite_eq_left ha, dite_eq_right hb] at hab; exact (Finset.disjoint_left.mp hDX (eX1 _).2 (hab ▸ (eX2 _).2)).elim
    · rw [dite_eq_right ha, dite_eq_left hb] at hab; exact (Finset.disjoint_left.mp hDX (eX1 _).2 (hab.symm ▸ (eX2 _).2)).elim
    · rw [dite_eq_right ha, dite_eq_right hb] at hab
      have := congrArg Fin.val (eX2.injective (Subtype.ext hab)); dsimp only at this; exact Fin.ext (by omega)
  let E2' := E2.erase e2
  have hE2' : E2'.card = 4 := by rw [card_erase_of_mem he2, hE2]
  let eE1 : Fin 5 ≃ E1 := (E1.equivFinOfCardEq hE1).symm
  let eE2' : Fin 4 ≃ E2' := (E2'.equivFinOfCardEq hE2').symm
  let ys : Fin 6 → β := fun i =>
    if h0 : i.val = 0 then j1
    else if hlt : i.val < X1.card then (eE1 ⟨i.val - 1, by omega⟩).1
    else if heq : i.val = X1.card then j2
    else if hlt5 : i.val < 5 then (eE2' ⟨i.val - X1.card - 1, by omega⟩).1
    else e2
  have hj1e2 : j1 ≠ e2 := fun h => hj1E2 (h ▸ he2)
  refine endAdj_of_fin5 hA5 hj1e2 xs ys hxs ?_ (by simp [ys])
    (by dsimp only [ys]; rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega)]) ?_
  · let S : Fin 5 → β → Prop := fun p x =>
      match p.val with | 0 => x = j1 | 1 => x ∈ E1 | 2 => x = j2 | 3 => x ∈ E2' | _ => x = e2
    refine inj_of_disj_parts ys S ?_ (tag5 X1.card) ?_ ?_
    · intro p q hlt x hp hq
      fin_cases p <;> fin_cases q
      all_goals (try simp only at hlt; try omega)
      all_goals dsimp only [S] at hp hq
      · exact hj1E1 (hp ▸ hq)
      · exact hj12 (hp.symm.trans hq)
      · exact hj1E2 (erase_subset _ _ (hp ▸ hq))
      · exact hj1e2 (hp.symm.trans hq)
      · exact hj2E1 (hq ▸ hp)
      · exact Finset.disjoint_left.mp hDE hp (erase_subset _ _ hq)
      · exact Finset.disjoint_left.mp hDE hp (hq ▸ he2)
      · exact hj2E2 (erase_subset _ _ (hp ▸ hq))
      · exact hj2E2 ((hp.symm.trans hq) ▸ he2)
      · exact (mem_erase.mp hp).1 hq
    · intro i; dsimp only [tag5, ys]
      by_cases h0 : i.val = 0
      · rw [ite_eq_left h0, dite_eq_left h0]; rfl
      · by_cases hlt : i.val < X1.card
        · rw [ite_eq_right h0, ite_eq_left hlt, dite_eq_right h0, dite_eq_left hlt]; exact (eE1 _).2
        · by_cases heq : i.val = X1.card
          · rw [ite_eq_right h0, ite_eq_right hlt, ite_eq_left heq, dite_eq_right h0, dite_eq_right hlt, dite_eq_left heq]; rfl
          · by_cases hlt5 : i.val < 5
            · rw [ite_eq_right h0, ite_eq_right hlt, ite_eq_right heq, ite_eq_left hlt5, dite_eq_right h0, dite_eq_right hlt, dite_eq_right heq, dite_eq_left hlt5]; exact (eE2' _).2
            · rw [ite_eq_right h0, ite_eq_right hlt, ite_eq_right heq, ite_eq_right hlt5, dite_eq_right h0, dite_eq_right hlt, dite_eq_right heq, dite_eq_right hlt5]; rfl
    · intro a b ht hab; dsimp only [ys] at hab
      rcases tag5_cases (by omega) (by omega) ht with ⟨h1, h2⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2⟩
      · exact Fin.ext (by omega)
      · rw [dite_eq_right h1, dite_eq_left h2, dite_eq_right h3, dite_eq_left h4] at hab
        have := congrArg Fin.val (eE1.injective (Subtype.ext hab)); dsimp only at this; exact Fin.ext (by omega)
      · exact Fin.ext (by omega)
      · rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left h2,
            dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left h4] at hab
        have := congrArg Fin.val (eE2'.injective (Subtype.ext hab)); dsimp only at this; exact Fin.ext (by omega)
      · exact Fin.ext (by omega)
  · intro r
    by_cases hr : r.val < X1.card
    · have hxr : F (xs r) = insert j1 (insert j2 E1) := by dsimp only [xs]; rw [dite_eq_left hr]; exact hF1 _ (eX1 _).2
      rw [hxr]; constructor <;> (dsimp only [ys]; split_ifs <;> (try dsimp only at *) <;> first
        | omega
        | exact mem_insert_self _ _
        | exact mem_insert_of_mem (mem_insert_self _ _)
        | exact mem_insert_of_mem (mem_insert_of_mem (eE1 _).2))
    · have hxr : F (xs r) = insert j1 (insert j2 E2) := by dsimp only [xs]; rw [dite_eq_right hr]; exact hF2 _ (eX2 _).2
      rw [hxr]; constructor <;> (dsimp only [ys]; split_ifs <;> (try dsimp only at *) <;> first
        | omega
        | exact mem_insert_of_mem (mem_insert_self _ _)
        | exact mem_insert_of_mem (mem_insert_of_mem (erase_subset _ _ (eE2' _).2))
        | exact mem_insert_of_mem (mem_insert_of_mem he2))

/-- Helper for `clique7_of_two_overlap2`: `EndAdj F u e2` for `u ∈ E1`. -/
private lemma clique7_E1_e2 [Fintype α] [DecidableEq α] [DecidableEq β]
    (hA5 : Fintype.card α = 5) (F : α → Finset β)
    {X1 X2 : Finset α} (hDX : Disjoint X1 X2) (hUX : X1 ∪ X2 = univ)
    (hc1 : 3 ≤ X1.card) (hc2 : 1 ≤ X2.card)
    {E1 E2 : Finset β} {j1 j2 u e2 : β}
    (hE1 : E1.card = 5) (hE2 : E2.card = 5) (hDE : Disjoint E1 E2)
    (hj1E1 : j1 ∉ E1) (hj1E2 : j1 ∉ E2) (hu1 : u ∈ E1) (he2 : e2 ∈ E2)
    (hF1 : ∀ i ∈ X1, F i = insert j1 (insert j2 E1))
    (hF2 : ∀ i ∈ X2, F i = insert j1 (insert j2 E2)) :
    EndAdj F u e2 := by
  classical
  have hsumX : X1.card + X2.card = 5 := by rw [← card_union_of_disjoint hDX, hUX, card_univ, hA5]
  let eX1 : Fin X1.card ≃ X1 := (X1.equivFin).symm
  let eX2 : Fin X2.card ≃ X2 := (X2.equivFin).symm
  let xs : Fin 5 → α := fun r =>
    if hr : r.val < X1.card then (eX1 ⟨r.val, hr⟩).1 else (eX2 ⟨r.val - X1.card, by omega⟩).1
  have hxs : Function.Injective xs := by
    intro a b hab; dsimp only [xs] at hab
    by_cases ha : a.val < X1.card <;> by_cases hb : b.val < X1.card
    · rw [dite_eq_left ha, dite_eq_left hb] at hab
      have := congrArg Fin.val (eX1.injective (Subtype.ext hab)); dsimp only at this; exact Fin.ext this
    · rw [dite_eq_left ha, dite_eq_right hb] at hab; exact (Finset.disjoint_left.mp hDX (eX1 _).2 (hab ▸ (eX2 _).2)).elim
    · rw [dite_eq_right ha, dite_eq_left hb] at hab; exact (Finset.disjoint_left.mp hDX (eX1 _).2 (hab.symm ▸ (eX2 _).2)).elim
    · rw [dite_eq_right ha, dite_eq_right hb] at hab
      have := congrArg Fin.val (eX2.injective (Subtype.ext hab)); dsimp only at this; exact Fin.ext (by omega)
  let E1' := E1.erase u; let E2' := E2.erase e2
  have hE1' : E1'.card = 4 := by rw [card_erase_of_mem hu1, hE1]
  have hE2' : E2'.card = 4 := by rw [card_erase_of_mem he2, hE2]
  let eE1' : Fin 4 ≃ E1' := (E1'.equivFinOfCardEq hE1').symm
  let eE2' : Fin 4 ≃ E2' := (E2'.equivFinOfCardEq hE2').symm
  let ys : Fin 6 → β := fun i =>
    if h0 : i.val = 0 then u
    else if hlt : i.val < X1.card then (eE1' ⟨i.val - 1, by omega⟩).1
    else if heq : i.val = X1.card then j1
    else if hlt5 : i.val < 5 then (eE2' ⟨i.val - X1.card - 1, by omega⟩).1
    else e2
  have hue2 : u ≠ e2 := fun h => Finset.disjoint_left.mp hDE hu1 (h ▸ he2)
  refine endAdj_of_fin5 hA5 hue2 xs ys hxs ?_ (by simp [ys])
    (by dsimp only [ys]; rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega)]) ?_
  · let S : Fin 5 → β → Prop := fun p x =>
      match p.val with | 0 => x = u | 1 => x ∈ E1' | 2 => x = j1 | 3 => x ∈ E2' | _ => x = e2
    refine inj_of_disj_parts ys S ?_ (tag5 X1.card) ?_ ?_
    · intro p q hlt x hp hq
      fin_cases p <;> fin_cases q
      all_goals (try simp only at hlt; try omega)
      all_goals dsimp only [S] at hp hq
      · exact (mem_erase.mp (hp ▸ hq)).1 rfl
      · exact hj1E1 ((hp.symm.trans hq) ▸ hu1)
      · exact Finset.disjoint_left.mp hDE hu1 (erase_subset _ _ (hp ▸ hq))
      · exact hue2 (hp.symm.trans hq)
      · exact hj1E1 (erase_subset _ _ (hq ▸ hp))
      · exact Finset.disjoint_left.mp hDE (erase_subset _ _ hp) (erase_subset _ _ hq)
      · exact Finset.disjoint_left.mp hDE (erase_subset _ _ hp) (hq ▸ he2)
      · exact hj1E2 (erase_subset _ _ (hp ▸ hq))
      · exact hj1E2 ((hp.symm.trans hq) ▸ he2)
      · exact (mem_erase.mp hp).1 hq
    · intro i; dsimp only [tag5, ys]
      by_cases h0 : i.val = 0
      · rw [ite_eq_left h0, dite_eq_left h0]; rfl
      · by_cases hlt : i.val < X1.card
        · rw [ite_eq_right h0, ite_eq_left hlt, dite_eq_right h0, dite_eq_left hlt]; exact (eE1' _).2
        · by_cases heq : i.val = X1.card
          · rw [ite_eq_right h0, ite_eq_right hlt, ite_eq_left heq, dite_eq_right h0, dite_eq_right hlt, dite_eq_left heq]; rfl
          · by_cases hlt5 : i.val < 5
            · rw [ite_eq_right h0, ite_eq_right hlt, ite_eq_right heq, ite_eq_left hlt5, dite_eq_right h0, dite_eq_right hlt, dite_eq_right heq, dite_eq_left hlt5]; exact (eE2' _).2
            · rw [ite_eq_right h0, ite_eq_right hlt, ite_eq_right heq, ite_eq_right hlt5, dite_eq_right h0, dite_eq_right hlt, dite_eq_right heq, dite_eq_right hlt5]; rfl
    · intro a b ht hab; dsimp only [ys] at hab
      rcases tag5_cases (by omega) (by omega) ht with ⟨h1, h2⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2⟩
      · exact Fin.ext (by omega)
      · rw [dite_eq_right h1, dite_eq_left h2, dite_eq_right h3, dite_eq_left h4] at hab
        have := congrArg Fin.val (eE1'.injective (Subtype.ext hab)); dsimp only at this; exact Fin.ext (by omega)
      · exact Fin.ext (by omega)
      · rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left h2,
            dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left h4] at hab
        have := congrArg Fin.val (eE2'.injective (Subtype.ext hab)); dsimp only at this; exact Fin.ext (by omega)
      · exact Fin.ext (by omega)
  · intro r
    by_cases hr : r.val < X1.card
    · have hxr : F (xs r) = insert j1 (insert j2 E1) := by dsimp only [xs]; rw [dite_eq_left hr]; exact hF1 _ (eX1 _).2
      rw [hxr]; constructor <;> (dsimp only [ys]; split_ifs <;> (try dsimp only at *) <;> first
        | omega
        | exact mem_insert_self _ _
        | exact mem_insert_of_mem (mem_insert_of_mem hu1)
        | exact mem_insert_of_mem (mem_insert_of_mem (erase_subset _ _ (eE1' _).2)))
    · have hxr : F (xs r) = insert j1 (insert j2 E2) := by dsimp only [xs]; rw [dite_eq_right hr]; exact hF2 _ (eX2 _).2
      rw [hxr]; constructor <;> (dsimp only [ys]; split_ifs <;> (try dsimp only at *) <;> first
        | omega
        | exact mem_insert_self _ _
        | exact mem_insert_of_mem (mem_insert_of_mem (erase_subset _ _ (eE2' _).2))
        | exact mem_insert_of_mem (mem_insert_of_mem he2))

/-- Helper for `clique7_of_two_overlap2`: `EndAdj F u j1` for `u ∈ E1`. -/
private lemma clique7_E1_j1 [Fintype α] [DecidableEq α] [DecidableEq β]
    (hA5 : Fintype.card α = 5) (F : α → Finset β)
    {X1 X2 : Finset α} (hDX : Disjoint X1 X2) (hUX : X1 ∪ X2 = univ)
    (hc1 : 3 ≤ X1.card) (hc2 : 1 ≤ X2.card)
    {E1 E2 : Finset β} {j1 j2 u : β} (hj12 : j1 ≠ j2)
    (hE1 : E1.card = 5) (hE2 : E2.card = 5) (hDE : Disjoint E1 E2)
    (hj1E1 : j1 ∉ E1) (hj2E1 : j2 ∉ E1) (hj1E2 : j1 ∉ E2) (hj2E2 : j2 ∉ E2) (hu1 : u ∈ E1)
    (hF1 : ∀ i ∈ X1, F i = insert j1 (insert j2 E1))
    (hF2 : ∀ i ∈ X2, F i = insert j1 (insert j2 E2)) :
    EndAdj F u j1 := by
  classical
  have hsumX : X1.card + X2.card = 5 := by rw [← card_union_of_disjoint hDX, hUX, card_univ, hA5]
  let eX1 : Fin X1.card ≃ X1 := (X1.equivFin).symm
  let eX2 : Fin X2.card ≃ X2 := (X2.equivFin).symm
  let xs : Fin 5 → α := fun r =>
    if hr : r.val < X1.card then (eX1 ⟨r.val, hr⟩).1 else (eX2 ⟨r.val - X1.card, by omega⟩).1
  have hxs : Function.Injective xs := by
    intro a b hab; dsimp only [xs] at hab
    by_cases ha : a.val < X1.card <;> by_cases hb : b.val < X1.card
    · rw [dite_eq_left ha, dite_eq_left hb] at hab
      have := congrArg Fin.val (eX1.injective (Subtype.ext hab)); dsimp only at this; exact Fin.ext this
    · rw [dite_eq_left ha, dite_eq_right hb] at hab; exact (Finset.disjoint_left.mp hDX (eX1 _).2 (hab ▸ (eX2 _).2)).elim
    · rw [dite_eq_right ha, dite_eq_left hb] at hab; exact (Finset.disjoint_left.mp hDX (eX1 _).2 (hab.symm ▸ (eX2 _).2)).elim
    · rw [dite_eq_right ha, dite_eq_right hb] at hab
      have := congrArg Fin.val (eX2.injective (Subtype.ext hab)); dsimp only at this; exact Fin.ext (by omega)
  let E1' := E1.erase u
  have hE1' : E1'.card = 4 := by rw [card_erase_of_mem hu1, hE1]
  let eE1' : Fin 4 ≃ E1' := (E1'.equivFinOfCardEq hE1').symm
  let eE2 : Fin 5 ≃ E2 := (E2.equivFinOfCardEq hE2).symm
  let ys : Fin 6 → β := fun i =>
    if h0 : i.val = 0 then u
    else if hlt : i.val < X1.card then (eE1' ⟨i.val - 1, by omega⟩).1
    else if heq : i.val = X1.card then j2
    else if hlt5 : i.val < 5 then (eE2 ⟨i.val - X1.card - 1, by omega⟩).1
    else j1
  have huj1 : u ≠ j1 := fun h => hj1E1 (h ▸ hu1)
  refine endAdj_of_fin5 hA5 huj1 xs ys hxs ?_ (by simp [ys])
    (by dsimp only [ys]; rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega)]) ?_
  · let S : Fin 5 → β → Prop := fun p x =>
      match p.val with | 0 => x = u | 1 => x ∈ E1' | 2 => x = j2 | 3 => x ∈ E2 | _ => x = j1
    refine inj_of_disj_parts ys S ?_ (tag5 X1.card) ?_ ?_
    · intro p q hlt x hp hq
      fin_cases p <;> fin_cases q
      all_goals (try simp only at hlt; try omega)
      all_goals dsimp only [S] at hp hq
      · exact (mem_erase.mp (hp ▸ hq)).1 rfl
      · exact hj2E1 ((hp.symm.trans hq) ▸ hu1)
      · exact Finset.disjoint_left.mp hDE hu1 (hp ▸ hq)
      · exact huj1 (hp.symm.trans hq)
      · exact hj2E1 (erase_subset _ _ (hq ▸ hp))
      · exact Finset.disjoint_left.mp hDE (erase_subset _ _ hp) hq
      · exact hj1E1 (erase_subset _ _ (hq ▸ hp))
      · exact hj2E2 (hp ▸ hq)
      · exact hj12 (hq.symm.trans hp)
      · exact hj1E2 (hq ▸ hp)
    · intro i; dsimp only [tag5, ys]
      by_cases h0 : i.val = 0
      · rw [ite_eq_left h0, dite_eq_left h0]; rfl
      · by_cases hlt : i.val < X1.card
        · rw [ite_eq_right h0, ite_eq_left hlt, dite_eq_right h0, dite_eq_left hlt]; exact (eE1' _).2
        · by_cases heq : i.val = X1.card
          · rw [ite_eq_right h0, ite_eq_right hlt, ite_eq_left heq, dite_eq_right h0, dite_eq_right hlt, dite_eq_left heq]; rfl
          · by_cases hlt5 : i.val < 5
            · rw [ite_eq_right h0, ite_eq_right hlt, ite_eq_right heq, ite_eq_left hlt5, dite_eq_right h0, dite_eq_right hlt, dite_eq_right heq, dite_eq_left hlt5]; exact (eE2 _).2
            · rw [ite_eq_right h0, ite_eq_right hlt, ite_eq_right heq, ite_eq_right hlt5, dite_eq_right h0, dite_eq_right hlt, dite_eq_right heq, dite_eq_right hlt5]; rfl
    · intro a b ht hab; dsimp only [ys] at hab
      rcases tag5_cases (by omega) (by omega) ht with ⟨h1, h2⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2⟩
      · exact Fin.ext (by omega)
      · rw [dite_eq_right h1, dite_eq_left h2, dite_eq_right h3, dite_eq_left h4] at hab
        have := congrArg Fin.val (eE1'.injective (Subtype.ext hab)); dsimp only at this; exact Fin.ext (by omega)
      · exact Fin.ext (by omega)
      · rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left h2,
            dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left h4] at hab
        have := congrArg Fin.val (eE2.injective (Subtype.ext hab)); dsimp only at this; exact Fin.ext (by omega)
      · exact Fin.ext (by omega)
  · intro r
    by_cases hr : r.val < X1.card
    · have hxr : F (xs r) = insert j1 (insert j2 E1) := by dsimp only [xs]; rw [dite_eq_left hr]; exact hF1 _ (eX1 _).2
      rw [hxr]; constructor <;> (dsimp only [ys]; split_ifs <;> (try dsimp only at *) <;> first
        | omega
        | exact mem_insert_of_mem (mem_insert_self _ _)
        | exact mem_insert_of_mem (mem_insert_of_mem hu1)
        | exact mem_insert_of_mem (mem_insert_of_mem (erase_subset _ _ (eE1' _).2)))
    · have hxr : F (xs r) = insert j1 (insert j2 E2) := by dsimp only [xs]; rw [dite_eq_right hr]; exact hF2 _ (eX2 _).2
      rw [hxr]; constructor <;> (dsimp only [ys]; split_ifs <;> (try dsimp only at *) <;> first
        | omega
        | exact mem_insert_self _ _
        | exact mem_insert_of_mem (mem_insert_self _ _)
        | exact mem_insert_of_mem (mem_insert_of_mem (eE2 _).2))

/-- Helper for `clique7_of_two_overlap2`: `EndAdj F u v` for distinct `u, v ∈ E1`. -/
private lemma clique7_E1_E1 [Fintype α] [DecidableEq α] [DecidableEq β]
    (hA5 : Fintype.card α = 5) (F : α → Finset β)
    {X1 X2 : Finset α} (hDX : Disjoint X1 X2) (hUX : X1 ∪ X2 = univ)
    (hc1 : 3 ≤ X1.card) (hc2 : 1 ≤ X2.card)
    {E1 E2 : Finset β} {j1 j2 u v : β} (hj12 : j1 ≠ j2)
    (hE1 : E1.card = 5) (hE2 : E2.card = 5) (hDE : Disjoint E1 E2)
    (hj1E1 : j1 ∉ E1) (hj2E1 : j2 ∉ E1) (hj1E2 : j1 ∉ E2) (hj2E2 : j2 ∉ E2)
    (hu1 : u ∈ E1) (hv1 : v ∈ E1) (huv : u ≠ v)
    (hF1 : ∀ i ∈ X1, F i = insert j1 (insert j2 E1))
    (hF2 : ∀ i ∈ X2, F i = insert j1 (insert j2 E2)) :
    EndAdj F u v := by
  classical
  have hsumX : X1.card + X2.card = 5 := by rw [← card_union_of_disjoint hDX, hUX, card_univ, hA5]
  let eX1 : Fin X1.card ≃ X1 := (X1.equivFin).symm
  let eX2 : Fin X2.card ≃ X2 := (X2.equivFin).symm
  let xsMid : Fin 5 → α := fun r =>
    if h0 : r.val = 0 then (eX1 ⟨0, by omega⟩).1
    else if hm : r.val ≤ X2.card then (eX2 ⟨r.val - 1, by omega⟩).1
    else (eX1 ⟨r.val - X2.card, by omega⟩).1
  have hxsMid_inj : Function.Injective xsMid := by
    intro a b hab; dsimp only [xsMid] at hab
    split_ifs at hab <;> first
      | exact Fin.ext (by omega)
      | exact (Finset.disjoint_left.mp hDX (eX1 _).2 (hab ▸ (eX2 _).2)).elim
      | exact (Finset.disjoint_left.mp hDX (eX1 _).2 (hab.symm ▸ (eX2 _).2)).elim
      | (have := congrArg Fin.val (eX1.injective (Subtype.ext hab)); dsimp only at this; exact Fin.ext (by omega))
      | (have := congrArg Fin.val (eX2.injective (Subtype.ext hab)); dsimp only at this; exact Fin.ext (by omega))
  let E1'' := (E1.erase u).erase v
  have hE1'' : E1''.card = 3 := by rw [card_erase_of_mem (mem_erase.mpr ⟨huv.symm, hv1⟩), card_erase_of_mem hu1, hE1]
  let eE1'' : Fin 3 ≃ E1'' := (E1''.equivFinOfCardEq hE1'').symm
  let eE2 : Fin 5 ≃ E2 := (E2.equivFinOfCardEq hE2).symm
  let ys : Fin 6 → β := fun i =>
    if h0 : i.val = 0 then u
    else if h1 : i.val = 1 then j1
    else if hm : i.val ≤ X2.card then (eE2 ⟨i.val - 2, by omega⟩).1
    else if heq : i.val = X2.card + 1 then j2
    else if hlt5 : i.val < 5 then (eE1'' ⟨i.val - X2.card - 2, by omega⟩).1
    else v
  refine endAdj_of_fin5 hA5 huv xsMid ys hxsMid_inj ?_ (by simp [ys])
    (by dsimp only [ys]; rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega)]) ?_
  · let S : Fin 6 → β → Prop := fun p x =>
      match p.val with | 0 => x = u | 1 => x = j1 | 2 => x ∈ E2 | 3 => x = j2 | 4 => x ∈ E1'' | _ => x = v
    refine inj_of_disj_parts ys S ?_ (tag6 X2.card) ?_ ?_
    · intro p q hlt x hp hq
      fin_cases p <;> fin_cases q
      all_goals (try simp only at hlt; try omega)
      all_goals dsimp only [S] at hp hq
      · exact hj1E1 ((hp.symm.trans hq) ▸ hu1)
      · exact Finset.disjoint_left.mp hDE hu1 (hp ▸ hq)
      · exact hj2E1 ((hp.symm.trans hq) ▸ hu1)
      · exact (mem_erase.mp (erase_subset _ _ (hp ▸ hq))).1 rfl
      · exact huv (hp.symm.trans hq)
      · exact hj1E2 (hp ▸ hq)
      · exact hj12 (hp.symm.trans hq)
      · exact hj1E1 (erase_subset _ _ (erase_subset _ _ (hp ▸ hq)))
      · exact hj1E1 ((hp.symm.trans hq) ▸ hv1)
      · exact hj2E2 (hq ▸ hp)
      · exact Finset.disjoint_left.mp hDE (erase_subset _ _ (erase_subset _ _ hq)) hp
      · exact Finset.disjoint_left.mp hDE hv1 (hq ▸ hp)
      · exact hj2E1 (erase_subset _ _ (erase_subset _ _ (hp ▸ hq)))
      · exact hj2E1 ((hp.symm.trans hq) ▸ hv1)
      · exact (mem_erase.mp hp).1 hq
    · intro i; dsimp only [tag6, ys]
      by_cases h0 : i.val = 0
      · rw [ite_eq_left h0, dite_eq_left h0]; rfl
      · by_cases h1 : i.val = 1
        · rw [ite_eq_right h0, ite_eq_left h1, dite_eq_right h0, dite_eq_left h1]; rfl
        · by_cases hm : i.val ≤ X2.card
          · rw [ite_eq_right h0, ite_eq_right h1, ite_eq_left hm, dite_eq_right h0, dite_eq_right h1, dite_eq_left hm]; exact (eE2 _).2
          · by_cases heq : i.val = X2.card + 1
            · rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right hm, ite_eq_left heq, dite_eq_right h0, dite_eq_right h1, dite_eq_right hm, dite_eq_left heq]; rfl
            · by_cases h5 : i.val < 5
              · rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right hm, ite_eq_right heq, ite_eq_left h5, dite_eq_right h0, dite_eq_right h1, dite_eq_right hm, dite_eq_right heq, dite_eq_left h5]; exact (eE1'' _).2
              · rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right hm, ite_eq_right heq, ite_eq_right h5, dite_eq_right h0, dite_eq_right h1, dite_eq_right hm, dite_eq_right heq, dite_eq_right h5]; rfl
    · intro a b ht hab; dsimp only [ys] at hab
      rcases tag6_cases (by omega) (by omega) ht with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2⟩
      · exact Fin.ext (by omega)
      · exact Fin.ext (by omega)
      · rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left h2, dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left h4] at hab
        have := congrArg Fin.val (eE2.injective (Subtype.ext hab)); dsimp only at this; exact Fin.ext (by omega)
      · exact Fin.ext (by omega)
      · rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left h2,
            dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left h4] at hab
        have := congrArg Fin.val (eE1''.injective (Subtype.ext hab)); dsimp only at this; exact Fin.ext (by omega)
      · exact Fin.ext (by omega)
  · intro r
    by_cases hr0 : r.val = 0
    · have hxr : F (xsMid r) = insert j1 (insert j2 E1) := by dsimp only [xsMid]; rw [dite_eq_left hr0]; exact hF1 _ (eX1 _).2
      rw [hxr]; constructor <;> (dsimp only [ys]; split_ifs <;> (try dsimp only at *) <;> first
        | omega | exact mem_insert_self _ _ | exact mem_insert_of_mem (mem_insert_of_mem hu1))
    · by_cases hrm : r.val ≤ X2.card
      · have hxr : F (xsMid r) = insert j1 (insert j2 E2) := by
          dsimp only [xsMid]; rw [dite_eq_right hr0, dite_eq_left hrm]; exact hF2 _ (eX2 _).2
        rw [hxr]; constructor <;> (dsimp only [ys]; split_ifs <;> (try dsimp only at *) <;> first
          | omega | exact mem_insert_self _ _ | exact mem_insert_of_mem (mem_insert_self _ _)
          | exact mem_insert_of_mem (mem_insert_of_mem (eE2 _).2))
      · have hxr : F (xsMid r) = insert j1 (insert j2 E1) := by
          dsimp only [xsMid]; rw [dite_eq_right hr0, dite_eq_right hrm]; exact hF1 _ (eX1 _).2
        rw [hxr]; constructor <;> (dsimp only [ys]; split_ifs <;> (try dsimp only at *) <;> first
          | omega | exact mem_insert_of_mem (mem_insert_self _ _)
          | exact mem_insert_of_mem (mem_insert_of_mem hv1)
          | exact mem_insert_of_mem (mem_insert_of_mem (erase_subset _ _ (erase_subset _ _ (eE1'' _).2))))

/-- Explicit `7`-clique in `EndAdj F` when `5` rows split into two `7`-sets `E1 ∪ {j1, j2}` and
    `E2 ∪ {j1, j2}` overlapping in `2` labels, with `3 ≤ X1.card` and `1 ≤ X2.card`. -/
private lemma clique7_of_two_overlap2 [Fintype α] [DecidableEq α] [DecidableEq β]
    (hA5 : Fintype.card α = 5) (F : α → Finset β)
    {X1 X2 : Finset α} (hDX : Disjoint X1 X2) (hUX : X1 ∪ X2 = univ)
    (hc1 : 3 ≤ X1.card) (hc2 : 1 ≤ X2.card)
    {E1 E2 : Finset β} {j1 j2 : β} (hj12 : j1 ≠ j2)
    (hE1 : E1.card = 5) (hE2 : E2.card = 5) (hDE : Disjoint E1 E2)
    (hj1E1 : j1 ∉ E1) (hj2E1 : j2 ∉ E1) (hj1E2 : j1 ∉ E2) (hj2E2 : j2 ∉ E2)
    (hF1 : ∀ i ∈ X1, F i = insert j1 (insert j2 E1))
    (hF2 : ∀ i ∈ X2, F i = insert j1 (insert j2 E2)) :
    ∃ K : Finset β, K.card = 7 ∧ ∀ u ∈ K, ∀ v ∈ K, u ≠ v → EndAdj F u v := by
  classical
  obtain ⟨e2, he2⟩ := card_pos.mp (by omega : 0 < E2.card)
  let K : Finset β := insert e2 (insert j1 E1)
  have he2Not1 : e2 ∉ insert j1 E1 := by
    simp only [mem_insert, not_or]
    exact ⟨fun h => hj1E2 (h ▸ he2), Finset.disjoint_right.mp hDE he2⟩
  have hK7 : K.card = 7 := by rw [card_insert_of_notMem he2Not1, card_insert_of_notMem hj1E1, hE1]
  refine ⟨K, hK7, fun u hu v hv huv => ?_⟩
  rcases mem_insert.mp hu with rfl | hu' <;> rcases mem_insert.mp hv with rfl | hv'
  · exact (huv rfl).elim
  · rcases mem_insert.mp hv' with rfl | hv1
    · exact endAdj_symm (clique7_j1_e2 hA5 F hDX hUX hc1 hc2 hj12 hE1 hE2 hDE hj1E1 hj2E1 hj1E2 hj2E2 he2 hF1 hF2)
    · exact endAdj_symm (clique7_E1_e2 hA5 F hDX hUX hc1 hc2 hE1 hE2 hDE hj1E1 hj1E2 hv1 he2 hF1 hF2)
  · rcases mem_insert.mp hu' with rfl | hu1
    · exact clique7_j1_e2 hA5 F hDX hUX hc1 hc2 hj12 hE1 hE2 hDE hj1E1 hj2E1 hj1E2 hj2E2 he2 hF1 hF2
    · exact clique7_E1_e2 hA5 F hDX hUX hc1 hc2 hE1 hE2 hDE hj1E1 hj1E2 hu1 he2 hF1 hF2
  · rcases mem_insert.mp hu' with rfl | hu1 <;> rcases mem_insert.mp hv' with rfl | hv1
    · exact (huv rfl).elim
    · exact endAdj_symm (clique7_E1_j1 hA5 F hDX hUX hc1 hc2 hj12 hE1 hE2 hDE hj1E1 hj2E1 hj1E2 hj2E2 hv1 hF1 hF2)
    · exact clique7_E1_j1 hA5 F hDX hUX hc1 hc2 hj12 hE1 hE2 hDE hj1E1 hj2E1 hj1E2 hj2E2 hu1 hF1 hF2
    · exact clique7_E1_E1 hA5 F hDX hUX hc1 hc2 hj12 hE1 hE2 hDE hj1E1 hj2E1 hj1E2 hj2E2 hu1 hv1 huv hF1 hF2

/-- Augmented bipartite incidence relation `Option α → β → Prop` with special row `none ↦ S`. -/
private def optRel (F : α → Finset β) (S : Finset β) : Option α → β → Prop
  | none, b => b ∈ S
  | some i, b => b ∈ F i

private instance optRelDec [DecidableEq β] (F : α → Finset β) (S : Finset β) :
    DecidableRel (optRel F S) := fun a b =>
  match a with
  | none => inferInstanceAs (Decidable (b ∈ S))
  | some i => inferInstanceAs (Decidable (b ∈ F i))

private lemma optRel_card_some [Fintype β] [DecidableEq β] (F : α → Finset β) (S : Finset β)
    (i : α) : (univ.filter (optRel F S (some i))).card = (F i).card := by
  have hEq : univ.filter (optRel F S (some i)) = F i := by ext b; simp [optRel]
  rw [hEq]

private lemma optRel_card_none [Fintype β] [DecidableEq β] (F : α → Finset β) (S : Finset β) :
    (univ.filter (optRel F S none)).card = S.card := by
  have hEq : univ.filter (optRel F S none) = S := by ext b; simp [optRel]
  rw [hEq]

private lemma optRel_ext_ord [Fintype β] [DecidableEq β] {F : α → Finset β} {S : Finset β}
    (hF : ∀ i : α, (F i).card = 7) (Q : AltPath6 (optRel F S) 5) (a : α) :
    2 ≤ (apExt (optRel F S) Q (some a)).card := by
  have hsplit : ((apI Q).filter (optRel F S (some a))).card + (apExt (optRel F S) Q (some a)).card = 7 := by
    have hd : Disjoint ((apI Q).filter (optRel F S (some a))) (apExt (optRel F S) Q (some a)) := by
      rw [Finset.disjoint_left]; intro b h1 h2; exact (mem_sdiff.mp (mem_filter.mp h2).1).2 (mem_filter.mp h1).1
    rw [← card_union_of_disjoint hd, ← hF a, ← optRel_card_some F S a]; congr 1; ext b
    simp only [mem_union, mem_filter, apExt, mem_sdiff, mem_univ, true_and]
    by_cases hI : b ∈ apI Q <;> simp [hI]
  have hI_le : ((apI Q).filter (optRel F S (some a))).card ≤ 5 := (card_le_card (filter_subset _ _)).trans (le_of_eq (apI_card Q))
  omega

private lemma optRel_ext_none [Fintype β] [DecidableEq β] {F : α → Finset β} {S : Finset β}
    (hS : S.card = 6) (Q : AltPath6 (optRel F S) 5) :
    1 ≤ (apExt (optRel F S) Q none).card := by
  have hsplit : ((apI Q).filter (optRel F S none)).card + (apExt (optRel F S) Q none).card = 6 := by
    have hd : Disjoint ((apI Q).filter (optRel F S none)) (apExt (optRel F S) Q none) := by
      rw [Finset.disjoint_left]; intro b h1 h2; exact (mem_sdiff.mp (mem_filter.mp h2).1).2 (mem_filter.mp h1).1
    rw [← card_union_of_disjoint hd, ← hS, ← optRel_card_none F S]; congr 1; ext b
    simp only [mem_union, mem_filter, apExt, mem_sdiff, mem_univ, true_and]
    by_cases hI : b ∈ apI Q <;> simp [hI]
  have hI_le : ((apI Q).filter (optRel F S none)).card ≤ 5 := (card_le_card (filter_subset _ _)).trans (le_of_eq (apI_card Q))
  omega

/-- Branch 1 step 1: any `s = 2` path with `none` strictly internal extends to `s = 5`. -/
private lemma endpoint_branch1_s5 [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (hA5 : Fintype.card α = 5) (hB13 : Fintype.card β = 13)
    (F : α → Finset β) (hF : ∀ i : α, (F i).card = 7)
    (S : Finset β) (hS : S.card = 6)
    (hnoC12 : ¬ HasBipCycle (optRel F S) 6)
    (hex2 : ∃ P : AltPath6 (optRel F S) 2, ∃ k : Fin 3, 0 < k.val ∧ k.val < 2 ∧ P.x k = none) :
    ∃ P : AltPath6 (optRel F S) 5, ∃ k : Fin 6, 0 < k.val ∧ k.val < 5 ∧ P.x k = none := by
    classical
    let R' := optRel F S
    have hF_card : ∀ i : α, (univ.filter (R' (some i))).card = 7 := fun i => (optRel_card_some F S i).trans (hF i)
    have hS_card : (univ.filter (R' none)).card = 6 := (optRel_card_none F S).trans hS
    have hdeg7 : ∀ i : α, 7 ≤ (univ.filter (R' (some i))).card := fun i => le_of_eq (hF_card i).symm
    let Sset := (Finset.range 6).filter fun s => 2 ≤ s ∧
      ∃ P : AltPath6 R' s, ∃ k : Fin (s + 1), 0 < k.val ∧ k.val < s ∧ P.x k = none
    have h2S : 2 ∈ Sset := mem_filter.mpr ⟨mem_range.mpr (by decide), le_refl _, hex2⟩
    obtain ⟨s, hs_eq, hs_mem⟩ : ∃ s, s = Sset.max' ⟨2, h2S⟩ ∧ s ∈ Sset := ⟨_, rfl, max'_mem Sset ⟨2, h2S⟩⟩
    obtain ⟨hs_lt, hs2, P, k0, hk1, hk2, hknone⟩ := mem_filter.mp hs_mem
    have hs5 : s ≤ 5 := by have := mem_range.mp hs_lt; omega
    have hmax : ¬ ∃ Q : AltPath6 R' (s + 1), ∃ k : Fin (s + 2), 0 < k.val ∧ k.val < s + 1 ∧ Q.x k = none := by
      intro hnext
      by_cases hlt : s + 1 < 6
      · have := le_max' Sset (s + 1) (mem_filter.mpr ⟨mem_range.mpr hlt, by omega, hnext⟩); omega
      · obtain ⟨Q, _⟩ := hnext
        have hc := Fintype.card_le_of_injective Q.x Q.hx
        rw [Fintype.card_fin, Fintype.card_option, hA5] at hc; omega
    -- First show `s = 5`!
    have hs_eq5 : s = 5 := by
      by_contra hs_ne5
      have hnoClose := max_good_path_no_close (R' := R') hA5 hB13 hdeg7 hnoC12 hs2 hs5 P ⟨k0, hk1, hk2, hknone⟩ hmax
      have hsum := ap_sum_ext_le hB13 (by omega) hs5 P (fun i hi j hj hij => apDisjoint_ext P hnoClose hi hj hij)
      have hM2 : 2 * (apD R' P ∩ apE R' P).card ≤ ∑ i ∈ apD R' P ∩ apE R' P, (apExt R' P (P.x i)).card := by
        calc 2 * (apD R' P ∩ apE R' P).card = ∑ _i ∈ apD R' P ∩ apE R' P, 2 := by simp [Nat.mul_comm]
          _ ≤ _ := sum_le_sum fun i _ => by
              have hsplit : ((apI P).filter (R' (P.x i))).card + (apExt R' P (P.x i)).card = (univ.filter (R' (P.x i))).card := by
                have hd : Disjoint ((apI P).filter (R' (P.x i))) (apExt R' P (P.x i)) := by
                  rw [Finset.disjoint_left]; intro b h1 h2; exact (mem_sdiff.mp (mem_filter.mp h2).1).2 (mem_filter.mp h1).1
                rw [← card_union_of_disjoint hd]; congr 1; ext b
                simp only [mem_union, mem_filter, apExt, mem_sdiff, mem_univ, true_and]
                by_cases hI : b ∈ apI P <;> simp [hI]
              have hI_le : ((apI P).filter (R' (P.x i))).card ≤ s := (card_le_card (filter_subset _ _)).trans (le_of_eq (apI_card P))
              cases hxi : P.x i with
              | none => rw [hxi, hS_card] at hsplit; rw [hxi] at hI_le; omega
              | some a => rw [hxi, hF_card a] at hsplit; rw [hxi] at hI_le; omega
      have h0_deg : (univ.filter (R' (P.x ⟨0, Nat.zero_lt_succ s⟩))).card = 7 := by
        cases h0 : P.x ⟨0, Nat.zero_lt_succ s⟩ with
        | none => have := congrArg Fin.val (P.hx (h0.trans hknone.symm)); dsimp only at this; omega
        | some i => exact hF_card i
      have hs_deg : (univ.filter (R' (P.x ⟨s, Nat.lt_succ_self s⟩))).card = 7 := by
        cases h1 : P.x ⟨s, Nat.lt_succ_self s⟩ with
        | none => have := congrArg Fin.val (P.hx (h1.trans hknone.symm)); dsimp only at this; omega
        | some i => exact hF_card i
      have hD_add := apD_card_add_ext R' P
      have hE_add := apE_card_add_ext R' P
      have hci := card_union_add_card_inter (apD R' P) (apE R' P)
      have hun_le : (apD R' P ∪ apE R' P).card ≤ s + 1 := (card_le_univ _).trans (by rw [Fintype.card_fin])
      have h0D : (⟨0, Nat.zero_lt_succ s⟩ : Fin (s + 1)) ∈ apD R' P := mem_filter.mpr ⟨mem_univ _, by dsimp only; omega, P.hL ⟨0, by omega⟩⟩
      have hsE : (⟨s, Nat.lt_succ_self s⟩ : Fin (s + 1)) ∈ apE R' P := mem_filter.mpr ⟨mem_univ _, by dsimp only; omega, by
        have h := P.hR ⟨s - 1, by omega⟩
        have h1 : (⟨s - 1 + 1, by omega⟩ : Fin (s + 1)) = ⟨s, Nat.lt_succ_self s⟩ := Fin.ext (by dsimp only; omega)
        rw [h1] at h; exact h⟩
      have hAB := apDisjoint_ext P hnoClose h0D hsE (by dsimp only; omega)
      have hAB_eq : apExt R' P (P.x ⟨0, Nat.zero_lt_succ s⟩) ∪ apExt R' P (P.x ⟨s, Nat.lt_succ_self s⟩) = univ \ apI P :=
        eq_of_subset_of_card_le (union_subset (filter_subset _ _) (filter_subset _ _)) (by
          rw [card_union_of_disjoint hAB, card_sdiff_of_subset (subset_univ _), card_univ, hB13, apI_card]; omega)
      have hlt : (univ.image P.x).card < (univ : Finset (Option α)).card := by
        rw [card_image_of_injective _ P.hx, card_univ, Fintype.card_fin, card_univ, Fintype.card_option, hA5]; omega
      obtain ⟨r, _, hrNot⟩ := exists_mem_notMem_of_card_lt_card hlt
      have hr_some : ∃ r0 : α, r = some r0 := by
        cases r with
        | none => exact (hrNot (mem_image.mpr ⟨k0, mem_univ _, hknone⟩)).elim
        | some r0 => exact ⟨r0, rfl⟩
      obtain ⟨r0, rfl⟩ := hr_some
      have hrExt_ne : (apExt R' P (some r0)).Nonempty := by
        rw [← card_pos]
        have hsplit : ((apI P).filter (R' (some r0))).card + (apExt R' P (some r0)).card = 7 := by
          have hd : Disjoint ((apI P).filter (R' (some r0))) (apExt R' P (some r0)) := by
            rw [Finset.disjoint_left]; intro b h1 h2; exact (mem_sdiff.mp (mem_filter.mp h2).1).2 (mem_filter.mp h1).1
          rw [← card_union_of_disjoint hd, ← hF_card r0]; congr 1; ext b
          simp only [mem_union, mem_filter, apExt, mem_sdiff, mem_univ, true_and]
          by_cases hI : b ∈ apI P <;> simp [hI]
        have hI_le : ((apI P).filter (R' (some r0))).card ≤ s := (card_le_card (filter_subset _ _)).trans (le_of_eq (apI_card P))
        omega
      obtain ⟨w, hw⟩ := hrExt_ne
      have hw_sdiff : w ∈ univ \ apI P := (mem_filter.mp hw).1
      have hwI : w ∉ apI P := (mem_sdiff.mp hw_sdiff).2
      have hRw : R' (some r0) w := (mem_filter.mp hw).2
      rw [← hAB_eq, mem_union] at hw_sdiff
      rcases hw_sdiff with hwA | hwB
      · -- Prepend `some r0 - w - P.x 0`: `none` moves from `k0` to `k0 + 1` (still strictly internal!).
        apply hmax
        refine ⟨⟨fun i => if h0 : i.val = 0 then some r0 else P.x ⟨i.val - 1, by omega⟩,
          fun i => if h0 : i.val = 0 then w else P.y ⟨i.val - 1, by omega⟩, ?_, ?_, ?_, ?_⟩,
          ⟨k0.val + 1, by omega⟩, by dsimp only; omega, by dsimp only; omega, ?_⟩
        · intro a b hab; dsimp only at hab; split_ifs at hab with ha hb hb
          · exact Fin.ext (by omega)
          · exact (hrNot (mem_image.mpr ⟨_, mem_univ _, hab.symm⟩)).elim
          · exact (hrNot (mem_image.mpr ⟨_, mem_univ _, hab⟩)).elim
          · have := congrArg Fin.val (P.hx hab); dsimp only at this; exact Fin.ext (by omega)
        · intro a b hab; dsimp only at hab; split_ifs at hab with ha hb hb
          · exact Fin.ext (by omega)
          · exact (hwI (mem_image.mpr ⟨_, mem_univ _, hab.symm⟩)).elim
          · exact (hwI (mem_image.mpr ⟨_, mem_univ _, hab⟩)).elim
          · have := congrArg Fin.val (P.hy hab); dsimp only at this; exact Fin.ext (by omega)
        · intro i; dsimp only; by_cases h0 : i.val = 0
          · rw [dite_eq_left h0, dite_eq_left h0]; exact hRw
          · rw [dite_eq_right h0, dite_eq_right h0]; exact P.hL ⟨i.val - 1, by omega⟩
        · intro i; dsimp only; by_cases h0 : i.val = 0
          · rw [dite_eq_right (by omega), dite_eq_left h0]
            have h1 : (⟨i.val + 1 - 1, by omega⟩ : Fin (s + 1)) = ⟨0, Nat.zero_lt_succ s⟩ := Fin.ext (by dsimp only; omega)
            rw [h1]; exact (mem_filter.mp hwA).2
          · rw [dite_eq_right (by omega), dite_eq_right h0]
            have h1 : (⟨i.val + 1 - 1, by omega⟩ : Fin (s + 1)) = ⟨i.val - 1 + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
            rw [h1]; exact P.hR ⟨i.val - 1, by omega⟩
        · dsimp only; rw [dite_eq_right (by omega)]; exact hknone
      · -- Append `P.x s - w - some r0`: `none` stays at `k0` (still strictly internal!).
        apply hmax
        refine ⟨⟨fun i => if hi : i.val ≤ s then P.x ⟨i.val, by omega⟩ else some r0,
          fun i => if hi : i.val < s then P.y ⟨i.val, hi⟩ else w, ?_, ?_, ?_, ?_⟩,
          ⟨k0.val, by omega⟩, by dsimp only; omega, by dsimp only; omega, ?_⟩
        · intro a b hab; dsimp only at hab; split_ifs at hab with ha hb hb
          · have := congrArg Fin.val (P.hx hab); dsimp only at this; exact Fin.ext this
          · exact (hrNot (mem_image.mpr ⟨_, mem_univ _, hab⟩)).elim
          · exact (hrNot (mem_image.mpr ⟨_, mem_univ _, hab.symm⟩)).elim
          · have := a.isLt; have := b.isLt; exact Fin.ext (by omega)
        · intro a b hab; dsimp only at hab; split_ifs at hab with ha hb hb
          · have := congrArg Fin.val (P.hy hab); dsimp only at this; exact Fin.ext this
          · exact (hwI (mem_image.mpr ⟨_, mem_univ _, hab⟩)).elim
          · exact (hwI (mem_image.mpr ⟨_, mem_univ _, hab.symm⟩)).elim
          · have := a.isLt; have := b.isLt; exact Fin.ext (by omega)
        · intro i; dsimp only; by_cases hi : i.val < s
          · rw [dite_eq_left (by omega), dite_eq_left hi]; exact P.hL ⟨i.val, hi⟩
          · rw [dite_eq_left (by have := i.isLt; omega), dite_eq_right hi]
            have h1 : (⟨i.val, by have := i.isLt; omega⟩ : Fin (s + 1)) = ⟨s, Nat.lt_succ_self s⟩ :=
              Fin.ext (by dsimp only; have := i.isLt; omega)
            rw [h1]; exact (mem_filter.mp hwB).2
        · intro i; dsimp only; by_cases hi : i.val < s
          · rw [dite_eq_left (by omega), dite_eq_left hi]; exact P.hR ⟨i.val, hi⟩
          · rw [dite_eq_right (by omega), dite_eq_right hi]; exact hRw
        · dsimp only; rw [dite_eq_left (by omega)]; exact hknone
    subst hs_eq5
    exact ⟨P, k0, hk1, hk2, hknone⟩

/-- Branch 1 step 2: universal spanning-path structure for any `Q : AltPath6 (optRel F S) 5` with `none` internal. -/
private lemma endpoint_branch1_struct [DecidableEq α] [Fintype β] [DecidableEq β]
    (hB13 : Fintype.card β = 13)
    (F : α → Finset β) (hF : ∀ i : α, (F i).card = 7)
    (S : Finset β) (hS : S.card = 6)
    (hnoC12 : ¬ HasBipCycle (optRel F S) 6)
    (Q : AltPath6 (optRel F S) 5) (k : Fin 6) (hk_pos : 0 < k.val) (hk_lt : k.val < 5) (hqk : Q.x k = none) :
    apD (optRel F S) Q ∪ apE (optRel F S) Q = univ ∧
    apD (optRel F S) Q ∩ apE (optRel F S) Q ⊆ {k} ∧
    Disjoint (apExt (optRel F S) Q (Q.x ⟨0, by decide⟩)) (apExt (optRel F S) Q (Q.x ⟨5, by decide⟩)) ∧
    ((apD (optRel F S) Q ∩ apE (optRel F S) Q = ∅ ∧
      apExt (optRel F S) Q (Q.x ⟨0, by decide⟩) ∪ apExt (optRel F S) Q (Q.x ⟨5, by decide⟩) = univ \ apI Q) ∨
     (apD (optRel F S) Q ∩ apE (optRel F S) Q = {k} ∧ (apExt (optRel F S) Q none).card = 1 ∧
      apExt (optRel F S) Q (Q.x ⟨0, by decide⟩) ∪ apExt (optRel F S) Q (Q.x ⟨5, by decide⟩) ∪ apExt (optRel F S) Q none = univ \ apI Q)) := by
      let R' := optRel F S
      have hF_card : ∀ i : α, (univ.filter (R' (some i))).card = 7 := fun i => (optRel_card_some F S i).trans (hF i)
      have hnoClose5 : ∀ Q' : AltPath6 R' 5, ∀ w ∉ apI Q',
          R' (Q'.x ⟨0, by decide⟩) w → R' (Q'.x ⟨5, by decide⟩) w → False :=
        fun Q' w hw h0 h5 => hnoC12 (apClose Q' hw h0 h5)
      have hExt_ord : ∀ (Q' : AltPath6 R' 5) (a : α), 2 ≤ (apExt R' Q' (some a)).card := optRel_ext_ord hF
      have hExt_none : ∀ (Q' : AltPath6 R' 5), 1 ≤ (apExt R' Q' none).card := optRel_ext_none hS
      have hdisj : ∀ i ∈ apD R' Q, ∀ j ∈ apE R' Q, i.val < j.val →
          Disjoint (apExt R' Q (Q.x i)) (apExt R' Q (Q.x j)) :=
        fun i hi j hj hij => apDisjoint_ext Q (fun Q' _ w hw h0 h5 => hnoClose5 Q' w hw h0 h5) hi hj hij
      have hsum : (apExt R' Q (Q.x ⟨0, by decide⟩)).card + (apExt R' Q (Q.x ⟨5, by decide⟩)).card +
          ∑ i ∈ apD R' Q ∩ apE R' Q, (apExt R' Q (Q.x i)).card ≤ 13 - 5 :=
        ap_sum_ext_le hB13 (by decide) (by decide) Q hdisj
      have h0_deg : (univ.filter (R' (Q.x ⟨0, by decide⟩))).card = 7 := by
        cases h0 : Q.x ⟨0, by decide⟩ with
        | none => have := congrArg Fin.val (Q.hx (h0.trans hqk.symm)); dsimp only at this; omega
        | some i => exact hF_card i
      have h5_deg : (univ.filter (R' (Q.x ⟨5, by decide⟩))).card = 7 := by
        cases h5 : Q.x ⟨5, by decide⟩ with
        | none => have := congrArg Fin.val (Q.hx (h5.trans hqk.symm)); dsimp only at this; omega
        | some i => exact hF_card i
      have hD_add := apD_card_add_ext R' Q
      have hE_add := apE_card_add_ext R' Q
      have hci := card_union_add_card_inter (apD R' Q) (apE R' Q)
      have hun_le : (apD R' Q ∪ apE R' Q).card ≤ 6 := (card_le_univ _).trans (by rw [Fintype.card_fin])
      have hM_sum : (apD R' Q ∩ apE R' Q).card + ((apD R' Q ∩ apE R' Q).erase k).card ≤
          ∑ i ∈ apD R' Q ∩ apE R' Q, (apExt R' Q (Q.x i)).card := by
        have h1 : ∀ i ∈ apD R' Q ∩ apE R' Q, (if i = k then 1 else 2) ≤ (apExt R' Q (Q.x i)).card := by
          intro i _
          by_cases hik : i = k
          · rw [ite_eq_left hik, hik, hqk]; exact hExt_none Q
          · rw [ite_eq_right hik]
            cases hxi : Q.x i with
            | none => exact (hik (Q.hx (hxi.trans hqk.symm))).elim
            | some a => exact hExt_ord Q a
        have h2 := sum_le_sum h1
        have h3 : ∑ i ∈ apD R' Q ∩ apE R' Q, (if i = k then (1 : ℕ) else 2) =
            (apD R' Q ∩ apE R' Q).card + ((apD R' Q ∩ apE R' Q).erase k).card := by
          by_cases hkM : k ∈ apD R' Q ∩ apE R' Q
          · rw [← add_sum_erase _ _ hkM, ite_eq_left rfl]
            have hrest : ∑ i ∈ (apD R' Q ∩ apE R' Q).erase k, (if i = k then (1 : ℕ) else 2) =
                2 * ((apD R' Q ∩ apE R' Q).erase k).card := by
              rw [sum_congr rfl fun i hi => ite_eq_right (mem_erase.mp hi).1]; simp [Nat.mul_comm]
            rw [hrest, card_erase_of_mem hkM]
            have := card_pos.mpr ⟨k, hkM⟩; omega
          · rw [sum_congr rfl fun i hi => ite_eq_right fun h => hkM (by rw [← h]; exact hi), erase_eq_of_notMem hkM]; simp [Nat.mul_two]
        omega
      have her0 : ((apD R' Q ∩ apE R' Q).erase k).card = 0 := by omega
      have hsub_k : apD R' Q ∩ apE R' Q ⊆ {k} := fun i hi => by
        rw [mem_singleton]; by_contra hne
        have : i ∈ (apD R' Q ∩ apE R' Q).erase k := mem_erase.mpr ⟨hne, hi⟩
        rw [card_eq_zero.mp her0] at this; exact notMem_empty _ this
      have hun_eq : apD R' Q ∪ apE R' Q = univ :=
        eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ, Fintype.card_fin]; omega)
      have h0D : (⟨0, by decide⟩ : Fin 6) ∈ apD R' Q := mem_filter.mpr ⟨mem_univ _, by decide, Q.hL ⟨0, by decide⟩⟩
      have h5E : (⟨5, by decide⟩ : Fin 6) ∈ apE R' Q := mem_filter.mpr ⟨mem_univ _, by decide, Q.hR ⟨4, by decide⟩⟩
      have hAB := hdisj _ h0D _ h5E (by decide)
      refine ⟨hun_eq, hsub_k, hAB, ?_⟩
      by_cases hkM : k ∈ apD R' Q ∩ apE R' Q
      · right
        have hMeq : apD R' Q ∩ apE R' Q = {k} := eq_of_subset_of_card_le hsub_k (by rw [card_singleton]; exact card_pos.mpr ⟨k, hkM⟩)
        rw [hMeq, sum_singleton, hqk] at hsum
        have h1 : 1 ≤ (apExt R' Q none).card := hExt_none Q
        have hM1 : (apD R' Q ∩ apE R' Q).card = 1 := by rw [hMeq, card_singleton]
        have hnone1 : (apExt R' Q none).card = 1 := by omega
        have hAC : Disjoint (apExt R' Q (Q.x ⟨0, by decide⟩)) (apExt R' Q none) :=
          hqk ▸ hdisj _ h0D k (mem_inter.mp hkM).2 (by dsimp only; omega)
        have hBC : Disjoint (apExt R' Q (Q.x ⟨5, by decide⟩)) (apExt R' Q none) :=
          hqk ▸ (hdisj k (mem_inter.mp hkM).1 _ h5E (by dsimp only; omega)).symm
        have hun3 : apExt R' Q (Q.x ⟨0, by decide⟩) ∪ apExt R' Q (Q.x ⟨5, by decide⟩) ∪ apExt R' Q none = univ \ apI Q :=
          eq_of_subset_of_card_le (union_subset (union_subset (filter_subset _ _) (filter_subset _ _)) (filter_subset _ _)) (by
            rw [card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hAC, hBC⟩),
                card_union_of_disjoint hAB, card_sdiff_of_subset (subset_univ _), card_univ, hB13, apI_card]; omega)
        exact ⟨hMeq, hnone1, hun3⟩
      · left
        have hMeq : apD R' Q ∩ apE R' Q = ∅ := by
          rw [eq_empty_iff_forall_notMem]; intro i hi
          exact hkM (mem_singleton.mp (hsub_k hi) ▸ hi)
        have hM0 : (apD R' Q ∩ apE R' Q).card = 0 := by rw [hMeq, card_empty]
        have hun2 : apExt R' Q (Q.x ⟨0, by decide⟩) ∪ apExt R' Q (Q.x ⟨5, by decide⟩) = univ \ apI Q :=
          eq_of_subset_of_card_le (union_subset (filter_subset _ _) (filter_subset _ _)) (by
            rw [card_union_of_disjoint hAB, card_sdiff_of_subset (subset_univ _), card_univ, hB13, apI_card]; omega)
        exact ⟨hMeq, hun2⟩

/-- Subbranch 1a: if some `Q` with `none` internal has `k ∈ D(Q) ∩ E(Q)`, then `EndAdj F` has a `7`-clique. -/
private lemma endpoint_branch1a_common [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (hA5 : Fintype.card α = 5) (hB13 : Fintype.card β = 13)
    (F : α → Finset β) (hF : ∀ i : α, (F i).card = 7)
    (S : Finset β) (hS : S.card = 6)
    (hnoC12 : ¬ HasBipCycle (optRel F S) 6)
    (Q : AltPath6 (optRel F S) 5) (k : Fin 6) (hk_pos : 0 < k.val) (hk_lt : k.val < 5)
    (hqk : Q.x k = none) (hkM : k ∈ apD (optRel F S) Q ∩ apE (optRel F S) Q) :
    ∃ K : Finset β, K.card = 7 ∧ ∀ u ∈ K, ∀ v ∈ K, u ≠ v → EndAdj F u v := by
      let R' := optRel F S
      have hF_card : ∀ i : α, (univ.filter (R' (some i))).card = 7 := fun i => (optRel_card_some F S i).trans (hF i)
      have hnoClose5 : ∀ Q' : AltPath6 R' 5, ∀ w ∉ apI Q',
          R' (Q'.x ⟨0, by decide⟩) w → R' (Q'.x ⟨5, by decide⟩) w → False :=
        fun Q' w hw h0 h5 => hnoC12 (apClose Q' hw h0 h5)
      have hExt_ord : ∀ (Q' : AltPath6 R' 5) (a : α), 2 ≤ (apExt R' Q' (some a)).card := optRel_ext_ord hF
      have hQ_struct := endpoint_branch1_struct hB13 F hF S hS hnoC12
      have hSQ := hQ_struct Q k hk_pos hk_lt hqk
      have hcom_part : apD R' Q ∩ apE R' Q = {k} ∧ (apExt R' Q none).card = 1 ∧
          apExt R' Q (Q.x ⟨0, by decide⟩) ∪ apExt R' Q (Q.x ⟨5, by decide⟩) ∪ apExt R' Q none = univ \ apI Q := by
        rcases hSQ.2.2.2 with ⟨hE, _⟩ | hC
        · rw [hE] at hkM; exact (notMem_empty _ hkM).elim
        · exact hC
      obtain ⟨c, hc_eq⟩ := card_eq_one.mp hcom_part.2.1
      let A := apExt R' Q (Q.x ⟨0, by decide⟩)
      let B := apExt R' Q (Q.x ⟨5, by decide⟩)
      have hdisjQ : ∀ i ∈ apD R' Q, ∀ j ∈ apE R' Q, i.val < j.val →
          Disjoint (apExt R' Q (Q.x i)) (apExt R' Q (Q.x j)) :=
        fun i hi j hj hij => apDisjoint_ext Q (fun Q' _ w hw h0 h5 => hnoClose5 Q' w hw h0 h5) hi hj hij
      have h0D : (⟨0, by decide⟩ : Fin 6) ∈ apD R' Q := mem_filter.mpr ⟨mem_univ _, by decide, Q.hL ⟨0, by decide⟩⟩
      have h5E : (⟨5, by decide⟩ : Fin 6) ∈ apE R' Q := mem_filter.mpr ⟨mem_univ _, by decide, Q.hR ⟨4, by decide⟩⟩
      have hcNotA : c ∉ A := by
        have hAC : Disjoint A (apExt R' Q none) := hqk ▸ hdisjQ _ h0D k (mem_inter.mp hkM).2 (by dsimp only; omega)
        exact Finset.disjoint_right.mp hAC (hc_eq ▸ mem_singleton_self c)
      have hcNotB : c ∉ B := by
        have hBC : Disjoint B (apExt R' Q none) := hqk ▸ (hdisjQ k (mem_inter.mp hkM).1 _ h5E (by dsimp only; omega)).symm
        exact Finset.disjoint_right.mp hBC (hc_eq ▸ mem_singleton_self c)
      have hA_ge2 : 2 ≤ A.card := by
        cases h0 : Q.x ⟨0, by decide⟩ with
        | none => have := congrArg Fin.val (Q.hx (h0.trans hqk.symm)); dsimp only at this; omega
        | some a => dsimp only [A]; rw [h0]; exact hExt_ord Q a
      have hB_ge2 : 2 ≤ B.card := by
        cases h5 : Q.x ⟨5, by decide⟩ with
        | none => have := congrArg Fin.val (Q.hx (h5.trans hqk.symm)); dsimp only at this; omega
        | some a => dsimp only [B]; rw [h5]; exact hExt_ord Q a
      have hAB_sum : A.card + B.card = 7 := by
        have h1 : (A ∪ B ∪ {c}).card = 8 := by
          rw [← hc_eq, hcom_part.2.2, card_sdiff_of_subset (subset_univ _), card_univ, hB13, apI_card]
        have hAC : Disjoint A {c} := Finset.disjoint_singleton_right.mpr hcNotA
        have hBC : Disjoint B {c} := Finset.disjoint_singleton_right.mpr hcNotB
        rw [card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hAC, hBC⟩),
            card_union_of_disjoint hSQ.2.2.1, card_singleton] at h1
        change A.card + B.card + 1 = 8 at h1; omega
      -- For every ordinary `i ∈ D(Q)` (`i ≠ k`): `Ext(Q.x i) ⊆ insert c A` and `A.card ≤ (Ext(Q.x i)).card`; if `i < k` then `Ext(Q.x i) = A`!
      have hExt_D_sub : ∀ i : Fin 6, i ∈ apD R' Q → i ≠ k →
          apExt R' Q (Q.x i) ⊆ insert c A ∧ A.card ≤ (apExt R' Q (Q.x i)).card := by
        intro i hi hik
        obtain ⟨hiLt, hR0⟩ := (mem_filter.mp hi).2
        let Q' := apRevPrefix Q i hiLt hR0
        have hI' : apI Q' = apI Q := apI_revPrefix Q i hiLt hR0
        have h0' : Q'.x ⟨0, by decide⟩ = Q.x i := by dsimp only [Q', apRevPrefix]; rw [dite_eq_left (Nat.zero_le _)]; exact congrArg Q.x (Fin.ext (by simp))
        have h5' : Q'.x ⟨5, by decide⟩ = Q.x ⟨5, by decide⟩ := by dsimp only [Q', apRevPrefix]; rw [dite_eq_right (by omega)]
        let k' : Fin 6 := if hklt : k.val ≤ i.val then ⟨i.val - k.val, by omega⟩ else k
        have hk'_pos : 0 < k'.val := by
          have := k.isLt; have := i.isLt; have := Fin.val_ne_of_ne hik
          dsimp only [k']; by_cases h : k.val ≤ i.val
          · rw [dite_eq_left h]; dsimp only; omega
          · rw [dite_eq_right h]; omega
        have hk'_lt : k'.val < 5 := by
          have := k.isLt; have := i.isLt
          dsimp only [k']; by_cases h : k.val ≤ i.val
          · rw [dite_eq_left h]; dsimp only; omega
          · rw [dite_eq_right h]; omega
        have hqk' : Q'.x k' = none := by
          dsimp only [Q', apRevPrefix, k']
          by_cases h : k.val ≤ i.val
          · rw [dite_eq_left h, dite_eq_left (by dsimp only; omega)]
            convert hqk using 2 <;> exact Fin.ext (by dsimp only; omega)
          · rw [dite_eq_right h, dite_eq_right (by omega)]; exact hqk
        have hSQ' := hQ_struct Q' k' hk'_pos hk'_lt hqk'
        have hEq1 : apExt R' Q' (Q'.x ⟨0, by decide⟩) = apExt R' Q (Q.x i) := by rw [h0']; simp [apExt, hI']
        have hEq2 : apExt R' Q' (Q'.x ⟨5, by decide⟩) = B := by rw [h5']; simp [apExt, hI', B]
        have hEqN : apExt R' Q' none = {c} := by rw [← hc_eq]; simp [apExt, hI']
        have hDB' : Disjoint (apExt R' Q (Q.x i)) B := hEq1 ▸ hEq2 ▸ hSQ'.2.2.1
        have hsub : apExt R' Q (Q.x i) ⊆ insert c A := by
          intro b hb
          have hb_ext : b ∈ univ \ apI Q := (mem_filter.mp hb).1
          rw [← hcom_part.2.2, hc_eq, mem_union, mem_union, mem_singleton] at hb_ext
          rcases hb_ext with (hbA | hbB) | rfl
          · exact mem_insert_of_mem hbA
          · exact (Finset.disjoint_left.mp hDB' hb hbB).elim
          · exact mem_insert_self _ _
        have hge : A.card ≤ (apExt R' Q (Q.x i)).card := by
          rcases hSQ'.2.2.2 with ⟨_, hun2⟩ | ⟨_, _, hun3⟩
          · rw [hEq1, hEq2, hI'] at hun2
            have h1 := congrArg Finset.card hun2
            rw [card_union_of_disjoint hDB', card_sdiff_of_subset (subset_univ _), card_univ, hB13, apI_card] at h1; omega
          · rw [hEq1, hEq2, hEqN, hI'] at hun3
            have h1 := congrArg Finset.card hun3
            have hle := (card_union_le (apExt R' Q (Q.x i) ∪ B) {c}).trans (Nat.add_le_add_right (card_union_le _ _) _)
            rw [card_sdiff_of_subset (subset_univ _), card_univ, hB13, apI_card] at h1
            rw [card_singleton] at hle; omega
        exact ⟨hsub, hge⟩
      have hExt_D_lt : ∀ i : Fin 6, i ∈ apD R' Q → i.val < k.val → apExt R' Q (Q.x i) = A := by
        intro i hi hilt
        obtain ⟨hsub, hge⟩ := hExt_D_sub i hi (fun h => by rw [h] at hilt; omega)
        have hcNot : c ∉ apExt R' Q (Q.x i) := by
          have hd := hdisjQ i hi k (mem_inter.mp hkM).2 hilt
          rw [hqk, hc_eq] at hd; exact Finset.disjoint_right.mp hd (mem_singleton_self c)
        have hsubA : apExt R' Q (Q.x i) ⊆ A := fun b hb => (mem_insert.mp (hsub hb)).resolve_left (fun h => hcNot (h ▸ hb))
        exact eq_of_subset_of_card_le hsubA hge
      have hExt_E_gt : ∀ j : Fin 6, j ∈ apE R' Q → k.val < j.val → apExt R' Q (Q.x j) = B := by
        intro j hj hklt
        obtain ⟨hjPos, hR5⟩ := (mem_filter.mp hj).2
        let Q' := apRevSuffix Q j hjPos hR5
        have hI' : apI Q' = apI Q := apI_revSuffix Q j hjPos hR5
        have h0' : Q'.x ⟨0, by decide⟩ = Q.x ⟨0, by decide⟩ := by dsimp only [Q', apRevSuffix, apRev, apRevPrefix]; rw [dite_eq_right (by omega)]
        have h5' : Q'.x ⟨5, by decide⟩ = Q.x j := by
          dsimp only [Q', apRevSuffix, apRev, apRevPrefix]; rw [dite_eq_left (by omega)]
          congr 1; apply Fin.ext; dsimp only; have := j.isLt; omega
        have hqk' : Q'.x k = none := by
          dsimp only [Q', apRevSuffix, apRev, apRevPrefix]; rw [dite_eq_right (by omega)]
          convert hqk using 2 <;> exact Fin.ext (by dsimp only; omega)
        have hSQ' := hQ_struct Q' k hk_pos hk_lt hqk'
        have hEq1 : apExt R' Q' (Q'.x ⟨0, by decide⟩) = A := by rw [h0']; simp [apExt, hI', A]
        have hEq2 : apExt R' Q' (Q'.x ⟨5, by decide⟩) = apExt R' Q (Q.x j) := by rw [h5']; simp [apExt, hI']
        have hEqN : apExt R' Q' none = {c} := by rw [← hc_eq]; simp [apExt, hI']
        have hDA' : Disjoint A (apExt R' Q (Q.x j)) := hEq1 ▸ hEq2 ▸ hSQ'.2.2.1
        have hcNot : c ∉ apExt R' Q (Q.x j) := by
          have hd := hdisjQ k (mem_inter.mp hkM).1 j hj hklt
          rw [hqk, hc_eq] at hd; exact Finset.disjoint_left.mp hd (mem_singleton_self c)
        have hsubB : apExt R' Q (Q.x j) ⊆ B := by
          intro b hb
          have hb_ext : b ∈ univ \ apI Q := (mem_filter.mp hb).1
          rw [← hcom_part.2.2, hc_eq, mem_union, mem_union, mem_singleton] at hb_ext
          rcases hb_ext with (hbA | hbB) | rfl
          · exact (Finset.disjoint_right.mp hDA' hb hbA).elim
          · exact hbB
          · exact (hcNot hb).elim
        have hge : B.card ≤ (apExt R' Q (Q.x j)).card := by
          rcases hSQ'.2.2.2 with ⟨_, hun2⟩ | ⟨_, _, hun3⟩
          · rw [hEq1, hEq2, hI'] at hun2
            have h1 := congrArg Finset.card hun2
            rw [card_union_of_disjoint hDA', card_sdiff_of_subset (subset_univ _), card_univ, hB13, apI_card] at h1; omega
          · rw [hEq1, hEq2, hEqN, hI'] at hun3
            have h1 := congrArg Finset.card hun3
            have hle := (card_union_le (A ∪ apExt R' Q (Q.x j)) {c}).trans (Nat.add_le_add_right (card_union_le _ _) _)
            rw [card_sdiff_of_subset (subset_univ _), card_univ, hB13, apI_card] at h1
            rw [card_singleton] at hle; omega
        exact eq_of_subset_of_card_le hsubB hge
      -- Prove `D(Q) = {0..k}` and `E(Q) = {k..5}`!
      have hE_ge_k : ∀ j ∈ apE R' Q, k.val ≤ j.val := by
        by_contra hnot; push Not at hnot
        obtain ⟨j_ex, hj_ex, hj_lt⟩ := hnot
        let j0 := (apE R' Q).min' ⟨j_ex, hj_ex⟩
        have hj0E : j0 ∈ apE R' Q := min'_mem _ _
        have hj0_lt : j0.val < k.val := lt_of_le_of_lt (min'_le _ j_ex hj_ex) hj_lt
        have hj0_pos : 0 < j0.val := (mem_filter.mp hj0E).2.1
        have hj0_pred_D : (⟨j0.val - 1, by omega⟩ : Fin 6) ∈ apD R' Q := by
          have hm : (⟨j0.val - 1, by omega⟩ : Fin 6) ∈ apD R' Q ∪ apE R' Q := by rw [hSQ.1]; exact mem_univ _
          refine (mem_union.mp hm).resolve_right fun h => ?_
          have := min'_le (apE R' Q) ⟨j0.val - 1, by omega⟩ h; simp only [Fin.le_iff_val_le_val] at this; omega
        have hExt_pred : apExt R' Q (Q.x ⟨j0.val - 1, by omega⟩) = A := hExt_D_lt _ hj0_pred_D (by dsimp only; omega)
        -- Split on whether `k + 1 ∈ D(Q)` or `k + 1 ∈ E(Q)`!
        have hk1_mem : (⟨k.val + 1, by omega⟩ : Fin 6) ∈ apD R' Q ∪ apE R' Q := by rw [hSQ.1]; exact mem_univ _
        rcases mem_union.mp hk1_mem with hk1D | hk1E
        · -- `k + 1 ∈ D(Q)`: reverse `0..(k+1)` so `Q.x (j0-1) ∈ E(Q')` -> `Disjoint A (Ext(Q.x (k+1)))`, impossible!
          obtain ⟨hk1Lt, hR0⟩ := (mem_filter.mp hk1D).2
          have hk1_lt5 : k.val + 1 < 5 := hk1Lt
          let Q' := apRevPrefix Q ⟨k.val + 1, by omega⟩ hk1Lt hR0
          have hI' : apI Q' = apI Q := apI_revPrefix Q _ hk1Lt hR0
          let pos : Fin 6 := ⟨k.val + 1 - (j0.val - 1), by omega⟩
          have hpos_E : pos ∈ apE R' Q' := by
            refine mem_filter.mpr ⟨mem_univ _, by dsimp only [pos]; omega, ?_⟩
            have h5' : Q'.x ⟨5, by decide⟩ = Q.x ⟨5, by decide⟩ := by dsimp only [Q', apRevPrefix]; rw [dite_eq_right (by omega)]
            have hy' : Q'.y ⟨pos.val - 1, by omega⟩ = Q.y ⟨j0.val - 1, by omega⟩ := by
              dsimp only [Q', apRevPrefix, pos]; rw [dite_eq_left (by omega)]; congr 1; exact Fin.ext (by dsimp only; omega)
            rw [h5', hy']; exact (mem_filter.mp hj0E).2.2
          have hpos_x : Q'.x pos = Q.x ⟨j0.val - 1, by omega⟩ := by
            dsimp only [Q', apRevPrefix, pos]; rw [dite_eq_left (by omega)]; congr 1; exact Fin.ext (by dsimp only; omega)
          have h0'_x : Q'.x ⟨0, by decide⟩ = Q.x ⟨k.val + 1, by omega⟩ := by
            dsimp only [Q', apRevPrefix]; rw [dite_eq_left (Nat.zero_le _)]; exact congrArg Q.x (Fin.ext (by simp))
          have h0D' : (⟨0, by decide⟩ : Fin 6) ∈ apD R' Q' := mem_filter.mpr ⟨mem_univ _, by decide, Q'.hL ⟨0, by decide⟩⟩
          have hd := apDisjoint_ext Q' (fun Q'' _ w hw h0 h5 => hnoClose5 Q'' w hw h0 h5) h0D' hpos_E (by dsimp only [pos]; omega)
          have hEq1 : apExt R' Q' (Q'.x ⟨0, by decide⟩) = apExt R' Q (Q.x ⟨k.val + 1, by omega⟩) := by rw [h0'_x]; simp [apExt, hI']
          have hEq2 : apExt R' Q' (Q'.x pos) = A := by
            rw [hpos_x, show apExt R' Q' (Q.x ⟨j0.val - 1, by omega⟩) = apExt R' Q (Q.x ⟨j0.val - 1, by omega⟩) by simp [apExt, hI'], hExt_pred]
          rw [hEq1, hEq2] at hd
          obtain ⟨hsub, hge⟩ := hExt_D_sub ⟨k.val + 1, by omega⟩ hk1D (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)
          have hsub_c : apExt R' Q (Q.x ⟨k.val + 1, by omega⟩) ⊆ {c} := fun b hb =>
            mem_singleton.mpr ((mem_insert.mp (hsub hb)).resolve_right (Finset.disjoint_left.mp hd hb))
          have hle1 : (apExt R' Q (Q.x ⟨k.val + 1, by omega⟩)).card ≤ 1 := (card_le_card hsub_c).trans (le_of_eq (card_singleton c))
          omega
        · -- `k + 1 ∈ E(Q)` (`Ext(Q.x (k+1)) = B`): reverse `j0..5` so `Q.x (k+1) ∈ D(Q')`, making `Ext(Q.x j0)` disjoint from `A` and `B`!
          have hExt_k1 : apExt R' Q (Q.x ⟨k.val + 1, by omega⟩) = B := hExt_E_gt _ hk1E (by dsimp only; omega)
          obtain ⟨hj0Pos, hR5⟩ := (mem_filter.mp hj0E).2
          let Q' := apRevSuffix Q j0 hj0Pos hR5
          have hI' : apI Q' = apI Q := apI_revSuffix Q j0 hj0Pos hR5
          let pos : Fin 6 := ⟨j0.val + 5 - (k.val + 1), by omega⟩
          have hpos_x : Q'.x pos = Q.x ⟨k.val + 1, by omega⟩ := by
            dsimp only [Q', apRevSuffix, apRev, apRevPrefix, pos]
            rw [dite_eq_left (by omega)]; congr 1; exact Fin.ext (by dsimp only; omega)
          have hpos_D : pos ∈ apD R' Q' := by
            refine mem_filter.mpr ⟨mem_univ _, by dsimp only [pos]; omega, ?_⟩
            have h0' : Q'.x ⟨0, by decide⟩ = Q.x ⟨0, by decide⟩ := by dsimp only [Q', apRevSuffix, apRev, apRevPrefix]; rw [dite_eq_right (by omega)]
            have hy' : Q'.y ⟨pos.val, by dsimp only [pos]; omega⟩ = Q.y ⟨k.val, hk_lt⟩ := by
              dsimp only [Q', apRevSuffix, apRev, apRevPrefix, pos]
              rw [dite_eq_left (by omega)]; congr 1; exact Fin.ext (by dsimp only; omega)
            rw [h0', hy']; exact (mem_filter.mp (mem_inter.mp hkM).1).2.2
          have h5'_x : Q'.x ⟨5, by decide⟩ = Q.x j0 := by
            dsimp only [Q', apRevSuffix, apRev, apRevPrefix]; rw [dite_eq_left (by omega)]
            congr 1; apply Fin.ext; dsimp only; omega
          have h5E' : (⟨5, by decide⟩ : Fin 6) ∈ apE R' Q' := mem_filter.mpr ⟨mem_univ _, by decide, Q'.hR ⟨4, by decide⟩⟩
          have hdB := apDisjoint_ext Q' (fun Q'' _ w hw h0 h5 => hnoClose5 Q'' w hw h0 h5) hpos_D h5E' (by dsimp only [pos]; omega)
          rw [hpos_x, h5'_x, show apExt R' Q' (Q.x ⟨k.val + 1, by omega⟩) = B by simp [apExt, hI', ← hExt_k1],
              show apExt R' Q' (Q.x j0) = apExt R' Q (Q.x j0) by simp [apExt, hI']] at hdB
          have hdA : Disjoint A (apExt R' Q (Q.x j0)) := hdisjQ _ h0D j0 hj0E (by dsimp only; omega)
          have hsub_c : apExt R' Q (Q.x j0) ⊆ {c} := by
            intro b hb
            have hb_ext : b ∈ univ \ apI Q := (mem_filter.mp hb).1
            rw [← hcom_part.2.2, hc_eq, mem_union, mem_union] at hb_ext
            rcases hb_ext with (hbA | hbB) | hbc
            · exact (Finset.disjoint_right.mp hdA hb hbA).elim
            · exact (Finset.disjoint_right.mp hdB hb hbB).elim
            · exact hbc
          have hge2 : 2 ≤ (apExt R' Q (Q.x j0)).card := by
            cases hxj : Q.x j0 with
            | none => have := congrArg Fin.val (Q.hx (hxj.trans hqk.symm)); omega
            | some a => exact hExt_ord Q a
          have hle1 : (apExt R' Q (Q.x j0)).card ≤ 1 := (card_le_card hsub_c).trans (le_of_eq (card_singleton c))
          omega
      -- Symmetrically prove `∀ i ∈ apD R' Q, i.val ≤ k.val`!
      have hD_le_k : ∀ i ∈ apD R' Q, i.val ≤ k.val := by
        by_contra hnot; push Not at hnot
        obtain ⟨i_ex, hi_ex, hi_gt⟩ := hnot
        -- Every `t > k` is in `E(Q)`? No, take `i` MAX in `D(Q)` with `k < i`!
        let i0 := (apD R' Q).max' ⟨i_ex, hi_ex⟩
        have hi0D : i0 ∈ apD R' Q := max'_mem _ _
        have hi0_gt : k.val < i0.val := lt_of_lt_of_le hi_gt (le_max' _ i_ex hi_ex)
        have hi0_lt5 : i0.val < 5 := (mem_filter.mp hi0D).2.1
        have hi0_succ_E : (⟨i0.val + 1, by omega⟩ : Fin 6) ∈ apE R' Q := by
          have hm : (⟨i0.val + 1, by omega⟩ : Fin 6) ∈ apD R' Q ∪ apE R' Q := by rw [hSQ.1]; exact mem_univ _
          refine (mem_union.mp hm).resolve_left fun h => ?_
          have := le_max' (apD R' Q) ⟨i0.val + 1, by omega⟩ h; simp only [Fin.le_iff_val_le_val] at this; omega
        have hExt_succ : apExt R' Q (Q.x ⟨i0.val + 1, by omega⟩) = B := hExt_E_gt _ hi0_succ_E (by dsimp only; omega)
        -- Reverse `0..i0`? Wait: `k - 1 < k`, so `k - 1 ∈ D(Q)` (`Ext(Q.x (k-1)) = A`)!
        have hkm1_D : (⟨k.val - 1, by omega⟩ : Fin 6) ∈ apD R' Q := by
          have hm : (⟨k.val - 1, by omega⟩ : Fin 6) ∈ apD R' Q ∪ apE R' Q := by rw [hSQ.1]; exact mem_univ _
          exact (mem_union.mp hm).resolve_right fun h => by have := hE_ge_k _ h; dsimp only at this; omega
        have hExt_km1 : apExt R' Q (Q.x ⟨k.val - 1, by omega⟩) = A := hExt_D_lt _ hkm1_D (by dsimp only; omega)
        -- Reverse `0..i0` -> `Q.x (k-1)` sits right after `y_{k-1}` (which `Q.x 5` sees since `k ∈ E(Q)`!) -> `Q.x (k-1) ∈ E(Q')`!
        obtain ⟨hi0Lt, hR0⟩ := (mem_filter.mp hi0D).2
        let Q' := apRevPrefix Q i0 hi0Lt hR0
        have hI' : apI Q' = apI Q := apI_revPrefix Q i0 hi0Lt hR0
        let pos : Fin 6 := ⟨i0.val - (k.val - 1), by omega⟩
        have hpos_x : Q'.x pos = Q.x ⟨k.val - 1, by omega⟩ := by
          dsimp only [Q', apRevPrefix, pos]; rw [dite_eq_left (by omega)]; congr 1; exact Fin.ext (by dsimp only; omega)
        have hpos_E : pos ∈ apE R' Q' := by
          refine mem_filter.mpr ⟨mem_univ _, by dsimp only [pos]; omega, ?_⟩
          have h5' : Q'.x ⟨5, by decide⟩ = Q.x ⟨5, by decide⟩ := by dsimp only [Q', apRevPrefix]; rw [dite_eq_right (by omega)]
          have hy' : Q'.y ⟨pos.val - 1, by omega⟩ = Q.y ⟨k.val - 1, by omega⟩ := by
            dsimp only [Q', apRevPrefix, pos]; rw [dite_eq_left (by omega)]; congr 1; exact Fin.ext (by dsimp only; omega)
          rw [h5', hy']; exact (mem_filter.mp (mem_inter.mp hkM).2).2.2
        have h0'_x : Q'.x ⟨0, by decide⟩ = Q.x i0 := by
          dsimp only [Q', apRevPrefix]; rw [dite_eq_left (Nat.zero_le _)]; exact congrArg Q.x (Fin.ext (by simp))
        have h0D' : (⟨0, by decide⟩ : Fin 6) ∈ apD R' Q' := mem_filter.mpr ⟨mem_univ _, by decide, Q'.hL ⟨0, by decide⟩⟩
        have hd := apDisjoint_ext Q' (fun Q'' _ w hw h0 h5 => hnoClose5 Q'' w hw h0 h5) h0D' hpos_E (by dsimp only [pos]; omega)
        rw [h0'_x, hpos_x, show apExt R' Q' (Q.x i0) = apExt R' Q (Q.x i0) by simp [apExt, hI'],
            show apExt R' Q' (Q.x ⟨k.val - 1, by omega⟩) = A by simp [apExt, hI', ← hExt_km1]] at hd
        obtain ⟨hsub, hge⟩ := hExt_D_sub i0 hi0D (fun h => by rw [h] at hi0_gt; omega)
        have hsub_c : apExt R' Q (Q.x i0) ⊆ {c} := fun b hb =>
          mem_singleton.mpr ((mem_insert.mp (hsub hb)).resolve_right (Finset.disjoint_left.mp hd hb))
        have hle1 : (apExt R' Q (Q.x i0)).card ≤ 1 := (card_le_card hsub_c).trans (le_of_eq (card_singleton c))
        omega
      -- Now `D(Q) = {0..k}` (`k + 1` elements) and `E(Q) = {k..5}` (`6 - k` elements), so `|A| = 6 - k` and `|B| = k + 1`!
      have hDQ_eq : ∀ i : Fin 6, i ∈ apD R' Q ↔ i.val ≤ k.val := fun i =>
        ⟨hD_le_k i, fun h => by
          by_cases hik : i = k
          · exact hik ▸ (mem_inter.mp hkM).1
          · have hm : i ∈ apD R' Q ∪ apE R' Q := by rw [hSQ.1]; exact mem_univ _
            exact (mem_union.mp hm).resolve_right fun hE => by have := hE_ge_k i hE; have := Fin.val_ne_of_ne hik; omega⟩
      have hEQ_eq : ∀ j : Fin 6, j ∈ apE R' Q ↔ k.val ≤ j.val := fun j =>
        ⟨hE_ge_k j, fun h => by
          by_cases hjk : j = k
          · exact hjk ▸ (mem_inter.mp hkM).2
          · have hm : j ∈ apD R' Q ∪ apE R' Q := by rw [hSQ.1]; exact mem_univ _
            exact (mem_union.mp hm).resolve_left fun hD => by have := hD_le_k j hD; have := Fin.val_ne_of_ne hjk; omega⟩
      -- Identify every ordinary row `Q.x i`: for `i < k`, `F(x_i) = A ∪ {y_0..y_k}`; for `j > k`, `F(x_j) = B ∪ {y_{k-1}..y_4}`!
      let j1 : β := Q.y ⟨k.val - 1, by omega⟩
      let j2 : β := Q.y ⟨k.val, hk_lt⟩
      have hj12 : j1 ≠ j2 := fun h => by have := congrArg Fin.val (Q.hy h); dsimp only at this; omega
      let E1 : Finset β := A ∪ (univ.filter fun r : Fin 5 => r.val < k.val - 1).image Q.y
      let E2 : Finset β := B ∪ (univ.filter fun r : Fin 5 => k.val < r.val).image Q.y
      have hDQ_card : (apD R' Q).card = k.val + 1 := by
        have hEq : apD R' Q = univ.filter fun i : Fin 6 => i.val ≤ k.val := by ext i; simp [hDQ_eq]
        rw [hEq, card_fin_filter_le 6 k.val k.isLt]
      have hEQ_card : (apE R' Q).card = 6 - k.val := by
        have hEq : apE R' Q = univ.filter fun j : Fin 6 => k.val ≤ j.val := by ext j; simp [hEQ_eq]
        rw [hEq, card_fin_filter_ge 6 k.val (by omega)]
      have hA_card : A.card = 6 - k.val := by
        have hDadd := apD_card_add_ext R' Q
        have h0_deg : (univ.filter (R' (Q.x ⟨0, by decide⟩))).card = 7 := by
          cases h0 : Q.x ⟨0, by decide⟩ with
          | none => have := congrArg Fin.val (Q.hx (h0.trans hqk.symm)); dsimp only at this; omega
          | some a => exact hF_card a
        dsimp only [A]; omega
      have hB_card : B.card = k.val + 1 := by omega
      have hE1_card : E1.card = 5 := by
        have hd : Disjoint A ((univ.filter fun r : Fin 5 => r.val < k.val - 1).image Q.y) := by
          rw [Finset.disjoint_left]; intro b hA hI; obtain ⟨r, _, rfl⟩ := mem_image.mp hI
          exact (mem_sdiff.mp (mem_filter.mp hA).1).2 (mem_image.mpr ⟨r, mem_univ _, rfl⟩)
        rw [card_union_of_disjoint hd, card_image_of_injective _ Q.hy, card_fin_filter_lt 5 (k.val - 1) (by omega), hA_card]; omega
      have hE2_card : E2.card = 5 := by
        have hd : Disjoint B ((univ.filter fun r : Fin 5 => k.val < r.val).image Q.y) := by
          rw [Finset.disjoint_left]; intro b hB hI; obtain ⟨r, _, rfl⟩ := mem_image.mp hI
          exact (mem_sdiff.mp (mem_filter.mp hB).1).2 (mem_image.mpr ⟨r, mem_univ _, rfl⟩)
        have hgt_eq : (univ.filter fun r : Fin 5 => k.val < r.val) = univ.filter fun r : Fin 5 => k.val + 1 ≤ r.val := by
          ext r; simp only [mem_filter, mem_univ, true_and]; omega
        rw [card_union_of_disjoint hd, card_image_of_injective _ Q.hy, hgt_eq, card_fin_filter_ge 5 (k.val + 1) (by omega), hB_card]; omega
      have hDE12 : Disjoint E1 E2 := by
        rw [Finset.disjoint_left]; intro b h1 h2
        rcases mem_union.mp h1 with hA | hI1 <;> rcases mem_union.mp h2 with hB | hI2
        · exact Finset.disjoint_left.mp hSQ.2.2.1 hA hB
        · obtain ⟨r, _, rfl⟩ := mem_image.mp hI2; exact (mem_sdiff.mp (mem_filter.mp hA).1).2 (mem_image.mpr ⟨r, mem_univ _, rfl⟩)
        · obtain ⟨r, _, rfl⟩ := mem_image.mp hI1; exact (mem_sdiff.mp (mem_filter.mp hB).1).2 (mem_image.mpr ⟨r, mem_univ _, rfl⟩)
        · obtain ⟨r1, hr1, rfl⟩ := mem_image.mp hI1; obtain ⟨r2, hr2, heq⟩ := mem_image.mp hI2
          have hv := congrArg Fin.val (Q.hy heq); have := (mem_filter.mp hr1).2; have := (mem_filter.mp hr2).2; omega
      have hj1E1 : j1 ∉ E1 := by
        simp only [E1, mem_union, mem_image, mem_filter, mem_univ, true_and, not_or, not_exists, not_and]
        exact ⟨fun h => (mem_sdiff.mp (mem_filter.mp h).1).2 (mem_image.mpr ⟨⟨k.val - 1, by omega⟩, mem_univ _, rfl⟩),
          fun r hr heq => by have := congrArg Fin.val (Q.hy heq); dsimp only at this; omega⟩
      have hj2E1 : j2 ∉ E1 := by
        simp only [E1, mem_union, mem_image, mem_filter, mem_univ, true_and, not_or, not_exists, not_and]
        exact ⟨fun h => (mem_sdiff.mp (mem_filter.mp h).1).2 (mem_image.mpr ⟨⟨k.val, hk_lt⟩, mem_univ _, rfl⟩),
          fun r hr heq => by have := congrArg Fin.val (Q.hy heq); dsimp only at this; omega⟩
      have hj1E2 : j1 ∉ E2 := by
        simp only [E2, mem_union, mem_image, mem_filter, mem_univ, true_and, not_or, not_exists, not_and]
        exact ⟨fun h => (mem_sdiff.mp (mem_filter.mp h).1).2 (mem_image.mpr ⟨⟨k.val - 1, by omega⟩, mem_univ _, rfl⟩),
          fun r hr heq => by have := congrArg Fin.val (Q.hy heq); dsimp only at this; omega⟩
      have hj2E2 : j2 ∉ E2 := by
        simp only [E2, mem_union, mem_image, mem_filter, mem_univ, true_and, not_or, not_exists, not_and]
        exact ⟨fun h => (mem_sdiff.mp (mem_filter.mp h).1).2 (mem_image.mpr ⟨⟨k.val, hk_lt⟩, mem_univ _, rfl⟩),
          fun r hr heq => by have := congrArg Fin.val (Q.hy heq); dsimp only at this; omega⟩
      -- Map `i < k` to `X1 : Finset α` and `j > k` to `X2 : Finset α`!
      have hQ_surj : Function.Surjective Q.x :=
        (Finite.injective_iff_surjective_of_equiv ((Fintype.equivFinOfCardEq (by rw [Fintype.card_option, hA5])).symm)).mp Q.hx
      let X1 : Finset α := univ.filter fun a => ∃ i : Fin 6, i.val < k.val ∧ Q.x i = some a
      let X2 : Finset α := univ.filter fun a => ∃ j : Fin 6, k.val < j.val ∧ Q.x j = some a
      have hDX : Disjoint X1 X2 := by
        rw [Finset.disjoint_left]; intro a h1 h2
        obtain ⟨i, hi, hqi⟩ := (mem_filter.mp h1).2
        obtain ⟨j, hj, hqj⟩ := (mem_filter.mp h2).2
        have := congrArg Fin.val (Q.hx (hqi.trans hqj.symm)); omega
      have hUX : X1 ∪ X2 = univ := by
        ext a; simp only [X1, X2, mem_union, mem_filter, mem_univ, true_and, iff_true]
        obtain ⟨i, hi⟩ := hQ_surj (some a)
        have hne : i.val ≠ k.val := fun h => by
          have := Fin.ext h; rw [this, hqk] at hi; cases hi
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact Or.inl ⟨i, hlt, hi⟩
        · exact Or.inr ⟨i, hgt, hi⟩
      have hX1_card : X1.card = k.val := by
        have h1 : X1.card = (univ.filter fun i : Fin 6 => i.val < k.val).card := by
          refine card_bij (fun a ha => (mem_filter.mp ha).2.choose) ?_ ?_ ?_
          · intro a ha; exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ha).2.choose_spec.1⟩
          · intro a1 h1 a2 h2 heq
            have e1 := (mem_filter.mp h1).2.choose_spec.2
            have e2 := (mem_filter.mp h2).2.choose_spec.2
            rw [heq] at e1; exact Option.some.inj (e1.symm.trans e2)
          · intro i hi
            have hilt : i.val < k.val := (mem_filter.mp hi).2
            cases hqi : Q.x i with
            | none => have := congrArg Fin.val (Q.hx (hqi.trans hqk.symm)); omega
            | some a =>
                have ha : a ∈ X1 := mem_filter.mpr ⟨mem_univ _, i, hilt, hqi⟩
                refine ⟨a, ha, ?_⟩
                exact Q.hx ((mem_filter.mp ha).2.choose_spec.2.trans hqi.symm)
        rw [h1, card_fin_filter_lt 6 k.val (by omega)]
      have hX2_card : X2.card = 5 - k.val := by
        have hsum := card_union_of_disjoint hDX
        rw [hUX, card_univ, hA5, hX1_card] at hsum; omega
      -- Now prove `F a = insert j1 (insert j2 E1)` for `a ∈ X1`, and `F a = insert j1 (insert j2 E2)` for `a ∈ X2`!
      have hF1 : ∀ a ∈ X1, F a = insert j1 (insert j2 E1) := by
        intro a ha
        obtain ⟨i, hilt, hqi⟩ := (mem_filter.mp ha).2
        have hiD : i ∈ apD R' Q := (hDQ_eq i).mpr (by omega)
        obtain ⟨hiLt, hR0⟩ := (mem_filter.mp hiD).2
        let Q' := apRevPrefix Q i hiLt hR0
        have hI' : apI Q' = apI Q := apI_revPrefix Q i hiLt hR0
        have h0' : Q'.x ⟨0, by decide⟩ = some a := by
          dsimp only [Q', apRevPrefix]; rw [dite_eq_left (Nat.zero_le _)]; exact (congrArg Q.x (Fin.ext (by simp))).trans hqi
        have h5' : Q'.x ⟨5, by decide⟩ = Q.x ⟨5, by decide⟩ := by dsimp only [Q', apRevPrefix]; rw [dite_eq_right (by omega)]
        have hqk' : Q'.x k = none := by dsimp only [Q', apRevPrefix]; rw [dite_eq_right (by omega)]; exact hqk
        have hSQ' := hQ_struct Q' k hk_pos hk_lt hqk'
        have hExt0' : apExt R' Q' (Q'.x ⟨0, by decide⟩) = A := by
          rw [h0', ← hqi, show apExt R' Q' (Q.x i) = apExt R' Q (Q.x i) by simp [apExt, hI'], hExt_D_lt i hiD hilt]
        have hExt5' : apExt R' Q' (Q'.x ⟨5, by decide⟩) = B := by rw [h5']; simp [apExt, hI', B]
        -- Since `|A| + |B| = 7 < 8`, `Q'` MUST also be in the common-`k` case (`k ∈ D(Q') ∩ E(Q')`), and `y_0..y_k` are preserved as a set!
        have hkM' : k ∈ apD R' Q' ∩ apE R' Q' := by
          rcases hSQ'.2.2.2 with ⟨_, hun2⟩ | ⟨hMeq, _, _⟩
          · exfalso; rw [hExt0', hExt5', hI'] at hun2
            have h1 := congrArg Finset.card hun2
            rw [card_union_of_disjoint hSQ.2.2.1, card_sdiff_of_subset (subset_univ _), card_univ, hB13, apI_card] at h1
            change A.card + B.card = 8 at h1; omega
          · rw [hMeq]; exact mem_singleton_self k
        -- Every `r : Fin 5` with `r.val ≤ k.val` has `r ∈ D(Q')` (otherwise `r ∈ E(Q')` with `r < k`, wait: `Q'` has the EXACT same `Q.y r` for `r ≥ i`, and reversed `0..i-1`!)
        -- Even faster: `Q'` has `k ∈ D(Q')`, `E(Q') ⊆ {k..5}` by the EXACT same argument? Let's check:
        -- For every `r : Fin 5` with `r.val > k.val`, `Q'.x (r+1) = Q.x (r+1)` has `Ext = B`, while `Q'.x 0` has `Ext = A`!
        -- Wait: we only need `∀ r : Fin 5, r.val ≤ k.val → R' (some a) (Q'.y r)`!
        -- Because `Q'` has `apE R' Q' ⊇ {k..5}`? Check: `Q'.x 5 = Q.x 5`, and for EVERY `r ≥ k` (`r ≥ i` since `i < k`), `Q'.y r = Q.y r`!
        -- So for EVERY `j ≥ k`, `j ∈ apE R' Q'` (since `Q'.y (j-1) = Q.y (j-1)` for `j > k`, and `k ∈ E(Q')` already!)!!
        have hEQ'_ge : ∀ j : Fin 6, k.val ≤ j.val → j ∈ apE R' Q' := by
          intro j hj
          by_cases hjk : j = k
          · exact hjk ▸ (mem_inter.mp hkM').2
          · refine mem_filter.mpr ⟨mem_univ _, by omega, ?_⟩
            rw [h5']
            have hy' : Q'.y ⟨j.val - 1, by omega⟩ = Q.y ⟨j.val - 1, by omega⟩ := by
              dsimp only [Q', apRevPrefix]; rw [dite_eq_right (by have := Fin.val_ne_of_ne hjk; omega)]
            rw [hy']; exact (mem_filter.mp ((hEQ_eq j).mpr hj)).2.2
        have hDQ'_le : ∀ r : Fin 5, r.val ≤ k.val → R' (some a) (Q'.y r) := by
          intro r hr
          by_cases hrk : r.val = k.val
          · have h1 : r = ⟨k.val, hk_lt⟩ := Fin.ext hrk
            rw [h1, ← h0']; exact (mem_filter.mp (mem_inter.mp hkM').1).2.2
          · -- Since `r < k`, `r` CANNOT be in `E(Q')`? Actually `|D(Q')| = 7 - |A| = k + 1`!
            -- And EVERY `j > k` is in `E(Q')` AND `j ≠ k`, so `j ∉ D(Q')` (since `D(Q') ∩ E(Q') ⊆ {k}`!)!
            -- Therefore `D(Q') ⊆ {0..k}`, which has size `k + 1 = |D(Q')|`, so `D(Q') = {0..k}`!!
            have hDsub : apD R' Q' ⊆ univ.filter fun t : Fin 6 => t.val ≤ k.val := by
              intro t ht; refine mem_filter.mpr ⟨mem_univ _, ?_⟩
              by_contra hgt
              have htE : t ∈ apE R' Q' := hEQ'_ge t (by omega)
              have hm := hSQ'.2.1 (mem_inter.mpr ⟨ht, htE⟩)
              rw [mem_singleton] at hm; rw [hm] at hgt; omega
            have hDcard' : (apD R' Q').card = k.val + 1 := by
              have h1 := apD_card_add_ext R' Q'
              rw [hExt0', h0', hF_card a, hA_card] at h1; omega
            have hDeq' := eq_of_subset_of_card_le hDsub (by rw [card_fin_filter_le 6 k.val k.isLt, hDcard'])
            have hrD : (⟨r.val, by omega⟩ : Fin 6) ∈ apD R' Q' := by
              rw [hDeq']; exact mem_filter.mpr ⟨mem_univ _, by dsimp only; omega⟩
            obtain ⟨_, hR⟩ := (mem_filter.mp hrD).2
            rw [h0'] at hR; exact hR
        have hsub : insert j1 (insert j2 E1) ⊆ F a := by
          intro b hb
          have hmem : ∀ r : Fin 5, r.val ≤ k.val → Q.y r ∈ F a := fun r hr => by
            by_cases hlt : r.val < i.val
            · have hQ := hDQ'_le ⟨i.val - 1 - r.val, by omega⟩ (by dsimp only; omega)
              dsimp only [Q', apRevPrefix] at hQ; rw [dite_eq_left (by omega)] at hQ
              have hidx : (⟨i.val - 1 - (i.val - 1 - r.val), by omega⟩ : Fin 5) = r := Fin.ext (by dsimp only; omega)
              rw [hidx] at hQ; exact hQ
            · have hQ := hDQ'_le r hr
              dsimp only [Q', apRevPrefix] at hQ; rw [dite_eq_right hlt] at hQ; exact hQ
          rcases mem_insert.mp hb with rfl | hb'
          · exact hmem ⟨k.val - 1, by omega⟩ (by dsimp only; omega)
          · rcases mem_insert.mp hb' with rfl | hb1
            · exact hmem ⟨k.val, hk_lt⟩ (by dsimp only; omega)
            · rcases mem_union.mp hb1 with hbA | hbI
              · rw [← hExt0', h0'] at hbA; exact (mem_filter.mp hbA).2
              · obtain ⟨r, hr, rfl⟩ := mem_image.mp hbI; exact hmem r (by have := (mem_filter.mp hr).2; omega)
        exact (eq_of_subset_of_card_le hsub (by
          rw [card_insert_of_notMem (by simp [hj12, hj1E1]), card_insert_of_notMem hj2E1, hE1_card, hF a])).symm
      have hF2 : ∀ a ∈ X2, F a = insert j1 (insert j2 E2) := by
        intro a ha
        obtain ⟨j, hklt, hqj⟩ := (mem_filter.mp ha).2
        have hjE : j ∈ apE R' Q := (hEQ_eq j).mpr (by omega)
        obtain ⟨hjPos, hR5⟩ := (mem_filter.mp hjE).2
        let Q' := apRevSuffix Q j hjPos hR5
        have hI' : apI Q' = apI Q := apI_revSuffix Q j hjPos hR5
        have h0' : Q'.x ⟨0, by decide⟩ = Q.x ⟨0, by decide⟩ := by dsimp only [Q', apRevSuffix, apRev, apRevPrefix]; rw [dite_eq_right (by omega)]
        have h5' : Q'.x ⟨5, by decide⟩ = some a := by
          dsimp only [Q', apRevSuffix, apRev, apRevPrefix]; rw [dite_eq_left (by omega)]
          exact (congrArg Q.x (Fin.ext (by dsimp only; have := j.isLt; omega))).trans hqj
        have hqk' : Q'.x k = none := by
          dsimp only [Q', apRevSuffix, apRev, apRevPrefix]; rw [dite_eq_right (by omega)]
          convert hqk using 2 <;> exact Fin.ext (by dsimp only; omega)
        have hSQ' := hQ_struct Q' k hk_pos hk_lt hqk'
        have hExt0' : apExt R' Q' (Q'.x ⟨0, by decide⟩) = A := by rw [h0']; simp [apExt, hI', A]
        have hExt5' : apExt R' Q' (Q'.x ⟨5, by decide⟩) = B := by
          rw [h5', ← hqj, show apExt R' Q' (Q.x j) = apExt R' Q (Q.x j) by simp [apExt, hI'], hExt_E_gt j hjE hklt]
        have hkM' : k ∈ apD R' Q' ∩ apE R' Q' := by
          rcases hSQ'.2.2.2 with ⟨_, hun2⟩ | ⟨hMeq, _, _⟩
          · exfalso; rw [hExt0', hExt5', hI'] at hun2
            have h1 := congrArg Finset.card hun2
            rw [card_union_of_disjoint hSQ.2.2.1, card_sdiff_of_subset (subset_univ _), card_univ, hB13, apI_card] at h1
            change A.card + B.card = 8 at h1; omega
          · rw [hMeq]; exact mem_singleton_self k
        have hDQ'_le_k : ∀ i : Fin 6, i.val ≤ k.val → i ∈ apD R' Q' := by
          intro i hi
          by_cases hik : i = k
          · exact hik ▸ (mem_inter.mp hkM').1
          · refine mem_filter.mpr ⟨mem_univ _, by omega, ?_⟩
            rw [h0']
            have hy' : Q'.y ⟨i.val, by omega⟩ = Q.y ⟨i.val, by omega⟩ := by
              dsimp only [Q', apRevSuffix, apRev, apRevPrefix]; rw [dite_eq_right (by omega)]
              congr 1; exact Fin.ext (by dsimp only; omega)
            rw [hy']; exact (mem_filter.mp ((hDQ_eq i).mpr hi)).2.2
        have hEQ'_ge : ∀ r : Fin 5, k.val - 1 ≤ r.val → R' (some a) (Q'.y r) := by
          intro r hr
          have hEsub : apE R' Q' ⊆ univ.filter fun t : Fin 6 => k.val ≤ t.val := by
            intro t ht; refine mem_filter.mpr ⟨mem_univ _, ?_⟩
            by_contra hlt
            have htD : t ∈ apD R' Q' := hDQ'_le_k t (by omega)
            have hm := hSQ'.2.1 (mem_inter.mpr ⟨htD, ht⟩)
            rw [mem_singleton] at hm; rw [hm] at hlt; omega
          have hEcard' : (apE R' Q').card = 6 - k.val := by
            have h1 := apE_card_add_ext R' Q'
            rw [hExt5', h5', hF_card a, hB_card] at h1; omega
          have hEeq' := eq_of_subset_of_card_le hEsub (by rw [card_fin_filter_ge 6 k.val (by omega), hEcard'])
          have hrE : (⟨r.val + 1, by omega⟩ : Fin 6) ∈ apE R' Q' := by
            rw [hEeq']; exact mem_filter.mpr ⟨mem_univ _, by dsimp only; omega⟩
          obtain ⟨_, hR⟩ := (mem_filter.mp hrE).2
          rw [h5'] at hR; simpa using hR
        have hQy_ge : ∀ (r : Fin 5) (hr : j.val ≤ r.val), Q'.y r = Q.y ⟨j.val + 4 - r.val, by have := j.isLt; have := r.isLt; omega⟩ := by
          intro r hr; dsimp only [Q', apRevSuffix, apRev, apRevPrefix]
          rw [dite_eq_left (by have := r.isLt; omega)]; congr 1; exact Fin.ext (by dsimp only; have := r.isLt; have := j.isLt; omega)
        have hQy_lt : ∀ r : Fin 5, r.val < j.val → Q'.y r = Q.y r := by
          intro r hr; dsimp only [Q', apRevSuffix, apRev, apRevPrefix]
          rw [dite_eq_right (by have := r.isLt; omega)]; congr 1; exact Fin.ext (by dsimp only; have := r.isLt; omega)
        have hsub : insert j1 (insert j2 E2) ⊆ F a := by
          intro b hb
          have hmem : ∀ r : Fin 5, k.val - 1 ≤ r.val → Q.y r ∈ F a := fun r hr => by
            by_cases hlt : r.val < j.val
            · have hQ := hEQ'_ge r hr; rw [hQy_lt r hlt] at hQ; exact hQ
            · have hj5 := j.isLt
              have hQ := hEQ'_ge ⟨j.val + 4 - r.val, by have := r.isLt; omega⟩ (by dsimp only; have := r.isLt; omega)
              rw [hQy_ge ⟨j.val + 4 - r.val, by have := r.isLt; omega⟩ (by dsimp only; have := r.isLt; omega)] at hQ
              have hidx : (⟨j.val + 4 - (j.val + 4 - r.val), by have := r.isLt; omega⟩ : Fin 5) = r :=
                Fin.ext (by dsimp only; have := r.isLt; omega)
              rw [hidx] at hQ; exact hQ
          rcases mem_insert.mp hb with rfl | hb'
          · exact hmem ⟨k.val - 1, by omega⟩ (by dsimp only; omega)
          · rcases mem_insert.mp hb' with rfl | hb2
            · exact hmem ⟨k.val, hk_lt⟩ (by dsimp only; omega)
            · rcases mem_union.mp hb2 with hbB | hbI
              · rw [← hExt5', h5'] at hbB; exact (mem_filter.mp hbB).2
              · obtain ⟨r, hr, rfl⟩ := mem_image.mp hbI; exact hmem r (by have := (mem_filter.mp hr).2; omega)
        exact (eq_of_subset_of_card_le hsub (by
          rw [card_insert_of_notMem (by simp [hj12, hj1E2]), card_insert_of_notMem hj2E2, hE2_card, hF a])).symm
      -- One of `X1, X2` has size `≥ 3` (`k + (5 - k) = 5` and `1 ≤ k ≤ 4`)!
      by_cases hk3 : 3 ≤ k.val
      · exact clique7_of_two_overlap2 hA5 F hDX hUX (by omega) (by omega) hj12 hE1_card hE2_card hDE12
          hj1E1 hj2E1 hj1E2 hj2E2 hF1 hF2
      · exact clique7_of_two_overlap2 hA5 F hDX.symm (by rw [union_comm, hUX]) (by omega) (by omega) hj12
          hE2_card hE1_card hDE12.symm hj1E2 hj2E2 hj1E1 hj2E1 hF2 hF1

/-- Subbranch 1b: if NO `Q` with `apI Q = apI P` and `none` internal has `k ∈ D(Q) ∩ E(Q)`,
    then `F` splits into two `7`-sets meeting at a single label `z`. -/
private lemma endpoint_branch1b_disjoint [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (hA5 : Fintype.card α = 5) (hB13 : Fintype.card β = 13)
    (F : α → Finset β) (hF : ∀ i : α, (F i).card = 7)
    (S : Finset β) (hS : S.card = 6)
    (hnoC12 : ¬ HasBipCycle (optRel F S) 6)
    (P : AltPath6 (optRel F S) 5) (k0 : Fin 6) (hk1 : 0 < k0.val) (hk2 : k0.val < 5) (hknone : P.x k0 = none)
    (hcom : ∀ (Q : AltPath6 (optRel F S) 5) (k : Fin 6), apI Q = apI P → 0 < k.val → k.val < 5 →
      Q.x k = none → k ∉ apD (optRel F S) Q ∩ apE (optRel F S) Q) :
    ∃ (Y1 Y2 : Finset β) (z : β) (X1 X2 : Finset α),
      Y1.card = 6 ∧ Y2.card = 6 ∧ Disjoint Y1 Y2 ∧ z ∉ Y1 ∧ z ∉ Y2 ∧
      Disjoint X1 X2 ∧ X1 ∪ X2 = univ ∧ X1.Nonempty ∧ X2.Nonempty ∧
      (∀ i ∈ X1, F i = insert z Y1) ∧ (∀ i ∈ X2, F i = insert z Y2) := by
      let R' := optRel F S
      let I := apI P
      have hF_card : ∀ i : α, (univ.filter (R' (some i))).card = 7 := fun i => (optRel_card_some F S i).trans (hF i)
      have hnoClose5 : ∀ Q' : AltPath6 R' 5, ∀ w ∉ apI Q',
          R' (Q'.x ⟨0, by decide⟩) w → R' (Q'.x ⟨5, by decide⟩) w → False :=
        fun Q' w hw h0 h5 => hnoC12 (apClose Q' hw h0 h5)
      have hExt_ord : ∀ (Q' : AltPath6 R' 5) (a : α), 2 ≤ (apExt R' Q' (some a)).card := optRel_ext_ord hF
      have hExt_none : ∀ (Q' : AltPath6 R' 5), 1 ≤ (apExt R' Q' none).card := optRel_ext_none hS
      have hQ_struct := endpoint_branch1_struct hB13 F hF S hS hnoC12
      have hEmpty : ∀ (Q : AltPath6 R' 5) (k : Fin 6), apI Q = I → 0 < k.val → k.val < 5 → Q.x k = none →
          apD R' Q ∩ apE R' Q = ∅ ∧ apD R' Q ∪ apE R' Q = univ ∧
          Disjoint (apExt R' Q (Q.x ⟨0, by decide⟩)) (apExt R' Q (Q.x ⟨5, by decide⟩)) ∧
          apExt R' Q (Q.x ⟨0, by decide⟩) ∪ apExt R' Q (Q.x ⟨5, by decide⟩) = univ \ apI Q := by
        intro Q k hQI hk_p hk_l hqk
        have hS := hQ_struct Q k hk_p hk_l hqk
        rcases hS.2.2.2 with ⟨hE, hun2⟩ | ⟨hC, _, _⟩
        · exact ⟨hE, hS.1, hS.2.2.1, hun2⟩
        · exact (hcom Q k hQI hk_p hk_l hqk (hC ▸ mem_singleton_self k)).elim
      -- WLOG `k0 ∈ apD R' P` (if `k0 ∈ apE R' P`, replace `P` by `apRev P`!).
      have hExistsD : ∃ (P0 : AltPath6 R' 5) (k : Fin 6), apI P0 = I ∧ 0 < k.val ∧ k.val < 5 ∧
          P0.x k = none ∧ k ∈ apD R' P0 := by
        have hSP := hEmpty P k0 rfl hk1 hk2 hknone
        have hm : k0 ∈ apD R' P ∪ apE R' P := by rw [hSP.2.1]; exact mem_univ _
        rcases mem_union.mp hm with hD | hE
        · exact ⟨P, k0, rfl, hk1, hk2, hknone, hD⟩
        · refine ⟨apRev P, ⟨5 - k0.val, by omega⟩, apI_rev P, by dsimp only; omega, by dsimp only; omega, ?_, ?_⟩
          · dsimp only [apRev]; convert hknone using 2 <;> exact Fin.ext (by dsimp only; omega)
          · refine mem_filter.mpr ⟨mem_univ _, by dsimp only; omega, ?_⟩
            dsimp only [apRev]
            have h1 : (⟨5 - 0, by omega⟩ : Fin 6) = ⟨5, by decide⟩ := Fin.ext (by simp)
            have h2 : (⟨5 - 1 - (5 - k0.val), by omega⟩ : Fin 5) = ⟨k0.val - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
            rw [h1, h2]; exact (mem_filter.mp hE).2.2
      obtain ⟨P0, k, hP0I, hk_p, hk_l, hpk, hkD⟩ := hExistsD
      have hSP0 := hEmpty P0 k hP0I hk_p hk_l hpk
      let A := apExt R' P0 (P0.x ⟨0, by decide⟩)
      let B := apExt R' P0 (P0.x ⟨5, by decide⟩)
      -- Every ordinary `i ∈ D(P0)` has `Ext(P0.x i) = A`, every ordinary `j ∈ E(P0)` has `Ext(P0.x j) = B`, and `Ext(none) ⊆ A`!
      have hExt_D : ∀ i : Fin 6, i ∈ apD R' P0 → i ≠ k → apExt R' P0 (P0.x i) = A := by
        intro i hi hik
        obtain ⟨hiLt, hR0⟩ := (mem_filter.mp hi).2
        let Q' := apRevPrefix P0 i hiLt hR0
        have hI0 : apI Q' = apI P0 := apI_revPrefix P0 i hiLt hR0
        have hI' : apI Q' = I := hI0.trans hP0I
        have h0' : Q'.x ⟨0, by decide⟩ = P0.x i := by dsimp only [Q', apRevPrefix]; rw [dite_eq_left (Nat.zero_le _)]; exact congrArg P0.x (Fin.ext (by simp))
        have h5' : Q'.x ⟨5, by decide⟩ = P0.x ⟨5, by decide⟩ := by dsimp only [Q', apRevPrefix]; rw [dite_eq_right (by omega)]
        let k' : Fin 6 := if k.val ≤ i.val then ⟨i.val - k.val, by omega⟩ else k
        have hqk' : Q'.x k' = none := by
          dsimp only [Q', apRevPrefix, k']
          by_cases h : k.val ≤ i.val
          · rw [ite_eq_left h, dite_eq_left (by dsimp only; omega)]; convert hpk using 2 <;> exact Fin.ext (by dsimp only; omega)
          · rw [ite_eq_right h, dite_eq_right (by omega)]; exact hpk
        have hk'_pos : 0 < k'.val := by
          have := k.isLt; have := i.isLt; have := Fin.val_ne_of_ne hik
          dsimp only [k']; by_cases h : k.val ≤ i.val
          · rw [ite_eq_left h]; dsimp only; omega
          · rw [ite_eq_right h]; omega
        have hk'_lt : k'.val < 5 := by
          have := k.isLt; have := i.isLt
          dsimp only [k']; by_cases h : k.val ≤ i.val
          · rw [ite_eq_left h]; dsimp only; omega
          · rw [ite_eq_right h]; omega
        have hSQ' := hEmpty Q' k' hI' hk'_pos hk'_lt hqk'
        have hEq1 : apExt R' Q' (Q'.x ⟨0, by decide⟩) = apExt R' P0 (P0.x i) := by rw [h0']; simp [apExt, hI0]
        have hEq2 : apExt R' Q' (Q'.x ⟨5, by decide⟩) = B := by rw [h5']; simp [apExt, hI0, B]
        rw [hEq1, hEq2, hI0] at hSQ'
        ext b; have h1 := Finset.ext_iff.mp hSP0.2.2.2 b; have h2 := Finset.ext_iff.mp hSQ'.2.2.2 b
        simp only [mem_union] at h1 h2
        exact ⟨fun hb => (h1.mpr (h2.mp (Or.inl hb))).resolve_right (Finset.disjoint_left.mp hSQ'.2.2.1 hb),
               fun hb => (h2.mpr (h1.mp (Or.inl hb))).resolve_right (Finset.disjoint_left.mp hSP0.2.2.1 hb)⟩
      have hExt_E : ∀ j : Fin 6, j ∈ apE R' P0 → apExt R' P0 (P0.x j) = B := by
        intro j hj
        have hjk : j ≠ k := fun h => by
          have hm := mem_inter.mpr ⟨hkD, h ▸ hj⟩; rw [hSP0.1] at hm; exact notMem_empty _ hm
        obtain ⟨hjPos, hR5⟩ := (mem_filter.mp hj).2
        let Q' := apRevSuffix P0 j hjPos hR5
        have hI0 : apI Q' = apI P0 := apI_revSuffix P0 j hjPos hR5
        have hI' : apI Q' = I := hI0.trans hP0I
        have h0' : Q'.x ⟨0, by decide⟩ = P0.x ⟨0, by decide⟩ := by dsimp only [Q', apRevSuffix, apRev, apRevPrefix]; rw [dite_eq_right (by omega)]
        have h5' : Q'.x ⟨5, by decide⟩ = P0.x j := by
          dsimp only [Q', apRevSuffix, apRev, apRevPrefix]; rw [dite_eq_left (by omega)]
          congr 1; exact Fin.ext (by dsimp only; have := j.isLt; omega)
        let k' : Fin 6 := if hj_le : j.val ≤ k.val then ⟨j.val + 5 - k.val, by have := j.isLt; omega⟩ else k
        have hqk' : Q'.x k' = none := by
          dsimp only [Q', apRevSuffix, apRev, apRevPrefix, k']
          by_cases h : j.val ≤ k.val
          · rw [dite_eq_left h, dite_eq_left (by dsimp only; have := j.isLt; omega)]; convert hpk using 2 <;> exact Fin.ext (by dsimp only; omega)
          · rw [dite_eq_right h, dite_eq_right (by omega)]; convert hpk using 2 <;> exact Fin.ext (by dsimp only; omega)
        have hk'_pos : 0 < k'.val := by
          have := k.isLt; have := j.isLt; have := Fin.val_ne_of_ne hjk
          dsimp only [k']; by_cases h : j.val ≤ k.val
          · rw [dite_eq_left h]; dsimp only; omega
          · rw [dite_eq_right h]; omega
        have hk'_lt : k'.val < 5 := by
          have := k.isLt; have := j.isLt; have := Fin.val_ne_of_ne hjk
          dsimp only [k']; by_cases h : j.val ≤ k.val
          · rw [dite_eq_left h]; dsimp only; omega
          · rw [dite_eq_right h]; omega
        have hSQ' := hEmpty Q' k' hI' hk'_pos hk'_lt hqk'
        have hEq1 : apExt R' Q' (Q'.x ⟨0, by decide⟩) = A := by rw [h0']; simp [apExt, hI0, A]
        have hEq2 : apExt R' Q' (Q'.x ⟨5, by decide⟩) = apExt R' P0 (P0.x j) := by rw [h5']; simp [apExt, hI0]
        rw [hEq1, hEq2, hI0] at hSQ'
        ext b; have h1 := Finset.ext_iff.mp hSP0.2.2.2 b; have h2 := Finset.ext_iff.mp hSQ'.2.2.2 b
        simp only [mem_union] at h1 h2
        exact ⟨fun hb => (h1.mpr (h2.mp (Or.inr hb))).resolve_left (Finset.disjoint_right.mp hSQ'.2.2.1 hb),
               fun hb => (h2.mpr (h1.mp (Or.inr hb))).resolve_left (Finset.disjoint_right.mp hSP0.2.2.1 hb)⟩
      have hExt_k_sub : apExt R' P0 none ⊆ A := by
        have h5E : (⟨5, by decide⟩ : Fin 6) ∈ apE R' P0 := mem_filter.mpr ⟨mem_univ _, by decide, P0.hR ⟨4, by decide⟩⟩
        have hd := apDisjoint_ext P0 (fun Q' _ w hw h0 h5 => hnoClose5 Q' w hw h0 h5) hkD h5E (by dsimp only; omega)
        rw [hpk] at hd
        intro b hb
        have hb_ext : b ∈ univ \ apI P0 := (mem_filter.mp hb).1
        rw [← hSP0.2.2.2, mem_union] at hb_ext
        exact hb_ext.resolve_right (Finset.disjoint_left.mp hd hb)
      -- Monotonicity: EVERY `i ∈ D(P0)` satisfies `i < j` for EVERY `j ∈ E(P0)`!
      have hmono : ∀ i ∈ apD R' P0, ∀ j ∈ apE R' P0, i.val < j.val := by
        intro i hi j hj
        by_contra hnot
        have hne : i ≠ j := fun h => by have hm := mem_inter.mpr ⟨hi, h ▸ hj⟩; rw [hSP0.1] at hm; exact notMem_empty _ hm
        have hjlt : j.val < i.val := by have := Fin.val_ne_of_ne hne; omega
        let j0 := (apE R' P0).min' ⟨j, hj⟩
        have hj0E : j0 ∈ apE R' P0 := min'_mem _ _
        have hj0_lt : j0.val < i.val := lt_of_le_of_lt (min'_le _ j hj) hjlt
        have hj0_pos : 0 < j0.val := (mem_filter.mp hj0E).2.1
        have hj0_pred_D : (⟨j0.val - 1, by omega⟩ : Fin 6) ∈ apD R' P0 := by
          have hm : (⟨j0.val - 1, by omega⟩ : Fin 6) ∈ apD R' P0 ∪ apE R' P0 := by rw [hSP0.2.1]; exact mem_univ _
          refine (mem_union.mp hm).resolve_right fun h => ?_
          have := min'_le (apE R' P0) ⟨j0.val - 1, by omega⟩ h; simp only [Fin.le_iff_val_le_val] at this; omega
        by_cases hik : i = k
        · -- `j0 < k = i`: if `k + 1 ∈ D(P0)` use `revPrefix P0 (k+1)` (ordinary `k+1`); else `k + 1 ∈ E(P0)` (`Ext = B`), use `revSuffix P0 j0`!
          have hk1_mem : (⟨k.val + 1, by omega⟩ : Fin 6) ∈ apD R' P0 ∪ apE R' P0 := by rw [hSP0.2.1]; exact mem_univ _
          rcases mem_union.mp hk1_mem with hk1D | hk1E
          · obtain ⟨hk1Lt, hR0⟩ := (mem_filter.mp hk1D).2
            have hk1_lt5 : k.val + 1 < 5 := hk1Lt
            let Q' := apRevPrefix P0 ⟨k.val + 1, by omega⟩ hk1Lt hR0
            have hI0 : apI Q' = apI P0 := apI_revPrefix P0 _ hk1Lt hR0
            let pos : Fin 6 := ⟨k.val + 1 - (j0.val - 1), by omega⟩
            have hpos_x : Q'.x pos = P0.x ⟨j0.val - 1, by omega⟩ := by
              dsimp only [Q', apRevPrefix, pos]; rw [dite_eq_left (by omega)]; congr 1; exact Fin.ext (by dsimp only; omega)
            have hpos_E : pos ∈ apE R' Q' := by
              refine mem_filter.mpr ⟨mem_univ _, by dsimp only [pos]; omega, ?_⟩
              have h5' : Q'.x ⟨5, by decide⟩ = P0.x ⟨5, by decide⟩ := by dsimp only [Q', apRevPrefix]; rw [dite_eq_right (by omega)]
              have hy' : Q'.y ⟨pos.val - 1, by omega⟩ = P0.y ⟨j0.val - 1, by omega⟩ := by
                dsimp only [Q', apRevPrefix, pos]; rw [dite_eq_left (by omega)]; congr 1; exact Fin.ext (by dsimp only; omega)
              rw [h5', hy']; exact (mem_filter.mp hj0E).2.2
            have h0'_x : Q'.x ⟨0, by decide⟩ = P0.x ⟨k.val + 1, by omega⟩ := by
              dsimp only [Q', apRevPrefix]; rw [dite_eq_left (Nat.zero_le _)]; exact congrArg P0.x (Fin.ext (by simp))
            have h0D' : (⟨0, by decide⟩ : Fin 6) ∈ apD R' Q' := mem_filter.mpr ⟨mem_univ _, by decide, Q'.hL ⟨0, by decide⟩⟩
            have hd := apDisjoint_ext Q' (fun Q'' _ w hw h0 h5 => hnoClose5 Q'' w hw h0 h5) h0D' hpos_E (by dsimp only [pos]; omega)
            rw [h0'_x, hpos_x, show apExt R' Q' (P0.x ⟨k.val + 1, by omega⟩) = A by
                  simp [apExt, hI0, ← hExt_D ⟨k.val + 1, by omega⟩ hk1D (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)],
                show apExt R' Q' (P0.x ⟨j0.val - 1, by omega⟩) = A by
                  simp [apExt, hI0, ← hExt_D ⟨j0.val - 1, by omega⟩ hj0_pred_D (fun h => by have := congrArg Fin.val h; dsimp only at this; rw [hik] at hj0_lt; omega)]] at hd
            have hne_emp := disjoint_self.mp hd
            have hge2 : 2 ≤ A.card := by
              cases h0 : P0.x ⟨0, by decide⟩ with
              | none => have := congrArg Fin.val (P0.hx (h0.trans hpk.symm)); dsimp only at this; omega
              | some a => dsimp only [A]; rw [h0]; exact hExt_ord P0 a
            rw [hne_emp, Finset.bot_eq_empty, card_empty] at hge2; omega
          · obtain ⟨hj0Pos, hR5⟩ := (mem_filter.mp hj0E).2
            let Q' := apRevSuffix P0 j0 hj0Pos hR5
            have hI0 : apI Q' = apI P0 := apI_revSuffix P0 j0 hj0Pos hR5
            let pos : Fin 6 := ⟨j0.val + 5 - (k.val + 1), by omega⟩
            have hpos_x : Q'.x pos = P0.x ⟨k.val + 1, by omega⟩ := by
              dsimp only [Q', apRevSuffix, apRev, apRevPrefix, pos]; rw [dite_eq_left (by omega)]
              congr 1; exact Fin.ext (by dsimp only; omega)
            have hpos_D : pos ∈ apD R' Q' := by
              refine mem_filter.mpr ⟨mem_univ _, by dsimp only [pos]; omega, ?_⟩
              have h0' : Q'.x ⟨0, by decide⟩ = P0.x ⟨0, by decide⟩ := by dsimp only [Q', apRevSuffix, apRev, apRevPrefix]; rw [dite_eq_right (by omega)]
              have hy' : Q'.y ⟨pos.val, by dsimp only [pos]; omega⟩ = P0.y ⟨k.val, hk_l⟩ := by
                dsimp only [Q', apRevSuffix, apRev, apRevPrefix, pos]; rw [dite_eq_left (by omega)]
                congr 1; exact Fin.ext (by dsimp only; omega)
              rw [h0', hy']; exact (mem_filter.mp hkD).2.2
            have h5'_x : Q'.x ⟨5, by decide⟩ = P0.x j0 := by
              dsimp only [Q', apRevSuffix, apRev, apRevPrefix]; rw [dite_eq_left (by omega)]
              congr 1; exact Fin.ext (by dsimp only; have := j0.isLt; omega)
            have h5E' : (⟨5, by decide⟩ : Fin 6) ∈ apE R' Q' := mem_filter.mpr ⟨mem_univ _, by decide, Q'.hR ⟨4, by decide⟩⟩
            have hd := apDisjoint_ext Q' (fun Q'' _ w hw h0 h5 => hnoClose5 Q'' w hw h0 h5) hpos_D h5E' (by dsimp only [pos]; omega)
            rw [hpos_x, h5'_x, show apExt R' Q' (P0.x ⟨k.val + 1, by omega⟩) = B by simp [apExt, hI0, ← hExt_E _ hk1E],
                show apExt R' Q' (P0.x j0) = B by simp [apExt, hI0, ← hExt_E _ hj0E]] at hd
            have hne_emp := disjoint_self.mp hd
            have hge2 : 2 ≤ B.card := by
              cases h5 : P0.x ⟨5, by decide⟩ with
              | none => have := congrArg Fin.val (P0.hx (h5.trans hpk.symm)); dsimp only at this; omega
              | some a => dsimp only [B]; rw [h5]; exact hExt_ord P0 a
            rw [hne_emp, Finset.bot_eq_empty, card_empty] at hge2; omega
        · -- `i ≠ k` (ordinary): `revPrefix P0 i` puts `P0.x (j0-1) ∈ E(Q')` -> disjoint from `Ext(P0.x i) = A`, impossible!
          obtain ⟨hiLt, hR0⟩ := (mem_filter.mp hi).2
          let Q' := apRevPrefix P0 i hiLt hR0
          have hI0 : apI Q' = apI P0 := apI_revPrefix P0 i hiLt hR0
          let pos : Fin 6 := ⟨i.val - (j0.val - 1), by omega⟩
          have hpos_x : Q'.x pos = P0.x ⟨j0.val - 1, by omega⟩ := by
            dsimp only [Q', apRevPrefix, pos]; rw [dite_eq_left (by omega)]; congr 1; exact Fin.ext (by dsimp only; omega)
          have hpos_E : pos ∈ apE R' Q' := by
            refine mem_filter.mpr ⟨mem_univ _, by dsimp only [pos]; omega, ?_⟩
            have h5' : Q'.x ⟨5, by decide⟩ = P0.x ⟨5, by decide⟩ := by dsimp only [Q', apRevPrefix]; rw [dite_eq_right (by omega)]
            have hy' : Q'.y ⟨pos.val - 1, by omega⟩ = P0.y ⟨j0.val - 1, by omega⟩ := by
              dsimp only [Q', apRevPrefix, pos]; rw [dite_eq_left (by omega)]; congr 1; exact Fin.ext (by dsimp only; omega)
            rw [h5', hy']; exact (mem_filter.mp hj0E).2.2
          have h0'_x : Q'.x ⟨0, by decide⟩ = P0.x i := by
            dsimp only [Q', apRevPrefix]; rw [dite_eq_left (Nat.zero_le _)]; exact congrArg P0.x (Fin.ext (by simp))
          have h0D' : (⟨0, by decide⟩ : Fin 6) ∈ apD R' Q' := mem_filter.mpr ⟨mem_univ _, by decide, Q'.hL ⟨0, by decide⟩⟩
          have hd := apDisjoint_ext Q' (fun Q'' _ w hw h0 h5 => hnoClose5 Q'' w hw h0 h5) h0D' hpos_E (by dsimp only [pos]; omega)
          rw [h0'_x, hpos_x, show apExt R' Q' (P0.x i) = A by simp [apExt, hI0, ← hExt_D i hi hik],
              show apExt R' Q' (P0.x ⟨j0.val - 1, by omega⟩) = apExt R' P0 (P0.x ⟨j0.val - 1, by omega⟩) by simp [apExt, hI0]] at hd
          by_cases hpk' : (⟨j0.val - 1, by omega⟩ : Fin 6) = k
          · rw [hpk', hpk] at hd
            have hsub := hExt_k_sub
            have h0 : (apExt R' P0 none).card = 0 := by
              rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro b hb; exact Finset.disjoint_right.mp hd hb (hsub hb)
            have := hExt_none P0; omega
          · rw [hExt_D _ hj0_pred_D hpk'] at hd
            have hne_emp := disjoint_self.mp hd
            have hge2 : 2 ≤ A.card := by
              cases h0 : P0.x ⟨0, by decide⟩ with
              | none => have := congrArg Fin.val (P0.hx (h0.trans hpk.symm)); dsimp only at this; omega
              | some a => dsimp only [A]; rw [h0]; exact hExt_ord P0 a
            rw [hne_emp, Finset.bot_eq_empty, card_empty] at hge2; omega
      -- Now `D(P0) = {0..d-1}`, `E(P0) = {d..5}` (`2 ≤ d ≤ 5`, since `0, k ∈ D(P0)` and `5 ∈ E(P0)`)!
      let d := (apD R' P0).card
      have hd_bounds : 2 ≤ d ∧ d ≤ 5 := by
        have h0D : (⟨0, by decide⟩ : Fin 6) ∈ apD R' P0 := mem_filter.mpr ⟨mem_univ _, by decide, P0.hL ⟨0, by decide⟩⟩
        have h5E : (⟨5, by decide⟩ : Fin 6) ∈ apE R' P0 := mem_filter.mpr ⟨mem_univ _, by decide, P0.hR ⟨4, by decide⟩⟩
        have h5nD : (⟨5, by decide⟩ : Fin 6) ∉ apD R' P0 := fun h => by
          have hm := mem_inter.mpr ⟨h, h5E⟩; rw [hSP0.1] at hm; exact notMem_empty _ hm
        have hpair : ({⟨0, by decide⟩, k} : Finset (Fin 6)) ⊆ apD R' P0 := by
          intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
        have hc2 : 2 ≤ d := by
          calc 2 = ({⟨0, by decide⟩, k} : Finset (Fin 6)).card := (card_pair (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)).symm
            _ ≤ d := card_le_card hpair
        have hlt : d < 6 := by
          have := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ (apD R' P0), fun h => h5nD (h ▸ mem_univ _)⟩)
          rw [card_univ, Fintype.card_fin] at this; exact this
        exact ⟨hc2, by omega⟩
      have hDP0_eq : ∀ i : Fin 6, i ∈ apD R' P0 ↔ i.val < d := by
        have hsub : apD R' P0 ⊆ univ.filter fun i : Fin 6 => i.val < d := by
          intro i hi; refine mem_filter.mpr ⟨mem_univ _, ?_⟩; by_contra hge
          have hsubD : (univ.filter fun t : Fin 6 => t.val ≤ i.val) ⊆ apD R' P0 := fun t ht => by
            have hm : t ∈ apD R' P0 ∪ apE R' P0 := by rw [hSP0.2.1]; exact mem_univ _
            exact (mem_union.mp hm).resolve_right fun hE => by have := hmono i hi t hE; have := (mem_filter.mp ht).2; omega
          have hc := card_le_card hsubD; rw [card_fin_filter_le 6 i.val i.isLt] at hc; omega
        have heq := eq_of_subset_of_card_le hsub (by rw [card_fin_filter_lt 6 d (by omega)])
        intro i; rw [heq]; simp
      have hkd : k.val < d := (hDP0_eq k).mp hkD
      let z : β := P0.y ⟨d - 1, by omega⟩
      let Y1 : Finset β := A ∪ (univ.filter fun r : Fin 5 => r.val < d - 1).image P0.y
      let Y2 : Finset β := B ∪ (univ.filter fun r : Fin 5 => d ≤ r.val).image P0.y
      have hA_card : A.card = 7 - d := by
        have hDadd := apD_card_add_ext R' P0
        have h0_deg : (univ.filter (R' (P0.x ⟨0, by decide⟩))).card = 7 := by
          cases h0 : P0.x ⟨0, by decide⟩ with
          | none => have := congrArg Fin.val (P0.hx (h0.trans hpk.symm)); dsimp only at this; omega
          | some a => exact hF_card a
        dsimp only [A, d]; omega
      have hB_card : B.card = d + 1 := by
        have h1 := congrArg Finset.card hSP0.2.2.2
        rw [card_union_of_disjoint hSP0.2.2.1, card_sdiff_of_subset (subset_univ _), card_univ, hB13, apI_card] at h1
        dsimp only [A, B] at *; omega
      have hY1_card : Y1.card = 6 := by
        have hd : Disjoint A ((univ.filter fun r : Fin 5 => r.val < d - 1).image P0.y) := by
          rw [Finset.disjoint_left]; intro b hA hI; obtain ⟨r, _, rfl⟩ := mem_image.mp hI
          exact (mem_sdiff.mp (mem_filter.mp hA).1).2 (mem_image.mpr ⟨r, mem_univ _, rfl⟩)
        rw [card_union_of_disjoint hd, card_image_of_injective _ P0.hy, card_fin_filter_lt 5 (d - 1) (by omega), hA_card]; omega
      have hY2_card : Y2.card = 6 := by
        have hd : Disjoint B ((univ.filter fun r : Fin 5 => d ≤ r.val).image P0.y) := by
          rw [Finset.disjoint_left]; intro b hB hI; obtain ⟨r, _, rfl⟩ := mem_image.mp hI
          exact (mem_sdiff.mp (mem_filter.mp hB).1).2 (mem_image.mpr ⟨r, mem_univ _, rfl⟩)
        rw [card_union_of_disjoint hd, card_image_of_injective _ P0.hy, card_fin_filter_ge 5 d (by omega), hB_card]; omega
      have hDY12 : Disjoint Y1 Y2 := by
        rw [Finset.disjoint_left]; intro b h1 h2
        rcases mem_union.mp h1 with hA | hI1 <;> rcases mem_union.mp h2 with hB | hI2
        · exact Finset.disjoint_left.mp hSP0.2.2.1 hA hB
        · obtain ⟨r, _, rfl⟩ := mem_image.mp hI2; exact (mem_sdiff.mp (mem_filter.mp hA).1).2 (mem_image.mpr ⟨r, mem_univ _, rfl⟩)
        · obtain ⟨r, _, rfl⟩ := mem_image.mp hI1; exact (mem_sdiff.mp (mem_filter.mp hB).1).2 (mem_image.mpr ⟨r, mem_univ _, rfl⟩)
        · obtain ⟨r1, hr1, rfl⟩ := mem_image.mp hI1; obtain ⟨r2, hr2, heq⟩ := mem_image.mp hI2
          have hv := congrArg Fin.val (P0.hy heq); have := (mem_filter.mp hr1).2; have := (mem_filter.mp hr2).2; omega
      have hzNot1 : z ∉ Y1 := by
        simp only [Y1, mem_union, mem_image, mem_filter, mem_univ, true_and, not_or, not_exists, not_and]
        exact ⟨fun h => (mem_sdiff.mp (mem_filter.mp h).1).2 (mem_image.mpr ⟨⟨d - 1, by omega⟩, mem_univ _, rfl⟩),
          fun r hr heq => by have := congrArg Fin.val (P0.hy heq); dsimp only at this; omega⟩
      have hzNot2 : z ∉ Y2 := by
        simp only [Y2, mem_union, mem_image, mem_filter, mem_univ, true_and, not_or, not_exists, not_and]
        exact ⟨fun h => (mem_sdiff.mp (mem_filter.mp h).1).2 (mem_image.mpr ⟨⟨d - 1, by omega⟩, mem_univ _, rfl⟩),
          fun r hr heq => by have := congrArg Fin.val (P0.hy heq); dsimp only at this; omega⟩
      have hP0_surj : Function.Surjective P0.x :=
        (Finite.injective_iff_surjective_of_equiv ((Fintype.equivFinOfCardEq (by rw [Fintype.card_option, hA5])).symm)).mp P0.hx
      let X1 : Finset α := univ.filter fun a => ∃ i : Fin 6, i.val < d ∧ P0.x i = some a
      let X2 : Finset α := univ.filter fun a => ∃ j : Fin 6, d ≤ j.val ∧ P0.x j = some a
      have hDX : Disjoint X1 X2 := by
        rw [Finset.disjoint_left]; intro a h1 h2
        obtain ⟨i, hi, hpi⟩ := (mem_filter.mp h1).2; obtain ⟨j, hj, hpj⟩ := (mem_filter.mp h2).2
        have := congrArg Fin.val (P0.hx (hpi.trans hpj.symm)); omega
      have hUX : X1 ∪ X2 = univ := by
        ext a; simp only [X1, X2, mem_union, mem_filter, mem_univ, true_and, iff_true]
        obtain ⟨i, hi⟩ := hP0_surj (some a)
        by_cases hlt : i.val < d
        · exact Or.inl ⟨i, hlt, hi⟩
        · exact Or.inr ⟨i, by omega, hi⟩
      have hX1_ne : X1.Nonempty := by
        cases h0 : P0.x ⟨0, by decide⟩ with
        | none => have := congrArg Fin.val (P0.hx (h0.trans hpk.symm)); dsimp only at this; omega
        | some a => exact ⟨a, mem_filter.mpr ⟨mem_univ _, ⟨0, by decide⟩, by dsimp only; omega, h0⟩⟩
      have hX2_ne : X2.Nonempty := by
        cases h5 : P0.x ⟨5, by decide⟩ with
        | none => have := congrArg Fin.val (P0.hx (h5.trans hpk.symm)); dsimp only at this; omega
        | some a => exact ⟨a, mem_filter.mpr ⟨mem_univ _, ⟨5, by decide⟩, by dsimp only; omega, h5⟩⟩
      have hF1 : ∀ a ∈ X1, F a = insert z Y1 := by
        intro a ha
        obtain ⟨i, hilt, hpi⟩ := (mem_filter.mp ha).2
        have hik : i ≠ k := fun h => by rw [h, hpk] at hpi; cases hpi
        have hiD : i ∈ apD R' P0 := (hDP0_eq i).mpr hilt
        obtain ⟨hiLt, hR0⟩ := (mem_filter.mp hiD).2
        let Q' := apRevPrefix P0 i hiLt hR0
        have hI0 : apI Q' = apI P0 := apI_revPrefix P0 i hiLt hR0
        have hI' : apI Q' = I := hI0.trans hP0I
        have h0' : Q'.x ⟨0, by decide⟩ = some a := by
          dsimp only [Q', apRevPrefix]; rw [dite_eq_left (Nat.zero_le _)]; exact (congrArg P0.x (Fin.ext (by simp))).trans hpi
        have h5' : Q'.x ⟨5, by decide⟩ = P0.x ⟨5, by decide⟩ := by dsimp only [Q', apRevPrefix]; rw [dite_eq_right (by omega)]
        let k' : Fin 6 := if k.val ≤ i.val then ⟨i.val - k.val, by omega⟩ else k
        have hqk' : Q'.x k' = none := by
          dsimp only [Q', apRevPrefix, k']
          by_cases h : k.val ≤ i.val
          · rw [ite_eq_left h, dite_eq_left (by dsimp only; omega)]; convert hpk using 2 <;> exact Fin.ext (by dsimp only; omega)
          · rw [ite_eq_right h, dite_eq_right (by omega)]; exact hpk
        have hk'_pos : 0 < k'.val := by
          have := k.isLt; have := i.isLt; have := Fin.val_ne_of_ne hik
          dsimp only [k']; by_cases h : k.val ≤ i.val
          · rw [ite_eq_left h]; dsimp only; omega
          · rw [ite_eq_right h]; omega
        have hk'_lt : k'.val < 5 := by
          have := k.isLt; have := i.isLt
          dsimp only [k']; by_cases h : k.val ≤ i.val
          · rw [ite_eq_left h]; dsimp only; omega
          · rw [ite_eq_right h]; omega
        have hSQ' := hEmpty Q' k' hI' hk'_pos hk'_lt hqk'
        have hExt0' : apExt R' Q' (Q'.x ⟨0, by decide⟩) = A := by
          rw [h0', ← hpi, show apExt R' Q' (P0.x i) = apExt R' P0 (P0.x i) by simp [apExt, hI0], hExt_D i hiD hik]
        have hEQ'_ge : ∀ j : Fin 6, d ≤ j.val → j ∈ apE R' Q' := fun j hj => by
          refine mem_filter.mpr ⟨mem_univ _, by omega, ?_⟩
          rw [h5']
          have hy' : Q'.y ⟨j.val - 1, by omega⟩ = P0.y ⟨j.val - 1, by omega⟩ := by
            dsimp only [Q', apRevPrefix]; rw [dite_eq_right (by omega)]
          have hjE : j ∈ apE R' P0 := by
            have hm : j ∈ apD R' P0 ∪ apE R' P0 := by rw [hSP0.2.1]; exact mem_univ _
            exact (mem_union.mp hm).resolve_left fun h => by have := (hDP0_eq j).mp h; omega
          rw [hy']; exact (mem_filter.mp hjE).2.2
        have hDQ'_eq : apD R' Q' = univ.filter fun t : Fin 6 => t.val < d := by
          have hsub : apD R' Q' ⊆ univ.filter fun t : Fin 6 => t.val < d := fun t ht => by
            refine mem_filter.mpr ⟨mem_univ _, ?_⟩; by_contra hge
            have hm := mem_inter.mpr ⟨ht, hEQ'_ge t (by omega)⟩; rw [hSQ'.1] at hm; exact notMem_empty _ hm
          have hDcard' : (apD R' Q').card = d := by
            have h1 := apD_card_add_ext R' Q'; rw [hExt0', h0', hF_card a, hA_card] at h1; omega
          exact eq_of_subset_of_card_le hsub (by rw [card_fin_filter_lt 6 d (by omega), hDcard'])
        have hmem : ∀ r : Fin 5, r.val < d → P0.y r ∈ F a := fun r hr => by
          have hQ_get : ∀ m : Fin 5, m.val < d → R' (some a) (Q'.y m) := fun m hm => by
            have hmD : (⟨m.val, by omega⟩ : Fin 6) ∈ apD R' Q' := by rw [hDQ'_eq]; exact mem_filter.mpr ⟨mem_univ _, by dsimp only; omega⟩
            obtain ⟨_, hR⟩ := (mem_filter.mp hmD).2; rw [h0'] at hR; exact hR
          by_cases hlt : r.val < i.val
          · have hQ := hQ_get ⟨i.val - 1 - r.val, by omega⟩ (by dsimp only; omega)
            dsimp only [Q', apRevPrefix] at hQ; rw [dite_eq_left (by omega)] at hQ
            have hidx : (⟨i.val - 1 - (i.val - 1 - r.val), by omega⟩ : Fin 5) = r := Fin.ext (by dsimp only; omega)
            rw [hidx] at hQ; exact hQ
          · have hQ := hQ_get r hr; dsimp only [Q', apRevPrefix] at hQ; rw [dite_eq_right hlt] at hQ; exact hQ
        have hsub : insert z Y1 ⊆ F a := by
          intro b hb
          rcases mem_insert.mp hb with rfl | hb1
          · exact hmem ⟨d - 1, by omega⟩ (by dsimp only; omega)
          · rcases mem_union.mp hb1 with hbA | hbI
            · rw [← hExt0', h0'] at hbA; exact (mem_filter.mp hbA).2
            · obtain ⟨r, hr, rfl⟩ := mem_image.mp hbI; exact hmem r (by have := (mem_filter.mp hr).2; omega)
        exact (eq_of_subset_of_card_le hsub (by rw [card_insert_of_notMem hzNot1, hY1_card, hF a])).symm
      have hF2 : ∀ a ∈ X2, F a = insert z Y2 := by
        intro a ha
        obtain ⟨j, hjd, hpj⟩ := (mem_filter.mp ha).2
        have hjE : j ∈ apE R' P0 := by
          have hm : j ∈ apD R' P0 ∪ apE R' P0 := by rw [hSP0.2.1]; exact mem_univ _
          exact (mem_union.mp hm).resolve_left fun h => by have := (hDP0_eq j).mp h; omega
        obtain ⟨hjPos, hR5⟩ := (mem_filter.mp hjE).2
        let Q' := apRevSuffix P0 j hjPos hR5
        have hI0 : apI Q' = apI P0 := apI_revSuffix P0 j hjPos hR5
        have hI' : apI Q' = I := hI0.trans hP0I
        have h0' : Q'.x ⟨0, by decide⟩ = P0.x ⟨0, by decide⟩ := by dsimp only [Q', apRevSuffix, apRev, apRevPrefix]; rw [dite_eq_right (by omega)]
        have h5' : Q'.x ⟨5, by decide⟩ = some a := by
          dsimp only [Q', apRevSuffix, apRev, apRevPrefix]; rw [dite_eq_left (by omega)]
          exact (congrArg P0.x (Fin.ext (by dsimp only; have := j.isLt; omega))).trans hpj
        have hqk' : Q'.x k = none := by
          dsimp only [Q', apRevSuffix, apRev, apRevPrefix]; rw [dite_eq_right (by omega)]
          convert hpk using 2 <;> exact Fin.ext (by dsimp only; omega)
        have hSQ' := hEmpty Q' k hI' hk_p hk_l hqk'
        have hExt5' : apExt R' Q' (Q'.x ⟨5, by decide⟩) = B := by
          rw [h5', ← hpj, show apExt R' Q' (P0.x j) = apExt R' P0 (P0.x j) by simp [apExt, hI0], hExt_E j hjE]
        have hDQ'_lt : ∀ i : Fin 6, i.val < d → i ∈ apD R' Q' := fun i hi => by
          refine mem_filter.mpr ⟨mem_univ _, by omega, ?_⟩
          rw [h0']
          have hy' : Q'.y ⟨i.val, by omega⟩ = P0.y ⟨i.val, by omega⟩ := by
            dsimp only [Q', apRevSuffix, apRev, apRevPrefix]; rw [dite_eq_right (by omega)]
            congr 1; exact Fin.ext (by dsimp only; omega)
          rw [hy']; exact (mem_filter.mp ((hDP0_eq i).mpr hi)).2.2
        have hEQ'_eq : apE R' Q' = univ.filter fun t : Fin 6 => d ≤ t.val := by
          have hsub : apE R' Q' ⊆ univ.filter fun t : Fin 6 => d ≤ t.val := fun t ht => by
            refine mem_filter.mpr ⟨mem_univ _, ?_⟩; by_contra hlt
            have hm := mem_inter.mpr ⟨hDQ'_lt t (by omega), ht⟩; rw [hSQ'.1] at hm; exact notMem_empty _ hm
          have hEcard' : (apE R' Q').card = 6 - d := by
            have h1 := apE_card_add_ext R' Q'; rw [hExt5', h5', hF_card a, hB_card] at h1; omega
          exact eq_of_subset_of_card_le hsub (by rw [card_fin_filter_ge 6 d (by omega), hEcard'])
        have hQy_ge : ∀ (r : Fin 5) (hr : j.val ≤ r.val), Q'.y r = P0.y ⟨j.val + 4 - r.val, by have := j.isLt; have := r.isLt; omega⟩ := by
          intro r hr; dsimp only [Q', apRevSuffix, apRev, apRevPrefix]
          rw [dite_eq_left (by have := r.isLt; omega)]; congr 1; exact Fin.ext (by dsimp only; have := r.isLt; have := j.isLt; omega)
        have hQy_lt : ∀ r : Fin 5, r.val < j.val → Q'.y r = P0.y r := by
          intro r hr; dsimp only [Q', apRevSuffix, apRev, apRevPrefix]
          rw [dite_eq_right (by have := r.isLt; omega)]; congr 1; exact Fin.ext (by dsimp only; have := r.isLt; omega)
        have hmem : ∀ r : Fin 5, d - 1 ≤ r.val → P0.y r ∈ F a := fun r hr => by
          have hQ_get : ∀ m : Fin 5, d - 1 ≤ m.val → R' (some a) (Q'.y m) := fun m hm => by
            have hmE : (⟨m.val + 1, by omega⟩ : Fin 6) ∈ apE R' Q' := by rw [hEQ'_eq]; exact mem_filter.mpr ⟨mem_univ _, by dsimp only; omega⟩
            obtain ⟨_, hR⟩ := (mem_filter.mp hmE).2; rw [h5'] at hR; simpa using hR
          by_cases hlt : r.val < j.val
          · have hQ := hQ_get r hr; rw [hQy_lt r hlt] at hQ; exact hQ
          · have hj5 := j.isLt
            have hQ := hQ_get ⟨j.val + 4 - r.val, by have := r.isLt; omega⟩ (by dsimp only; have := r.isLt; omega)
            rw [hQy_ge ⟨j.val + 4 - r.val, by have := r.isLt; omega⟩ (by dsimp only; have := r.isLt; omega)] at hQ
            have hidx : (⟨j.val + 4 - (j.val + 4 - r.val), by have := r.isLt; omega⟩ : Fin 5) = r :=
              Fin.ext (by dsimp only; have := r.isLt; omega)
            rw [hidx] at hQ; exact hQ
        have hsub : insert z Y2 ⊆ F a := by
          intro b hb
          rcases mem_insert.mp hb with rfl | hb2
          · exact hmem ⟨d - 1, by omega⟩ (by dsimp only; omega)
          · rcases mem_union.mp hb2 with hbB | hbI
            · rw [← hExt5', h5'] at hbB; exact (mem_filter.mp hbB).2
            · obtain ⟨r, hr, rfl⟩ := mem_image.mp hbI; exact hmem r (by have := (mem_filter.mp hr).2; omega)
        exact (eq_of_subset_of_card_le hsub (by rw [card_insert_of_notMem hzNot2, hY2_card, hF a])).symm
      exact ⟨Y1, Y2, z, X1, X2, hY1_card, hY2_card, hDY12, hzNot1, hzNot2, hDX, hUX, hX1_ne, hX2_ne, hF1, hF2⟩

/-- Branch 2: NO `s = 2` path with `none` internal -> either `7`-clique in `EndAdj F` or two `7`-sets meeting at `z`. -/
private lemma endpoint_branch2_no_match2 [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (hA5 : Fintype.card α = 5) (hB13 : Fintype.card β = 13)
    (F : α → Finset β) (hF : ∀ i : α, (F i).card = 7)
    (S : Finset β) (hS : S.card = 6)
    (hex2 : ¬ ∃ P : AltPath6 (optRel F S) 2, ∃ k : Fin 3, 0 < k.val ∧ k.val < 2 ∧ P.x k = none) :
    (∃ K : Finset β, K.card = 7 ∧ ∀ u ∈ K, ∀ v ∈ K, u ≠ v → EndAdj F u v) ∨
    (∃ (Y1 Y2 : Finset β) (z : β) (X1 X2 : Finset α),
      Y1.card = 6 ∧ Y2.card = 6 ∧ Disjoint Y1 Y2 ∧ z ∉ Y1 ∧ z ∉ Y2 ∧
      Disjoint X1 X2 ∧ X1 ∪ X2 = univ ∧ X1.Nonempty ∧ X2.Nonempty ∧
      (∀ i ∈ X1, F i = insert z Y1) ∧ (∀ i ∈ X2, F i = insert z Y2)) := by
    classical
    have hno_match2 : ∀ i1 i2 : α, i1 ≠ i2 → ∀ u1 u2 : β, u1 ≠ u2 →
        u1 ∈ F i1 → u1 ∈ S → u2 ∈ F i2 → u2 ∈ S → False := by
      intro i1 i2 hi12 u1 u2 hu12 h1F h1S h2F h2S
      apply hex2
      refine ⟨⟨fun i => if i.val = 0 then some i1 else if i.val = 1 then none else some i2,
        fun i => if i.val = 0 then u1 else u2, ?_, ?_, ?_, ?_⟩, ⟨1, by decide⟩, by decide, by decide, rfl⟩
      · intro a b hab; fin_cases a <;> fin_cases b <;> simp at hab ⊢
        · exact (hi12 hab).elim
        · exact (hi12 hab.symm).elim
      · intro a b hab; fin_cases a <;> fin_cases b <;> simp at hab ⊢
        · exact (hu12 hab).elim
        · exact (hu12 hab.symm).elim
      · intro r; fin_cases r
        · simp only [↓reduceIte]; exact h1F
        · simp only [one_ne_zero, ↓reduceIte]; exact h2S
      · intro r; fin_cases r
        · simp only [zero_add, one_ne_zero, ↓reduceIte]; exact h1S
        · simp only [Nat.reduceAdd, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, one_ne_zero, ↓reduceIte]; exact h2F
    -- Hence EITHER at most one row meets `S` (Case 2-Row), OR all incidences into `S` meet a single label `z ∈ S` (Case 2-Point)!
    let W := (univ : Finset β) \ S
    have hW7 : W.card = 7 := by rw [card_sdiff_of_subset (subset_univ _), card_univ, hB13, hS]
    by_cases h1row : ∃ i0 : α, ∀ i : α, i ≠ i0 → Disjoint (F i) S
    · -- **Case 2-Row:** All `4` rows `i ≠ i0` equal `W`!
      obtain ⟨i0, hi0⟩ := h1row
      have hRestW : ∀ i : α, i ≠ i0 → F i = W := fun i hne => by
        have hsub : F i ⊆ W := fun b hb => mem_sdiff.mpr ⟨mem_univ _, Finset.disjoint_left.mp (hi0 i hne) hb⟩
        exact eq_of_subset_of_card_le hsub (by rw [hW7, hF i])
      have hInter_pos : (F i0 ∩ W).Nonempty := by
        rw [← card_pos]
        have hun : (F i0 ∪ W).card ≤ 13 := (card_le_univ _).trans (by omega)
        have := card_union_add_card_inter (F i0) W; rw [hF i0, hW7] at this; omega
      by_cases h1pt : (F i0 ∩ W).card = 1
      · -- Exactly two `7`-sets `W` and `F i0` meeting in `z`!
        right
        obtain ⟨z, hzEq⟩ := card_eq_one.mp h1pt
        have hz_in : z ∈ F i0 ∩ W := hzEq ▸ mem_singleton_self z
        have hzF : z ∈ F i0 := (mem_inter.mp hz_in).1
        have hzW : z ∈ W := (mem_inter.mp hz_in).2
        let Y1 := W.erase z; let Y2 := (F i0).erase z
        have hY1 : Y1.card = 6 := by rw [card_erase_of_mem hzW, hW7]
        have hY2 : Y2.card = 6 := by rw [card_erase_of_mem hzF, hF i0]
        have hDY : Disjoint Y1 Y2 := by
          rw [Finset.disjoint_left]; intro b h1 h2
          have hb : b ∈ F i0 ∩ W := mem_inter.mpr ⟨erase_subset _ _ h2, erase_subset _ _ h1⟩
          rw [hzEq, mem_singleton] at hb; exact (mem_erase.mp h1).1 hb
        have hX1_ne : (univ.erase i0).Nonempty := by
          rw [← card_pos, card_erase_of_mem (mem_univ _), card_univ, hA5]; decide
        refine ⟨Y1, Y2, z, univ.erase i0, {i0}, hY1, hY2, hDY, notMem_erase _ _, notMem_erase _ _,
          Finset.disjoint_singleton_right.mpr (notMem_erase _ _), by ext a; simp,
          hX1_ne, singleton_nonempty i0, ?_, ?_⟩
        · intro i hi; rw [hRestW i (mem_erase.mp hi).1, insert_erase hzW]
        · intro i hi; rw [mem_singleton.mp hi, insert_erase hzF]
      · -- `2 ≤ (F i0 ∩ W).card`: either `F i0 = W` (`K = W`), or remove a shared point `p ∈ F i0 ∩ W` and add `s ∈ F i0 \ W`!
        left
        have hrest_card : (univ.erase i0).card = 4 := by rw [card_erase_of_mem (mem_univ _), card_univ, hA5]
        let eR : Fin 4 ≃ (univ.erase i0 : Finset α) := ((univ.erase i0).equivFinOfCardEq hrest_card).symm
        by_cases hEqW : F i0 = W
        · -- All 5 rows equal `W` -> `W` is a `7`-clique!
          refine ⟨W, hW7, fun u hu v hv huv => ?_⟩
          let W' := (W.erase u).erase v
          have hW' : W'.card = 5 := by rw [card_erase_of_mem (mem_erase.mpr ⟨huv.symm, hv⟩), card_erase_of_mem hu, hW7]
          let eW' : Fin 5 ≃ W' := (W'.equivFinOfCardEq hW').symm
          let eA : Fin 5 ≃ α := (Fintype.equivFinOfCardEq hA5).symm
          refine ⟨huv, fun r => eA ⟨r.val, by omega⟩, fun r =>
            if r.val = 0 then u else if r.val = 5 then v else (eW' ⟨r.val - 1, by omega⟩).1,
            fun a b h => Fin.ext (by have := congrArg Fin.val (eA.injective h); dsimp only at this; exact this), ?_,
            by simp, by simp [hA5], fun r => ?_⟩
          · intro a b hab; dsimp only at hab
            have hmem : ∀ k : Fin 5, (eW' k).1 ∈ W ∧ (eW' k).1 ≠ u ∧ (eW' k).1 ≠ v := fun k =>
              ⟨erase_subset _ _ (erase_subset _ _ (eW' k).2), (mem_erase.mp (erase_subset _ _ (eW' k).2)).1, (mem_erase.mp (eW' k).2).1⟩
            split_ifs at hab <;> first
              | exact Fin.ext (by have := a.isLt; have := b.isLt; omega)
              | exact (huv hab).elim
              | exact (huv hab.symm).elim
              | exact ((hmem _).2.1 hab).elim
              | exact ((hmem _).2.1 hab.symm).elim
              | exact ((hmem _).2.2 hab).elim
              | exact ((hmem _).2.2 hab.symm).elim
              | (have := congrArg Fin.val (eW'.injective (Subtype.ext hab)); dsimp only at this; exact Fin.ext (by omega))
          · have hF_all : F (eA ⟨r.val, by omega⟩) = W := by
              by_cases h : eA ⟨r.val, by omega⟩ = i0
              · rw [h, hEqW]
              · exact hRestW _ h
            rw [hF_all]; constructor <;> (dsimp only; split_ifs; all_goals first | exact hu | exact hv | exact erase_subset _ _ (erase_subset _ _ (eW' _).2))
        · -- `2 ≤ |F i0 ∩ W| ≤ 6`: pick shared `p ∈ F i0 ∩ W`, new `s ∈ F i0 \ W`, set `K = insert s (W.erase p)`!
          obtain ⟨p, hp⟩ := hInter_pos
          have hpF : p ∈ F i0 := (mem_inter.mp hp).1
          have hpW : p ∈ W := (mem_inter.mp hp).2
          have hge2 : 2 ≤ (F i0 ∩ W).card := by have := card_pos.mpr ⟨p, hp⟩; omega
          have hdiff_ne : (F i0 \ W).Nonempty := by
            rw [← card_pos]
            by_contra h0; push Not at h0
            have hsub : F i0 ⊆ W := fun b hb => by
              by_contra hn; have hm : b ∈ F i0 \ W := mem_sdiff.mpr ⟨hb, hn⟩
              have := card_pos.mpr ⟨b, hm⟩; omega
            exact hEqW (eq_of_subset_of_card_le hsub (by rw [hW7, hF i0]))
          obtain ⟨s0, hs0⟩ := hdiff_ne
          have hs0F : s0 ∈ F i0 := (mem_sdiff.mp hs0).1
          have hs0W : s0 ∉ W := (mem_sdiff.mp hs0).2
          let K := insert s0 (W.erase p)
          have hK7 : K.card = 7 := by rw [card_insert_of_notMem (fun h => hs0W (erase_subset _ _ h)), card_erase_of_mem hpW, hW7]
          -- Helper: `EndAdj F a b` when `a ∈ F i0` (`a ≠ p`), `b ∈ W.erase p`, `a ≠ b`: `a - i0 - p - (4 W-rows) - b`!
          have hFrom_i0 : ∀ a ∈ F i0, a ≠ p → ∀ b ∈ W.erase p, a ≠ b → EndAdj F a b := by
            intro a haF hap b hbW hab
            let Wrest := (W.erase p).erase b |>.erase a
            have hWrest_ge3 : 3 ≤ Wrest.card := by
              have h1 : ((W.erase p).erase b).card = 5 := by rw [card_erase_of_mem hbW, card_erase_of_mem hpW, hW7]
              dsimp only [Wrest]
              by_cases ha_in : a ∈ (W.erase p).erase b
              · rw [card_erase_of_mem ha_in, h1]; decide
              · rw [erase_eq_of_notMem ha_in, h1]; decide
            obtain ⟨T3, hT3sub, hT3c⟩ := exists_subset_card_eq hWrest_ge3
            let eT : Fin 3 ≃ T3 := (T3.equivFinOfCardEq hT3c).symm
            let xs : Fin 5 → α := fun r => if hr : r.val = 0 then i0 else (eR ⟨r.val - 1, by omega⟩).1
            let ys : Fin 6 → β := fun r =>
              if r.val = 0 then a
              else if r.val = 1 then p
              else if hr : r.val < 5 then (eT ⟨r.val - 2, by omega⟩).1
              else b
            refine endAdj_of_fin5 hA5 hab xs ys ?_ ?_ (by simp [ys])
              (by dsimp only [ys]; rw [ite_eq_right (by omega), ite_eq_right (by omega), dite_eq_right (by omega)]) fun r => ?_
            · intro i j heq; dsimp only [xs] at heq
              split_ifs at heq with hi hj hj
              · exact Fin.ext (by omega)
              · exact ((mem_erase.mp (eR _).2).1 heq.symm).elim
              · exact ((mem_erase.mp (eR _).2).1 heq).elim
              · have := congrArg Fin.val (eR.injective (Subtype.ext heq)); dsimp only at this; exact Fin.ext (by omega)
            · intro i j heq; dsimp only [ys] at heq
              have hmemT : ∀ t : Fin 3, (eT t).1 ≠ a ∧ (eT t).1 ≠ b ∧ (eT t).1 ≠ p := fun t =>
                have h := hT3sub (eT t).2
                ⟨(mem_erase.mp h).1, (mem_erase.mp (erase_subset _ _ h)).1, (mem_erase.mp (erase_subset _ _ (erase_subset _ _ h))).1⟩
              split_ifs at heq <;> first
                | exact Fin.ext (by have := i.isLt; have := j.isLt; omega)
                | exact (hap heq).elim | exact (hap heq.symm).elim
                | exact (hab heq).elim | exact (hab heq.symm).elim
                | exact ((mem_erase.mp hbW).1 heq.symm).elim | exact ((mem_erase.mp hbW).1 heq).elim
                | exact ((hmemT _).1 heq).elim | exact ((hmemT _).1 heq.symm).elim
                | exact ((hmemT _).2.1 heq).elim | exact ((hmemT _).2.1 heq.symm).elim
                | exact ((hmemT _).2.2 heq).elim | exact ((hmemT _).2.2 heq.symm).elim
                | (have := congrArg Fin.val (eT.injective (Subtype.ext heq)); dsimp only at this; exact Fin.ext (by omega))
            · by_cases hr0 : r.val = 0
              · have hxr : xs r = i0 := by dsimp only [xs]; rw [dite_eq_left hr0]
                rw [hxr]; dsimp only [ys]; rw [ite_eq_left hr0, ite_eq_right (by omega), ite_eq_left (by omega)]; exact ⟨haF, hpF⟩
              · have hxr : F (xs r) = W := by
                  dsimp only [xs]; rw [dite_eq_right hr0]; exact hRestW _ (mem_erase.mp (eR _).2).1
                rw [hxr]; constructor <;> (dsimp only [ys]; split_ifs <;> (try dsimp only at *) <;> first
                  | omega | exact hpW | exact erase_subset _ _ hbW
                  | exact erase_subset _ _ (erase_subset _ _ (erase_subset _ _ (hT3sub (eT _).2))))
          refine ⟨K, hK7, fun u hu v hv huv => ?_⟩
          rcases mem_insert.mp hu with hu_eq | huW <;> rcases mem_insert.mp hv with hv_eq | hvW
          · exact (huv (hu_eq.trans hv_eq.symm)).elim
          · rw [hu_eq]; exact hFrom_i0 s0 hs0F (fun h => hs0W (h ▸ hpW)) v hvW (hu_eq ▸ huv)
          · rw [hv_eq]; exact endAdj_symm (hFrom_i0 s0 hs0F (fun h => hs0W (h ▸ hpW)) u huW (hv_eq ▸ huv).symm)
          · -- `u, v ∈ W.erase p`: pick `p' ∈ (F i0 ∩ W).erase p`!
            obtain ⟨p', hp'⟩ := card_pos.mp (by rw [card_erase_of_mem hp]; omega : 0 < ((F i0 ∩ W).erase p).card)
            have hp'p : p' ≠ p := (mem_erase.mp hp').1
            have hp'F : p' ∈ F i0 := (mem_inter.mp (erase_subset _ _ hp')).1
            have hp'W : p' ∈ W := (mem_inter.mp (erase_subset _ _ hp')).2
            by_cases hpu : p' = u
            · exact hFrom_i0 u (hpu ▸ hp'F) (mem_erase.mp huW).1 v hvW huv
            · by_cases hpv : p' = v
              · exact endAdj_symm (hFrom_i0 v (hpv ▸ hp'F) (mem_erase.mp hvW).1 u huW huv.symm)
              · -- `u - r0 - p' - i0 - p - r1 - w1 - r2 - w2 - r3 - v`!
                let Wrest := (((W.erase p).erase p').erase u).erase v
                have hWrest : Wrest.card = 3 := by
                  have h1 : p' ∈ W.erase p := mem_erase.mpr ⟨hp'p, hp'W⟩
                  have h2 : u ∈ (W.erase p).erase p' := mem_erase.mpr ⟨Ne.symm hpu, huW⟩
                  have h3 : v ∈ ((W.erase p).erase p').erase u := mem_erase.mpr ⟨huv.symm, mem_erase.mpr ⟨Ne.symm hpv, hvW⟩⟩
                  rw [card_erase_of_mem h3, card_erase_of_mem h2, card_erase_of_mem h1, card_erase_of_mem hpW, hW7]
                let eT : Fin 3 ≃ Wrest := (Wrest.equivFinOfCardEq hWrest).symm
                let xs : Fin 5 → α := fun r =>
                  if r.val = 0 then (eR ⟨0, by decide⟩).1
                  else if r.val = 1 then i0
                  else (eR ⟨r.val - 1, by omega⟩).1
                let ys : Fin 6 → β := fun r =>
                  if r.val = 0 then u
                  else if r.val = 1 then p'
                  else if r.val = 2 then p
                  else if hr : r.val < 5 then (eT ⟨r.val - 3, by omega⟩).1
                  else v
                refine endAdj_of_fin5 hA5 huv xs ys ?_ ?_ (by simp [ys])
                  (by dsimp only [ys]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), dite_eq_right (by omega)]) fun r => ?_
                · intro i j heq; dsimp only [xs] at heq
                  split_ifs at heq <;> first
                    | exact Fin.ext (by omega)
                    | exact ((mem_erase.mp (eR _).2).1 heq).elim
                    | exact ((mem_erase.mp (eR _).2).1 heq.symm).elim
                    | (have := congrArg Fin.val (eR.injective (Subtype.ext heq)); dsimp only at this; exact Fin.ext (by omega))
                · intro i j heq; dsimp only [ys] at heq
                  have hmemT : ∀ t : Fin 3, (eT t).1 ≠ v ∧ (eT t).1 ≠ u ∧ (eT t).1 ≠ p' ∧ (eT t).1 ≠ p := fun t =>
                    have h := (eT t).2
                    ⟨(mem_erase.mp h).1, (mem_erase.mp (erase_subset _ _ h)).1,
                     (mem_erase.mp (erase_subset _ _ (erase_subset _ _ h))).1,
                     (mem_erase.mp (erase_subset _ _ (erase_subset _ _ (erase_subset _ _ h)))).1⟩
                  split_ifs at heq <;> first
                    | exact Fin.ext (by have := i.isLt; have := j.isLt; omega)
                    | exact (huv heq).elim | exact (huv heq.symm).elim
                    | exact (hpu heq.symm).elim | exact (hpu heq).elim
                    | exact (hpv heq.symm).elim | exact (hpv heq).elim
                    | exact (hp'p heq).elim | exact (hp'p heq.symm).elim
                    | exact ((mem_erase.mp huW).1 heq).elim | exact ((mem_erase.mp huW).1 heq.symm).elim
                    | exact ((mem_erase.mp hvW).1 heq).elim | exact ((mem_erase.mp hvW).1 heq.symm).elim
                    | exact ((hmemT _).1 heq).elim | exact ((hmemT _).1 heq.symm).elim
                    | exact ((hmemT _).2.1 heq).elim | exact ((hmemT _).2.1 heq.symm).elim
                    | exact ((hmemT _).2.2.1 heq).elim | exact ((hmemT _).2.2.1 heq.symm).elim
                    | exact ((hmemT _).2.2.2 heq).elim | exact ((hmemT _).2.2.2 heq.symm).elim
                    | (have := congrArg Fin.val (eT.injective (Subtype.ext heq)); dsimp only at this; exact Fin.ext (by omega))
                · by_cases hr1 : r.val = 1
                  · have hxr : xs r = i0 := by dsimp only [xs]; rw [ite_eq_right (by omega), ite_eq_left hr1]
                    rw [hxr]; dsimp only [ys]; rw [ite_eq_right (by omega), ite_eq_left hr1, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
                    exact ⟨hp'F, hpF⟩
                  · have hxr : F (xs r) = W := by
                      dsimp only [xs]; by_cases hr0 : r.val = 0
                      · rw [ite_eq_left hr0]; exact hRestW _ (mem_erase.mp (eR _).2).1
                      · rw [ite_eq_right hr0, ite_eq_right hr1]; exact hRestW _ (mem_erase.mp (eR _).2).1
                    rw [hxr]; constructor <;> (dsimp only [ys]; split_ifs <;> (try dsimp only at *) <;> first
                      | omega | exact erase_subset _ _ huW | exact erase_subset _ _ hvW
                      | exact hpW | exact hp'W
                      | exact erase_subset _ _ (erase_subset _ _ (erase_subset _ _ (erase_subset _ _ (eT _).2))))
    · -- **Case 2-Point:** Every row meets `S` ONLY at a single label `z ∈ S` -> drop a most-omitted point from `W' = insert z W`!
      left
      push Not at h1row
      -- Find `z ∈ S` such that `∀ i, F i ∩ S ⊆ {z}`!
      have hex_z : ∃ z ∈ S, ∀ i : α, F i ∩ S ⊆ {z} := by
        obtain ⟨i1, hi1⟩ := card_pos.mp (by rw [card_univ, hA5]; decide : 0 < (univ : Finset α).card)
        obtain ⟨i2, hne12, hnd2⟩ := h1row i1
        rw [Finset.not_disjoint_iff] at hnd2
        obtain ⟨z, hzF2, hzS⟩ := hnd2
        refine ⟨z, hzS, fun i b hb => ?_⟩
        rw [mem_singleton]; by_contra hbz
        obtain ⟨hbF, hbS⟩ := mem_inter.mp hb
        by_cases hi2 : i = i2
        · -- `i2` sees BOTH `z` and `b` in `S`; pick any `i3 ≠ i2` meeting `S` (`h1row i2`)!
          obtain ⟨i3, hne32, hnd3⟩ := h1row i2
          rw [Finset.not_disjoint_iff] at hnd3
          obtain ⟨w, hwF3, hwS⟩ := hnd3
          by_cases hwz : w = z
          · exact hno_match2 i2 i3 hne32.symm b z hbz (hi2 ▸ hbF) hbS (hwz ▸ hwF3) hzS
          · exact hno_match2 i2 i3 hne32.symm z w (Ne.symm hwz) hzF2 hzS hwF3 hwS
        · exact hno_match2 i i2 hi2 b z hbz hbF hbS hzF2 hzS
      obtain ⟨z, hzS, hz_all⟩ := hex_z
      let W' := insert z W
      have hzNotW : z ∉ W := fun h => (mem_sdiff.mp h).2 hzS
      have hW'8 : W'.card = 8 := by rw [card_insert_of_notMem hzNotW, hW7]
      have hFsubW' : ∀ i : α, F i ⊆ W' := fun i b hb => by
        by_cases hbS : b ∈ S
        · exact mem_insert.mpr (Or.inl (mem_singleton.mp (hz_all i (mem_inter.mpr ⟨hb, hbS⟩))))
        · exact mem_insert_of_mem (mem_sdiff.mpr ⟨mem_univ _, hbS⟩)
      -- Each row `i` misses a UNIQUE element `m i ∈ W'` (`W' \ F i = {m i}`)!
      have hex_m : ∀ i : α, ∃ x ∈ W', W' \ F i = {x} := fun i => by
        have h1 : (W' \ F i).card = 1 := by rw [card_sdiff_of_subset (hFsubW' i), hW'8, hF i]
        obtain ⟨x, hx⟩ := card_eq_one.mp h1
        exact ⟨x, (mem_sdiff.mp (hx ▸ mem_singleton_self x)).1, hx⟩
      let m : α → β := fun i => (hex_m i).choose
      have hm_mem : ∀ i : α, m i ∈ W' := fun i => (hex_m i).choose_spec.1
      have hm_iff : ∀ (i : α) (b : β), b ∈ W' → (b ∈ F i ↔ b ≠ m i) := fun i b hbW' => by
        have heq := (hex_m i).choose_spec.2
        constructor
        · intro hbF hEq; have hm : m i ∈ W' \ F i := heq ▸ mem_singleton_self _
          exact (mem_sdiff.mp hm).2 (hEq ▸ hbF)
        · intro hne; by_contra hnF
          have hm : b ∈ W' \ F i := mem_sdiff.mpr ⟨hbW', hnF⟩
          rw [heq, mem_singleton] at hm; exact hne hm
      -- Pick `w0 ∈ W'` maximizing `cnt w = #{i | m i = w}`!
      let cnt : β → ℕ := fun w => (univ.filter fun i : α => m i = w).card
      obtain ⟨w0, hw0W', hw0_max⟩ := exists_max_image W' cnt (card_pos.mp (by omega))
      have hw0_pos : 1 ≤ cnt w0 := by
        obtain ⟨i0, _⟩ := card_pos.mp (by rw [card_univ, hA5]; decide : 0 < (univ : Finset α).card)
        have hpos : 0 < cnt (m i0) := card_pos.mpr ⟨i0, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
        exact (Nat.succ_le_of_lt hpos).trans (hw0_max (m i0) (hm_mem i0))
      let K := W'.erase w0
      have hK7 : K.card = 7 := by rw [card_erase_of_mem hw0W', hW'8]
      refine ⟨K, hK7, fun u hu v hv huv => ?_⟩
      -- Drop any 1 vertex `w1 ∈ (K.erase u).erase v`, order the remaining `6` labels `ys` with `ys 0 = u, ys 5 = v`, and match `α` to the `5` gaps via `hall_sdr`!
      obtain ⟨w1, hw1⟩ := card_pos.mp (by
        rw [card_erase_of_mem (mem_erase.mpr ⟨huv.symm, hv⟩), card_erase_of_mem hu, hK7]; decide : 0 < ((K.erase u).erase v).card)
      let L4 := ((K.erase u).erase v).erase w1
      have hL4 : L4.card = 4 := by
        rw [card_erase_of_mem hw1, card_erase_of_mem (mem_erase.mpr ⟨huv.symm, hv⟩), card_erase_of_mem hu, hK7]
      let eL4 : Fin 4 ≃ L4 := (L4.equivFinOfCardEq hL4).symm
      let ys : Fin 6 → β := fun r =>
        if h0 : r.val = 0 then u else if h5 : r.val = 5 then v else (eL4 ⟨r.val - 1, by have := r.isLt; omega⟩).1
      have hys_inj : Function.Injective ys := by
        intro a b hab; dsimp only [ys] at hab
        have hmem : ∀ t : Fin 4, (eL4 t).1 ≠ u ∧ (eL4 t).1 ≠ v := fun t =>
          have h := erase_subset _ _ (eL4 t).2
          ⟨(mem_erase.mp (erase_subset _ _ h)).1, (mem_erase.mp h).1⟩
        split_ifs at hab <;> first
          | exact Fin.ext (by have := a.isLt; have := b.isLt; omega)
          | exact (huv hab).elim | exact (huv hab.symm).elim
          | exact ((hmem _).1 hab).elim | exact ((hmem _).1 hab.symm).elim
          | exact ((hmem _).2 hab).elim | exact ((hmem _).2 hab.symm).elim
          | (have := congrArg Fin.val (eL4.injective (Subtype.ext hab)); dsimp only at this; exact Fin.ext (by omega))
      have hys_K : ∀ r : Fin 6, ys r ∈ K := fun r => by
        dsimp only [ys]; split_ifs
        · exact hu
        · exact hv
        · exact erase_subset _ _ (erase_subset _ _ (erase_subset _ _ (eL4 _).2))
      -- Compatibility `G : α → Finset (Fin 5)`: row `i` fits gap `r` iff `m i ∉ {ys r, ys (r+1)}`!
      let G : α → Finset (Fin 5) := fun i => univ.filter fun r =>
        ys ⟨r.val, by omega⟩ ≠ m i ∧ ys ⟨r.val + 1, by omega⟩ ≠ m i
      have hHall : ∀ T : Finset α, T.card ≤ (T.biUnion G).card := by
        intro T
        by_cases hT0 : T.card = 0
        · omega
        · -- Every row `i` fits `≥ 3` gaps (since `m i` appears at most once in `ys`, touching at most 2 gaps)!
          have hG_ge3 : ∀ i : α, 3 ≤ (G i).card := fun i => by
            have hmiss_le2 : (univ.filter fun r : Fin 5 => ys ⟨r.val, by omega⟩ = m i ∨ ys ⟨r.val + 1, by omega⟩ = m i).card ≤ 2 := by
              by_cases hex : ∃ k : Fin 6, ys k = m i
              · obtain ⟨k, hk⟩ := hex
                have hsub : (univ.filter fun r : Fin 5 => ys ⟨r.val, by omega⟩ = m i ∨ ys ⟨r.val + 1, by omega⟩ = m i) ⊆
                    (univ.filter fun r : Fin 5 => r.val = k.val) ∪ (univ.filter fun r : Fin 5 => r.val + 1 = k.val) := by
                  intro r hr; rcases (mem_filter.mp hr).2 with h1 | h2
                  · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, congrArg Fin.val (hys_inj (h1.trans hk.symm))⟩)
                  · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, congrArg Fin.val (hys_inj (h2.trans hk.symm))⟩)
                have hc1 : (univ.filter fun r : Fin 5 => r.val = k.val).card ≤ 1 :=
                  card_le_one.mpr fun a ha b hb => Fin.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
                have hc2 : (univ.filter fun r : Fin 5 => r.val + 1 = k.val).card ≤ 1 :=
                  card_le_one.mpr fun a ha b hb => Fin.ext (by have := (mem_filter.mp ha).2; have := (mem_filter.mp hb).2; omega)
                exact (card_le_card hsub).trans ((card_union_le _ _).trans (by omega))
              · push Not at hex
                have hemp : (univ.filter fun r : Fin 5 => ys ⟨r.val, by omega⟩ = m i ∨ ys ⟨r.val + 1, by omega⟩ = m i) = ∅ := by
                  rw [filter_eq_empty_iff]; intro r _; rintro (h | h) <;> exact hex _ h
                rw [hemp, card_empty]; omega
            have htot := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin 5)))
              (p := fun r => ys ⟨r.val, by omega⟩ ≠ m i ∧ ys ⟨r.val + 1, by omega⟩ ≠ m i)
            rw [card_univ, Fintype.card_fin] at htot
            have hEq : (univ.filter fun r : Fin 5 => ¬ (ys ⟨r.val, by omega⟩ ≠ m i ∧ ys ⟨r.val + 1, by omega⟩ ≠ m i)) =
                univ.filter fun r : Fin 5 => ys ⟨r.val, by omega⟩ = m i ∨ ys ⟨r.val + 1, by omega⟩ = m i := by
              ext r; simp only [mem_filter, mem_univ, true_and]; tauto
            rw [hEq] at htot; dsimp only [G]; omega
          -- Any row `i` with `m i = w0` fits ALL `5` gaps!
          have hG_w0 : ∀ i : α, m i = w0 → (G i).card = 5 := fun i hmi => by
            have hEq : G i = univ := by
              ext r; simp only [G, mem_filter, mem_univ, true_and, iff_true, hmi]
              exact ⟨(mem_erase.mp (hys_K _)).1, (mem_erase.mp (hys_K _)).1⟩
            rw [hEq, card_univ, Fintype.card_fin]
          by_cases hTle3 : T.card ≤ 3
          · obtain ⟨i, hi⟩ := card_pos.mp (by omega : 0 < T.card)
            exact hTle3.trans ((hG_ge3 i).trans (card_le_card (subset_biUnion_of_mem G hi)))
          · by_cases hw0_in : ∃ i ∈ T, m i = w0
            · obtain ⟨i, hiT, hmi⟩ := hw0_in
              have h5 : 5 ≤ (T.biUnion G).card := (hG_w0 i hmi).symm.le.trans (card_le_card (subset_biUnion_of_mem G hiT))
              have hT5 : T.card ≤ 5 := (card_le_univ _).trans (by omega)
              omega
            · -- No row in `T` has `m i = w0`, yet `T.card ≥ 4` and `cnt w0 ≥ 1` -> `T.card = 4`, `cnt w0 = 1`, so `m` is INJECTIVE!
              push Not at hw0_in
              have hT4 : T.card = 4 := by
                obtain ⟨iw, hiw⟩ := card_pos.mp hw0_pos
                have hiwNot : iw ∉ T := fun h => hw0_in iw h (mem_filter.mp hiw).2
                have hlt : T.card < 5 := by
                  have := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ T, fun h => hiwNot (h ▸ mem_univ _)⟩)
                  rw [card_univ, hA5] at this; exact this
                omega
              have hcnt1 : cnt w0 = 1 := by
                have hsub : (univ.filter fun i : α => m i = w0) ⊆ univ \ T := fun i hi =>
                  mem_sdiff.mpr ⟨mem_univ _, fun hT => hw0_in i hT (mem_filter.mp hi).2⟩
                have h1 := card_le_card hsub
                rw [card_sdiff_of_subset (subset_univ _), card_univ, hA5, hT4] at h1
                dsimp only [cnt] at *; omega
              -- Hence every `w ∈ W'` has `cnt w ≤ 1` -> `m` is INJECTIVE on `α`!
              have hm_inj : Function.Injective m := fun a b hab => by
                have hle1 : cnt (m a) ≤ 1 := (hw0_max (m a) (hm_mem a)).trans (le_of_eq hcnt1)
                exact card_le_one.mp hle1 a (mem_filter.mpr ⟨mem_univ _, rfl⟩) b (mem_filter.mpr ⟨mem_univ _, hab.symm⟩)
              -- Suppose `(T.biUnion G).card ≤ 3`: then `≥ 2` distinct gaps `r1 ≠ r2` are missed by ALL `4` rows in `T`!
              by_contra hlt4
              have hmiss2 : 2 ≤ (univ \ T.biUnion G).card := by
                rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]; omega
              obtain ⟨r1, hr1, r2, hr2, hr12⟩ := Finset.one_lt_card.mp (by omega : 1 < (univ \ T.biUnion G).card)
              -- Every `i ∈ T` misses BOTH `r1` and `r2`, so `m i ∈ {ys r1, ys (r1+1)} ∩ {ys r2, ys (r2+1)}` (size ≤ 1)!
              have h_same : ∀ i1 ∈ T, ∀ i2 ∈ T, m i1 = m i2 := by
                intro i1 h1 i2 h2
                have hm1 : ∀ r ∈ ({r1, r2} : Finset (Fin 5)), r ∉ G i1 := fun r hr => by
                  have hrU : r ∈ univ \ T.biUnion G := by
                    simp only [mem_insert, mem_singleton] at hr; rcases hr with rfl | rfl <;> assumption
                  exact fun hG => (mem_sdiff.mp hrU).2 (mem_biUnion.mpr ⟨i1, h1, hG⟩)
                have hm2 : ∀ r ∈ ({r1, r2} : Finset (Fin 5)), r ∉ G i2 := fun r hr => by
                  have hrU : r ∈ univ \ T.biUnion G := by
                    simp only [mem_insert, mem_singleton] at hr; rcases hr with rfl | rfl <;> assumption
                  exact fun hG => (mem_sdiff.mp hrU).2 (mem_biUnion.mpr ⟨i2, h2, hG⟩)
                have hpair_eq : ∀ i : α, r1 ∉ G i → r2 ∉ G i →
                    (r1.val + 1 = r2.val ∧ m i = ys ⟨r2.val, by omega⟩) ∨
                    (r2.val + 1 = r1.val ∧ m i = ys ⟨r1.val, by omega⟩) := by
                  intro i hG1 hG2
                  simp only [G, mem_filter, mem_univ, true_and, not_and_or, not_ne_iff] at hG1 hG2
                  rcases hG1 with h1a | h1b <;> rcases hG2 with h2a | h2b
                  · have := congrArg Fin.val (hys_inj (h1a.trans h2a.symm)); dsimp only at this; exact (hr12 (Fin.ext this)).elim
                  · have := congrArg Fin.val (hys_inj (h1a.trans h2b.symm)); dsimp only at this; exact Or.inr ⟨this.symm, h1a.symm⟩
                  · have := congrArg Fin.val (hys_inj (h1b.trans h2a.symm)); dsimp only at this; exact Or.inl ⟨this, h2a.symm⟩
                  · have := congrArg Fin.val (hys_inj (h1b.trans h2b.symm)); dsimp only at this; exact (hr12 (Fin.ext (by omega))).elim
                rcases hpair_eq i1 (hm1 r1 (mem_insert_self _ _)) (hm1 r2 (mem_insert_of_mem (mem_singleton_self _))) with ⟨h12, e1⟩ | ⟨h21, e1⟩ <;>
                rcases hpair_eq i2 (hm2 r1 (mem_insert_self _ _)) (hm2 r2 (mem_insert_of_mem (mem_singleton_self _))) with ⟨_, e2⟩ | ⟨h21', e2⟩
                · exact e1.trans e2.symm
                · omega
                · omega
                · exact e1.trans e2.symm
              have hT_le1 : T.card ≤ 1 := card_le_one.mpr fun a ha b hb => hm_inj (h_same a ha b hb)
              omega
      obtain ⟨f, hf_inj, hf_mem⟩ := hall_sdr G hHall
      -- `f : α → Fin 5` is injective between 5-element types -> bijective! Invert `f` to get `xs : Fin 5 → α`!
      let eF : α ≃ Fin 5 := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, by rw [hA5, Fintype.card_fin]⟩)
      refine ⟨huv, fun r => eF.symm ⟨r.val, by omega⟩, fun r => ys ⟨r.val, by omega⟩,
        fun a b h => Fin.ext (by have := congrArg Fin.val (eF.symm.injective h); dsimp only at this; exact this),
        fun a b h => Fin.ext (by have := congrArg Fin.val (hys_inj h); dsimp only at this; exact this),
        by simp [ys], by dsimp only [ys]; rw [dite_eq_right (by omega), dite_eq_left (by omega)], fun r => ?_⟩
      have hG_r : (⟨r.val, by omega⟩ : Fin 5) ∈ G (eF.symm ⟨r.val, by omega⟩) := by
        have := hf_mem (eF.symm ⟨r.val, by omega⟩)
        have hfe : f (eF.symm ⟨r.val, by omega⟩) = ⟨r.val, by omega⟩ := eF.apply_symm_apply _
        rw [hfe] at this; exact this
      obtain ⟨h1, h2⟩ := (mem_filter.mp hG_r).2
      exact ⟨(hm_iff _ _ (erase_subset _ _ (hys_K _))).mpr h1, (hm_iff _ _ (erase_subset _ _ (hys_K _))).mpr h2⟩

/-- **§4.2.1 Five-Row `7`-Set Endpoint Lemma (`endpoint_lemma_5_13`):**
    Given `5` indexed `7`-sets `F : α → Finset β` on `13` labels and an independent `6`-set `S`
    in `EndAdj F`, either `EndAdj F` contains a `7`-clique `K`, or `F` consists of exactly two
    `7`-sets meeting in a single label `z` (both occurring)! -/
theorem endpoint_lemma_5_13 [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (hA5 : Fintype.card α = 5) (hB13 : Fintype.card β = 13)
    (F : α → Finset β) (hF : ∀ i : α, (F i).card = 7)
    (S : Finset β) (hS : S.card = 6)
    (hind : ∀ u ∈ S, ∀ v ∈ S, ¬ EndAdj F u v) :
    (∃ K : Finset β, K.card = 7 ∧ ∀ u ∈ K, ∀ v ∈ K, u ≠ v → EndAdj F u v) ∨
    (∃ (Y1 Y2 : Finset β) (z : β) (X1 X2 : Finset α),
      Y1.card = 6 ∧ Y2.card = 6 ∧ Disjoint Y1 Y2 ∧ z ∉ Y1 ∧ z ∉ Y2 ∧
      Disjoint X1 X2 ∧ X1 ∪ X2 = univ ∧ X1.Nonempty ∧ X2.Nonempty ∧
      (∀ i ∈ X1, F i = insert z Y1) ∧ (∀ i ∈ X2, F i = insert z Y2)) := by
  have hnoC12 : ¬ HasBipCycle (optRel F S) 6 := by
    intro hcyc
    have hcyc' : HasBipCycle (fun a b => match a with | none => b ∈ S | some i => b ∈ F i) 6 := by
      rcases hcyc with ⟨xs, ys, hxs, hys, hinc⟩
      exact ⟨xs, ys, hxs, hys, fun i => ⟨by cases hx : xs i <;> simpa [optRel, hx] using (hinc i).1,
        by cases hx : xs ⟨(i.val + 1) % 6, Nat.mod_lt _ (by decide)⟩ <;> simpa [optRel, hx] using (hinc i).2⟩⟩
    obtain ⟨u, hu, v, hv, hE⟩ := endAdj_of_option_cycle hA5 F S hcyc'
    exact hind u hu v hv hE
  by_cases hex2 : ∃ P : AltPath6 (optRel F S) 2, ∃ k : Fin 3, 0 < k.val ∧ k.val < 2 ∧ P.x k = none
  · obtain ⟨P, k0, hk1, hk2, hknone⟩ := endpoint_branch1_s5 hA5 hB13 F hF S hS hnoC12 hex2
    by_cases hcom : ∃ (Q : AltPath6 (optRel F S) 5) (k : Fin 6), apI Q = apI P ∧ 0 < k.val ∧ k.val < 5 ∧
        Q.x k = none ∧ k ∈ apD (optRel F S) Q ∩ apE (optRel F S) Q
    · obtain ⟨Q, k, _, hk_pos, hk_lt, hqk, hkM⟩ := hcom
      exact Or.inl (endpoint_branch1a_common hA5 hB13 F hF S hS hnoC12 Q k hk_pos hk_lt hqk hkM)
    · push Not at hcom
      exact Or.inr (endpoint_branch1b_disjoint hA5 hB13 F hF S hS hnoC12 P k0 hk1 hk2 hknone hcom)
  · exact endpoint_branch2_no_match2 hA5 hB13 F hF S hS hex2

end R10Endpoint

end C1
