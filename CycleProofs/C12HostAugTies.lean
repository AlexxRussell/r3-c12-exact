module

public import CycleProofs.C12Common
public import CycleProofs.C12HostR10Base
public import CycleProofs.C12CertTies

@[expose] public section

/-!
# C12HostAugTies: Mixed-Tie Closure of `Aug-C12` (Section 11.4)

Proves `C1.aug_mixed_ties`: given 8 labels, 15 rows complete to the labels in `R ∪ B`
(`Disjoint R B`), a 10-subset `C` of rows missing at most 2 unordered links in `R ∪ B`,
and at most 4 strict rows in each colour, one of `R` or `B` contains a `C_{12}`.
-/

open SimpleGraph Finset

namespace C1

noncomputable section
open scoped Classical

/-! ## Section 1: Elementary Tools (Closure, Linear Forests, Extremal Bounds, Holes) -/

section AugTiesTools

variable {V : Type*}

private lemma card_le_of_inj {α β : Type*} [DecidableEq β] {s : Finset α} {t : Finset β}
    (f : α → β) (hmap : ∀ a ∈ s, f a ∈ t)
    (hinj : ∀ a1 ∈ s, ∀ a2 ∈ s, f a1 = f a2 → a1 = a2) :
    s.card ≤ t.card :=
  Finset.card_le_card_of_injOn f (fun a ha => hmap a (mem_coe.mp ha))
    (fun a1 h1 a2 h2 h => hinj a1 (mem_coe.mp h1) a2 (mem_coe.mp h2) h)

private lemma exists_two_of_card_ge2 {α : Type*} [DecidableEq α] {s : Finset α} (h : 2 ≤ s.card) :
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b := by
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < s.card)
  exact ⟨a, ha, b, hb, hab⟩

private lemma exists_three_of_card_ge3 {α : Type*} [DecidableEq α] {s : Finset α} (h : 3 ≤ s.card) :
    ∃ a ∈ s, ∃ b ∈ s, ∃ c ∈ s, a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
  obtain ⟨b, hb, c, hc, hbc⟩ := exists_two_of_card_ge2 (by rw [card_erase_of_mem ha]; omega : 2 ≤ (s.erase a).card)
  exact ⟨a, ha, b, erase_subset _ _ hb, c, erase_subset _ _ hc,
    (mem_erase.mp hb).1.symm, (mem_erase.mp hc).1.symm, hbc⟩

private lemma exists_four_of_card_ge4 {α : Type*} [DecidableEq α] {s : Finset α} (h : 4 ≤ s.card) :
    ∃ a ∈ s, ∃ b ∈ s, ∃ c ∈ s, ∃ d ∈ s,
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
  obtain ⟨b, hb, c, hc, d, hd, hbc, hbd, hcd⟩ :=
    exists_three_of_card_ge3 (by rw [card_erase_of_mem ha]; omega : 3 ≤ (s.erase a).card)
  exact ⟨a, ha, b, erase_subset _ _ hb, c, erase_subset _ _ hc, d, erase_subset _ _ hd,
    (mem_erase.mp hb).1.symm, (mem_erase.mp hc).1.symm, (mem_erase.mp hd).1.symm, hbc, hbd, hcd⟩

private lemma card_filter_add_neg {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter fun x => ¬ p x).card = s.card :=
  Finset.card_filter_add_card_filter_not p

/-- Prove `Function.Injective f` on `Fin n` in O(1) heartbeats by exhibiting a Finset `S` of card `n`
    contained in `univ.image f`. -/
private lemma injective_of_subset_image {α : Type*} [DecidableEq α] {n : ℕ} (f : Fin n → α)
    (S : Finset α) (hScard : S.card = n) (hsub : S ⊆ univ.image f) :
    Function.Injective f := by
  have h1 : S.card ≤ (univ.image f).card := card_le_card hsub
  have h2 : (univ.image f).card ≤ n := card_image_le.trans (by rw [card_univ, Fintype.card_fin])
  have hEq : (univ.image f).card = (univ : Finset (Fin n)).card := by rw [card_univ, Fintype.card_fin]; omega
  intro a b h
  exact Finset.card_image_iff.mp hEq (mem_coe.mpr (mem_univ a)) (mem_coe.mpr (mem_univ b)) h

/-- Bipartite Bondy-Chvatal closure fixing a set `Fixed` of columns (dummies / reserved cols). -/
private theorem bip_closure_fixed_cols {A B : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] {k : ℕ} (hk : 2 ≤ k)
    (hA : Fintype.card A = k) (hB : Fintype.card B = k)
    (Fixed : Finset B) (H : A → B → Prop) (hno : ¬ HasBipCycle H k) :
    ∃ H' : A → B → Prop,
      (∀ a b, H a b → H' a b) ∧
      (∀ a, ∀ b ∈ Fixed, H' a b ↔ H a b) ∧
      ¬ HasBipCycle H' k ∧
      ∀ a b, b ∉ Fixed → ¬ H' a b →
        (univ.filter (H' a)).card + (univ.filter fun x => H' x b).card ≤ k := by
  suffices h : ∀ m : ℕ, ∀ G : A → B → Prop,
      ((univ ×ˢ univ : Finset (A × B)).filter fun p => p.2 ∉ Fixed ∧ ¬ G p.1 p.2).card = m →
      ¬ HasBipCycle G k →
      ∃ H' : A → B → Prop,
        (∀ a b, G a b → H' a b) ∧
        (∀ a, ∀ b ∈ Fixed, H' a b ↔ G a b) ∧
        ¬ HasBipCycle H' k ∧
        ∀ a b, b ∉ Fixed → ¬ H' a b →
          (univ.filter (H' a)).card + (univ.filter fun x => H' x b).card ≤ k from
    h _ H rfl hno
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro G hm hnoG
    by_cases hex : ∃ a0 b0, b0 ∉ Fixed ∧ ¬ G a0 b0 ∧
        k + 1 ≤ (univ.filter (G a0)).card + (univ.filter fun a => G a b0).card
    · obtain ⟨a0, b0, hb0, hnot, hsum⟩ := hex
      let G' : A → B → Prop := fun a b => G a b ∨ (a = a0 ∧ b = b0)
      have hnoG' : ¬ HasBipCycle G' k := bip_add_edge_no_cycle hk hA hB hnoG a0 b0 hnot hsum
      have hlt : ((univ ×ˢ univ : Finset (A × B)).filter fun p => p.2 ∉ Fixed ∧ ¬ G' p.1 p.2).card < m := by
        rw [← hm]
        refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.mpr ?_)
        · intro p hp
          obtain ⟨hp1, hpf, hng⟩ := mem_filter.mp hp
          exact mem_filter.mpr ⟨hp1, hpf, fun hg => hng (Or.inl hg)⟩
        · exact ⟨(a0, b0), mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩, hb0, hnot⟩,
            fun hp => (mem_filter.mp hp).2.2 (Or.inr ⟨rfl, rfl⟩)⟩
      obtain ⟨H', hsub, hfix, hnoH', hcl⟩ := ih _ hlt G' (by congr 1; apply Finset.filter_congr_decidable) hnoG'
      refine ⟨H', fun a b hab => hsub a b (Or.inl hab), fun a b hb => ?_, hnoH', hcl⟩
      rw [hfix a b hb]; simp only [G', or_iff_left_iff_imp]
      rintro ⟨_, rfl⟩; exact (hb0 hb).elim
    · push Not at hex
      exact ⟨G, fun _ _ h => h, fun _ _ _ => Iff.rfl, hnoG, fun a b hb hnot => by
        have := hex a b hb hnot; omega⟩

/-- Build a `HasBipCycle H k` from a linear forest of `m` pairs inside `Sel` (`|Sel| = k`)
    using `m` prescribed columns `col : Fin m → C` and `k - m` complete columns. -/
private lemma linear_forest_to_bipCycle {α C : Type*} [DecidableEq α]
    [Fintype C] [DecidableEq C] {k m : ℕ} (hk : 2 ≤ k) (hm : m ≤ k)
    {Sel : Finset α} (hSel : Sel.card = k) (hC : Fintype.card C = k)
    {pair : Fin m → α × α} (hf : IsLinearForestPairs Sel pair)
    {H : Sel → C → Prop}
    (col : Fin m → C) (hcol_inj : Function.Injective col)
    (hcol_adj : ∀ r : Fin m,
      ∀ (h1 : (pair r).1 ∈ Sel) (h2 : (pair r).2 ∈ Sel),
        H ⟨(pair r).1, h1⟩ (col r) ∧ H ⟨(pair r).2, h2⟩ (col r))
    (hfull : ∀ (x : Sel) (c : C), (∀ r : Fin m, c ≠ col r) → H x c) :
    HasBipCycle H k := by
  obtain ⟨hsupp, _, v, ord, hord_inj, hord_img, pos, hpos_inj, hpos_eq⟩ := hf
  have hv_card : v = (pairSupp pair).card := by
    rw [← hord_img, card_image_of_injective _ hord_inj, card_univ, Fintype.card_fin]
  have hv_le : v ≤ k := by rw [hv_card, ← hSel]; exact card_le_card hsupp
  let Rem := Sel \ pairSupp pair
  have hRem : Rem.card = k - v := by rw [card_sdiff_of_subset hsupp, hSel, hv_card]
  let eRem : Fin (k - v) ≃ Rem := (Rem.equivFinOfCardEq hRem).symm
  let xs : Fin k → Sel := fun i =>
    if hi : i.val < v then
      ⟨ord ⟨i.val, hi⟩, hsupp (hord_img ▸ mem_image_of_mem ord (mem_univ _))⟩
    else ⟨(eRem ⟨i.val - v, by omega⟩).1, sdiff_subset (eRem _).2⟩
  have hxs_inj : Function.Injective xs := by
    intro a b hEq
    have hv' := congrArg Subtype.val hEq
    dsimp only [xs] at hv'
    split_ifs at hv' with ha hb hb
    · have := congrArg Fin.val (hord_inj hv'); dsimp only at this; exact Fin.ext this
    · exfalso
      change ord ⟨a.val, ha⟩ = (eRem ⟨b.val - v, by omega⟩).1 at hv'
      have h1 : ord ⟨a.val, ha⟩ ∈ pairSupp pair := hord_img ▸ mem_image_of_mem ord (mem_univ _)
      exact (mem_sdiff.mp (eRem ⟨b.val - v, by omega⟩).2).2 (hv' ▸ h1)
    · exfalso
      change (eRem ⟨a.val - v, by omega⟩).1 = ord ⟨b.val, hb⟩ at hv'
      have h1 : ord ⟨b.val, hb⟩ ∈ pairSupp pair := hord_img ▸ mem_image_of_mem ord (mem_univ _)
      exact (mem_sdiff.mp (eRem ⟨a.val - v, by omega⟩).2).2 (hv'.symm ▸ h1)
    · have := congrArg Fin.val (eRem.injective (Subtype.ext hv')); dsimp only at this
      exact Fin.ext (by omega)
  let posK : Fin m → Fin k := fun r => ⟨(pos r).val, by omega⟩
  have hposK_inj : Function.Injective posK := fun a b h => by
    have hv' := congrArg Fin.val h; dsimp only [posK] at hv'
    exact hpos_inj (Fin.ext hv')
  let posSet : Finset (Fin k) := univ.image posK
  let colSet : Finset C := univ.image col
  have hposSet_c : posSet.card = m := by
    rw [card_image_of_injective _ hposK_inj, card_univ, Fintype.card_fin]
  have hcolSet_c : colSet.card = m := by
    rw [card_image_of_injective _ hcol_inj, card_univ, Fintype.card_fin]
  have hcompl_eq : (univ \ posSet).card = (univ \ colSet).card := by
    rw [card_sdiff_of_subset (subset_univ _), card_sdiff_of_subset (subset_univ _),
      card_univ, card_univ, Fintype.card_fin, hC, hposSet_c, hcolSet_c]
  let eComp : ↥(univ \ posSet) ≃ ↥(univ \ colSet) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hcompl_eq])
  let ys : Fin k → C := fun i =>
    if h : ∃ r : Fin m, posK r = i then col h.choose
    else (eComp ⟨i, mem_sdiff.mpr ⟨mem_univ i, fun hm => by
      obtain ⟨r, _, hr⟩ := mem_image.mp hm; exact h ⟨r, hr⟩⟩⟩).1
  have hys_inj : Function.Injective ys := by
    intro a b hEq; dsimp only [ys] at hEq
    split_ifs at hEq with ha hb hb
    · rw [← ha.choose_spec, ← hb.choose_spec, hcol_inj hEq]
    · exfalso
      have hnot := (mem_sdiff.mp (eComp ⟨b, mem_sdiff.mpr ⟨mem_univ b, fun hm => by
        obtain ⟨r, _, hr⟩ := mem_image.mp hm; exact hb ⟨r, hr⟩⟩⟩).2).2
      exact hnot (hEq ▸ mem_image_of_mem col (mem_univ _))
    · exfalso
      have hnot := (mem_sdiff.mp (eComp ⟨a, mem_sdiff.mpr ⟨mem_univ a, fun hm => by
        obtain ⟨r, _, hr⟩ := mem_image.mp hm; exact ha ⟨r, hr⟩⟩⟩).2).2
      exact hnot (hEq.symm ▸ mem_image_of_mem col (mem_univ _))
    · exact congrArg Subtype.val (eComp.injective (Subtype.ext hEq))
  refine ⟨xs, ys, hxs_inj, hys_inj, fun i => ?_⟩
  dsimp only [ys]
  split_ifs with hex
  · set r := hex.choose
    have hr_eq : posK r = i := hex.choose_spec
    obtain ⟨hlt, hpair⟩ := hpos_eq r
    have hi_val : i.val = (pos r).val := congrArg Fin.val hr_eq.symm
    have hxi : (xs i).1 = ord (pos r) := by
      dsimp only [xs]; rw [dite_eq_left (by omega)]
      exact congrArg ord (Fin.ext hi_val)
    have hnext : (⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = ⟨(pos r).val + 1, by omega⟩ :=
      Fin.ext (by dsimp only; rw [hi_val, Nat.mod_eq_of_lt (by omega)])
    have hxnext : (xs ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩).1 = ord ⟨(pos r).val + 1, hlt⟩ := by
      rw [hnext]; dsimp only [xs]; rw [dite_eq_left hlt]
    have hp1 : (pair r).1 ∈ Sel := hsupp (mem_biUnion.mpr ⟨r, mem_univ r, by simp⟩)
    have hp2 : (pair r).2 ∈ Sel := hsupp (mem_biUnion.mpr ⟨r, mem_univ r, by simp⟩)
    obtain ⟨ha1, ha2⟩ := hcol_adj r hp1 hp2
    have hmem1 : (xs i).1 ∈ ({(pair r).1, (pair r).2} : Finset α) := by
      rw [hxi, ← hpair]; simp
    have hmem2 : (xs ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩).1 ∈ ({(pair r).1, (pair r).2} : Finset α) := by
      rw [hxnext, ← hpair]; simp
    simp only [mem_insert, mem_singleton] at hmem1 hmem2
    constructor
    · rcases hmem1 with h1 | h1
      · convert ha1 using 1 <;> exact Subtype.ext h1
      · convert ha2 using 1 <;> exact Subtype.ext h1
    · rcases hmem2 with h2 | h2
      · convert ha1 using 1 <;> exact Subtype.ext h2
      · convert ha2 using 1 <;> exact Subtype.ext h2
  · let ci : ↥(univ \ posSet) := ⟨i, mem_sdiff.mpr ⟨mem_univ i, fun hm => by
      obtain ⟨r, _, hr⟩ := mem_image.mp hm; exact hex ⟨r, hr⟩⟩⟩
    have hnotcol : ∀ r : Fin m, (eComp ci).1 ≠ col r := fun r hEq =>
      (mem_sdiff.mp (eComp ci).2).2 (hEq ▸ mem_image_of_mem col (mem_univ r))
    exact ⟨hfull _ _ hnotcol, hfull _ _ hnotcol⟩

/-! ### 1.1 Hole & Edge Counting on `C` and `Labs × Rows` -/

/-- Ordered missing non-diagonal pairs inside a vertex set `S` for `R ∪ B`. -/
private def holePairs [DecidableEq V] (R B : SimpleGraph V) (S : Finset V) : Finset (V × V) :=
  (S ×ˢ S).filter fun p => p.1 ≠ p.2 ∧ ¬ R.Adj p.1 p.2 ∧ ¬ B.Adj p.1 p.2

private lemma holePairs_mono [DecidableEq V] {R B : SimpleGraph V} {S T : Finset V} (hST : S ⊆ T) :
    holePairs R B S ⊆ holePairs R B T :=
  filter_subset_filter _ (product_subset_product hST hST)

private lemma holeDeg_le_two [DecidableEq V] {R B : SimpleGraph V} {C : Finset V}
    (hH : (holePairs R B C).card ≤ 4) {x : V} (hx : x ∈ C) :
    (C.filter fun y => x ≠ y ∧ ¬ R.Adj x y ∧ ¬ B.Adj x y).card ≤ 2 := by
  let Sx := C.filter fun y => x ≠ y ∧ ¬ R.Adj x y ∧ ¬ B.Adj x y
  let A := Sx.image (fun y => (x, y))
  let B' := Sx.image (fun y => (y, x))
  have hdisj : Disjoint A B' := Finset.disjoint_left.mpr fun p h1 h2 => by
    obtain ⟨y1, _, rfl⟩ := mem_image.mp h1
    obtain ⟨y2, hy2, hEq⟩ := mem_image.mp h2
    exact (mem_filter.mp hy2).2.1 (Prod.mk.inj hEq).1.symm
  have hsub : A ∪ B' ⊆ holePairs R B C := union_subset
    (fun p hp => by
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hp
      obtain ⟨hyC, hne, hnR, hnB⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨mem_product.mpr ⟨hx, hyC⟩, hne, hnR, hnB⟩)
    (fun p hp => by
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hp
      obtain ⟨hyC, hne, hnR, hnB⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨mem_product.mpr ⟨hyC, hx⟩, hne.symm, fun h => hnR h.symm, fun h => hnB h.symm⟩)
  have hcA : A.card = Sx.card := card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).2
  have hcB : B'.card = Sx.card := card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).1
  have hle := (card_union_of_disjoint hdisj).symm.le.trans ((card_le_card hsub).trans hH)
  change Sx.card ≤ 2; omega

private lemma sum_holeDeg_le [DecidableEq V] {R B : SimpleGraph V} {C S : Finset V}
    (hSC : S ⊆ C) (hH : (holePairs R B C).card ≤ 4) :
    ∑ x ∈ S, (C.filter fun y => x ≠ y ∧ ¬ R.Adj x y ∧ ¬ B.Adj x y).card ≤ 4 := by
  have hEq : ∑ x ∈ S, (C.filter fun y => x ≠ y ∧ ¬ R.Adj x y ∧ ¬ B.Adj x y).card =
      ((S ×ˢ C).filter fun p => p.1 ≠ p.2 ∧ ¬ R.Adj p.1 p.2 ∧ ¬ B.Adj p.1 p.2).card := by
    rw [Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.card_filter]
  rw [hEq]
  exact (card_le_card (filter_subset_filter _ (product_subset_product_left hSC))).trans hH

private lemma crossHoles_le_two [DecidableEq V] {R B : SimpleGraph V} {C A B' : Finset V}
    (hAC : A ⊆ C) (hBC : B' ⊆ C) (hdisj : Disjoint A B') (hH : (holePairs R B C).card ≤ 4) :
    ((A ×ˢ B').filter fun p => ¬ R.Adj p.1 p.2 ∧ ¬ B.Adj p.1 p.2).card ≤ 2 := by
  let X := (A ×ˢ B').filter fun p => ¬ R.Adj p.1 p.2 ∧ ¬ B.Adj p.1 p.2
  let X' := X.image Prod.swap
  have hdj : Disjoint X X' := Finset.disjoint_left.mpr fun p h1 h2 => by
    obtain ⟨q, hq, rfl⟩ := mem_image.mp h2
    have hqA := (mem_product.mp (mem_filter.mp hq).1).1
    have hpB := (mem_product.mp (mem_filter.mp h1).1).2
    exact Finset.disjoint_left.mp hdisj hqA hpB
  have hsub : X ∪ X' ⊆ holePairs R B C := union_subset
    (fun p hp => by
      obtain ⟨hpm, hnR, hnB⟩ := mem_filter.mp hp
      obtain ⟨ha, hb⟩ := mem_product.mp hpm
      exact mem_filter.mpr ⟨mem_product.mpr ⟨hAC ha, hBC hb⟩,
        fun h => Finset.disjoint_left.mp hdisj ha (h ▸ hb), hnR, hnB⟩)
    (fun p hp => by
      obtain ⟨q, hq, rfl⟩ := mem_image.mp hp
      obtain ⟨hqm, hnR, hnB⟩ := mem_filter.mp hq
      obtain ⟨ha, hb⟩ := mem_product.mp hqm
      exact mem_filter.mpr ⟨mem_product.mpr ⟨hBC hb, hAC ha⟩,
        fun h => Finset.disjoint_left.mp hdisj ha ((show q.2 = q.1 from h).symm ▸ hb),
        fun h => hnR h.symm, fun h => hnB h.symm⟩)
  have hc' : X'.card = X.card := card_image_of_injective _ Prod.swap_injective
  have hle := (card_union_of_disjoint hdj).symm.le.trans ((card_le_card hsub).trans hH)
  change X.card ≤ 2; omega

private lemma sum_crossHoles_le_two [DecidableEq V] {R B : SimpleGraph V} {C A B' : Finset V}
    (hAC : A ⊆ C) (hBC : B' ⊆ C) (hdisj : Disjoint A B') (hH : (holePairs R B C).card ≤ 4) :
    ∑ a ∈ A, (B'.filter fun b => ¬ R.Adj a b ∧ ¬ B.Adj a b).card ≤ 2 := by
  have hEq : ∑ a ∈ A, (B'.filter fun b => ¬ R.Adj a b ∧ ¬ B.Adj a b).card =
      ((A ×ˢ B').filter fun p => ¬ R.Adj p.1 p.2 ∧ ¬ B.Adj p.1 p.2).card := by
    rw [Finset.card_filter, Finset.sum_product]
    exact Finset.sum_congr rfl fun a _ => by rw [Finset.card_filter]
  rw [hEq]
  exact crossHoles_le_two hAC hBC hdisj hH

private lemma edgeCount_RB_ge [DecidableEq V] {R B : SimpleGraph V} (hRB : Disjoint R B)
    {C S : Finset V} (hSC : S ⊆ C) (hH : (holePairs R B C).card ≤ 4) :
    S.card * (S.card - 1) ≤ 2 * (edgeCountIn R S + edgeCountIn B S) + 4 := by
  have h1 := two_mul_edgeCountIn R S
  have h2 := two_mul_edgeCountIn B S
  have hdisj : Disjoint ((S ×ˢ S).filter fun p => R.Adj p.1 p.2)
      ((S ×ˢ S).filter fun p => B.Adj p.1 p.2) :=
    Finset.disjoint_left.mpr fun p h1 h2 =>
      SimpleGraph.disjoint_left.mp hRB p.1 p.2 (mem_filter.mp h1).2 (mem_filter.mp h2).2
  have hcov : S.offDiag ⊆ ((S ×ˢ S).filter fun p => R.Adj p.1 p.2) ∪
      ((S ×ˢ S).filter fun p => B.Adj p.1 p.2) ∪ holePairs R B S := by
    intro p hp
    obtain ⟨h1, h2, hne⟩ := mem_offDiag.mp hp
    by_cases hR : R.Adj p.1 p.2
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_product.mpr ⟨h1, h2⟩, hR⟩))
    · by_cases hB : B.Adj p.1 p.2
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_product.mpr ⟨h1, h2⟩, hB⟩))
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_product.mpr ⟨h1, h2⟩, hne, hR, hB⟩)
  have hle := (card_le_card hcov).trans (card_union_le _ _)
  rw [card_union_of_disjoint hdisj, offDiag_card, ← Nat.mul_sub_one] at hle
  have hHS : (holePairs R B S).card ≤ 4 := (card_le_card (holePairs_mono hSC)).trans hH
  change S.card * (S.card - 1) ≤ orderedEdgesIn R S + orderedEdgesIn B S + (holePairs R B S).card at hle
  omega

private lemma rb_adj_iff_not [DecidableEq V] {R B : SimpleGraph V} (hRB : Disjoint R B)
    {Labs Rows : Finset V} (hcross : ∀ a ∈ Labs, ∀ r ∈ Rows, R.Adj a r ∨ B.Adj a r)
    {r a : V} (hr : r ∈ Rows) (ha : a ∈ Labs) :
    B.Adj r a ↔ ¬ R.Adj r a :=
  ⟨fun hB hR => SimpleGraph.disjoint_left.mp hRB r a hR hB,
   fun hnR => (hcross a ha r hr).resolve_left (fun h => hnR h.symm) |>.symm⟩

private lemma rb_deg_sum_eq_8 [DecidableEq V] {R B : SimpleGraph V} (hRB : Disjoint R B)
    {Labs Rows : Finset V} (hLabs : Labs.card = 8)
    (hcross : ∀ a ∈ Labs, ∀ r ∈ Rows, R.Adj a r ∨ B.Adj a r)
    {r : V} (hr : r ∈ Rows) :
    (Labs.filter (R.Adj r)).card + (Labs.filter (B.Adj r)).card = 8 := by
  have hEq : Labs.filter (B.Adj r) = Labs.filter fun a => ¬ R.Adj r a := by
    ext a; simp only [mem_filter]
    exact ⟨fun ⟨ha, hB⟩ => ⟨ha, (rb_adj_iff_not hRB hcross hr ha).mp hB⟩,
      fun ⟨ha, hnR⟩ => ⟨ha, (rb_adj_iff_not hRB hcross hr ha).mpr hnR⟩⟩
  rw [hEq, card_filter_add_neg, hLabs]

/-! ### 1.2 Linear-Forest Block Representation & One-Pair Extension -/

/-- Consecutive pairs of a single block list `b`. -/
private def blockPairs {α : Type*} : List α → List (α × α)
  | [] => []
  | [_] => []
  | a :: b :: t => (a, b) :: blockPairs (b :: t)

private lemma blockPairs_length {α : Type*} : ∀ b : List α, 1 ≤ b.length → (blockPairs b).length = b.length - 1
  | [], h => by simp at h
  | [_], _ => rfl
  | _ :: b :: t, _ => by
      simp only [blockPairs, List.length_cons]
      have ih := blockPairs_length (b :: t) (by simp)
      simp only [List.length_cons] at ih ⊢; omega

private lemma mem_blockPairs_iff {α : Type*} : ∀ (b : List α) (p : α × α),
    p ∈ blockPairs b ↔ ∃ (i : ℕ) (h : i + 1 < b.length), b[i]'(by omega) = p.1 ∧ b[i + 1]'h = p.2
  | [], _ => by simp [blockPairs]
  | [_], _ => by simp [blockPairs]
  | a :: c :: t, p => by
      simp only [blockPairs, List.mem_cons]
      constructor
      · rintro (rfl | hmem)
        · exact ⟨0, by simp, rfl, rfl⟩
        · obtain ⟨i, hi, h1, h2⟩ := (mem_blockPairs_iff (c :: t) p).mp hmem
          exact ⟨i + 1, by simp only [List.length_cons] at hi ⊢; omega, h1, h2⟩
      · rintro ⟨i, hi, h1, h2⟩
        cases i with
        | zero => left; exact Prod.ext h1.symm h2.symm
        | succ k =>
          right
          exact (mem_blockPairs_iff (c :: t) p).mpr ⟨k, by simp only [List.length_cons] at hi ⊢; omega, h1, h2⟩

private lemma mem_blockPairs_reverse {α : Type*} (b : List α) (p : α × α) :
    p ∈ blockPairs b.reverse ↔ (p.2, p.1) ∈ blockPairs b := by
  rw [mem_blockPairs_iff, mem_blockPairs_iff]
  constructor
  · rintro ⟨i, hi, h1, h2⟩
    rw [List.length_reverse] at hi
    refine ⟨b.length - 2 - i, by omega, ?_, ?_⟩
    · rw [List.getElem_reverse] at h2
      convert h2 using 2 <;> omega
    · rw [List.getElem_reverse] at h1
      convert h1 using 2 <;> omega
  · rintro ⟨i, hi, h1, h2⟩
    refine ⟨b.length - 2 - i, by rw [List.length_reverse]; omega, ?_, ?_⟩
    · rw [List.getElem_reverse]; convert h2 using 2 <;> omega
    · rw [List.getElem_reverse]; convert h1 using 2 <;> omega

private lemma blockPairs_append {α : Type*} : ∀ (b1 b2 : List α) (h1 : b1 ≠ []) (h2 : b2 ≠ []),
    blockPairs (b1 ++ b2) = blockPairs b1 ++ [(b1.getLast h1, b2.head h2)] ++ blockPairs b2
  | [], _, h1, _ => (h1 rfl).elim
  | [a], b :: t, _, _ => by simp [blockPairs]
  | a :: c :: t, b2, _, h2 => by
      have hne : c :: t ≠ [] := List.cons_ne_nil c t
      have ih := blockPairs_append (c :: t) b2 hne h2
      rw [List.cons_append] at ih
      simp only [List.cons_append, blockPairs, List.getLast_cons hne]
      rw [ih]

/-- Build `IsLinearForestPairs M pair` from a list of vertex-disjoint blocks of length `≥ 2`
    whose consecutive pairs cover `pair` (up to unordered pair equality). -/
private lemma isLinearForestPairs_of_blocks {α : Type*} [DecidableEq α] {M : Finset α}
    {j : ℕ} {pair : Fin j → α × α}
    (blocks : List (List α))
    (hnd : blocks.flatten.Nodup)
    (_hlen : ∀ b ∈ blocks, 2 ≤ b.length)
    (hsubM : ∀ x ∈ blocks.flatten, x ∈ M)
    (hcov : ∀ x ∈ blocks.flatten, x ∈ pairSupp pair)
    (hmap : ∀ r : Fin j, ∃ b ∈ blocks, (pair r ∈ blockPairs b ∨ ((pair r).2, (pair r).1) ∈ blockPairs b))
    (huniq : ∀ r1 r2 : Fin j, ({(pair r1).1, (pair r1).2} : Finset α) = {(pair r2).1, (pair r2).2} → r1 = r2) :
    IsLinearForestPairs M pair := by
  set L := blocks.flatten with hL_def
  have hsub_pair : pairSupp pair ⊆ M := by
    intro x hx
    obtain ⟨r, _, hr⟩ := mem_biUnion.mp hx
    obtain ⟨b, hb, hp | hp⟩ := hmap r
    · obtain ⟨i, hi, h1, h2⟩ := (mem_blockPairs_iff b _).mp hp
      simp only [mem_insert, mem_singleton] at hr
      rcases hr with rfl | rfl
      · exact hsubM _ (List.mem_flatten.mpr ⟨b, hb, h1 ▸ List.getElem_mem _⟩)
      · exact hsubM _ (List.mem_flatten.mpr ⟨b, hb, h2 ▸ List.getElem_mem _⟩)
    · obtain ⟨i, hi, h1, h2⟩ := (mem_blockPairs_iff b _).mp hp
      dsimp only at h1 h2
      simp only [mem_insert, mem_singleton] at hr
      rcases hr with rfl | rfl
      · exact hsubM _ (List.mem_flatten.mpr ⟨b, hb, h2 ▸ List.getElem_mem _⟩)
      · exact hsubM _ (List.mem_flatten.mpr ⟨b, hb, h1 ▸ List.getElem_mem _⟩)
  -- For every `b ∈ blocks` and consecutive index `i` in `b`, there is a corresponding index in `L`.
  have hflat_pos : ∀ (bs : List (List α)) (b : List α), b ∈ bs →
      ∃ (off : ℕ) (hoff : off + b.length ≤ bs.flatten.length),
        ∀ (i : ℕ) (hi : i < b.length), bs.flatten[off + i]'(by omega) = b[i]'hi := by
    intro bs
    induction bs with
    | nil => intro b hb; simp at hb
    | cons h t ih =>
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hbt
      · refine ⟨0, by simp, fun i hi => ?_⟩
        simp only [List.flatten_cons, Nat.zero_add]
        exact List.getElem_append_left hi
      · obtain ⟨off, hoff, hget⟩ := ih b hbt
        refine ⟨h.length + off, by simp only [List.flatten_cons, List.length_append]; omega, fun i hi => ?_⟩
        simp only [List.flatten_cons]
        rw [List.getElem_append_right (by omega)]
        convert hget i hi using 2 <;> omega
  have hne_pair : ∀ r : Fin j, (pair r).1 ≠ (pair r).2 := by
    intro r hEq
    obtain ⟨b, hb, hp | hp⟩ := hmap r
    · obtain ⟨i, hi, h1, h2⟩ := (mem_blockPairs_iff b _).mp hp
      obtain ⟨off, hoff, hget⟩ := hflat_pos blocks b hb
      rw [← hL_def] at hoff
      have hL1 : L[off + i]'(by omega) = L[off + (i + 1)]'(by omega) := by
        rw [hget i (by omega), hget (i + 1) hi, h1, h2, hEq]
      have := (List.Nodup.getElem_inj_iff hnd).mp hL1; omega
    · obtain ⟨i, hi, h1, h2⟩ := (mem_blockPairs_iff b _).mp hp
      dsimp only at h1 h2
      obtain ⟨off, hoff, hget⟩ := hflat_pos blocks b hb
      rw [← hL_def] at hoff
      have hL1 : L[off + i]'(by omega) = L[off + (i + 1)]'(by omega) := by
        rw [hget i (by omega), hget (i + 1) hi, h1, h2, hEq]
      have := (List.Nodup.getElem_inj_iff hnd).mp hL1; omega
  let ord : Fin L.length → α := fun i => L[i.val]'i.isLt
  have hord_inj : Function.Injective ord := fun a b h =>
    Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp h)
  have hord_img : univ.image ord = pairSupp pair := by
    ext x; simp only [mem_image, mem_univ, true_and, ord]
    constructor
    · rintro ⟨i, rfl⟩; exact hcov _ (List.getElem_mem _)
    · intro hx
      obtain ⟨r, _, hr⟩ := mem_biUnion.mp hx
      obtain ⟨b, hb, hp | hp⟩ := hmap r
      · obtain ⟨i, hi, h1, h2⟩ := (mem_blockPairs_iff b _).mp hp
        have hmemL : x ∈ L := by
          simp only [mem_insert, mem_singleton] at hr
          rcases hr with rfl | rfl
          · exact List.mem_flatten.mpr ⟨b, hb, h1 ▸ List.getElem_mem _⟩
          · exact List.mem_flatten.mpr ⟨b, hb, h2 ▸ List.getElem_mem _⟩
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hmemL
        exact ⟨⟨k, hk⟩, rfl⟩
      · obtain ⟨i, hi, h1, h2⟩ := (mem_blockPairs_iff b _).mp hp
        dsimp only at h1 h2
        have hmemL : x ∈ L := by
          simp only [mem_insert, mem_singleton] at hr
          rcases hr with rfl | rfl
          · exact List.mem_flatten.mpr ⟨b, hb, h2 ▸ List.getElem_mem _⟩
          · exact List.mem_flatten.mpr ⟨b, hb, h1 ▸ List.getElem_mem _⟩
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hmemL
        exact ⟨⟨k, hk⟩, rfl⟩
  have hpos_ex : ∀ r : Fin j, ∃ p : Fin L.length, ∃ h : p.val + 1 < L.length,
      ({ord p, ord ⟨p.val + 1, h⟩} : Finset α) = {(pair r).1, (pair r).2} := by
    intro r
    obtain ⟨b, hb, hp | hp⟩ := hmap r
    · obtain ⟨i, hi, h1, h2⟩ := (mem_blockPairs_iff b _).mp hp
      obtain ⟨off, hoff, hget⟩ := hflat_pos blocks b hb
      rw [← hL_def] at hoff
      refine ⟨⟨off + i, by omega⟩, by dsimp only; omega, ?_⟩
      dsimp only [ord]
      have hL2 : L[off + i + 1]'(by omega) = (pair r).2 := by
        have hEq1 : L[off + i + 1]'(by omega) = blocks.flatten[off + (i + 1)]'(by omega) := by
          simp only [hL_def]; congr 1
        rw [hEq1, hget (i + 1) hi, h2]
      rw [hget i (by omega), hL2, h1]
    · obtain ⟨i, hi, h1, h2⟩ := (mem_blockPairs_iff b _).mp hp
      dsimp only at h1 h2
      obtain ⟨off, hoff, hget⟩ := hflat_pos blocks b hb
      rw [← hL_def] at hoff
      refine ⟨⟨off + i, by omega⟩, by dsimp only; omega, ?_⟩
      dsimp only [ord]
      have hL2 : L[off + i + 1]'(by omega) = (pair r).1 := by
        have hEq1 : L[off + i + 1]'(by omega) = blocks.flatten[off + (i + 1)]'(by omega) := by
          simp only [hL_def]; congr 1
        rw [hEq1, hget (i + 1) hi, h2]
      rw [hget i (by omega), hL2, h1, Finset.pair_comm]
  choose pos hpos_spec using hpos_ex
  have hpos_inj : Function.Injective pos := by
    intro r1 r2 hEq
    obtain ⟨h1, heq1⟩ := hpos_spec r1
    obtain ⟨h2, heq2⟩ := hpos_spec r2
    have hset : ({(pair r1).1, (pair r1).2} : Finset α) = {(pair r2).1, (pair r2).2} := by
      rw [← heq1, ← heq2]
      have h1' : (⟨(pos r1).val + 1, h1⟩ : Fin L.length) = ⟨(pos r2).val + 1, h2⟩ :=
        Fin.ext (congrArg (fun p : Fin L.length => p.val + 1) hEq)
      have ho1 : ord (pos r1) = ord (pos r2) := congrArg ord hEq
      have ho2 : ord ⟨(pos r1).val + 1, h1⟩ = ord ⟨(pos r2).val + 1, h2⟩ := congrArg ord h1'
      rw [ho1, ho2]
    exact huniq r1 r2 hset
  exact ⟨hsub_pair, hne_pair, L.length, ord, hord_inj, hord_img, pos, hpos_inj, hpos_spec⟩

/-- Fast constructor: given vertex-disjoint blocks of length `≥ 2` inside `M` whose consecutive pairs
    have total count `j`, the canonical indexed pair list `fun r => (blocks.flatMap blockPairs)[r.val]`
    automatically satisfies `IsLinearForestPairs M pair` in O(1) heartbeats! -/
private lemma isLinearForestPairs_of_blockPairs {α : Type*} [DecidableEq α] {M : Finset α}
    {j : ℕ} (blocks : List (List α))
    (hnd : blocks.flatten.Nodup)
    (hlen : ∀ b ∈ blocks, 2 ≤ b.length)
    (hsubM : ∀ x ∈ blocks.flatten, x ∈ M)
    (hcard : (blocks.flatMap blockPairs).length = j) :
    let pair : Fin j → α × α := fun r => (blocks.flatMap blockPairs)[r.val]'(by omega)
    IsLinearForestPairs M pair ∧ ∀ r : Fin j, pair r ∈ blocks.flatMap blockPairs := by
  intro pair
  set bp := blocks.flatMap blockPairs with hbp_def
  have hbp_one : ∀ l : List α, l.Nodup → (blockPairs l).Nodup := by
    intro l; induction l with
    | nil => intro _; simp [blockPairs]
    | cons a t ih =>
      cases t with
      | nil => intro _; simp [blockPairs]
      | cons b s =>
        intro hnd'; rw [List.nodup_cons] at hnd'
        simp only [blockPairs, List.nodup_cons]
        refine ⟨fun hm => ?_, ih hnd'.2⟩
        obtain ⟨i, hi, h1, _⟩ := (mem_blockPairs_iff (b :: s) (a, b)).mp hm
        dsimp only at h1; exact hnd'.1 (h1 ▸ List.getElem_mem _)
  have hbp_nd : bp.Nodup := by
    have hrec : ∀ bs : List (List α), bs.flatten.Nodup → (bs.flatMap blockPairs).Nodup := by
      intro bs; induction bs with
      | nil => intro _; simp
      | cons b t ih =>
        intro hnd'; rw [List.flatten_cons, List.nodup_append] at hnd'
        rw [List.flatMap_cons, List.nodup_append]
        refine ⟨hbp_one b hnd'.1, ih hnd'.2.1, fun p hp1 q hq2 hEq => ?_⟩
        subst hEq
        obtain ⟨i, hi, h1, _⟩ := (mem_blockPairs_iff b p).mp hp1
        obtain ⟨b', hb', hpb'⟩ := List.mem_flatMap.mp hq2
        obtain ⟨i', hi', h1', _⟩ := (mem_blockPairs_iff b' p).mp hpb'
        exact hnd'.2.2 p.1 (h1 ▸ List.getElem_mem _) p.1 (List.mem_flatten.mpr ⟨b', hb', h1' ▸ List.getElem_mem _⟩) rfl
    exact hrec blocks hnd
  have hno_rev : ∀ p ∈ bp, (p.2, p.1) ∉ bp := by
    have hrec : ∀ bs : List (List α), bs.flatten.Nodup → ∀ p ∈ bs.flatMap blockPairs, (p.2, p.1) ∉ bs.flatMap blockPairs := by
      intro bs; induction bs with
      | nil => intro _ _ hp; simp at hp
      | cons b t ih =>
        intro hnd' p hp1 hp2
        rw [List.flatten_cons, List.nodup_append] at hnd'
        rw [List.flatMap_cons, List.mem_append] at hp1 hp2
        rcases hp1 with h1 | h1 <;> rcases hp2 with h2 | h2
        · obtain ⟨i1, _, ha, hb⟩ := (mem_blockPairs_iff b p).mp h1
          obtain ⟨i2, _, hc, hd⟩ := (mem_blockPairs_iff b (p.2, p.1)).mp h2
          dsimp only at hc hd
          have e1 := (List.Nodup.getElem_inj_iff hnd'.1).mp (ha.trans hd.symm)
          have e2 := (List.Nodup.getElem_inj_iff hnd'.1).mp (hb.trans hc.symm)
          omega
        · obtain ⟨i1, _, ha, _⟩ := (mem_blockPairs_iff b p).mp h1
          obtain ⟨b', hb', hpb'⟩ := List.mem_flatMap.mp h2
          obtain ⟨i2, _, _, hd⟩ := (mem_blockPairs_iff b' (p.2, p.1)).mp hpb'
          dsimp only at hd
          exact hnd'.2.2 p.1 (ha ▸ List.getElem_mem _) p.1 (List.mem_flatten.mpr ⟨b', hb', hd ▸ List.getElem_mem _⟩) rfl
        · obtain ⟨b', hb', hpb'⟩ := List.mem_flatMap.mp h1
          obtain ⟨i1, _, ha, _⟩ := (mem_blockPairs_iff b' p).mp hpb'
          obtain ⟨i2, _, _, hd⟩ := (mem_blockPairs_iff b (p.2, p.1)).mp h2
          dsimp only at hd
          exact hnd'.2.2 p.1 (hd ▸ List.getElem_mem _) p.1 (List.mem_flatten.mpr ⟨b', hb', ha ▸ List.getElem_mem _⟩) rfl
        · exact ih hnd'.2.1 p h1 h2
    exact hrec blocks hnd
  have hne_bp : ∀ p ∈ bp, p.1 ≠ p.2 := by
    intro p hp hEq
    obtain ⟨b, hb, hpb⟩ := List.mem_flatMap.mp hp
    obtain ⟨i, hi, h1, h2⟩ := (mem_blockPairs_iff b p).mp hpb
    have hnd_b := (List.nodup_flatten.mp hnd).1 b hb
    have := (List.Nodup.getElem_inj_iff hnd_b).mp (h1.trans (hEq.trans h2.symm)); omega
  refine ⟨isLinearForestPairs_of_blocks blocks hnd hlen hsubM ?_ ?_ ?_, fun r => List.getElem_mem _⟩
  · intro x hx
    obtain ⟨b, hb, hxb⟩ := List.mem_flatten.mp hx
    have hbl := hlen b hb
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hxb
    have hex_p : ∃ p ∈ blockPairs b, b[i] = p.1 ∨ b[i] = p.2 := by
      by_cases hlt : i + 1 < b.length
      · exact ⟨(b[i], b[i + 1]), (mem_blockPairs_iff b _).mpr ⟨i, hlt, rfl, rfl⟩, Or.inl rfl⟩
      · exact ⟨(b[i - 1]'(by omega), b[i]), (mem_blockPairs_iff b _).mpr ⟨i - 1, by omega, rfl, by congr 1; omega⟩, Or.inr rfl⟩
    obtain ⟨p, hpb, hxp⟩ := hex_p
    have hpm : p ∈ bp := List.mem_flatMap.mpr ⟨b, hb, hpb⟩
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hpm
    refine mem_biUnion.mpr ⟨⟨k, by omega⟩, mem_univ _, ?_⟩
    simp only [mem_insert, mem_singleton, pair]; exact hxp
  · intro r
    obtain ⟨b, hb, hpb⟩ := List.mem_flatMap.mp (List.getElem_mem (l := bp) (n := r.val) (by omega))
    exact ⟨b, hb, Or.inl hpb⟩
  · intro r1 r2 hE
    have h1 : (pair r1).1 ∈ ({(pair r2).1, (pair r2).2} : Finset α) := hE ▸ by simp
    have h2 : (pair r1).2 ∈ ({(pair r2).1, (pair r2).2} : Finset α) := hE ▸ by simp
    have hne1 := hne_bp (pair r1) (List.getElem_mem _)
    simp only [mem_insert, mem_singleton] at h1 h2
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact (hne1 (h1.trans h2.symm)).elim
    · exact Fin.ext ((List.Nodup.getElem_inj_iff hbp_nd).mp (Prod.ext h1 h2))
    · exact (hno_rev (pair r2) (List.getElem_mem _) ((show pair r1 = ((pair r2).2, (pair r2).1) from Prod.ext h1 h2) ▸ List.getElem_mem _)).elim
    · exact (hne1 (h1.trans h2.symm)).elim

/-- Split a list `L` of length `v` into contiguous blocks at every index `i ∉ P`. -/
private def splitAtGaps {α : Type*} (L : List α) (inP : ℕ → Bool) (start : ℕ) : List (List α) :=
  match L with
  | [] => []
  | [x] => [[x]]
  | x :: y :: t =>
      match splitAtGaps (y :: t) inP (start + 1) with
      | [] => [[x]]
      | b :: bs => if inP start then (x :: b) :: bs else [x] :: b :: bs

private lemma splitAtGaps_flatten {α : Type*} : ∀ (L : List α) (inP : ℕ → Bool) (start : ℕ),
    (splitAtGaps L inP start).flatten = L
  | [], _, _ => rfl
  | [x], _, _ => rfl
  | x :: y :: t, inP, start => by
      dsimp only [splitAtGaps]
      have ih := splitAtGaps_flatten (y :: t) inP (start + 1)
      cases h : splitAtGaps (y :: t) inP (start + 1) with
      | nil => rw [h] at ih; cases ih
      | cons b bs =>
        rw [h] at ih
        cases inP start
        · simp [ih]
        · simp only [↓reduceIte, List.flatten_cons, List.cons_append]
          rw [List.flatten_cons] at ih; rw [ih]

private lemma splitAtGaps_ne_nil {α : Type*} : ∀ (L : List α) (inP : ℕ → Bool) (start : ℕ),
    ∀ b ∈ splitAtGaps L inP start, b ≠ []
  | [], _, _, _, hb => by simp [splitAtGaps] at hb
  | [x], _, _, b, hb => by simp [splitAtGaps] at hb; rw [hb]; simp
  | x :: y :: t, inP, start, b, hb => by
      dsimp only [splitAtGaps] at hb
      have ih := splitAtGaps_ne_nil (y :: t) inP (start + 1)
      cases h : splitAtGaps (y :: t) inP (start + 1) with
      | nil => rw [h] at hb; simp at hb; rw [hb]; simp
      | cons c cs =>
        rw [h] at hb
        cases hbool : inP start <;> simp only [hbool, Bool.false_eq_true, ↓reduceIte, List.mem_cons] at hb
        · rcases hb with rfl | rfl | hcs
          · simp
          · exact ih b (h ▸ List.mem_cons_self)
          · exact ih b (h ▸ List.mem_cons_of_mem _ hcs)
        · rcases hb with rfl | hcs
          · simp
          · exact ih b (h ▸ List.mem_cons_of_mem _ hcs)

private lemma splitAtGaps_blockPairs_iff {α : Type*} :
    ∀ (L : List α) (inP : ℕ → Bool) (start : ℕ) (p : α × α),
      (∃ b ∈ splitAtGaps L inP start, p ∈ blockPairs b) ↔
      ∃ (i : ℕ) (h : i + 1 < L.length), inP (start + i) = true ∧ L[i]'(by omega) = p.1 ∧ L[i + 1]'h = p.2
  | [], _, _, _ => by simp [splitAtGaps]
  | [x], _, _, _ => by simp [splitAtGaps, blockPairs]
  | x :: y :: t, inP, start, p => by
      dsimp only [splitAtGaps]
      have ih := splitAtGaps_blockPairs_iff (y :: t) inP (start + 1) p
      have hflat := splitAtGaps_flatten (y :: t) inP (start + 1)
      cases h : splitAtGaps (y :: t) inP (start + 1) with
      | nil => rw [h] at hflat; cases hflat
      | cons c cs =>
        rw [h] at ih hflat
        have hc_ne : c ≠ [] := splitAtGaps_ne_nil (y :: t) inP (start + 1) c (h ▸ List.mem_cons_self)
        obtain ⟨c0, ct, rfl⟩ := List.exists_cons_of_ne_nil hc_ne
        have hc0 : c0 = y := by
          simp only [List.flatten_cons, List.cons_append] at hflat
          exact (List.cons.inj hflat).1
        subst hc0
        cases hbool : inP start <;> simp only [↓reduceIte, Bool.false_eq_true]
        · constructor
          · rintro ⟨b, hb, hpb⟩
            simp only [List.mem_cons] at hb
            rcases hb with rfl | rfl | hcs
            · simp [blockPairs] at hpb
            · obtain ⟨i, hi, hin, h1, h2⟩ := ih.mp ⟨c0 :: ct, List.mem_cons_self, hpb⟩
              exact ⟨i + 1, by simp only [List.length_cons] at hi ⊢; omega, by rw [show start + (i + 1) = start + 1 + i by omega]; exact hin, h1, h2⟩
            · obtain ⟨i, hi, hin, h1, h2⟩ := ih.mp ⟨b, List.mem_cons_of_mem _ hcs, hpb⟩
              exact ⟨i + 1, by simp only [List.length_cons] at hi ⊢; omega, by rw [show start + (i + 1) = start + 1 + i by omega]; exact hin, h1, h2⟩
          · rintro ⟨i, hi, hin, h1, h2⟩
            cases i with
            | zero => simp [hbool] at hin
            | succ k =>
              have hk : inP (start + 1 + k) = true := by rw [show start + 1 + k = start + (k + 1) by omega]; exact hin
              obtain ⟨b, hb, hpb⟩ := ih.mpr ⟨k, by simp only [List.length_cons] at hi ⊢; omega, hk, h1, h2⟩
              exact ⟨b, List.mem_cons_of_mem _ hb, hpb⟩
        · constructor
          · rintro ⟨b, hb, hpb⟩
            simp only [List.mem_cons] at hb
            rcases hb with rfl | hcs
            · simp only [blockPairs, List.mem_cons] at hpb
              rcases hpb with rfl | hpb'
              · exact ⟨0, by simp, by simpa using hbool, rfl, rfl⟩
              · obtain ⟨i, hi, hin, h1, h2⟩ := ih.mp ⟨c0 :: ct, List.mem_cons_self, hpb'⟩
                exact ⟨i + 1, by simp only [List.length_cons] at hi ⊢; omega, by rw [show start + (i + 1) = start + 1 + i by omega]; exact hin, h1, h2⟩
            · obtain ⟨i, hi, hin, h1, h2⟩ := ih.mp ⟨b, List.mem_cons_of_mem _ hcs, hpb⟩
              exact ⟨i + 1, by simp only [List.length_cons] at hi ⊢; omega, by rw [show start + (i + 1) = start + 1 + i by omega]; exact hin, h1, h2⟩
          · rintro ⟨i, hi, hin, h1, h2⟩
            cases i with
            | zero =>
              refine ⟨x :: c0 :: ct, List.mem_cons_self, ?_⟩
              simp only [blockPairs, List.mem_cons]; left; exact Prod.ext h1.symm h2.symm
            | succ k =>
              have hk : inP (start + 1 + k) = true := by rw [show start + 1 + k = start + (k + 1) by omega]; exact hin
              obtain ⟨b, hb, hpb⟩ := ih.mpr ⟨k, by simp only [List.length_cons] at hi ⊢; omega, hk, h1, h2⟩
              rcases List.mem_cons.mp hb with rfl | hcs
              · exact ⟨x :: c0 :: ct, List.mem_cons_self, List.mem_cons_of_mem _ hpb⟩
              · exact ⟨b, List.mem_cons_of_mem _ hcs, hpb⟩

private lemma splitAtGaps_length_sum {α : Type*} (L : List α) (inP : ℕ → Bool) (start : ℕ) :
    (splitAtGaps L inP start).flatten.length = L.length := by
  rw [splitAtGaps_flatten]

/-- Saturated vertices of a block list (strictly internal vertices of every block). -/
private def blocksSat {α : Type*} [DecidableEq α] (blocks : List (List α)) : Finset α :=
  (blocks.flatten).toFinset.filter fun x =>
    ∃ b ∈ blocks, x ∈ b ∧ b.head? ≠ some x ∧ b.getLast? ≠ some x

private lemma blocks_card_sat {α : Type*} [DecidableEq α] (blocks : List (List α))
    (hnd : blocks.flatten.Nodup) (hlen : ∀ b ∈ blocks, 2 ≤ b.length) :
    (blocksSat blocks).card = blocks.flatten.length - 2 * blocks.length := by
  let All := blocks.flatten.toFinset
  let Ends := All.filter fun x => ¬ ∃ b ∈ blocks, x ∈ b ∧ b.head? ≠ some x ∧ b.getLast? ≠ some x
  have hAll : All.card = blocks.flatten.length := List.toFinset_card_of_nodup hnd
  have hsum : (blocksSat blocks).card + Ends.card = All.card := by
    change (All.filter fun x => ∃ b ∈ blocks, x ∈ b ∧ b.head? ≠ some x ∧ b.getLast? ≠ some x).card +
      (All.filter fun x => ¬ ∃ b ∈ blocks, x ∈ b ∧ b.head? ≠ some x ∧ b.getLast? ≠ some x).card = All.card
    exact card_filter_add_neg All _
  -- Every block contributes 2 distinct ends (head and getLast), pairwise disjoint across blocks!
  have hEnds : Ends.card = 2 * blocks.length := by
    have hdisj_b : ∀ b1 ∈ blocks, ∀ b2 ∈ blocks, b1 ≠ b2 → ∀ x ∈ b1, x ∉ b2 := by
      have hpw := List.nodup_flatten.mp hnd
      intro b1 hb1 b2 hb2 hne x hx1 hx2
      have hidx : ∀ l : List (List α), l.Pairwise List.Disjoint →
          ∀ a ∈ l, ∀ c ∈ l, a ≠ c → List.Disjoint a c := by
        intro l; induction l with
        | nil => intro _ a ha; simp at ha
        | cons h t ih =>
          intro hp a ha c hc hne'
          rw [List.pairwise_cons] at hp
          rcases List.mem_cons.mp ha with rfl | hat <;> rcases List.mem_cons.mp hc with rfl | hct
          · exact (hne' rfl).elim
          · exact hp.1 c hct
          · exact (hp.1 a hat).symm
          · exact ih hp.2 a hat c hct hne'
      exact hidx blocks hpw.2 b1 hb1 b2 hb2 hne hx1 hx2
    have hb_nd : ∀ b ∈ blocks, b.Nodup := (List.nodup_flatten.mp hnd).1
    have hmemE : ∀ x, x ∈ Ends ↔ ∃ b ∈ blocks, b.head? = some x ∨ b.getLast? = some x := by
      intro x; simp only [Ends, All, mem_filter, List.mem_toFinset, List.mem_flatten, not_exists, not_and]
      constructor
      · rintro ⟨⟨b, hb, hxb⟩, hnot⟩
        have := hnot b hb hxb
        by_cases h1 : b.head? = some x
        · exact ⟨b, hb, Or.inl h1⟩
        · by_cases h2 : b.getLast? = some x
          · exact ⟨b, hb, Or.inr h2⟩
          · exact (this h1 h2).elim
      · rintro ⟨b, hb, h1 | h2⟩
        · have hxb : x ∈ b := List.mem_of_head? h1
          refine ⟨⟨b, hb, hxb⟩, fun b' hb' hxb' hh hl => ?_⟩
          by_cases hEq : b' = b
          · subst hEq; exact hh h1
          · exact hdisj_b b hb b' hb' (Ne.symm hEq) x hxb hxb'
        · have hxb : x ∈ b := List.mem_of_getLast? h2
          refine ⟨⟨b, hb, hxb⟩, fun b' hb' hxb' hh hl => ?_⟩
          by_cases hEq : b' = b
          · subst hEq; exact hl h2
          · exact hdisj_b b hb b' hb' (Ne.symm hEq) x hxb hxb'
    let f : Fin blocks.length × Bool → α := fun p =>
      let b := blocks[p.1.val]'p.1.isLt
      have hne : b ≠ [] := fun h => by have := hlen b (List.getElem_mem _); rw [h] at this; simp at this
      if p.2 then b.head hne else b.getLast hne
    have hblocks_nd : blocks.Nodup := by
      have hpw := (List.nodup_flatten.mp hnd).2
      rw [List.nodup_iff_pairwise_ne, List.pairwise_iff_getElem]
      rw [List.pairwise_iff_getElem] at hpw
      intro i j hi hj hij hEq
      have hb_ne : blocks[i]'hi ≠ [] := fun h => by
        have h2 := hlen (blocks[i]'hi) (List.getElem_mem hi); rw [h] at h2; simp at h2
      obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hb_ne
      exact hpw i j hi hj hij hx (hEq ▸ hx)
    have hf_inj : Function.Injective f := by
      intro ⟨i1, t1⟩ ⟨i2, t2⟩ hEq
      dsimp only [f] at hEq
      have hne1 : blocks[i1.val]'i1.isLt ≠ [] := fun h => by
        have h2 := hlen (blocks[i1.val]'i1.isLt) (List.getElem_mem i1.isLt); rw [h] at h2; simp at h2
      have hne2 : blocks[i2.val]'i2.isLt ≠ [] := fun h => by
        have h2 := hlen (blocks[i2.val]'i2.isLt) (List.getElem_mem i2.isLt); rw [h] at h2; simp at h2
      have hm1 : (if t1 then (blocks[i1.val]'i1.isLt).head hne1 else (blocks[i1.val]'i1.isLt).getLast hne1) ∈ blocks[i1.val]'i1.isLt := by
        cases t1 <;> simp [List.head_mem, List.getLast_mem]
      have hm2 : (if t2 then (blocks[i2.val]'i2.isLt).head hne2 else (blocks[i2.val]'i2.isLt).getLast hne2) ∈ blocks[i2.val]'i2.isLt := by
        cases t2 <;> simp [List.head_mem, List.getLast_mem]
      have hi : i1 = i2 := by
        by_contra hne
        have hbn : blocks[i1.val]'i1.isLt ≠ blocks[i2.val]'i2.isLt := fun h =>
          hne (Fin.ext ((List.Nodup.getElem_inj_iff hblocks_nd).mp h))
        exact hdisj_b _ (List.getElem_mem _) _ (List.getElem_mem _) hbn _ hm1 (hEq ▸ hm2)
      subst hi
      have hht : (blocks[i1.val]'i1.isLt).head hne1 ≠ (blocks[i1.val]'i1.isLt).getLast hne1 := by
        rw [List.head_eq_getElem, List.getLast_eq_getElem]
        intro h
        have hlen2 := hlen (blocks[i1.val]'i1.isLt) (List.getElem_mem i1.isLt)
        have := (List.Nodup.getElem_inj_iff (hb_nd (blocks[i1.val]'i1.isLt) (List.getElem_mem i1.isLt))).mp h
        omega
      cases t1 <;> cases t2 <;> simp only [↓reduceIte, Bool.false_eq_true] at hEq
      · rfl
      · exact (hht hEq.symm).elim
      · exact (hht hEq).elim
      · rfl
    have hEnds_eq : Ends = univ.image f := by
      ext x; rw [hmemE, mem_image]
      constructor
      · rintro ⟨b, hb, h1 | h2⟩
        · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb
          refine ⟨(⟨i, hi⟩, true), mem_univ _, ?_⟩
          dsimp only [f]; rw [ite_eq_left rfl]
          have hne : blocks[i]'hi ≠ [] := fun h => by
            have h2' := hlen (blocks[i]'hi) (List.getElem_mem hi); rw [h] at h2'; simp at h2'
          rw [List.head?_eq_some_head hne] at h1; exact Option.some.inj h1
        · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb
          refine ⟨(⟨i, hi⟩, false), mem_univ _, ?_⟩
          dsimp only [f]; rw [ite_eq_right Bool.false_ne_true]
          have hne : blocks[i]'hi ≠ [] := fun h => by
            have h2' := hlen (blocks[i]'hi) (List.getElem_mem hi); rw [h] at h2'; simp at h2'
          rw [List.getLast?_eq_some_getLast hne] at h2; exact Option.some.inj h2
      · rintro ⟨⟨i, t⟩, _, rfl⟩
        refine ⟨blocks[i.val]'i.isLt, List.getElem_mem _, ?_⟩
        have hne : blocks[i.val]'i.isLt ≠ [] := fun h => by
          have h2' := hlen (blocks[i.val]'i.isLt) (List.getElem_mem i.isLt); rw [h] at h2'; simp at h2'
        cases t <;> dsimp only [f]
        · right; rw [ite_eq_right Bool.false_ne_true, List.getLast?_eq_some_getLast hne]
        · left; rw [ite_eq_left rfl, List.head?_eq_some_head hne]
    rw [hEnds_eq, card_image_of_injective _ hf_inj, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm]
  omega

/-- Extract a block decomposition from ANY `IsLinearForestPairs M pair`. -/
private lemma isLinearForestPairs_to_blocks {α : Type*} [DecidableEq α] {M : Finset α}
    {j : ℕ} {pair : Fin j → α × α} (hlin : IsLinearForestPairs M pair) :
    ∃ blocks : List (List α),
      blocks.flatten.Nodup ∧
      (∀ b ∈ blocks, 2 ≤ b.length) ∧
      blocks.flatten.toFinset = pairSupp pair ∧
      blocks.flatten.length = (pairSupp pair).card ∧
      blocks.length = (pairSupp pair).card - j ∧
      (blocksSat blocks).card = 2 * j - (pairSupp pair).card ∧
      (∀ r : Fin j, ∃ b ∈ blocks, pair r ∈ blockPairs b ∨ ((pair r).2, (pair r).1) ∈ blockPairs b) ∧
      (∀ r1 r2 : Fin j, ({(pair r1).1, (pair r1).2} : Finset α) = {(pair r2).1, (pair r2).2} → r1 = r2) := by
  obtain ⟨hsupp, hne, v, ord, hord_inj, hord_img, pos, hpos_inj, hpos_eq⟩ := hlin
  let L : List α := List.ofFn ord
  have hL_len : L.length = v := List.length_ofFn
  have hL_nd : L.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro ⟨i1, h1⟩ ⟨i2, h2⟩ hEq
    simp only [L, List.getElem_ofFn] at hEq
    have := congrArg Fin.val (hord_inj hEq); dsimp only at this
    exact Fin.ext this
  have hL_finset : L.toFinset = pairSupp pair := by
    ext x; rw [← hord_img, List.mem_toFinset, mem_image]
    simp only [L, List.mem_ofFn, mem_univ, true_and]
  have hv_card : v = (pairSupp pair).card := by
    rw [← hL_finset, List.toFinset_card_of_nodup hL_nd, hL_len]
  let inP : ℕ → Bool := fun i => decide (∃ r : Fin j, (pos r).val = i)
  let blocks := splitAtGaps L inP 0
  have hflat : blocks.flatten = L := splitAtGaps_flatten L inP 0
  have hnd : blocks.flatten.Nodup := hflat ▸ hL_nd
  have hbp : ∀ (p : α × α), (∃ b ∈ blocks, p ∈ blockPairs b) ↔
      ∃ (i : ℕ) (h : i + 1 < v), (∃ r : Fin j, (pos r).val = i) ∧
        ord ⟨i, by omega⟩ = p.1 ∧ ord ⟨i + 1, h⟩ = p.2 := by
    intro p
    rw [splitAtGaps_blockPairs_iff]
    simp only [Nat.zero_add, inP, decide_eq_true_eq, L, List.length_ofFn, List.getElem_ofFn]
  have hmap : ∀ r : Fin j, ∃ b ∈ blocks, pair r ∈ blockPairs b ∨ ((pair r).2, (pair r).1) ∈ blockPairs b := by
    intro r
    obtain ⟨hlt, hpair⟩ := hpos_eq r
    have hmem : ∃ b ∈ blocks, (ord (pos r), ord ⟨(pos r).val + 1, hlt⟩) ∈ blockPairs b :=
      (hbp _).mpr ⟨(pos r).val, hlt, ⟨r, rfl⟩, rfl, rfl⟩
    obtain ⟨b, hb, hp⟩ := hmem
    have h1 : ord (pos r) ∈ ({(pair r).1, (pair r).2} : Finset α) := hpair ▸ by simp
    have h2 : ord ⟨(pos r).val + 1, hlt⟩ ∈ ({(pair r).1, (pair r).2} : Finset α) := hpair ▸ by simp
    have hne_ord : ord (pos r) ≠ ord ⟨(pos r).val + 1, hlt⟩ := fun h => by
      have := congrArg Fin.val (hord_inj h); dsimp only at this; omega
    simp only [mem_insert, mem_singleton] at h1 h2
    refine ⟨b, hb, ?_⟩
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact (hne_ord (h1.trans h2.symm)).elim
    · left; rwa [h1, h2] at hp
    · right; rwa [h1, h2] at hp
    · exact (hne_ord (h1.trans h2.symm)).elim
  have huniq : ∀ r1 r2 : Fin j, ({(pair r1).1, (pair r1).2} : Finset α) = {(pair r2).1, (pair r2).2} → r1 = r2 := by
    intro r1 r2 hEq
    obtain ⟨h1, heq1⟩ := hpos_eq r1
    obtain ⟨h2, heq2⟩ := hpos_eq r2
    rw [← heq1, ← heq2] at hEq
    have hmem1 : ord (pos r1) ∈ ({ord (pos r2), ord ⟨(pos r2).val + 1, h2⟩} : Finset α) := hEq ▸ by simp
    have hmem2 : ord ⟨(pos r1).val + 1, h1⟩ ∈ ({ord (pos r2), ord ⟨(pos r2).val + 1, h2⟩} : Finset α) := hEq ▸ by simp
    simp only [mem_insert, mem_singleton] at hmem1 hmem2
    rcases hmem1 with hm1 | hm1 <;> rcases hmem2 with hm2 | hm2
    · have := congrArg Fin.val (hord_inj hm1); have := congrArg Fin.val (hord_inj hm2); dsimp only at *; omega
    · exact hpos_inj (hord_inj hm1)
    · have := congrArg Fin.val (hord_inj hm1); have := congrArg Fin.val (hord_inj hm2); dsimp only at *; omega
    · have := congrArg Fin.val (hord_inj hm1); have := congrArg Fin.val (hord_inj hm2); dsimp only at *; omega
  have hlen : ∀ b ∈ blocks, 2 ≤ b.length := by
    intro b hb
    have hb_ne := splitAtGaps_ne_nil L inP 0 b hb
    by_contra hlt2
    have hb1 : b.length = 1 := by
      have : 0 < b.length := List.length_pos_of_ne_nil hb_ne; omega
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp hb1
    have hxL : x ∈ L := hflat ▸ List.mem_flatten.mpr ⟨[x], hb, List.mem_singleton_self x⟩
    have hxS : x ∈ pairSupp pair := hL_finset ▸ List.mem_toFinset.mpr hxL
    obtain ⟨r, _, hr⟩ := mem_biUnion.mp hxS
    obtain ⟨b', hb', hp | hp⟩ := hmap r
    · obtain ⟨i, hi, h1, h2⟩ := (mem_blockPairs_iff b' _).mp hp
      have hxb' : x ∈ b' := by
        simp only [mem_insert, mem_singleton] at hr
        rcases hr with rfl | rfl
        · exact h1 ▸ List.getElem_mem _
        · exact h2 ▸ List.getElem_mem _
      have hb'len : 2 ≤ b'.length := by omega
      have hne_bb' : [x] ≠ b' := fun h => by rw [← h] at hb'len; simp at hb'len
      have hpw := (List.nodup_flatten.mp hnd).2
      have hdisj_b : ∀ l : List (List α), l.Pairwise List.Disjoint →
          ∀ a ∈ l, ∀ c ∈ l, a ≠ c → List.Disjoint a c := by
        intro l; induction l with
        | nil => intro _ a ha; simp at ha
        | cons h t ih =>
          intro hpw' a ha c hc hne'
          rw [List.pairwise_cons] at hpw'
          rcases List.mem_cons.mp ha with rfl | hat <;> rcases List.mem_cons.mp hc with rfl | hct
          · exact (hne' rfl).elim
          · exact hpw'.1 c hct
          · exact (hpw'.1 a hat).symm
          · exact ih hpw'.2 a hat c hct hne'
      exact hdisj_b blocks hpw [x] hb b' hb' hne_bb' (List.mem_singleton_self x) hxb'
    · obtain ⟨i, hi, h1, h2⟩ := (mem_blockPairs_iff b' _).mp hp
      dsimp only at h1 h2
      have hxb' : x ∈ b' := by
        simp only [mem_insert, mem_singleton] at hr
        rcases hr with rfl | rfl
        · exact h2 ▸ List.getElem_mem _
        · exact h1 ▸ List.getElem_mem _
      have hb'len : 2 ≤ b'.length := by omega
      have hne_bb' : [x] ≠ b' := fun h => by rw [← h] at hb'len; simp at hb'len
      have hpw := (List.nodup_flatten.mp hnd).2
      have hdisj_b : ∀ l : List (List α), l.Pairwise List.Disjoint →
          ∀ a ∈ l, ∀ c ∈ l, a ≠ c → List.Disjoint a c := by
        intro l; induction l with
        | nil => intro _ a ha; simp at ha
        | cons h t ih =>
          intro hpw' a ha c hc hne'
          rw [List.pairwise_cons] at hpw'
          rcases List.mem_cons.mp ha with rfl | hat <;> rcases List.mem_cons.mp hc with rfl | hct
          · exact (hne' rfl).elim
          · exact hpw'.1 c hct
          · exact (hpw'.1 a hat).symm
          · exact ih hpw'.2 a hat c hct hne'
      exact hdisj_b blocks hpw [x] hb b' hb' hne_bb' (List.mem_singleton_self x) hxb'
  -- Count pairs across all blocks: `∑ b ∈ blocks, (b.length - 1) = j` -> `blocks.length = v - j`!
  have hsum_bp : (blocks.map (fun b => (blockPairs b).length)).sum = j := by
    have hall_len : (blocks.flatMap blockPairs).length = (blocks.map (fun b => (blockPairs b).length)).sum := by
      induction blocks with
      | nil => rfl
      | cons b bs ih => simp [ih]
    rw [← hall_len]
    have hbp_nd : (blocks.flatMap blockPairs).Nodup := by
      have hbp_one : ∀ b : List α, b.Nodup → (blockPairs b).Nodup := by
        intro b; induction b with
        | nil => intro _; simp [blockPairs]
        | cons x xs ihb =>
          cases xs with
          | nil => intro _; simp [blockPairs]
          | cons y ys =>
            intro hnd_xy; rw [List.nodup_cons] at hnd_xy
            simp only [blockPairs, List.nodup_cons]
            refine ⟨fun hm => ?_, ihb hnd_xy.2⟩
            obtain ⟨i, hi, h1, _⟩ := (mem_blockPairs_iff (y :: ys) (x, y)).mp hm
            dsimp only at h1
            exact hnd_xy.1 (h1 ▸ List.getElem_mem _)
      have hmem_inj : ∀ (bs : List (List α)), bs.flatten.Nodup → (bs.flatMap blockPairs).Nodup := by
        intro bs
        induction bs with
        | nil => intro _; simp
        | cons b t ih =>
          intro hnd'
          rw [List.flatten_cons, List.nodup_append] at hnd'
          rw [List.flatMap_cons, List.nodup_append]
          refine ⟨hbp_one b hnd'.1, ih hnd'.2.1, ?_⟩
          intro p hp1 q hq2 hEq; subst hEq
          obtain ⟨i, hi, h1, _⟩ := (mem_blockPairs_iff b p).mp hp1
          obtain ⟨b', hb', hpb'⟩ := List.mem_flatMap.mp hq2
          obtain ⟨i', hi', h1', _⟩ := (mem_blockPairs_iff b' p).mp hpb'
          exact hnd'.2.2 p.1 (h1 ▸ List.getElem_mem _) p.1 (List.mem_flatten.mpr ⟨b', hb', h1' ▸ List.getElem_mem _⟩) rfl
      exact hmem_inj blocks hnd
    have hset_eq : (blocks.flatMap blockPairs).toFinset =
        (univ : Finset (Fin j)).image (fun r => (ord (pos r), ord ⟨(pos r).val + 1, (hpos_eq r).1⟩)) := by
      ext p; simp only [List.mem_toFinset, List.mem_flatMap, mem_image, mem_univ, true_and]
      rw [hbp]
      constructor
      · rintro ⟨i, hi, ⟨r, rfl⟩, h1, h2⟩
        exact ⟨r, Prod.ext h1 h2⟩
      · rintro ⟨r, rfl⟩
        exact ⟨(pos r).val, (hpos_eq r).1, ⟨r, rfl⟩, rfl, rfl⟩
    rw [← List.toFinset_card_of_nodup hbp_nd, hset_eq, card_image_of_injective, card_univ, Fintype.card_fin]
    intro r1 r2 hEq
    exact hpos_inj (hord_inj (Prod.mk.inj hEq).1)
  have hblen_add : (blocks.map (fun b => (blockPairs b).length)).sum + blocks.length = blocks.flatten.length := by
    have hsub_len : ∀ bs : List (List α), (∀ b ∈ bs, 1 ≤ b.length) →
        (bs.map (fun b => (blockPairs b).length)).sum + bs.length = bs.flatten.length := by
      intro bs; induction bs with
      | nil => intro _; rfl
      | cons b t ih =>
        intro hl
        have hb1 := hl b List.mem_cons_self
        have h1 := blockPairs_length b hb1
        have h2 := ih fun c hc => hl c (List.mem_cons_of_mem _ hc)
        simp only [List.map_cons, List.sum_cons, List.length_cons, List.flatten_cons, List.length_append]
        omega
    exact hsub_len blocks fun b hb => by have := hlen b hb; omega
  have hblen : blocks.length = (pairSupp pair).card - j := by
    rw [hsum_bp, hflat, hL_len, hv_card] at hblen_add; omega
  have hsat : (blocksSat blocks).card = 2 * j - (pairSupp pair).card := by
    have hfl : blocks.flatten.length = (pairSupp pair).card := by rw [hflat, hL_len, hv_card]
    rw [blocks_card_sat blocks hnd hlen, hfl, hblen]
    have h2 : 2 * blocks.length ≤ blocks.flatten.length := by
      have hge2 : ∀ bs : List (List α), (∀ b ∈ bs, 2 ≤ b.length) → 2 * bs.length ≤ bs.flatten.length := by
        intro bs; induction bs with
        | nil => intro _; simp
        | cons b t ih =>
          intro hl
          have := hl b List.mem_cons_self
          have := ih fun c hc => hl c (List.mem_cons_of_mem _ hc)
          simp only [List.length_cons, List.flatten_cons, List.length_append]; omega
      exact hge2 blocks hlen
    rw [hfl, hblen] at h2
    omega
  exact ⟨blocks, hnd, hlen, by rw [hflat, hL_finset], by rw [hflat, hL_len, hv_card], hblen, hsat, hmap, huniq⟩

/-- Extend a linear forest `pair : Fin j → α × α` in `M` by ONE pair `(u, w)` whenever `u ≠ w ∈ M`
    are both unsaturated (`∉ blocksSat blocks`) and NOT the two ends of the same block! -/
private lemma blocks_extend_pair {α : Type*} [DecidableEq α] {M : Finset α}
    {j : ℕ} {pair : Fin j → α × α}
    (blocks : List (List α))
    (hnd : blocks.flatten.Nodup)
    (hlen : ∀ b ∈ blocks, 2 ≤ b.length)
    (hsupp : blocks.flatten.toFinset = pairSupp pair)
    (hsubM : pairSupp pair ⊆ M)
    (hmap : ∀ r : Fin j, ∃ b ∈ blocks, pair r ∈ blockPairs b ∨ ((pair r).2, (pair r).1) ∈ blockPairs b)
    (huniq : ∀ r1 r2 : Fin j, ({(pair r1).1, (pair r1).2} : Finset α) = {(pair r2).1, (pair r2).2} → r1 = r2)
    {u w : α} (hu : u ∈ M) (hw : w ∈ M) (huw : u ≠ w)
    (hu_unsat : u ∉ blocksSat blocks) (hw_unsat : w ∉ blocksSat blocks)
    (hdiff_block : ∀ b ∈ blocks, ¬ (u ∈ b ∧ w ∈ b)) :
    let pair' : Fin (j + 1) → α × α := fun r =>
      if hr : r.val < j then pair ⟨r.val, hr⟩ else (u, w)
    IsLinearForestPairs M pair' ∧ pairSupp pair' = insert u (insert w (pairSupp pair)) := by
  intro pair'
  have hSupp_eq : pairSupp pair' = insert u (insert w (pairSupp pair)) := by
    ext x; simp only [pairSupp, mem_biUnion, mem_univ, true_and, mem_insert, mem_singleton]
    constructor
    · rintro ⟨r, hr⟩
      dsimp only [pair'] at hr
      split_ifs at hr with hlt
      · exact Or.inr (Or.inr ⟨⟨r.val, hlt⟩, hr⟩)
      · rcases hr with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr (Or.inl rfl)]
    · rintro (rfl | rfl | ⟨r, hr⟩)
      · exact ⟨⟨j, Nat.lt_succ_self j⟩, by simp [pair']⟩
      · exact ⟨⟨j, Nat.lt_succ_self j⟩, by simp [pair']⟩
      · exact ⟨⟨r.val, Nat.lt_succ_of_lt r.isLt⟩, by simp [pair', r.isLt, hr]⟩
  refine ⟨?_, hSupp_eq⟩
  have huniq' : ∀ r1 r2 : Fin (j + 1), ({(pair' r1).1, (pair' r1).2} : Finset α) = {(pair' r2).1, (pair' r2).2} → r1 = r2 := by
    intro r1 r2 hEq
    have hnot_old : ∀ r : Fin j, ({(pair r).1, (pair r).2} : Finset α) ≠ {u, w} := by
      intro r hE
      obtain ⟨b, hb, hp | hp⟩ := hmap r
      · obtain ⟨i, hi, h1, h2⟩ := (mem_blockPairs_iff b _).mp hp
        have hm1 : (pair r).1 ∈ b := h1 ▸ List.getElem_mem _
        have hm2 : (pair r).2 ∈ b := h2 ▸ List.getElem_mem _
        have hu_in : u ∈ ({(pair r).1, (pair r).2} : Finset α) := hE ▸ by simp
        have hw_in : w ∈ ({(pair r).1, (pair r).2} : Finset α) := hE ▸ by simp
        simp only [mem_insert, mem_singleton] at hu_in hw_in
        exact hdiff_block b hb ⟨by rcases hu_in with rfl | rfl <;> assumption,
          by rcases hw_in with rfl | rfl <;> assumption⟩
      · obtain ⟨i, hi, h1, h2⟩ := (mem_blockPairs_iff b _).mp hp
        dsimp only at h1 h2
        have hm1 : (pair r).1 ∈ b := h2 ▸ List.getElem_mem _
        have hm2 : (pair r).2 ∈ b := h1 ▸ List.getElem_mem _
        have hu_in : u ∈ ({(pair r).1, (pair r).2} : Finset α) := hE ▸ by simp
        have hw_in : w ∈ ({(pair r).1, (pair r).2} : Finset α) := hE ▸ by simp
        simp only [mem_insert, mem_singleton] at hu_in hw_in
        exact hdiff_block b hb ⟨by rcases hu_in with rfl | rfl <;> assumption,
          by rcases hw_in with rfl | rfl <;> assumption⟩
    dsimp only [pair'] at hEq
    split_ifs at hEq with h1 h2 h2
    · have := congrArg Fin.val (huniq ⟨r1.val, h1⟩ ⟨r2.val, h2⟩ hEq); dsimp only at this; exact Fin.ext this
    · exact (hnot_old ⟨r1.val, h1⟩ hEq).elim
    · exact (hnot_old ⟨r2.val, h2⟩ hEq.symm).elim
    · have := r1.isLt; have := r2.isLt; exact Fin.ext (by omega)
  -- Helper to orient a block `b` containing an unsaturated vertex `x` so `x` is at the end (or start).
  have horient_last : ∀ b ∈ blocks, ∀ x ∈ b, x ∉ blocksSat blocks →
      ∃ b' : List α, (b' = b ∨ b' = b.reverse) ∧ b' ≠ [] ∧ b'.getLast? = some x := by
    intro b hb x hxb hunsat
    have hb_ne : b ≠ [] := fun h => by have := hlen b hb; rw [h] at this; simp at this
    by_cases hl : b.getLast? = some x
    · exact ⟨b, Or.inl rfl, hb_ne, hl⟩
    · have hh : b.head? = some x := by
        by_contra hnh
        apply hunsat
        exact mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_flatten.mpr ⟨b, hb, hxb⟩), b, hb, hxb, hnh, hl⟩
      refine ⟨b.reverse, Or.inr rfl, List.reverse_ne_nil_iff.mpr hb_ne, ?_⟩
      rw [List.getLast?_reverse]; exact hh
  have horient_head : ∀ b ∈ blocks, ∀ x ∈ b, x ∉ blocksSat blocks →
      ∃ b' : List α, (b' = b ∨ b' = b.reverse) ∧ b' ≠ [] ∧ b'.head? = some x := by
    intro b hb x hxb hunsat
    obtain ⟨b', hrev, hne, hl⟩ := horient_last b hb x hxb hunsat
    refine ⟨b'.reverse, ?_, List.reverse_ne_nil_iff.mpr hne, by rw [List.head?_reverse]; exact hl⟩
    rcases hrev with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl (List.reverse_reverse b)
  -- Helper: remove a specific element `b` from a nodup list `bs`.
  have hblocks_nd : blocks.Nodup := by
    have hpw := (List.nodup_flatten.mp hnd).2
    rw [List.nodup_iff_pairwise_ne, List.pairwise_iff_getElem]
    rw [List.pairwise_iff_getElem] at hpw
    intro i j hi hj hij hEq
    have hb_ne : blocks[i]'hi ≠ [] := fun h => by
      have h2 := hlen (blocks[i]'hi) (List.getElem_mem hi); rw [h] at h2; simp at h2
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hb_ne
    exact hpw i j hi hj hij hx (hEq ▸ hx)
  have hmem_flat_M : ∀ x ∈ blocks.flatten, x ∈ M := fun x hx =>
    hsubM (hsupp ▸ List.mem_toFinset.mpr hx)
  have hmem_flat_S : ∀ x ∈ blocks.flatten, x ∈ pairSupp pair' := fun x hx => by
    rw [hSupp_eq]; exact mem_insert_of_mem (mem_insert_of_mem (hsupp ▸ List.mem_toFinset.mpr hx))
  by_cases hu_in : u ∈ blocks.flatten <;> by_cases hw_in : w ∈ blocks.flatten
  · -- Both `u, w` lie in distinct blocks `b1, b2 ∈ blocks`: orient and merge `b1' ++ b2'`!
    obtain ⟨b1, hb1, hub1⟩ := List.mem_flatten.mp hu_in
    obtain ⟨b2, hb2, hwb2⟩ := List.mem_flatten.mp hw_in
    have hb12 : b1 ≠ b2 := fun h => hdiff_block b1 hb1 ⟨hub1, h ▸ hwb2⟩
    obtain ⟨b1', h1r, h1ne, h1last⟩ := horient_last b1 hb1 u hub1 hu_unsat
    obtain ⟨b2', h2r, h2ne, h2head⟩ := horient_head b2 hb2 w hwb2 hw_unsat
    let rest := (blocks.erase b1).erase b2
    have hperm_blocks : blocks.Perm (b1 :: b2 :: rest) := by
      have h1 : blocks.Perm (b1 :: blocks.erase b1) := List.perm_cons_erase hb1
      have hb2_er : b2 ∈ blocks.erase b1 := (List.mem_erase_of_ne hb12.symm).mpr hb2
      have h2 : (blocks.erase b1).Perm (b2 :: rest) := List.perm_cons_erase hb2_er
      exact h1.trans (h2.cons b1)
    let blocks' := (b1' ++ b2') :: rest
    have hperm_flat : blocks'.flatten.Perm blocks.flatten := by
      have hp1 : b1'.Perm b1 := by rcases h1r with rfl | rfl; exact List.Perm.refl _; exact List.reverse_perm _
      have hp2 : b2'.Perm b2 := by rcases h2r with rfl | rfl; exact List.Perm.refl _; exact List.reverse_perm _
      have hA : ((b1' ++ b2') ++ rest.flatten).Perm ((b1 ++ b2) ++ rest.flatten) := (hp1.append hp2).append_right _
      have hB : ((b1 ++ b2) ++ rest.flatten) = (b1 :: b2 :: rest).flatten := by simp [List.append_assoc]
      exact hA.trans (hB ▸ hperm_blocks.symm.flatten)
    refine isLinearForestPairs_of_blocks blocks' (hperm_flat.nodup_iff.mpr hnd) ?_ ?_ ?_ ?_ huniq'
    · intro b hb; rcases List.mem_cons.mp hb with rfl | hr
      · rw [List.length_append]
        have l1 : b1'.length = b1.length := by rcases h1r with rfl | rfl <;> simp
        have l2 : b2'.length = b2.length := by rcases h2r with rfl | rfl <;> simp
        have := hlen b1 hb1; have := hlen b2 hb2; omega
      · exact hlen b (List.mem_of_mem_erase (List.mem_of_mem_erase hr))
    · intro x hx; exact hmem_flat_M x (hperm_flat.subset hx)
    · intro x hx; exact hmem_flat_S x (hperm_flat.subset hx)
    · intro r; dsimp only [pair']
      split_ifs with hlt
      · obtain ⟨b, hb, hp⟩ := hmap ⟨r.val, hlt⟩
        have hbp_app := blockPairs_append b1' b2' h1ne h2ne
        by_cases hbe1 : b = b1
        · subst hbe1
          refine ⟨b1' ++ b2', List.mem_cons_self, ?_⟩
          rw [hbp_app]
          have : pair ⟨r.val, hlt⟩ ∈ blockPairs b1' ∨ ((pair ⟨r.val, hlt⟩).2, (pair ⟨r.val, hlt⟩).1) ∈ blockPairs b1' := by
            rcases h1r with h1e | h1e
            · rw [h1e]; exact hp
            · rw [h1e]; rcases hp with h | h
              · right; exact (mem_blockPairs_reverse b _).mpr h
              · left; exact (mem_blockPairs_reverse b _).mpr h
          rcases this with h | h
          · left; simp [h]
          · right; simp [h]
        · by_cases hbe2 : b = b2
          · subst hbe2
            refine ⟨b1' ++ b2', List.mem_cons_self, ?_⟩
            rw [hbp_app]
            have : pair ⟨r.val, hlt⟩ ∈ blockPairs b2' ∨ ((pair ⟨r.val, hlt⟩).2, (pair ⟨r.val, hlt⟩).1) ∈ blockPairs b2' := by
              rcases h2r with h2e | h2e
              · rw [h2e]; exact hp
              · rw [h2e]; rcases hp with h | h
                · right; exact (mem_blockPairs_reverse b _).mpr h
                · left; exact (mem_blockPairs_reverse b _).mpr h
            rcases this with h | h
            · left; simp [h]
            · right; simp [h]
          · refine ⟨b, List.mem_cons_of_mem _ ((List.mem_erase_of_ne hbe2).mpr ((List.mem_erase_of_ne hbe1).mpr hb)), hp⟩
      · refine ⟨b1' ++ b2', List.mem_cons_self, Or.inl ?_⟩
        rw [blockPairs_append b1' b2' h1ne h2ne]
        have hu' : b1'.getLast h1ne = u := Option.some.inj ((List.getLast?_eq_some_getLast h1ne).symm.trans h1last)
        have hw' : b2'.head h2ne = w := Option.some.inj ((List.head?_eq_some_head h2ne).symm.trans h2head)
        rw [hu', hw']; simp
  · -- `u ∈ blocks.flatten`, `w ∉ blocks.flatten`: orient `b1` so `u` is last, append `[w]`!
    obtain ⟨b1, hb1, hub1⟩ := List.mem_flatten.mp hu_in
    obtain ⟨b1', h1r, h1ne, h1last⟩ := horient_last b1 hb1 u hub1 hu_unsat
    let rest := blocks.erase b1
    have hperm_blocks : blocks.Perm (b1 :: rest) := List.perm_cons_erase hb1
    let blocks' := (b1' ++ [w]) :: rest
    have hperm_flat : blocks'.flatten.Perm (w :: blocks.flatten) := by
      have hp1 : b1'.Perm b1 := by rcases h1r with rfl | rfl; exact List.Perm.refl _; exact List.reverse_perm _
      have h1 : blocks'.flatten = (b1' ++ [w]) ++ rest.flatten := rfl
      have h2 : ((b1' ++ [w]) ++ rest.flatten).Perm (w :: (b1' ++ rest.flatten)) :=
        (List.perm_append_singleton w b1').append_right rest.flatten
      have h3 : (w :: (b1' ++ rest.flatten)).Perm (w :: (b1 ++ rest.flatten)) := (hp1.append_right _).cons w
      have h4 : (w :: (b1 ++ rest.flatten)).Perm (w :: blocks.flatten) := (hperm_blocks.symm.flatten).cons w
      exact h1 ▸ h2.trans (h3.trans h4)
    refine isLinearForestPairs_of_blocks blocks' (hperm_flat.nodup_iff.mpr (List.nodup_cons.mpr ⟨hw_in, hnd⟩)) ?_ ?_ ?_ ?_ huniq'
    · intro b hb; rcases List.mem_cons.mp hb with rfl | hr
      · rw [List.length_append]
        have l1 : b1'.length = b1.length := by rcases h1r with rfl | rfl <;> simp
        have := hlen b1 hb1; simp; omega
      · exact hlen b (List.mem_of_mem_erase hr)
    · intro x hx
      rcases List.mem_cons.mp (hperm_flat.subset hx) with rfl | hx'
      · exact hw
      · exact hmem_flat_M x hx'
    · intro x hx
      rcases List.mem_cons.mp (hperm_flat.subset hx) with rfl | hx'
      · rw [hSupp_eq]; simp
      · exact hmem_flat_S x hx'
    · intro r; dsimp only [pair']
      split_ifs with hlt
      · obtain ⟨b, hb, hp⟩ := hmap ⟨r.val, hlt⟩
        by_cases hbe1 : b = b1
        · subst hbe1
          refine ⟨b1' ++ [w], List.mem_cons_self, ?_⟩
          rw [blockPairs_append b1' [w] h1ne (List.cons_ne_nil _ _)]
          have : pair ⟨r.val, hlt⟩ ∈ blockPairs b1' ∨ ((pair ⟨r.val, hlt⟩).2, (pair ⟨r.val, hlt⟩).1) ∈ blockPairs b1' := by
            rcases h1r with h1e | h1e
            · rw [h1e]; exact hp
            · rw [h1e]; rcases hp with h | h
              · right; exact (mem_blockPairs_reverse b _).mpr h
              · left; exact (mem_blockPairs_reverse b _).mpr h
          rcases this with h | h <;> [left; right] <;> simp [h]
        · exact ⟨b, List.mem_cons_of_mem _ ((List.mem_erase_of_ne hbe1).mpr hb), hp⟩
      · refine ⟨b1' ++ [w], List.mem_cons_self, Or.inl ?_⟩
        rw [blockPairs_append b1' [w] h1ne (List.cons_ne_nil _ _)]
        have hu' : b1'.getLast h1ne = u := Option.some.inj ((List.getLast?_eq_some_getLast h1ne).symm.trans h1last)
        rw [hu']; simp
  · -- `u ∉ blocks.flatten`, `w ∈ blocks.flatten`: orient `b2` so `w` is first, prepend `u`!
    obtain ⟨b2, hb2, hwb2⟩ := List.mem_flatten.mp hw_in
    obtain ⟨b2', h2r, h2ne, h2head⟩ := horient_head b2 hb2 w hwb2 hw_unsat
    let rest := blocks.erase b2
    have hperm_blocks : blocks.Perm (b2 :: rest) := List.perm_cons_erase hb2
    let blocks' := (u :: b2') :: rest
    have hperm_flat : blocks'.flatten.Perm (u :: blocks.flatten) := by
      have hp2 : b2'.Perm b2 := by rcases h2r with rfl | rfl; exact List.Perm.refl _; exact List.reverse_perm _
      have h1 : blocks'.flatten = u :: (b2' ++ rest.flatten) := rfl
      have h2 : (u :: (b2' ++ rest.flatten)).Perm (u :: (b2 ++ rest.flatten)) := (hp2.append_right _).cons u
      have h3 : (u :: (b2 ++ rest.flatten)).Perm (u :: blocks.flatten) := (hperm_blocks.symm.flatten).cons u
      exact h1 ▸ h2.trans h3
    refine isLinearForestPairs_of_blocks blocks' (hperm_flat.nodup_iff.mpr (List.nodup_cons.mpr ⟨hu_in, hnd⟩)) ?_ ?_ ?_ ?_ huniq'
    · intro b hb; rcases List.mem_cons.mp hb with rfl | hr
      · have l2 : b2'.length = b2.length := by rcases h2r with rfl | rfl <;> simp
        have := hlen b2 hb2; simp; omega
      · exact hlen b (List.mem_of_mem_erase hr)
    · intro x hx
      rcases List.mem_cons.mp (hperm_flat.subset hx) with rfl | hx'
      · exact hu
      · exact hmem_flat_M x hx'
    · intro x hx
      rcases List.mem_cons.mp (hperm_flat.subset hx) with rfl | hx'
      · rw [hSupp_eq]; simp
      · exact hmem_flat_S x hx'
    · intro r; dsimp only [pair']
      split_ifs with hlt
      · obtain ⟨b, hb, hp⟩ := hmap ⟨r.val, hlt⟩
        by_cases hbe2 : b = b2
        · subst hbe2
          refine ⟨u :: b2', List.mem_cons_self, ?_⟩
          have hba := blockPairs_append [u] b2' (List.cons_ne_nil _ _) h2ne
          simp only [List.singleton_append] at hba
          rw [hba]
          have : pair ⟨r.val, hlt⟩ ∈ blockPairs b2' ∨ ((pair ⟨r.val, hlt⟩).2, (pair ⟨r.val, hlt⟩).1) ∈ blockPairs b2' := by
            rcases h2r with h2e | h2e
            · rw [h2e]; exact hp
            · rw [h2e]; rcases hp with h | h
              · right; exact (mem_blockPairs_reverse b _).mpr h
              · left; exact (mem_blockPairs_reverse b _).mpr h
          rcases this with h | h <;> [left; right] <;> simp [h]
        · exact ⟨b, List.mem_cons_of_mem _ ((List.mem_erase_of_ne hbe2).mpr hb), hp⟩
      · refine ⟨u :: b2', List.mem_cons_self, Or.inl ?_⟩
        have hba := blockPairs_append [u] b2' (List.cons_ne_nil _ _) h2ne
        simp only [List.singleton_append] at hba
        rw [hba]
        have hw' : b2'.head h2ne = w := Option.some.inj ((List.head?_eq_some_head h2ne).symm.trans h2head)
        rw [hw']; simp
  · -- Neither `u` nor `w` in `blocks.flatten`: prepend `[u, w]`!
    let blocks' := [u, w] :: blocks
    have hnd' : blocks'.flatten.Nodup := by
      simp only [blocks', List.flatten_cons, List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons, not_or]
      exact ⟨⟨huw, hu_in⟩, hw_in, hnd⟩
    refine isLinearForestPairs_of_blocks blocks' hnd' ?_ ?_ ?_ ?_ huniq'
    · intro b hb; rcases List.mem_cons.mp hb with rfl | hr
      · simp
      · exact hlen b hr
    · intro x hx
      simp only [blocks', List.flatten_cons, List.cons_append, List.nil_append, List.mem_cons] at hx
      rcases hx with rfl | rfl | hx'
      · exact hu
      · exact hw
      · exact hmem_flat_M x hx'
    · intro x hx
      simp only [blocks', List.flatten_cons, List.cons_append, List.nil_append, List.mem_cons] at hx
      rcases hx with rfl | rfl | hx'
      · rw [hSupp_eq]; simp
      · rw [hSupp_eq]; simp
      · exact hmem_flat_S x hx'
    · intro r; dsimp only [pair']
      split_ifs with hlt
      · obtain ⟨b, hb, hp⟩ := hmap ⟨r.val, hlt⟩
        exact ⟨b, List.mem_cons_of_mem _ hb, hp⟩
      · exact ⟨[u, w], List.mem_cons_self, Or.inl (by simp [blockPairs])⟩

/-- **Three-Unsaturated-Vertices Extension Lemma (Paper §11.1 & §11.4):**
    Given a linear forest `pair : Fin j → α × α` in `M` with support size `v = (pairSupp pair).card`
    and a set `N ⊆ M` with `2 * j - v + 3 ≤ N.card` (so at least `3` vertices of `N` are unsaturated),
    for ANY unsaturated `u ∈ N` (or picking `u` from `N` automatically), there is `w ∈ N` (`w ≠ u`)
    extending `pair` to a linear forest on `pairSupp pair ∪ {u, w}`!
    More specifically, if `A ⊆ N` satisfies `A.card > 2 * j - v` (so `A` has an unsaturated vertex),
    we can choose `u ∈ A` and `w ∈ N` (`u ≠ w`) extending `pair`! -/
private lemma linear_forest_extend_from {α : Type*} [DecidableEq α] {M : Finset α}
    {j : ℕ} {pair : Fin j → α × α} (hlin : IsLinearForestPairs M pair)
    {A N : Finset α} (hAN : A ⊆ N) (hNM : N ⊆ M)
    (hA : 2 * j - (pairSupp pair).card + 1 ≤ A.card)
    (hN : 2 * j - (pairSupp pair).card + 3 ≤ N.card) :
    ∃ u ∈ A, ∃ w ∈ N, u ≠ w ∧
      let pair' : Fin (j + 1) → α × α := fun r =>
        if hr : r.val < j then pair ⟨r.val, hr⟩ else (u, w)
      IsLinearForestPairs M pair' ∧ pairSupp pair' = insert u (insert w (pairSupp pair)) := by
  obtain ⟨blocks, hnd, hlen, hsupp, _, _, hsat, hmap, huniq⟩ := isLinearForestPairs_to_blocks hlin
  set Sat := blocksSat blocks
  have hA_unsat : 0 < (A \ Sat).card := by
    have := card_sdiff_add_card_inter A Sat
    have hle : (A ∩ Sat).card ≤ Sat.card := card_le_card inter_subset_right
    omega
  obtain ⟨u, hu_s⟩ := Finset.card_pos.mp hA_unsat
  have huA : u ∈ A := (mem_sdiff.mp hu_s).1
  have hu_unsat : u ∉ Sat := (mem_sdiff.mp hu_s).2
  have hN_unsat : 3 ≤ (N \ Sat).card := by
    have := card_sdiff_add_card_inter N Sat
    have hle : (N ∩ Sat).card ≤ Sat.card := card_le_card inter_subset_right
    omega
  -- At most 1 vertex `w ≠ u` of `N \ Sat` can share a block with `u` (the other end of `u`'s block)!
  have hbad_le1 : ((N \ Sat).erase u |>.filter fun w => ∃ b ∈ blocks, u ∈ b ∧ w ∈ b).card ≤ 1 := by
    by_contra hgt1
    obtain ⟨w1, hw1, w2, hw2, hw12⟩ := exists_two_of_card_ge2 (by omega : 2 ≤ (((N \ Sat).erase u).filter fun w => ∃ b ∈ blocks, u ∈ b ∧ w ∈ b).card)
    obtain ⟨hw1_er, b1, hb1, hub1, hw1b1⟩ := mem_filter.mp hw1
    obtain ⟨hw2_er, b2, hb2, hub2, hw2b2⟩ := mem_filter.mp hw2
    have hdisj_b : ∀ b' ∈ blocks, ∀ b'' ∈ blocks, b' ≠ b'' → ∀ x ∈ b', x ∉ b'' := by
      have hpw := (List.nodup_flatten.mp hnd).2
      intro b' hb' b'' hb'' hne' x hx1 hx2
      have hidx : ∀ l : List (List α), l.Pairwise List.Disjoint →
          ∀ a ∈ l, ∀ c ∈ l, a ≠ c → List.Disjoint a c := by
        intro l; induction l with
        | nil => intro _ a ha; simp at ha
        | cons h t ih =>
          intro hpw' a ha c hc hne''
          rw [List.pairwise_cons] at hpw'
          rcases List.mem_cons.mp ha with rfl | hat <;> rcases List.mem_cons.mp hc with rfl | hct
          · exact (hne'' rfl).elim
          · exact hpw'.1 c hct
          · exact (hpw'.1 a hat).symm
          · exact ih hpw'.2 a hat c hct hne''
      exact hidx blocks hpw b' hb' b'' hb'' hne' hx1 hx2
    have hb12 : b1 = b2 := by
      by_contra hne; exact hdisj_b b1 hb1 b2 hb2 hne u hub1 hub2
    subst hb12
    -- All three distinct `u, w1, w2` lie in `b1` and are unsaturated, so all three are in `{head?, getLast?}`!
    have hend : ∀ x ∈ b1, x ∉ Sat → b1.head? = some x ∨ b1.getLast? = some x := by
      intro x hx hnot
      by_cases h1 : b1.head? = some x
      · exact Or.inl h1
      · by_cases h2 : b1.getLast? = some x
        · exact Or.inr h2
        · exfalso; apply hnot
          exact mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_flatten.mpr ⟨b1, hb1, hx⟩), b1, hb1, hx, h1, h2⟩
    have hu_e := hend u hub1 hu_unsat
    have hw1_e := hend w1 hw1b1 (mem_sdiff.mp (mem_erase.mp hw1_er).2).2
    have hw2_e := hend w2 hw2b2 (mem_sdiff.mp (mem_erase.mp hw2_er).2).2
    have hw1u : w1 ≠ u := (mem_erase.mp hw1_er).1
    have hw2u : w2 ≠ u := (mem_erase.mp hw2_er).1
    rcases hu_e with h | h <;> rcases hw1_e with h1 | h1 <;> rcases hw2_e with h2 | h2
    all_goals first
      | exact hw1u (Option.some.inj (h1.symm.trans h))
      | exact hw2u (Option.some.inj (h2.symm.trans h))
      | exact hw12 (Option.some.inj (h1.symm.trans h2))
  have hgood_pos : 0 < (((N \ Sat).erase u).filter fun w => ¬ ∃ b ∈ blocks, u ∈ b ∧ w ∈ b).card := by
    have hsum := card_filter_add_neg ((N \ Sat).erase u) (fun w => ∃ b ∈ blocks, u ∈ b ∧ w ∈ b)
    have her : ((N \ Sat).erase u).card = (N \ Sat).card - 1 := by
      rw [card_erase_of_mem (mem_sdiff.mpr ⟨hAN huA, hu_unsat⟩)]
    omega
  obtain ⟨w, hwf⟩ := Finset.card_pos.mp hgood_pos
  obtain ⟨hw_er, hdiff⟩ := mem_filter.mp hwf
  have hwu : w ≠ u := (mem_erase.mp hw_er).1
  have hwN : w ∈ N := (mem_sdiff.mp (mem_erase.mp hw_er).2).1
  have hw_unsat : w ∉ Sat := (mem_sdiff.mp (mem_erase.mp hw_er).2).2
  push Not at hdiff
  obtain ⟨hlin', hsupp'⟩ := blocks_extend_pair blocks hnd hlen hsupp hlin.1 hmap huniq
    (hNM (hAN huA)) (hNM hwN) hwu.symm hu_unsat hw_unsat (fun b hb ⟨hu1, hw1⟩ => hdiff b hb hu1 hw1)
  exact ⟨u, huA, w, hwN, hwu.symm, hlin', hsupp'⟩

private lemma isLinearForestPairs_one {α : Type*} [DecidableEq α] {M : Finset α}
    {a b : α} (ha : a ∈ M) (hb : b ∈ M) (hab : a ≠ b) :
    IsLinearForestPairs M (fun _ : Fin 1 => (a, b)) := by
  refine isLinearForestPairs_of_blocks [[a, b]] (by simp [hab]) (by simp)
    (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption)
    (by intro x hx; simp only [pairSupp, mem_biUnion, mem_univ, true_and, mem_insert, mem_singleton]
        simp at hx; exact ⟨0, hx⟩)
    (fun _ => ⟨[a, b], by simp, Or.inl (by simp [blockPairs])⟩)
    (fun r1 r2 _ => Subsingleton.elim r1 r2)

private lemma isLinearForestPairs_two {α : Type*} [DecidableEq α] {M : Finset α}
    {a b c d : α} (ha : a ∈ M) (hb : b ∈ M) (hc : c ∈ M) (hd : d ∈ M)
    (hab : a ≠ b) (hcd : c ≠ d) (hne : ({a, b} : Finset α) ≠ {c, d}) :
    IsLinearForestPairs M (fun r : Fin 2 => if r.val = 0 then (a, b) else (c, d)) := by
  let p : Fin 2 → α × α := fun r => if r.val = 0 then (a, b) else (c, d)
  have huniq : ∀ r1 r2 : Fin 2, ({(p r1).1, (p r1).2} : Finset α) = {(p r2).1, (p r2).2} → r1 = r2 := by
    intro r1 r2 hE; fin_cases r1 <;> fin_cases r2 <;> simp [p] at hE ⊢
    · exact (hne hE).elim
    · exact (hne hE.symm).elim
  by_cases hac : a = c
  · subst hac
    have hbd : b ≠ d := fun h => hne (by rw [h])
    refine isLinearForestPairs_of_blocks [[b, a, d]] (by simp [hab.symm, hbd, hcd]) (by simp)
      (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> assumption)
      (by intro x hx; simp only [pairSupp, mem_biUnion, mem_univ, true_and, mem_insert, mem_singleton]
          simp at hx; rcases hx with rfl | rfl | rfl
          · exact ⟨0, by simp⟩
          · exact ⟨0, by simp⟩
          · exact ⟨1, by simp⟩)
      (fun r => ⟨[b, a, d], by simp, by fin_cases r <;> simp [blockPairs]⟩) huniq
  · by_cases had : a = d
    · subst had
      have hbc : b ≠ c := fun h => hne (by rw [h, Finset.pair_comm])
      refine isLinearForestPairs_of_blocks [[b, a, c]] (by simp [hab.symm, hbc, hcd.symm]) (by simp)
        (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> assumption)
        (by intro x hx; simp only [pairSupp, mem_biUnion, mem_univ, true_and, mem_insert, mem_singleton]
            simp at hx; rcases hx with rfl | rfl | rfl
            · exact ⟨0, by simp⟩
            · exact ⟨0, by simp⟩
            · exact ⟨1, by simp⟩)
        (fun r => ⟨[b, a, c], by simp, by fin_cases r <;> simp [blockPairs]⟩) huniq
    · by_cases hbc : b = c
      · subst hbc
        refine isLinearForestPairs_of_blocks [[a, b, d]] (by simp [hab, had, hcd]) (by simp)
          (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> assumption)
          (by intro x hx; simp only [pairSupp, mem_biUnion, mem_univ, true_and, mem_insert, mem_singleton]
              simp at hx; rcases hx with rfl | rfl | rfl
              · exact ⟨0, by simp⟩
              · exact ⟨0, by simp⟩
              · exact ⟨1, by simp⟩)
          (fun r => ⟨[a, b, d], by simp, by fin_cases r <;> simp [blockPairs]⟩) huniq
      · by_cases hbd : b = d
        · subst hbd
          refine isLinearForestPairs_of_blocks [[a, b, c]] (by simp [hab, hac, hcd.symm]) (by simp)
            (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> assumption)
            (by intro x hx; simp only [pairSupp, mem_biUnion, mem_univ, true_and, mem_insert, mem_singleton]
                simp at hx; rcases hx with rfl | rfl | rfl
                · exact ⟨0, by simp⟩
                · exact ⟨0, by simp⟩
                · exact ⟨1, by simp⟩)
            (fun r => ⟨[a, b, c], by simp, by fin_cases r <;> simp [blockPairs]⟩) huniq
        · refine isLinearForestPairs_of_blocks [[a, b], [c, d]] (by simp [hab, hac, had, hbc, hbd, hcd]) (by simp)
            (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> assumption)
            (by intro x hx; simp only [pairSupp, mem_biUnion, mem_univ, true_and, mem_insert, mem_singleton]
                simp at hx; rcases hx with rfl | rfl | rfl | rfl
                · exact ⟨0, by simp⟩
                · exact ⟨0, by simp⟩
                · exact ⟨1, by simp⟩
                · exact ⟨1, by simp⟩)
            (fun r => by
              fin_cases r
              · exact ⟨[a, b], by simp, Or.inl (by simp [blockPairs])⟩
              · exact ⟨[c, d], by simp, Or.inl (by simp [blockPairs])⟩) huniq

/-! ### 1.3 Extremal Graph Lemmas (8-Row Linear-Forest Bound & 6-Edge Path Bound) -/

/-- Any graph on `S` with NO 3-edge path has `edgeCountIn G S ≤ S.card`. -/
private lemma edgeCount_le_card_of_no_path3 [DecidableEq V] {G : SimpleGraph V} {S : Finset V}
    (hno : ∀ a b c d : V, a ∈ S → b ∈ S → c ∈ S → d ∈ S →
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      G.Adj a b → G.Adj b c → G.Adj c d → False) :
    edgeCountIn G S ≤ S.card := by
  suffices ∀ n : ℕ, ∀ T : Finset V, T.card = n →
      (∀ a b c d : V, a ∈ T → b ∈ T → c ∈ T → d ∈ T →
        a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
        G.Adj a b → G.Adj b c → G.Adj c d → False) →
      edgeCountIn G T ≤ T.card from this S.card S rfl hno
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro T hTn hnoT
    by_cases hall : ∀ u ∈ T, degIn G T u ≤ 2
    · have h1 := two_mul_edgeCountIn_eq_sum_degIn G T
      have h2 : ∑ u ∈ T, degIn G T u ≤ 2 * T.card := by
        calc ∑ u ∈ T, degIn G T u ≤ ∑ _u ∈ T, 2 := sum_le_sum hall
          _ = 2 * T.card := by rw [sum_const, smul_eq_mul, mul_comm]
      omega
    · push Not at hall
      obtain ⟨u, huT, hdu3⟩ := hall
      let N := T.filter (G.Adj u)
      have hN_card : 3 ≤ N.card := hdu3
      have huN : u ∉ N := fun hm => (mem_filter.mp hm).2.ne rfl
      let Star := insert u N
      have hStar_sub : Star ⊆ T := insert_subset huT (filter_subset _ _)
      have hStar_card : Star.card = N.card + 1 := card_insert_of_notMem huN
      -- No edge inside `N` and no edge from `N` to `T \ Star`!
      have hno_in_N : ∀ x ∈ N, ∀ y ∈ N, ¬ G.Adj x y := by
        intro x hx y hy hxy
        have hxT := (mem_filter.mp hx).1; have hyT := (mem_filter.mp hy).1
        have hux := (mem_filter.mp hx).2; have huy := (mem_filter.mp hy).2
        have h1 : 0 < ((N.erase x).erase y).card := by
          rw [card_erase_of_mem (mem_erase.mpr ⟨hxy.ne.symm, hy⟩), card_erase_of_mem hx]; omega
        obtain ⟨z, hz⟩ := Finset.card_pos.mp h1
        have hzy := (mem_erase.mp hz).1
        have hzx := (mem_erase.mp (mem_erase.mp hz).2).1
        have hzN := (mem_erase.mp (mem_erase.mp hz).2).2
        have hzT := (mem_filter.mp hzN).1; have huz := (mem_filter.mp hzN).2
        exact hnoT z u x y hzT huT hxT hyT huz.ne.symm hzx hzy hux.ne huy.ne hxy.ne huz.symm hux hxy
      have hno_cross : ∀ x ∈ Star, ∀ w ∈ T \ Star, ¬ G.Adj x w := by
        intro x hx w hw hxw
        have hwT := (mem_sdiff.mp hw).1; have hwS := (mem_sdiff.mp hw).2
        rcases mem_insert.mp hx with rfl | hxN
        · exact hwS (mem_insert_of_mem (mem_filter.mpr ⟨hwT, hxw⟩))
        · have hxT := (mem_filter.mp hxN).1; have hux := (mem_filter.mp hxN).2
          have h1 : 0 < (N.erase x).card := by rw [card_erase_of_mem hxN]; omega
          obtain ⟨z, hz⟩ := Finset.card_pos.mp h1
          have hzx := (mem_erase.mp hz).1; have hzN := (mem_erase.mp hz).2
          have hzT := (mem_filter.mp hzN).1; have huz := (mem_filter.mp hzN).2
          have hzw : z ≠ w := fun h => hwS (h ▸ mem_insert_of_mem hzN)
          have huw : u ≠ w := fun h => hwS (h ▸ mem_insert_self _ _)
          exact hnoT z u x w hzT huT hxT hwT huz.ne.symm hzx hzw hux.ne huw hxw.ne huz.symm hux hxw
      have hpart : Star ∪ (T \ Star) = T := union_sdiff_of_subset hStar_sub
      have hsplit := edgeCountIn_union_disjoint G (A := Star) (B := T \ Star) Finset.disjoint_sdiff
      rw [hpart] at hsplit
      have hcross0 : crossEdges G Star (T \ Star) = 0 := by
        rw [crossEdges_eq_sum_degIn, Finset.sum_eq_zero]
        intro x hx
        unfold degIn; rw [card_eq_zero, filter_eq_empty_iff]
        exact fun w hw => hno_cross x hx w hw
      have hStar_e : edgeCountIn G Star = N.card := by
        rw [edgeCountIn_insert G huN]
        have hN0 : edgeCountIn G N = 0 := by
          have h2 := two_mul_edgeCountIn_eq_sum_degIn G N
          have hz : ∑ x ∈ N, degIn G N x = 0 := Finset.sum_eq_zero fun x hx => by
            unfold degIn; rw [card_eq_zero, filter_eq_empty_iff]; exact fun y hy => hno_in_N x hx y hy
          omega
        have hdu : degIn G N u = N.card := by
          unfold degIn; rw [filter_true_of_mem fun x hx => (mem_filter.mp hx).2]
        omega
      have hStar_le : Star.card ≤ T.card := card_le_card hStar_sub
      have hrem_lt : (T \ Star).card < n := by rw [card_sdiff_of_subset hStar_sub, hTn]; omega
      have hrem_e : edgeCountIn G (T \ Star) ≤ (T \ Star).card :=
        ih (T \ Star).card hrem_lt (T \ Star) rfl fun a b c d ha hb hc hd =>
          hnoT a b c d (sdiff_subset ha) (sdiff_subset hb) (sdiff_subset hc) (sdiff_subset hd)
      have hcard_sdiff := card_sdiff_of_subset hStar_sub
      omega

/-- **8-Row Linear-Forest Bound (Paper §11.1 & §11.4):**
    On 8 vertices `S`, a graph `G` with NO 4-edge linear forest has `edgeCountIn G S ≤ 8`. -/
private lemma edgeCount_le_8_of_no_4linforest [DecidableEq V] {G : SimpleGraph V} {S : Finset V}
    (hS : S.card = 8)
    (hno : ¬ ∃ pair : Fin 4 → V × V, IsLinearForestPairs S pair ∧ ∀ r : Fin 4, G.Adj (pair r).1 (pair r).2) :
    edgeCountIn G S ≤ 8 := by
  have hno_path4 : ∀ x0 x1 x2 x3 x4 : V, x0 ∈ S → x1 ∈ S → x2 ∈ S → x3 ∈ S → x4 ∈ S →
      ([x0, x1, x2, x3, x4] : List V).Nodup →
      G.Adj x0 x1 → G.Adj x1 x2 → G.Adj x2 x3 → G.Adj x3 x4 → False := by
    intro x0 x1 x2 x3 x4 h0 h1 h2 h3 h4 hnd e01 e12 e23 e34
    obtain ⟨hlin, hmem⟩ := isLinearForestPairs_of_blockPairs (M := S) (j := 4) [[x0, x1, x2, x3, x4]]
      (by simpa using hnd) (by simp)
      (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption)
      (by simp [blockPairs])
    refine hno ⟨_, hlin, fun r => ?_⟩
    have hp : ∀ q ∈ List.flatMap blockPairs [[x0, x1, x2, x3, x4]], G.Adj q.1 q.2 := by
      intro q hq; simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, blockPairs, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> assumption
    exact hp _ (hmem r)
  have hno_p3_e : ∀ x0 x1 x2 x3 u w : V, x0 ∈ S → x1 ∈ S → x2 ∈ S → x3 ∈ S → u ∈ S → w ∈ S →
      ([x0, x1, x2, x3, u, w] : List V).Nodup →
      G.Adj x0 x1 → G.Adj x1 x2 → G.Adj x2 x3 → G.Adj u w → False := by
    intro x0 x1 x2 x3 u w h0 h1 h2 h3 hu hw hnd e01 e12 e23 euw
    obtain ⟨hlin, hmem⟩ := isLinearForestPairs_of_blockPairs (M := S) (j := 4) [[x0, x1, x2, x3], [u, w]]
      (by simpa using hnd) (by simp)
      (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
      (by simp [blockPairs])
    refine hno ⟨_, hlin, fun r => ?_⟩
    have hp : ∀ q ∈ List.flatMap blockPairs [[x0, x1, x2, x3], [u, w]], G.Adj q.1 q.2 := by
      intro q hq; simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, blockPairs, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> assumption
    exact hp _ (hmem r)
  by_cases hp3 : ∃ a b c d : V, a ∈ S ∧ b ∈ S ∧ c ∈ S ∧ d ∈ S ∧
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d
  · obtain ⟨a, b, c, d, ha, hb, hc, hd, hab, hac, had, hbc, hbd, hcd, eab, ebc, ecd⟩ := hp3
    let P4 : Finset V := {a, b, c, d}
    have hP4_sub : P4 ⊆ S := by
      intro x hx; simp only [P4, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
    have hP4_c : P4.card = 4 := by
      rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton] <;>
        simp [hab, hac, had, hbc, hbd, hcd]
    let Rem := S \ P4
    have hRem_c : Rem.card = 4 := by rw [card_sdiff_of_subset hP4_sub, hS, hP4_c]
    have hno_in_Rem : edgeCountIn G Rem = 0 := by
      have h2 := two_mul_edgeCountIn_eq_sum_degIn G Rem
      have hz : ∑ u ∈ Rem, degIn G Rem u = 0 := Finset.sum_eq_zero fun u hu => by
        unfold degIn; rw [card_eq_zero, filter_eq_empty_iff]
        intro w hw huw
        have huS := (mem_sdiff.mp hu).1; have huP := (mem_sdiff.mp hu).2
        have hwS := (mem_sdiff.mp hw).1; have hwP := (mem_sdiff.mp hw).2
        have hnd : ([a, b, c, d, u, w] : List V).Nodup := by
          have hne_u : a ≠ u ∧ b ≠ u ∧ c ≠ u ∧ d ≠ u := by
            simp only [P4, mem_insert, mem_singleton, not_or] at huP; exact ⟨Ne.symm huP.1, Ne.symm huP.2.1, Ne.symm huP.2.2.1, Ne.symm huP.2.2.2⟩
          have hne_w : a ≠ w ∧ b ≠ w ∧ c ≠ w ∧ d ≠ w := by
            simp only [P4, mem_insert, mem_singleton, not_or] at hwP; exact ⟨Ne.symm hwP.1, Ne.symm hwP.2.1, Ne.symm hwP.2.2.1, Ne.symm hwP.2.2.2⟩
          simp [hab, hac, had, hbc, hbd, hcd, huw.ne, hne_u, hne_w]
        exact hno_p3_e a b c d u w ha hb hc hd huS hwS hnd eab ebc ecd huw
      omega
    have hno_a : ∀ x ∈ Rem, ¬ G.Adj x a := fun x hx hxa => by
      have hxS := (mem_sdiff.mp hx).1; have hxP := (mem_sdiff.mp hx).2
      simp only [P4, mem_insert, mem_singleton, not_or] at hxP
      exact hno_path4 x a b c d hxS ha hb hc hd (by simp [hxP, hab, hac, had, hbc, hbd, hcd]) hxa eab ebc ecd
    have hno_d : ∀ x ∈ Rem, ¬ G.Adj x d := fun x hx hxd => by
      have hxS := (mem_sdiff.mp hx).1; have hxP := (mem_sdiff.mp hx).2
      simp only [P4, mem_insert, mem_singleton, not_or] at hxP
      exact hno_path4 a b c d x ha hb hc hd hxS
        (by simp [hab, hac, had, hbc, hbd, hcd, Ne.symm hxP.1, Ne.symm hxP.2.1, Ne.symm hxP.2.2.1, Ne.symm hxP.2.2.2])
        eab ebc ecd hxd.symm
    have hno_bc : ∀ x ∈ Rem, ¬ (G.Adj x b ∧ G.Adj x c) := fun x hx ⟨hxb, hxc⟩ => by
      have hxS := (mem_sdiff.mp hx).1; have hxP := (mem_sdiff.mp hx).2
      simp only [P4, mem_insert, mem_singleton, not_or] at hxP
      exact hno_path4 a b x c d ha hb hxS hc hd
        (by simp [hab, hac, had, hbc, hbd, hcd, hxP.2.2.1, hxP.2.2.2, Ne.symm hxP.1, Ne.symm hxP.2.1])
        eab hxb.symm hxc ecd
    have hcross_le4 : crossEdges G Rem P4 ≤ 4 := by
      rw [crossEdges_eq_sum_degIn]
      calc ∑ x ∈ Rem, degIn G P4 x ≤ ∑ _x ∈ Rem, 1 := sum_le_sum fun x hx => by
            unfold degIn
            by_cases hxb : G.Adj x b
            · have hsub : P4.filter (G.Adj x) ⊆ {b} := fun y hy => by
                obtain ⟨hyP, hxy⟩ := mem_filter.mp hy
                simp only [P4, mem_insert, mem_singleton] at hyP ⊢
                rcases hyP with rfl | rfl | rfl | rfl
                · exact (hno_a x hx hxy).elim
                · rfl
                · exact (hno_bc x hx ⟨hxb, hxy⟩).elim
                · exact (hno_d x hx hxy).elim
              exact (card_le_card hsub).trans (by simp)
            · have hsub : P4.filter (G.Adj x) ⊆ {c} := fun y hy => by
                obtain ⟨hyP, hxy⟩ := mem_filter.mp hy
                simp only [P4, mem_insert, mem_singleton] at hyP ⊢
                rcases hyP with rfl | rfl | rfl | rfl
                · exact (hno_a x hx hxy).elim
                · exact (hxb hxy).elim
                · rfl
                · exact (hno_d x hx hxy).elim
              exact (card_le_card hsub).trans (by simp)
        _ = 4 := by rw [sum_const, smul_eq_mul, mul_one, hRem_c]
    have hsplit := edgeCountIn_union_disjoint G (A := P4) (B := Rem) Finset.disjoint_sdiff
    rw [union_sdiff_of_subset hP4_sub, hno_in_Rem, crossEdges_comm] at hsplit
    by_cases hatt : ∃ x ∈ Rem, G.Adj x b ∨ G.Adj x c
    · obtain ⟨x, hx, hxb | hxc⟩ := hatt
      · have hxS := (mem_sdiff.mp hx).1; have hxP := (mem_sdiff.mp hx).2
        simp only [P4, mem_insert, mem_singleton, not_or] at hxP
        have hnac : ¬ G.Adj a c := fun eac =>
          hno_path4 x b a c d hxS hb ha hc hd
            (by simp [hab.symm, hac, had, hbc, hbd, hcd, hxP.1, hxP.2.1, hxP.2.2.1, hxP.2.2.2])
            hxb eab.symm eac ecd
        have hnad : ¬ G.Adj a d := fun ead =>
          hno_path4 x b c d a hxS hb hc hd ha
            (by simp [hab.symm, hac.symm, had.symm, hbc, hbd, hcd, hxP.1, hxP.2.1, hxP.2.2.1, hxP.2.2.2])
            hxb ebc ecd ead.symm
        have hP4_e : edgeCountIn G P4 ≤ 4 := by
          have h2 := two_mul_edgeCountIn G P4
          have hsub : ((P4 ×ˢ P4).filter fun p => G.Adj p.1 p.2) ⊆
              P4.offDiag \ {(a, c), (c, a), (a, d), (d, a)} := by
            intro p hp
            obtain ⟨hpm, hG⟩ := mem_filter.mp hp
            obtain ⟨h1, h2⟩ := mem_product.mp hpm
            refine mem_sdiff.mpr ⟨mem_offDiag.mpr ⟨h1, h2, hG.ne⟩, ?_⟩
            simp only [mem_insert, mem_singleton, not_or]
            refine ⟨fun h => by rw [h] at hG; exact hnac hG, fun h => by rw [h] at hG; exact hnac hG.symm,
              fun h => by rw [h] at hG; exact hnad hG, fun h => by rw [h] at hG; exact hnad hG.symm⟩
          have h4m : ({(a, c), (c, a), (a, d), (d, a)} : Finset (V × V)) ⊆ P4.offDiag := by
            intro p hp; simp only [mem_insert, mem_singleton] at hp
            rcases hp with rfl | rfl | rfl | rfl <;>
              exact mem_offDiag.mpr ⟨by simp [P4], by simp [P4], by first | exact hac | exact hac.symm | exact had | exact had.symm⟩
          have h4c : ({(a, c), (c, a), (a, d), (d, a)} : Finset (V × V)).card = 4 := by
            rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton] <;>
              simp [hac, hac.symm, had, had.symm, hcd]
          have hle := card_le_card hsub
          rw [card_sdiff_of_subset h4m, offDiag_card, hP4_c, h4c] at hle
          change orderedEdgesIn G P4 ≤ 12 - 4 at hle; omega
        omega
      · have hxS := (mem_sdiff.mp hx).1; have hxP := (mem_sdiff.mp hx).2
        simp only [P4, mem_insert, mem_singleton, not_or] at hxP
        have hnbd : ¬ G.Adj b d := fun ebd =>
          hno_path4 x c d b a hxS hc hd hb ha
            (by simp [hab.symm, hac.symm, had.symm, hbc.symm, hbd.symm, hcd, hxP.1, hxP.2.1, hxP.2.2.1, hxP.2.2.2])
            hxc ecd ebd.symm eab.symm
        have hnad : ¬ G.Adj a d := fun ead =>
          hno_path4 x c b a d hxS hc hb ha hd
            (by simp [hab.symm, hac.symm, had, hbc.symm, hbd, hcd, hxP.1, hxP.2.1, hxP.2.2.1, hxP.2.2.2])
            hxc ebc.symm eab.symm ead
        have hP4_e : edgeCountIn G P4 ≤ 4 := by
          have h2 := two_mul_edgeCountIn G P4
          have hsub : ((P4 ×ˢ P4).filter fun p => G.Adj p.1 p.2) ⊆
              P4.offDiag \ {(b, d), (d, b), (a, d), (d, a)} := by
            intro p hp
            obtain ⟨hpm, hG⟩ := mem_filter.mp hp
            obtain ⟨h1, h2⟩ := mem_product.mp hpm
            refine mem_sdiff.mpr ⟨mem_offDiag.mpr ⟨h1, h2, hG.ne⟩, ?_⟩
            simp only [mem_insert, mem_singleton, not_or]
            refine ⟨fun h => by rw [h] at hG; exact hnbd hG, fun h => by rw [h] at hG; exact hnbd hG.symm,
              fun h => by rw [h] at hG; exact hnad hG, fun h => by rw [h] at hG; exact hnad hG.symm⟩
          have h4m : ({(b, d), (d, b), (a, d), (d, a)} : Finset (V × V)) ⊆ P4.offDiag := by
            intro p hp; simp only [mem_insert, mem_singleton] at hp
            rcases hp with rfl | rfl | rfl | rfl <;>
              exact mem_offDiag.mpr ⟨by simp [P4], by simp [P4], by first | exact hbd | exact hbd.symm | exact had | exact had.symm⟩
          have h4c : ({(b, d), (d, b), (a, d), (d, a)} : Finset (V × V)).card = 4 := by
            rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton] <;>
              simp [hbd, hbd.symm, had, had.symm, hab.symm]
          have hle := card_le_card hsub
          rw [card_sdiff_of_subset h4m, offDiag_card, hP4_c, h4c] at hle
          change orderedEdgesIn G P4 ≤ 12 - 4 at hle; omega
        omega
    · push Not at hatt
      have hcross0 : crossEdges G Rem P4 = 0 := by
        rw [crossEdges_eq_sum_degIn, Finset.sum_eq_zero]
        intro x hx; unfold degIn; rw [card_eq_zero, filter_eq_empty_iff]
        intro y hy; simp only [P4, mem_insert, mem_singleton] at hy
        rcases hy with rfl | rfl | rfl | rfl
        · exact hno_a x hx
        · exact (hatt x hx).1
        · exact (hatt x hx).2
        · exact hno_d x hx
      have hP4_6 : 2 * edgeCountIn G P4 ≤ 12 := by
        have := edgeCountIn_le_choose_two G P4; rw [hP4_c] at this; exact this
      omega
  · push Not at hp3
    have := edgeCount_le_card_of_no_path3 (G := G) (S := S) fun a b c d ha hb hc hd h1 h2 h3 h4 h5 h6 e1 e2 e3 =>
      hp3 a b c d ha hb hc hd h1 h2 h3 h4 h5 h6 e1 e2 e3
    omega

/-- **4-Edge Path Containment Lemma (Paper §11.4 §§3.4 & 4.4):**
    If `G` on `S` has a 4-edge path on `P5 ⊆ S` (`|P5| = 5`) and NO 4-edge linear forest on `S`
    of support size `≥ 6`, then EVERY edge of `G` in `S` lies inside `P5`, so `edgeCountIn G S ≤ 10`. -/
private lemma edgeCount_le_10_of_path4_no_nonpath [DecidableEq V] {G : SimpleGraph V} {S : Finset V}
    {x0 x1 x2 x3 x4 : V} (h0 : x0 ∈ S) (h1 : x1 ∈ S) (h2 : x2 ∈ S) (h3 : x3 ∈ S) (h4 : x4 ∈ S)
    (hnd : ([x0, x1, x2, x3, x4] : List V).Nodup)
    (e01 : G.Adj x0 x1) (e12 : G.Adj x1 x2) (e23 : G.Adj x2 x3) (e34 : G.Adj x3 x4)
    (hno6 : ¬ ∃ pair : Fin 4 → V × V, IsLinearForestPairs S pair ∧ 6 ≤ (pairSupp pair).card ∧
      ∀ r : Fin 4, G.Adj (pair r).1 (pair r).2) :
    edgeCountIn G S ≤ 10 := by
  let P5 : Finset V := {x0, x1, x2, x3, x4}
  have hP5_sub : P5 ⊆ S := by
    intro x hx; simp only [P5, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption
  have hP5_c : P5.card = 5 := by
    have hEq : P5 = ([x0, x1, x2, x3, x4] : List V).toFinset := by ext x; simp [P5]
    rw [hEq, List.toFinset_card_of_nodup hnd]; rfl
  -- Helper: any two disjoint blocks of total length 6 (4 edges) contradict `hno6`!
  have hkill6 : ∀ (b1 b2 : List V), 2 ≤ b1.length → 2 ≤ b2.length → b1.length + b2.length = 6 →
      (b1 ++ b2).Nodup → (∀ x ∈ b1 ++ b2, x ∈ S) →
      (∀ p ∈ blockPairs b1, G.Adj p.1 p.2) → (∀ p ∈ blockPairs b2, G.Adj p.1 p.2) → False := by
    intro b1 b2 hl1 hl2 hsum hnd6 hmem6 ha1 ha2
    let bp := blockPairs b1 ++ blockPairs b2
    have hbp_len : bp.length = 4 := by
      simp only [bp, List.length_append, blockPairs_length b1 (by omega), blockPairs_length b2 (by omega)]; omega
    let pair : Fin 4 → V × V := fun r => bp[r.val]'(by omega)
    have hnd_bp : bp.Nodup := by
      have hnd1 := (List.nodup_append.mp hnd6).1
      have hnd2 := (List.nodup_append.mp hnd6).2.1
      have hdj := (List.nodup_append.mp hnd6).2.2
      have hsub_nd : ∀ l : List V, l.Nodup → (blockPairs l).Nodup := by
        intro l; induction l with
        | nil => intro _; simp [blockPairs]
        | cons a t ih =>
          cases t with
          | nil => intro _; simp [blockPairs]
          | cons b s =>
            intro hnd'; rw [List.nodup_cons] at hnd'
            simp only [blockPairs, List.nodup_cons]
            refine ⟨fun hm => ?_, ih hnd'.2⟩
            obtain ⟨i, hi, h1, _⟩ := (mem_blockPairs_iff (b :: s) (a, b)).mp hm
            dsimp only at h1
            exact hnd'.1 (h1 ▸ List.getElem_mem _)
      rw [List.nodup_append]
      refine ⟨hsub_nd b1 hnd1, hsub_nd b2 hnd2, fun p hp1 q hp2 hEq => ?_⟩
      subst hEq
      obtain ⟨i, hi, h1, _⟩ := (mem_blockPairs_iff b1 p).mp hp1
      obtain ⟨i', hi', h1', _⟩ := (mem_blockPairs_iff b2 p).mp hp2
      exact hdj p.1 (h1 ▸ List.getElem_mem _) p.1 (h1' ▸ List.getElem_mem _) rfl
    have hlin : IsLinearForestPairs S pair := by
      refine isLinearForestPairs_of_blocks [b1, b2] (by simpa using hnd6)
        (by intro b hb; simp at hb; rcases hb with rfl | rfl <;> assumption)
        (by simpa using hmem6) ?_ ?_ ?_
      · intro x hx
        simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at hx
        have hmem_bp : ∃ p ∈ bp, x = p.1 ∨ x = p.2 := by
          have hex_in : ∀ l : List V, 2 ≤ l.length → ∀ y ∈ l, ∃ p ∈ blockPairs l, y = p.1 ∨ y = p.2 := by
            intro l hl y hy
            obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hy
            by_cases hlt : i + 1 < l.length
            · exact ⟨(l[i], l[i + 1]), (mem_blockPairs_iff l _).mpr ⟨i, hlt, rfl, rfl⟩, Or.inl rfl⟩
            · exact ⟨(l[i - 1]'(by omega), l[i]), (mem_blockPairs_iff l _).mpr ⟨i - 1, by omega, rfl, by congr 1; omega⟩, Or.inr rfl⟩
          rcases List.mem_append.mp hx with h | h
          · obtain ⟨p, hp, hxy⟩ := hex_in b1 hl1 x h; exact ⟨p, List.mem_append_left _ hp, hxy⟩
          · obtain ⟨p, hp, hxy⟩ := hex_in b2 hl2 x h; exact ⟨p, List.mem_append_right _ hp, hxy⟩
        obtain ⟨p, hp, hxy⟩ := hmem_bp
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
        refine mem_biUnion.mpr ⟨⟨i, by omega⟩, mem_univ _, ?_⟩
        simp only [mem_insert, mem_singleton, pair]; exact hxy
      · intro r
        have hmem : pair r ∈ bp := List.getElem_mem _
        rcases List.mem_append.mp hmem with h | h
        · exact ⟨b1, by simp, Or.inl h⟩
        · exact ⟨b2, by simp, Or.inl h⟩
      · intro r1 r2 hE
        have hno_rev : ∀ p ∈ bp, (p.2, p.1) ∉ bp := by
          intro p hp hrev
          have hmem_one : ∀ l : List V, l.Nodup → ∀ q ∈ blockPairs l, (q.2, q.1) ∉ blockPairs l := by
            intro l hndl q hq1 hq2
            obtain ⟨i1, hi1, ha, hb⟩ := (mem_blockPairs_iff l q).mp hq1
            obtain ⟨i2, hi2, hc, hd⟩ := (mem_blockPairs_iff l (q.2, q.1)).mp hq2
            have e1 := (List.Nodup.getElem_inj_iff hndl).mp (ha.trans hd.symm)
            have e2 := (List.Nodup.getElem_inj_iff hndl).mp (hb.trans hc.symm)
            omega
          have hnd1 := (List.nodup_append.mp hnd6).1
          have hnd2 := (List.nodup_append.mp hnd6).2.1
          have hdj := (List.nodup_append.mp hnd6).2.2
          rcases List.mem_append.mp hp with h1 | h1 <;> rcases List.mem_append.mp hrev with h2 | h2
          · exact hmem_one b1 hnd1 p h1 h2
          · obtain ⟨i1, _, ha, _⟩ := (mem_blockPairs_iff b1 p).mp h1
            obtain ⟨i2, _, _, hb⟩ := (mem_blockPairs_iff b2 (p.2, p.1)).mp h2
            dsimp only at hb
            exact hdj p.1 (ha ▸ List.getElem_mem _) p.1 (hb ▸ List.getElem_mem _) rfl
          · obtain ⟨i1, _, ha, _⟩ := (mem_blockPairs_iff b2 p).mp h1
            obtain ⟨i2, _, _, hb⟩ := (mem_blockPairs_iff b1 (p.2, p.1)).mp h2
            dsimp only at hb
            exact hdj p.1 (hb ▸ List.getElem_mem _) p.1 (ha ▸ List.getElem_mem _) rfl
          · exact hmem_one b2 hnd2 p h1 h2
        have hp12 : pair r1 = pair r2 ∨ pair r1 = ((pair r2).2, (pair r2).1) := by
          have h1 : (pair r1).1 ∈ ({(pair r2).1, (pair r2).2} : Finset V) := hE ▸ by simp
          have h2 : (pair r1).2 ∈ ({(pair r2).1, (pair r2).2} : Finset V) := hE ▸ by simp
          have hne1 : (pair r1).1 ≠ (pair r1).2 := by
            have hm : pair r1 ∈ bp := List.getElem_mem _
            rcases List.mem_append.mp hm with h | h
            · exact (ha1 _ h).ne
            · exact (ha2 _ h).ne
          simp only [mem_insert, mem_singleton] at h1 h2
          rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
          · exact (hne1 (h1.trans h2.symm)).elim
          · left; exact Prod.ext h1 h2
          · right; exact Prod.ext h1 h2
          · exact (hne1 (h1.trans h2.symm)).elim
        rcases hp12 with h | h
        · exact Fin.ext ((List.Nodup.getElem_inj_iff hnd_bp).mp h)
        · exact (hno_rev (pair r2) (List.getElem_mem _) (h ▸ List.getElem_mem _)).elim
    have hsupp6 : 6 ≤ (pairSupp pair).card := by
      have hsub6 : (b1 ++ b2).toFinset ⊆ pairSupp pair := by
        intro x hx; rw [List.mem_toFinset] at hx
        have hex_in : ∀ l : List V, 2 ≤ l.length → ∀ y ∈ l, ∃ p ∈ blockPairs l, y = p.1 ∨ y = p.2 := by
          intro l hl y hy
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hy
          by_cases hlt : i + 1 < l.length
          · exact ⟨(l[i], l[i + 1]), (mem_blockPairs_iff l _).mpr ⟨i, hlt, rfl, rfl⟩, Or.inl rfl⟩
          · exact ⟨(l[i - 1]'(by omega), l[i]), (mem_blockPairs_iff l _).mpr ⟨i - 1, by omega, rfl, by congr 1; omega⟩, Or.inr rfl⟩
        have hmem_bp : ∃ p ∈ bp, x = p.1 ∨ x = p.2 := by
          rcases List.mem_append.mp hx with h | h
          · obtain ⟨p, hp, hxy⟩ := hex_in b1 hl1 x h; exact ⟨p, List.mem_append_left _ hp, hxy⟩
          · obtain ⟨p, hp, hxy⟩ := hex_in b2 hl2 x h; exact ⟨p, List.mem_append_right _ hp, hxy⟩
        obtain ⟨p, hp, hxy⟩ := hmem_bp
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
        refine mem_biUnion.mpr ⟨⟨i, by omega⟩, mem_univ _, ?_⟩
        simp only [mem_insert, mem_singleton, pair]; exact hxy
      calc 6 = (b1 ++ b2).length := by rw [List.length_append]; omega
        _ = (b1 ++ b2).toFinset.card := (List.toFinset_card_of_nodup hnd6).symm
        _ ≤ (pairSupp pair).card := card_le_card hsub6
    apply hno6; refine ⟨pair, hlin, hsupp6, fun r => ?_⟩
    have hm : pair r ∈ bp := List.getElem_mem _
    rcases List.mem_append.mp hm with h | h
    · exact ha1 _ h
    · exact ha2 _ h
  -- No edge of `G` in `S` touches `S \ P5`!
  have hno_out : ∀ u ∈ S \ P5, ∀ w ∈ S, ¬ G.Adj u w := by
    intro u hu w hw huw
    have huS := (mem_sdiff.mp hu).1; have huP := (mem_sdiff.mp hu).2
    simp only [P5, mem_insert, mem_singleton, not_or] at huP
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
    by_cases hwP : w ∈ P5
    · simp only [P5, mem_insert, mem_singleton] at hwP
      rcases hwP with hwx | hwx | hwx | hwx | hwx <;> subst w
      · exact hkill6 [u, x0, x1] [x2, x3, x4] (by simp) (by simp) (by simp)
          (by simp [huP, hnd]) (by intro z hz; simp at hz; rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
          (by intro p hp; simp [blockPairs] at hp; rcases hp with rfl | rfl <;> assumption)
          (by intro p hp; simp [blockPairs] at hp; rcases hp with rfl | rfl <;> assumption)
      · exact hkill6 [u, x1, x0] [x2, x3, x4] (by simp) (by simp) (by simp)
          (by simp [huP, hnd, Ne.symm hnd.1.1]) (by intro z hz; simp at hz; rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
          (by intro p hp; simp [blockPairs] at hp; rcases hp with rfl | rfl; exact huw; exact e01.symm)
          (by intro p hp; simp [blockPairs] at hp; rcases hp with rfl | rfl <;> assumption)
      · exact hkill6 [x0, x1] [u, x2, x3, x4] (by simp) (by simp) (by simp)
          (by simp [huP, hnd, Ne.symm huP.1, Ne.symm huP.2.1]) (by intro z hz; simp at hz; rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
          (by intro p hp; simp [blockPairs] at hp; rcases hp with rfl; exact e01)
          (by intro p hp; simp [blockPairs] at hp; rcases hp with rfl | rfl | rfl <;> assumption)
      · exact hkill6 [x0, x1, x2] [u, x3, x4] (by simp) (by simp) (by simp)
          (by simp [huP, hnd, Ne.symm huP.1, Ne.symm huP.2.1, Ne.symm huP.2.2.1])
          (by intro z hz; simp at hz; rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
          (by intro p hp; simp [blockPairs] at hp; rcases hp with rfl | rfl <;> assumption)
          (by intro p hp; simp [blockPairs] at hp; rcases hp with rfl | rfl <;> assumption)
      · exact hkill6 [x0, x1, x2] [x3, x4, u] (by simp) (by simp) (by simp)
          (by simp [hnd, Ne.symm huP.1, Ne.symm huP.2.1, Ne.symm huP.2.2.1, Ne.symm huP.2.2.2.1, Ne.symm huP.2.2.2.2])
          (by intro z hz; simp at hz; rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
          (by intro p hp; simp [blockPairs] at hp; rcases hp with rfl | rfl <;> assumption)
          (by intro p hp; simp [blockPairs] at hp; rcases hp with rfl | rfl; exact e34; exact huw.symm)
    · simp only [P5, mem_insert, mem_singleton, not_or] at hwP
      exact hkill6 [x0, x1, x2, x3] [u, w] (by simp) (by simp) (by simp)
        (by simp [hnd, huw.ne, Ne.symm huP.1, Ne.symm huP.2.1, Ne.symm huP.2.2.1, Ne.symm huP.2.2.2.1,
          Ne.symm hwP.1, Ne.symm hwP.2.1, Ne.symm hwP.2.2.1, Ne.symm hwP.2.2.2.1])
        (by intro z hz; simp at hz; rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
        (by intro p hp; simp [blockPairs] at hp; rcases hp with rfl | rfl | rfl <;> assumption)
        (by intro p hp; simp [blockPairs] at hp; rcases hp with rfl; exact huw)
  have hsplit := edgeCountIn_union_disjoint G (A := P5) (B := S \ P5) Finset.disjoint_sdiff
  rw [union_sdiff_of_subset hP5_sub] at hsplit
  have hRem0 : edgeCountIn G (S \ P5) = 0 := by
    have h2 := two_mul_edgeCountIn_eq_sum_degIn G (S \ P5)
    have hz : ∑ u ∈ S \ P5, degIn G (S \ P5) u = 0 := Finset.sum_eq_zero fun u hu => by
      unfold degIn; rw [card_eq_zero, filter_eq_empty_iff]
      exact fun w hw => hno_out u hu w (sdiff_subset hw)
    omega
  have hCross0 : crossEdges G P5 (S \ P5) = 0 := by
    rw [crossEdges_comm, crossEdges_eq_sum_degIn, Finset.sum_eq_zero]
    intro u hu; unfold degIn; rw [card_eq_zero, filter_eq_empty_iff]
    exact fun w hw => hno_out u hu w (hP5_sub hw)
  have hP5_10 : 2 * edgeCountIn G P5 ≤ 20 := by
    have := edgeCountIn_le_choose_two G P5; rw [hP5_c] at this; exact this
  omega

/-- On 8 vertices `S`, a graph `G` with NO 4-edge linear forest of support size `≥ 6` has `≤ 10` edges. -/
private lemma edgeCount_le_10_of_no_nonpath_4linforest [DecidableEq V] {G : SimpleGraph V} {S : Finset V}
    (hS : S.card = 8)
    (hno6 : ¬ ∃ pair : Fin 4 → V × V, IsLinearForestPairs S pair ∧ 6 ≤ (pairSupp pair).card ∧
      ∀ r : Fin 4, G.Adj (pair r).1 (pair r).2) :
    edgeCountIn G S ≤ 10 := by
  by_cases h4 : ∃ pair : Fin 4 → V × V, IsLinearForestPairs S pair ∧ ∀ r : Fin 4, G.Adj (pair r).1 (pair r).2
  · obtain ⟨pair, hlin, hadj⟩ := h4
    obtain ⟨blocks, hnd, hlen, hsupp, hflat_len, hblen, _, hmap, _⟩ := isLinearForestPairs_to_blocks hlin
    have hcard_lt6 : (pairSupp pair).card < 6 := by
      by_contra hge6; exact hno6 ⟨pair, hlin, by omega, hadj⟩
    have hblen_pos : 1 ≤ blocks.length := by
      by_contra h0
      have hb0 : blocks = [] := List.eq_nil_of_length_eq_zero (by omega)
      obtain ⟨b, hb, _⟩ := hmap 0; rw [hb0] at hb; simp at hb
    have hblen1 : blocks.length = 1 := by omega
    obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp hblen1
    have hb_len : b.length = 5 := by
      simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at hflat_len
      simp only [List.length_cons, List.length_nil] at hblen
      omega
    obtain ⟨x0, x1, x2, x3, x4, rfl⟩ : ∃ x0 x1 x2 x3 x4, b = [x0, x1, x2, x3, x4] := by
      match b, hb_len with
      | [x0, x1, x2, x3, x4], _ => exact ⟨x0, x1, x2, x3, x4, rfl⟩
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at hnd hsupp
    have hmem : ∀ z ∈ ([x0, x1, x2, x3, x4] : List V), z ∈ S := fun z hz =>
      hlin.1 (hsupp ▸ List.mem_toFinset.mpr hz)
    have hbp_adj : ∀ p ∈ blockPairs [x0, x1, x2, x3, x4], G.Adj p.1 p.2 := by
      -- Since `blockPairs b` has length 4 and `hmap` maps all 4 distinct unordered pairs into it, every element is hit!
      let bp := blockPairs [x0, x1, x2, x3, x4]
      let toUnord : V × V → Finset V := fun p => {p.1, p.2}
      have hsub : (univ : Finset (Fin 4)).image (fun r => toUnord (pair r)) ⊆ bp.toFinset.image toUnord := by
        intro s hs
        obtain ⟨r, _, rfl⟩ := mem_image.mp hs
        obtain ⟨b', hb', hp | hp⟩ := hmap r
        · simp at hb'; subst hb'
          exact mem_image.mpr ⟨pair r, List.mem_toFinset.mpr hp, rfl⟩
        · simp at hb'; subst hb'
          exact mem_image.mpr ⟨((pair r).2, (pair r).1), List.mem_toFinset.mpr hp, by simp [toUnord, Finset.pair_comm]⟩
      have huniq : ∀ r1 r2 : Fin 4, toUnord (pair r1) = toUnord (pair r2) → r1 = r2 :=
        (isLinearForestPairs_to_blocks hlin).choose_spec.2.2.2.2.2.2.2
      have hc1 : ((univ : Finset (Fin 4)).image fun r => toUnord (pair r)).card = 4 := by
        rw [card_image_of_injective _ huniq, card_univ, Fintype.card_fin]
      have hc2 : (bp.toFinset.image toUnord).card ≤ 4 :=
        card_image_le.trans ((List.toFinset_card_le bp).trans (by simp [bp, blockPairs]))
      have hEq := Finset.eq_of_subset_of_card_le hsub (by omega)
      intro p hp
      have hm : toUnord p ∈ (univ : Finset (Fin 4)).image (fun r => toUnord (pair r)) :=
        hEq.symm ▸ mem_image.mpr ⟨p, List.mem_toFinset.mpr hp, rfl⟩
      obtain ⟨r, _, hr⟩ := mem_image.mp hm
      dsimp only [toUnord] at hr
      have h1 : p.1 ∈ ({(pair r).1, (pair r).2} : Finset V) := hr ▸ by simp
      have h2 : p.2 ∈ ({(pair r).1, (pair r).2} : Finset V) := hr ▸ by simp
      have hne_p : p.1 ≠ p.2 := by
        obtain ⟨i, hi, ha, hb⟩ := (mem_blockPairs_iff _ p).mp hp
        intro hEq'; have := (List.Nodup.getElem_inj_iff hnd).mp (ha.trans (hEq'.trans hb.symm)); omega
      simp only [mem_insert, mem_singleton] at h1 h2
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exact (hne_p (h1.trans h2.symm)).elim
      · rw [h1, h2]; exact hadj r
      · rw [h1, h2]; exact (hadj r).symm
      · exact (hne_p (h1.trans h2.symm)).elim
    exact edgeCount_le_10_of_path4_no_nonpath
      (hmem x0 (by simp)) (hmem x1 (by simp)) (hmem x2 (by simp)) (hmem x3 (by simp)) (hmem x4 (by simp))
      hnd (hbp_adj (x0, x1) (by simp [blockPairs])) (hbp_adj (x1, x2) (by simp [blockPairs]))
      (hbp_adj (x2, x3) (by simp [blockPairs])) (hbp_adj (x3, x4) (by simp [blockPairs])) hno6
  · exact (edgeCount_le_8_of_no_4linforest hS h4).trans (by omega)

/-- Erase-one averaging helper: `∑ x ∈ S, edgeCountIn G (S.erase x) = (S.card - 2) * edgeCountIn G S`. -/
private lemma sum_edgeCountIn_erase [DecidableEq V] (G : SimpleGraph V) (S : Finset V) (hS : 2 ≤ S.card) :
    ∑ x ∈ S, edgeCountIn G (S.erase x) = (S.card - 2) * edgeCountIn G S := by
  have hsum_deg : ∑ x ∈ S, (edgeCountIn G (S.erase x) + degIn G S x) = S.card * edgeCountIn G S := by
    calc ∑ x ∈ S, (edgeCountIn G (S.erase x) + degIn G S x)
        = ∑ _x ∈ S, edgeCountIn G S := sum_congr rfl fun x hx => (edgeCountIn_erase G hx).symm
      _ = S.card * edgeCountIn G S := by rw [sum_const, smul_eq_mul]
  rw [sum_add_distrib, ← two_mul_edgeCountIn_eq_sum_degIn] at hsum_deg
  have : (S.card - 2) * edgeCountIn G S + 2 * edgeCountIn G S = S.card * edgeCountIn G S := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hS]
  omega

/-- **Erdős-Gallai 6-Edge Path Bound (Paper §11.4 §3.3 & §4.4):**
    Any graph `G` on `S` with `5 * S.card < 2 * edgeCountIn G S` contains a 6-edge simple path! -/
private lemma exists_path6_of_edges_gt [DecidableEq V] {G : SimpleGraph V} {S : Finset V}
    (hgt : 5 * S.card < 2 * edgeCountIn G S) :
    ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ HasPathIn G S 6 u v := by
  suffices ∀ n : ℕ, ∀ T : Finset V, T.card = n → 5 * T.card < 2 * edgeCountIn G T →
      ∃ u ∈ T, ∃ v ∈ T, u ≠ v ∧ HasPathIn G T 6 u v from this S.card S rfl hgt
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro T hTn hgtT
    have hT7 : 7 ≤ T.card := by
      have hmax := edgeCountIn_le_choose_two G T
      by_contra hlt7
      have : T.card * (T.card - 1) ≤ 5 * T.card := by
        rcases (by omega : T.card = 0 ∨ T.card = 1 ∨ T.card = 2 ∨ T.card = 3 ∨ T.card = 4 ∨ T.card = 5 ∨ T.card = 6) with
          h | h | h | h | h | h | h <;> rw [h] <;> decide
      omega
    by_cases hlow : ∃ x ∈ T, degIn G T x ≤ 2
    · obtain ⟨x, hxT, hdx⟩ := hlow
      have her := edgeCountIn_erase G hxT
      have hcard_er : (T.erase x).card = T.card - 1 := card_erase_of_mem hxT
      obtain ⟨u, hu, v, hv, huv, hp⟩ := ih (T.erase x).card (by omega) (T.erase x) rfl (by omega)
      exact ⟨u, erase_subset _ _ hu, v, erase_subset _ _ hv, huv, hp.mono_set (erase_subset _ _)⟩
    · push Not at hlow
      -- Minimum degree in `T` is `≥ 3`! Consider the longest simple path in `T`.
      let HasLen (L : ℕ) : Prop := ∃ u ∈ T, ∃ v ∈ T, HasPathIn G T L u v
      have hnonempty : ((range (T.card + 1)).filter HasLen).Nonempty := by
        obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
        refine ⟨0, mem_filter.mpr ⟨mem_range.mpr (by omega), u, hu, u, hu,
          fun _ => u, fun a b _ => Fin.ext (by have := a.isLt; have := b.isLt; omega), fun _ => hu, rfl, rfl, fun i => i.elim0⟩⟩
      let Lmax := ((range (T.card + 1)).filter HasLen).max' hnonempty
      have hLmax_mem := max'_mem _ hnonempty
      have hLmax_le : ∀ L, L ≤ T.card → HasLen L → L ≤ Lmax := fun L hLt hL =>
        le_max' _ L (mem_filter.mpr ⟨mem_range.mpr (by omega), hL⟩)
      have hLmax_lt_T : ∀ L, HasLen L → L < T.card := by
        rintro L ⟨_, _, _, _, f, hfinj, hfmem, _, _, _⟩
        have hle : (univ.image f).card ≤ T.card := card_le_card (image_subset_iff.mpr fun i _ => hfmem i)
        rw [card_image_of_injective _ hfinj, card_univ, Fintype.card_fin] at hle; omega
      obtain ⟨u0, hu0, v0, hv0, f, hfinj, hfmem, hf0, hflast, hfadj⟩ := (mem_filter.mp hLmax_mem).2
      by_cases hge6 : 6 ≤ Lmax
      · let f6 : Fin 7 → V := fun i => f ⟨i.val, by omega⟩
        have hf6_inj : Function.Injective f6 := fun a b h =>
          Fin.ext (by have := congrArg Fin.val (hfinj h); dsimp only at this; exact this)
        refine ⟨f6 0, hfmem _, f6 6, hfmem _, fun h => by have := hf6_inj h; contradiction,
          f6, hf6_inj, fun i => hfmem _, rfl, rfl, fun i => hfadj ⟨i.val, by omega⟩⟩
      · -- `Lmax ≤ 5`: all neighbors of `f 0` and `f Lmax` lie on `V_P = univ.image f`!
        let VP : Finset V := univ.image f
        have hVP_sub : VP ⊆ T := image_subset_iff.mpr fun i _ => hfmem i
        have hVP_c : VP.card = Lmax + 1 := by
          rw [card_image_of_injective _ hfinj, card_univ, Fintype.card_fin]
        have hnbr_0 : ∀ w ∈ T, G.Adj (f ⟨0, by omega⟩) w → w ∈ VP := by
          intro w hwT hadj
          by_contra hnot
          let g : Fin (Lmax + 2) → V := fun i =>
            if h0 : i.val = 0 then w else f ⟨i.val - 1, by omega⟩
          have hg_inj : Function.Injective g := by
            intro a b hEq; dsimp only [g] at hEq
            split_ifs at hEq with ha hb hb
            · exact Fin.ext (by omega)
            · exact (hnot (hEq ▸ mem_image_of_mem f (mem_univ _))).elim
            · exact (hnot (hEq.symm ▸ mem_image_of_mem f (mem_univ _))).elim
            · have := congrArg Fin.val (hfinj hEq); dsimp only at this; exact Fin.ext (by omega)
          have hL1 : HasLen (Lmax + 1) := ⟨w, hwT, f ⟨Lmax, by omega⟩, hfmem _, g, hg_inj,
            fun i => by dsimp only [g]; split_ifs; exact hwT; exact hfmem _,
            by simp [g], by dsimp only [g]; rw [dite_eq_right (by omega)]; rfl,
            fun i => by
              dsimp only [g]
              by_cases hi : i.val = 0
              · rw [dite_eq_left hi, dite_eq_right (by omega)]
                convert hadj.symm using 2 <;> exact Fin.ext (by dsimp only; omega)
              · rw [dite_eq_right hi, dite_eq_right (by omega)]
                convert hfadj ⟨i.val - 1, by omega⟩ using 2 <;> exact Fin.ext (by dsimp only; omega)⟩
          have := hLmax_le (Lmax + 1) (by omega) hL1; omega
        have hnbr_end : ∀ w ∈ T, G.Adj (f ⟨Lmax, by omega⟩) w → w ∈ VP := by
          intro w hwT hadj
          by_contra hnot
          let g : Fin (Lmax + 2) → V := fun i =>
            if hi : i.val ≤ Lmax then f ⟨i.val, by omega⟩ else w
          have hg_inj : Function.Injective g := by
            intro a b hEq; dsimp only [g] at hEq
            split_ifs at hEq with ha hb hb
            · have := congrArg Fin.val (hfinj hEq); dsimp only at this; exact Fin.ext this
            · exact (hnot (hEq ▸ mem_image_of_mem f (mem_univ _))).elim
            · exact (hnot (hEq.symm ▸ mem_image_of_mem f (mem_univ _))).elim
            · have := a.isLt; have := b.isLt; exact Fin.ext (by omega)
          have hL1 : HasLen (Lmax + 1) := ⟨f ⟨0, by omega⟩, hfmem _, w, hwT, g, hg_inj,
            fun i => by dsimp only [g]; split_ifs; exact hfmem _; exact hwT,
            by simp [g], by dsimp only [g]; rw [dite_eq_right (by omega)],
            fun i => by
              dsimp only [g]
              by_cases hi : i.val < Lmax
              · rw [dite_eq_left (by omega), dite_eq_left (by omega)]
                exact hfadj ⟨i.val, hi⟩
              · rw [dite_eq_left (by omega), dite_eq_right (by omega)]
                convert hadj using 2 <;> exact Fin.ext (by dsimp only; have := i.isLt; omega)⟩
          have := hLmax_le (Lmax + 1) (by omega) hL1; omega
        have hdeg0 : 3 ≤ degIn G VP (f ⟨0, by omega⟩) := by
          have h3 := hlow (f ⟨0, by omega⟩) (hfmem _)
          have hEq : VP.filter (G.Adj (f ⟨0, by omega⟩)) = T.filter (G.Adj (f ⟨0, by omega⟩)) := by
            ext w; simp only [mem_filter]
            exact ⟨fun ⟨hwV, h⟩ => ⟨hVP_sub hwV, h⟩, fun ⟨hwT, h⟩ => ⟨hnbr_0 w hwT h, h⟩⟩
          unfold degIn at h3 ⊢; rw [hEq]; omega
        have hdegL : 3 ≤ degIn G VP (f ⟨Lmax, by omega⟩) := by
          have h3 := hlow (f ⟨Lmax, by omega⟩) (hfmem _)
          have hEq : VP.filter (G.Adj (f ⟨Lmax, by omega⟩)) = T.filter (G.Adj (f ⟨Lmax, by omega⟩)) := by
            ext w; simp only [mem_filter]
            exact ⟨fun ⟨hwV, h⟩ => ⟨hVP_sub hwV, h⟩, fun ⟨hwT, h⟩ => ⟨hnbr_end w hwT h, h⟩⟩
          unfold degIn at h3 ⊢; rw [hEq]; omega
        have hLmax_ge3 : 3 ≤ Lmax := by
          have hle := degIn_le_card_sub_one G VP (mem_image_of_mem f (mem_univ ⟨0, by omega⟩))
          rw [hVP_c] at hle; omega
        -- Close `VP` into a cycle `c : Fin (Lmax + 1) → V` via Ore pigeonhole (`3 + 3 = 6 > Lmax`)!
        let A : Finset (Fin Lmax) := univ.filter fun i => G.Adj (f ⟨0, by omega⟩) (f ⟨i.val + 1, by omega⟩)
        let B' : Finset (Fin Lmax) := univ.filter fun i => G.Adj (f ⟨i.val, by omega⟩) (f ⟨Lmax, by omega⟩)
        have hA3 : 3 ≤ A.card := hdeg0.trans (card_le_of_inj
          (fun w => if h : ∃ i : Fin Lmax, f ⟨i.val + 1, by omega⟩ = w then h.choose else ⟨0, by omega⟩)
          (fun w hw => by
            obtain ⟨hwV, hadj⟩ := mem_filter.mp hw
            obtain ⟨j, _, rfl⟩ := mem_image.mp hwV
            have hj0 : 0 < j.val := by
              by_contra h0; have : j = ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega)
              rw [this] at hadj; exact hadj.ne rfl
            have hex : ∃ i : Fin Lmax, f ⟨i.val + 1, by omega⟩ = f j :=
              ⟨⟨j.val - 1, by omega⟩, congrArg f (Fin.ext (by dsimp only; omega))⟩
            simp only [hex, ↓reduceDIte, A, mem_filter, mem_univ, true_and]
            exact hex.choose_spec.symm ▸ hadj)
          (fun w1 hw1 w2 hw2 hEq => by
            have h1 : ∃ i : Fin Lmax, f ⟨i.val + 1, by omega⟩ = w1 := by
              obtain ⟨j, _, rfl⟩ := mem_image.mp (mem_filter.mp hw1).1
              have hj0 : 0 < j.val := by
                by_contra h0; have hje : j = ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega)
                exact (mem_filter.mp hw1).2.ne (congrArg f hje.symm)
              exact ⟨⟨j.val - 1, by omega⟩, congrArg f (Fin.ext (by dsimp only; omega))⟩
            have h2 : ∃ i : Fin Lmax, f ⟨i.val + 1, by omega⟩ = w2 := by
              obtain ⟨j, _, rfl⟩ := mem_image.mp (mem_filter.mp hw2).1
              have hj0 : 0 < j.val := by
                by_contra h0; have hje : j = ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega)
                exact (mem_filter.mp hw2).2.ne (congrArg f hje.symm)
              exact ⟨⟨j.val - 1, by omega⟩, congrArg f (Fin.ext (by dsimp only; omega))⟩
            simp only [h1, h2, ↓reduceDIte] at hEq
            rw [← h1.choose_spec, ← h2.choose_spec, hEq]))
        have hB3 : 3 ≤ B'.card := hdegL.trans (card_le_of_inj
          (fun w => if h : ∃ i : Fin Lmax, f ⟨i.val, by omega⟩ = w then h.choose else ⟨0, by omega⟩)
          (fun w hw => by
            obtain ⟨hwV, hadj⟩ := mem_filter.mp hw
            obtain ⟨j, _, rfl⟩ := mem_image.mp hwV
            have hjL : j.val < Lmax := by
              by_contra hL; have : j = ⟨Lmax, by omega⟩ := Fin.ext (by dsimp only; have := j.isLt; omega)
              rw [this] at hadj; exact hadj.ne rfl
            have hex : ∃ i : Fin Lmax, f ⟨i.val, by omega⟩ = f j := ⟨⟨j.val, hjL⟩, rfl⟩
            simp only [hex, ↓reduceDIte, B', mem_filter, mem_univ, true_and]
            exact hex.choose_spec.symm ▸ hadj.symm)
          (fun w1 hw1 w2 hw2 hEq => by
            have h1 : ∃ i : Fin Lmax, f ⟨i.val, by omega⟩ = w1 := by
              obtain ⟨j, _, rfl⟩ := mem_image.mp (mem_filter.mp hw1).1
              have hjL : j.val < Lmax := by
                by_contra hL; have hje : j = ⟨Lmax, by omega⟩ := Fin.ext (by dsimp only; have := j.isLt; omega)
                exact (mem_filter.mp hw1).2.ne (congrArg f hje.symm)
              exact ⟨⟨j.val, hjL⟩, rfl⟩
            have h2 : ∃ i : Fin Lmax, f ⟨i.val, by omega⟩ = w2 := by
              obtain ⟨j, _, rfl⟩ := mem_image.mp (mem_filter.mp hw2).1
              have hjL : j.val < Lmax := by
                by_contra hL; have hje : j = ⟨Lmax, by omega⟩ := Fin.ext (by dsimp only; have := j.isLt; omega)
                exact (mem_filter.mp hw2).2.ne (congrArg f hje.symm)
              exact ⟨⟨j.val, hjL⟩, rfl⟩
            simp only [h1, h2, ↓reduceDIte] at hEq
            rw [← h1.choose_spec, ← h2.choose_spec, hEq]))
        have hinter : (A ∩ B').Nonempty := by
          rw [← card_pos]
          have hcu := card_union_add_card_inter A B'
          have hun : (A ∪ B').card ≤ Lmax := (card_le_card (subset_univ _)).trans (by rw [card_univ, Fintype.card_fin])
          omega
        obtain ⟨k, hk⟩ := hinter
        have hAk := (mem_filter.mp (mem_inter.mp hk).1).2
        have hBk := (mem_filter.mp (mem_inter.mp hk).2).2
        -- Build spanning cycle `c : Fin (Lmax + 1) → V` on `VP`!
        let c : Fin (Lmax + 1) → V := fun i =>
          if hi : i.val ≤ k.val then f ⟨i.val, by omega⟩
          else f ⟨Lmax + 1 + k.val - i.val, by omega⟩
        have hc_inj : Function.Injective c := by
          intro i j hEq; dsimp only [c] at hEq
          split_ifs at hEq with hi hj hj
          · exact Fin.ext (by have := congrArg Fin.val (hfinj hEq); dsimp only at this; exact this)
          · have := congrArg Fin.val (hfinj hEq); dsimp only at this; have := j.isLt; omega
          · have := congrArg Fin.val (hfinj hEq); dsimp only at this; have := i.isLt; omega
          · have := congrArg Fin.val (hfinj hEq); dsimp only at this; have := i.isLt; have := j.isLt; exact Fin.ext (by omega)
        have hc_mem : ∀ i, c i ∈ VP := fun i => by dsimp only [c]; split_ifs <;> exact mem_image_of_mem f (mem_univ _)
        have hc_img : univ.image c = VP := Finset.eq_of_subset_of_card_le
          (image_subset_iff.mpr fun i _ => hc_mem i)
          (by rw [card_image_of_injective _ hc_inj, card_univ, Fintype.card_fin, hVP_c])
        have hc_adj : ∀ i : Fin (Lmax + 1), G.Adj (c i) (c ⟨(i.val + 1) % (Lmax + 1), Nat.mod_lt _ (by omega)⟩) := by
          intro i; have hi := i.isLt; have hklt := k.isLt; dsimp only [c]
          by_cases h1 : i.val < k.val
          · have hnext : (i.val + 1) % (Lmax + 1) = i.val + 1 := Nat.mod_eq_of_lt (by omega)
            rw [dite_eq_left (by omega), dite_eq_left (by rw [hnext]; omega)]
            convert hfadj ⟨i.val, by omega⟩ using 2 <;> exact Fin.ext (by dsimp only; exact hnext)
          · by_cases h2 : i.val = k.val
            · have hnext : (i.val + 1) % (Lmax + 1) = k.val + 1 := by rw [Nat.mod_eq_of_lt (by omega)]; omega
              rw [dite_eq_left (by omega), dite_eq_right (by rw [hnext]; omega)]
              have hA' : (⟨i.val, by omega⟩ : Fin (Lmax + 1)) = ⟨k.val, by omega⟩ := Fin.ext (by dsimp only; omega)
              have hB' : (⟨Lmax + 1 + k.val - (i.val + 1) % (Lmax + 1), by omega⟩ : Fin (Lmax + 1)) = ⟨Lmax, by omega⟩ :=
                Fin.ext (by dsimp only; rw [hnext]; omega)
              rw [hA', hB']; exact hBk
            · rw [dite_eq_right (by omega)]
              by_cases hlast : i.val + 1 < Lmax + 1
              · have hnext : (i.val + 1) % (Lmax + 1) = i.val + 1 := Nat.mod_eq_of_lt hlast
                rw [dite_eq_right (by rw [hnext]; omega)]
                have hst := hfadj ⟨Lmax + k.val - i.val, by omega⟩
                have hA' : (⟨Lmax + k.val - i.val + 1, by omega⟩ : Fin (Lmax + 1)) = ⟨Lmax + 1 + k.val - i.val, by omega⟩ :=
                  Fin.ext (by dsimp only; omega)
                have hB' : (⟨Lmax + 1 + k.val - (i.val + 1) % (Lmax + 1), by omega⟩ : Fin (Lmax + 1)) = ⟨Lmax + k.val - i.val, by omega⟩ :=
                  Fin.ext (by dsimp only; rw [hnext]; omega)
                rw [hB', ← hA']; exact hst.symm
              · have hnext : (i.val + 1) % (Lmax + 1) = 0 := by rw [show i.val + 1 = Lmax + 1 by omega, Nat.mod_self]
                rw [dite_eq_left (by rw [hnext]; omega)]
                have hA' : (⟨Lmax + 1 + k.val - i.val, by omega⟩ : Fin (Lmax + 1)) = ⟨k.val + 1, by omega⟩ :=
                  Fin.ext (by dsimp only; omega)
                have hB' : (⟨(i.val + 1) % (Lmax + 1), by omega⟩ : Fin (Lmax + 1)) = ⟨0, by omega⟩ :=
                  Fin.ext (by dsimp only; exact hnext)
                rw [hA', hB']; exact hAk.symm
        -- No edge can cross between `VP` and `T \ VP` (else extend the cycle to a path of length `Lmax + 1`)!
        have hno_cross : ∀ x ∈ VP, ∀ w ∈ T \ VP, ¬ G.Adj x w := by
          intro x hx w hw hxw
          obtain ⟨r0, _, rfl⟩ := mem_image.mp (hc_img.symm ▸ hx)
          have hwT := (mem_sdiff.mp hw).1; have hwV := (mem_sdiff.mp hw).2
          let g : Fin (Lmax + 2) → V := fun i =>
            if h0 : i.val = 0 then w
            else c ⟨(r0.val + (i.val - 1)) % (Lmax + 1), Nat.mod_lt _ (by omega)⟩
          have hg_inj : Function.Injective g := by
            intro a b hEq; dsimp only [g] at hEq
            split_ifs at hEq with ha hb hb
            · exact Fin.ext (by omega)
            · exact (hwV (hEq ▸ hc_mem _)).elim
            · exact (hwV (hEq.symm ▸ hc_mem _)).elim
            · have hv := congrArg Fin.val (hc_inj hEq); dsimp only at hv
              have ha' := a.isLt; have hb' := b.isLt; have hr := r0.isLt
              have h1 : (⟨a.val - 1, by omega⟩ : Fin (Lmax + 1)) = ⟨b.val - 1, by omega⟩ := by
                have := (Nat.ModEq.add_left_cancel' r0.val (show r0.val + (a.val - 1) ≡ r0.val + (b.val - 1) [MOD Lmax + 1] from hv))
                exact Fin.ext (by
                  change (a.val - 1) % (Lmax + 1) = (b.val - 1) % (Lmax + 1) at this
                  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this; exact this)
              exact Fin.ext (by have := congrArg Fin.val h1; dsimp only at this; omega)
          have hL1 : HasLen (Lmax + 1) := ⟨w, hwT, g ⟨Lmax + 1, by omega⟩,
            by dsimp only [g]; rw [dite_eq_right (by omega)]; exact hVP_sub (hc_mem _),
            g, hg_inj,
            fun i => by dsimp only [g]; split_ifs; exact hwT; exact hVP_sub (hc_mem _),
            by simp [g], rfl,
            fun i => by
              dsimp only [g]
              by_cases hi : i.val = 0
              · rw [dite_eq_left hi, dite_eq_right (by omega)]
                have hidx : (⟨(r0.val + (i.val + 1 - 1)) % (Lmax + 1), Nat.mod_lt _ (by omega)⟩ : Fin (Lmax + 1)) = r0 :=
                  Fin.ext (by dsimp only; rw [hi]; simp [Nat.mod_eq_of_lt r0.isLt])
                rw [hidx]; exact hxw.symm
              · rw [dite_eq_right hi, dite_eq_right (by omega)]
                have hst := hc_adj ⟨(r0.val + (i.val - 1)) % (Lmax + 1), Nat.mod_lt _ (by omega)⟩
                have hidx : (⟨((r0.val + (i.val - 1)) % (Lmax + 1) + 1) % (Lmax + 1), Nat.mod_lt _ (by omega)⟩ : Fin (Lmax + 1)) =
                    ⟨(r0.val + (i.val + 1 - 1)) % (Lmax + 1), Nat.mod_lt _ (by omega)⟩ := by
                  apply Fin.ext; dsimp only; rw [Nat.mod_add_mod]; congr 1; omega
                rw [hidx] at hst; exact hst⟩
          have := hLmax_le (Lmax + 1) (by omega) hL1; omega
        -- Split `T = VP ∪ (T \ VP)` and apply IH to `T \ VP`!
        have hsplit := edgeCountIn_union_disjoint G (A := VP) (B := T \ VP) Finset.disjoint_sdiff
        rw [union_sdiff_of_subset hVP_sub] at hsplit
        have hcross0 : crossEdges G VP (T \ VP) = 0 := by
          rw [crossEdges_eq_sum_degIn, Finset.sum_eq_zero]
          intro x hx; unfold degIn; rw [card_eq_zero, filter_eq_empty_iff]
          exact fun w hw => hno_cross x hx w hw
        have hVP_le : 2 * edgeCountIn G VP ≤ 5 * VP.card := by
          have h1 := edgeCountIn_le_choose_two G VP
          have h2 : VP.card - 1 ≤ 5 := by omega
          exact h1.trans ((Nat.mul_le_mul_left _ h2).trans (by rw [Nat.mul_comm]))
        have hrem_c : (T \ VP).card = T.card - VP.card := card_sdiff_of_subset hVP_sub
        have hrem_gt : 5 * (T \ VP).card < 2 * edgeCountIn G (T \ VP) := by omega
        obtain ⟨u, hu, v, hv, huv, hp⟩ := ih (T \ VP).card (by omega) (T \ VP) rfl hrem_gt
        exact ⟨u, sdiff_subset hu, v, sdiff_subset hv, huv, hp.mono_set sdiff_subset⟩

/-! ## Section 2: Supporting-Triple Existence (Paper §11.4 §1) -/

/-- Helper: close an 8-edge path `p1 .. p2` in `R` (on `F4 ⊆ Rows` and `P ⊆ Labs`) via two distinct
    rows `r1 ≠ r2 ∉ F4` and a label `q ∈ Labs \ P` into a `C_{12}` in `R`! -/
private lemma c12_of_path8_and_q [DecidableEq V] {R : SimpleGraph V}
    {Labs Rows F4 P : Finset V} (hdisj : Disjoint Labs Rows)
    (hF4 : F4 ⊆ Rows) (hP : P ⊆ Labs)
    {r1 r2 q p1 p2 : V} (hr1R : r1 ∈ Rows) (hr2R : r2 ∈ Rows)
    (hr1F : r1 ∉ F4) (hr2F : r2 ∉ F4) (hr12 : r1 ≠ r2)
    (hqL : q ∈ Labs) (hqP : q ∉ P)
    (hp1 : p1 ∈ P) (hp2 : p2 ∈ P)
    (h1p1 : R.Adj r1 p1) (h1q : R.Adj r1 q) (h2q : R.Adj r2 q) (h2p2 : R.Adj r2 p2)
    (hp8 : HasBipPath (fun (x : F4) (y : P) => R.Adj x.1 y.1) 4 ⟨p1, hp1⟩ ⟨p2, hp2⟩) :
    cycleGraph 12 ⊑ R := by
  obtain ⟨xs, ys, hxs, hys, hy0, hy4, hadj⟩ := hp8
  let f : Fin 9 → V := fun i =>
    if h : i.val % 2 = 0 then (ys ⟨i.val / 2, by omega⟩).1
    else (xs ⟨i.val / 2, by omega⟩).1
  let g : Fin 5 → V := fun j =>
    match j.val with | 0 => p1 | 1 => r1 | 2 => q | 3 => r2 | _ => p2
  have hLR : ∀ a ∈ Labs, ∀ b ∈ Rows, a ≠ b := fun a ha b hb h =>
    Finset.disjoint_left.mp hdisj ha (h ▸ hb)
  have hf_inj : Function.Injective f := by
    intro a b hEq; dsimp only [f] at hEq
    split_ifs at hEq with ha hb hb
    · have := congrArg Fin.val (hys (Subtype.ext hEq)); dsimp only at this; exact Fin.ext (by omega)
    · exact (hLR _ (hP (ys _).2) _ (hF4 (xs _).2) hEq).elim
    · exact (hLR _ (hP (ys _).2) _ (hF4 (xs _).2) hEq.symm).elim
    · have := congrArg Fin.val (hxs (Subtype.ext hEq)); dsimp only at this; exact Fin.ext (by omega)
  have hf0 : f ⟨0, by decide⟩ = p1 := by dsimp only [f]; exact congrArg Subtype.val hy0
  have hf8 : f ⟨8, by decide⟩ = p2 := by dsimp only [f]; exact congrArg Subtype.val hy4
  have hp12 : p1 ≠ p2 := fun h => by
    have h04 : ys ⟨0, by decide⟩ = ys ⟨4, by decide⟩ := by rw [hy0, hy4]; exact Subtype.ext h
    have := congrArg Fin.val (hys h04); simp at this
  have hg_inj : Function.Injective g := by
    intro a b hEq
    fin_cases a <;> fin_cases b <;> simp only [g] at hEq
    all_goals first
      | rfl
      | exact (hp12 hEq).elim | exact (hp12 hEq.symm).elim
      | exact (hr12 hEq).elim | exact (hr12 hEq.symm).elim
      | exact (hqP (hEq ▸ hp1)).elim | exact (hqP (hEq.symm ▸ hp1)).elim
      | exact (hqP (hEq ▸ hp2)).elim | exact (hqP (hEq.symm ▸ hp2)).elim
      | exact (hLR _ (hP hp1) _ hr1R hEq).elim | exact (hLR _ (hP hp1) _ hr1R hEq.symm).elim
      | exact (hLR _ (hP hp1) _ hr2R hEq).elim | exact (hLR _ (hP hp1) _ hr2R hEq.symm).elim
      | exact (hLR _ (hP hp2) _ hr1R hEq).elim | exact (hLR _ (hP hp2) _ hr1R hEq.symm).elim
      | exact (hLR _ (hP hp2) _ hr2R hEq).elim | exact (hLR _ (hP hp2) _ hr2R hEq.symm).elim
      | exact (hLR _ hqL _ hr1R hEq).elim | exact (hLR _ hqL _ hr1R hEq.symm).elim
      | exact (hLR _ hqL _ hr2R hEq).elim | exact (hLR _ hqL _ hr2R hEq.symm).elim
  have hf_adj : ∀ i : Fin 8, R.Adj (f ⟨i.val, by omega⟩) (f ⟨i.val + 1, by omega⟩) := by
    intro i; dsimp only [f]
    by_cases he : i.val % 2 = 0
    · rw [dite_eq_left he, dite_eq_right (by omega)]
      have h1 : (⟨i.val / 2, by omega⟩ : Fin 5) = ⟨(⟨i.val / 2, by omega⟩ : Fin 4).val, by omega⟩ := rfl
      have h2 : (⟨(i.val + 1) / 2, by omega⟩ : Fin 4) = ⟨i.val / 2, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [h2]; exact (hadj ⟨i.val / 2, by omega⟩).1.symm
    · rw [dite_eq_right he, dite_eq_left (by omega)]
      have h2 : (⟨(i.val + 1) / 2, by omega⟩ : Fin 5) = ⟨i.val / 2 + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [h2]; exact (hadj ⟨i.val / 2, by omega⟩).2
  have hg_adj : ∀ j : Fin 4, R.Adj (g ⟨j.val, by omega⟩) (g ⟨j.val + 1, by omega⟩) := by
    intro j; fin_cases j
    · exact h1p1.symm
    · exact h1q
    · exact h2q.symm
    · exact h2p2
  have hcyc : HasCycleIn R (Labs ∪ Rows) 12 :=
    HasCycleIn.of_two_paths (a := 8) (b := 4) (by decide) (by decide)
      hf_inj hg_inj
      (fun i => by dsimp only [f]; split_ifs; exact mem_union_left _ (hP (ys _).2); exact mem_union_right _ (hF4 (xs _).2))
      (fun j => by fin_cases j <;> simp [g, hP hp1, hP hp2, hr1R, hr2R, hqL])
      hf0 hf8 rfl rfl hf_adj hg_adj
      (fun i j hj0 hj4 hEq => by
        dsimp only [f] at hEq
        fin_cases j
        · simp at hj0
        · simp only [g] at hEq; split_ifs at hEq
          · exact hLR _ (hP (ys _).2) _ hr1R hEq
          · exact hr1F (hEq ▸ (xs _).2)
        · simp only [g] at hEq; split_ifs at hEq
          · exact hqP (hEq ▸ (ys _).2)
          · exact hLR _ hqL _ (hF4 (xs _).2) hEq.symm
        · simp only [g] at hEq; split_ifs at hEq
          · exact hLR _ (hP (ys _).2) _ hr2R hEq
          · exact hr2F (hEq ▸ (xs _).2)
        · simp at hj4)
  exact hcyc.to_cycleGraph (by decide)

/-- Helper: close an 8-edge path `p1 .. p2` in `R` (on `F4 ⊆ Rows` and `P ⊆ Labs`) via two distinct
    rows `r1 ≠ r2 ∉ F4` and a third row `w ∉ F4 ∪ {r1, r2}` linked to both `r1, r2` in `R`, into `C_{12}`! -/
private lemma c12_of_path8_and_row [DecidableEq V] {R : SimpleGraph V}
    {Labs Rows F4 P : Finset V} (hdisj : Disjoint Labs Rows)
    (hF4 : F4 ⊆ Rows) (hP : P ⊆ Labs)
    {r1 r2 w p1 p2 : V} (hr1R : r1 ∈ Rows) (hr2R : r2 ∈ Rows) (hwR : w ∈ Rows)
    (hr1F : r1 ∉ F4) (hr2F : r2 ∉ F4) (hwF : w ∉ F4)
    (hr12 : r1 ≠ r2) (hr1w : r1 ≠ w) (hr2w : r2 ≠ w)
    (hp1 : p1 ∈ P) (hp2 : p2 ∈ P)
    (h1p1 : R.Adj r1 p1) (h1w : R.Adj r1 w) (h2w : R.Adj r2 w) (h2p2 : R.Adj r2 p2)
    (hp8 : HasBipPath (fun (x : F4) (y : P) => R.Adj x.1 y.1) 4 ⟨p1, hp1⟩ ⟨p2, hp2⟩) :
    cycleGraph 12 ⊑ R := by
  obtain ⟨xs, ys, hxs, hys, hy0, hy4, hadj⟩ := hp8
  let f : Fin 9 → V := fun i =>
    if h : i.val % 2 = 0 then (ys ⟨i.val / 2, by omega⟩).1
    else (xs ⟨i.val / 2, by omega⟩).1
  let g : Fin 5 → V := fun j =>
    match j.val with | 0 => p1 | 1 => r1 | 2 => w | 3 => r2 | _ => p2
  have hLR : ∀ a ∈ Labs, ∀ b ∈ Rows, a ≠ b := fun a ha b hb h =>
    Finset.disjoint_left.mp hdisj ha (h ▸ hb)
  have hf_inj : Function.Injective f := by
    intro a b hEq; dsimp only [f] at hEq
    split_ifs at hEq with ha hb hb
    · have := congrArg Fin.val (hys (Subtype.ext hEq)); dsimp only at this; exact Fin.ext (by omega)
    · exact (hLR _ (hP (ys _).2) _ (hF4 (xs _).2) hEq).elim
    · exact (hLR _ (hP (ys _).2) _ (hF4 (xs _).2) hEq.symm).elim
    · have := congrArg Fin.val (hxs (Subtype.ext hEq)); dsimp only at this; exact Fin.ext (by omega)
  have hf0 : f ⟨0, by decide⟩ = p1 := by dsimp only [f]; exact congrArg Subtype.val hy0
  have hf8 : f ⟨8, by decide⟩ = p2 := by dsimp only [f]; exact congrArg Subtype.val hy4
  have hp12 : p1 ≠ p2 := fun h => by
    have h04 : ys ⟨0, by decide⟩ = ys ⟨4, by decide⟩ := by rw [hy0, hy4]; exact Subtype.ext h
    have := congrArg Fin.val (hys h04); simp at this
  have hg_inj : Function.Injective g := by
    intro a b hEq
    fin_cases a <;> fin_cases b <;> simp only [g] at hEq
    all_goals first
      | rfl
      | exact (hp12 hEq).elim | exact (hp12 hEq.symm).elim
      | exact (hr12 hEq).elim | exact (hr12 hEq.symm).elim
      | exact (hr1w hEq).elim | exact (hr1w hEq.symm).elim
      | exact (hr2w hEq).elim | exact (hr2w hEq.symm).elim
      | exact (hLR _ (hP hp1) _ hr1R hEq).elim | exact (hLR _ (hP hp1) _ hr1R hEq.symm).elim
      | exact (hLR _ (hP hp1) _ hr2R hEq).elim | exact (hLR _ (hP hp1) _ hr2R hEq.symm).elim
      | exact (hLR _ (hP hp1) _ hwR hEq).elim | exact (hLR _ (hP hp1) _ hwR hEq.symm).elim
      | exact (hLR _ (hP hp2) _ hr1R hEq).elim | exact (hLR _ (hP hp2) _ hr1R hEq.symm).elim
      | exact (hLR _ (hP hp2) _ hr2R hEq).elim | exact (hLR _ (hP hp2) _ hr2R hEq.symm).elim
      | exact (hLR _ (hP hp2) _ hwR hEq).elim | exact (hLR _ (hP hp2) _ hwR hEq.symm).elim
  have hf_adj : ∀ i : Fin 8, R.Adj (f ⟨i.val, by omega⟩) (f ⟨i.val + 1, by omega⟩) := by
    intro i; dsimp only [f]
    by_cases he : i.val % 2 = 0
    · rw [dite_eq_left he, dite_eq_right (by omega)]
      have h2 : (⟨(i.val + 1) / 2, by omega⟩ : Fin 4) = ⟨i.val / 2, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [h2]; exact (hadj ⟨i.val / 2, by omega⟩).1.symm
    · rw [dite_eq_right he, dite_eq_left (by omega)]
      have h2 : (⟨(i.val + 1) / 2, by omega⟩ : Fin 5) = ⟨i.val / 2 + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [h2]; exact (hadj ⟨i.val / 2, by omega⟩).2
  have hg_adj : ∀ j : Fin 4, R.Adj (g ⟨j.val, by omega⟩) (g ⟨j.val + 1, by omega⟩) := by
    intro j; fin_cases j
    · exact h1p1.symm
    · exact h1w
    · exact h2w.symm
    · exact h2p2
  have hcyc : HasCycleIn R (Labs ∪ Rows) 12 :=
    HasCycleIn.of_two_paths (a := 8) (b := 4) (by decide) (by decide)
      hf_inj hg_inj
      (fun i => by dsimp only [f]; split_ifs; exact mem_union_left _ (hP (ys _).2); exact mem_union_right _ (hF4 (xs _).2))
      (fun j => by fin_cases j <;> simp [g, hP hp1, hP hp2, hr1R, hr2R, hwR])
      hf0 hf8 rfl rfl hf_adj hg_adj
      (fun i j hj0 hj4 hEq => by
        dsimp only [f] at hEq
        fin_cases j
        · simp at hj0
        · simp only [g] at hEq; split_ifs at hEq
          · exact hLR _ (hP (ys _).2) _ hr1R hEq
          · exact hr1F (hEq ▸ (xs _).2)
        · simp only [g] at hEq; split_ifs at hEq
          · exact hLR _ (hP (ys _).2) _ hwR hEq
          · exact hwF (hEq ▸ (xs _).2)
        · simp only [g] at hEq; split_ifs at hEq
          · exact hLR _ (hP (ys _).2) _ hr2R hEq
          · exact hr2F (hEq ▸ (xs _).2)
        · simp at hj4)
  exact hcyc.to_cycleGraph (by decide)

/-- Excluding 4 mutually adjacent tie types concentrated on a red 5-set `P ⊆ Labs` (Paper §11.4 §1,
    lines 3824-3838): yields `HasSupportingTriple Rows Labs R.Adj` or a monochromatic `C_{12}`! -/
private lemma four_adj_five_set_yields_support [DecidableEq V]
    {R B : SimpleGraph V} (hRB : Disjoint R B)
    {Labs Rows C A4 P : Finset V}
    (hLabs : Labs.card = 8) (hRows : Rows.card = 15) (hdisj : Disjoint Labs Rows)
    (hCRows : C ⊆ Rows) (hC : C.card = 10)
    (hcross : ∀ a ∈ Labs, ∀ r ∈ Rows, R.Adj a r ∨ B.Adj a r)
    (hHoles : (holePairs R B C).card ≤ 4)
    (hstrB : (Rows.filter fun r => 5 ≤ (Labs.filter (B.Adj r)).card).card ≤ 4)
    (hA4Rows : A4 ⊆ Rows) (hA4c : A4.card = 4)
    (hA4tie : ∀ x ∈ A4, (Labs.filter (R.Adj x)).card = 4)
    (hA4adj : ∀ x ∈ A4, ∀ y ∈ A4, x ≠ y → (Labs.filter fun z => R.Adj x z ∧ R.Adj y z).card = 3)
    (hPLabs : P ⊆ Labs) (hPc : P.card = 5)
    (hA4inP : ∀ x ∈ A4, Labs.filter (R.Adj x) ⊆ P)
    (hPdeg : ∀ y ∈ P, 3 ≤ (A4.filter fun x => R.Adj x y).card)
    (hnoR : ¬ (cycleGraph 12 ⊑ R)) (hnoB : ¬ (cycleGraph 12 ⊑ B)) :
    HasSupportingTriple Rows Labs R.Adj := by
  by_contra hnoSupp
  let Q := Labs \ P
  have hQc : Q.card = 3 := by rw [card_sdiff_of_subset hPLabs, hLabs, hPc]
  -- 8-edge red path between any distinct labels of `P` via `A4`!
  have hpath8_A4 : ∀ {y0 y1 : V} (hy0 : y0 ∈ P) (hy1 : y1 ∈ P), y0 ≠ y1 →
      HasBipPath (fun (x : A4) (y : P) => R.Adj x.1 y.1) 4 ⟨y0, hy0⟩ ⟨y1, hy1⟩ := by
    intro y0 y1 hy0 hy1 hne
    refine bipPath_of_deg_ge_m_and_2 (m := 4) (by decide) hA4c hPc ?_ ?_ hy0 hy1 hne
    · intro x hx
      have hEq : P.filter (R.Adj x) = Labs.filter (R.Adj x) := by
        ext y; simp only [mem_filter]
        exact ⟨fun ⟨hyP, h⟩ => ⟨hPLabs hyP, h⟩, fun h => ⟨hA4inP x hx (mem_filter.mpr h), h.2⟩⟩
      rw [hEq, hA4tie x hx]
    · intro y hy; have := hPdeg y hy; omega
  -- `W`: the `≥ 7` rows in `Rows \ A4` with red degree `≥ 4`.
  let W := (Rows \ A4).filter fun r => 4 ≤ (Labs.filter (R.Adj r)).card
  have hW_card : 7 ≤ W.card := by
    have hge11 : 11 ≤ (Rows.filter fun r => 4 ≤ (Labs.filter (R.Adj r)).card).card := by
      have htot := card_filter_add_neg Rows (fun r => 4 ≤ (Labs.filter (R.Adj r)).card)
      have hEqB : Rows.filter (fun r => ¬ 4 ≤ (Labs.filter (R.Adj r)).card) =
          Rows.filter (fun r => 5 ≤ (Labs.filter (B.Adj r)).card) := by
        ext r; simp only [mem_filter]
        refine ⟨fun ⟨hr, h⟩ => ⟨hr, by have := rb_deg_sum_eq_8 hRB hLabs hcross hr; omega⟩,
          fun ⟨hr, h⟩ => ⟨hr, by have := rb_deg_sum_eq_8 hRB hLabs hcross hr; omega⟩⟩
      rw [hEqB, hRows] at htot; omega
    have hsub : (Rows.filter fun r => 4 ≤ (Labs.filter (R.Adj r)).card) \ A4 ⊆ W := fun r hr => by
      obtain ⟨hrf, hrA⟩ := mem_sdiff.mp hr
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_filter.mp hrf).1, hrA⟩, (mem_filter.mp hrf).2⟩
    have h1 := card_sdiff_add_card_inter (Rows.filter fun r => 4 ≤ (Labs.filter (R.Adj r)).card) A4
    have h2 : ((Rows.filter fun r => 4 ≤ (Labs.filter (R.Adj r)).card) ∩ A4).card ≤ 4 :=
      (card_le_card inter_subset_right).trans (by omega)
    have h3 := card_le_card hsub; omega
  -- Two distinct `r1, r2 ∈ W` sharing a red `q ∈ Q` cannot have distinct red reps in `P`!
  have hno_share_Q : ∀ r1 ∈ W, ∀ r2 ∈ W, r1 ≠ r2 → ∀ q ∈ Q, R.Adj r1 q → R.Adj r2 q →
      ∀ p1 ∈ P, ∀ p2 ∈ P, p1 ≠ p2 → R.Adj r1 p1 → R.Adj r2 p2 → False := by
    intro r1 hr1 r2 hr2 h12 q hq h1q h2q p1 hp1 p2 hp2 hp12 h1p1 h2p2
    have hr1s := mem_sdiff.mp (mem_filter.mp hr1).1
    have hr2s := mem_sdiff.mp (mem_filter.mp hr2).1
    exact hnoR (c12_of_path8_and_q hdisj hA4Rows hPLabs hr1s.1 hr2s.1 hr1s.2 hr2s.2 h12
      (mem_sdiff.mp hq).1 (mem_sdiff.mp hq).2 hp1 hp2 h1p1 h1q h2q h2p2 (hpath8_A4 hp1 hp2 hp12))
  -- At least 4 rows of `W` have ZERO red contacts in `Q` (hence `≥ 4` red contacts in `P`)!
  let W_P := W.filter fun r => (Q.filter (R.Adj r)).card = 0
  have hWP_card : 4 ≤ W_P.card := by
    let W_Q := W.filter fun r => 0 < (Q.filter (R.Adj r)).card
    have htot : W_P.card + W_Q.card = W.card := by
      have h := card_filter_add_neg W (fun r => (Q.filter (R.Adj r)).card = 0)
      have hEq : W.filter (fun r => ¬ (Q.filter (R.Adj r)).card = 0) = W_Q := by
        ext r; simp only [W_Q, mem_filter]
        exact ⟨fun ⟨hw, h0⟩ => ⟨hw, by omega⟩, fun ⟨hw, h0⟩ => ⟨hw, by omega⟩⟩
      rw [hEq] at h; exact h
    have hWQ_le3 : W_Q.card ≤ 3 := by
      -- Every `r ∈ W` has `≥ 1` red contact in `P` (since `|Q| = 3` and `deg_R(r) ≥ 4`).
      have hPpos : ∀ r ∈ W, 1 ≤ (P.filter (R.Adj r)).card := by
        intro r hr
        have h4 := (mem_filter.mp hr).2
        have hpart : Labs.filter (R.Adj r) = P.filter (R.Adj r) ∪ Q.filter (R.Adj r) := by
          ext y; simp only [Q, mem_filter, mem_union, mem_sdiff]
          exact ⟨fun ⟨hy, h⟩ => by by_cases hp : y ∈ P <;> [exact Or.inl ⟨hp, h⟩; exact Or.inr ⟨⟨hy, hp⟩, h⟩],
            by rintro (⟨hp, h⟩ | ⟨⟨hy, _⟩, h⟩) <;> exact ⟨by first | exact hPLabs hp | exact hy, h⟩⟩
        have hleQ : (Q.filter (R.Adj r)).card ≤ 3 := (card_le_card (filter_subset _ _)).trans (by omega)
        have hu := card_union_le (P.filter (R.Adj r)) (Q.filter (R.Adj r))
        rw [← hpart] at hu; omega
      by_cases hone : ∃ r0 ∈ W_Q, (P.filter (R.Adj r0)).card = 1
      · obtain ⟨r0, hr0Q, hr0P1⟩ := hone
        obtain ⟨p0, hp0_eq⟩ := card_eq_one.mp hr0P1
        have hr0W := (mem_filter.mp hr0Q).1
        have hp0f : p0 ∈ P.filter (R.Adj r0) := hp0_eq ▸ mem_singleton_self p0
        have hp0P := (mem_filter.mp hp0f).1; have hr0p0 := (mem_filter.mp hp0f).2
        -- `r0` sees ALL 3 of `Q` in red!
        have hr0_allQ : ∀ q ∈ Q, R.Adj r0 q := by
          have h4 := (mem_filter.mp hr0W).2
          have hpart : Labs.filter (R.Adj r0) = P.filter (R.Adj r0) ∪ Q.filter (R.Adj r0) := by
            ext y; simp only [Q, mem_filter, mem_union, mem_sdiff]
            exact ⟨fun ⟨hy, h⟩ => by by_cases hp : y ∈ P <;> [exact Or.inl ⟨hp, h⟩; exact Or.inr ⟨⟨hy, hp⟩, h⟩],
              by rintro (⟨hp, h⟩ | ⟨⟨hy, _⟩, h⟩) <;> exact ⟨by first | exact hPLabs hp | exact hy, h⟩⟩
          have h3 : (Q.filter (R.Adj r0)).card = 3 := by
            have hu := card_union_le (P.filter (R.Adj r0)) (Q.filter (R.Adj r0))
            have hle := (card_le_card (filter_subset (R.Adj r0) Q)).trans (by omega : Q.card ≤ 3)
            rw [← hpart] at hu; omega
          have hEq := Finset.eq_of_subset_of_card_le (filter_subset (R.Adj r0) Q) (by omega)
          intro q hq; exact (mem_filter.mp (hEq.symm ▸ hq)).2
        -- Every `r ∈ W_Q` has `Labs.filter (R.Adj r) = insert p0 Q`!
        have hall_same : ∀ r ∈ W_Q, Labs.filter (R.Adj r) = insert p0 Q := by
          intro r hrQ
          have hrW := (mem_filter.mp hrQ).1
          have hP_sub : P.filter (R.Adj r) ⊆ {p0} := by
            intro p hp
            rw [mem_singleton]; by_contra hne
            obtain ⟨q, hqf⟩ := Finset.card_pos.mp (mem_filter.mp hrQ).2
            by_cases hrr0 : r = r0
            · subst hrr0; rw [hp0_eq, mem_singleton] at hp; exact hne hp
            · exact hno_share_Q r hrW r0 hr0W hrr0 q (mem_filter.mp hqf).1 (mem_filter.mp hqf).2
                (hr0_allQ q (mem_filter.mp hqf).1) p (mem_filter.mp hp).1 p0 hp0P hne (mem_filter.mp hp).2 hr0p0
          have hsub : Labs.filter (R.Adj r) ⊆ insert p0 Q := by
            intro y hy; obtain ⟨hyL, hRy⟩ := mem_filter.mp hy
            by_cases hyP : y ∈ P
            · exact mem_insert.mpr (Or.inl (mem_singleton.mp (hP_sub (mem_filter.mpr ⟨hyP, hRy⟩))))
            · exact mem_insert_of_mem (mem_sdiff.mpr ⟨hyL, hyP⟩)
          have h4 := (mem_filter.mp hrW).2
          have hc4 : (insert p0 Q).card = 4 := by
            rw [card_insert_of_notMem (fun hm => (mem_sdiff.mp hm).2 hp0P), hQc]
          exact Finset.eq_of_subset_of_card_le hsub (by omega)
        -- If `W_Q.card ≥ 3`, 3 identical rows give `HasSupportingTriple`, contradicting `hnoSupp`!
        by_contra hgt3
        obtain ⟨S3, hS3sub, hS3c⟩ := exists_subset_card_eq (by omega : 3 ≤ W_Q.card)
        apply hnoSupp
        set T := insert p0 Q
        have hTL : T ⊆ Labs := insert_subset (hPLabs hp0P) sdiff_subset
        have hT4 : T.card = 4 := by rw [card_insert_of_notMem (fun hm => (mem_sdiff.mp hm).2 hp0P), hQc]
        have hS3Rows : S3 ⊆ Rows := fun r hr => (mem_sdiff.mp (mem_filter.mp (mem_filter.mp (hS3sub hr)).1).1).1
        refine ⟨T, hTL, hT4, S3, hS3Rows, hS3c, ?_, ?_, ?_⟩
        · intro x hx
          have hFx := hall_same x (hS3sub hx)
          have h1 : T.filter (fun y => ¬ R.Adj x y) = ∅ := by
            ext y; simp only [mem_filter, notMem_empty, iff_false, not_and, not_not]
            intro hy; rw [← hFx] at hy; exact (mem_filter.mp hy).2
          have h2 : (Labs \ T).filter (R.Adj x) = ∅ := by
            ext y; simp only [mem_filter, mem_sdiff, notMem_empty, iff_false, not_and]
            intro ⟨hyL, hyn⟩ hR; exact hyn (hFx ▸ mem_filter.mpr ⟨hyL, hR⟩)
          rw [h1, h2, card_empty]; omega
        · intro y hy
          have h1 : S3.filter (fun x => ¬ R.Adj x y) = ∅ := by
            ext x; simp only [mem_filter, notMem_empty, iff_false, not_and, not_not]
            intro hx; have hFx := hall_same x (hS3sub hx); rw [← hFx] at hy; exact (mem_filter.mp hy).2
          rw [h1, card_empty]; omega
        · intro y hy
          have h1 : S3.filter (fun x => R.Adj x y) = ∅ := by
            ext x; simp only [mem_filter, notMem_empty, iff_false, not_and]
            intro hx hR; have hFx := hall_same x (hS3sub hx)
            exact (mem_sdiff.mp hy).2 (hFx ▸ mem_filter.mpr ⟨(mem_sdiff.mp hy).1, hR⟩)
          rw [h1, card_empty]; omega
      · -- Every `r ∈ W_Q` has `≥ 2` red contacts in `P`, so no two share a red contact in `Q`!
        push Not at hone
        have hge2 : ∀ r ∈ W_Q, 2 ≤ (P.filter (R.Adj r)).card := fun r hr => by
          have h1 := hPpos r (mem_filter.mp hr).1
          have hne1 := hone r hr; omega
        have hpick : ∀ r ∈ W_Q, ∃ q ∈ Q, R.Adj r q := fun r hr => by
          obtain ⟨q, hqf⟩ := Finset.card_pos.mp (mem_filter.mp hr).2
          exact ⟨q, (mem_filter.mp hqf).1, (mem_filter.mp hqf).2⟩
        have hinj : ∀ r1 ∈ W_Q, ∀ r2 ∈ W_Q, ∀ q ∈ Q, R.Adj r1 q → R.Adj r2 q → r1 = r2 := by
          intro r1 hr1 r2 hr2 q hq h1q h2q
          by_contra h12
          obtain ⟨p1, hp1f⟩ := Finset.card_pos.mp (by have := hge2 r1 hr1; omega : 0 < (P.filter (R.Adj r1)).card)
          have hp1P := (mem_filter.mp hp1f).1; have h1p1 := (mem_filter.mp hp1f).2
          have h2pos : 0 < ((P.filter (R.Adj r2)).erase p1).card := by
            have := Finset.pred_card_le_card_erase (s := P.filter (R.Adj r2)) (a := p1)
            have := hge2 r2 hr2; omega
          obtain ⟨p2, hp2e⟩ := Finset.card_pos.mp h2pos
          exact hno_share_Q r1 (mem_filter.mp hr1).1 r2 (mem_filter.mp hr2).1 h12 q hq h1q h2q
            p1 hp1P p2 (mem_filter.mp (mem_erase.mp hp2e).2).1 (mem_erase.mp hp2e).1.symm
            h1p1 (mem_filter.mp (mem_erase.mp hp2e).2).2
        obtain ⟨q0, hq0⟩ := Finset.card_pos.mp (by omega : 0 < Q.card)
        calc W_Q.card ≤ Q.card := card_le_of_inj
              (fun r => if h : r ∈ W_Q then (hpick r h).choose else q0)
              (fun r hr => by simp only [hr, ↓reduceDIte]; exact (hpick r hr).choose_spec.1)
              (fun r1 hr1 r2 hr2 hEq => by
                simp only [hr1, hr2, ↓reduceDIte] at hEq
                exact hinj r1 hr1 r2 hr2 _ (hpick r1 hr1).choose_spec.1 (hpick r1 hr1).choose_spec.2
                  (hEq ▸ (hpick r2 hr2).choose_spec.2))
          _ = 3 := hQc
    omega
  -- `Conc := A4 ∪ W_P` has size `≥ 8`, every row sees `≥ 4` of `P` in red, and each `y ∈ P` is missed `≤ 1` time!
  let Conc := A4 ∪ W_P
  have hConc_disj : Disjoint A4 W_P := Finset.disjoint_left.mpr fun r hrA hrW =>
    (mem_sdiff.mp (mem_filter.mp (mem_filter.mp hrW).1).1).2 hrA
  have hConc_sub : Conc ⊆ Rows := union_subset hA4Rows fun r hr =>
    (mem_sdiff.mp (mem_filter.mp (mem_filter.mp hr).1).1).1
  have hConc_c : 8 ≤ Conc.card := by rw [card_union_of_disjoint hConc_disj, hA4c]; omega
  have hConc_P4 : ∀ r ∈ Conc, 4 ≤ (P.filter (R.Adj r)).card := by
    intro r hr; rcases mem_union.mp hr with hrA | hrW
    · have hEq : P.filter (R.Adj r) = Labs.filter (R.Adj r) := by
        ext y; simp only [mem_filter]
        exact ⟨fun ⟨hyP, h⟩ => ⟨hPLabs hyP, h⟩, fun h => ⟨hA4inP r hrA (mem_filter.mpr h), h.2⟩⟩
      rw [hEq, hA4tie r hrA]
    · have h4 := (mem_filter.mp (mem_filter.mp hrW).1).2
      have h0 := (mem_filter.mp hrW).2
      have hpart : Labs.filter (R.Adj r) = P.filter (R.Adj r) ∪ Q.filter (R.Adj r) := by
        ext y; simp only [Q, mem_filter, mem_union, mem_sdiff]
        exact ⟨fun ⟨hy, h⟩ => by by_cases hp : y ∈ P <;> [exact Or.inl ⟨hp, h⟩; exact Or.inr ⟨⟨hy, hp⟩, h⟩],
          by rintro (⟨hp, h⟩ | ⟨⟨hy, _⟩, h⟩) <;> exact ⟨by first | exact hPLabs hp | exact hy, h⟩⟩
      have hQempty := card_eq_zero.mp h0
      rw [hQempty, union_empty] at hpart; rw [← hpart]; exact h4
  have hConc_noQ : ∀ r ∈ Conc, ∀ q ∈ Q, ¬ R.Adj r q := by
    intro r hr q hq hR
    rcases mem_union.mp hr with hrA | hrW
    · exact (mem_sdiff.mp hq).2 (hA4inP r hrA (mem_filter.mpr ⟨(mem_sdiff.mp hq).1, hR⟩))
    · have h0 := (mem_filter.mp hrW).2
      have hm : q ∈ Q.filter (R.Adj r) := mem_filter.mpr ⟨hq, hR⟩
      rw [card_eq_zero.mp h0] at hm; exact notMem_empty _ hm
  -- Every label `y ∈ P` is missed by AT MOST ONE row of `Conc` (else two identical 4-sets + an adjacent row in `A4` give `HasSupportingTriple`)!
  have hConc_miss1 : ∀ y ∈ P, (Conc.filter fun r => ¬ R.Adj r y).card ≤ 1 := by
    intro y hyP; by_contra hgt1
    obtain ⟨r1, hr1f, r2, hr2f, hr12⟩ := exists_two_of_card_ge2 (by omega : 2 ≤ (Conc.filter fun r => ¬ R.Adj r y).card)
    have hr1C := (mem_filter.mp hr1f).1; have hn1 := (mem_filter.mp hr1f).2
    have hr2C := (mem_filter.mp hr2f).1; have hn2 := (mem_filter.mp hr2f).2
    let τ := P.erase y
    have hτL : τ ⊆ Labs := (erase_subset _ _).trans hPLabs
    have hτ4 : τ.card = 4 := by rw [card_erase_of_mem hyP, hPc]
    have hEq_r : ∀ r ∈ Conc, ¬ R.Adj r y → Labs.filter (R.Adj r) = τ := by
      intro r hrC hnr
      have hsub : P.filter (R.Adj r) ⊆ τ := fun z hz =>
        mem_erase.mpr ⟨fun h => hnr (h ▸ (mem_filter.mp hz).2), (mem_filter.mp hz).1⟩
      have hEqP : P.filter (R.Adj r) = τ := Finset.eq_of_subset_of_card_le hsub (by have := hConc_P4 r hrC; omega)
      ext z; simp only [mem_filter]
      constructor
      · rintro ⟨hzL, hRz⟩
        by_cases hzP : z ∈ P
        · rw [← hEqP]; exact mem_filter.mpr ⟨hzP, hRz⟩
        · exact (hConc_noQ r hrC z (mem_sdiff.mpr ⟨hzL, hzP⟩) hRz).elim
      · intro hz; rw [← hEqP] at hz; exact ⟨hPLabs (mem_filter.mp hz).1, (mem_filter.mp hz).2⟩
    have hF1 := hEq_r r1 hr1C hn1
    have hF2 := hEq_r r2 hr2C hn2
    -- Pick `a ∈ A4` with `Labs.filter (R.Adj a) ≠ τ` (exists since `|A4| = 4` and all 4 are pairwise distinct!).
    have ha_ex : ∃ a ∈ A4, Labs.filter (R.Adj a) ≠ τ := by
      by_contra hall; push Not at hall
      obtain ⟨a1, ha1, a2, ha2, ha12⟩ := exists_two_of_card_ge2 (by omega : 2 ≤ A4.card)
      have h3 := hA4adj a1 ha1 a2 ha2 ha12
      have hEq : (Labs.filter fun z => R.Adj a1 z ∧ R.Adj a2 z) = τ := by
        ext z; simp only [mem_filter]
        constructor
        · rintro ⟨hz, h1, _⟩; rw [← hall a1 ha1]; exact mem_filter.mpr ⟨hz, h1⟩
        · intro hz
          have h1 := mem_filter.mp (hall a1 ha1 ▸ hz)
          have h2 := mem_filter.mp (hall a2 ha2 ▸ hz)
          exact ⟨h1.1, h1.2, h2.2⟩
      rw [hEq, hτ4] at h3; omega
    obtain ⟨a, haA4, haNe⟩ := ha_ex
    have har1 : a ≠ r1 := fun h => haNe (h ▸ hF1)
    have har2 : a ≠ r2 := fun h => haNe (h ▸ hF2)
    -- `a` sees `y` (otherwise `F a = τ`!) and misses 1 label of `τ` and 0 of `Q`!
    have ha_y : R.Adj a y := by
      by_contra hnay; exact haNe (hEq_r a (mem_union_left _ haA4) hnay)
    have ha_miss_τ : (τ.filter fun z => ¬ R.Adj a z).card = 1 := by
      have h1 := card_filter_add_neg τ (R.Adj a)
      have h2 : (τ.filter (R.Adj a)).card = 3 := by
        have hEq : Labs.filter (R.Adj a) = insert y (τ.filter (R.Adj a)) := by
          ext z; simp only [mem_filter, mem_insert, τ, mem_erase]
          constructor
          · rintro ⟨hzL, hRz⟩
            by_cases hzy : z = y
            · exact Or.inl hzy
            · exact Or.inr ⟨⟨hzy, hA4inP a haA4 (mem_filter.mpr ⟨hzL, hRz⟩)⟩, hRz⟩
          · rintro (rfl | ⟨⟨_, hzP⟩, hRz⟩)
            · exact ⟨hPLabs hyP, ha_y⟩
            · exact ⟨hPLabs hzP, hRz⟩
        have hy_not : y ∉ τ.filter (R.Adj a) := fun h => (mem_erase.mp (mem_filter.mp h).1).1 rfl
        have h4 := hA4tie a haA4; rw [hEq, card_insert_of_notMem hy_not] at h4; omega
      omega
    have ha_hit_out : ((Labs \ τ).filter (R.Adj a)).card = 1 := by
      have hEq : (Labs \ τ).filter (R.Adj a) = {y} := by
        ext z; simp only [mem_filter, mem_sdiff, mem_singleton, τ, mem_erase]
        constructor
        · rintro ⟨⟨hzL, hnot⟩, hRz⟩
          have hzP := hA4inP a haA4 (mem_filter.mpr ⟨hzL, hRz⟩)
          by_contra hzy; exact hnot ⟨hzy, hzP⟩
        · rintro rfl; exact ⟨⟨hPLabs hyP, fun h => h.1 rfl⟩, ha_y⟩
      rw [hEq, card_singleton]
    apply hnoSupp
    refine ⟨τ, hτL, hτ4, {r1, r2, a}, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx; simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact hConc_sub hr1C
      · exact hConc_sub hr2C
      · exact hA4Rows haA4
    · rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton] <;> simp [hr12, har1.symm, har2.symm]
    · intro x hx; simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · have h1 : τ.filter (fun z => ¬ R.Adj x z) = ∅ := by
          ext z; simp only [mem_filter, notMem_empty, iff_false, not_and, not_not]
          intro hz; exact (mem_filter.mp (hF1 ▸ hz)).2
        have h2 : (Labs \ τ).filter (R.Adj x) = ∅ := by
          ext z; simp only [mem_filter, mem_sdiff, notMem_empty, iff_false, not_and]
          intro ⟨hzL, hzn⟩ hR; exact hzn (hF1 ▸ mem_filter.mpr ⟨hzL, hR⟩)
        rw [h1, h2, card_empty]; omega
      · have h1 : τ.filter (fun z => ¬ R.Adj x z) = ∅ := by
          ext z; simp only [mem_filter, notMem_empty, iff_false, not_and, not_not]
          intro hz; exact (mem_filter.mp (hF2 ▸ hz)).2
        have h2 : (Labs \ τ).filter (R.Adj x) = ∅ := by
          ext z; simp only [mem_filter, mem_sdiff, notMem_empty, iff_false, not_and]
          intro ⟨hzL, hzn⟩ hR; exact hzn (hF2 ▸ mem_filter.mpr ⟨hzL, hR⟩)
        rw [h1, h2, card_empty]; omega
      · omega
    · intro z hz
      have hsub : ({r1, r2, a} : Finset V).filter (fun x => ¬ R.Adj x z) ⊆ {a} := by
        intro x hx; obtain ⟨hx3, hnr⟩ := mem_filter.mp hx
        simp only [mem_insert, mem_singleton] at hx3 ⊢
        rcases hx3 with rfl | rfl | rfl
        · exact (hnr (mem_filter.mp (hF1 ▸ hz)).2).elim
        · exact (hnr (mem_filter.mp (hF2 ▸ hz)).2).elim
        · rfl
      exact (card_le_card hsub).trans (by simp)
    · intro z hz
      have hsub : ({r1, r2, a} : Finset V).filter (fun x => R.Adj x z) ⊆ {a} := by
        intro x hx; obtain ⟨hx3, hR⟩ := mem_filter.mp hx
        simp only [mem_insert, mem_singleton] at hx3 ⊢
        rcases hx3 with rfl | rfl | rfl
        · exact ((mem_sdiff.mp hz).2 (hF1 ▸ mem_filter.mpr ⟨(mem_sdiff.mp hz).1, hR⟩)).elim
        · exact ((mem_sdiff.mp hz).2 (hF2 ▸ mem_filter.mpr ⟨(mem_sdiff.mp hz).1, hR⟩)).elim
        · rfl
      exact (card_le_card hsub).trans (by simp)
  -- Define `H` and `E`: every pair in `H` has a red 10-path through `P` avoiding any specified 3rd row!
  let H := Rows.filter fun r => 2 ≤ (P.filter (R.Adj r)).card
  let E := Rows \ H
  have hConc_H : Conc ⊆ H := fun r hr => mem_filter.mpr ⟨hConc_sub hr, by have := hConc_P4 r hr; omega⟩
  have hH_c : 8 ≤ H.card := hConc_c.trans (card_le_card hConc_H)
  have hQ_red_le1 : ∀ q ∈ Q, (H.filter fun r => R.Adj r q).card ≤ 1 := by
    intro q hq; by_contra hgt1
    obtain ⟨r1, hr1f, r2, hr2f, hr12⟩ := exists_two_of_card_ge2 (by omega : 2 ≤ (H.filter fun r => R.Adj r q).card)
    have hr1H := (mem_filter.mp hr1f).1; have h1q := (mem_filter.mp hr1f).2
    have hr2H := (mem_filter.mp hr2f).1; have h2q := (mem_filter.mp hr2f).2
    obtain ⟨p1, hp1f⟩ := Finset.card_pos.mp (by have := (mem_filter.mp hr1H).2; omega : 0 < (P.filter (R.Adj r1)).card)
    have hp1P := (mem_filter.mp hp1f).1; have h1p1 := (mem_filter.mp hp1f).2
    have h2pos : 0 < ((P.filter (R.Adj r2)).erase p1).card := by
      have := Finset.pred_card_le_card_erase (s := P.filter (R.Adj r2)) (a := p1)
      have := (mem_filter.mp hr2H).2; omega
    obtain ⟨p2, hp2e⟩ := Finset.card_pos.mp h2pos
    have hp21 := (mem_erase.mp hp2e).1
    have hp2P := (mem_filter.mp (mem_erase.mp hp2e).2).1
    have h2p2 := (mem_filter.mp (mem_erase.mp hp2e).2).2
    have hrem : 4 ≤ ((Conc.erase r1).erase r2).card := by
      have h1 := Finset.pred_card_le_card_erase (s := Conc) (a := r1)
      have h2 := Finset.pred_card_le_card_erase (s := Conc.erase r1) (a := r2)
      omega
    obtain ⟨F4, hF4sub, hF4c⟩ := exists_subset_card_eq hrem
    have hF4Conc : F4 ⊆ Conc := hF4sub.trans ((erase_subset _ _).trans (erase_subset _ _))
    have hp8 : HasBipPath (fun (x : F4) (y : P) => R.Adj x.1 y.1) 4 ⟨p1, hp1P⟩ ⟨p2, hp2P⟩ :=
      bipPath_of_deg_ge_m_and_2 (m := 4) (by decide) hF4c hPc
        (fun x hx => hConc_P4 x (hF4Conc hx))
        (fun y hy => by
          have hm := (card_le_card (filter_subset_filter _ hF4Conc)).trans (hConc_miss1 y hy)
          have hs := card_filter_add_neg F4 (fun x => R.Adj x y); omega)
        hp1P hp2P hp21.symm
    exact hnoR (c12_of_path8_and_q hdisj (hF4Conc.trans hConc_sub) hPLabs
      (mem_filter.mp hr1H).1 (mem_filter.mp hr2H).1
      (fun hm => (mem_erase.mp (erase_subset _ _ (hF4sub hm))).1 rfl)
      (fun hm => (mem_erase.mp (hF4sub hm)).1 rfl) hr12
      (mem_sdiff.mp hq).1 (mem_sdiff.mp hq).2 hp1P hp2P h1p1 h1q h2q h2p2 hp8)
  have hRow_red_le1 : ∀ w ∈ Rows, (H.filter fun r => R.Adj w r).card ≤ 1 := by
    intro w hwR; by_contra hgt1
    obtain ⟨r1, hr1f, r2, hr2f, hr12⟩ := exists_two_of_card_ge2 (by omega : 2 ≤ (H.filter fun r => R.Adj w r).card)
    have hr1H := (mem_filter.mp hr1f).1; have hw1 := (mem_filter.mp hr1f).2
    have hr2H := (mem_filter.mp hr2f).1; have hw2 := (mem_filter.mp hr2f).2
    obtain ⟨p1, hp1f⟩ := Finset.card_pos.mp (by have := (mem_filter.mp hr1H).2; omega : 0 < (P.filter (R.Adj r1)).card)
    have hp1P := (mem_filter.mp hp1f).1; have h1p1 := (mem_filter.mp hp1f).2
    have h2pos : 0 < ((P.filter (R.Adj r2)).erase p1).card := by
      have := Finset.pred_card_le_card_erase (s := P.filter (R.Adj r2)) (a := p1)
      have := (mem_filter.mp hr2H).2; omega
    obtain ⟨p2, hp2e⟩ := Finset.card_pos.mp h2pos
    have hp21 := (mem_erase.mp hp2e).1
    have hp2P := (mem_filter.mp (mem_erase.mp hp2e).2).1
    have h2p2 := (mem_filter.mp (mem_erase.mp hp2e).2).2
    have hrem : 4 ≤ (((Conc.erase r1).erase r2).erase w).card := by
      have h1 := Finset.pred_card_le_card_erase (s := Conc) (a := r1)
      have h2 := Finset.pred_card_le_card_erase (s := Conc.erase r1) (a := r2)
      have h3 := Finset.pred_card_le_card_erase (s := (Conc.erase r1).erase r2) (a := w)
      omega
    obtain ⟨F4, hF4sub, hF4c⟩ := exists_subset_card_eq hrem
    have hF4Conc : F4 ⊆ Conc := hF4sub.trans ((erase_subset _ _).trans ((erase_subset _ _).trans (erase_subset _ _)))
    have hp8 : HasBipPath (fun (x : F4) (y : P) => R.Adj x.1 y.1) 4 ⟨p1, hp1P⟩ ⟨p2, hp2P⟩ :=
      bipPath_of_deg_ge_m_and_2 (m := 4) (by decide) hF4c hPc
        (fun x hx => hConc_P4 x (hF4Conc hx))
        (fun y hy => by
          have hm := (card_le_card (filter_subset_filter _ hF4Conc)).trans (hConc_miss1 y hy)
          have hs := card_filter_add_neg F4 (fun x => R.Adj x y); omega)
        hp1P hp2P hp21.symm
    exact hnoR (c12_of_path8_and_row hdisj (hF4Conc.trans hConc_sub) hPLabs
      (mem_filter.mp hr1H).1 (mem_filter.mp hr2H).1 hwR
      (fun hm => (mem_erase.mp (erase_subset _ _ (erase_subset _ _ (hF4sub hm)))).1 rfl)
      (fun hm => (mem_erase.mp (erase_subset _ _ (hF4sub hm))).1 rfl)
      (fun hm => (mem_erase.mp (hF4sub hm)).1 rfl)
      hr12 hw1.ne.symm hw2.ne.symm hp1P hp2P h1p1 hw1.symm hw2.symm h2p2 hp8)
  -- Now `s = |C ∩ H| ≥ 3`! Split into `3 ≤ s ≤ 7` and `s ≥ 8`!
  set CH := C ∩ H
  set CE := C ∩ E
  have hCH_ge3 : 3 ≤ CH.card := by
    have h1 := card_union_add_card_inter C H
    have hun : (C ∪ H).card ≤ 15 := (card_le_card (union_subset hCRows (filter_subset _ _))).trans (by omega)
    change (C ∪ H).card + CH.card = C.card + H.card at h1; omega
  have hpartC : CH.card + CE.card = 10 := by
    have hd : Disjoint CH CE := Finset.disjoint_left.mpr fun x h1 h2 =>
      (mem_sdiff.mp (mem_inter.mp h2).2).2 (mem_inter.mp h1).2
    have hu : CH ∪ CE = C := by
      ext x; simp only [CH, CE, E, mem_union, mem_inter, mem_sdiff]
      exact ⟨by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h, fun hx => by
        by_cases hh : x ∈ H <;> [exact Or.inl ⟨hx, hh⟩; exact Or.inr ⟨hx, hCRows hx, hh⟩]⟩
    rw [← card_union_of_disjoint hd, hu, hC]
  by_cases hs7 : CH.card ≤ 7
  · -- Case `3 ≤ s ≤ 7`: pick 2 disjoint blue links from `CE` to good `CH` rows (seeing `≥ 2` blue in `Q`)!
    let GoodH := CH.filter fun h => 2 ≤ (Q.filter (B.Adj h)).card
    have hGoodH_ge3 : 3 ≤ GoodH.card := by
      by_cases hs3 : CH.card = 3
      · -- At `s = 3`, `H = Conc` (size 8), so ALL 3 of `CH` see 0 red in `Q`, hence ALL 3 of `Q` in blue!
        have hH8 : H.card = 8 := by
          have h1 := card_union_add_card_inter C H
          have hun : (C ∪ H).card ≤ 15 := (card_le_card (union_subset hCRows (filter_subset _ _))).trans (by omega)
          change (C ∪ H).card + CH.card = C.card + H.card at h1; omega
        have hEqHC : Conc = H := Finset.eq_of_subset_of_card_le hConc_H (by omega)
        have hEqG : GoodH = CH := Finset.eq_of_subset_of_card_le (filter_subset _ _) (by
          refine card_le_card fun h hh => mem_filter.mpr ⟨hh, ?_⟩
          have hConc_h : h ∈ Conc := hEqHC ▸ (mem_inter.mp hh).2
          have hfull : Q.filter (B.Adj h) = Q := by
            ext q; simp only [mem_filter, and_iff_left_iff_imp]
            intro hq; exact (rb_adj_iff_not hRB hcross (hCRows (mem_inter.mp hh).1) (mem_sdiff.mp hq).1).mpr
              (hConc_noQ h hConc_h q hq)
          rw [hfull, hQc]; omega)
        rw [hEqG]; omega
      · -- At `4 ≤ s ≤ 7`, total red contacts from `CH` to `Q` is `≤ 3`, so at most 1 row of `CH` has `≥ 2` red in `Q`!
        have hbad_le1 : (CH.filter fun h => 2 ≤ (Q.filter (R.Adj h)).card).card ≤ 1 := by
          by_contra hgt1
          obtain ⟨h1, hh1, h2, hh2, h12⟩ := exists_two_of_card_ge2 (by omega : 2 ≤ (CH.filter fun h => 2 ≤ (Q.filter (R.Adj h)).card).card)
          have hsum4 : 4 ≤ ∑ h ∈ CH, (Q.filter (R.Adj h)).card := by
            have hsub2 : ({h1, h2} : Finset V) ⊆ CH := by
              intro x hx; simp only [mem_insert, mem_singleton] at hx
              rcases hx with rfl | rfl
              · exact (mem_filter.mp hh1).1
              · exact (mem_filter.mp hh2).1
            calc 4 ≤ (Q.filter (R.Adj h1)).card + (Q.filter (R.Adj h2)).card := by
                    have := (mem_filter.mp hh1).2; have := (mem_filter.mp hh2).2; omega
              _ = ∑ h ∈ ({h1, h2} : Finset V), (Q.filter (R.Adj h)).card := by rw [sum_pair h12]
              _ ≤ ∑ h ∈ CH, (Q.filter (R.Adj h)).card := sum_le_sum_of_subset hsub2
          have hsum_le3 : ∑ h ∈ CH, (Q.filter (R.Adj h)).card ≤ 3 := by
            have hswap : ∑ h ∈ CH, (Q.filter (R.Adj h)).card = ∑ q ∈ Q, (CH.filter fun h => R.Adj h q).card := by
              simp_rw [Finset.card_filter]; exact Finset.sum_comm
            rw [hswap]
            calc ∑ q ∈ Q, (CH.filter fun h => R.Adj h q).card
                ≤ ∑ q ∈ Q, (H.filter fun h => R.Adj h q).card := sum_le_sum fun q _ => card_le_card (filter_subset_filter _ inter_subset_right)
              _ ≤ ∑ _q ∈ Q, 1 := sum_le_sum fun q hq => hQ_red_le1 q hq
              _ = 3 := by rw [sum_const, smul_eq_mul, mul_one, hQc]
          omega
        have hEq : CH.filter (fun h => ¬ 2 ≤ (Q.filter (B.Adj h)).card) =
            CH.filter (fun h => 2 ≤ (Q.filter (R.Adj h)).card) := by
          ext h; simp only [mem_filter]
          refine ⟨fun ⟨hh, hnot⟩ => ⟨hh, ?_⟩, fun ⟨hh, h2⟩ => ⟨hh, ?_⟩⟩
          · have hQsum : (Q.filter (R.Adj h)).card + (Q.filter (B.Adj h)).card = 3 := by
              have hEqB : Q.filter (B.Adj h) = Q.filter fun q => ¬ R.Adj h q := by
                ext q; simp only [mem_filter]
                exact ⟨fun ⟨hq, hB⟩ => ⟨hq, (rb_adj_iff_not hRB hcross (hCRows (mem_inter.mp hh).1) (mem_sdiff.mp hq).1).mp hB⟩,
                  fun ⟨hq, hnR⟩ => ⟨hq, (rb_adj_iff_not hRB hcross (hCRows (mem_inter.mp hh).1) (mem_sdiff.mp hq).1).mpr hnR⟩⟩
              rw [hEqB, card_filter_add_neg, hQc]
            omega
          · have hQsum : (Q.filter (R.Adj h)).card + (Q.filter (B.Adj h)).card = 3 := by
              have hEqB : Q.filter (B.Adj h) = Q.filter fun q => ¬ R.Adj h q := by
                ext q; simp only [mem_filter]
                exact ⟨fun ⟨hq, hB⟩ => ⟨hq, (rb_adj_iff_not hRB hcross (hCRows (mem_inter.mp hh).1) (mem_sdiff.mp hq).1).mp hB⟩,
                  fun ⟨hq, hnR⟩ => ⟨hq, (rb_adj_iff_not hRB hcross (hCRows (mem_inter.mp hh).1) (mem_sdiff.mp hq).1).mpr hnR⟩⟩
              rw [hEqB, card_filter_add_neg, hQc]
            omega
        have htot := card_filter_add_neg CH (fun h => 2 ≤ (Q.filter (B.Adj h)).card)
        rw [hEq] at htot; change GoodH.card + _ = CH.card at htot; omega
    -- Choose two distinct `e1, e2 ∈ CE` minimizing cross-holes to `GoodH`!
    let chdeg (e : V) : ℕ := (GoodH.filter fun h => ¬ R.Adj e h ∧ ¬ B.Adj e h).card
    have hCE_ge3 : 3 ≤ CE.card := by omega
    have hsum_ch : ∑ e ∈ CE, chdeg e ≤ 2 :=
      (sum_le_sum fun e _ => card_le_card (filter_subset_filter _ (filter_subset _ _))).trans
        (sum_crossHoles_le_two inter_subset_left inter_subset_left
          (Finset.disjoint_left.mpr fun x h1 h2 => (mem_sdiff.mp (mem_inter.mp h1).2).2 (mem_inter.mp h2).2) hHoles)
    obtain ⟨e1, he1, he1_min⟩ := Finset.exists_min_image CE chdeg (Finset.card_pos.mp (by omega))
    obtain ⟨e2, he2', he2_min⟩ := Finset.exists_min_image (CE.erase e1) chdeg (Finset.card_pos.mp (by rw [card_erase_of_mem he1]; omega))
    have he2 : e2 ∈ CE := erase_subset _ _ he2'
    have he12 : e1 ≠ e2 := (mem_erase.mp he2').1.symm
    obtain ⟨e3, he3''⟩ := Finset.card_pos.mp (by rw [card_erase_of_mem he2', card_erase_of_mem he1]; omega : 0 < ((CE.erase e1).erase e2).card)
    have he3' : e3 ∈ CE.erase e1 := erase_subset _ _ he3''
    have he3 : e3 ∈ CE := erase_subset _ _ he3'
    have he13 : e1 ≠ e3 := (mem_erase.mp he3').1.symm
    have he23 : e2 ≠ e3 := (mem_erase.mp he3'').1.symm
    have hsum3 : chdeg e1 + chdeg e2 + chdeg e3 ≤ 2 := by
      have hsub3 : ({e1, e2, e3} : Finset V) ⊆ CE := by
        intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      have hle := sum_le_sum_of_subset (f := chdeg) hsub3
      rw [sum_insert (by simp [he12, he13]), sum_insert (by simp [he23]), sum_singleton] at hle
      omega
    have hle12 : chdeg e1 ≤ chdeg e2 := he1_min e2 he2
    have hle23 : chdeg e2 ≤ chdeg e3 := he2_min e3 he3'
    have hch1 : chdeg e1 = 0 := by omega
    have hch2 : chdeg e2 ≤ 1 := by omega
    -- Pick blue neighbor `h2 ∈ GoodH` of `e2`, then distinct blue neighbor `h1 ∈ GoodH` of `e1`!
    have hBdeg_e : ∀ e ∈ CE, GoodH.card - 1 - chdeg e ≤ (GoodH.filter (B.Adj e)).card := by
      intro e he
      have hred1 : (GoodH.filter (R.Adj e)).card ≤ 1 :=
        (card_le_card (filter_subset_filter _ ((filter_subset _ _).trans inter_subset_right))).trans
          (hRow_red_le1 e (hCRows (mem_inter.mp he).1))
      have hcov : GoodH ⊆ GoodH.filter (B.Adj e) ∪ GoodH.filter (R.Adj e) ∪
          GoodH.filter fun h => ¬ R.Adj e h ∧ ¬ B.Adj e h := fun h hh => by
        by_cases hB : B.Adj e h
        · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hh, hB⟩))
        · by_cases hR : R.Adj e h
          · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hh, hR⟩))
          · exact mem_union_right _ (mem_filter.mpr ⟨hh, hR, hB⟩)
      have hle := (card_le_card hcov).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
      dsimp only [chdeg]; omega
    obtain ⟨h2, hh2f⟩ := Finset.card_pos.mp (by have := hBdeg_e e2 he2; omega : 0 < (GoodH.filter (B.Adj e2)).card)
    have hh2G := (mem_filter.mp hh2f).1; have he2h2 := (mem_filter.mp hh2f).2
    have hh1pos : 0 < ((GoodH.filter (B.Adj e1)).erase h2).card := by
      have := hBdeg_e e1 he1
      have := Finset.pred_card_le_card_erase (s := GoodH.filter (B.Adj e1)) (a := h2)
      omega
    obtain ⟨h1, hh1e⟩ := Finset.card_pos.mp hh1pos
    have hh12 : h1 ≠ h2 := (mem_erase.mp hh1e).1
    have hh1G := (mem_filter.mp (mem_erase.mp hh1e).2).1
    have he1h1 := (mem_filter.mp (mem_erase.mp hh1e).2).2
    -- 6-edge blue path from `h1` to `h2` via `Q = {q0, q1, q2}` and 2 fresh `H` rows `x1, x2`!
    obtain ⟨q0, hq0f⟩ := Finset.card_pos.mp (by have := (mem_filter.mp hh1G).2; omega : 0 < (Q.filter (B.Adj h1)).card)
    have hq0Q := (mem_filter.mp hq0f).1; have hh1q0 := (mem_filter.mp hq0f).2
    have hq2pos : 0 < ((Q.filter (B.Adj h2)).erase q0).card := by
      have := (mem_filter.mp hh2G).2
      have := Finset.pred_card_le_card_erase (s := Q.filter (B.Adj h2)) (a := q0); omega
    obtain ⟨q2, hq2e⟩ := Finset.card_pos.mp hq2pos
    have hq20 := (mem_erase.mp hq2e).1
    have hq2Q := (mem_filter.mp (mem_erase.mp hq2e).2).1
    have hh2q2 := (mem_filter.mp (mem_erase.mp hq2e).2).2
    have hq1c : ((Q.erase q0).erase q2).card = 1 := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hq20, hq2Q⟩), card_erase_of_mem hq0Q, hQc]
    obtain ⟨q1, hq1eq⟩ := card_eq_one.mp hq1c
    have hq1m : q1 ∈ (Q.erase q0).erase q2 := hq1eq ▸ mem_singleton_self q1
    have hq12 := (mem_erase.mp hq1m).1
    have hq10 := (mem_erase.mp (mem_erase.mp hq1m).2).1
    have hq1Q := (mem_erase.mp (mem_erase.mp hq1m).2).2
    have hBgapH : ∀ q a : V, q ∈ Q → a ∈ Q →
        4 ≤ (((H.erase h1).erase h2).filter fun x => B.Adj x q ∧ B.Adj x a).card := by
      intro q a hq ha
      set H' := (H.erase h1).erase h2
      have hH'c : 6 ≤ H'.card := by
        have h1' := Finset.pred_card_le_card_erase (s := H) (a := h1)
        have h2' := Finset.pred_card_le_card_erase (s := H.erase h1) (a := h2)
        change 6 ≤ ((H.erase h1).erase h2).card; omega
      have hbad1 : (H'.filter fun x => ¬ B.Adj x q).card ≤ 1 := by
        have hsub : H'.filter (fun x => ¬ B.Adj x q) ⊆ H.filter fun x => R.Adj x q := fun x hx => by
          have hxH : x ∈ H := erase_subset _ _ (erase_subset _ _ (mem_filter.mp hx).1)
          exact mem_filter.mpr ⟨hxH, (rb_adj_iff_not hRB hcross (mem_filter.mp hxH).1 (mem_sdiff.mp hq).1).not.mp (mem_filter.mp hx).2 |> not_not.mp⟩
        exact (card_le_card hsub).trans (hQ_red_le1 q hq)
      have hbad2 : (H'.filter fun x => ¬ B.Adj x a).card ≤ 1 := by
        have hsub : H'.filter (fun x => ¬ B.Adj x a) ⊆ H.filter fun x => R.Adj x a := fun x hx => by
          have hxH : x ∈ H := erase_subset _ _ (erase_subset _ _ (mem_filter.mp hx).1)
          exact mem_filter.mpr ⟨hxH, (rb_adj_iff_not hRB hcross (mem_filter.mp hxH).1 (mem_sdiff.mp ha).1).not.mp (mem_filter.mp hx).2 |> not_not.mp⟩
        exact (card_le_card hsub).trans (hQ_red_le1 a ha)
      have hcov : H' ⊆ H'.filter (fun x => B.Adj x q ∧ B.Adj x a) ∪
          H'.filter (fun x => ¬ B.Adj x q) ∪ H'.filter (fun x => ¬ B.Adj x a) := fun x hx => by
        by_cases h1' : B.Adj x q
        · by_cases h2' : B.Adj x a
          · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hx, h1', h2'⟩))
          · exact mem_union_right _ (mem_filter.mpr ⟨hx, h2'⟩)
        · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hx, h1'⟩))
      have hle := (card_le_card hcov).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
      omega
    obtain ⟨x1, hx1f⟩ := Finset.card_pos.mp (by have := hBgapH q0 q1 hq0Q hq1Q; omega : 0 < (((H.erase h1).erase h2).filter fun x => B.Adj x q0 ∧ B.Adj x q1).card)
    have hx2pos : 0 < ((((H.erase h1).erase h2).filter fun x => B.Adj x q1 ∧ B.Adj x q2).erase x1).card := by
      have := hBgapH q1 q2 hq1Q hq2Q
      have := Finset.pred_card_le_card_erase (s := ((H.erase h1).erase h2).filter fun x => B.Adj x q1 ∧ B.Adj x q2) (a := x1); omega
    obtain ⟨x2, hx2e⟩ := Finset.card_pos.mp hx2pos
    have hx21 := (mem_erase.mp hx2e).1
    have hx1_er := (mem_filter.mp hx1f).1
    have hx2_er := (mem_filter.mp (mem_erase.mp hx2e).2).1
    -- 4-edge blue path from `e1` to `e2` via `e3 ∈ CE` and two distinct `P`-labels `p1, p2`!
    have hE_blueP : ∀ e ∈ CE, 4 ≤ (P.filter (B.Adj e)).card := by
      intro e he
      have hnotH := (mem_sdiff.mp (mem_inter.mp he).2).2
      have hlt2 : (P.filter (R.Adj e)).card < 2 := by
        by_contra hge2; exact hnotH (mem_filter.mpr ⟨hCRows (mem_inter.mp he).1, by omega⟩)
      have hEq : P.filter (B.Adj e) = P.filter fun p => ¬ R.Adj e p := by
        ext p; simp only [mem_filter]
        exact ⟨fun ⟨hp, hB⟩ => ⟨hp, (rb_adj_iff_not hRB hcross (hCRows (mem_inter.mp he).1) (hPLabs hp)).mp hB⟩,
          fun ⟨hp, hnR⟩ => ⟨hp, (rb_adj_iff_not hRB hcross (hCRows (mem_inter.mp he).1) (hPLabs hp)).mpr hnR⟩⟩
      have htot := card_filter_add_neg P (R.Adj e)
      rw [hEq, hPc] at *; omega
    have hP13 : 3 ≤ (P.filter fun p => B.Adj e1 p ∧ B.Adj e3 p).card := by
      have h1 := hE_blueP e1 he1; have h3 := hE_blueP e3 he3
      have hcu := card_union_add_card_inter (P.filter (B.Adj e1)) (P.filter (B.Adj e3))
      have hun : (P.filter (B.Adj e1) ∪ P.filter (B.Adj e3)).card ≤ 5 :=
        (card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))).trans (by omega)
      have hEq : P.filter (B.Adj e1) ∩ P.filter (B.Adj e3) = P.filter fun p => B.Adj e1 p ∧ B.Adj e3 p := by
        ext p; simp only [mem_inter, mem_filter]; tauto
      rw [hEq] at hcu; omega
    have hP23 : 3 ≤ (P.filter fun p => B.Adj e2 p ∧ B.Adj e3 p).card := by
      have h2 := hE_blueP e2 he2; have h3 := hE_blueP e3 he3
      have hcu := card_union_add_card_inter (P.filter (B.Adj e2)) (P.filter (B.Adj e3))
      have hun : (P.filter (B.Adj e2) ∪ P.filter (B.Adj e3)).card ≤ 5 :=
        (card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))).trans (by omega)
      have hEq : P.filter (B.Adj e2) ∩ P.filter (B.Adj e3) = P.filter fun p => B.Adj e2 p ∧ B.Adj e3 p := by
        ext p; simp only [mem_inter, mem_filter]; tauto
      rw [hEq] at hcu; omega
    obtain ⟨p1, hp1f⟩ := Finset.card_pos.mp (by omega : 0 < (P.filter fun p => B.Adj e1 p ∧ B.Adj e3 p).card)
    have hp2pos : 0 < ((P.filter fun p => B.Adj e2 p ∧ B.Adj e3 p).erase p1).card := by
      have := Finset.pred_card_le_card_erase (s := P.filter fun p => B.Adj e2 p ∧ B.Adj e3 p) (a := p1); omega
    obtain ⟨p2, hp2e⟩ := Finset.card_pos.mp hp2pos
    have hp21 := (mem_erase.mp hp2e).1
    have hp1P := (mem_filter.mp hp1f).1; have hp2P := (mem_filter.mp (mem_erase.mp hp2e).2).1
    -- Close the blue `C_{12}`: `e1 - h1 - q0 - x1 - q1 - x2 - q2 - h2 - e2 - p2 - e3 - p1 - e1`!
    let cyc : Fin 12 → V := fun i =>
      match i.val with
      | 0 => e1 | 1 => h1 | 2 => q0 | 3 => x1 | 4 => q1 | 5 => x2
      | 6 => q2 | 7 => h2 | 8 => e2 | 9 => p2 | 10 => e3 | _ => p1
    have hLR : ∀ a ∈ Labs, ∀ b ∈ Rows, a ≠ b := fun a ha b hb h => Finset.disjoint_left.mp hdisj ha (h ▸ hb)
    have hHE : ∀ a ∈ H, ∀ b ∈ E, a ≠ b := fun a ha b hb h => (mem_sdiff.mp hb).2 (h ▸ ha)
    have hPQ : ∀ a ∈ P, ∀ b ∈ Q, a ≠ b := fun a ha b hb h => (mem_sdiff.mp hb).2 (h ▸ ha)
    have hh1H : h1 ∈ H := (mem_inter.mp (mem_filter.mp hh1G).1).2
    have hh2H : h2 ∈ H := (mem_inter.mp (mem_filter.mp hh2G).1).2
    have hx1H : x1 ∈ H := erase_subset _ _ (erase_subset _ _ hx1_er)
    have hx2H : x2 ∈ H := erase_subset _ _ (erase_subset _ _ hx2_er)
    have he1E : e1 ∈ E := (mem_inter.mp he1).2
    have he2E : e2 ∈ E := (mem_inter.mp he2).2
    have he3E : e3 ∈ E := (mem_inter.mp he3).2
    have hcyc_inj : Function.Injective cyc := by
      have hx1_h2 : x1 ≠ h2 := (mem_erase.mp hx1_er).1
      have hx1_h1 : x1 ≠ h1 := (mem_erase.mp (mem_erase.mp hx1_er).2).1
      have hx2_h2 : x2 ≠ h2 := (mem_erase.mp hx2_er).1
      have hx2_h1 : x2 ≠ h1 := (mem_erase.mp (mem_erase.mp hx2_er).2).1
      let E3 : Finset V := {e1, e2, e3}
      let H4 : Finset V := {h1, h2, x1, x2}
      let Q3 : Finset V := {q0, q1, q2}
      let P2 : Finset V := {p1, p2}
      have hE3 : E3.card = 3 := by rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton] <;> simp [he12, he13, he23]
      have hH4 : H4.card = 4 := by
        rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton] <;>
          simp [hh12, hx1_h1.symm, hx1_h2.symm, hx2_h1.symm, hx2_h2.symm, hx21.symm]
      have hQ3 : Q3.card = 3 := by rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton] <;> simp [hq10.symm, hq20.symm, hq12]
      have hP2 : P2.card = 2 := card_pair hp21.symm
      have hE3sub : E3 ⊆ E := by intro z hz; simp only [E3, mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl | rfl <;> assumption
      have hH4sub : H4 ⊆ H := by intro z hz; simp only [H4, mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl | rfl | rfl <;> assumption
      have hQ3sub : Q3 ⊆ Q := by intro z hz; simp only [Q3, mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl | rfl <;> assumption
      have hP2sub : P2 ⊆ P := by intro z hz; simp only [P2, mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption
      have hdEH : Disjoint E3 H4 := Finset.disjoint_left.mpr fun z h1 h2 => hHE z (hH4sub h2) z (hE3sub h1) rfl
      have hdQP : Disjoint Q3 P2 := Finset.disjoint_left.mpr fun z h1 h2 => hPQ z (hP2sub h2) z (hQ3sub h1) rfl
      have hdRL : Disjoint (E3 ∪ H4) (Q3 ∪ P2) := Finset.disjoint_left.mpr fun z h1 h2 => by
        have hzR : z ∈ Rows := by rcases mem_union.mp h1 with h | h; exact (mem_sdiff.mp (hE3sub h)).1; exact (mem_filter.mp (hH4sub h)).1
        have hzL : z ∈ Labs := by rcases mem_union.mp h2 with h | h; exact (mem_sdiff.mp (hQ3sub h)).1; exact hPLabs (hP2sub h)
        exact hLR z hzL z hzR rfl
      refine injective_of_subset_image cyc ((E3 ∪ H4) ∪ (Q3 ∪ P2)) ?_ ?_
      · rw [card_union_of_disjoint hdRL, card_union_of_disjoint hdEH, card_union_of_disjoint hdQP, hE3, hH4, hQ3, hP2]
      · intro z hz
        rcases mem_union.mp hz with hR | hL
        · rcases mem_union.mp hR with hE | hH
          · simp only [E3, mem_insert, mem_singleton] at hE
            rcases hE with rfl | rfl | rfl
            · exact mem_image.mpr ⟨0, mem_univ _, rfl⟩
            · exact mem_image.mpr ⟨8, mem_univ _, rfl⟩
            · exact mem_image.mpr ⟨10, mem_univ _, rfl⟩
          · simp only [H4, mem_insert, mem_singleton] at hH
            rcases hH with rfl | rfl | rfl | rfl
            · exact mem_image.mpr ⟨1, mem_univ _, rfl⟩
            · exact mem_image.mpr ⟨7, mem_univ _, rfl⟩
            · exact mem_image.mpr ⟨3, mem_univ _, rfl⟩
            · exact mem_image.mpr ⟨5, mem_univ _, rfl⟩
        · rcases mem_union.mp hL with hQ | hP
          · simp only [Q3, mem_insert, mem_singleton] at hQ
            rcases hQ with rfl | rfl | rfl
            · exact mem_image.mpr ⟨2, mem_univ _, rfl⟩
            · exact mem_image.mpr ⟨4, mem_univ _, rfl⟩
            · exact mem_image.mpr ⟨6, mem_univ _, rfl⟩
          · simp only [P2, mem_insert, mem_singleton] at hP
            rcases hP with rfl | rfl
            · exact mem_image.mpr ⟨11, mem_univ _, rfl⟩
            · exact mem_image.mpr ⟨9, mem_univ _, rfl⟩
    apply hnoB
    refine (cycle_copy_iff_mod (L := 12) (by decide) B).mpr ⟨cyc, hcyc_inj, fun i => ?_⟩
    fin_cases i
    · exact he1h1
    · exact hh1q0
    · exact (mem_filter.mp hx1f).2.1.symm
    · exact (mem_filter.mp hx1f).2.2
    · exact (mem_filter.mp (mem_erase.mp hx2e).2).2.1.symm
    · exact (mem_filter.mp (mem_erase.mp hx2e).2).2.2
    · exact hh2q2.symm
    · exact he2h2.symm
    · exact (mem_filter.mp (mem_erase.mp hp2e).2).2.1
    · exact (mem_filter.mp (mem_erase.mp hp2e).2).2.2.symm
    · exact (mem_filter.mp hp1f).2.2
    · exact (mem_filter.mp hp1f).2.1.symm
  · -- Case `s ≥ 8`: take `S8 ⊆ CH` (size 8), a 9th row `r9 ∈ C \ S8`, and `Q` (size 3) -> ordinary closure in `B`!
    obtain ⟨S8, hS8sub, hS8c⟩ := exists_subset_card_eq (by omega : 8 ≤ CH.card)
    have hS8C : S8 ⊆ C := hS8sub.trans inter_subset_left
    have hS8H : S8 ⊆ H := hS8sub.trans inter_subset_right
    obtain ⟨r9, hr9s⟩ := Finset.card_pos.mp (by rw [card_sdiff_of_subset hS8C, hC, hS8c]; omega : 0 < (C \ S8).card)
    have hr9C := (mem_sdiff.mp hr9s).1; have hr9S8 := (mem_sdiff.mp hr9s).2
    let U12 : Finset V := insert r9 S8 ∪ Q
    have hdisj_SQ : Disjoint (insert r9 S8) Q := Finset.disjoint_left.mpr fun x hx1 hx2 =>
      Finset.disjoint_left.mp hdisj (mem_sdiff.mp hx2).1 (hCRows (by
        rcases mem_insert.mp hx1 with rfl | h; exact hr9C; exact hS8C h))
    have hU12c : U12.card = 12 := by
      rw [card_union_of_disjoint hdisj_SQ, card_insert_of_notMem hr9S8, hS8c, hQc]
    let GB : SimpleGraph U12 := B.induce (U12 : Set V)
    have hnoGB : ¬ (cycleGraph 12 ⊑ GB) := fun h => hnoB (by
      obtain ⟨f, hfinj, hfadj⟩ := (cycle_copy_iff_mod (L := 12) (by decide) GB).mp h
      exact (cycle_copy_iff_mod (L := 12) (by decide) B).mpr ⟨fun i => (f i).1, Subtype.val_injective.comp hfinj, hfadj⟩)
    obtain ⟨K, hGBK, hnoK, hcl⟩ := exists_maximal_no_ham_cycle (n := 12) (by decide) (by rw [Fintype.card_coe, hU12c]) GB hnoGB
    have hdeg_le : ∀ x : U12, degIn B U12 x.1 ≤ degIn K univ x := fun x =>
      card_le_of_inj (fun y => if hy : y ∈ U12 then ⟨y, hy⟩ else x)
        (fun y hy => by
          have hyU := (mem_filter.mp hy).1
          simp only [hyU, ↓reduceDIte, mem_filter, mem_univ, true_and]
          exact hGBK (mem_filter.mp hy).2)
        (fun y1 hy1 y2 hy2 hEq => by
          have h1 := (mem_filter.mp hy1).1; have h2 := (mem_filter.mp hy2).1
          simp only [h1, h2, ↓reduceDIte, Subtype.mk.injEq] at hEq; exact hEq)
    -- Every `q ∈ Q` has blue degree `≥ 7` in `U12` (counting `S8`).
    have hdegQ : ∀ q : U12, q.1 ∈ Q → 7 ≤ degIn B U12 q.1 := fun q hq => by
      have hbad : (S8.filter fun x => ¬ B.Adj q.1 x).card ≤ 1 := by
        have hsub : S8.filter (fun x => ¬ B.Adj q.1 x) ⊆ H.filter fun x => R.Adj x q.1 := fun x hx => by
          have hxH := hS8H (mem_filter.mp hx).1
          refine mem_filter.mpr ⟨hxH, ?_⟩
          have hnB : ¬ B.Adj x q.1 := fun h => (mem_filter.mp hx).2 h.symm
          exact not_not.mp ((rb_adj_iff_not hRB hcross (mem_filter.mp hxH).1 (mem_sdiff.mp hq).1).not.mp hnB)
        exact (card_le_card hsub).trans (hQ_red_le1 q.1 hq)
      have htot := card_filter_add_neg S8 (B.Adj q.1)
      have hle : (S8.filter (B.Adj q.1)).card ≤ degIn B U12 q.1 :=
        card_le_card (filter_subset_filter _ (fun x hx => mem_union_left _ (mem_insert_of_mem hx)))
      omega
    -- `r9` has blue degree `≥ 5` in `U12` (counting `S8`: `≤ 1` red link, `≤ 2` holes!).
    have hdegr9 : 5 ≤ degIn B U12 r9 := by
      have hred1 : (S8.filter (R.Adj r9)).card ≤ 1 :=
        (card_le_card (filter_subset_filter _ hS8H)).trans (hRow_red_le1 r9 (hCRows hr9C))
      have hhol2 : (S8.filter fun x => ¬ R.Adj r9 x ∧ ¬ B.Adj r9 x).card ≤ 2 := by
        have hsub : S8.filter (fun x => ¬ R.Adj r9 x ∧ ¬ B.Adj r9 x) ⊆
            C.filter fun y => r9 ≠ y ∧ ¬ R.Adj r9 y ∧ ¬ B.Adj r9 y := fun x hx =>
          mem_filter.mpr ⟨hS8C (mem_filter.mp hx).1, fun h => hr9S8 (h ▸ (mem_filter.mp hx).1), (mem_filter.mp hx).2⟩
        exact (card_le_card hsub).trans (holeDeg_le_two hHoles hr9C)
      have hcov : S8 ⊆ S8.filter (B.Adj r9) ∪ S8.filter (R.Adj r9) ∪ S8.filter fun x => ¬ R.Adj r9 x ∧ ¬ B.Adj r9 x :=
        fun x hx => by
          by_cases hB : B.Adj r9 x
          · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hx, hB⟩))
          · by_cases hR : R.Adj r9 x
            · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hx, hR⟩))
            · exact mem_union_right _ (mem_filter.mpr ⟨hx, hR, hB⟩)
      have hle := (card_le_card hcov).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
      have hleU : (S8.filter (B.Adj r9)).card ≤ degIn B U12 r9 :=
        card_le_card (filter_subset_filter _ (fun x hx => mem_union_left _ (mem_insert_of_mem hx)))
      omega
    -- Every `x ∈ S8` has `degIn B U12 x ≥ 9 - h_x - r_x ≥ 4`, and `∑ (h_x + r_x) ≤ 7`, so at most 1 has deg `< 6`!
    let hdeg (x : V) := (C.filter fun y => x ≠ y ∧ ¬ R.Adj x y ∧ ¬ B.Adj x y).card
    let rdeg (x : V) := (Q.filter (R.Adj x)).card
    have hdegS8 : ∀ x ∈ S8, 9 ≤ degIn B U12 x + hdeg x + rdeg x ∧ 4 ≤ degIn B U12 x := by
      intro x hx
      have hS8_disj : Disjoint (S8.erase x) Q := Finset.disjoint_left.mpr fun y h1 h2 =>
        Finset.disjoint_left.mp hdisj_SQ (mem_insert_of_mem (erase_subset _ _ h1)) h2
      have hB_S8 : 6 - hdeg x ≤ ((S8.erase x).filter (B.Adj x)).card := by
        have hred1 : ((S8.erase x).filter (R.Adj x)).card ≤ 1 :=
          (card_le_card (filter_subset_filter _ ((erase_subset _ _).trans hS8H))).trans (hRow_red_le1 x (hCRows (hS8C hx)))
        have hhol : ((S8.erase x).filter fun y => ¬ R.Adj x y ∧ ¬ B.Adj x y).card ≤ hdeg x :=
          card_le_card fun y hy => mem_filter.mpr ⟨hS8C (erase_subset _ _ (mem_filter.mp hy).1),
            (mem_erase.mp (mem_filter.mp hy).1).1.symm, (mem_filter.mp hy).2⟩
        have hcov : S8.erase x ⊆ (S8.erase x).filter (B.Adj x) ∪ (S8.erase x).filter (R.Adj x) ∪
            (S8.erase x).filter fun y => ¬ R.Adj x y ∧ ¬ B.Adj x y := fun y hy => by
          by_cases hB : B.Adj x y
          · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hy, hB⟩))
          · by_cases hR : R.Adj x y
            · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hy, hR⟩))
            · exact mem_union_right _ (mem_filter.mpr ⟨hy, hR, hB⟩)
        have hle := (card_le_card hcov).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
        rw [card_erase_of_mem hx, hS8c] at hle; omega
      have hB_Q : 3 - rdeg x = (Q.filter (B.Adj x)).card := by
        have hEq : Q.filter (B.Adj x) = Q.filter fun q => ¬ R.Adj x q := by
          ext q; simp only [mem_filter]
          exact ⟨fun ⟨hq, hB⟩ => ⟨hq, (rb_adj_iff_not hRB hcross (hCRows (hS8C hx)) (mem_sdiff.mp hq).1).mp hB⟩,
            fun ⟨hq, hnR⟩ => ⟨hq, (rb_adj_iff_not hRB hcross (hCRows (hS8C hx)) (mem_sdiff.mp hq).1).mpr hnR⟩⟩
        have htot := card_filter_add_neg Q (R.Adj x)
        rw [hEq, hQc] at *; dsimp only [rdeg]; omega
      have hsub : (S8.erase x).filter (B.Adj x) ∪ Q.filter (B.Adj x) ⊆ U12.filter (B.Adj x) :=
        union_subset (filter_subset_filter _ fun y hy => mem_union_left _ (mem_insert_of_mem (erase_subset _ _ hy)))
          (filter_subset_filter _ subset_union_right)
      have hleU := (card_union_of_disjoint (hS8_disj.mono (filter_subset _ _) (filter_subset _ _))).symm.le.trans (card_le_card hsub)
      have hh2 := holeDeg_le_two hHoles (hS8C hx)
      change hdeg x ≤ 2 at hh2
      have hr3 : rdeg x ≤ 3 := (card_le_card (filter_subset _ _)).trans (by omega)
      change ((S8.erase x).filter (B.Adj x)).card + (Q.filter (B.Adj x)).card ≤ degIn B U12 x at hleU
      omega
    have hlow_S8_le1 : (S8.filter fun x => degIn B U12 x < 6).card ≤ 1 := by
      by_contra hgt1
      obtain ⟨x1, hx1, x2, hx2, h12⟩ := exists_two_of_card_ge2 (by omega : 2 ≤ (S8.filter fun x => degIn B U12 x < 6).card)
      have h41 : 4 ≤ hdeg x1 + rdeg x1 := by have := (hdegS8 x1 (mem_filter.mp hx1).1).1; have := (mem_filter.mp hx1).2; omega
      have h42 : 4 ≤ hdeg x2 + rdeg x2 := by have := (hdegS8 x2 (mem_filter.mp hx2).1).1; have := (mem_filter.mp hx2).2; omega
      have hsum_h : ∑ x ∈ S8, hdeg x ≤ 4 := sum_holeDeg_le hS8C hHoles
      have hsum_r : ∑ x ∈ S8, rdeg x ≤ 3 := by
        have hswap : ∑ x ∈ S8, rdeg x = ∑ q ∈ Q, (S8.filter fun x => R.Adj x q).card := by
          simp_rw [rdeg, Finset.card_filter]; exact Finset.sum_comm
        rw [hswap]
        calc ∑ q ∈ Q, (S8.filter fun x => R.Adj x q).card
            ≤ ∑ q ∈ Q, (H.filter fun x => R.Adj x q).card := sum_le_sum fun q _ => card_le_card (filter_subset_filter _ hS8H)
          _ ≤ ∑ _q ∈ Q, 1 := sum_le_sum fun q hq => hQ_red_le1 q hq
          _ = 3 := by rw [sum_const, smul_eq_mul, mul_one, hQc]
      have hsub2 : ({x1, x2} : Finset V) ⊆ S8 := by
        intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact (mem_filter.mp hx1).1
        · exact (mem_filter.mp hx2).1
      have h8 : 8 ≤ ∑ x ∈ S8, (hdeg x + rdeg x) :=
        calc 8 ≤ (hdeg x1 + rdeg x1) + (hdeg x2 + rdeg x2) := by omega
          _ = ∑ x ∈ ({x1, x2} : Finset V), (hdeg x + rdeg x) := by rw [sum_pair h12]
          _ ≤ ∑ x ∈ S8, (hdeg x + rdeg x) := sum_le_sum_of_subset hsub2
      rw [sum_add_distrib] at h8; omega
    -- Close `K` to `⊤` in 3 steps!
    let Big : Finset U12 := univ.filter fun x : U12 => 6 ≤ degIn B U12 x.1
    have hBig_ge10 : 10 ≤ Big.card := by
      have hsub_good : (S8.filter fun x => 6 ≤ degIn B U12 x) ∪ Q ⊆ Big.image Subtype.val := by
        intro y hy
        rcases mem_union.mp hy with hyS | hyQ
        · have hyU : y ∈ U12 := mem_union_left _ (mem_insert_of_mem (mem_filter.mp hyS).1)
          exact mem_image.mpr ⟨⟨y, hyU⟩, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hyS).2⟩, rfl⟩
        · have hyU : y ∈ U12 := mem_union_right _ hyQ
          exact mem_image.mpr ⟨⟨y, hyU⟩, mem_filter.mpr ⟨mem_univ _, (by have := hdegQ ⟨y, hyU⟩ hyQ; omega)⟩, rfl⟩
      have hd : Disjoint (S8.filter fun x => 6 ≤ degIn B U12 x) Q :=
        Finset.disjoint_left.mpr fun y h1 h2 => Finset.disjoint_left.mp hdisj_SQ (mem_insert_of_mem (mem_filter.mp h1).1) h2
      have htot := card_filter_add_neg S8 (fun x => 6 ≤ degIn B U12 x)
      have hEq : S8.filter (fun x => ¬ 6 ≤ degIn B U12 x) = S8.filter (fun x => degIn B U12 x < 6) := by
        ext x; simp only [mem_filter]
        exact ⟨fun ⟨hx, h⟩ => ⟨hx, by omega⟩, fun ⟨hx, h⟩ => ⟨hx, by omega⟩⟩
      rw [hEq, hS8c] at htot
      have hle := card_le_card hsub_good
      rw [card_union_of_disjoint hd, card_image_of_injective _ Subtype.val_injective, hQc] at hle
      omega
    have hK_Big : ∀ x ∈ Big, ∀ y ∈ Big, x ≠ y → K.Adj x y := fun x hx y hy hxy => by
      by_contra hnot
      have h1 := (mem_filter.mp hx).2.trans (hdeg_le x)
      have h2 := (mem_filter.mp hy).2.trans (hdeg_le y)
      have := hcl x y hxy hnot; omega
    have hK_deg_Big : ∀ x ∈ Big, 9 ≤ degIn K univ x := fun x hx => by
      have hsub : Big.erase x ⊆ univ.filter (K.Adj x) := fun y hy =>
        mem_filter.mpr ⟨mem_univ _, hK_Big x hx y (erase_subset _ _ hy) (mem_erase.mp hy).1.symm⟩
      have hle := card_le_card hsub
      rw [card_erase_of_mem hx] at hle; exact (by omega : 9 ≤ Big.card - 1).trans hle
    have hdeg_all4 : ∀ x : U12, 4 ≤ degIn K univ x := fun x => by
      refine (le_trans ?_ (hdeg_le x))
      rcases mem_union.mp x.2 with hxR | hxQ
      · rcases mem_insert.mp hxR with hx9 | hx8
        · rw [hx9]; omega
        · exact (hdegS8 x.1 hx8).2
      · have := hdegQ x hxQ; omega
    have hK_to_Big : ∀ x : U12, ∀ y ∈ Big, x ≠ y → K.Adj x y := fun x y hy hxy => by
      by_contra hnot
      have h1 := hdeg_all4 x
      have h2 := hK_deg_Big y hy
      have := hcl x y hxy hnot; omega
    have hK_all : ∀ x y : U12, x ≠ y → K.Adj x y := fun x y hxy => by
      by_cases hx : x ∈ Big
      · exact (hK_to_Big y x hx hxy.symm).symm
      · by_cases hy : y ∈ Big
        · exact hK_to_Big x y hy hxy
        · by_contra hnot
          have hdx : 10 ≤ degIn K univ x := by
            have hsub : Big ⊆ univ.filter (K.Adj x) := fun z hz =>
              mem_filter.mpr ⟨mem_univ _, hK_to_Big x z hz (fun h => hx (h ▸ hz))⟩
            exact hBig_ge10.trans (card_le_card hsub)
          have hdy : 10 ≤ degIn K univ y := by
            have hsub : Big ⊆ univ.filter (K.Adj y) := fun z hz =>
              mem_filter.mpr ⟨mem_univ _, hK_to_Big y z hz (fun h => hy (h ▸ hz))⟩
            exact hBig_ge10.trans (card_le_card hsub)
          have := hcl x y hxy hnot; omega
    exact hnoK (ordinary_ham_complete (n := 12) (by decide) (by rw [Fintype.card_coe, hU12c]) hK_all)

/-- **Paper §11.4 §1 Main Result (`ties_exists_supporting_triple`):**
    Under avoidance and `≤ 4` strict rows in each colour, there exists a supporting triple
    `HasSupportingTriple Rows Labs R.Adj`. -/
private theorem ties_exists_supporting_triple [DecidableEq V]
    {R B : SimpleGraph V} (hRB : Disjoint R B)
    {Labs Rows C : Finset V}
    (hLabs : Labs.card = 8) (hRows : Rows.card = 15) (hdisj : Disjoint Labs Rows)
    (hCRows : C ⊆ Rows) (hC : C.card = 10)
    (hcross : ∀ a ∈ Labs, ∀ r ∈ Rows, R.Adj a r ∨ B.Adj a r)
    (hHoles : (holePairs R B C).card ≤ 4)
    (hstrR : (Rows.filter fun r => 5 ≤ (Labs.filter (R.Adj r)).card).card ≤ 4)
    (hstrB : (Rows.filter fun r => 5 ≤ (Labs.filter (B.Adj r)).card).card ≤ 4)
    (hnoR : ¬ (cycleGraph 12 ⊑ R)) (hnoB : ¬ (cycleGraph 12 ⊑ B)) :
    HasSupportingTriple Rows Labs R.Adj := by
  let Ties := Rows.filter fun r => (Labs.filter (R.Adj r)).card = 4
  have hTies_ge7 : 7 ≤ Ties.card := by
    have hcov : Rows ⊆ Ties ∪ (Rows.filter fun r => 5 ≤ (Labs.filter (R.Adj r)).card) ∪
        (Rows.filter fun r => 5 ≤ (Labs.filter (B.Adj r)).card) := fun r hr => by
      have h8 := rb_deg_sum_eq_8 hRB hLabs hcross hr
      by_cases h4 : (Labs.filter (R.Adj r)).card = 4
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hr, h4⟩))
      · by_cases h5 : 5 ≤ (Labs.filter (R.Adj r)).card
        · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hr, h5⟩))
        · exact mem_union_right _ (mem_filter.mpr ⟨hr, by omega⟩)
    have hle := (card_le_card hcov).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
    omega
  obtain ⟨T7, hT7sub, hT7c⟩ := exists_subset_card_eq hTies_ge7
  have hT7Rows : T7 ⊆ Rows := hT7sub.trans (filter_subset _ _)
  have hT7tie : ∀ x ∈ T7, (Labs.filter (R.Adj x)).card = 4 := fun x hx => (mem_filter.mp (hT7sub hx)).2
  rcases cert_aug_seven_ties_supporting_triple hT7c hLabs hT7tie with hsupp | h4 | ⟨S6, hS6sub, _, hcycR, _⟩
  · obtain ⟨T, hTL, hT4, A, hAT7, hA3, rest⟩ := hsupp
    exact ⟨T, hTL, hT4, A, hAT7.trans hT7Rows, hA3, rest⟩
  · -- Four mutually adjacent tie types: apply `HasFourAdjTies.exists_five_set`!
    obtain ⟨A4, hA4T7, hA4c, hred | hblue⟩ := HasFourAdjTies.exists_five_set hLabs hT7tie h4
    · obtain ⟨P, hPL, hPc, hA4inP, hPdeg⟩ := hred
      have hA4adj : ∀ x ∈ A4, ∀ y ∈ A4, x ≠ y → (Labs.filter fun z => R.Adj x z ∧ R.Adj y z).card = 3 := by
        intro x hx y hy hxy
        have hEq : (Labs.filter fun z => R.Adj x z ∧ R.Adj y z) = (Labs.filter (R.Adj x)) ∩ (Labs.filter (R.Adj y)) := by
          ext z; simp only [mem_filter, mem_inter]; tauto
        rw [hEq]
        -- Since `F x, F y ⊆ P` (`|P| = 5`), `|F x| = |F y| = 4`, if `F x = F y` then `|A4| = 4`... wait: use `h4` directly!
        -- Wait: `h4` gives `A4` directly inside `HasFourAdjTies.exists_five_set`, let's verify!
        -- Actually if `F x = F y` we ALREADY have two equal 4-sets inside `P`! Let's check:
        by_cases hEqxy : Labs.filter (R.Adj x) = Labs.filter (R.Adj y)
        · -- Wait: `A4` from `exists_five_set` has pairwise intersection 3? Wait: `exists_five_set` doesn't repeat `hadj` in its return type,
          -- so check whether all 4 in `A4` could have a duplicate: if `F x = F y`, we can get a supporting triple or just prove `hA4` has no duplicates!
          -- Wait: if `F x = F y`, EVERY label `p ∈ P \ F x` (1 label!) is missed by BOTH `x` and `y` in `A4`, so `deg_{A4}(p) ≤ 2`, contradicting `hPdeg p` (`≥ 3`)!!
          exfalso
          have hsub : Labs.filter (R.Adj x) ⊆ P := hA4inP x hx
          have hpos : 0 < (P \ Labs.filter (R.Adj x)).card := by
            rw [card_sdiff_of_subset hsub, hPc, hT7tie x (hA4T7 hx)]; omega
          obtain ⟨p0, hp0⟩ := Finset.card_pos.mp hpos
          have hp0P := (mem_sdiff.mp hp0).1
          have hnx : ¬ R.Adj x p0 := fun hR => (mem_sdiff.mp hp0).2 (mem_filter.mpr ⟨hPL hp0P, hR⟩)
          have hny : ¬ R.Adj y p0 := fun hR => (mem_sdiff.mp hp0).2 (hEqxy ▸ mem_filter.mpr ⟨hPL hp0P, hR⟩)
          have hsub2 : ({x, y} : Finset V) ⊆ A4.filter fun r => ¬ R.Adj r p0 := by
            intro r hr; simp only [mem_insert, mem_singleton] at hr
            rcases hr with rfl | rfl <;> exact mem_filter.mpr ⟨by assumption, by assumption⟩
          have h2 : 2 ≤ (A4.filter fun r => ¬ R.Adj r p0).card := (by rw [card_pair hxy] : 2 ≤ ({x, y} : Finset V).card).trans (card_le_card hsub2)
          have htot := card_filter_add_neg A4 (fun r => R.Adj r p0)
          have h3 := hPdeg p0 hp0P; omega
        · have hun : (Labs.filter (R.Adj x) ∪ Labs.filter (R.Adj y)).card ≤ 5 :=
            (card_le_card (union_subset (hA4inP x hx) (hA4inP y hy))).trans (by omega)
          have hcu := card_union_add_card_inter (Labs.filter (R.Adj x)) (Labs.filter (R.Adj y))
          have h4x := hT7tie x (hA4T7 hx); have h4y := hT7tie y (hA4T7 hy)
          have hle4 : ((Labs.filter (R.Adj x)) ∩ (Labs.filter (R.Adj y))).card ≤ 4 :=
            (card_le_card inter_subset_left).trans (by omega)
          have hne4 : ((Labs.filter (R.Adj x)) ∩ (Labs.filter (R.Adj y))).card ≠ 4 := fun h4i =>
            hEqxy ((Finset.eq_of_subset_of_card_le inter_subset_left (by omega)).symm.trans
              (Finset.eq_of_subset_of_card_le inter_subset_right (by omega)))
          omega
      exact four_adj_five_set_yields_support hRB hLabs hRows hdisj hCRows hC hcross hHoles hstrB
        (hA4T7.trans hT7Rows) hA4c (fun x hx => hT7tie x (hA4T7 hx)) hA4adj hPL hPc hA4inP hPdeg hnoR hnoB
    · -- Blue 5-set: apply `four_adj_five_set_yields_support` with `(B, R)` swapped, then complement `T`!
      obtain ⟨P, hPL, hPc, hA4inP, hPdeg⟩ := hblue
      have hA4tieB : ∀ x ∈ A4, (Labs.filter (B.Adj x)).card = 4 := fun x hx => by
        have h8 := rb_deg_sum_eq_8 hRB hLabs hcross (hT7Rows (hA4T7 hx))
        have h4 := hT7tie x (hA4T7 hx); omega
      have hA4inPB : ∀ x ∈ A4, Labs.filter (B.Adj x) ⊆ P := fun x hx y hy => by
        have hnr := (rb_adj_iff_not hRB hcross (hT7Rows (hA4T7 hx)) (mem_filter.mp hy).1).mp (mem_filter.mp hy).2
        exact hA4inP x hx (mem_filter.mpr ⟨(mem_filter.mp hy).1, hnr⟩)
      have hPdegB : ∀ y ∈ P, 3 ≤ (A4.filter fun x => B.Adj x y).card := fun y hy => by
        have hEq : A4.filter (fun x => B.Adj x y) = A4.filter fun x => ¬ R.Adj x y := by
          ext x; simp only [mem_filter]
          exact ⟨fun ⟨hx, hB⟩ => ⟨hx, (rb_adj_iff_not hRB hcross (hT7Rows (hA4T7 hx)) (hPL hy)).mp hB⟩,
            fun ⟨hx, hnr⟩ => ⟨hx, (rb_adj_iff_not hRB hcross (hT7Rows (hA4T7 hx)) (hPL hy)).mpr hnr⟩⟩
        rw [hEq]; exact hPdeg y hy
      have hA4adjB : ∀ x ∈ A4, ∀ y ∈ A4, x ≠ y → (Labs.filter fun z => B.Adj x z ∧ B.Adj y z).card = 3 := by
        intro x hx y hy hxy
        have hEq : (Labs.filter fun z => B.Adj x z ∧ B.Adj y z) = (Labs.filter (B.Adj x)) ∩ (Labs.filter (B.Adj y)) := by
          ext z; simp only [mem_filter, mem_inter]; tauto
        rw [hEq]
        by_cases hEqxy : Labs.filter (B.Adj x) = Labs.filter (B.Adj y)
        · exfalso
          have hsub : Labs.filter (B.Adj x) ⊆ P := hA4inPB x hx
          have hpos : 0 < (P \ Labs.filter (B.Adj x)).card := by
            rw [card_sdiff_of_subset hsub, hPc, hA4tieB x hx]; omega
          obtain ⟨p0, hp0⟩ := Finset.card_pos.mp hpos
          have hp0P := (mem_sdiff.mp hp0).1
          have hnx : ¬ B.Adj x p0 := fun hB => (mem_sdiff.mp hp0).2 (mem_filter.mpr ⟨hPL hp0P, hB⟩)
          have hny : ¬ B.Adj y p0 := fun hB => (mem_sdiff.mp hp0).2 (hEqxy ▸ mem_filter.mpr ⟨hPL hp0P, hB⟩)
          have hsub2 : ({x, y} : Finset V) ⊆ A4.filter fun r => ¬ B.Adj r p0 := by
            intro r hr; simp only [mem_insert, mem_singleton] at hr
            rcases hr with rfl | rfl <;> exact mem_filter.mpr ⟨by assumption, by assumption⟩
          have h2 : 2 ≤ (A4.filter fun r => ¬ B.Adj r p0).card := (by rw [card_pair hxy] : 2 ≤ ({x, y} : Finset V).card).trans (card_le_card hsub2)
          have htot := card_filter_add_neg A4 (fun r => B.Adj r p0)
          have h3 := hPdegB p0 hp0P; omega
        · have hun : (Labs.filter (B.Adj x) ∪ Labs.filter (B.Adj y)).card ≤ 5 :=
            (card_le_card (union_subset (hA4inPB x hx) (hA4inPB y hy))).trans (by omega)
          have hcu := card_union_add_card_inter (Labs.filter (B.Adj x)) (Labs.filter (B.Adj y))
          have h4x := hA4tieB x hx; have h4y := hA4tieB y hy
          have hle4 : ((Labs.filter (B.Adj x)) ∩ (Labs.filter (B.Adj y))).card ≤ 4 :=
            (card_le_card inter_subset_left).trans (by omega)
          have hne4 : ((Labs.filter (B.Adj x)) ∩ (Labs.filter (B.Adj y))).card ≠ 4 := fun h4i =>
            hEqxy ((Finset.eq_of_subset_of_card_le inter_subset_left (by omega)).symm.trans
              (Finset.eq_of_subset_of_card_le inter_subset_right (by omega)))
          omega
      have hHoles' : (holePairs B R C).card ≤ 4 := by
        have hEq : holePairs B R C = holePairs R B C := by
          ext p; simp only [holePairs, mem_filter]; tauto
        rw [hEq]; exact hHoles
      obtain ⟨T, hTL, hT4, A, hARows, hA3, hArow, hAT, hAL⟩ :=
        four_adj_five_set_yields_support hRB.symm hLabs hRows hdisj hCRows hC
          (fun a ha r hr => (hcross a ha r hr).symm) hHoles' hstrR
          (hA4T7.trans hT7Rows) hA4c hA4tieB hA4adjB hPL hPc hA4inPB hPdegB hnoB hnoR
      -- Complement `T` to `Labs \ T` to get `HasSupportingTriple Rows Labs R.Adj`!
      refine ⟨Labs \ T, sdiff_subset, by rw [card_sdiff_of_subset hTL, hLabs, hT4], A, hARows, hA3, ?_, ?_, ?_⟩
      · intro x hx
        have hxR := hARows hx
        have h1 : (Labs \ T).filter (fun y => ¬ R.Adj x y) = (Labs \ T).filter (B.Adj x) := by
          ext y; simp only [mem_filter]
          exact ⟨fun ⟨hy, hnr⟩ => ⟨hy, (rb_adj_iff_not hRB hcross hxR (mem_sdiff.mp hy).1).mpr hnr⟩,
            fun ⟨hy, hB⟩ => ⟨hy, (rb_adj_iff_not hRB hcross hxR (mem_sdiff.mp hy).1).mp hB⟩⟩
        have h2 : (Labs \ (Labs \ T)).filter (R.Adj x) = T.filter fun y => ¬ B.Adj x y := by
          rw [Finset.sdiff_sdiff_eq_self hTL]
          ext y; simp only [mem_filter]
          exact ⟨fun ⟨hy, hR⟩ => ⟨hy, fun hB => SimpleGraph.disjoint_left.mp hRB x y hR hB⟩,
            fun ⟨hy, hnB⟩ => ⟨hy, not_not.mp ((rb_adj_iff_not hRB hcross hxR (hTL hy)).not.mp hnB)⟩⟩
        rw [h1, h2]; exact ⟨(hArow x hx).2, (hArow x hx).1⟩
      · intro y hy
        have hEq : A.filter (fun x => ¬ R.Adj x y) = A.filter fun x => B.Adj x y := by
          ext x; simp only [mem_filter]
          exact ⟨fun ⟨hx, hnr⟩ => ⟨hx, (rb_adj_iff_not hRB hcross (hARows hx) (mem_sdiff.mp hy).1).mpr hnr⟩,
            fun ⟨hx, hB⟩ => ⟨hx, (rb_adj_iff_not hRB hcross (hARows hx) (mem_sdiff.mp hy).1).mp hB⟩⟩
        rw [hEq]; exact hAL y hy
      · intro y hy
        rw [Finset.sdiff_sdiff_eq_self hTL] at hy
        have hEq : A.filter (fun x => R.Adj x y) = A.filter fun x => ¬ B.Adj x y := by
          ext x; simp only [mem_filter]
          exact ⟨fun ⟨hx, hR⟩ => ⟨hx, fun hB => SimpleGraph.disjoint_left.mp hRB x y hR hB⟩,
            fun ⟨hx, hnB⟩ => ⟨hx, not_not.mp ((rb_adj_iff_not hRB hcross (hARows hx) (hTL hy)).not.mp hnB)⟩⟩
        rw [hEq]; exact hAT y hy
  · exfalso
    exact hnoR (bip_cycle_to_cycleGraph (t := 6) (by decide)
      (hdisj.symm.mono_left (hS6sub.trans hT7Rows)) hcycR)

/-! ## Section 3: Maximizing Quartets & Exterior Pairs (Paper §11.4 §2) -/

/-- Enlarged admissible support `(T, S)` on `(Labs, Rows)`:
    `T ⊆ Labs` (`|T| = 4`), `S ⊆ Rows` (`|S| = 3`), every support row misses `≤ 1` of `T` in `R`
    and `≤ 1` of `Labs \ T` in `B` (equivalently has `≤ 1` `R`-contact in `Labs \ T`), and every label
    misses `≤ 1` support row in its designated colour. -/
private def IsAdmissible [DecidableEq V] (R : SimpleGraph V) (Labs Rows T S : Finset V) : Prop :=
  T ⊆ Labs ∧ T.card = 4 ∧ S ⊆ Rows ∧ S.card = 3 ∧
  (∀ x ∈ S, (T.filter fun y => ¬ R.Adj x y).card ≤ 1 ∧ ((Labs \ T).filter (R.Adj x)).card ≤ 1) ∧
  (∀ y ∈ T, (S.filter fun x => ¬ R.Adj x y).card ≤ 1) ∧
  (∀ y ∈ Labs \ T, (S.filter fun x => R.Adj x y).card ≤ 1)

/-- Truncated quartet score `∑ x ∈ Rows, max(0, 4 - |X_x| - |Y_x|)`. -/
private def quartetScore [DecidableEq V] (R : SimpleGraph V) (Labs Rows T : Finset V) : ℕ :=
  ∑ x ∈ Rows, (4 - ((T.filter fun y => ¬ R.Adj x y).card + ((Labs \ T).filter (R.Adj x)).card))

/-- Middle row set `M = {x ∈ Rows : |I_x| ≥ 2 ∧ |J_x| ≥ 2}` (equivalently `|X_x| ≤ 2 ∧ |Y_x| ≤ 2`). -/
private def quartetM [DecidableEq V] (R : SimpleGraph V) (Labs Rows T : Finset V) : Finset V :=
  Rows.filter fun x => 2 ≤ (T.filter (R.Adj x)).card ∧ 2 ≤ ((Labs \ T).filter fun y => ¬ R.Adj x y).card

private lemma isAdmissible_swap [DecidableEq V] {R B : SimpleGraph V} (hRB : Disjoint R B)
    {Labs Rows T S : Finset V} (hLabs : Labs.card = 8)
    (hcross : ∀ a ∈ Labs, ∀ r ∈ Rows, R.Adj a r ∨ B.Adj a r)
    (hAdm : IsAdmissible R Labs Rows T S) :
    IsAdmissible B Labs Rows (Labs \ T) S := by
  have ⟨hTL, hT4, hSR, hS3, hSrow, hST, hSV⟩ := hAdm
  refine ⟨sdiff_subset, by rw [card_sdiff_of_subset hTL, hLabs, hT4], hSR, hS3, ?_, ?_, ?_⟩
  · intro x hx
    have h1 : (Labs \ T).filter (fun y => ¬ B.Adj x y) = (Labs \ T).filter (R.Adj x) := by
      ext y; simp only [mem_filter]
      exact ⟨fun ⟨hy, hnB⟩ => ⟨hy, not_not.mp ((rb_adj_iff_not hRB hcross (hSR hx) (mem_sdiff.mp hy).1).not.mp hnB)⟩,
        fun ⟨hy, hR⟩ => ⟨hy, fun hB => SimpleGraph.disjoint_left.mp hRB x y hR hB⟩⟩
    have h2 : (Labs \ (Labs \ T)).filter (B.Adj x) = T.filter fun y => ¬ R.Adj x y := by
      rw [Finset.sdiff_sdiff_eq_self hTL]
      ext y; simp only [mem_filter]
      exact ⟨fun ⟨hy, hB⟩ => ⟨hy, (rb_adj_iff_not hRB hcross (hSR hx) (hTL hy)).mp hB⟩,
        fun ⟨hy, hnR⟩ => ⟨hy, (rb_adj_iff_not hRB hcross (hSR hx) (hTL hy)).mpr hnR⟩⟩
    rw [h1, h2]; exact ⟨(hSrow x hx).2, (hSrow x hx).1⟩
  · intro y hy
    have hEq : S.filter (fun x => ¬ B.Adj x y) = S.filter fun x => R.Adj x y := by
      ext x; simp only [mem_filter]
      exact ⟨fun ⟨hx, hnB⟩ => ⟨hx, not_not.mp ((rb_adj_iff_not hRB hcross (hSR hx) (mem_sdiff.mp hy).1).not.mp hnB)⟩,
        fun ⟨hx, hR⟩ => ⟨hx, fun hB => SimpleGraph.disjoint_left.mp hRB x y hR hB⟩⟩
    rw [hEq]; exact hSV y hy
  · intro y hy
    rw [Finset.sdiff_sdiff_eq_self hTL] at hy
    have hEq : S.filter (fun x => B.Adj x y) = S.filter fun x => ¬ R.Adj x y := by
      ext x; simp only [mem_filter]
      exact ⟨fun ⟨hx, hB⟩ => ⟨hx, (rb_adj_iff_not hRB hcross (hSR hx) (hTL hy)).mp hB⟩,
        fun ⟨hx, hnR⟩ => ⟨hx, (rb_adj_iff_not hRB hcross (hSR hx) (hTL hy)).mpr hnR⟩⟩
    rw [hEq]; exact hST y hy

private lemma quartetScore_swap [DecidableEq V] {R B : SimpleGraph V} (hRB : Disjoint R B)
    {Labs Rows T : Finset V} (hTL : T ⊆ Labs)
    (hcross : ∀ a ∈ Labs, ∀ r ∈ Rows, R.Adj a r ∨ B.Adj a r) :
    quartetScore B Labs Rows (Labs \ T) = quartetScore R Labs Rows T := by
  unfold quartetScore
  refine Finset.sum_congr rfl fun x hx => ?_
  have h1 : (Labs \ T).filter (fun y => ¬ B.Adj x y) = (Labs \ T).filter (R.Adj x) := by
    ext y; simp only [mem_filter]
    exact ⟨fun ⟨hy, hnB⟩ => ⟨hy, not_not.mp ((rb_adj_iff_not hRB hcross hx (mem_sdiff.mp hy).1).not.mp hnB)⟩,
      fun ⟨hy, hR⟩ => ⟨hy, fun hB => SimpleGraph.disjoint_left.mp hRB x y hR hB⟩⟩
  have h2 : (Labs \ (Labs \ T)).filter (B.Adj x) = T.filter fun y => ¬ R.Adj x y := by
    rw [Finset.sdiff_sdiff_eq_self hTL]
    ext y; simp only [mem_filter]
    exact ⟨fun ⟨hy, hB⟩ => ⟨hy, (rb_adj_iff_not hRB hcross hx (hTL hy)).mp hB⟩,
      fun ⟨hy, hnR⟩ => ⟨hy, (rb_adj_iff_not hRB hcross hx (hTL hy)).mpr hnR⟩⟩
  rw [h1, h2, Nat.add_comm]

private lemma quartetM_swap [DecidableEq V] {R B : SimpleGraph V} (hRB : Disjoint R B)
    {Labs Rows T : Finset V} (hTL : T ⊆ Labs)
    (hcross : ∀ a ∈ Labs, ∀ r ∈ Rows, R.Adj a r ∨ B.Adj a r) :
    quartetM B Labs Rows (Labs \ T) = quartetM R Labs Rows T := by
  ext x; simp only [quartetM, mem_filter]
  constructor <;> rintro ⟨hx, h1, h2⟩ <;> refine ⟨hx, ?_, ?_⟩
  · rw [Finset.sdiff_sdiff_eq_self hTL] at h2
    have hEq : T.filter (R.Adj x) = T.filter fun y => ¬ B.Adj x y := by
      ext y; simp only [mem_filter]
      exact ⟨fun ⟨hy, hR⟩ => ⟨hy, fun hB => SimpleGraph.disjoint_left.mp hRB x y hR hB⟩,
        fun ⟨hy, hnB⟩ => ⟨hy, not_not.mp ((rb_adj_iff_not hRB hcross hx (hTL hy)).not.mp hnB)⟩⟩
    rw [hEq]; exact h2
  · have hEq : (Labs \ T).filter (fun y => ¬ R.Adj x y) = (Labs \ T).filter (B.Adj x) := by
      ext y; simp only [mem_filter]
      exact ⟨fun ⟨hy, hnR⟩ => ⟨hy, (rb_adj_iff_not hRB hcross hx (mem_sdiff.mp hy).1).mpr hnR⟩,
        fun ⟨hy, hB⟩ => ⟨hy, (rb_adj_iff_not hRB hcross hx (mem_sdiff.mp hy).1).mp hB⟩⟩
    rw [hEq]; exact h1
  · have hEq : (Labs \ T).filter (B.Adj x) = (Labs \ T).filter fun y => ¬ R.Adj x y := by
      ext y; simp only [mem_filter]
      exact ⟨fun ⟨hy, hB⟩ => ⟨hy, (rb_adj_iff_not hRB hcross hx (mem_sdiff.mp hy).1).mp hB⟩,
        fun ⟨hy, hnR⟩ => ⟨hy, (rb_adj_iff_not hRB hcross hx (mem_sdiff.mp hy).1).mpr hnR⟩⟩
    rw [hEq]; exact h2
  · rw [Finset.sdiff_sdiff_eq_self hTL]
    have hEq : T.filter (fun y => ¬ B.Adj x y) = T.filter (R.Adj x) := by
      ext y; simp only [mem_filter]
      exact ⟨fun ⟨hy, hnB⟩ => ⟨hy, not_not.mp ((rb_adj_iff_not hRB hcross hx (hTL hy)).not.mp hnB)⟩,
        fun ⟨hy, hR⟩ => ⟨hy, fun hB => SimpleGraph.disjoint_left.mp hRB x y hR hB⟩⟩
    rw [hEq]; exact h1

private lemma support_sub_quartetM [DecidableEq V] {R : SimpleGraph V}
    {Labs Rows T S : Finset V} (hLabs : Labs.card = 8)
    (hAdm : IsAdmissible R Labs Rows T S) :
    S ⊆ quartetM R Labs Rows T := by
  obtain ⟨hTL, hT4, hSR, _, hSrow, _, _⟩ := hAdm
  intro x hx
  have hV4 : (Labs \ T).card = 4 := by rw [card_sdiff_of_subset hTL, hLabs, hT4]
  have h1 := card_filter_add_neg T (R.Adj x)
  have h2 := card_filter_add_neg (Labs \ T) (R.Adj x)
  have hsr := hSrow x hx
  exact mem_filter.mpr ⟨hSR hx, by omega, by omega⟩

private lemma exists_max_admissible [DecidableEq V] {R : SimpleGraph V}
    {Labs Rows : Finset V} (hsupp : HasSupportingTriple Rows Labs R.Adj) :
    ∃ T S : Finset V, IsAdmissible R Labs Rows T S ∧
      ∀ T' S' : Finset V, IsAdmissible R Labs Rows T' S' →
        quartetScore R Labs Rows T' ≤ quartetScore R Labs Rows T := by
  let Cands : Finset (Finset V) := Labs.powerset.filter fun T => ∃ S, IsAdmissible R Labs Rows T S
  have hne : Cands.Nonempty := by
    obtain ⟨T0, hTL, hT4, A0, hAR, hA3, hArow, hAT, hAL⟩ := hsupp
    exact ⟨T0, mem_filter.mpr ⟨mem_powerset.mpr hTL, A0, hTL, hT4, hAR, hA3, hArow, hAT, hAL⟩⟩
  obtain ⟨T, hTC, hTmax⟩ := Finset.exists_max_image Cands (quartetScore R Labs Rows) hne
  obtain ⟨S, hAdm⟩ := (mem_filter.mp hTC).2
  exact ⟨T, S, hAdm, fun T' S' hAdm' =>
    hTmax T' (mem_filter.mpr ⟨mem_powerset.mpr hAdm'.1, S', hAdm'⟩)⟩

/-- **Support Path Lemma (Paper §11.4 §2):**
    Any two distinct labels `t1 ≠ t2 ∈ T` are joined by a 6-edge alternating path in `G`
    spanning all 4 labels of `T` and all 3 rows of `S`. -/
private lemma support_path6 [DecidableEq V] {G : SimpleGraph V}
    {S T : Finset V} (hS3 : S.card = 3) (hT4 : T.card = 4)
    (hSrow : ∀ x ∈ S, (T.filter fun y => ¬ G.Adj x y).card ≤ 1)
    (hScol : ∀ y ∈ T, (S.filter fun x => ¬ G.Adj x y).card ≤ 1)
    {t1 t2 : V} (ht1 : t1 ∈ T) (ht2 : t2 ∈ T) (h12 : t1 ≠ t2) :
    HasBipPath (fun (x : S) (y : T) => G.Adj x.1 y.1) 3 ⟨t1, ht1⟩ ⟨t2, ht2⟩ :=
  bipPath_of_deg_ge_m_and_2 (m := 3) (by decide) hS3 hT4
    (fun x hx => by have := card_filter_add_neg T (fun y => G.Adj x y); have := hSrow x hx; omega)
    (fun y hy => by have := card_filter_add_neg S (fun x => G.Adj x y); have := hScol y hy; omega)
    ht1 ht2 h12

/-- **Two-Gap Support Lemma (Paper §11.4 §2):**
    Any two distinct unordered label pairs `{a1, b1} ≠ {a2, b2}` in `T` can be filled by
    two distinct rows `s1 ≠ s2 ∈ S`. -/
private lemma support_two_gaps [DecidableEq V] {G : SimpleGraph V}
    {S T : Finset V} (hS3 : S.card = 3)
    (hSrow : ∀ x ∈ S, (T.filter fun y => ¬ G.Adj x y).card ≤ 1)
    (hScol : ∀ y ∈ T, (S.filter fun x => ¬ G.Adj x y).card ≤ 1)
    {a1 b1 a2 b2 : V} (ha1 : a1 ∈ T) (hb1 : b1 ∈ T) (ha2 : a2 ∈ T) (hb2 : b2 ∈ T)
    (h1 : a1 ≠ b1) (h2 : a2 ≠ b2) (hne : ({a1, b1} : Finset V) ≠ {a2, b2}) :
    ∃ s1 ∈ S, ∃ s2 ∈ S, s1 ≠ s2 ∧ G.Adj s1 a1 ∧ G.Adj s1 b1 ∧ G.Adj s2 a2 ∧ G.Adj s2 b2 := by
  let S1 := S.filter fun s => G.Adj s a1 ∧ G.Adj s b1
  let S2 := S.filter fun s => G.Adj s a2 ∧ G.Adj s b2
  have hS_pos : ∀ a ∈ T, ∀ b ∈ T, 1 ≤ (S.filter fun s => G.Adj s a ∧ G.Adj s b).card := by
    intro a ha b hb
    have hcov : S ⊆ (S.filter fun s => G.Adj s a ∧ G.Adj s b) ∪
        (S.filter fun s => ¬ G.Adj s a) ∪ (S.filter fun s => ¬ G.Adj s b) := fun s hs => by
      by_cases hA : G.Adj s a
      · by_cases hB : G.Adj s b
        · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hs, hA, hB⟩))
        · exact mem_union_right _ (mem_filter.mpr ⟨hs, hB⟩)
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hs, hA⟩))
    have hle := (card_le_card hcov).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
    have hca := hScol a ha; have hcb := hScol b hb; omega
  have hS1pos : 1 ≤ S1.card := hS_pos a1 ha1 b1 hb1
  have hS2pos : 1 ≤ S2.card := hS_pos a2 ha2 b2 hb2
  by_contra hno
  push Not at hno
  obtain ⟨s0, hs01⟩ := Finset.card_pos.mp (by omega : 0 < S1.card)
  obtain ⟨s0', hs02⟩ := Finset.card_pos.mp (by omega : 0 < S2.card)
  have hEq0 : s0 = s0' := by
    by_contra hne0
    exact hno s0 (mem_filter.mp hs01).1 s0' (mem_filter.mp hs02).1 hne0
      (mem_filter.mp hs01).2.1 (mem_filter.mp hs01).2.2 (mem_filter.mp hs02).2.1 (mem_filter.mp hs02).2.2
  subst hEq0
  have hS1_eq : S1 ⊆ {s0} := fun s hs => mem_singleton.mpr (by
    by_contra hne0
    exact hno s (mem_filter.mp hs).1 s0 (mem_filter.mp hs02).1 hne0
      (mem_filter.mp hs).2.1 (mem_filter.mp hs).2.2 (mem_filter.mp hs02).2.1 (mem_filter.mp hs02).2.2)
  have hS2_eq : S2 ⊆ {s0} := fun s hs => mem_singleton.mpr (by
    by_contra hne0
    exact hno s0 (mem_filter.mp hs01).1 s (mem_filter.mp hs).1 (Ne.symm hne0)
      (mem_filter.mp hs01).2.1 (mem_filter.mp hs01).2.2 (mem_filter.mp hs).2.1 (mem_filter.mp hs).2.2)
  have hs0S : s0 ∈ S := (mem_filter.mp hs01).1
  obtain ⟨x1, hx1, x2, hx2, hx12⟩ := exists_two_of_card_ge2 (by rw [card_erase_of_mem hs0S, hS3] : 2 ≤ (S.erase s0).card)
  -- Each `x ∈ S.erase s0` misses a common label `c ∈ {a1, b1} ∩ {a2, b2}`!
  have hmiss_common : ∀ x ∈ S.erase s0, ∃ c ∈ ({a1, b1} : Finset V) ∩ {a2, b2}, ¬ G.Adj x c := by
    intro x hx
    have hxS := (mem_erase.mp hx).2; have hxs0 := (mem_erase.mp hx).1
    have hnot1 : ¬ (G.Adj x a1 ∧ G.Adj x b1) := fun h => hxs0 (mem_singleton.mp (hS1_eq (mem_filter.mpr ⟨hxS, h⟩)))
    have hnot2 : ¬ (G.Adj x a2 ∧ G.Adj x b2) := fun h => hxs0 (mem_singleton.mp (hS2_eq (mem_filter.mpr ⟨hxS, h⟩)))
    have hex1 : ∃ c1 ∈ ({a1, b1} : Finset V), ¬ G.Adj x c1 := by
      by_cases hA : G.Adj x a1
      · exact ⟨b1, by simp, fun hB => hnot1 ⟨hA, hB⟩⟩
      · exact ⟨a1, by simp, hA⟩
    have hex2 : ∃ c2 ∈ ({a2, b2} : Finset V), ¬ G.Adj x c2 := by
      by_cases hA : G.Adj x a2
      · exact ⟨b2, by simp, fun hB => hnot2 ⟨hA, hB⟩⟩
      · exact ⟨a2, by simp, hA⟩
    obtain ⟨c1, hc1, hnc1⟩ := hex1
    obtain ⟨c2, hc2, hnc2⟩ := hex2
    have hc1T : c1 ∈ T := by simp only [mem_insert, mem_singleton] at hc1; rcases hc1 with rfl | rfl <;> assumption
    have hc2T : c2 ∈ T := by simp only [mem_insert, mem_singleton] at hc2; rcases hc2 with rfl | rfl <;> assumption
    have hc12 : c1 = c2 := by
      by_contra hne_c
      have hsub : ({c1, c2} : Finset V) ⊆ T.filter fun y => ¬ G.Adj x y := by
        intro y hy; simp only [mem_insert, mem_singleton] at hy
        rcases hy with rfl | rfl <;> exact mem_filter.mpr ⟨by assumption, by assumption⟩
      have h2' := (by rw [card_pair hne_c] : 2 ≤ ({c1, c2} : Finset V).card).trans (card_le_card hsub)
      have := hSrow x hxS; omega
    subst hc12
    exact ⟨c1, mem_inter.mpr ⟨hc1, hc2⟩, hnc1⟩
  obtain ⟨c1, hc1, hnc1⟩ := hmiss_common x1 hx1
  obtain ⟨c2, hc2, hnc2⟩ := hmiss_common x2 hx2
  have hinter_le1 : (({a1, b1} : Finset V) ∩ {a2, b2}).card ≤ 1 := by
    by_contra hgt1
    have h2l : ({a1, b1} : Finset V).card = 2 := card_pair h1
    have h2r : ({a2, b2} : Finset V).card = 2 := card_pair h2
    have hle1 : (({a1, b1} : Finset V) ∩ {a2, b2}).card ≤ 2 := (card_le_card inter_subset_left).trans (by omega)
    exact hne ((Finset.eq_of_subset_of_card_le inter_subset_left (by omega)).symm.trans
      (Finset.eq_of_subset_of_card_le inter_subset_right (by omega)))
  have hc12 : c1 = c2 := by
    by_contra hne_c
    have hsub : ({c1, c2} : Finset V) ⊆ ({a1, b1} : Finset V) ∩ {a2, b2} := by
      intro y hy; simp only [mem_insert, mem_singleton] at hy; rcases hy with rfl | rfl <;> assumption
    have := (by rw [card_pair hne_c] : 2 ≤ ({c1, c2} : Finset V).card).trans (card_le_card hsub); omega
  subst hc12
  have hc1T : c1 ∈ T := by
    have hm := (mem_inter.mp hc1).1; simp only [mem_insert, mem_singleton] at hm
    rcases hm with rfl | rfl <;> assumption
  have hsub2 : ({x1, x2} : Finset V) ⊆ S.filter fun x => ¬ G.Adj x c1 := by
    intro x hx; simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact mem_filter.mpr ⟨(mem_erase.mp hx1).2, hnc1⟩
    · exact mem_filter.mpr ⟨(mem_erase.mp hx2).2, hnc2⟩
  have h2' := (by rw [card_pair hx12] : 2 ≤ ({x1, x2} : Finset V).card).trans (card_le_card hsub2)
  have := hScol c1 hc1T; omega

/-- **Exterior-Pair Incident Case (Paper §11.4 §2):**
    Two distinct exterior vertices `w1 ≠ w2 ∈ Labs \ T` cannot supply incident pairs `(x1, x2)` and
    `(x2, x3)` inside `Rows \ S` when `x1, x3` each see `≥ 2` of `T` in `G`. -/
private lemma exterior_pair_incident [DecidableEq V] {G : SimpleGraph V}
    {Labs Rows T S : Finset V} (hdisj : Disjoint Labs Rows)
    (hTL : T ⊆ Labs) (hT4 : T.card = 4) (hSR : S ⊆ Rows) (hS3 : S.card = 3)
    (hSrow : ∀ x ∈ S, (T.filter fun y => ¬ G.Adj x y).card ≤ 1)
    (hScol : ∀ y ∈ T, (S.filter fun x => ¬ G.Adj x y).card ≤ 1)
    {x1 x2 x3 w1 w2 : V}
    (hx1R : x1 ∈ Rows) (hx2R : x2 ∈ Rows) (hx3R : x3 ∈ Rows)
    (hx1S : x1 ∉ S) (hx2S : x2 ∉ S) (hx3S : x3 ∉ S)
    (h12 : x1 ≠ x2) (h13 : x1 ≠ x3) (h23 : x2 ≠ x3)
    (hdeg1 : 2 ≤ (T.filter (G.Adj x1)).card) (hdeg3 : 2 ≤ (T.filter (G.Adj x3)).card)
    (hw1L : w1 ∈ Labs) (hw2L : w2 ∈ Labs) (hw1T : w1 ∉ T) (hw2T : w2 ∉ T) (hw12 : w1 ≠ w2)
    (he1 : G.Adj w1 x1) (he2 : G.Adj w1 x2) (he3 : G.Adj w2 x2) (he4 : G.Adj w2 x3) :
    cycleGraph 12 ⊑ G := by
  obtain ⟨t1, ht1f⟩ := Finset.card_pos.mp (by omega : 0 < (T.filter (G.Adj x1)).card)
  have ht1T := (mem_filter.mp ht1f).1; have hx1t1 := (mem_filter.mp ht1f).2
  have ht2pos : 0 < ((T.filter (G.Adj x3)).erase t1).card := by
    have := Finset.pred_card_le_card_erase (s := T.filter (G.Adj x3)) (a := t1); omega
  obtain ⟨t2, ht2e⟩ := Finset.card_pos.mp ht2pos
  have ht21 := (mem_erase.mp ht2e).1
  have ht2T := (mem_filter.mp (mem_erase.mp ht2e).2).1
  have hx3t2 := (mem_filter.mp (mem_erase.mp ht2e).2).2
  obtain ⟨xs, ys, hxs, hys, hy0, hy3, hadj⟩ := support_path6 hS3 hT4 hSrow hScol ht1T ht2T ht21.symm
  let cyc : Fin 12 → V := fun i =>
    match i.val with
    | 0 => x1 | 1 => (ys 0).1 | 2 => (xs 0).1 | 3 => (ys 1).1
    | 4 => (xs 1).1 | 5 => (ys 2).1 | 6 => (xs 2).1 | 7 => (ys 3).1
    | 8 => x3 | 9 => w2 | 10 => x2 | _ => w1
  have hcyc_inj : Function.Injective cyc := by
    let X3 : Finset V := {x1, x2, x3}
    let W2 : Finset V := {w1, w2}
    let Simg : Finset V := univ.image (Subtype.val ∘ xs)
    let Timg : Finset V := univ.image (Subtype.val ∘ ys)
    have hX3c : X3.card = 3 := by rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton] <;> simp [h12, h13, h23]
    have hW2c : W2.card = 2 := card_pair hw12
    have hSimg_c : Simg.card = 3 := by
      rw [card_image_of_injective _ (Subtype.val_injective.comp hxs), card_univ, Fintype.card_fin]
    have hTimg_c : Timg.card = 4 := by
      rw [card_image_of_injective _ (Subtype.val_injective.comp hys), card_univ, Fintype.card_fin]
    have hSimg_sub : Simg ⊆ S := image_subset_iff.mpr fun i _ => (xs i).2
    have hTimg_sub : Timg ⊆ T := image_subset_iff.mpr fun i _ => (ys i).2
    have hX3sub : X3 ⊆ Rows := by intro z hz; simp only [X3, mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl | rfl <;> assumption
    have hW2sub : W2 ⊆ Labs := by intro z hz; simp only [W2, mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption
    have hdXS : Disjoint X3 Simg := Finset.disjoint_left.mpr fun z h1 h2 => by
      have hzS := hSimg_sub h2; simp only [X3, mem_insert, mem_singleton] at h1
      rcases h1 with rfl | rfl | rfl <;> contradiction
    have hdWT : Disjoint W2 Timg := Finset.disjoint_left.mpr fun z h1 h2 => by
      have hzT := hTimg_sub h2; simp only [W2, mem_insert, mem_singleton] at h1
      rcases h1 with rfl | rfl <;> contradiction
    have hdRL : Disjoint (X3 ∪ Simg) (W2 ∪ Timg) := Finset.disjoint_left.mpr fun z h1 h2 => by
      have hzR : z ∈ Rows := by rcases mem_union.mp h1 with h | h; exact hX3sub h; exact hSR (hSimg_sub h)
      have hzL : z ∈ Labs := by rcases mem_union.mp h2 with h | h; exact hW2sub h; exact hTL (hTimg_sub h)
      exact Finset.disjoint_left.mp hdisj hzL hzR
    refine injective_of_subset_image cyc ((X3 ∪ Simg) ∪ (W2 ∪ Timg)) ?_ ?_
    · rw [card_union_of_disjoint hdRL, card_union_of_disjoint hdXS, card_union_of_disjoint hdWT, hX3c, hSimg_c, hW2c, hTimg_c]
    · intro z hz
      rcases mem_union.mp hz with hR | hL
      · rcases mem_union.mp hR with hX | hS
        · simp only [X3, mem_insert, mem_singleton] at hX
          rcases hX with rfl | rfl | rfl
          · exact mem_image.mpr ⟨0, mem_univ _, rfl⟩
          · exact mem_image.mpr ⟨10, mem_univ _, rfl⟩
          · exact mem_image.mpr ⟨8, mem_univ _, rfl⟩
        · obtain ⟨k, _, rfl⟩ := mem_image.mp hS
          fin_cases k
          · exact mem_image.mpr ⟨2, mem_univ _, rfl⟩
          · exact mem_image.mpr ⟨4, mem_univ _, rfl⟩
          · exact mem_image.mpr ⟨6, mem_univ _, rfl⟩
      · rcases mem_union.mp hL with hW | hT
        · simp only [W2, mem_insert, mem_singleton] at hW
          rcases hW with rfl | rfl
          · exact mem_image.mpr ⟨11, mem_univ _, rfl⟩
          · exact mem_image.mpr ⟨9, mem_univ _, rfl⟩
        · obtain ⟨k, _, rfl⟩ := mem_image.mp hT
          fin_cases k
          · exact mem_image.mpr ⟨1, mem_univ _, rfl⟩
          · exact mem_image.mpr ⟨3, mem_univ _, rfl⟩
          · exact mem_image.mpr ⟨5, mem_univ _, rfl⟩
          · exact mem_image.mpr ⟨7, mem_univ _, rfl⟩
  refine (cycle_copy_iff_mod (L := 12) (by decide) G).mpr ⟨cyc, hcyc_inj, fun i => ?_⟩
  have hy0v : (ys 0).1 = t1 := congrArg Subtype.val hy0
  have hy3v : (ys 3).1 = t2 := congrArg Subtype.val hy3
  fin_cases i
  · change G.Adj x1 (ys 0).1; rw [hy0v]; exact hx1t1
  · exact (hadj 0).1.symm
  · exact (hadj 0).2
  · exact (hadj 1).1.symm
  · exact (hadj 1).2
  · exact (hadj 2).1.symm
  · exact (hadj 2).2
  · change G.Adj (ys 3).1 x3; rw [hy3v]; exact hx3t2.symm
  · exact he4.symm
  · exact he3
  · exact he2.symm
  · exact he1

/-- **Exterior-Pair Theorem (Paper §11.4 §2):**
    On `M \ S`, two different labels `q1 ≠ q2 ∈ Labs \ T` cannot supply different unordered red row
    pairs `{u1, u2} ≠ {v1, v2}` under avoidance of `C_{12}` in both `R` and `B`. -/
private theorem exterior_pair_thm [DecidableEq V] {R B : SimpleGraph V} (hRB : Disjoint R B)
    {Labs Rows T S : Finset V} (hLabs : Labs.card = 8) (hdisj : Disjoint Labs Rows)
    (hcross : ∀ a ∈ Labs, ∀ r ∈ Rows, R.Adj a r ∨ B.Adj a r)
    (hAdm : IsAdmissible R Labs Rows T S)
    (hnoR : ¬ (cycleGraph 12 ⊑ R)) (hnoB : ¬ (cycleGraph 12 ⊑ B))
    {q1 q2 u1 u2 v1 v2 : V}
    (hq1 : q1 ∈ Labs \ T) (hq2 : q2 ∈ Labs \ T) (hq12 : q1 ≠ q2)
    (hu1 : u1 ∈ quartetM R Labs Rows T \ S) (hu2 : u2 ∈ quartetM R Labs Rows T \ S)
    (hv1 : v1 ∈ quartetM R Labs Rows T \ S) (hv2 : v2 ∈ quartetM R Labs Rows T \ S)
    (hu12 : u1 ≠ u2) (hv12 : v1 ≠ v2) (hne : ({u1, u2} : Finset V) ≠ {v1, v2})
    (h11 : R.Adj q1 u1) (h12 : R.Adj q1 u2) (h21 : R.Adj q2 v1) (h22 : R.Adj q2 v2) :
    False := by
  have ⟨hTL, hT4, hSR, hS3, hSrow, hST, hSV⟩ := hAdm
  have hM_sub : quartetM R Labs Rows T ⊆ Rows := filter_subset _ _
  have hM_degR : ∀ x ∈ quartetM R Labs Rows T \ S, 2 ≤ (T.filter (R.Adj x)).card :=
    fun x hx => (mem_filter.mp (mem_sdiff.mp hx).1).2.1
  -- Incident helper: if pairs share a vertex, apply `exterior_pair_incident` in `R`!
  have hinc : ∀ x1 x2 x3 : V, x1 ∈ quartetM R Labs Rows T \ S → x2 ∈ quartetM R Labs Rows T \ S →
      x3 ∈ quartetM R Labs Rows T \ S → x1 ≠ x2 → x1 ≠ x3 → x2 ≠ x3 →
      R.Adj q1 x1 → R.Adj q1 x2 → R.Adj q2 x2 → R.Adj q2 x3 → False := by
    intro x1 x2 x3 h1 h2 h3 n12 n13 n23 e1 e2 e3 e4
    exact hnoR (exterior_pair_incident hdisj hTL hT4 hSR hS3 (fun x hx => (hSrow x hx).1) hST
      (hM_sub (mem_sdiff.mp h1).1) (hM_sub (mem_sdiff.mp h2).1) (hM_sub (mem_sdiff.mp h3).1)
      (mem_sdiff.mp h1).2 (mem_sdiff.mp h2).2 (mem_sdiff.mp h3).2
      n12 n13 n23 (hM_degR x1 h1) (hM_degR x3 h3)
      (mem_sdiff.mp hq1).1 (mem_sdiff.mp hq2).1 (mem_sdiff.mp hq1).2 (mem_sdiff.mp hq2).2 hq12
      e1 e2 e3 e4)
  by_cases h1v1 : u1 = v1
  · subst h1v1
    have hu2v2 : u2 ≠ v2 := fun h => hne (by rw [h])
    exact hinc u2 u1 v2 hu2 hu1 hv2 hu12.symm hu2v2 hv12 h12 h11 h21 h22
  · by_cases h1v2 : u1 = v2
    · subst h1v2
      have hu2v1 : u2 ≠ v1 := fun h => hne (by rw [h, Finset.pair_comm])
      exact hinc u2 u1 v1 hu2 hu1 hv1 hu12.symm hu2v1 hv12.symm h12 h11 h22 h21
    · by_cases h2v1 : u2 = v1
      · subst h2v1
        exact hinc u1 u2 v2 hu1 hu2 hv2 hu12 h1v2 hv12 h11 h12 h21 h22
      · by_cases h2v2 : u2 = v2
        · subst h2v2
          exact hinc u1 u2 v1 hu1 hu2 hv1 hu12 h1v1 hv12.symm h11 h12 h22 h21
        · -- Disjoint pairs: `u1, u2, v1, v2` are pairwise distinct!
          -- Template A: 4 distinct red representatives `t0 ∈ I u1, t1 ∈ I u2, t2 ∈ I v1, t3 ∈ I v2`.
          have hTmplA : ∀ t0 t1 t2 t3 : V, t0 ∈ T → t1 ∈ T → t2 ∈ T → t3 ∈ T →
              t0 ≠ t1 → t0 ≠ t2 → t0 ≠ t3 → t1 ≠ t2 → t1 ≠ t3 → t2 ≠ t3 →
              R.Adj u1 t0 → R.Adj u2 t1 → R.Adj v1 t2 → R.Adj v2 t3 → False := by
            intro t0 t1 t2 t3 ht0 ht1 ht2 ht3 n01 n02 n03 n12 n13 n23 e0 e1 e2 e3
            have hne_g : ({t0, t2} : Finset V) ≠ {t1, t3} := fun hE => by
              have hm : t0 ∈ ({t1, t3} : Finset V) := hE ▸ mem_insert_self t0 {t2}
              simp only [mem_insert, mem_singleton] at hm; rcases hm with h | h <;> contradiction
            obtain ⟨s1, hs1, s2, hs2, hs12, h10, h12', h21', h23'⟩ :=
              support_two_gaps hS3 (fun x hx => (hSrow x hx).1) hST ht0 ht2 ht1 ht3 n02 n13 hne_g
            let cyc : Fin 12 → V := fun i =>
              match i.val with
              | 0 => u1 | 1 => q1 | 2 => u2 | 3 => t1 | 4 => s2 | 5 => t3
              | 6 => v2 | 7 => q2 | 8 => v1 | 9 => t2 | 10 => s1 | _ => t0
            have hcyc_inj : Function.Injective cyc := by
              let R4 : Finset V := {u1, u2, v1, v2}
              let S2 : Finset V := {s1, s2}
              let T4 : Finset V := {t0, t1, t2, t3}
              let Q2 : Finset V := {q1, q2}
              have hR4c : R4.card = 4 := by
                rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton] <;>
                  simp [hu12, h1v1, h1v2, h2v1, h2v2, hv12]
              have hS2c : S2.card = 2 := card_pair hs12
              have hT4c : T4.card = 4 := by
                rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton] <;>
                  simp [n01, n02, n03, n12, n13, n23]
              have hQ2c : Q2.card = 2 := card_pair hq12
              have hdRS : Disjoint R4 S2 := Finset.disjoint_left.mpr fun z h1 h2 => by
                have hzS : z ∈ S := by simp only [S2, mem_insert, mem_singleton] at h2; rcases h2 with rfl | rfl <;> assumption
                simp only [R4, mem_insert, mem_singleton] at h1
                rcases h1 with rfl | rfl | rfl | rfl
                · exact (mem_sdiff.mp hu1).2 hzS
                · exact (mem_sdiff.mp hu2).2 hzS
                · exact (mem_sdiff.mp hv1).2 hzS
                · exact (mem_sdiff.mp hv2).2 hzS
              have hdTQ : Disjoint T4 Q2 := Finset.disjoint_left.mpr fun z h1 h2 => by
                have hzT : z ∈ T := by simp only [T4, mem_insert, mem_singleton] at h1; rcases h1 with rfl | rfl | rfl | rfl <;> assumption
                simp only [Q2, mem_insert, mem_singleton] at h2
                rcases h2 with rfl | rfl
                · exact (mem_sdiff.mp hq1).2 hzT
                · exact (mem_sdiff.mp hq2).2 hzT
              have hdRL : Disjoint (R4 ∪ S2) (T4 ∪ Q2) := Finset.disjoint_left.mpr fun z h1 h2 => by
                have hzR : z ∈ Rows := by
                  rcases mem_union.mp h1 with h | h
                  · simp only [R4, mem_insert, mem_singleton] at h
                    rcases h with rfl | rfl | rfl | rfl <;> exact hM_sub (mem_sdiff.mp ‹_›).1
                  · simp only [S2, mem_insert, mem_singleton] at h; rcases h with rfl | rfl <;> exact hSR ‹_›
                have hzL : z ∈ Labs := by
                  rcases mem_union.mp h2 with h | h
                  · simp only [T4, mem_insert, mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl <;> exact hTL ‹_›
                  · simp only [Q2, mem_insert, mem_singleton] at h; rcases h with rfl | rfl <;> exact (mem_sdiff.mp ‹_›).1
                exact Finset.disjoint_left.mp hdisj hzL hzR
              refine injective_of_subset_image cyc ((R4 ∪ S2) ∪ (T4 ∪ Q2)) ?_ ?_
              · rw [card_union_of_disjoint hdRL, card_union_of_disjoint hdRS, card_union_of_disjoint hdTQ, hR4c, hS2c, hT4c, hQ2c]
              · intro z hz
                rcases mem_union.mp hz with hR | hL
                · rcases mem_union.mp hR with h4 | h2
                  · simp only [R4, mem_insert, mem_singleton] at h4
                    rcases h4 with rfl | rfl | rfl | rfl
                    · exact mem_image.mpr ⟨0, mem_univ _, rfl⟩
                    · exact mem_image.mpr ⟨2, mem_univ _, rfl⟩
                    · exact mem_image.mpr ⟨8, mem_univ _, rfl⟩
                    · exact mem_image.mpr ⟨6, mem_univ _, rfl⟩
                  · simp only [S2, mem_insert, mem_singleton] at h2
                    rcases h2 with rfl | rfl
                    · exact mem_image.mpr ⟨10, mem_univ _, rfl⟩
                    · exact mem_image.mpr ⟨4, mem_univ _, rfl⟩
                · rcases mem_union.mp hL with h4 | h2
                  · simp only [T4, mem_insert, mem_singleton] at h4
                    rcases h4 with rfl | rfl | rfl | rfl
                    · exact mem_image.mpr ⟨11, mem_univ _, rfl⟩
                    · exact mem_image.mpr ⟨3, mem_univ _, rfl⟩
                    · exact mem_image.mpr ⟨9, mem_univ _, rfl⟩
                    · exact mem_image.mpr ⟨5, mem_univ _, rfl⟩
                  · simp only [Q2, mem_insert, mem_singleton] at h2
                    rcases h2 with rfl | rfl
                    · exact mem_image.mpr ⟨1, mem_univ _, rfl⟩
                    · exact mem_image.mpr ⟨7, mem_univ _, rfl⟩
            apply hnoR
            refine (cycle_copy_iff_mod (L := 12) (by decide) R).mpr ⟨cyc, hcyc_inj, fun i => ?_⟩
            fin_cases i
            · exact h11.symm
            · exact h12
            · exact e1
            · exact h21'.symm
            · exact h23'
            · exact e3.symm
            · exact h22.symm
            · exact h21
            · exact e2
            · exact h12'.symm
            · exact h10
            · exact e0.symm
          -- Template B: direct connection via `t0 ∈ I x ∩ I y`, distinct `t1 ∈ I x'`, `t2 ∈ I y'`, 4th `t3 ∈ T`.
          have hTmplB : ∀ x x' y y' qa qb t0 t1 t2 : V,
              x ∈ quartetM R Labs Rows T \ S → x' ∈ quartetM R Labs Rows T \ S →
              y ∈ quartetM R Labs Rows T \ S → y' ∈ quartetM R Labs Rows T \ S →
              x ≠ x' → x ≠ y → x ≠ y' → x' ≠ y → x' ≠ y' → y ≠ y' →
              qa ∈ Labs \ T → qb ∈ Labs \ T → qa ≠ qb →
              R.Adj qa x → R.Adj qa x' → R.Adj qb y → R.Adj qb y' →
              t0 ∈ T → t1 ∈ T → t2 ∈ T → t0 ≠ t1 → t0 ≠ t2 → t1 ≠ t2 →
              R.Adj x t0 → R.Adj y t0 → R.Adj x' t1 → R.Adj y' t2 → False := by
            intro x x' y y' qa qb t0 t1 t2 hx hx' hy hy' n1 n2 n3 n4 n5 n6 hqa hqb hqab ea1 ea2 eb1 eb2
              ht0 ht1 ht2 m01 m02 m12 ex0 ey0 ex1 ey2
            have ht3_pos : 0 < (T \ {t0, t1, t2}).card := by
              have hsub3 : ({t0, t1, t2} : Finset V) ⊆ T := by
                intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl | rfl <;> assumption
              have hc3 : ({t0, t1, t2} : Finset V).card = 3 := by
                rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton] <;> simp [m01, m02, m12]
              rw [card_sdiff_of_subset hsub3, hT4, hc3]; omega
            obtain ⟨t3, ht3s⟩ := Finset.card_pos.mp ht3_pos
            have ht3T := (mem_sdiff.mp ht3s).1
            have ht3n := (mem_sdiff.mp ht3s).2
            simp only [mem_insert, mem_singleton, not_or] at ht3n
            have m03 : t0 ≠ t3 := Ne.symm ht3n.1
            have m13 : t1 ≠ t3 := Ne.symm ht3n.2.1
            have m23 : t2 ≠ t3 := Ne.symm ht3n.2.2
            have hne_g : ({t1, t3} : Finset V) ≠ {t3, t2} := fun hE => by
              have hm : t1 ∈ ({t3, t2} : Finset V) := hE ▸ mem_insert_self t1 {t3}
              simp only [mem_insert, mem_singleton] at hm; rcases hm with h | h <;> contradiction
            obtain ⟨s1, hs1, s2, hs2, hs12, h11', h13', h23', h22'⟩ :=
              support_two_gaps hS3 (fun z hz => (hSrow z hz).1) hST ht1 ht3T ht3T ht2 m13 m23.symm hne_g
            let cyc : Fin 12 → V := fun i =>
              match i.val with
              | 0 => x | 1 => qa | 2 => x' | 3 => t1 | 4 => s1 | 5 => t3
              | 6 => s2 | 7 => t2 | 8 => y' | 9 => qb | 10 => y | _ => t0
            have hcyc_inj : Function.Injective cyc := by
              let R4 : Finset V := {x, x', y, y'}
              let S2 : Finset V := {s1, s2}
              let T4 : Finset V := {t0, t1, t2, t3}
              let Q2 : Finset V := {qa, qb}
              have hR4c : R4.card = 4 := by
                rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton] <;>
                  simp [n1, n2, n3, n4, n5, n6]
              have hS2c : S2.card = 2 := card_pair hs12
              have hT4c : T4.card = 4 := by
                rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton] <;>
                  simp [m01, m02, m03, m12, m13, m23]
              have hQ2c : Q2.card = 2 := card_pair hqab
              have hdRS : Disjoint R4 S2 := Finset.disjoint_left.mpr fun z h1 h2 => by
                have hzS : z ∈ S := by simp only [S2, mem_insert, mem_singleton] at h2; rcases h2 with rfl | rfl <;> assumption
                simp only [R4, mem_insert, mem_singleton] at h1
                rcases h1 with rfl | rfl | rfl | rfl
                · exact (mem_sdiff.mp hx).2 hzS
                · exact (mem_sdiff.mp hx').2 hzS
                · exact (mem_sdiff.mp hy).2 hzS
                · exact (mem_sdiff.mp hy').2 hzS
              have hdTQ : Disjoint T4 Q2 := Finset.disjoint_left.mpr fun z h1 h2 => by
                have hzT : z ∈ T := by simp only [T4, mem_insert, mem_singleton] at h1; rcases h1 with rfl | rfl | rfl | rfl <;> assumption
                simp only [Q2, mem_insert, mem_singleton] at h2
                rcases h2 with rfl | rfl
                · exact (mem_sdiff.mp hqa).2 hzT
                · exact (mem_sdiff.mp hqb).2 hzT
              have hdRL : Disjoint (R4 ∪ S2) (T4 ∪ Q2) := Finset.disjoint_left.mpr fun z h1 h2 => by
                have hzR : z ∈ Rows := by
                  rcases mem_union.mp h1 with h | h
                  · simp only [R4, mem_insert, mem_singleton] at h
                    rcases h with rfl | rfl | rfl | rfl
                    · exact hM_sub (mem_sdiff.mp hx).1
                    · exact hM_sub (mem_sdiff.mp hx').1
                    · exact hM_sub (mem_sdiff.mp hy).1
                    · exact hM_sub (mem_sdiff.mp hy').1
                  · simp only [S2, mem_insert, mem_singleton] at h
                    rcases h with rfl | rfl
                    · exact hSR hs1
                    · exact hSR hs2
                have hzL : z ∈ Labs := by
                  rcases mem_union.mp h2 with h | h
                  · simp only [T4, mem_insert, mem_singleton] at h
                    rcases h with rfl | rfl | rfl | rfl
                    · exact hTL ht0
                    · exact hTL ht1
                    · exact hTL ht2
                    · exact hTL ht3T
                  · simp only [Q2, mem_insert, mem_singleton] at h
                    rcases h with rfl | rfl
                    · exact (mem_sdiff.mp hqa).1
                    · exact (mem_sdiff.mp hqb).1
                exact Finset.disjoint_left.mp hdisj hzL hzR
              refine injective_of_subset_image cyc ((R4 ∪ S2) ∪ (T4 ∪ Q2)) ?_ ?_
              · rw [card_union_of_disjoint hdRL, card_union_of_disjoint hdRS, card_union_of_disjoint hdTQ, hR4c, hS2c, hT4c, hQ2c]
              · intro z hz
                rcases mem_union.mp hz with hR | hL
                · rcases mem_union.mp hR with h4 | h2
                  · simp only [R4, mem_insert, mem_singleton] at h4
                    rcases h4 with rfl | rfl | rfl | rfl
                    · exact mem_image.mpr ⟨0, mem_univ _, rfl⟩
                    · exact mem_image.mpr ⟨2, mem_univ _, rfl⟩
                    · exact mem_image.mpr ⟨10, mem_univ _, rfl⟩
                    · exact mem_image.mpr ⟨8, mem_univ _, rfl⟩
                  · simp only [S2, mem_insert, mem_singleton] at h2
                    rcases h2 with rfl | rfl
                    · exact mem_image.mpr ⟨4, mem_univ _, rfl⟩
                    · exact mem_image.mpr ⟨6, mem_univ _, rfl⟩
                · rcases mem_union.mp hL with h4 | h2
                  · simp only [T4, mem_insert, mem_singleton] at h4
                    rcases h4 with rfl | rfl | rfl | rfl
                    · exact mem_image.mpr ⟨11, mem_univ _, rfl⟩
                    · exact mem_image.mpr ⟨3, mem_univ _, rfl⟩
                    · exact mem_image.mpr ⟨7, mem_univ _, rfl⟩
                    · exact mem_image.mpr ⟨5, mem_univ _, rfl⟩
                  · simp only [Q2, mem_insert, mem_singleton] at h2
                    rcases h2 with rfl | rfl
                    · exact mem_image.mpr ⟨1, mem_univ _, rfl⟩
                    · exact mem_image.mpr ⟨9, mem_univ _, rfl⟩
            apply hnoR
            refine (cycle_copy_iff_mod (L := 12) (by decide) R).mpr ⟨cyc, hcyc_inj, fun i => ?_⟩
            fin_cases i
            · exact ea1.symm
            · exact ea2
            · exact ex1
            · exact h11'.symm
            · exact h13'
            · exact h23'.symm
            · exact h22'
            · exact ey2.symm
            · exact eb2.symm
            · exact eb1
            · exact ey0
            · exact ex0.symm
          -- Helper: exclude 3 sets equal to the same 2-subset `U ⊆ T` (both "all 4" and "exactly 3")!
          let I (r : V) : Finset V := T.filter (R.Adj r)
          have hno_three_U : ∀ (x x' y y' qa qb : V) (U : Finset V),
              x ∈ quartetM R Labs Rows T \ S → x' ∈ quartetM R Labs Rows T \ S →
              y ∈ quartetM R Labs Rows T \ S → y' ∈ quartetM R Labs Rows T \ S →
              x ≠ x' → x ≠ y → x ≠ y' → x' ≠ y → x' ≠ y' → y ≠ y' →
              qa ∈ Labs \ T → qb ∈ Labs \ T → qa ≠ qb →
              R.Adj qa x → R.Adj qa x' → R.Adj qb y → R.Adj qb y' →
              U ⊆ T → U.card = 2 → I x = U → I x' = U → I y = U → False := by
            intro x x' y y' qa qb U hx hx' hy hy' n1 n2 n3 n4 n5 n6 hqa hqb hqab ea1 ea2 eb1 eb2 hUT hU2 hIx hIx' hIy
            by_cases hIy' : I y' = U
            · -- All 4 equal `U` -> both labels of `T \ U` supply incident BLUE pairs on `(x, x', y)`!
              obtain ⟨c1, hc1, c2, hc2, hc12⟩ := exists_two_of_card_ge2 (by rw [card_sdiff_of_subset hUT, hT4, hU2] : 2 ≤ (T \ U).card)
              have hB_to : ∀ r ∈ quartetM R Labs Rows T \ S, I r = U → ∀ c ∈ T \ U, B.Adj c r := by
                intro r hr hIr c hc
                have hnr : ¬ R.Adj r c := fun hR => (mem_sdiff.mp hc).2 (hIr ▸ mem_filter.mpr ⟨(mem_sdiff.mp hc).1, hR⟩)
                exact ((rb_adj_iff_not hRB hcross (hM_sub (mem_sdiff.mp hr).1) (hTL (mem_sdiff.mp hc).1)).mpr hnr).symm
              have hAdmB := isAdmissible_swap hRB hLabs hcross hAdm
              have hM_degB : ∀ r ∈ quartetM R Labs Rows T \ S, 2 ≤ ((Labs \ T).filter (B.Adj r)).card := by
                intro r hr
                have h2 := (mem_filter.mp (mem_sdiff.mp hr).1).2.2
                have hEq : (Labs \ T).filter (B.Adj r) = (Labs \ T).filter fun z => ¬ R.Adj r z := by
                  ext z; simp only [mem_filter]
                  exact ⟨fun ⟨hz, hB⟩ => ⟨hz, (rb_adj_iff_not hRB hcross (hM_sub (mem_sdiff.mp hr).1) (mem_sdiff.mp hz).1).mp hB⟩,
                    fun ⟨hz, hnR⟩ => ⟨hz, (rb_adj_iff_not hRB hcross (hM_sub (mem_sdiff.mp hr).1) (mem_sdiff.mp hz).1).mpr hnR⟩⟩
                rw [hEq]; exact h2
              exact hnoB (exterior_pair_incident hdisj sdiff_subset (by rw [card_sdiff_of_subset hTL, hLabs, hT4])
                hSR hS3 (fun z hz => (hAdmB.2.2.2.2.1 z hz).1) hAdmB.2.2.2.2.2.1
                (hM_sub (mem_sdiff.mp hx).1) (hM_sub (mem_sdiff.mp hx').1) (hM_sub (mem_sdiff.mp hy).1)
                (mem_sdiff.mp hx).2 (mem_sdiff.mp hx').2 (mem_sdiff.mp hy).2
                n1 n2 n4 (hM_degB x hx) (hM_degB y hy)
                (hTL (mem_sdiff.mp hc1).1) (hTL (mem_sdiff.mp hc2).1)
                (fun hm => (mem_sdiff.mp hm).2 (mem_sdiff.mp hc1).1)
                (fun hm => (mem_sdiff.mp hm).2 (mem_sdiff.mp hc2).1) hc12
                (hB_to x hx hIx c1 hc1) (hB_to x' hx' hIx' c1 hc1)
                (hB_to x' hx' hIx' c2 hc2) (hB_to y hy hIy c2 hc2))
            · -- `I y' ≠ U`, `|I y'| ≥ 2`, `|U| = 2`: pick `t2 ∈ I y' \ U` and write `U = {t0, t1}`!
              have hpos : 0 < (I y' \ U).card := by
                by_contra h0
                have hsub : I y' ⊆ U := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega))
                exact hIy' (Finset.eq_of_subset_of_card_le hsub (by have := hM_degR y' hy'; dsimp only [I]; omega))
              obtain ⟨t2, ht2s⟩ := Finset.card_pos.mp hpos
              have ht2f := (mem_sdiff.mp ht2s).1; have ht2U := (mem_sdiff.mp ht2s).2
              obtain ⟨t0, t1, ht01, hUeq⟩ := card_eq_two.mp hU2
              have ht0U : t0 ∈ U := hUeq ▸ mem_insert_self t0 {t1}
              have ht1U : t1 ∈ U := hUeq ▸ mem_insert_of_mem (mem_singleton_self t1)
              have ht02 : t0 ≠ t2 := fun h => ht2U (h ▸ ht0U)
              have ht12 : t1 ≠ t2 := fun h => ht2U (h ▸ ht1U)
              exact hTmplB x x' y y' qa qb t0 t1 t2 hx hx' hy hy' n1 n2 n3 n4 n5 n6 hqa hqb hqab ea1 ea2 eb1 eb2
                (hUT ht0U) (hUT ht1U) (mem_filter.mp ht2f).1 ht01 ht02 ht12
                (mem_filter.mp (hIx.symm ▸ ht0U)).2 (mem_filter.mp (hIy.symm ▸ ht0U)).2
                (mem_filter.mp (hIx'.symm ▸ ht1U)).2 (mem_filter.mp ht2f).2
          -- Now test Hall's condition on the 4 sets `I u1, I u2, I v1, I v2`!
          let row : Fin 4 → V := fun i => match i.val with | 0 => u1 | 1 => u2 | 2 => v1 | _ => v2
          have hrow_M : ∀ i : Fin 4, row i ∈ quartetM R Labs Rows T \ S := fun i => by fin_cases i <;> assumption
          by_cases hhall : ∀ A : Finset (Fin 4), A.card ≤ (A.biUnion fun i => I (row i)).card
          · obtain ⟨f, hfinj, hfmem⟩ := hall_sdr (fun i : Fin 4 => I (row i)) hhall
            have hne_f : ∀ a b : Fin 4, a ≠ b → f a ≠ f b := fun a b hab h => hab (hfinj h)
            exact hTmplA (f 0) (f 1) (f 2) (f 3)
              (mem_filter.mp (hfmem 0)).1 (mem_filter.mp (hfmem 1)).1
              (mem_filter.mp (hfmem 2)).1 (mem_filter.mp (hfmem 3)).1
              (hne_f 0 1 (by decide)) (hne_f 0 2 (by decide)) (hne_f 0 3 (by decide))
              (hne_f 1 2 (by decide)) (hne_f 1 3 (by decide)) (hne_f 2 3 (by decide))
              (mem_filter.mp (hfmem 0)).2 (mem_filter.mp (hfmem 1)).2
              (mem_filter.mp (hfmem 2)).2 (mem_filter.mp (hfmem 3)).2
          · push Not at hhall
            obtain ⟨A, hA_lt⟩ := hhall
            have hA_ge3 : 3 ≤ A.card := by
              by_contra hlt3
              have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
              obtain ⟨i0, hi0⟩ := hAne
              have h2 : 2 ≤ (I (row i0)).card := hM_degR (row i0) (hrow_M i0)
              have hsub : I (row i0) ⊆ A.biUnion fun i => I (row i) :=
                fun z hz => mem_biUnion.mpr ⟨i0, hi0, hz⟩
              have := card_le_card hsub; omega
            have hA_le4 : A.card ≤ 4 := (card_le_card (subset_univ A)).trans (by simp)
            by_cases hA3 : A.card = 3
            · -- `|A| = 3` and `|U| ≤ 2`: all 3 sets in `A` equal the SAME 2-set `U`!
              set U := A.biUnion fun i => I (row i)
              have hUT : U ⊆ T := biUnion_subset.mpr fun i _ => filter_subset _ _
              obtain ⟨i0, hi0⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
              have hU2 : U.card = 2 := by
                have h2 : 2 ≤ (I (row i0)).card := hM_degR (row i0) (hrow_M i0)
                have hle : (I (row i0)).card ≤ U.card := card_le_card (fun z hz => mem_biUnion.mpr ⟨i0, hi0, hz⟩)
                omega
              have hEqU : ∀ i ∈ A, I (row i) = U := fun i hi =>
                Finset.eq_of_subset_of_card_le (fun z hz => mem_biUnion.mpr ⟨i, hi, hz⟩)
                  (by have := hM_degR (row i) (hrow_M i); dsimp only [I]; omega)
              have hnot_ex : ∃ j : Fin 4, j ∉ A := by
                by_contra hall; push Not at hall
                have : A = univ := Finset.eq_of_subset_of_card_le (subset_univ A) (by
                  have hsub : (univ : Finset (Fin 4)) ⊆ A := fun x _ => hall x
                  exact card_le_card hsub)
                rw [this] at hA3; simp at hA3
              obtain ⟨j, hjA⟩ := hnot_ex
              have hmem_other : ∀ k : Fin 4, k ≠ j → k ∈ A := fun k hkj => by
                by_contra hkA
                have hsub : A ⊆ (univ.erase j).erase k := fun z hz =>
                  mem_erase.mpr ⟨fun h => hkA (h ▸ hz), mem_erase.mpr ⟨fun h => hjA (h ▸ hz), mem_univ z⟩⟩
                have hc : ((univ.erase j).erase k : Finset (Fin 4)).card = 2 := by
                  rw [card_erase_of_mem (mem_erase.mpr ⟨hkj, mem_univ k⟩), card_erase_of_mem (mem_univ j)]; simp
                have := card_le_card hsub; omega
              fin_cases j
              · exact hno_three_U v1 v2 u2 u1 q2 q1 U hv1 hv2 hu2 hu1 hv12 (Ne.symm h2v1) (Ne.symm h1v1) (Ne.symm h2v2) (Ne.symm h1v2) hu12.symm
                  hq2 hq1 hq12.symm h21 h22 h12 h11 hUT hU2
                  (hEqU 2 (hmem_other 2 (by decide))) (hEqU 3 (hmem_other 3 (by decide))) (hEqU 1 (hmem_other 1 (by decide)))
              · exact hno_three_U v1 v2 u1 u2 q2 q1 U hv1 hv2 hu1 hu2 hv12 (Ne.symm h1v1) (Ne.symm h2v1) (Ne.symm h1v2) (Ne.symm h2v2) hu12
                  hq2 hq1 hq12.symm h21 h22 h11 h12 hUT hU2
                  (hEqU 2 (hmem_other 2 (by decide))) (hEqU 3 (hmem_other 3 (by decide))) (hEqU 0 (hmem_other 0 (by decide)))
              · exact hno_three_U u1 u2 v2 v1 q1 q2 U hu1 hu2 hv2 hv1 hu12 h1v2 h1v1 h2v2 h2v1 hv12.symm
                  hq1 hq2 hq12 h11 h12 h22 h21 hUT hU2
                  (hEqU 0 (hmem_other 0 (by decide))) (hEqU 1 (hmem_other 1 (by decide))) (hEqU 3 (hmem_other 3 (by decide)))
              · exact hno_three_U u1 u2 v1 v2 q1 q2 U hu1 hu2 hv1 hv2 hu12 h1v1 h1v2 h2v1 h2v2 hv12
                  hq1 hq2 hq12 h11 h12 h21 h22 hUT hU2
                  (hEqU 0 (hmem_other 0 (by decide))) (hEqU 1 (hmem_other 1 (by decide))) (hEqU 2 (hmem_other 2 (by decide)))
            · -- `|A| = 4`, so `A = univ` and `W := univ.biUnion (I ∘ row) ⊆ T` has `|W| ≤ 3`!
              have hA4 : A = univ := Finset.eq_of_subset_of_card_le (subset_univ A) (by simp; omega)
              rw [hA4] at hA_lt
              set W := (univ : Finset (Fin 4)).biUnion fun i => I (row i)
              have hWT : W ⊆ T := biUnion_subset.mpr fun i _ => filter_subset _ _
              have hW_le3 : W.card ≤ 3 := by simp at hA_lt; omega
              -- Pad `W` to a 3-subset `W3 ⊆ T`!
              obtain ⟨F, hFsub, hFc⟩ := exists_subset_card_eq (by rw [card_sdiff_of_subset hWT, hT4]; omega : 3 - W.card ≤ (T \ W).card)
              let W3 := W ∪ F
              have hW3T : W3 ⊆ T := union_subset hWT (hFsub.trans sdiff_subset)
              have hW3c : W3.card = 3 := by
                rw [card_union_of_disjoint (Finset.disjoint_left.mpr fun z h1 h2 => (mem_sdiff.mp (hFsub h2)).2 h1), hFc]; omega
              have hI_sub3 : ∀ i : Fin 4, I (row i) ⊆ W3 := fun i z hz =>
                mem_union_left _ (mem_biUnion.mpr ⟨i, mem_univ i, hz⟩)
              -- Some `a0 ∈ W3` lies in at least 3 of the 4 sets `I (row i)` (`∑ |I| ≥ 8 > 2 * 3`)!
              have ha0_ex : ∃ a0 ∈ W3, 3 ≤ ((univ : Finset (Fin 4)).filter fun i => a0 ∈ I (row i)).card := by
                by_contra hnone; push Not at hnone
                have hsum_le6 : ∑ a ∈ W3, ((univ : Finset (Fin 4)).filter fun i => a ∈ I (row i)).card ≤ 6 :=
                  (sum_le_sum fun a ha => by have := hnone a ha; omega : _ ≤ ∑ _a ∈ W3, 2).trans
                    (by rw [sum_const, smul_eq_mul, hW3c])
                have hswap : ∑ a ∈ W3, ((univ : Finset (Fin 4)).filter fun i => a ∈ I (row i)).card =
                    ∑ i : Fin 4, (I (row i)).card := by
                  simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
                  refine sum_congr rfl fun i _ => ?_
                  rw [← Finset.card_filter, filter_mem_eq_inter, inter_eq_right.mpr (hI_sub3 i)]
                have hsum_ge8 : 8 ≤ ∑ i : Fin 4, (I (row i)).card :=
                  (by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] : 8 = ∑ _i : Fin 4, 2).trans_le
                    (sum_le_sum fun i _ => hM_degR (row i) (hrow_M i))
                omega
              obtain ⟨a0, ha0W, ha0_ge3⟩ := ha0_ex
              -- Symmetric resolver when `a0 ∈ I x ∩ I x' ∩ I y`!
              have h3inW : ∀ x x' y y' qa qb : V,
                  x ∈ quartetM R Labs Rows T \ S → x' ∈ quartetM R Labs Rows T \ S →
                  y ∈ quartetM R Labs Rows T \ S → y' ∈ quartetM R Labs Rows T \ S →
                  x ≠ x' → x ≠ y → x ≠ y' → x' ≠ y → x' ≠ y' → y ≠ y' →
                  qa ∈ Labs \ T → qb ∈ Labs \ T → qa ≠ qb →
                  R.Adj qa x → R.Adj qa x' → R.Adj qb y → R.Adj qb y' →
                  I x ⊆ W3 → I x' ⊆ W3 → I y ⊆ W3 → I y' ⊆ W3 →
                  a0 ∈ I x → a0 ∈ I x' → a0 ∈ I y → False := by
                intro x x' y y' qa qb hx hx' hy hy' n1 n2 n3 n4 n5 n6 hqa hqb hqab ea1 ea2 eb1 eb2
                  hsx hsx' hsy hsy' hax hax' hay
                have hb0_pos : 0 < ((I y').erase a0).card := by
                  have := Finset.pred_card_le_card_erase (s := I y') (a := a0)
                  have := hM_degR y' hy'; dsimp only [I] at *; omega
                obtain ⟨b0, hb0e⟩ := Finset.card_pos.mp hb0_pos
                have hb0a : b0 ≠ a0 := (mem_erase.mp hb0e).1
                have hb0Iy' : b0 ∈ I y' := (mem_erase.mp hb0e).2
                have hb0W : b0 ∈ W3 := hsy' hb0Iy'
                have hc0c : ((W3.erase a0).erase b0).card = 1 := by
                  rw [card_erase_of_mem (mem_erase.mpr ⟨hb0a, hb0W⟩), card_erase_of_mem ha0W, hW3c]
                obtain ⟨c0, hc0eq⟩ := card_eq_one.mp hc0c
                have hc0m : c0 ∈ (W3.erase a0).erase b0 := hc0eq ▸ mem_singleton_self c0
                have hc0b : c0 ≠ b0 := (mem_erase.mp hc0m).1
                have hc0a : c0 ≠ a0 := (mem_erase.mp (mem_erase.mp hc0m).2).1
                have hc0W : c0 ∈ W3 := (mem_erase.mp (mem_erase.mp hc0m).2).2
                have hW3_eq : W3 = {a0, b0, c0} := Finset.eq_of_subset_of_card_le
                  (by intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl | rfl <;> assumption)
                  (by rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton, hW3c] <;> simp [hb0a.symm, hc0a.symm, hc0b.symm]) |>.symm
                have hno_c_eq : ∀ r ∈ quartetM R Labs Rows T \ S, I r ⊆ W3 → c0 ∉ I r → I r = {a0, b0} := by
                  intro r hr hsr hnc
                  have hsub : I r ⊆ {a0, b0} := fun z hz => by
                    have hz3 : z ∈ ({a0, b0, c0} : Finset V) := hW3_eq ▸ hsr hz
                    simp only [mem_insert, mem_singleton] at hz3 ⊢
                    rcases hz3 with rfl | rfl | rfl
                    · exact Or.inl rfl
                    · exact Or.inr rfl
                    · exact (hnc hz).elim
                  exact Finset.eq_of_subset_of_card_le hsub (by rw [card_pair hb0a.symm]; exact hM_degR r hr)
                by_cases hcx' : c0 ∈ I x'
                · exact hTmplB x x' y y' qa qb a0 c0 b0 hx hx' hy hy' n1 n2 n3 n4 n5 n6 hqa hqb hqab ea1 ea2 eb1 eb2
                    (hW3T ha0W) (hW3T hc0W) (hW3T hb0W) hc0a.symm hb0a.symm hc0b
                    (mem_filter.mp hax).2 (mem_filter.mp hay).2 (mem_filter.mp hcx').2 (mem_filter.mp hb0Iy').2
                · have hIx'_ab : I x' = {a0, b0} := hno_c_eq x' hx' hsx' hcx'
                  by_cases hcx : c0 ∈ I x
                  · exact hTmplB x' x y y' qa qb a0 c0 b0 hx' hx hy hy' n1.symm n4 n5 n2 n3 n6 hqa hqb hqab ea2 ea1 eb1 eb2
                      (hW3T ha0W) (hW3T hc0W) (hW3T hb0W) hc0a.symm hb0a.symm hc0b
                      (mem_filter.mp hax').2 (mem_filter.mp hay).2 (mem_filter.mp hcx).2 (mem_filter.mp hb0Iy').2
                  · have hIx_ab : I x = {a0, b0} := hno_c_eq x hx hsx hcx
                    by_cases hcy : c0 ∈ I y
                    · by_cases hay' : a0 ∈ I y'
                      · exact hTmplB x x' y' y qa qb a0 b0 c0 hx hx' hy' hy n1 n3 n2 n5 n4 n6.symm hqa hqb hqab ea1 ea2 eb2 eb1
                          (hW3T ha0W) (hW3T hb0W) (hW3T hc0W) hb0a.symm hc0a.symm hc0b.symm
                          (mem_filter.mp hax).2 (mem_filter.mp hay').2
                          (mem_filter.mp (hIx'_ab.symm ▸ mem_insert_of_mem (mem_singleton_self b0))).2
                          (mem_filter.mp hcy).2
                      · exact hTmplB x x' y' y qa qb b0 a0 c0 hx hx' hy' hy n1 n3 n2 n5 n4 n6.symm hqa hqb hqab ea1 ea2 eb2 eb1
                          (hW3T hb0W) (hW3T ha0W) (hW3T hc0W) hb0a hc0b.symm hc0a.symm
                          (mem_filter.mp (hIx_ab.symm ▸ mem_insert_of_mem (mem_singleton_self b0))).2
                          (mem_filter.mp hb0Iy').2 (mem_filter.mp hax').2 (mem_filter.mp hcy).2
                    · have hIy_ab : I y = {a0, b0} := hno_c_eq y hy hsy hcy
                      have hab_T : ({a0, b0} : Finset V) ⊆ T := by
                        intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> exact hW3T ‹_›
                      exact hno_three_U x x' y y' qa qb {a0, b0} hx hx' hy hy' n1 n2 n3 n4 n5 n6 hqa hqb hqab ea1 ea2 eb1 eb2
                        hab_T (card_pair hb0a.symm) hIx_ab hIx'_ab hIy_ab
              -- Pick a 3-subset `A3 ⊆ filter (a0 ∈ I (row ·))` and dispatch on the omitted index!
              obtain ⟨A3, hA3sub, hA3c⟩ := exists_subset_card_eq ha0_ge3
              have hnot_ex : ∃ j : Fin 4, j ∉ A3 := by
                by_contra hall; push Not at hall
                have : A3 = univ := Finset.eq_of_subset_of_card_le (subset_univ A3) (card_le_card fun x _ => hall x)
                rw [this] at hA3c; simp at hA3c
              obtain ⟨j, hjA⟩ := hnot_ex
              have hmem3 : ∀ k : Fin 4, k ≠ j → a0 ∈ I (row k) := fun k hkj => by
                have hkA : k ∈ A3 := by
                  by_contra hkA'
                  have hsub : A3 ⊆ (univ.erase j).erase k := fun z hz =>
                    mem_erase.mpr ⟨fun h => hkA' (h ▸ hz), mem_erase.mpr ⟨fun h => hjA (h ▸ hz), mem_univ z⟩⟩
                  have hc : ((univ.erase j).erase k : Finset (Fin 4)).card = 2 := by
                    rw [card_erase_of_mem (mem_erase.mpr ⟨hkj, mem_univ k⟩), card_erase_of_mem (mem_univ j)]; simp
                  have := card_le_card hsub; omega
                exact (mem_filter.mp (hA3sub hkA)).2
              fin_cases j
              · exact h3inW v1 v2 u2 u1 q2 q1 hv1 hv2 hu2 hu1 hv12 (Ne.symm h2v1) (Ne.symm h1v1) (Ne.symm h2v2) (Ne.symm h1v2) hu12.symm
                  hq2 hq1 hq12.symm h21 h22 h12 h11 (hI_sub3 2) (hI_sub3 3) (hI_sub3 1) (hI_sub3 0)
                  (hmem3 2 (by decide)) (hmem3 3 (by decide)) (hmem3 1 (by decide))
              · exact h3inW v1 v2 u1 u2 q2 q1 hv1 hv2 hu1 hu2 hv12 (Ne.symm h1v1) (Ne.symm h2v1) (Ne.symm h1v2) (Ne.symm h2v2) hu12
                  hq2 hq1 hq12.symm h21 h22 h11 h12 (hI_sub3 2) (hI_sub3 3) (hI_sub3 0) (hI_sub3 1)
                  (hmem3 2 (by decide)) (hmem3 3 (by decide)) (hmem3 0 (by decide))
              · exact h3inW u1 u2 v2 v1 q1 q2 hu1 hu2 hv2 hv1 hu12 h1v2 h1v1 h2v2 h2v1 hv12.symm
                  hq1 hq2 hq12 h11 h12 h22 h21 (hI_sub3 0) (hI_sub3 1) (hI_sub3 3) (hI_sub3 2)
                  (hmem3 0 (by decide)) (hmem3 1 (by decide)) (hmem3 3 (by decide))
              · exact h3inW u1 u2 v1 v2 q1 q2 hu1 hu2 hv1 hv2 hu12 h1v1 h1v2 h2v1 h2v2 hv12
                  hq1 hq2 hq12 h11 h12 h21 h22 (hI_sub3 0) (hI_sub3 1) (hI_sub3 2) (hI_sub3 3)
                  (hmem3 0 (by decide)) (hmem3 1 (by decide)) (hmem3 2 (by decide))

/-- **Defect-Family Structure Lemma (Paper §11.4 §2):**
    For `M = quartetM R Labs Rows T` under avoidance and admissibility (`|M| ≥ 10`), BOTH
    `IsQuartetPool M S T R.Adj` and `IsQuartetPool M S (Labs \ T) B.Adj` hold! -/
private theorem isQuartetPool_of_admissible [DecidableEq V] {R B : SimpleGraph V} (hRB : Disjoint R B)
    {Labs Rows T S : Finset V} (hLabs : Labs.card = 8) (hdisj : Disjoint Labs Rows)
    (hcross : ∀ a ∈ Labs, ∀ r ∈ Rows, R.Adj a r ∨ B.Adj a r)
    (hAdm : IsAdmissible R Labs Rows T S)
    (hM10 : 10 ≤ (quartetM R Labs Rows T).card)
    (hnoR : ¬ (cycleGraph 12 ⊑ R)) (hnoB : ¬ (cycleGraph 12 ⊑ B)) :
    IsQuartetPool (quartetM R Labs Rows T) S T R.Adj ∧
    IsQuartetPool (quartetM R Labs Rows T) S (Labs \ T) B.Adj := by
  have hOne : ∀ (R' B' : SimpleGraph V) (T' : Finset V), Disjoint R' B' →
      (∀ a ∈ Labs, ∀ r ∈ Rows, R'.Adj a r ∨ B'.Adj a r) →
      IsAdmissible R' Labs Rows T' S → 10 ≤ (quartetM R' Labs Rows T').card →
      ¬ (cycleGraph 12 ⊑ R') → ¬ (cycleGraph 12 ⊑ B') →
      IsQuartetPool (quartetM R' Labs Rows T') S T' R'.Adj := by
    intro R' B' T' hRB' hcross' hAdm' hM10' hnoR' hnoB'
    let M := quartetM R' Labs Rows T'
    have ⟨hTL, hT4, hSR, hS3, hSrow, hST, _⟩ := hAdm'
    have hSM : S ⊆ M := support_sub_quartetM hLabs hAdm'
    refine ⟨hM10', hSM, hS3, hT4, fun x hx => (mem_filter.mp hx).2.1, fun x hx => (hSrow x hx).1, hST, ?_⟩
    let Rep := T'.filter fun y => 2 ≤ ((M \ S).filter fun x => ¬ R'.Adj x y).card
    by_cases hRep1 : Rep.card ≤ 1
    · exact Or.inl hRep1
    · right
      obtain ⟨t1, ht1f, t2, ht2f, ht12⟩ := exists_two_of_card_ge2 (by omega : 2 ≤ Rep.card)
      have ht1T := (mem_filter.mp ht1f).1; have ht1_2 := (mem_filter.mp ht1f).2
      have ht2T := (mem_filter.mp ht2f).1; have ht2_2 := (mem_filter.mp ht2f).2
      have hAdmB' := isAdmissible_swap hRB' hLabs hcross' hAdm'
      have hMB' : quartetM B' Labs Rows (Labs \ T') = M := quartetM_swap hRB' hTL hcross'
      -- For any `y1 ≠ y2 ∈ T'` with `|Miss y1| ≥ 2, |Miss y2| ≥ 2`, `Miss y1 = Miss y2` and `|Miss y1| = 2`!
      have hMiss_eq2 : ∀ y1 ∈ T', ∀ y2 ∈ T', y1 ≠ y2 →
          2 ≤ ((M \ S).filter fun x => ¬ R'.Adj x y1).card →
          2 ≤ ((M \ S).filter fun x => ¬ R'.Adj x y2).card →
          ((M \ S).filter fun x => ¬ R'.Adj x y1) = ((M \ S).filter fun x => ¬ R'.Adj x y2) ∧
          ((M \ S).filter fun x => ¬ R'.Adj x y1).card = 2 := by
        intro y1 hy1 y2 hy2 hy12 hc1 hc2
        let A1 := (M \ S).filter fun x => ¬ R'.Adj x y1
        let A2 := (M \ S).filter fun x => ¬ R'.Adj x y2
        change 2 ≤ A1.card at hc1
        change 2 ≤ A2.card at hc2
        change A1 = A2 ∧ A1.card = 2
        have hno_diff : ∀ u1 ∈ A1, ∀ u2 ∈ A1, ∀ v1 ∈ A2, ∀ v2 ∈ A2,
            u1 ≠ u2 → v1 ≠ v2 → ({u1, u2} : Finset V) ≠ {v1, v2} → False := by
          intro u1 hu1 u2 hu2 v1 hv1 v2 hv2 nu nv hne
          have hB_adj : ∀ y ∈ T', ∀ x ∈ M \ S, ¬ R'.Adj x y → B'.Adj y x := fun y hy x hx hnr =>
            ((rb_adj_iff_not hRB' hcross' (mem_filter.mp (mem_sdiff.mp hx).1).1 (hTL hy)).mpr hnr).symm
          exact exterior_pair_thm hRB'.symm hLabs hdisj (fun a ha r hr => (hcross' a ha r hr).symm)
            hAdmB' hnoB' hnoR'
            (mem_sdiff.mpr ⟨hTL hy1, fun h => (mem_sdiff.mp h).2 hy1⟩)
            (mem_sdiff.mpr ⟨hTL hy2, fun h => (mem_sdiff.mp h).2 hy2⟩) hy12
            (hMB'.symm ▸ (mem_filter.mp hu1).1) (hMB'.symm ▸ (mem_filter.mp hu2).1)
            (hMB'.symm ▸ (mem_filter.mp hv1).1) (hMB'.symm ▸ (mem_filter.mp hv2).1)
            nu nv hne
            (hB_adj y1 hy1 u1 (mem_filter.mp hu1).1 (mem_filter.mp hu1).2)
            (hB_adj y1 hy1 u2 (mem_filter.mp hu2).1 (mem_filter.mp hu2).2)
            (hB_adj y2 hy2 v1 (mem_filter.mp hv1).1 (mem_filter.mp hv1).2)
            (hB_adj y2 hy2 v2 (mem_filter.mp hv2).1 (mem_filter.mp hv2).2)
        obtain ⟨d1, hd1, d2, hd2, hd12⟩ := exists_two_of_card_ge2 hc2
        have hA1_sub : A1 ⊆ {d1, d2} := fun x hx => by
          by_contra hnot
          obtain ⟨x', hx'e⟩ := Finset.card_pos.mp (by have := Finset.pred_card_le_card_erase (s := A1) (a := x); omega : 0 < (A1.erase x).card)
          have hne_pair : ({x, x'} : Finset V) ≠ {d1, d2} := fun hE => hnot (hE ▸ mem_insert_self x {x'})
          exact hno_diff x hx x' (mem_erase.mp hx'e).2 d1 hd1 d2 hd2 (mem_erase.mp hx'e).1.symm hd12 hne_pair
        have hA1_eq : A1 = {d1, d2} := Finset.eq_of_subset_of_card_le hA1_sub (by rw [card_pair hd12]; exact hc1)
        have hA2_sub : A2 ⊆ {d1, d2} := fun x hx => by
          by_contra hnot
          obtain ⟨x', hx'e⟩ := Finset.card_pos.mp (by have := Finset.pred_card_le_card_erase (s := A2) (a := x); omega : 0 < (A2.erase x).card)
          have hne_pair : ({d1, d2} : Finset V) ≠ {x, x'} := fun hE => hnot (hE.symm ▸ mem_insert_self x {x'})
          exact hno_diff d1 (hA1_eq.symm ▸ mem_insert_self d1 {d2}) d2 (hA1_eq.symm ▸ mem_insert_of_mem (mem_singleton_self d2))
            x hx x' (mem_erase.mp hx'e).2 hd12 (mem_erase.mp hx'e).1.symm hne_pair
        have hA2_eq : A2 = {d1, d2} := Finset.eq_of_subset_of_card_le hA2_sub (by rw [card_pair hd12]; exact hc2)
        exact ⟨hA1_eq.trans hA2_eq.symm, by rw [hA1_eq, card_pair hd12]⟩
      obtain ⟨hEq12, hc1_2⟩ := hMiss_eq2 t1 ht1T t2 ht2T ht12 ht1_2 ht2_2
      obtain ⟨d1, d2, hd12, hmt1⟩ := card_eq_two.mp hc1_2
      have hd1m : d1 ∈ M \ S := (mem_filter.mp (hmt1 ▸ mem_insert_self d1 {d2})).1
      have hd2m : d2 ∈ M \ S := (mem_filter.mp (hmt1 ▸ mem_insert_of_mem (mem_singleton_self d2))).1
      refine ⟨t1, ht1T, t2, ht2T, ht12, d1, hd1m, d2, hd2m, hd12, hmt1, hEq12.symm.trans hmt1, ?_⟩
      intro y hyT hyn1 hyn2
      by_contra hgt1
      have hy2 : 2 ≤ ((M \ S).filter fun x => ¬ R'.Adj x y).card := by
        change ¬ ((M \ S).filter fun x => ¬ R'.Adj x y).card ≤ 1 at hgt1; omega
      obtain ⟨hEq1y, _⟩ := hMiss_eq2 t1 ht1T y hyT hyn1.symm ht1_2 hy2
      -- Then `d1` misses all 3 distinct labels `t1, t2, y ∈ T'`, contradicting `2 ≤ deg_R'(d1, T')`!
      have hd1_1 : ¬ R'.Adj d1 t1 :=
        (Finset.mem_filter.mp (show d1 ∈ (M \ S).filter fun x => ¬ R'.Adj x t1 from hmt1.symm ▸ mem_insert_self d1 {d2})).2
      have hd1_2 : ¬ R'.Adj d1 t2 :=
        (Finset.mem_filter.mp (show d1 ∈ (M \ S).filter fun x => ¬ R'.Adj x t2 from (hEq12.symm.trans hmt1).symm ▸ mem_insert_self d1 {d2})).2
      have hd1_y : ¬ R'.Adj d1 y :=
        (Finset.mem_filter.mp (show d1 ∈ (M \ S).filter fun x => ¬ R'.Adj x y from (hEq1y.symm.trans hmt1).symm ▸ mem_insert_self d1 {d2})).2
      have hsub3 : ({t1, t2, y} : Finset V) ⊆ T'.filter fun z => ¬ R'.Adj d1 z := by
        intro z hz; simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact mem_filter.mpr ⟨ht1T, hd1_1⟩
        · exact mem_filter.mpr ⟨ht2T, hd1_2⟩
        · exact mem_filter.mpr ⟨hyT, hd1_y⟩
      have hc3 : ({t1, t2, y} : Finset V).card = 3 := by
        rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton] <;> simp [ht12, hyn1.symm, hyn2.symm]
      have h3m := (hc3 ▸ card_le_card hsub3)
      have h2r := (mem_filter.mp (mem_sdiff.mp hd1m).1).2.1
      have htot := card_filter_add_neg T' (R'.Adj d1); omega
  refine ⟨hOne R B T hRB hcross hAdm hM10 hnoR hnoB, ?_⟩
  have hMswap := quartetM_swap hRB hAdm.1 hcross
  have hP := hOne B R (Labs \ T) hRB.symm (fun a ha r hr => (hcross a ha r hr).symm)
    (isAdmissible_swap hRB hLabs hcross hAdm) (by rw [hMswap]; exact hM10) hnoB hnoR
  rwa [hMswap] at hP

/-! ## Section 4: At Least Ten Rows in `M` (Paper §11.4 §3) -/

/-- Any injective selection/reindexing of pairs from a linear forest is still a linear forest! -/
private lemma isLinearForestPairs_sub_fin {α : Type*} [DecidableEq α] {M : Finset α}
    {m k : ℕ} {pair : Fin m → α × α} (hlin : IsLinearForestPairs M pair)
    (ι : Fin k → Fin m) (hι : Function.Injective ι) :
    IsLinearForestPairs M (pair ∘ ι) := by
  have ⟨hsupp, _, v, ord, hord_inj, hord_img, pos, hpos_inj, hpos_eq⟩ := hlin
  let L : List α := List.ofFn ord
  have hL_len : L.length = v := List.length_ofFn
  have hL_nd : L.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro ⟨i1, h1⟩ ⟨i2, h2⟩ hEq
    simp only [L, List.getElem_ofFn] at hEq
    have hEq' := congrArg Fin.val (hord_inj hEq); dsimp only at hEq'; exact Fin.ext hEq'
  let inP' : ℕ → Bool := fun i => decide (∃ r : Fin k, (pos (ι r)).val = i)
  let raw := splitAtGaps L inP' 0
  let blocks := raw.filter fun b => 2 ≤ b.length
  have hraw_flat : raw.flatten = L := splitAtGaps_flatten L inP' 0
  have hsublist : blocks.flatten.Sublist L := by
    rw [← hraw_flat]
    have hrec : ∀ (bs : List (List α)) (p : List α → Bool), (bs.filter p).flatten.Sublist bs.flatten := by
      intro bs p; induction bs with
      | nil => simp
      | cons b t ih =>
        simp only [List.filter_cons]
        split_ifs
        · simp only [List.flatten_cons]; exact List.Sublist.append (List.Sublist.refl b) ih
        · simp only [List.flatten_cons]; exact ih.trans (List.sublist_append_right b t.flatten)
    exact hrec raw _
  have hnd : blocks.flatten.Nodup := hL_nd.sublist hsublist
  have hbp : ∀ p : α × α, (∃ b ∈ blocks, p ∈ blockPairs b) ↔
      ∃ r : Fin k, ord (pos (ι r)) = p.1 ∧ ord ⟨(pos (ι r)).val + 1, (hpos_eq (ι r)).1⟩ = p.2 := by
    intro p
    have h1 := splitAtGaps_blockPairs_iff L inP' 0 p
    constructor
    · rintro ⟨b, hb, hpb⟩
      have hb_raw : b ∈ raw := (List.mem_filter.mp hb).1
      obtain ⟨i, hi, hin, ha, hb'⟩ := h1.mp ⟨b, hb_raw, hpb⟩
      simp only [Nat.zero_add, inP', decide_eq_true_eq] at hin
      obtain ⟨r, hr⟩ := hin
      simp only [L, List.getElem_ofFn] at ha hb'
      refine ⟨r, ?_, ?_⟩
      · convert ha using 2 <;> exact Fin.ext hr
      · convert hb' using 2 <;> exact Fin.ext (by dsimp only; omega)
    · rintro ⟨r, ha, hb'⟩
      obtain ⟨b, hb_raw, hpb⟩ := h1.mpr ⟨(pos (ι r)).val, by rw [hL_len]; exact (hpos_eq (ι r)).1,
        by simp only [Nat.zero_add, inP', decide_eq_true_eq]; exact ⟨r, rfl⟩,
        by simp only [L, List.getElem_ofFn]; exact ha,
        by simp only [L, List.getElem_ofFn]; exact hb'⟩
      have hblen : 2 ≤ b.length := by
        obtain ⟨i, hi, _, _⟩ := (mem_blockPairs_iff b p).mp hpb; omega
      exact ⟨b, List.mem_filter.mpr ⟨hb_raw, by simp [hblen]⟩, hpb⟩
  refine isLinearForestPairs_of_blocks blocks hnd (fun b hb => by simpa using (List.mem_filter.mp hb).2)
    (fun x hx => hsupp (hord_img ▸ (by
      have hxL := hsublist.subset hx
      rw [List.mem_ofFn] at hxL; obtain ⟨i, rfl⟩ := hxL; exact mem_image_of_mem ord (mem_univ i))))
    ?_ ?_ ?_
  · intro x hx
    obtain ⟨b, hb, hxb⟩ := List.mem_flatten.mp hx
    have hblen : 2 ≤ b.length := by simpa using (List.mem_filter.mp hb).2
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hxb
    have hex_p : ∃ p ∈ blockPairs b, b[i] = p.1 ∨ b[i] = p.2 := by
      by_cases hlt : i + 1 < b.length
      · exact ⟨(b[i], b[i + 1]), (mem_blockPairs_iff b _).mpr ⟨i, hlt, rfl, rfl⟩, Or.inl rfl⟩
      · exact ⟨(b[i - 1]'(by omega), b[i]), (mem_blockPairs_iff b _).mpr ⟨i - 1, by omega, rfl, by congr 1; omega⟩, Or.inr rfl⟩
    obtain ⟨p, hpb, hxp⟩ := hex_p
    obtain ⟨r, h1, h2⟩ := (hbp p).mp ⟨b, hb, hpb⟩
    have hset := (hpos_eq (ι r)).2
    have hm : b[i] ∈ ({(pair (ι r)).1, (pair (ι r)).2} : Finset α) := by
      rw [← hset]; rcases hxp with h | h <;> [rw [h, ← h1]; rw [h, ← h2]] <;> simp
    exact mem_biUnion.mpr ⟨r, mem_univ r, hm⟩
  · intro r
    obtain ⟨b, hb, hpb⟩ := (hbp (ord (pos (ι r)), ord ⟨(pos (ι r)).val + 1, (hpos_eq (ι r)).1⟩)).mpr ⟨r, rfl, rfl⟩
    have hset := (hpos_eq (ι r)).2
    have h1 : ord (pos (ι r)) ∈ ({(pair (ι r)).1, (pair (ι r)).2} : Finset α) := hset ▸ by simp
    have h2 : ord ⟨(pos (ι r)).val + 1, (hpos_eq (ι r)).1⟩ ∈ ({(pair (ι r)).1, (pair (ι r)).2} : Finset α) := hset ▸ by simp
    have hne : ord (pos (ι r)) ≠ ord ⟨(pos (ι r)).val + 1, (hpos_eq (ι r)).1⟩ := fun h => by
      have := congrArg Fin.val (hord_inj h); dsimp only at this; omega
    simp only [mem_insert, mem_singleton] at h1 h2
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact (hne (h1.trans h2.symm)).elim
    · exact ⟨b, hb, Or.inl (by convert hpb using 1 <;> exact Prod.ext h1.symm h2.symm)⟩
    · exact ⟨b, hb, Or.inr (by convert hpb using 1 <;> exact Prod.ext h1.symm h2.symm)⟩
    · exact (hne (h1.trans h2.symm)).elim
  · intro r1 r2 hE
    have huniq_orig := (isLinearForestPairs_to_blocks hlin).choose_spec.2.2.2.2.2.2.2
    exact hι (huniq_orig (ι r1) (ι r2) hE)

/-- **Score Exchange Contradiction (Paper §11.4 §§3.1 & 3.3):**
    Exchanging `p ∈ T` and `q ∈ Labs \ T` contradicts maximality of `quartetScore` whenever
    both have `≥ 3` occurrences on `M \ S`, at least 3 rows of `M \ S` carry both defects,
    and `15 + |M| < 2 * (d_p + d_q)`. -/
private theorem score_exchange_general [DecidableEq V] {R B : SimpleGraph V} (hRB : Disjoint R B)
    {Labs Rows T S : Finset V} (hLabs : Labs.card = 8) (hRows : Rows.card = 15)
    (hcross : ∀ a ∈ Labs, ∀ r ∈ Rows, R.Adj a r ∨ B.Adj a r)
    (hAdm : IsAdmissible R Labs Rows T S)
    (hMax : ∀ T' S' : Finset V, IsAdmissible R Labs Rows T' S' →
      quartetScore R Labs Rows T' ≤ quartetScore R Labs Rows T)
    (hpoolR : IsQuartetPool (quartetM R Labs Rows T) S T R.Adj)
    (hpoolB : IsQuartetPool (quartetM R Labs Rows T) S (Labs \ T) B.Adj)
    {p q : V} (hp : p ∈ T) (hq : q ∈ Labs \ T)
    (hcomm3 : 3 ≤ (((quartetM R Labs Rows T) \ S).filter fun x => ¬ R.Adj x p ∧ R.Adj x q).card)
    (hp3 : 3 ≤ (((quartetM R Labs Rows T) \ S).filter fun x => ¬ R.Adj x p).card)
    (hq3 : 3 ≤ (((quartetM R Labs Rows T) \ S).filter fun x => R.Adj x q).card)
    (hgain : 15 + (quartetM R Labs Rows T).card <
      2 * (((quartetM R Labs Rows T).filter fun x => ¬ R.Adj x p).card +
           ((quartetM R Labs Rows T).filter fun x => R.Adj x q).card)) :
    False := by
  let M := quartetM R Labs Rows T
  have hMR : M ⊆ Rows := filter_subset _ _
  change IsQuartetPool M S T R.Adj at hpoolR
  change IsQuartetPool M S (Labs \ T) B.Adj at hpoolB
  change 3 ≤ ((M \ S).filter fun x => ¬ R.Adj x p ∧ R.Adj x q).card at hcomm3
  change 3 ≤ ((M \ S).filter fun x => ¬ R.Adj x p).card at hp3
  change 3 ≤ ((M \ S).filter fun x => R.Adj x q).card at hq3
  change 15 + M.card < 2 * ((M.filter fun x => ¬ R.Adj x p).card + (M.filter fun x => R.Adj x q).card) at hgain
  have ⟨hTL, hT4, _, _, _, _, _⟩ := hAdm
  have hpq : p ≠ q := fun h => (mem_sdiff.mp hq).2 (h ▸ hp)
  have hqL : q ∈ Labs := (mem_sdiff.mp hq).1
  have hqT : q ∉ T := (mem_sdiff.mp hq).2
  let T' : Finset V := insert q (T.erase p)
  have hT'L : T' ⊆ Labs := insert_subset hqL ((erase_subset _ _).trans hTL)
  have hT'4 : T'.card = 4 := by
    rw [card_insert_of_notMem (fun hm => hqT (erase_subset _ _ hm)), card_erase_of_mem hp, hT4]
  have hV'_eq : Labs \ T' = insert p ((Labs \ T).erase q) := by
    ext y; simp only [T', mem_sdiff, mem_insert, mem_erase]
    constructor
    · rintro ⟨hyL, hnot⟩
      push Not at hnot
      by_cases hyp : y = p
      · exact Or.inl hyp
      · exact Or.inr ⟨hnot.1, hyL, fun hyT => hnot.2 hyp hyT⟩
    · rintro (rfl | ⟨hyq, hyL, hyT⟩)
      · exact ⟨hTL hp, fun h => by rcases h with h | ⟨h, _⟩; exact hpq h; exact h rfl⟩
      · exact ⟨hyL, fun h => by rcases h with h | ⟨_, h⟩; exact hyq h; exact hyT h⟩
  -- Pick 3 common rows `S' ⊆ (M \ S).filter (¬ R.Adj · p ∧ R.Adj · q)` to witness `IsAdmissible R Labs Rows T' S'`!
  obtain ⟨S', hS'sub, hS'3⟩ := exists_subset_card_eq hcomm3
  have hS'MS : S' ⊆ M \ S := hS'sub.trans (filter_subset _ _)
  have hS'R : S' ⊆ Rows := hS'MS.trans (sdiff_subset.trans (filter_subset _ _))
  -- Any `y ∈ T.erase p` misses `≤ 1` row of `M \ S` (since `p` misses `≥ 3` rows of `M \ S`!)
  have hotherT_le1 : ∀ y ∈ T.erase p, ((M \ S).filter fun x => ¬ R.Adj x y).card ≤ 1 := by
    intro y hy
    obtain ⟨hyp, hyT⟩ := mem_erase.mp hy
    rcases hpoolR.2.2.2.2.2.2.2 with hA | ⟨t1, _, t2, _, _, d1, _, d2, _, hd12, hmt1, hmt2, hoth⟩
    · by_contra hgt1
      have h2 : 2 ≤ (T.filter fun z => 2 ≤ ((M \ S).filter fun x => ¬ R.Adj x z).card).card :=
        (by rw [card_pair hyp] : 2 ≤ ({y, p} : Finset V).card).trans (card_le_card fun z hz => by
          simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl <;> exact mem_filter.mpr ⟨by assumption, by omega⟩)
      omega
    · exfalso
      have hle2 : ((M \ S).filter fun x => ¬ R.Adj x p).card ≤ 2 := by
        by_cases hp1 : p = t1
        · rw [hp1, hmt1, card_pair hd12]
        · by_cases hp2 : p = t2
          · rw [hp2, hmt2, card_pair hd12]
          · have := hoth p hp hp1 hp2; omega
      omega
  -- Symmetric: any `y ∈ (Labs \ T).erase q` has `≤ 1` red hit in `M \ S` (since `q` has `≥ 3` red hits in `M \ S`!)
  have hotherV_le1 : ∀ y ∈ (Labs \ T).erase q, ((M \ S).filter fun x => R.Adj x y).card ≤ 1 := by
    intro y hy
    obtain ⟨hyq, hyV⟩ := mem_erase.mp hy
    have hEqB : ∀ z ∈ Labs \ T, ((M \ S).filter fun x => ¬ B.Adj x z) = ((M \ S).filter fun x => R.Adj x z) := by
      intro z hz; ext x; simp only [mem_filter]
      exact ⟨fun ⟨hx, hnB⟩ => ⟨hx, not_not.mp ((rb_adj_iff_not hRB hcross (mem_filter.mp (mem_sdiff.mp hx).1).1 (mem_sdiff.mp hz).1).not.mp hnB)⟩,
        fun ⟨hx, hR⟩ => ⟨hx, fun hB => SimpleGraph.disjoint_left.mp hRB x z hR hB⟩⟩
    rcases hpoolB.2.2.2.2.2.2.2 with hA | ⟨t1, _, t2, _, _, d1, _, d2, _, hd12, hmt1, hmt2, hoth⟩
    · by_contra hgt1
      have h2 : 2 ≤ ((Labs \ T).filter fun z => 2 ≤ ((M \ S).filter fun x => ¬ B.Adj x z).card).card :=
        (by rw [card_pair hyq] : 2 ≤ ({y, q} : Finset V).card).trans (card_le_card fun z hz => by
          simp only [mem_insert, mem_singleton] at hz
          rcases hz with hz | hz <;> rw [hz]
          · exact mem_filter.mpr ⟨hyV, by rw [hEqB y hyV]; omega⟩
          · exact mem_filter.mpr ⟨hq, by rw [hEqB q hq]; omega⟩)
      omega
    · exfalso
      have hq3B : 3 ≤ ((M \ S).filter fun x => ¬ B.Adj x q).card := by rw [hEqB q hq]; exact hq3
      by_cases hq1 : q = t1
      · rw [hq1, hmt1, card_pair hd12] at hq3B; omega
      · by_cases hq2 : q = t2
        · rw [hq2, hmt2, card_pair hd12] at hq3B; omega
        · have := hoth q hq hq1 hq2; omega
  have hAdm' : IsAdmissible R Labs Rows T' S' := by
    refine ⟨hT'L, hT'4, hS'R, hS'3, ?_, ?_, ?_⟩
    · intro x hx
      have hxf := mem_filter.mp (hS'sub hx)
      have hxM := (mem_sdiff.mp hxf.1).1
      have hnxp := hxf.2.1; have hxq := hxf.2.2
      have hX_le2 : (T.filter fun y => ¬ R.Adj x y).card ≤ 2 := by
        have := (mem_filter.mp hxM).2.1; have := card_filter_add_neg T (R.Adj x); omega
      have hY_le2 : ((Labs \ T).filter (R.Adj x)).card ≤ 2 := by
        have := (mem_filter.mp hxM).2.2; have := card_filter_add_neg (Labs \ T) (R.Adj x)
        have hV4 : (Labs \ T).card = 4 := by rw [card_sdiff_of_subset hTL, hLabs, hT4]
        omega
      constructor
      · have hEq : T'.filter (fun y => ¬ R.Adj x y) = (T.filter fun y => ¬ R.Adj x y).erase p := by
          ext y; simp only [T', mem_filter, mem_insert, mem_erase]
          constructor
          · rintro ⟨rfl | ⟨hyp, hyT⟩, hnr⟩
            · exact (hnr hxq).elim
            · exact ⟨hyp, hyT, hnr⟩
          · rintro ⟨hyp, hyT, hnr⟩; exact ⟨Or.inr ⟨hyp, hyT⟩, hnr⟩
        rw [hEq, card_erase_of_mem (mem_filter.mpr ⟨hp, hnxp⟩)]; omega
      · have hEq : (Labs \ T').filter (R.Adj x) = ((Labs \ T).filter (R.Adj x)).erase q := by
          rw [hV'_eq]; ext y; simp only [mem_filter, mem_insert, mem_erase]
          constructor
          · rintro ⟨rfl | ⟨hyq, hyV⟩, hR⟩
            · exact (hnxp hR).elim
            · exact ⟨hyq, hyV, hR⟩
          · rintro ⟨hyq, hyV, hR⟩; exact ⟨Or.inr ⟨hyq, hyV⟩, hR⟩
        rw [hEq, card_erase_of_mem (mem_filter.mpr ⟨hq, hxq⟩)]; omega
    · intro y hy
      simp only [T', mem_insert] at hy
      rcases hy with hyEq | hyT
      · rw [hyEq]
        have h0 : S'.filter (fun x => ¬ R.Adj x q) = ∅ := by
          ext x; simp only [mem_filter, notMem_empty, iff_false, not_and, not_not]
          intro hx; exact (mem_filter.mp (hS'sub hx)).2.2
        rw [h0, card_empty]; omega
      · exact (card_le_card (filter_subset_filter _ hS'MS)).trans (hotherT_le1 y hyT)
    · intro y hy
      rw [hV'_eq, mem_insert] at hy
      rcases hy with hyEq | hyV
      · rw [hyEq]
        have h0 : S'.filter (fun x => R.Adj x p) = ∅ := by
          ext x; simp only [mem_filter, notMem_empty, iff_false, not_and]
          intro hx; exact (mem_filter.mp (hS'sub hx)).2.1
        rw [h0, card_empty]; omega
      · exact (card_le_card (filter_subset_filter _ hS'MS)).trans (hotherV_le1 y hyV)
  -- Now compare `quartetScore R Labs Rows T'` vs `quartetScore R Labs Rows T` via the pointwise identity!
  let u (x : V) : ℕ := (T.filter fun y => ¬ R.Adj x y).card + ((Labs \ T).filter (R.Adj x)).card
  let u' (x : V) : ℕ := (T'.filter fun y => ¬ R.Adj x y).card + ((Labs \ T').filter (R.Adj x)).card
  have hpt : ∀ x : V, u' x + (if ¬ R.Adj x p then 2 else 0) + (if R.Adj x q then 2 else 0) = u x + 2 := by
    intro x
    have h1 : (T'.filter fun y => ¬ R.Adj x y).card + (if ¬ R.Adj x p then 1 else 0) =
        (T.filter fun y => ¬ R.Adj x y).card + (if ¬ R.Adj x q then 1 else 0) := by
      have hA : (T'.filter fun y => ¬ R.Adj x y).card =
          ((T.erase p).filter fun y => ¬ R.Adj x y).card + (if ¬ R.Adj x q then 1 else 0) := by
        simp only [T', filter_insert]
        by_cases hnq : ¬ R.Adj x q
        · rw [ite_eq_left hnq, ite_eq_left hnq, card_insert_of_notMem (fun hm => hqT (erase_subset _ _ (mem_filter.mp hm).1))]
        · rw [ite_eq_right hnq, ite_eq_right hnq, add_zero]
      have hB : (T.filter fun y => ¬ R.Adj x y).card =
          ((T.erase p).filter fun y => ¬ R.Adj x y).card + (if ¬ R.Adj x p then 1 else 0) := by
        have hEq : (T.erase p).filter (fun y => ¬ R.Adj x y) = (T.filter fun y => ¬ R.Adj x y).erase p := by
          ext y; simp only [mem_filter, mem_erase]; tauto
        rw [hEq]
        by_cases hnp : ¬ R.Adj x p
        · rw [ite_eq_left hnp]
          have hm : p ∈ T.filter fun y => ¬ R.Adj x y := mem_filter.mpr ⟨hp, hnp⟩
          have := card_erase_add_one hm; omega
        · have hnot : p ∉ T.filter fun y => ¬ R.Adj x y := fun hm => hnp (mem_filter.mp hm).2
          rw [ite_eq_right hnp, erase_eq_of_notMem hnot, add_zero]
      omega
    have h2 : ((Labs \ T').filter (R.Adj x)).card + (if R.Adj x q then 1 else 0) =
        ((Labs \ T).filter (R.Adj x)).card + (if R.Adj x p then 1 else 0) := by
      have hA : ((Labs \ T').filter (R.Adj x)).card =
          (((Labs \ T).erase q).filter (R.Adj x)).card + (if R.Adj x p then 1 else 0) := by
        rw [hV'_eq, filter_insert]
        by_cases hrp : R.Adj x p
        · rw [ite_eq_left hrp, ite_eq_left hrp, card_insert_of_notMem (fun hm => (mem_sdiff.mp (erase_subset _ _ (mem_filter.mp hm).1)).2 hp)]
        · rw [ite_eq_right hrp, ite_eq_right hrp, add_zero]
      have hB : ((Labs \ T).filter (R.Adj x)).card =
          (((Labs \ T).erase q).filter (R.Adj x)).card + (if R.Adj x q then 1 else 0) := by
        have hEq : ((Labs \ T).erase q).filter (R.Adj x) = ((Labs \ T).filter (R.Adj x)).erase q := by
          ext y; simp only [mem_filter, mem_erase]; tauto
        rw [hEq]
        by_cases hrq : R.Adj x q
        · rw [ite_eq_left hrq]
          have hm : q ∈ (Labs \ T).filter (R.Adj x) := mem_filter.mpr ⟨hq, hrq⟩
          have := card_erase_add_one hm; omega
        · rw [ite_eq_right hrq, erase_eq_of_notMem (fun hm => hrq (mem_filter.mp hm).2), add_zero]
      omega
    have hsplit_p : (if ¬ R.Adj x p then 1 else 0) + (if R.Adj x p then 1 else 0) = 1 := by by_cases R.Adj x p <;> simp [*]
    have hsplit_q : (if ¬ R.Adj x q then 1 else 0) + (if R.Adj x q then 1 else 0) = 1 := by by_cases R.Adj x q <;> simp [*]
    have h2p : (if ¬ R.Adj x p then 2 else 0) = 2 * (if ¬ R.Adj x p then 1 else 0) := by by_cases R.Adj x p <;> simp [*]
    have h2q : (if R.Adj x q then 2 else 0) = 2 * (if R.Adj x q then 1 else 0) := by by_cases R.Adj x q <;> simp [*]
    dsimp only [u, u']; omega
  have hsum_u : ∑ x ∈ M, u' x + 2 * (M.filter fun x => ¬ R.Adj x p).card + 2 * (M.filter fun x => R.Adj x q).card =
      ∑ x ∈ M, u x + 2 * M.card := by
    have h1 := sum_congr (s₁ := M) rfl fun x _ => hpt x
    simp only [sum_add_distrib, sum_const, smul_eq_mul] at h1
    have hp_s : ∑ x ∈ M, (if ¬ R.Adj x p then (2 : ℕ) else 0) = 2 * (M.filter fun x => ¬ R.Adj x p).card := by
      rw [← sum_filter, sum_const, smul_eq_mul, mul_comm]
    have hq_s : ∑ x ∈ M, (if R.Adj x q then (2 : ℕ) else 0) = 2 * (M.filter fun x => R.Adj x q).card := by
      rw [← sum_filter, sum_const, smul_eq_mul, mul_comm]
    rw [hp_s, hq_s, mul_comm M.card 2] at h1; exact h1
  have hM_le4 : ∀ x ∈ M, u x ≤ 4 := fun x hx => by
    have h1 := (mem_filter.mp hx).2.1; have h2 := (mem_filter.mp hx).2.2
    have ht1 := card_filter_add_neg T (R.Adj x)
    have ht2 := card_filter_add_neg (Labs \ T) (R.Adj x)
    have hV4 : (Labs \ T).card = 4 := by rw [card_sdiff_of_subset hTL, hLabs, hT4]
    dsimp only [u]; omega
  have hsum_old : ∑ x ∈ M, (4 - u x) + ∑ x ∈ M, u x = 4 * M.card := by
    rw [← sum_add_distrib]
    calc ∑ x ∈ M, (4 - u x + u x) = ∑ _x ∈ M, 4 := sum_congr rfl fun x hx => by have := hM_le4 x hx; omega
      _ = 4 * M.card := by rw [sum_const, smul_eq_mul, mul_comm]
  have hsum_new : 4 * M.card ≤ ∑ x ∈ M, (4 - u' x) + ∑ x ∈ M, u' x := by
    rw [← sum_add_distrib]
    calc 4 * M.card = ∑ _x ∈ M, 4 := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ x ∈ M, (4 - u' x + u' x) := sum_le_sum fun x _ => by omega
  have hout_le : ∑ x ∈ Rows \ M, (4 - u x) ≤ 15 - M.card := by
    have hle1 : ∀ x ∈ Rows \ M, 4 - u x ≤ 1 := fun x hx => by
      have hxR := (mem_sdiff.mp hx).1; have hxnM := (mem_sdiff.mp hx).2
      have hV4 : (Labs \ T).card = 4 := by rw [card_sdiff_of_subset hTL, hLabs, hT4]
      have ht1 := card_filter_add_neg T (R.Adj x)
      have ht2 := card_filter_add_neg (Labs \ T) (R.Adj x)
      have hnot : ¬ (2 ≤ (T.filter (R.Adj x)).card ∧ 2 ≤ ((Labs \ T).filter fun y => ¬ R.Adj x y).card) :=
        fun h => hxnM (mem_filter.mpr ⟨hxR, h⟩)
      dsimp only [u]; omega
    calc ∑ x ∈ Rows \ M, (4 - u x) ≤ ∑ _x ∈ Rows \ M, 1 := sum_le_sum hle1
      _ = (Rows \ M).card := by rw [sum_const, smul_eq_mul, mul_one]
      _ = 15 - M.card := by rw [card_sdiff_of_subset hMR, hRows]
  have hscore_old : quartetScore R Labs Rows T = ∑ x ∈ M, (4 - u x) + ∑ x ∈ Rows \ M, (4 - u x) := by
    unfold quartetScore
    rw [← sum_union Finset.disjoint_sdiff, union_sdiff_of_subset hMR]
  have hscore_new : ∑ x ∈ M, (4 - u' x) ≤ quartetScore R Labs Rows T' :=
    sum_le_sum_of_subset hMR
  have hle_max := hMax T' S' hAdm'
  have hM_le15 : M.card ≤ 15 := (card_le_card hMR).trans (by omega)
  omega

/-- Wrapper combining `cert_aug_quartet_square` and `quartet_dummy_cycle_to_c12`:
    any realizable linear forest of `j ∈ {2, 3, 4}` pairs in a quartet pool `IsQuartetPool M S U G.Adj`
    with `4 + j + 4 + #supplied = 12` (and a single-heavy extension when needed) yields `cycleGraph 12 ⊑ G`! -/
private lemma quartet_close_c12 [DecidableEq V] {G : SimpleGraph V}
    {M S U : Finset V} (hpool : IsQuartetPool M S U G.Adj) (hdisj : Disjoint M U)
    {j : ℕ} (hj : 2 ≤ j ∧ j ≤ 4)
    {pair : Fin j → V × V} (hlin : IsLinearForestPairs M pair)
    (realize : Fin j → Option V)
    (hreal_link : ∀ r : Fin j, realize r = none → G.Adj (pair r).1 (pair r).2)
    (hreal_sup : ∀ (r : Fin j) (w : V), realize r = some w →
      w ∉ M ∧ w ∉ U ∧ G.Adj (pair r).1 w ∧ G.Adj (pair r).2 w)
    (hreal_inj : ∀ (r1 r2 : Fin j) (w : V), realize r1 = some w → realize r2 = some w → r1 = r2)
    (h12 : (4 + j) + 4 + (univ.filter fun r : Fin j => (realize r).isSome).card = 12)
    (hheavy1 : ∀ a ∈ U,
      (U.filter fun y => 3 ≤ (M.filter fun x => ¬ G.Adj x y).card) = {a} →
      ∃ u ∈ M, ∃ v ∈ M, G.Adj u a ∧ G.Adj v a ∧
        let pair' : Fin (j + 1) → V × V := fun r =>
          if hr : r.val < j then pair ⟨r.val, hr⟩ else (u, v)
        IsLinearForestPairs M pair' ∧ (pairSupp pair').card ≤ 4 + j) :
    cycleGraph 12 ⊑ G := by
  obtain ⟨Sel, hSelM, hSelc, _, hcyc⟩ := cert_aug_quartet_square hpool hj hlin hheavy1
  exact (quartet_dummy_cycle_to_c12
    (by rw [hSelc, hpool.2.2.2.1]) (hdisj.mono_left hSelM) realize hreal_link
    (fun r w hw => ⟨fun hm => (hreal_sup r w hw).1 (hSelM hm), (hreal_sup r w hw).2⟩)
    hreal_inj (by rw [hSelc, hpool.2.2.2.1]; exact h12) (hSelc.symm ▸ hcyc)).2

/-- **Exterior Five-Link Count (Paper §11.4 §3.3):**
    When `5 ≤ |M ∩ C| ≤ 7`, at least 3 rows of `C \ M` have `≥ 5` links in `R ∪ B` into `M ∩ C`. -/
private lemma ext_three_rows_ge5 [DecidableEq V] {R B : SimpleGraph V}
    {Rows C M : Finset V} (hC : C.card = 10) (hMR : M ⊆ Rows) (hM10 : 10 ≤ M.card)
    (hRows : Rows.card = 15) (hCRows : C ⊆ Rows) (hHoles : (holePairs R B C).card ≤ 4)
    (hm7 : (M ∩ C).card ≤ 7) :
    3 ≤ ((C \ M).filter fun e => 5 ≤ ((M ∩ C).filter fun x => R.Adj e x ∨ B.Adj e x).card).card := by
  set MC := M ∩ C
  set Out := C \ M
  have hpart : MC.card + Out.card = 10 := by
    have hd : Disjoint MC Out := Finset.disjoint_left.mpr fun x h1 h2 => (mem_sdiff.mp h2).2 (mem_inter.mp h1).1
    have hu : MC ∪ Out = C := by
      ext x; simp only [MC, Out, mem_union, mem_inter, mem_sdiff]
      exact ⟨by rintro (⟨_, h⟩ | ⟨h, _⟩) <;> exact h, fun hx => by by_cases hm : x ∈ M <;> [exact Or.inl ⟨hm, hx⟩; exact Or.inr ⟨hx, hm⟩]⟩
    rw [← card_union_of_disjoint hd, hu, hC]
  have hm5 : 5 ≤ MC.card := by
    have h1 := card_union_add_card_inter M C
    have hun : (M ∪ C).card ≤ 15 := (card_le_card (union_subset hMR hCRows)).trans (by omega)
    change (M ∪ C).card + MC.card = M.card + C.card at h1; omega
  let hdeg (e : V) := (MC.filter fun x => ¬ R.Adj e x ∧ ¬ B.Adj e x).card
  have hsum : ∑ e ∈ Out, hdeg e ≤ 2 :=
    sum_crossHoles_le_two sdiff_subset inter_subset_right
      (Finset.disjoint_left.mpr fun x h1 h2 => (mem_sdiff.mp h1).2 (mem_inter.mp h2).1) hHoles
  have hdeg_eq : ∀ e ∈ Out, ((MC.filter fun x => R.Adj e x ∨ B.Adj e x).card) + hdeg e = MC.card := by
    intro e _
    have htot := card_filter_add_neg MC (fun x => R.Adj e x ∨ B.Adj e x)
    have hEq : MC.filter (fun x => ¬ (R.Adj e x ∨ B.Adj e x)) = MC.filter fun x => ¬ R.Adj e x ∧ ¬ B.Adj e x := by
      ext x; simp only [mem_filter, not_or]
    rw [hEq] at htot; exact htot
  -- Count bad rows in `Out` (`< 5` links, i.e. `MC.card - 4 ≤ hdeg e`)!
  let Bad := Out.filter fun e => ¬ 5 ≤ (MC.filter fun x => R.Adj e x ∨ B.Adj e x).card
  have hBad_le : Bad.card ≤ Out.card - 3 := by
    have hmul : (MC.card - 4) * Bad.card ≤ 2 := by
      calc (MC.card - 4) * Bad.card = ∑ _e ∈ Bad, (MC.card - 4) := by rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ e ∈ Bad, hdeg e := sum_le_sum fun e he => by
            have := hdeg_eq e (mem_filter.mp he).1; have := (mem_filter.mp he).2; omega
        _ ≤ ∑ e ∈ Out, hdeg e := sum_le_sum_of_subset (filter_subset _ _)
        _ ≤ 2 := hsum
    rcases (by omega : MC.card = 5 ∨ MC.card = 6 ∨ MC.card = 7) with h5 | h6 | h7
    · rw [h5] at hmul; omega
    · rw [h6] at hmul; omega
    · rw [h7] at hmul; omega
  have htot := card_filter_add_neg Out (fun e => 5 ≤ (MC.filter fun x => R.Adj e x ∨ B.Adj e x).card)
  change _ + Bad.card = Out.card at htot; omega

private lemma nodup_four_of_card_four {α : Type*} [DecidableEq α] {a b c d : α}
    (h : ({a, b, c, d} : Finset α).card = 4) : ([a, b, c, d] : List α).Nodup := by
  have h1 : ∀ x y z w : α, ({x, y, z, w} : Finset α).card = 4 → x ≠ y := by
    intro x y z w hc hEq; subst hEq
    rw [insert_eq_of_mem (mem_insert_self x {z, w})] at hc
    have := card_insert_le x {z, w}; have := card_insert_le z {w}; simp at *; omega
  have hab := h1 a b c d h
  have hac := h1 a c b d (by convert h using 2 <;> (ext z; simp only [mem_insert, mem_singleton]; tauto))
  have had := h1 a d b c (by convert h using 2 <;> (ext z; simp only [mem_insert, mem_singleton]; tauto))
  have hbc := h1 b c a d (by convert h using 2 <;> (ext z; simp only [mem_insert, mem_singleton]; tauto))
  have hbd := h1 b d a c (by convert h using 2 <;> (ext z; simp only [mem_insert, mem_singleton]; tauto))
  have hcd := h1 c d a b (by convert h using 2 <;> (ext z; simp only [mem_insert, mem_singleton]; tauto))
  simp [hab, hac, had, hbc, hbd, hcd]

/-- **Large-Defect Blue Bounds (Paper §11.4 §3.3, Steps 1-3):**
    When `10 ≤ |M|` and `p ∈ T` has `6 ≤ d_p`, every `w ≠ p` outside `M ∪ (Labs \ T)` has
    `≤ 1` blue neighbor in `M`, and `edgeCountIn B M ≤ 1`. -/
private theorem aug_large_defect_B_bounds [DecidableEq V] {R B : SimpleGraph V} (hRB : Disjoint R B)
    {Labs Rows T S : Finset V}
    (hLabs : Labs.card = 8) (hRows : Rows.card = 15) (hdisj : Disjoint Labs Rows)
    (hcross : ∀ a ∈ Labs, ∀ r ∈ Rows, R.Adj a r ∨ B.Adj a r)
    (hAdm : IsAdmissible R Labs Rows T S)
    (hMax : ∀ T' S' : Finset V, IsAdmissible R Labs Rows T' S' →
      quartetScore R Labs Rows T' ≤ quartetScore R Labs Rows T)
    (hM10 : 10 ≤ (quartetM R Labs Rows T).card)
    (hnoR : ¬ (cycleGraph 12 ⊑ R)) (hnoB : ¬ (cycleGraph 12 ⊑ B))
    {p : V} (hp : p ∈ T) (hdp6 : 6 ≤ ((quartetM R Labs Rows T).filter fun x => ¬ R.Adj x p).card) :
    (∀ w : V, w ∉ quartetM R Labs Rows T → w ∉ Labs \ T → w ≠ p →
      ((quartetM R Labs Rows T).filter (B.Adj w)).card ≤ 1) ∧
    edgeCountIn B (quartetM R Labs Rows T) ≤ 1 := by
  let M := quartetM R Labs Rows T
  change 10 ≤ M.card at hM10
  change 6 ≤ (M.filter fun x => ¬ R.Adj x p).card at hdp6
  have ⟨hTL, hT4, hSR, hS3, hSrow, hST, hSV⟩ := hAdm
  have hMR : M ⊆ Rows := filter_subset _ _
  have hM_le15 : M.card ≤ 15 := (card_le_card hMR).trans (by omega)
  obtain ⟨hpoolR, hpoolB⟩ := isQuartetPool_of_admissible hRB hLabs hdisj hcross hAdm hM10 hnoR hnoB
  let Vset := Labs \ T
  have hV4 : Vset.card = 4 := by rw [card_sdiff_of_subset hTL, hLabs, hT4]
  have hdisj_MV : Disjoint M Vset := hdisj.symm.mono hMR sdiff_subset
  let P := M.filter (B.Adj p)
  have hP_eq : P = M.filter fun x => ¬ R.Adj x p := by
    ext x; simp only [P, mem_filter]
    exact ⟨fun ⟨hx, hB⟩ => ⟨hx, (rb_adj_iff_not hRB hcross (hMR hx) (hTL hp)).mp hB.symm⟩,
      fun ⟨hx, hnR⟩ => ⟨hx, ((rb_adj_iff_not hRB hcross (hMR hx) (hTL hp)).mpr hnR).symm⟩⟩
  have hP6 : 6 ≤ P.card := by rw [hP_eq]; exact hdp6
  -- Step 1 (§3.1): every `q ∈ Vset` has `4 ≤ (M.filter (B.Adj q)).card`!
  have hdeg_V : ∀ q ∈ Vset, 4 ≤ (M.filter (B.Adj q)).card := by
    intro q hq
    by_contra hlt4
    have hq_eq : M.filter (R.Adj q) = M.filter fun x => ¬ B.Adj q x := by
      ext x; simp only [mem_filter]
      exact ⟨fun ⟨hx, hR⟩ => ⟨hx, fun hB => SimpleGraph.disjoint_left.mp hRB q x hR hB⟩,
        fun ⟨hx, hnB⟩ => ⟨hx, not_not.mp ((rb_adj_iff_not hRB hcross (hMR hx) (mem_sdiff.mp hq).1).not.mp fun h => hnB h.symm) |>.symm⟩⟩
    have htot := card_filter_add_neg M (B.Adj q)
    have hdq_ge : M.card - 3 ≤ (M.filter fun x => R.Adj x q).card := by
      have hsym : (M.filter fun x => R.Adj x q) = M.filter (R.Adj q) := by ext x; simp only [mem_filter, SimpleGraph.adj_comm]
      rw [hsym, hq_eq]; omega
    -- Count occurrences on `M \ S` (at most 1 miss per label in `S`)!
    have hMS_c : (M \ S).card = M.card - 3 := by rw [card_sdiff_of_subset (support_sub_quartetM hLabs hAdm), hS3]
    have hp_MS : 5 ≤ ((M \ S).filter fun x => ¬ R.Adj x p).card := by
      have hsub : M.filter (fun x => ¬ R.Adj x p) ⊆ ((M \ S).filter fun x => ¬ R.Adj x p) ∪ (S.filter fun x => ¬ R.Adj x p) :=
        fun x hx => by by_cases hxS : x ∈ S <;> [exact mem_union_right _ (mem_filter.mpr ⟨hxS, (mem_filter.mp hx).2⟩);
          exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_filter.mp hx).1, hxS⟩, (mem_filter.mp hx).2⟩)]
      have := (card_le_card hsub).trans (card_union_le _ _); have := hST p hp; omega
    have hq_MS : M.card - 4 ≤ ((M \ S).filter fun x => R.Adj x q).card := by
      have hsub : M.filter (fun x => R.Adj x q) ⊆ ((M \ S).filter fun x => R.Adj x q) ∪ (S.filter fun x => R.Adj x q) :=
        fun x hx => by by_cases hxS : x ∈ S <;> [exact mem_union_right _ (mem_filter.mpr ⟨hxS, (mem_filter.mp hx).2⟩);
          exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_filter.mp hx).1, hxS⟩, (mem_filter.mp hx).2⟩)]
      have := (card_le_card hsub).trans (card_union_le _ _); have := hSV q hq; omega
    have hcomm : 3 ≤ ((M \ S).filter fun x => ¬ R.Adj x p ∧ R.Adj x q).card := by
      have hcu := card_union_add_card_inter ((M \ S).filter fun x => ¬ R.Adj x p) ((M \ S).filter fun x => R.Adj x q)
      have hun : (((M \ S).filter fun x => ¬ R.Adj x p) ∪ ((M \ S).filter fun x => R.Adj x q)).card ≤ M.card - 3 :=
        (card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))).trans (by omega)
      have hEq : ((M \ S).filter fun x => ¬ R.Adj x p) ∩ ((M \ S).filter fun x => R.Adj x q) =
          (M \ S).filter fun x => ¬ R.Adj x p ∧ R.Adj x q := by ext x; simp only [mem_inter, mem_filter]; tauto
      rw [hEq] at hcu; omega
    exact score_exchange_general hRB hLabs hRows hcross hAdm hMax hpoolR hpoolB hp hq
      hcomm
      (by change 3 ≤ ((M \ S).filter fun x => ¬ R.Adj x p).card; omega)
      (by change 3 ≤ ((M \ S).filter fun x => R.Adj x q).card; omega)
      (by change 15 + M.card < 2 * ((M.filter fun x => ¬ R.Adj x p).card + (M.filter fun x => R.Adj x q).card); omega)
  -- Step 2 (§3.3 `j = 2` in blue on `Vset`): no two distinct exterior vertices supply different blue pairs in `M`!
  have hno_two_sup_B : ∀ w1 w2 a b c d : V, w1 ∉ M → w1 ∉ Vset → w2 ∉ M → w2 ∉ Vset → w1 ≠ w2 →
      a ∈ M → b ∈ M → c ∈ M → d ∈ M → a ≠ b → c ≠ d → ({a, b} : Finset V) ≠ {c, d} →
      B.Adj w1 a → B.Adj w1 b → B.Adj w2 c → B.Adj w2 d → False := by
    intro w1 w2 a b c d hw1M hw1V hw2M hw2V hw12 ha hb hc hd hab hcd hne ea1 ea2 eb1 eb2
    let p2 : Fin 2 → V × V := fun r => if r.val = 0 then (a, b) else (c, d)
    have hlin2 : IsLinearForestPairs M p2 := isLinearForestPairs_two ha hb hc hd hab hcd hne
    have hsupp_ge3 : 3 ≤ (pairSupp p2).card := by
      have hsub1 : ({a, b} : Finset V) ⊆ pairSupp p2 := fun x hx => mem_biUnion.mpr ⟨0, mem_univ _, hx⟩
      have hsub2 : ({c, d} : Finset V) ⊆ pairSupp p2 := fun x hx => mem_biUnion.mpr ⟨1, mem_univ _, hx⟩
      by_contra hlt3
      have h2l : ({a, b} : Finset V).card = 2 := card_pair hab
      have h2r : ({c, d} : Finset V).card = 2 := card_pair hcd
      have he1 := Finset.eq_of_subset_of_card_le hsub1 (by omega)
      have he2 := Finset.eq_of_subset_of_card_le hsub2 (by omega)
      exact hne (he1.trans he2.symm)
    have hsupp_le4 : (pairSupp p2).card ≤ 4 := pairSupp_card_le p2
    let real2 : Fin 2 → Option V := fun r => if r.val = 0 then some w1 else some w2
    apply hnoB
    refine quartet_close_c12 hpoolB hdisj_MV (by decide) hlin2 real2
      (fun r h => by fin_cases r <;> simp [real2] at h)
      (fun r w h => by
        fin_cases r <;> simp [real2] at h <;> subst h <;> dsimp only [p2]
        · exact ⟨hw1M, hw1V, ea1.symm, ea2.symm⟩
        · exact ⟨hw2M, hw2V, eb1.symm, eb2.symm⟩)
      (fun r1 r2 w h1 h2 => by
        fin_cases r1 <;> fin_cases r2 <;> simp [real2] at h1 h2 ⊢
        · exact hw12 (h1.trans h2.symm)
        · exact hw12 (h2.trans h1.symm))
      (by
        have h2 : (univ.filter fun r : Fin 2 => (real2 r).isSome).card = 2 := by
          have hEq : univ.filter (fun r : Fin 2 => (real2 r).isSome) = univ := by
            ext r; fin_cases r <;> simp [real2]
          rw [hEq, card_univ, Fintype.card_fin]
        rw [h2])
      (fun a0 ha0 _ => by
        let N := M.filter (B.Adj a0)
        have hN4 : 4 ≤ N.card := hdeg_V a0 ha0
        obtain ⟨u, huN, v, hvN, _, hlin3, hsupp3⟩ :=
          linear_forest_extend_from hlin2 (subset_refl N) (filter_subset _ _) (by omega) (by omega)
        refine ⟨u, (mem_filter.mp huN).1, v, (mem_filter.mp hvN).1, (mem_filter.mp huN).2.symm, (mem_filter.mp hvN).2.symm, hlin3, ?_⟩
        rw [hsupp3]
        have h1 := card_insert_le u (insert v (pairSupp p2))
        have h2 := card_insert_le v (pairSupp p2); omega)
  -- Corollaries of `hno_two_sup_B`: any `w ≠ p` (`w ∉ M ∪ Vset`) has `≤ 1` blue neighbor in `M`!
  have hother_B_le1 : ∀ w : V, w ∉ M → w ∉ Vset → w ≠ p → (M.filter (B.Adj w)).card ≤ 1 := by
    intro w hwM hwV hwp; by_contra hgt1
    obtain ⟨a, haf, b, hbf, hab⟩ := exists_two_of_card_ge2 (by omega : 2 ≤ (M.filter (B.Adj w)).card)
    have hP_rem : 4 ≤ ((P.erase a).erase b).card := by
      have h1 := Finset.pred_card_le_card_erase (s := P) (a := a)
      have h2 := Finset.pred_card_le_card_erase (s := P.erase a) (a := b); omega
    obtain ⟨c, hce, d, hde, hcd⟩ := exists_two_of_card_ge2 (by omega : 2 ≤ ((P.erase a).erase b).card)
    have hne : ({a, b} : Finset V) ≠ {c, d} := fun hE => by
      have hc_in : c ∈ ({a, b} : Finset V) := hE ▸ mem_insert_self c {d}
      simp only [mem_insert, mem_singleton] at hc_in
      rcases hc_in with rfl | rfl
      · exact (mem_erase.mp (mem_erase.mp hce).2).1 rfl
      · exact (mem_erase.mp hce).1 rfl
    exact hno_two_sup_B w p a b c d hwM hwV
      (fun hm => Finset.disjoint_left.mp hdisj (hTL hp) (hMR hm))
      (fun hm => (mem_sdiff.mp hm).2 hp) hwp
      (mem_filter.mp haf).1 (mem_filter.mp hbf).1
      (mem_filter.mp (erase_subset _ _ (erase_subset _ _ hce))).1
      (mem_filter.mp (erase_subset _ _ (erase_subset _ _ hde))).1
      hab hcd hne (mem_filter.mp haf).2 (mem_filter.mp hbf).2
      (mem_filter.mp (erase_subset _ _ (erase_subset _ _ hce))).2
      (mem_filter.mp (erase_subset _ _ (erase_subset _ _ hde))).2
  -- Step 3 (§3.3 `j = 3` in blue on `Vset`): at most ONE blue edge inside `M`!
  have hB_edges_le1 : edgeCountIn B M ≤ 1 := by
    by_contra hgt1
    have h4 : 4 ≤ ((M ×ˢ M).filter fun q => B.Adj q.1 q.2).card := by
      have := two_mul_edgeCountIn B M
      change 2 * edgeCountIn B M = ((M ×ˢ M).filter fun q => B.Adj q.1 q.2).card at this; omega
    obtain ⟨e1, he1f⟩ := Finset.card_pos.mp (by omega : 0 < ((M ×ˢ M).filter fun q => B.Adj q.1 q.2).card)
    set x1 := e1.1; set y1 := e1.2
    have hx1M : x1 ∈ M := (mem_product.mp (mem_filter.mp he1f).1).1
    have hy1M : y1 ∈ M := (mem_product.mp (mem_filter.mp he1f).1).2
    have hxy1 : B.Adj x1 y1 := (mem_filter.mp he1f).2
    have hrem_pos : 0 < ((((M ×ˢ M).filter fun q => B.Adj q.1 q.2).erase (x1, y1)).erase (y1, x1)).card := by
      have h1 := Finset.pred_card_le_card_erase (s := (M ×ˢ M).filter fun q => B.Adj q.1 q.2) (a := (x1, y1))
      have h2 := Finset.pred_card_le_card_erase (s := ((M ×ˢ M).filter fun q => B.Adj q.1 q.2).erase (x1, y1)) (a := (y1, x1))
      omega
    obtain ⟨e2, he2e⟩ := Finset.card_pos.mp hrem_pos
    set x2 := e2.1; set y2 := e2.2
    have he2_ne_rev : (x2, y2) ≠ (y1, x1) := (mem_erase.mp he2e).1
    have he2_ne_fwd : (x2, y2) ≠ (x1, y1) := (mem_erase.mp (mem_erase.mp he2e).2).1
    have he2f := (mem_erase.mp (mem_erase.mp he2e).2).2
    have hx2M : x2 ∈ M := (mem_product.mp (mem_filter.mp he2f).1).1
    have hy2M : y2 ∈ M := (mem_product.mp (mem_filter.mp he2f).1).2
    have hxy2 : B.Adj x2 y2 := (mem_filter.mp he2f).2
    have hne12 : ({x1, y1} : Finset V) ≠ {x2, y2} := fun hE => by
      have h1 : x2 ∈ ({x1, y1} : Finset V) := hE.symm ▸ mem_insert_self x2 {y2}
      have h2 : y2 ∈ ({x1, y1} : Finset V) := hE.symm ▸ mem_insert_of_mem (mem_singleton_self y2)
      simp only [mem_insert, mem_singleton] at h1 h2
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exact hxy2.ne (h1.trans h2.symm)
      · exact he2_ne_fwd (Prod.ext h1 h2)
      · exact he2_ne_rev (Prod.ext h1 h2)
      · exact hxy2.ne (h1.trans h2.symm)
    let f0 : Fin 2 → V × V := fun r => if r.val = 0 then (x1, y1) else (x2, y2)
    have hlin0 : IsLinearForestPairs M f0 := isLinearForestPairs_two hx1M hy1M hx2M hy2M hxy1.ne hxy2.ne hne12
    set L := pairSupp f0 with hL_def
    have hL_ge3 : 3 ≤ L.card := by
      have hsub1 : ({x1, y1} : Finset V) ⊆ L := fun z hz => mem_biUnion.mpr ⟨0, mem_univ _, hz⟩
      have hsub2 : ({x2, y2} : Finset V) ⊆ L := fun z hz => mem_biUnion.mpr ⟨1, mem_univ _, hz⟩
      by_contra hlt3
      have h2l : ({x1, y1} : Finset V).card = 2 := card_pair hxy1.ne
      have h2r : ({x2, y2} : Finset V).card = 2 := card_pair hxy2.ne
      exact hne12 ((Finset.eq_of_subset_of_card_le hsub1 (by omega)).trans (Finset.eq_of_subset_of_card_le hsub2 (by omega)).symm)
    have hL_le4 : L.card ≤ 4 := pairSupp_card_le f0
    -- Helper: close `C_{12}` in `B` once we have `(u1, u2)` in `P` extending `f0` and (if unique heavy `a`) `(v1, v2)` in `N_B(a)`!
    let HeavyB := Vset.filter fun y => 3 ≤ (M.filter fun x => ¬ B.Adj x y).card
    have hfinish_j3 : ∀ (u1 u2 : V), u1 ∈ P → u2 ∈ P →
        let f3 : Fin 3 → V × V := fun r => if hr : r.val < 2 then f0 ⟨r.val, hr⟩ else (u1, u2)
        IsLinearForestPairs M f3 →
        (∀ a ∈ Vset, HeavyB = {a} → ∃ v1 ∈ M, ∃ v2 ∈ M, B.Adj v1 a ∧ B.Adj v2 a ∧
          let f4 : Fin 4 → V × V := fun r => if hr : r.val < 3 then f3 ⟨r.val, hr⟩ else (v1, v2)
          IsLinearForestPairs M f4 ∧ (pairSupp f4).card ≤ 7) → False := by
      intro u1 u2 hu1P hu2P f3 hlin3 hhv
      let real3 : Fin 3 → Option V := fun r => if r.val < 2 then none else some p
      apply hnoB
      refine quartet_close_c12 hpoolB hdisj_MV (by decide) hlin3 real3
        (fun r h => by
          fin_cases r <;> simp [real3, f3, f0] at h ⊢
          · exact hxy1
          · exact hxy2)
        (fun r w h => by
          fin_cases r <;> simp [real3] at h
          subst h; dsimp only [f3]
          exact ⟨fun hm => Finset.disjoint_left.mp hdisj (hTL hp) (hMR hm),
            fun hm => (mem_sdiff.mp hm).2 hp, (mem_filter.mp hu1P).2.symm, (mem_filter.mp hu2P).2.symm⟩)
        (fun r1 r2 w h1 h2 => by
          fin_cases r1 <;> fin_cases r2 <;> simp [real3] at h1 h2 ⊢)
        (by
          have h1 : (univ.filter fun r : Fin 3 => (real3 r).isSome).card = 1 := by
            have hEq : univ.filter (fun r : Fin 3 => (real3 r).isSome) = {2} := by
              ext r; fin_cases r <;> simp [real3]
            rw [hEq, card_singleton]
          rw [h1])
        hhv
    -- Helper: from ANY `f_nv : Fin 4` extending `f0` by `(v1, v2)` then `(u1, u2)` (`|supp| ≤ 7`), swap indices 2,3 and finish!
    have hfinish_swap : ∀ (a : V) (ha : a ∈ Vset) (hHa : HeavyB = {a}) (v1 v2 u1 u2 : V),
        v1 ∈ M → v2 ∈ M → B.Adj v1 a → B.Adj v2 a → u1 ∈ P → u2 ∈ P →
        let f_tmp : Fin 4 → V × V := fun r =>
          match r.val with | 0 => (x1, y1) | 1 => (x2, y2) | 2 => (v1, v2) | _ => (u1, u2)
        IsLinearForestPairs M f_tmp → (pairSupp f_tmp).card ≤ 7 → False := by
      intro a ha hHa v1 v2 u1 u2 hv1M hv2M hv1a hv2a hu1P hu2P f_tmp hlin_tmp hsupp_tmp
      let f3 : Fin 3 → V × V := fun r => if hr : r.val < 2 then f0 ⟨r.val, hr⟩ else (u1, u2)
      let f4 : Fin 4 → V × V := fun r => if hr : r.val < 3 then f3 ⟨r.val, hr⟩ else (v1, v2)
      let ι3 : Fin 3 → Fin 4 := fun r => match r.val with | 0 => 0 | 1 => 1 | _ => 3
      let ι4 : Fin 4 → Fin 4 := fun r => match r.val with | 0 => 0 | 1 => 1 | 2 => 3 | _ => 2
      have hι3 : Function.Injective ι3 := by intro i j h; fin_cases i <;> fin_cases j <;> simp [ι3] at h ⊢
      have hι4 : Function.Injective ι4 := by intro i j h; fin_cases i <;> fin_cases j <;> simp [ι4] at h ⊢
      have hf3_eq : f3 = f_tmp ∘ ι3 := by funext r; fin_cases r <;> rfl
      have hf4_eq : f4 = f_tmp ∘ ι4 := by funext r; fin_cases r <;> rfl
      have hlin3 : IsLinearForestPairs M f3 := hf3_eq ▸ isLinearForestPairs_sub_fin hlin_tmp ι3 hι3
      have hlin4 : IsLinearForestPairs M f4 := hf4_eq ▸ isLinearForestPairs_sub_fin hlin_tmp ι4 hι4
      have hsupp4_le : (pairSupp f4).card ≤ 7 := by
        have hsub : pairSupp f4 ⊆ pairSupp f_tmp := fun z hz => by
          obtain ⟨r, _, hr⟩ := mem_biUnion.mp hz; rw [hf4_eq] at hr
          exact mem_biUnion.mpr ⟨ι4 r, mem_univ _, hr⟩
        exact (card_le_card hsub).trans hsupp_tmp
      refine hfinish_j3 u1 u2 hu1P hu2P hlin3 fun a' ha' hHa' => ?_
      have hae : a' = a := mem_singleton.mp (hHa ▸ (hHa'.symm ▸ mem_singleton_self a'))
      subst hae
      exact ⟨v1, hv1M, v2, hv2M, hv1a, hv2a, hlin4, hsupp4_le⟩
    by_cases hH1 : HeavyB.card = 1
    · obtain ⟨a, hHa⟩ := card_eq_one.mp hH1
      have haV : a ∈ Vset := (mem_filter.mp (hHa ▸ mem_singleton_self a)).1
      let N := M.filter (B.Adj a)
      have hN4 : 4 ≤ N.card := hdeg_V a haV
      -- Subcase A: `L.card = 3`!
      by_cases hL3 : L.card = 3
      · obtain ⟨v1, hv1N, v2, hv2N, _, hlin_1, hsupp_1⟩ :=
          linear_forest_extend_from hlin0 (subset_refl N) (filter_subset _ _) (by rw [← hL_def]; omega) (by rw [← hL_def]; omega)
        set f1 : Fin 3 → V × V := fun r => if hr : r.val < 2 then f0 ⟨r.val, hr⟩ else (v1, v2)
        have hsupp1_le5 : (pairSupp f1).card ≤ 5 := by
          rw [hsupp_1, ← hL_def]; have := card_insert_le v1 (insert v2 L); have := card_insert_le v2 L; omega
        have hsupp1_ge4 : 4 ≤ (pairSupp f1).card := by
          obtain ⟨bs, _, _, _, _, hblen, _, hmap, _⟩ := isLinearForestPairs_to_blocks hlin_1
          have hbpos : 1 ≤ bs.length := by
            by_contra h0; obtain ⟨b, hb, _⟩ := hmap 0
            have hnil : bs = [] := List.eq_nil_of_length_eq_zero (by omega); rw [hnil] at hb; simp at hb
          omega
        obtain ⟨u1, hu1P, u2, hu2P, _, hlin_2, hsupp_2⟩ :=
          linear_forest_extend_from hlin_1 (subset_refl P) (filter_subset _ _) (by omega) (by omega)
        set f2 : Fin 4 → V × V := fun r => if hr : r.val < 3 then f1 ⟨r.val, hr⟩ else (u1, u2)
        have hf2_eq : f2 = fun r : Fin 4 => match r.val with | 0 => (x1, y1) | 1 => (x2, y2) | 2 => (v1, v2) | _ => (u1, u2) := by
          funext r; fin_cases r <;> rfl
        have hsupp2_le7 : (pairSupp f2).card ≤ 7 := by
          rw [hsupp_2]; have := card_insert_le u1 (insert u2 (pairSupp f1)); have := card_insert_le u2 (pairSupp f1); omega
        exact hfinish_swap a haV hHa v1 v2 u1 u2 (mem_filter.mp hv1N).1 (mem_filter.mp hv2N).1
          (mem_filter.mp hv1N).2.symm (mem_filter.mp hv2N).2.symm hu1P hu2P (hf2_eq ▸ hlin_2) (hf2_eq ▸ hsupp2_le7)
      · -- `L.card = 4` (`f0` is a matching of 2 disjoint edges `(x1, y1)` and `(x2, y2)`)!
        have hL4 : L.card = 4 := by omega
        by_cases hLN : (L ∩ N).Nonempty
        · have hLN1 : 1 ≤ (L ∩ N).card := Finset.card_pos.mpr hLN
          obtain ⟨v1, hv1LN, v2, hv2N, _, hlin_1, hsupp_1⟩ :=
            linear_forest_extend_from (A := L ∩ N) (N := N) hlin0 inter_subset_right (filter_subset _ _) (by rw [← hL_def]; omega) (by rw [← hL_def]; omega)
          set f1 : Fin 3 → V × V := fun r => if hr : r.val < 2 then f0 ⟨r.val, hr⟩ else (v1, v2)
          have hsupp1_le5 : (pairSupp f1).card ≤ 5 := by
            rw [hsupp_1, ← hL_def, insert_eq_of_mem (mem_insert_of_mem (mem_inter.mp hv1LN).1)]
            have := card_insert_le v2 L; omega
          have hsupp1_ge4 : 4 ≤ (pairSupp f1).card := by
            rw [hsupp_1, ← hL_def]; exact hL4 ▸ card_le_card ((subset_insert v2 L).trans (subset_insert v1 _))
          obtain ⟨u1, hu1P, u2, hu2P, _, hlin_2, hsupp_2⟩ :=
            linear_forest_extend_from hlin_1 (subset_refl P) (filter_subset _ _) (by omega) (by omega)
          set f2 : Fin 4 → V × V := fun r => if hr : r.val < 3 then f1 ⟨r.val, hr⟩ else (u1, u2)
          have hf2_eq : f2 = fun r : Fin 4 => match r.val with | 0 => (x1, y1) | 1 => (x2, y2) | 2 => (v1, v2) | _ => (u1, u2) := by
            funext r; fin_cases r <;> rfl
          have hsupp2_le7 : (pairSupp f2).card ≤ 7 := by
            rw [hsupp_2]; have := card_insert_le u1 (insert u2 (pairSupp f1)); have := card_insert_le u2 (pairSupp f1); omega
          exact hfinish_swap a haV hHa v1 v2 u1 u2 (mem_filter.mp (mem_inter.mp hv1LN).2).1 (mem_filter.mp hv2N).1
            (mem_filter.mp (mem_inter.mp hv1LN).2).2.symm (mem_filter.mp hv2N).2.symm hu1P hu2P (hf2_eq ▸ hlin_2) (hf2_eq ▸ hsupp2_le7)
        · by_cases hLP : (L ∩ P).Nonempty
          · -- `L` meets `P`: pick `N`-pair first; if it touches `L` then `supp1 ≤ 5`, else `supp1 = 6` (`sat = 0`) so start `P`-pair in `L ∩ P`!
            obtain ⟨v1, hv1N, v2, hv2N, hv12, hlin_1, hsupp_1⟩ :=
              linear_forest_extend_from hlin0 (subset_refl N) (filter_subset _ _) (by rw [← hL_def]; omega) (by rw [← hL_def]; omega)
            set f1 : Fin 3 → V × V := fun r => if hr : r.val < 2 then f0 ⟨r.val, hr⟩ else (v1, v2)
            have hsupp1_ge4 : 4 ≤ (pairSupp f1).card := by
              rw [hsupp_1, ← hL_def]; exact hL4 ▸ card_le_card ((subset_insert v2 L).trans (subset_insert v1 _))
            by_cases hle5 : (pairSupp f1).card ≤ 5
            · obtain ⟨u1, hu1P, u2, hu2P, _, hlin_2, hsupp_2⟩ :=
                linear_forest_extend_from hlin_1 (subset_refl P) (filter_subset _ _) (by omega) (by omega)
              set f2 : Fin 4 → V × V := fun r => if hr : r.val < 3 then f1 ⟨r.val, hr⟩ else (u1, u2)
              have hf2_eq : f2 = fun r : Fin 4 => match r.val with | 0 => (x1, y1) | 1 => (x2, y2) | 2 => (v1, v2) | _ => (u1, u2) := by
                funext r; fin_cases r <;> rfl
              have hsupp2_le7 : (pairSupp f2).card ≤ 7 := by
                rw [hsupp_2]; have := card_insert_le u1 (insert u2 (pairSupp f1)); have := card_insert_le u2 (pairSupp f1); omega
              exact hfinish_swap a haV hHa v1 v2 u1 u2 (mem_filter.mp hv1N).1 (mem_filter.mp hv2N).1
                (mem_filter.mp hv1N).2.symm (mem_filter.mp hv2N).2.symm hu1P hu2P (hf2_eq ▸ hlin_2) (hf2_eq ▸ hsupp2_le7)
            · have hsupp1_6 : (pairSupp f1).card = 6 := by
                have := pairSupp_card_le f1; omega
              have hLP1 : 1 ≤ (L ∩ P).card := Finset.card_pos.mpr hLP
              obtain ⟨u1, hu1LP, u2, hu2P, _, hlin_2, hsupp_2⟩ :=
                linear_forest_extend_from (A := L ∩ P) (N := P) hlin_1 inter_subset_right (filter_subset _ _) (by omega) (by omega)
              set f2 : Fin 4 → V × V := fun r => if hr : r.val < 3 then f1 ⟨r.val, hr⟩ else (u1, u2)
              have hf2_eq : f2 = fun r : Fin 4 => match r.val with | 0 => (x1, y1) | 1 => (x2, y2) | 2 => (v1, v2) | _ => (u1, u2) := by
                funext r; fin_cases r <;> rfl
              have hu1_in : u1 ∈ pairSupp f1 := by rw [hsupp_1, ← hL_def]; exact mem_insert_of_mem (mem_insert_of_mem (mem_inter.mp hu1LP).1)
              have hsupp2_le7 : (pairSupp f2).card ≤ 7 := by
                rw [hsupp_2, insert_eq_of_mem (mem_insert_of_mem hu1_in)]
                have := card_insert_le u2 (pairSupp f1); omega
              exact hfinish_swap a haV hHa v1 v2 u1 u2 (mem_filter.mp hv1N).1 (mem_filter.mp hv2N).1
                (mem_filter.mp hv1N).2.symm (mem_filter.mp hv2N).2.symm (mem_inter.mp hu1LP).2 hu2P (hf2_eq ▸ hlin_2) (hf2_eq ▸ hsupp2_le7)
          · -- `L` is disjoint from BOTH `N` and `P`!
            have hdLN : Disjoint L N := Finset.disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hLN)
            have hdLP : Disjoint L P := Finset.disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hLP)
            by_cases hPN : (P ∩ N).Nonempty
            · -- `c ∈ P ∩ N`, `b ∈ N.erase c`, `e ∈ (P.erase c).erase b`: blocks `[[x1, y1], [x2, y2], [b, c, e]]`!
              obtain ⟨c, hcPN⟩ := hPN
              have hcP := (mem_inter.mp hcPN).1; have hcN := (mem_inter.mp hcPN).2
              obtain ⟨b, hbe⟩ := Finset.card_pos.mp (by rw [card_erase_of_mem hcN]; omega : 0 < (N.erase c).card)
              have hbc := (mem_erase.mp hbe).1; have hbN := (mem_erase.mp hbe).2
              have hepos : 0 < ((P.erase c).erase b).card := by
                have h1 := Finset.pred_card_le_card_erase (s := P) (a := c)
                have h2 := Finset.pred_card_le_card_erase (s := P.erase c) (a := b); omega
              obtain ⟨e, hee⟩ := Finset.card_pos.mp hepos
              have heb := (mem_erase.mp hee).1
              have hec := (mem_erase.mp (mem_erase.mp hee).2).1
              have heP := (mem_erase.mp (mem_erase.mp hee).2).2
              -- Since `L.card = 4`, `x1, y1, x2, y2` are pairwise distinct and disjoint from `{b, c, e}`!
              have hL_eq4 : L = {x1, y1, x2, y2} := by
                ext z; simp only [L, pairSupp, mem_biUnion, mem_univ, true_and, mem_insert, mem_singleton]
                constructor
                · rintro ⟨r, hr⟩; fin_cases r <;> simp only [f0] at hr <;> tauto
                · rintro (rfl | rfl | rfl | rfl)
                  · exact ⟨0, by simp [f0]⟩
                  · exact ⟨0, by simp [f0]⟩
                  · exact ⟨1, by simp [f0]⟩
                  · exact ⟨1, by simp [f0]⟩
              have h4_nd : ([x1, y1, x2, y2] : List V).Nodup :=
                nodup_four_of_card_four (hL_eq4 ▸ hL4)
              let f_tmp : Fin 4 → V × V := fun r =>
                match r.val with | 0 => (x1, y1) | 1 => (x2, y2) | 2 => (b, c) | _ => (c, e)
              have hdisj_L3 : ∀ z ∈ ([x1, y1, x2, y2] : List V), ∀ w ∈ ([b, c, e] : List V), z ≠ w := by
                intro z hz w hw hEq; subst hEq
                have hzL : z ∈ L := by rw [hL_eq4]; simp at hz ⊢; exact hz
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
                rcases hw with rfl | rfl | rfl
                · exact Finset.disjoint_left.mp hdLN hzL hbN
                · exact Finset.disjoint_left.mp hdLN hzL hcN
                · exact Finset.disjoint_left.mp hdLP hzL heP
              have hnd7 : ([[x1, y1], [x2, y2], [b, c, e]] : List (List V)).flatten.Nodup := by
                change ([x1, y1, x2, y2] ++ [b, c, e]).Nodup
                rw [List.nodup_append]
                exact ⟨h4_nd, by simp [hbc, heb.symm, hec.symm], hdisj_L3⟩
              have hsub7 : ∀ z ∈ ([[x1, y1], [x2, y2], [b, c, e]] : List (List V)).flatten, z ∈ M := by
                intro z hz; simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.cons_append, List.nil_append,
                  List.mem_cons, List.not_mem_nil, or_false] at hz
                rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · exact hx1M
                · exact hy1M
                · exact hx2M
                · exact hy2M
                · exact (mem_filter.mp hbN).1
                · exact (mem_filter.mp hcN).1
                · exact (mem_filter.mp heP).1
              obtain ⟨hlin_bp, _⟩ := isLinearForestPairs_of_blockPairs (M := M) (j := 4) [[x1, y1], [x2, y2], [b, c, e]]
                hnd7 (by intro bl hbl; simp at hbl; rcases hbl with rfl | rfl | rfl <;> simp) hsub7 (by simp [blockPairs])
              have hftmp_eq : f_tmp = fun r : Fin 4 => (([[x1, y1], [x2, y2], [b, c, e]] : List (List V)).flatMap blockPairs)[r.val]'(by simp [blockPairs]) := by
                funext r; fin_cases r <;> rfl
              have hsupp_le7 : (pairSupp f_tmp).card ≤ 7 := by
                have hsub : pairSupp f_tmp ⊆ {x1, y1, x2, y2, b, c, e} := by
                  intro z hz; obtain ⟨r, _, hr⟩ := mem_biUnion.mp hz
                  fin_cases r <;> (simp only [f_tmp, mem_insert, mem_singleton] at hr; rcases hr with rfl | rfl <;> simp)
                exact (card_le_card hsub).trans (by
                  have := card_insert_le x1 {y1, x2, y2, b, c, e}
                  have := card_insert_le y1 {x2, y2, b, c, e}
                  have := card_insert_le x2 {y2, b, c, e}
                  have := card_insert_le y2 {b, c, e}
                  have := card_insert_le b {c, e}
                  have := card_insert_le c {e}; simp at *; omega)
              have hlin_ftmp : IsLinearForestPairs M f_tmp := hftmp_eq.symm ▸ hlin_bp
              exact hfinish_swap a haV hHa b c c e (mem_filter.mp hbN).1 (mem_filter.mp hcN).1
                (mem_filter.mp hbN).2.symm (mem_filter.mp hcN).2.symm hcP heP hlin_ftmp hsupp_le7
            · -- `L, P, N` are pairwise disjoint -> `d_a ≥ 4 + d_p ≥ 10` -> `score_exchange_general` contradicts `hMax`!
              have hdPN : Disjoint P N := Finset.disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hPN)
              have hLP_miss_a : L ∪ P ⊆ M.filter fun x => R.Adj x a := by
                intro x hx
                have hxM : x ∈ M := by rcases mem_union.mp hx with h | h; exact hlin0.1 h; exact (mem_filter.mp h).1
                have hnxN : x ∉ N := by
                  rcases mem_union.mp hx with h | h
                  · exact Finset.disjoint_left.mp hdLN h
                  · exact Finset.disjoint_left.mp hdPN h
                have hnB : ¬ B.Adj x a := fun hB => hnxN (mem_filter.mpr ⟨hxM, hB.symm⟩)
                exact mem_filter.mpr ⟨hxM, not_not.mp ((rb_adj_iff_not hRB hcross (hMR hxM) (mem_sdiff.mp haV).1).not.mp hnB)⟩
              have hda_ge : 4 + P.card ≤ (M.filter fun x => R.Adj x a).card := by
                have := (card_union_of_disjoint hdLP).symm.le.trans (card_le_card hLP_miss_a); omega
              have hP_MS : 5 ≤ ((M \ S).filter fun x => ¬ R.Adj x p).card := by
                have hsub : M.filter (fun x => ¬ R.Adj x p) ⊆ ((M \ S).filter fun x => ¬ R.Adj x p) ∪ (S.filter fun x => ¬ R.Adj x p) :=
                  fun x hx => by by_cases hxS : x ∈ S <;> [exact mem_union_right _ (mem_filter.mpr ⟨hxS, (mem_filter.mp hx).2⟩);
                    exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_filter.mp hx).1, hxS⟩, (mem_filter.mp hx).2⟩)]
                have := (card_le_card hsub).trans (card_union_le _ _); have := hST p hp; omega
              have hcomm : 5 ≤ ((M \ S).filter fun x => ¬ R.Adj x p ∧ R.Adj x a).card := by
                have hsub : (M \ S).filter (fun x => ¬ R.Adj x p) ⊆ (M \ S).filter fun x => ¬ R.Adj x p ∧ R.Adj x a := fun x hx => by
                  obtain ⟨hxMS, hnp⟩ := mem_filter.mp hx
                  have hxP : x ∈ P := hP_eq.symm ▸ mem_filter.mpr ⟨(mem_sdiff.mp hxMS).1, hnp⟩
                  exact mem_filter.mpr ⟨hxMS, hnp, (mem_filter.mp (hLP_miss_a (mem_union_right _ hxP))).2⟩
                exact hP_MS.trans (card_le_card hsub)
              have ha_MS : 5 ≤ ((M \ S).filter fun x => R.Adj x a).card :=
                hcomm.trans (card_le_card (filter_subset_filter _ (subset_refl _) |>.trans (fun x hx =>
                  mem_filter.mpr ⟨(mem_filter.mp hx).1, (mem_filter.mp hx).2.2⟩)))
              exact score_exchange_general hRB hLabs hRows hcross hAdm hMax hpoolR hpoolB hp haV
                (by change 3 ≤ ((M \ S).filter fun x => ¬ R.Adj x p ∧ R.Adj x a).card; omega)
                (by change 3 ≤ ((M \ S).filter fun x => ¬ R.Adj x p).card; omega)
                (by change 3 ≤ ((M \ S).filter fun x => R.Adj x a).card; omega)
                (by change 15 + M.card < 2 * ((M.filter fun x => ¬ R.Adj x p).card + (M.filter fun x => R.Adj x a).card); omega)
    · -- `HeavyB.card ≠ 1`: extend `f0` by any `(u1, u2)` in `P` and finish!
      obtain ⟨u1, hu1P, u2, hu2P, _, hlin3, _⟩ :=
        linear_forest_extend_from hlin0 (subset_refl P) (filter_subset _ _) (by rw [← hL_def]; omega) (by rw [← hL_def]; omega)
      exact hfinish_j3 u1 u2 hu1P hu2P hlin3 fun a _ hHa => by rw [hHa, card_singleton] at hH1; exact (hH1 rfl).elim
  exact ⟨hother_B_le1, hB_edges_le1⟩

/-- **Large-Defect Branch for `p ∈ T` (Paper §11.4 §3.3, Step 4):**
    When `10 ≤ |M|` and some `p ∈ T` has `6 ≤ d_p` (blue neighbors in `M`), avoidance fails. -/
private theorem aug_large_defect_red [DecidableEq V] {R B : SimpleGraph V} (hRB : Disjoint R B)
    {Labs Rows C T S : Finset V}
    (hLabs : Labs.card = 8) (hRows : Rows.card = 15) (hdisj : Disjoint Labs Rows)
    (hCRows : C ⊆ Rows) (hC : C.card = 10)
    (hcross : ∀ a ∈ Labs, ∀ r ∈ Rows, R.Adj a r ∨ B.Adj a r)
    (hHoles : (holePairs R B C).card ≤ 4)
    (hAdm : IsAdmissible R Labs Rows T S)
    (hMax : ∀ T' S' : Finset V, IsAdmissible R Labs Rows T' S' →
      quartetScore R Labs Rows T' ≤ quartetScore R Labs Rows T)
    (hM10 : 10 ≤ (quartetM R Labs Rows T).card)
    (hnoR : ¬ (cycleGraph 12 ⊑ R)) (hnoB : ¬ (cycleGraph 12 ⊑ B))
    {p : V} (hp : p ∈ T) (hdp6 : 6 ≤ ((quartetM R Labs Rows T).filter fun x => ¬ R.Adj x p).card) :
    False := by
  let M := quartetM R Labs Rows T
  change 10 ≤ M.card at hM10
  have ⟨hTL, hT4, _, _, _, _, _⟩ := hAdm
  have hMR : M ⊆ Rows := filter_subset _ _
  obtain ⟨hother_B_le1, hB_edges_le1⟩ :=
    aug_large_defect_B_bounds hRB hLabs hRows hdisj hcross hAdm hMax hM10 hnoR hnoB hp hdp6
  -- Step 4: Now `edgeCountIn B M ≤ 1`, every `t ∈ T.erase p` misses `≤ 1` of `M` in `R`, and every `e ∈ Rows \ M` has `≤ 1` blue link in `M`!
  let T' := T.erase p
  have hT'3 : T'.card = 3 := by rw [card_erase_of_mem hp, hT4]
  have hT'L : T' ⊆ Labs := (erase_subset _ _).trans hTL
  have hT'_miss1 : ∀ t ∈ T', (M.filter fun x => ¬ R.Adj x t).card ≤ 1 := fun t ht => by
    have htT := (mem_erase.mp ht).2; have htp := (mem_erase.mp ht).1
    have hEq : M.filter (fun x => ¬ R.Adj x t) = M.filter (B.Adj t) := by
      ext x; simp only [mem_filter]
      exact ⟨fun ⟨hx, hnR⟩ => ⟨hx, ((rb_adj_iff_not hRB hcross (hMR hx) (hTL htT)).mpr hnR).symm⟩,
        fun ⟨hx, hB⟩ => ⟨hx, (rb_adj_iff_not hRB hcross (hMR hx) (hTL htT)).mp hB.symm⟩⟩
    rw [hEq]
    exact hother_B_le1 t (fun hm => Finset.disjoint_left.mp hdisj (hTL htT) (hMR hm))
      (fun hm => (mem_sdiff.mp hm).2 htT) htp
  have hrow_miss2 : ∀ x ∈ M, (T'.filter fun t => ¬ R.Adj x t).card ≤ 2 := fun x hx => by
    have h2 := (mem_filter.mp hx).2.1
    have h1 : 1 ≤ (T'.filter (R.Adj x)).card := by
      have hsub : (T.filter (R.Adj x)).erase p ⊆ T'.filter (R.Adj x) := fun t ht =>
        mem_filter.mpr ⟨mem_erase.mpr ⟨(mem_erase.mp ht).1, (mem_filter.mp (mem_erase.mp ht).2).1⟩,
          (mem_filter.mp (mem_erase.mp ht).2).2⟩
      have := Finset.pred_card_le_card_erase (s := T.filter (R.Adj x)) (a := p)
      have := card_le_card hsub; omega
    have htot := card_filter_add_neg T' (R.Adj x); omega
  -- Split on `m = (M ∩ C).card` (`≥ 5`)!
  let MC := M ∩ C
  by_cases hm8 : 8 ≤ MC.card
  · -- `m ≥ 8`: take `S8 ⊆ MC`, `edgeCountIn R S8 ≥ 25`, 6-edge red path -> `cert_aug_three_gaps_close_c12`!
    obtain ⟨S8, hS8sub, hS8c⟩ := exists_subset_card_eq hm8
    have hS8M : S8 ⊆ M := hS8sub.trans inter_subset_left
    have hS8C : S8 ⊆ C := hS8sub.trans inter_subset_right
    have hRB26 := edgeCount_RB_ge hRB hS8C hHoles
    have hB1 : edgeCountIn B S8 ≤ 1 := by
      have h1 := two_mul_edgeCountIn B S8
      have h2 := two_mul_edgeCountIn B M
      have h3 := card_le_card (filter_subset_filter (fun q : V × V => B.Adj q.1 q.2) (product_subset_product hS8M hS8M))
      change 2 * edgeCountIn B S8 = ((S8 ×ˢ S8).filter fun q => B.Adj q.1 q.2).card at h1
      change 2 * edgeCountIn B M = ((M ×ˢ M).filter fun q => B.Adj q.1 q.2).card at h2
      change edgeCountIn B M ≤ 1 at hB_edges_le1
      omega
    have hR25 : 5 * S8.card < 2 * edgeCountIn R S8 := by rw [hS8c] at hRB26 ⊢; omega
    obtain ⟨u, hu, v, hv, huv, f, hfinj, hfmem, hf0, hf6, hfadj⟩ := exists_path6_of_edges_gt hR25
    let P7 : Finset V := univ.image f
    have hP7_sub : P7 ⊆ M := image_subset_iff.mpr fun i _ => hS8M (hfmem i)
    have hP7_c : P7.card = 7 := by rw [card_image_of_injective _ hfinj, card_univ, Fintype.card_fin]
    have hfree : 3 ≤ (M \ P7).card := by rw [card_sdiff_of_subset hP7_sub, hP7_c]; omega
    have huP7 : u ∈ P7 := hf0 ▸ mem_image_of_mem f (mem_univ 0)
    have hvP7 : v ∈ P7 := hf6 ▸ mem_image_of_mem f (mem_univ 6)
    have hpathP7 : HasPathIn R P7 6 u v :=
      ⟨f, hfinj, fun i => mem_image_of_mem f (mem_univ i), hf0, hf6, hfadj⟩
    exact hnoR (cert_aug_three_gaps_close_c12 (hdisj.symm.mono hMR hT'L) hP7_sub hfree
      huP7 hvP7 huv hpathP7 hT'3 hT'_miss1 hrow_miss2).2
  · -- `5 ≤ m ≤ 7`: 3 exterior rows `e1, e2, e3 ∈ C \ M` each with `≥ 4` red links into `MC` -> 6×6 closure on `Sel × (T' ⊕ Fin 3)`!
    have h3ext := ext_three_rows_ge5 hC hMR hM10 hRows hCRows hHoles (by change ¬ 8 ≤ (M ∩ C).card at hm8; omega)
    obtain ⟨e1, he1f, e2, he2f, e3, he3f, he12, he13, he23⟩ := exists_three_of_card_ge3 h3ext
    have hR4 : ∀ e, e ∈ (C \ M).filter (fun e => 5 ≤ (MC.filter fun x => R.Adj e x ∨ B.Adj e x).card) →
        4 ≤ (M.filter (R.Adj e)).card := by
      intro e he
      have heOut := (mem_filter.mp he).1
      have he5 := (mem_filter.mp he).2
      have heB1 : (M.filter (B.Adj e)).card ≤ 1 :=
        hother_B_le1 e (mem_sdiff.mp heOut).2
          (fun hm => Finset.disjoint_left.mp hdisj (mem_sdiff.mp hm).1 (hCRows (mem_sdiff.mp heOut).1))
          (fun h => Finset.disjoint_left.mp hdisj (hTL hp) (h ▸ hCRows (mem_sdiff.mp heOut).1))
      have hsub : MC.filter (fun x => R.Adj e x ∨ B.Adj e x) ⊆ M.filter (R.Adj e) ∪ M.filter (B.Adj e) := fun x hx => by
        have hxM := (mem_inter.mp (mem_filter.mp hx).1).1
        rcases (mem_filter.mp hx).2 with hR | hB
        · exact mem_union_left _ (mem_filter.mpr ⟨hxM, hR⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨hxM, hB⟩)
      have := (card_le_card hsub).trans (card_union_le _ _); omega
    let N1 := M.filter (R.Adj e1)
    let N2 := M.filter (R.Adj e2)
    let N3 := M.filter (R.Adj e3)
    have hN1 : 4 ≤ N1.card := hR4 e1 he1f
    have hN2 : 4 ≤ N2.card := hR4 e2 he2f
    have hN3 : 4 ≤ N3.card := hR4 e3 he3f
    -- Build 3-pair linear forest greedily from `N1, N2, N3`!
    obtain ⟨a0, ha0, b0, hb0, hab0⟩ := exists_two_of_card_ge2 (by omega : 2 ≤ N1.card)
    have hlin1 : IsLinearForestPairs M (fun _ : Fin 1 => (a0, b0)) :=
      isLinearForestPairs_one (mem_filter.mp ha0).1 (mem_filter.mp hb0).1 hab0
    have hsupp1 : (pairSupp (fun _ : Fin 1 => (a0, b0))).card = 2 := by
      have hEq : pairSupp (fun _ : Fin 1 => (a0, b0)) = {a0, b0} := by ext z; simp [pairSupp]
      rw [hEq, card_pair hab0]
    obtain ⟨a1, ha1, b1, hb1, hab1, hlin2, hsupp2_eq⟩ :=
      linear_forest_extend_from hlin1 (subset_refl N2) (filter_subset _ _) (by omega) (by omega)
    set p2 : Fin 2 → V × V := fun r => if hr : r.val < 1 then (a0, b0) else (a1, b1)
    have hsupp2_ge3 : 3 ≤ (pairSupp p2).card := by
      obtain ⟨bs, _, _, _, _, hblen, _, hmap, _⟩ := isLinearForestPairs_to_blocks hlin2
      have h1 : 1 ≤ bs.length := by
        by_contra h0; obtain ⟨b, hb, _⟩ := hmap 0
        have hnil : bs = [] := List.eq_nil_of_length_eq_zero (by omega); rw [hnil] at hb; simp at hb
      omega
    obtain ⟨a2, ha2, b2, hb2, _, hlin3, _⟩ :=
      linear_forest_extend_from hlin2 (subset_refl N3) (filter_subset _ _) (by omega) (by omega)
    set p3 : Fin 3 → V × V := fun r => if hr : r.val < 2 then p2 ⟨r.val, hr⟩ else (a2, b2)
    -- Pad `pairSupp p3` (`≤ 6`) to `Sel ⊆ M` of card `6`, avoiding the `≤ 1` row missing `≥ 2` of `T'`!
    let GoodT' := M.filter fun x => (T'.filter fun t => ¬ R.Adj x t).card ≤ 1
    have hGood9 : 9 ≤ GoodT'.card := by
      let BadT' := M.filter fun x => ¬ (T'.filter fun t => ¬ R.Adj x t).card ≤ 1
      have hBad_le1 : BadT'.card ≤ 1 := by
        have h2 : 2 * BadT'.card ≤ ∑ x ∈ M, (T'.filter fun t => ¬ R.Adj x t).card :=
          calc 2 * BadT'.card = ∑ _x ∈ BadT', 2 := by rw [sum_const, smul_eq_mul, mul_comm]
            _ ≤ ∑ x ∈ BadT', (T'.filter fun t => ¬ R.Adj x t).card := sum_le_sum fun x hx => by have := (mem_filter.mp hx).2; omega
            _ ≤ ∑ x ∈ M, (T'.filter fun t => ¬ R.Adj x t).card := sum_le_sum_of_subset (filter_subset _ _)
        have hswap : ∑ x ∈ M, (T'.filter fun t => ¬ R.Adj x t).card = ∑ t ∈ T', (M.filter fun x => ¬ R.Adj x t).card := by
          simp_rw [Finset.card_filter]; exact Finset.sum_comm
        have hsum3 : ∑ t ∈ T', (M.filter fun x => ¬ R.Adj x t).card ≤ 3 :=
          (sum_le_sum hT'_miss1).trans (by rw [sum_const, smul_eq_mul, mul_one, hT'3])
        omega
      have htot := card_filter_add_neg M (fun x => (T'.filter fun t => ¬ R.Adj x t).card ≤ 1)
      change GoodT'.card + BadT'.card = M.card at htot; omega
    have hsupp3_le6 : (pairSupp p3).card ≤ 6 := pairSupp_card_le p3
    have hpad_avail : 6 - (pairSupp p3).card ≤ (GoodT' \ pairSupp p3).card := by
      have := card_sdiff_add_card_inter GoodT' (pairSupp p3)
      have hle : (GoodT' ∩ pairSupp p3).card ≤ (pairSupp p3).card := card_le_card inter_subset_right
      omega
    obtain ⟨F, hFsub, hFc⟩ := exists_subset_card_eq hpad_avail
    let Sel := pairSupp p3 ∪ F
    have hSelM : Sel ⊆ M := union_subset hlin3.1 (hFsub.trans (sdiff_subset.trans (filter_subset _ _)))
    have hSel6 : Sel.card = 6 := by
      rw [card_union_of_disjoint (Finset.disjoint_left.mpr fun z h1 h2 => (mem_sdiff.mp (hFsub h2)).2 h1), hFc]; omega
    -- Close `Sel × (T' ⊕ Fin 3)` by `bip_closure_fixed_cols` (`2 + 5 = 7 > 6`)!
    let H : Sel → (T' ⊕ Fin 3) → Prop := fun x c =>
      match c with
      | Sum.inl y => R.Adj x.1 y.1
      | Sum.inr r => x.1 = (p3 r).1 ∨ x.1 = (p3 r).2
    have hcyc6 : HasBipCycle H 6 := by
      by_contra hno
      let Fixed : Finset (T' ⊕ Fin 3) := (univ : Finset (Fin 3)).image Sum.inr
      obtain ⟨H', hle, _, hno', hcl⟩ := bip_closure_fixed_cols (k := 6) (by decide)
        (by rw [Fintype.card_coe, hSel6]) (by rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_fin, hT'3])
        Fixed H hno
      have hfull : ∀ (x : Sel) (y : T'), H' x (Sum.inl y) := by
        intro x y; by_contra hnot
        have hdx2 : 2 ≤ (univ.filter (H' x)).card := by
          by_cases hxS : x.1 ∈ pairSupp p3
          · obtain ⟨r, _, hr⟩ := mem_biUnion.mp hxS
            simp only [mem_insert, mem_singleton] at hr
            have hT1 : 1 ≤ (T'.filter (R.Adj x.1)).card := by
              have := hrow_miss2 x.1 (hSelM x.2); have := card_filter_add_neg T' (R.Adj x.1); omega
            obtain ⟨t0, ht0f⟩ := Finset.card_pos.mp hT1
            have hsub2 : ({Sum.inl ⟨t0, (mem_filter.mp ht0f).1⟩, Sum.inr r} : Finset (T' ⊕ Fin 3)) ⊆ univ.filter (H' x) := by
              intro c hc; simp only [mem_insert, mem_singleton] at hc
              rcases hc with rfl | rfl
              · exact mem_filter.mpr ⟨mem_univ _, hle x (Sum.inl _) (mem_filter.mp ht0f).2⟩
              · exact mem_filter.mpr ⟨mem_univ _, hle x (Sum.inr r) hr⟩
            exact (by rw [card_pair (by simp)] : 2 ≤ ({Sum.inl ⟨t0, (mem_filter.mp ht0f).1⟩, Sum.inr r} : Finset (T' ⊕ Fin 3)).card).trans (card_le_card hsub2)
          · have hxF : x.1 ∈ F := by rcases mem_union.mp x.2 with h | h; exact (hxS h).elim; exact h
            have hxG : (T'.filter fun t => ¬ R.Adj x.1 t).card ≤ 1 := (mem_filter.mp (mem_sdiff.mp (hFsub hxF)).1).2
            have hT2 : 2 ≤ (T'.filter (R.Adj x.1)).card := by have := card_filter_add_neg T' (R.Adj x.1); omega
            exact hT2.trans (card_le_of_inj (fun t => if ht : t ∈ T' then Sum.inl ⟨t, ht⟩ else Sum.inr 0)
              (fun t ht => by
                have ht' := (mem_filter.mp ht).1
                simp only [ht', ↓reduceDIte, mem_filter, mem_univ, true_and]
                exact hle x (Sum.inl ⟨t, ht'⟩) (mem_filter.mp ht).2)
              (fun t1 h1 t2 h2 hEq => by
                have h1' := (mem_filter.mp h1).1; have h2' := (mem_filter.mp h2).1
                simp only [h1', h2', ↓reduceDIte, Sum.inl.injEq, Subtype.mk.injEq] at hEq; exact hEq))
        have hdy5 : 5 ≤ (univ.filter fun z : Sel => H' z (Sum.inl y)).card := by
          have hm1 : (univ.filter fun z : Sel => ¬ H' z (Sum.inl y)).card ≤ 1 :=
            (card_le_of_inj (s := univ.filter fun z : Sel => ¬ H' z (Sum.inl y)) Subtype.val
              (fun z hz => mem_filter.mpr ⟨hSelM z.2, fun hR => (mem_filter.mp hz).2 (hle z (Sum.inl y) hR)⟩)
              (fun _ _ _ _ h => Subtype.ext h)).trans (hT'_miss1 y.1 y.2)
          have htot := card_filter_add_neg (univ : Finset Sel) (fun z : Sel => H' z (Sum.inl y))
          rw [card_univ, Fintype.card_coe, hSel6] at htot; omega
        have hnotFix : Sum.inl y ∉ Fixed := fun hm => by obtain ⟨r, _, hE⟩ := mem_image.mp hm; cases hE
        have := hcl x (Sum.inl y) hnotFix hnot; omega
      exact hno' (linear_forest_to_bipCycle (k := 6) (m := 3) (by decide) (by decide) hSel6
        (by rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_fin, hT'3])
        (hlin3.mono subset_union_left) Sum.inr Sum.inr_injective
        (fun r h1 h2 => ⟨hle ⟨(p3 r).1, h1⟩ (Sum.inr r) (Or.inl rfl), hle ⟨(p3 r).2, h2⟩ (Sum.inr r) (Or.inr rfl)⟩)
        (fun x c hne => by cases c with | inl y => exact hfull x y | inr r => exact (hne r rfl).elim))
    let real3 : Fin 3 → Option V := fun r => match r.val with | 0 => some e1 | 1 => some e2 | _ => some e3
    apply hnoR
    refine (quartet_dummy_cycle_to_c12 (pair := p3) (by rw [hSel6, hT'3]) (hdisj.symm.mono (hSelM.trans hMR) hT'L)
      real3 (fun r h => by fin_cases r <;> simp [real3] at h)
      (fun r w h => by
        fin_cases r <;> simp [real3] at h <;> subst h <;> dsimp only [p3, p2]
        · exact ⟨fun hm => (mem_sdiff.mp (mem_filter.mp he1f).1).2 (hSelM hm),
            fun hm => Finset.disjoint_left.mp hdisj (hT'L hm) (hCRows (mem_sdiff.mp (mem_filter.mp he1f).1).1),
            (mem_filter.mp ha0).2.symm, (mem_filter.mp hb0).2.symm⟩
        · exact ⟨fun hm => (mem_sdiff.mp (mem_filter.mp he2f).1).2 (hSelM hm),
            fun hm => Finset.disjoint_left.mp hdisj (hT'L hm) (hCRows (mem_sdiff.mp (mem_filter.mp he2f).1).1),
            (mem_filter.mp ha1).2.symm, (mem_filter.mp hb1).2.symm⟩
        · exact ⟨fun hm => (mem_sdiff.mp (mem_filter.mp he3f).1).2 (hSelM hm),
            fun hm => Finset.disjoint_left.mp hdisj (hT'L hm) (hCRows (mem_sdiff.mp (mem_filter.mp he3f).1).1),
            (mem_filter.mp ha2).2.symm, (mem_filter.mp hb2).2.symm⟩)
      (fun r1 r2 w h1 h2 => by
        fin_cases r1 <;> fin_cases r2 <;> simp [real3] at h1 h2 ⊢
        · exact he12 (h1.trans h2.symm)
        · exact he13 (h1.trans h2.symm)
        · exact he12 (h2.trans h1.symm)
        · exact he23 (h1.trans h2.symm)
        · exact he13 (h2.trans h1.symm)
        · exact he23 (h2.trans h1.symm))
      (by
        have h3 : (univ.filter fun r : Fin 3 => (real3 r).isSome).card = 3 := by
          have hEq : univ.filter (fun r : Fin 3 => (real3 r).isSome) = univ := by
            ext r; fin_cases r <;> simp [real3]
          rw [hEq, card_univ, Fintype.card_fin]
        rw [hSel6, hT'3, h3])
      (by rw [hSel6]; convert hcyc6 using 1 <;> (funext x c; cases c <;> rfl))).2

/-- **Small-Defect Rules (Paper §11.4 §3.4):**
    For a quartet pool `IsQuartetPool M S U G.Adj` in which every label of `U` misses `≤ 5` rows of `M`:
    (1) no two distinct exterior vertices outside `M ∪ U` supply different `G`-pairs in `M`, and
    (2) `M` has no 4-edge linear forest in `G` of support size `≥ 6`. -/
private lemma small_defect_rules [DecidableEq V] {G : SimpleGraph V}
    {M S U : Finset V} (hpool : IsQuartetPool M S U G.Adj) (hdisj : Disjoint M U)
    (hmiss5 : ∀ y ∈ U, (M.filter fun x => ¬ G.Adj x y).card ≤ 5)
    (hnoG : ¬ (cycleGraph 12 ⊑ G)) :
    (∀ w1 w2 a b c d : V, w1 ∉ M → w1 ∉ U → w2 ∉ M → w2 ∉ U → w1 ≠ w2 →
      a ∈ M → b ∈ M → c ∈ M → d ∈ M → a ≠ b → c ≠ d → ({a, b} : Finset V) ≠ {c, d} →
      G.Adj w1 a → G.Adj w1 b → G.Adj w2 c → G.Adj w2 d → False) ∧
    (¬ ∃ pair : Fin 4 → V × V, IsLinearForestPairs M pair ∧ 6 ≤ (pairSupp pair).card ∧
      ∀ r : Fin 4, G.Adj (pair r).1 (pair r).2) := by
  have hM10 := hpool.1
  have hdeg_ge : ∀ a ∈ U, M.card - 5 ≤ (M.filter fun x => G.Adj x a).card := fun a ha => by
    have := hmiss5 a ha; have := card_filter_add_neg M (fun x => G.Adj x a); omega
  constructor
  · intro w1 w2 a b c d hw1M hw1U hw2M hw2U hw12 ha hb hc hd hab hcd hne ea1 ea2 eb1 eb2
    let p2 : Fin 2 → V × V := fun r => if r.val = 0 then (a, b) else (c, d)
    have hlin2 : IsLinearForestPairs M p2 := isLinearForestPairs_two ha hb hc hd hab hcd hne
    have hsupp_ge3 : 3 ≤ (pairSupp p2).card := by
      have hsub1 : ({a, b} : Finset V) ⊆ pairSupp p2 := fun x hx => mem_biUnion.mpr ⟨0, mem_univ _, hx⟩
      have hsub2 : ({c, d} : Finset V) ⊆ pairSupp p2 := fun x hx => mem_biUnion.mpr ⟨1, mem_univ _, hx⟩
      by_contra hlt3
      have h2l : ({a, b} : Finset V).card = 2 := card_pair hab
      have h2r : ({c, d} : Finset V).card = 2 := card_pair hcd
      exact hne ((Finset.eq_of_subset_of_card_le hsub1 (by omega)).trans (Finset.eq_of_subset_of_card_le hsub2 (by omega)).symm)
    have hsupp_le4 : (pairSupp p2).card ≤ 4 := pairSupp_card_le p2
    let real2 : Fin 2 → Option V := fun r => if r.val = 0 then some w1 else some w2
    apply hnoG
    refine quartet_close_c12 hpool hdisj (by decide) hlin2 real2
      (fun r h => by fin_cases r <;> simp [real2] at h)
      (fun r w h => by
        fin_cases r <;> simp [real2, p2] at h ⊢ <;> subst h
        · exact ⟨hw1M, hw1U, ea1.symm, ea2.symm⟩
        · exact ⟨hw2M, hw2U, eb1.symm, eb2.symm⟩)
      (fun r1 r2 w h1 h2 => by
        fin_cases r1 <;> fin_cases r2 <;> simp [real2] at h1 h2 ⊢
        · exact hw12 (h1.trans h2.symm)
        · exact hw12 (h2.trans h1.symm))
      (by
        have h2 : (univ.filter fun r : Fin 2 => (real2 r).isSome).card = 2 := by
          have hEq : univ.filter (fun r : Fin 2 => (real2 r).isSome) = univ := by ext r; fin_cases r <;> simp [real2]
          rw [hEq, card_univ, Fintype.card_fin]
        rw [h2])
      (fun a0 ha0 _ => by
        let N := M.filter fun x => G.Adj x a0
        have hN5 : 5 ≤ N.card := by have := hdeg_ge a0 ha0; change M.card - 5 ≤ N.card at this; omega
        obtain ⟨u, huN, v, hvN, _, hlin3, hsupp3⟩ :=
          linear_forest_extend_from hlin2 (subset_refl N) (filter_subset _ _) (by omega) (by omega)
        refine ⟨u, (mem_filter.mp huN).1, v, (mem_filter.mp hvN).1, (mem_filter.mp huN).2, (mem_filter.mp hvN).2, hlin3, ?_⟩
        rw [hsupp3]
        have := card_insert_le u (insert v (pairSupp p2)); have := card_insert_le v (pairSupp p2); omega)
  · rintro ⟨pair, hlin, hv6, hadj⟩
    have hv_le8 : (pairSupp pair).card ≤ 8 := pairSupp_card_le pair
    apply hnoG
    refine quartet_close_c12 hpool hdisj (by decide) hlin (fun _ => none)
      (fun r _ => hadj r) (fun _ _ h => by simp at h) (fun _ _ _ h => by simp at h)
      (by
        have h0 : (univ.filter fun r : Fin 4 => (none : Option V).isSome).card = 0 := by simp
        rw [h0])
      (fun a0 ha0 _ => by
        let N := M.filter fun x => G.Adj x a0
        have hN_ge : M.card - 5 ≤ N.card := hdeg_ge a0 ha0
        have hN5 : 5 ≤ N.card := by omega
        set Supp := pairSupp pair with hSupp_def
        have hNS_ge : Supp.card - 5 ≤ (N ∩ Supp).card := by
          have hcu := card_union_add_card_inter N Supp
          have hun : (N ∪ Supp).card ≤ M.card := card_le_card (union_subset (filter_subset _ _) hlin.1)
          omega
        rcases (by omega : Supp.card = 6 ∨ Supp.card = 7 ∨ Supp.card = 8) with hv | hv | hv
        · obtain ⟨u, huN, v, hvN, _, hlin5, hsupp5⟩ :=
            linear_forest_extend_from hlin (subset_refl N) (filter_subset _ _) (by rw [← hSupp_def]; omega) (by rw [← hSupp_def]; omega)
          refine ⟨u, (mem_filter.mp huN).1, v, (mem_filter.mp hvN).1, (mem_filter.mp huN).2, (mem_filter.mp hvN).2, hlin5, ?_⟩
          rw [hsupp5, ← hSupp_def]; have := card_insert_le u (insert v Supp); have := card_insert_le v Supp; omega
        · obtain ⟨u, huNS, v, hvN, _, hlin5, hsupp5⟩ :=
            linear_forest_extend_from (A := N ∩ Supp) (N := N) hlin inter_subset_left (filter_subset _ _) (by rw [← hSupp_def]; omega) (by rw [← hSupp_def]; omega)
          refine ⟨u, (mem_filter.mp (mem_inter.mp huNS).1).1, v, (mem_filter.mp hvN).1,
            (mem_filter.mp (mem_inter.mp huNS).1).2, (mem_filter.mp hvN).2, hlin5, ?_⟩
          rw [hsupp5, ← hSupp_def, insert_eq_of_mem (mem_insert_of_mem (mem_inter.mp huNS).2)]
          have := card_insert_le v Supp; omega
        · obtain ⟨u, huNS, v, hvNS, _, hlin5, hsupp5⟩ :=
            linear_forest_extend_from hlin (subset_refl (N ∩ Supp)) (inter_subset_left.trans (filter_subset _ _))
              (by rw [← hSupp_def]; omega) (by rw [← hSupp_def]; omega)
          refine ⟨u, (mem_filter.mp (mem_inter.mp huNS).1).1, v, (mem_filter.mp (mem_inter.mp hvNS).1).1,
            (mem_filter.mp (mem_inter.mp huNS).1).2, (mem_filter.mp (mem_inter.mp hvNS).1).2, hlin5, ?_⟩
          rw [hsupp5, ← hSupp_def, insert_eq_of_mem (mem_inter.mp hvNS).2, insert_eq_of_mem (mem_inter.mp huNS).2]; omega)

/-- **Complete `|M| ≥ 10` Case (Paper §11.4 §3):** -/
private theorem aug_ge10 [DecidableEq V] {R B : SimpleGraph V} (hRB : Disjoint R B)
    {Labs Rows C T S : Finset V}
    (hLabs : Labs.card = 8) (hRows : Rows.card = 15) (hdisj : Disjoint Labs Rows)
    (hCRows : C ⊆ Rows) (hC : C.card = 10)
    (hcross : ∀ a ∈ Labs, ∀ r ∈ Rows, R.Adj a r ∨ B.Adj a r)
    (hHoles : (holePairs R B C).card ≤ 4)
    (hAdm : IsAdmissible R Labs Rows T S)
    (hMax : ∀ T' S' : Finset V, IsAdmissible R Labs Rows T' S' →
      quartetScore R Labs Rows T' ≤ quartetScore R Labs Rows T)
    (hM10 : 10 ≤ (quartetM R Labs Rows T).card)
    (hnoR : ¬ (cycleGraph 12 ⊑ R)) (hnoB : ¬ (cycleGraph 12 ⊑ B)) :
    False := by
  let M := quartetM R Labs Rows T
  change 10 ≤ M.card at hM10
  have ⟨hTL, _, _, _, _, _, _⟩ := hAdm
  have hMR : M ⊆ Rows := filter_subset _ _
  by_cases hbigR : ∃ p ∈ T, 6 ≤ (M.filter fun x => ¬ R.Adj x p).card
  · obtain ⟨p, hp, hdp6⟩ := hbigR
    exact aug_large_defect_red hRB hLabs hRows hdisj hCRows hC hcross hHoles hAdm hMax hM10 hnoR hnoB hp hdp6
  · push Not at hbigR
    by_cases hbigB : ∃ q ∈ Labs \ T, 6 ≤ (M.filter fun x => ¬ B.Adj x q).card
    · obtain ⟨q, hq, hdq6⟩ := hbigB
      have hAdmB := isAdmissible_swap hRB hLabs hcross hAdm
      have hMswap := quartetM_swap hRB hTL hcross
      have hHoles' : (holePairs B R C).card ≤ 4 := by
        have hEq : holePairs B R C = holePairs R B C := by ext z; simp only [holePairs, mem_filter]; tauto
        rw [hEq]; exact hHoles
      have hMaxB : ∀ T' S' : Finset V, IsAdmissible B Labs Rows T' S' →
          quartetScore B Labs Rows T' ≤ quartetScore B Labs Rows (Labs \ T) := fun T' S' hAdm' => by
        rw [quartetScore_swap hRB hTL hcross, ← quartetScore_swap hRB.symm hAdm'.1 (fun a ha r hr => (hcross a ha r hr).symm)]
        have hAdmR' := isAdmissible_swap hRB.symm hLabs (fun a ha r hr => (hcross a ha r hr).symm) hAdm'
        exact hMax (Labs \ T') S' hAdmR'
      exact aug_large_defect_red hRB.symm hLabs hRows hdisj hCRows hC
        (fun a ha r hr => (hcross a ha r hr).symm) hHoles' hAdmB hMaxB
        (by rw [hMswap]; exact hM10) hnoB hnoR hq (by rw [hMswap]; exact hdq6)
    · push Not at hbigB
      -- Small defect branch (§3.4): all defect counts `≤ 5` in both colours!
      obtain ⟨hpoolR, hpoolB⟩ := isQuartetPool_of_admissible hRB hLabs hdisj hcross hAdm hM10 hnoR hnoB
      obtain ⟨hsupR, hforR⟩ := small_defect_rules hpoolR (hdisj.symm.mono hMR hTL)
        (fun y hy => by change (M.filter fun x => ¬ R.Adj x y).card ≤ 5; have := hbigR y hy; omega) hnoR
      obtain ⟨hsupB, hforB⟩ := small_defect_rules hpoolB (hdisj.symm.mono hMR sdiff_subset)
        (fun y hy => by change (M.filter fun x => ¬ B.Adj x y).card ≤ 5; have := hbigB y hy; omega) hnoB
      let MC := M ∩ C
      by_cases hm8 : 8 ≤ MC.card
      · obtain ⟨S8, hS8sub, hS8c⟩ := exists_subset_card_eq hm8
        have hS8M : S8 ⊆ M := hS8sub.trans inter_subset_left
        have hS8C : S8 ⊆ C := hS8sub.trans inter_subset_right
        have hR10 : edgeCountIn R S8 ≤ 10 := edgeCount_le_10_of_no_nonpath_4linforest hS8c fun ⟨pair, hlin, hv6, hadj⟩ =>
          hforR ⟨pair, hlin.mono (hlin.1.trans hS8M), hv6, hadj⟩
        have hB10 : edgeCountIn B S8 ≤ 10 := edgeCount_le_10_of_no_nonpath_4linforest hS8c fun ⟨pair, hlin, hv6, hadj⟩ =>
          hforB ⟨pair, hlin.mono (hlin.1.trans hS8M), hv6, hadj⟩
        have hRB26 := edgeCount_RB_ge hRB hS8C hHoles
        rw [hS8c] at hRB26; omega
      · -- `5 ≤ m ≤ 7`: 3 exterior rows of `C \ M` with `≥ 5` links into `MC` -> 2 share a majority colour (`≥ 3` links each)!
        have h3ext := ext_three_rows_ge5 hC hMR hM10 hRows hCRows hHoles (by change ¬ 8 ≤ (M ∩ C).card at hm8; omega)
        obtain ⟨e1, he1f, e2, he2f, e3, he3f, he12, he13, he23⟩ := exists_three_of_card_ge3 h3ext
        have hmaj : ∀ e, e ∈ (C \ M).filter (fun e => 5 ≤ (MC.filter fun x => R.Adj e x ∨ B.Adj e x).card) →
            3 ≤ (M.filter (R.Adj e)).card ∨ 3 ≤ (M.filter (B.Adj e)).card := fun e he => by
          have hsub : MC.filter (fun x => R.Adj e x ∨ B.Adj e x) ⊆ M.filter (R.Adj e) ∪ M.filter (B.Adj e) := fun x hx => by
            have hxM := (mem_inter.mp (mem_filter.mp hx).1).1
            rcases (mem_filter.mp hx).2 with hR | hB
            · exact mem_union_left _ (mem_filter.mpr ⟨hxM, hR⟩)
            · exact mem_union_right _ (mem_filter.mpr ⟨hxM, hB⟩)
          have := (card_le_card hsub).trans (card_union_le _ _); have := (mem_filter.mp he).2; omega
        have hkill_pair : ∀ (G : SimpleGraph V) (U : Finset V) (eA eB : V),
            U ⊆ Labs → eA ∈ C \ M → eB ∈ C \ M → eA ≠ eB →
            3 ≤ (M.filter (G.Adj eA)).card → 3 ≤ (M.filter (G.Adj eB)).card →
            (∀ w1 w2 a b c d : V, w1 ∉ M → w1 ∉ U → w2 ∉ M → w2 ∉ U → w1 ≠ w2 →
              a ∈ M → b ∈ M → c ∈ M → d ∈ M → a ≠ b → c ≠ d → ({a, b} : Finset V) ≠ {c, d} →
              G.Adj w1 a → G.Adj w1 b → G.Adj w2 c → G.Adj w2 d → False) → False := by
          intro G U eA eB hUL heA heB hAB hA3 hB3 hsup
          obtain ⟨a, haf, b, hbf, hab⟩ := exists_two_of_card_ge2 (by omega : 2 ≤ (M.filter (G.Adj eA)).card)
          obtain ⟨c, hcf, d, hdf, e', he'f, hcd, hce, hde⟩ := exists_three_of_card_ge3 hB3
          have heA_notU : eA ∉ U := fun hm => Finset.disjoint_left.mp hdisj (hUL hm) (hCRows (mem_sdiff.mp heA).1)
          have heB_notU : eB ∉ U := fun hm => Finset.disjoint_left.mp hdisj (hUL hm) (hCRows (mem_sdiff.mp heB).1)
          by_cases h1 : ({a, b} : Finset V) ≠ {c, d}
          · exact hsup eA eB a b c d (mem_sdiff.mp heA).2 heA_notU (mem_sdiff.mp heB).2 heB_notU hAB
              (mem_filter.mp haf).1 (mem_filter.mp hbf).1 (mem_filter.mp hcf).1 (mem_filter.mp hdf).1
              hab hcd h1 (mem_filter.mp haf).2 (mem_filter.mp hbf).2 (mem_filter.mp hcf).2 (mem_filter.mp hdf).2
          · push Not at h1
            have h2 : ({a, b} : Finset V) ≠ {c, e'} := fun hE => by
              have hm : e' ∈ ({c, d} : Finset V) := h1 ▸ (hE ▸ mem_insert_of_mem (mem_singleton_self e'))
              simp only [mem_insert, mem_singleton] at hm; rcases hm with h | h <;> [exact hce h.symm; exact hde h.symm]
            exact hsup eA eB a b c e' (mem_sdiff.mp heA).2 heA_notU (mem_sdiff.mp heB).2 heB_notU hAB
              (mem_filter.mp haf).1 (mem_filter.mp hbf).1 (mem_filter.mp hcf).1 (mem_filter.mp he'f).1
              hab hce h2 (mem_filter.mp haf).2 (mem_filter.mp hbf).2 (mem_filter.mp hcf).2 (mem_filter.mp he'f).2
        rcases hmaj e1 he1f with h1R | h1B <;> rcases hmaj e2 he2f with h2R | h2B <;> rcases hmaj e3 he3f with h3R | h3B
        · exact hkill_pair R T e1 e2 hTL (mem_filter.mp he1f).1 (mem_filter.mp he2f).1 he12 h1R h2R hsupR
        · exact hkill_pair R T e1 e2 hTL (mem_filter.mp he1f).1 (mem_filter.mp he2f).1 he12 h1R h2R hsupR
        · exact hkill_pair R T e1 e3 hTL (mem_filter.mp he1f).1 (mem_filter.mp he3f).1 he13 h1R h3R hsupR
        · exact hkill_pair B (Labs \ T) e2 e3 sdiff_subset (mem_filter.mp he2f).1 (mem_filter.mp he3f).1 he23 h2B h3B hsupB
        · exact hkill_pair R T e2 e3 hTL (mem_filter.mp he2f).1 (mem_filter.mp he3f).1 he23 h2R h3R hsupR
        · exact hkill_pair B (Labs \ T) e1 e3 sdiff_subset (mem_filter.mp he1f).1 (mem_filter.mp he3f).1 he13 h1B h3B hsupB
        · exact hkill_pair B (Labs \ T) e1 e2 sdiff_subset (mem_filter.mp he1f).1 (mem_filter.mp he2f).1 he12 h1B h2B hsupB
        · exact hkill_pair B (Labs \ T) e1 e2 sdiff_subset (mem_filter.mp he1f).1 (mem_filter.mp he2f).1 he12 h1B h2B hsupB

/-! ## Section 5: At Most Nine Rows in `M` (Paper §11.4 §4) -/

/-- **Large-Class Singleton Lemma (Paper §11.4 §4):**
    Among `≥ 3` `X`-large rows (`|T.filter (B.Adj x)| ≥ 3`), no two distinct rows have
    distinct blue neighbors in `Labs \ T`. -/
private lemma large_singleton_blue [DecidableEq V] {R B : SimpleGraph V} (hRB : Disjoint R B)
    {Labs Rows T S : Finset V} (hLabs : Labs.card = 8) (hdisj : Disjoint Labs Rows)
    (hcross : ∀ a ∈ Labs, ∀ r ∈ Rows, R.Adj a r ∨ B.Adj a r)
    (hAdm : IsAdmissible R Labs Rows T S) (hnoB : ¬ (cycleGraph 12 ⊑ B))
    (hXL3 : 3 ≤ (Rows.filter fun x => 3 ≤ (T.filter (B.Adj x)).card).card)
    {x1 x2 v1 v2 : V}
    (hx1 : x1 ∈ Rows.filter fun x => 3 ≤ (T.filter (B.Adj x)).card)
    (hx2 : x2 ∈ Rows.filter fun x => 3 ≤ (T.filter (B.Adj x)).card)
    (hx12 : x1 ≠ x2)
    (hv1 : v1 ∈ Labs \ T) (hv2 : v2 ∈ Labs \ T) (hv12 : v1 ≠ v2)
    (he1 : B.Adj x1 v1) (he2 : B.Adj x2 v2) :
    False := by
  have ⟨hTL, hT4, hSR, hS3, hSrow, _, _⟩ := hAdm
  let Vset := Labs \ T
  have hV4 : Vset.card = 4 := by rw [card_sdiff_of_subset hTL, hLabs, hT4]
  let XLarge := Rows.filter fun x => 3 ≤ (T.filter (B.Adj x)).card
  have hnotS : ∀ x ∈ XLarge, x ∉ S := fun x hx hxS => by
    have h1 := (hSrow x hxS).1
    have hsub : T.filter (B.Adj x) ⊆ T.filter fun y => ¬ R.Adj x y := fun y hy =>
      mem_filter.mpr ⟨(mem_filter.mp hy).1, fun hR => SimpleGraph.disjoint_left.mp hRB x y hR (mem_filter.mp hy).2⟩
    have := card_le_card hsub; have := (mem_filter.mp hx).2; omega
  have hx3_pos : 0 < ((XLarge.erase x1).erase x2).card := by
    have := Finset.pred_card_le_card_erase (s := XLarge) (a := x1)
    have := Finset.pred_card_le_card_erase (s := XLarge.erase x1) (a := x2)
    change 3 ≤ XLarge.card at hXL3; omega
  obtain ⟨x3, hx3e⟩ := Finset.card_pos.mp hx3_pos
  have hx32 : x3 ≠ x2 := (mem_erase.mp hx3e).1
  have hx31 : x3 ≠ x1 := (mem_erase.mp (mem_erase.mp hx3e).2).1
  have hx3 : x3 ∈ XLarge := (mem_erase.mp (mem_erase.mp hx3e).2).2
  have hinter2 : ∀ a ∈ XLarge, ∀ b ∈ XLarge,
      2 ≤ ((T.filter (B.Adj a)) ∩ (T.filter (B.Adj b))).card := fun a ha b hb => by
    have hcu := card_union_add_card_inter (T.filter (B.Adj a)) (T.filter (B.Adj b))
    have hun : ((T.filter (B.Adj a)) ∪ (T.filter (B.Adj b))).card ≤ 4 :=
      (card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))).trans (by omega)
    have := (mem_filter.mp ha).2; have := (mem_filter.mp hb).2; omega
  obtain ⟨t1, ht1i⟩ := Finset.card_pos.mp (by have := hinter2 x1 hx1 x3 hx3; omega :
    0 < ((T.filter (B.Adj x1)) ∩ (T.filter (B.Adj x3))).card)
  have ht1T : t1 ∈ T := (mem_filter.mp (mem_inter.mp ht1i).1).1
  have hx1t1 : B.Adj x1 t1 := (mem_filter.mp (mem_inter.mp ht1i).1).2
  have hx3t1 : B.Adj x3 t1 := (mem_filter.mp (mem_inter.mp ht1i).2).2
  have ht2_pos : 0 < (((T.filter (B.Adj x2)) ∩ (T.filter (B.Adj x3))).erase t1).card := by
    have := hinter2 x2 hx2 x3 hx3
    have := Finset.pred_card_le_card_erase (s := (T.filter (B.Adj x2)) ∩ (T.filter (B.Adj x3))) (a := t1)
    omega
  obtain ⟨t2, ht2e⟩ := Finset.card_pos.mp ht2_pos
  have ht21 : t2 ≠ t1 := (mem_erase.mp ht2e).1
  have ht2i := (mem_erase.mp ht2e).2
  have ht2T : t2 ∈ T := (mem_filter.mp (mem_inter.mp ht2i).1).1
  have hx2t2 : B.Adj x2 t2 := (mem_filter.mp (mem_inter.mp ht2i).1).2
  have hx3t2 : B.Adj x3 t2 := (mem_filter.mp (mem_inter.mp ht2i).2).2
  have hAdmB := isAdmissible_swap hRB hLabs hcross hAdm
  obtain ⟨xs, ys, hxs, hys, hy0, hy3, hadj⟩ :=
    support_path6 hS3 hV4 (fun s hs => (hAdmB.2.2.2.2.1 s hs).1) hAdmB.2.2.2.2.2.1 hv1 hv2 hv12
  let cyc : Fin 12 → V := fun i =>
    match i.val with
    | 0 => (ys 0).1 | 1 => (xs 0).1 | 2 => (ys 1).1 | 3 => (xs 1).1
    | 4 => (ys 2).1 | 5 => (xs 2).1 | 6 => (ys 3).1 | 7 => x2
    | 8 => t2 | 9 => x3 | 10 => t1 | _ => x1
  have hys_surj : univ.image (fun i : Fin 4 => (ys i).1) = Vset :=
    Finset.eq_of_subset_of_card_le (image_subset_iff.mpr fun i _ => (ys i).2)
      (by rw [card_image_of_injective _ (fun _ _ h => hys (Subtype.ext h)), card_univ, Fintype.card_fin, hV4])
  have hxs_surj : univ.image (fun i : Fin 3 => (xs i).1) = S :=
    Finset.eq_of_subset_of_card_le (image_subset_iff.mpr fun i _ => (xs i).2)
      (by rw [card_image_of_injective _ (fun _ _ h => hxs (Subtype.ext h)), card_univ, Fintype.card_fin, hS3])
  have hB3_c : ({x1, x2, x3} : Finset V).card = 3 := by
    rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton] <;> simp [hx12, hx31.symm, hx32.symm]
  have hB4_c : ({t1, t2} : Finset V).card = 2 := card_pair ht21.symm
  have hd12 : Disjoint Vset S := hdisj.mono sdiff_subset hSR
  have hd13 : Disjoint Vset {x1, x2, x3} := hdisj.mono sdiff_subset (by
    intro z hz; simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact (mem_filter.mp hx1).1
    · exact (mem_filter.mp hx2).1
    · exact (mem_filter.mp hx3).1)
  have hd14 : Disjoint Vset {t1, t2} := Finset.disjoint_left.mpr fun z h1 h2 => by
    simp only [mem_insert, mem_singleton] at h2
    rcases h2 with rfl | rfl <;> exact (mem_sdiff.mp h1).2 (by assumption)
  have hd23 : Disjoint S {x1, x2, x3} := Finset.disjoint_left.mpr fun z h1 h2 => by
    simp only [mem_insert, mem_singleton] at h2
    rcases h2 with hz | hz | hz <;> rw [hz] at h1
    · exact hnotS x1 hx1 h1
    · exact hnotS x2 hx2 h1
    · exact hnotS x3 hx3 h1
  have hd24 : Disjoint S {t1, t2} := hdisj.symm.mono hSR (by
    intro z hz; simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl <;> exact hTL (by assumption))
  have hd34 : Disjoint ({x1, x2, x3} : Finset V) {t1, t2} := hdisj.symm.mono (by
    intro z hz; simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact (mem_filter.mp hx1).1
    · exact (mem_filter.mp hx2).1
    · exact (mem_filter.mp hx3).1) (by
    intro z hz; simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl <;> exact hTL (by assumption))
  have hcard12 : (Vset ∪ S ∪ {x1, x2, x3} ∪ {t1, t2}).card = 12 := by
    rw [card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hd14, hd24⟩, hd34⟩),
      card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd13, hd23⟩),
      card_union_of_disjoint hd12, hV4, hS3, hB3_c, hB4_c]
  have hcyc_inj : Function.Injective cyc :=
    injective_of_subset_image cyc (Vset ∪ S ∪ {x1, x2, x3} ∪ {t1, t2}) hcard12 (fun z hz => by
      simp only [mem_union, mem_insert, mem_singleton] at hz
      rcases hz with ((hzV | hzS) | (rfl | rfl | rfl)) | (rfl | rfl)
      · rw [← hys_surj] at hzV; obtain ⟨j, _, rfl⟩ := mem_image.mp hzV
        fin_cases j
        · exact mem_image.mpr ⟨0, mem_univ _, rfl⟩
        · exact mem_image.mpr ⟨2, mem_univ _, rfl⟩
        · exact mem_image.mpr ⟨4, mem_univ _, rfl⟩
        · exact mem_image.mpr ⟨6, mem_univ _, rfl⟩
      · rw [← hxs_surj] at hzS; obtain ⟨j, _, rfl⟩ := mem_image.mp hzS
        fin_cases j
        · exact mem_image.mpr ⟨1, mem_univ _, rfl⟩
        · exact mem_image.mpr ⟨3, mem_univ _, rfl⟩
        · exact mem_image.mpr ⟨5, mem_univ _, rfl⟩
      · exact mem_image.mpr ⟨11, mem_univ _, rfl⟩
      · exact mem_image.mpr ⟨7, mem_univ _, rfl⟩
      · exact mem_image.mpr ⟨9, mem_univ _, rfl⟩
      · exact mem_image.mpr ⟨10, mem_univ _, rfl⟩
      · exact mem_image.mpr ⟨8, mem_univ _, rfl⟩)
  have hcyc_adj : ∀ i : Fin 12, B.Adj (cyc i) (cyc ⟨(i.val + 1) % 12, Nat.mod_lt _ (by decide)⟩) := fun i => by
    fin_cases i
    · exact (hadj 0).1.symm
    · exact (hadj 0).2
    · exact (hadj 1).1.symm
    · exact (hadj 1).2
    · exact (hadj 2).1.symm
    · exact (hadj 2).2
    · change B.Adj (ys ⟨3, by decide⟩).1 x2; rw [congrArg Subtype.val hy3]; exact he2.symm
    · exact hx2t2
    · exact hx3t2.symm
    · exact hx3t1
    · exact hx1t1.symm
    · change B.Adj x1 (ys ⟨0, by decide⟩).1; rw [congrArg Subtype.val hy0]; exact he1
  exact hnoB ((cycle_copy_iff_mod (by decide) B).mpr ⟨cyc, hcyc_inj, hcyc_adj⟩)

/-- **Large-Class Structure (Paper §11.4 §4):**
    When `|M| ≤ 9` and neither colour has `C_{12}`, both `X`-large and `Y`-large classes have size `≥ 3`,
    each exceeds `D = XLarge ∩ YLarge` by at most 1 (by 0 if `D` has an exceptional contact), `4 ≤ |D|`,
    and there exist `z ∈ T`, `w ∈ Labs \ T` with `D` complete blue on `T.erase z` and complete red on `(Labs \ T).erase w`. -/
private theorem large_structure [DecidableEq V] {R B : SimpleGraph V} (hRB : Disjoint R B)
    {Labs Rows T S : Finset V} (hLabs : Labs.card = 8) (hRows : Rows.card = 15) (hdisj : Disjoint Labs Rows)
    (hcross : ∀ a ∈ Labs, ∀ r ∈ Rows, R.Adj a r ∨ B.Adj a r)
    (hAdm : IsAdmissible R Labs Rows T S) (hM9 : (quartetM R Labs Rows T).card ≤ 9)
    (hnoR : ¬ (cycleGraph 12 ⊑ R)) (hnoB : ¬ (cycleGraph 12 ⊑ B)) :
    let Vset := Labs \ T
    let XLarge := Rows.filter fun x => 3 ≤ (T.filter (B.Adj x)).card
    let YLarge := Rows.filter fun x => 3 ≤ (Vset.filter (R.Adj x)).card
    let D := XLarge ∩ YLarge
    (XLarge ∪ YLarge = Rows \ quartetM R Labs Rows T) ∧
    (3 ≤ XLarge.card ∧ 3 ≤ YLarge.card) ∧
    ((XLarge \ D).card ≤ 1 ∧ (YLarge \ D).card ≤ 1) ∧
    (4 ≤ D.card) ∧
    ((∃ d ∈ D, ∃ w0 ∈ Vset, B.Adj d w0) → XLarge \ D = ∅) ∧
    ((∃ d ∈ D, ∃ z0 ∈ T, R.Adj d z0) → YLarge \ D = ∅) ∧
    (∃ z ∈ T, ∃ w ∈ Vset,
      (∀ d ∈ D, ∀ t ∈ T.erase z, B.Adj d t) ∧
      (∀ d ∈ D, ∀ r ∈ Vset.erase w, R.Adj d r)) := by
  intro Vset XLarge YLarge D
  have ⟨hTL, hT4, _, _, _, _, _⟩ := hAdm
  have hV4 : Vset.card = 4 := by rw [card_sdiff_of_subset hTL, hLabs, hT4]
  have hBT_eq : ∀ x ∈ Rows, T.filter (B.Adj x) = T.filter fun y => ¬ R.Adj x y := fun x hx => by
    ext y; simp only [mem_filter]
    exact ⟨fun ⟨hy, hB⟩ => ⟨hy, (rb_adj_iff_not hRB hcross hx (hTL hy)).mp hB⟩,
      fun ⟨hy, hnR⟩ => ⟨hy, (rb_adj_iff_not hRB hcross hx (hTL hy)).mpr hnR⟩⟩
  have hBV_eq : ∀ x ∈ Rows, Vset.filter (B.Adj x) = Vset.filter fun y => ¬ R.Adj x y := fun x hx => by
    ext y; simp only [mem_filter]
    exact ⟨fun ⟨hy, hB⟩ => ⟨hy, (rb_adj_iff_not hRB hcross hx (mem_sdiff.mp hy).1).mp hB⟩,
      fun ⟨hy, hnR⟩ => ⟨hy, (rb_adj_iff_not hRB hcross hx (mem_sdiff.mp hy).1).mpr hnR⟩⟩
  have hunion : XLarge ∪ YLarge = Rows \ quartetM R Labs Rows T := by
    ext x; simp only [XLarge, YLarge, quartetM, mem_union, mem_filter, mem_sdiff, not_and]
    constructor
    · rintro (⟨hxR, h3⟩ | ⟨hxR, h3⟩)
      · refine ⟨hxR, fun _ h2 _ => ?_⟩
        rw [hBT_eq x hxR] at h3; have := card_filter_add_neg T (R.Adj x); omega
      · refine ⟨hxR, fun _ _ h2 => ?_⟩
        change 2 ≤ (Vset.filter fun y => ¬ R.Adj x y).card at h2
        have := card_filter_add_neg Vset (R.Adj x); omega
    · rintro ⟨hxR, hnot⟩
      by_cases h1 : 2 ≤ (T.filter (R.Adj x)).card
      · have h2 : ¬ 2 ≤ (Vset.filter fun y => ¬ R.Adj x y).card := fun h => hnot hxR h1 h
        have := card_filter_add_neg Vset (R.Adj x)
        exact Or.inr ⟨hxR, by omega⟩
      · left; refine ⟨hxR, ?_⟩
        rw [hBT_eq x hxR]; have := card_filter_add_neg T (R.Adj x); omega
  have hunion6 : 6 ≤ (XLarge ∪ YLarge).card := by
    have hMR : quartetM R Labs Rows T ⊆ Rows := filter_subset _ _
    rw [hunion, card_sdiff_of_subset hMR, hRows]; omega
  -- Helper: if `3 ≤ XLarge.card`, then `(XLarge \ D).card ≤ 1` and `hXout_empty`!
  have hX_out_of_3 : 3 ≤ XLarge.card →
      (XLarge \ D).card ≤ 1 ∧ ((∃ d ∈ D, ∃ w0 ∈ Vset, B.Adj d w0) → XLarge \ D = ∅) := by
    intro hXL3
    have hge2 : ∀ x ∈ XLarge \ D, 2 ≤ (Vset.filter (B.Adj x)).card := fun x hx => by
      have hxX := (mem_sdiff.mp hx).1; have hxnD := (mem_sdiff.mp hx).2
      have hxnY : x ∉ YLarge := fun hY => hxnD (mem_inter.mpr ⟨hxX, hY⟩)
      have hxR : x ∈ Rows := (mem_filter.mp hxX).1
      have hlt3 : ¬ 3 ≤ (Vset.filter (R.Adj x)).card := fun h => hxnY (mem_filter.mpr ⟨hxR, h⟩)
      rw [hBV_eq x hxR]; have := card_filter_add_neg Vset (R.Adj x); omega
    constructor
    · by_contra hgt1
      obtain ⟨x1, hx1, x2, hx2, hx12⟩ := exists_two_of_card_ge2 (by omega : 2 ≤ (XLarge \ D).card)
      obtain ⟨v1, hv1f⟩ := Finset.card_pos.mp (by have := hge2 x1 hx1; omega : 0 < (Vset.filter (B.Adj x1)).card)
      have hv2_pos : 0 < ((Vset.filter (B.Adj x2)).erase v1).card := by
        have := hge2 x2 hx2; have := Finset.pred_card_le_card_erase (s := Vset.filter (B.Adj x2)) (a := v1); omega
      obtain ⟨v2, hv2e⟩ := Finset.card_pos.mp hv2_pos
      exact large_singleton_blue hRB hLabs hdisj hcross hAdm hnoB hXL3
        (mem_sdiff.mp hx1).1 (mem_sdiff.mp hx2).1 hx12
        (mem_filter.mp hv1f).1 (mem_filter.mp (mem_erase.mp hv2e).2).1 (mem_erase.mp hv2e).1.symm
        (mem_filter.mp hv1f).2 (mem_filter.mp (mem_erase.mp hv2e).2).2
    · rintro ⟨d, hdD, w0, hw0, hdw0⟩
      rw [eq_empty_iff_forall_notMem]
      intro x hx
      have hv1_pos : 0 < ((Vset.filter (B.Adj x)).erase w0).card := by
        have := hge2 x hx; have := Finset.pred_card_le_card_erase (s := Vset.filter (B.Adj x)) (a := w0); omega
      obtain ⟨v1, hv1e⟩ := Finset.card_pos.mp hv1_pos
      exact large_singleton_blue hRB hLabs hdisj hcross hAdm hnoB hXL3
        (mem_sdiff.mp hx).1 (mem_inter.mp hdD).1 (fun h => (mem_sdiff.mp hx).2 (h ▸ hdD))
        (mem_filter.mp (mem_erase.mp hv1e).2).1 hw0 (mem_erase.mp hv1e).1
        (mem_filter.mp (mem_erase.mp hv1e).2).2 hdw0
  -- Dual via colour swap: if `3 ≤ YLarge.card`, then `(YLarge \ D).card ≤ 1` and `hYout_empty`!
  have hAdmB := isAdmissible_swap hRB hLabs hcross hAdm
  have hV_comp : Labs \ Vset = T := Finset.sdiff_sdiff_eq_self hTL
  have hY_out_of_3 : 3 ≤ YLarge.card →
      (YLarge \ D).card ≤ 1 ∧ ((∃ d ∈ D, ∃ z0 ∈ T, R.Adj d z0) → YLarge \ D = ∅) := by
    intro hYL3
    have hge2 : ∀ x ∈ YLarge \ D, 2 ≤ (T.filter (R.Adj x)).card := fun x hx => by
      have hxY := (mem_sdiff.mp hx).1; have hxnD := (mem_sdiff.mp hx).2
      have hxnX : x ∉ XLarge := fun hX => hxnD (mem_inter.mpr ⟨hX, hxY⟩)
      have hxR : x ∈ Rows := (mem_filter.mp hxY).1
      have hlt3 : ¬ 3 ≤ (T.filter (B.Adj x)).card := fun h => hxnX (mem_filter.mpr ⟨hxR, h⟩)
      rw [hBT_eq x hxR] at hlt3; have := card_filter_add_neg T (R.Adj x); omega
    constructor
    · by_contra hgt1
      obtain ⟨x1, hx1, x2, hx2, hx12⟩ := exists_two_of_card_ge2 (by omega : 2 ≤ (YLarge \ D).card)
      obtain ⟨z1, hz1f⟩ := Finset.card_pos.mp (by have := hge2 x1 hx1; omega : 0 < (T.filter (R.Adj x1)).card)
      have hz2_pos : 0 < ((T.filter (R.Adj x2)).erase z1).card := by
        have := hge2 x2 hx2; have := Finset.pred_card_le_card_erase (s := T.filter (R.Adj x2)) (a := z1); omega
      obtain ⟨z2, hz2e⟩ := Finset.card_pos.mp hz2_pos
      exact large_singleton_blue hRB.symm hLabs hdisj (fun a ha r hr => (hcross a ha r hr).symm)
        hAdmB hnoR hYL3
        (mem_sdiff.mp hx1).1 (mem_sdiff.mp hx2).1 hx12
        (hV_comp.symm ▸ (mem_filter.mp hz1f).1) (hV_comp.symm ▸ (mem_filter.mp (mem_erase.mp hz2e).2).1)
        (mem_erase.mp hz2e).1.symm
        (mem_filter.mp hz1f).2 (mem_filter.mp (mem_erase.mp hz2e).2).2
    · rintro ⟨d, hdD, z0, hz0, hdz0⟩
      rw [eq_empty_iff_forall_notMem]
      intro x hx
      have hz1_pos : 0 < ((T.filter (R.Adj x)).erase z0).card := by
        have := hge2 x hx; have := Finset.pred_card_le_card_erase (s := T.filter (R.Adj x)) (a := z0); omega
      obtain ⟨z1, hz1e⟩ := Finset.card_pos.mp hz1_pos
      exact large_singleton_blue hRB.symm hLabs hdisj (fun a ha r hr => (hcross a ha r hr).symm)
        hAdmB hnoR hYL3
        (mem_sdiff.mp hx).1 (mem_inter.mp hdD).2 (fun h => (mem_sdiff.mp hx).2 (h ▸ hdD))
        (hV_comp.symm ▸ (mem_filter.mp (mem_erase.mp hz1e).2).1) (hV_comp.symm ▸ hz0)
        (mem_erase.mp hz1e).1
        (mem_filter.mp (mem_erase.mp hz1e).2).2 hdz0
  -- Deduce BOTH `3 ≤ XLarge.card` and `3 ≤ YLarge.card`!
  have hpartX : (XLarge \ D).card + YLarge.card = (XLarge ∪ YLarge).card := by
    have hd : Disjoint (XLarge \ D) YLarge := Finset.disjoint_left.mpr fun z h1 h2 =>
      (mem_sdiff.mp h1).2 (mem_inter.mpr ⟨(mem_sdiff.mp h1).1, h2⟩)
    have hu : (XLarge \ D) ∪ YLarge = XLarge ∪ YLarge := by
      ext z; simp only [D, mem_union, mem_sdiff, mem_inter]; tauto
    rw [← card_union_of_disjoint hd, hu]
  have hpartY : (YLarge \ D).card + XLarge.card = (XLarge ∪ YLarge).card := by
    have hd : Disjoint (YLarge \ D) XLarge := Finset.disjoint_left.mpr fun z h1 h2 =>
      (mem_sdiff.mp h1).2 (mem_inter.mpr ⟨h2, (mem_sdiff.mp h1).1⟩)
    have hu : (YLarge \ D) ∪ XLarge = XLarge ∪ YLarge := by
      ext z; simp only [D, mem_union, mem_sdiff, mem_inter]; tauto
    rw [← card_union_of_disjoint hd, hu]
  have hXL3 : 3 ≤ XLarge.card := by
    by_cases h : 3 ≤ XLarge.card
    · exact h
    · have hYL3 : 3 ≤ YLarge.card := by have := card_union_le XLarge YLarge; omega
      have := (hY_out_of_3 hYL3).1; omega
  have hYL3 : 3 ≤ YLarge.card := by
    have := (hX_out_of_3 hXL3).1; omega
  obtain ⟨hXout1, hXout0⟩ := hX_out_of_3 hXL3
  obtain ⟨hYout1, hYout0⟩ := hY_out_of_3 hYL3
  have hD4 : 4 ≤ D.card := by
    have h1 := card_sdiff_add_card_inter XLarge YLarge
    have hEq : XLarge \ D = XLarge \ YLarge := by ext z; simp only [D, mem_sdiff, mem_inter]; tauto
    rw [← hEq] at h1; change (XLarge \ D).card + D.card = XLarge.card at h1; omega
  -- Extract `w ∈ Vset` (complete red on `Vset.erase w` for all `D`) and `z ∈ T` (complete blue on `T.erase z` for all `D`)!
  have hw_ex : ∃ w ∈ Vset, ∀ d ∈ D, ∀ r ∈ Vset.erase w, R.Adj d r := by
    by_cases hbw : ∃ d0 ∈ D, ∃ w0 ∈ Vset, B.Adj d0 w0
    · obtain ⟨d0, hd0, w0, hw0, hdw0⟩ := hbw
      refine ⟨w0, hw0, fun d hd r hr => ?_⟩
      obtain ⟨hrw, hrV⟩ := mem_erase.mp hr
      have hdR : d ∈ Rows := (mem_filter.mp (mem_inter.mp hd).1).1
      rcases hcross r (mem_sdiff.mp hrV).1 d hdR with hR | hB
      · exact hR.symm
      · exfalso
        by_cases hdd0 : d = d0
        · subst hdd0
          have h2b : 2 ≤ (Vset.filter (B.Adj d)).card :=
            (by rw [card_pair hrw] : 2 ≤ ({r, w0} : Finset V).card).trans (card_le_card fun v hv => by
              simp only [mem_insert, mem_singleton] at hv
              rcases hv with hv | hv <;> rw [hv]
              · exact mem_filter.mpr ⟨hrV, hB.symm⟩
              · exact mem_filter.mpr ⟨hw0, hdw0⟩)
          have h3r := (mem_filter.mp (mem_inter.mp hd).2).2
          rw [hBV_eq d hdR] at h2b; have := card_filter_add_neg Vset (R.Adj d); omega
        · exact large_singleton_blue hRB hLabs hdisj hcross hAdm hnoB hXL3
            (mem_inter.mp hd).1 (mem_inter.mp hd0).1 hdd0 hrV hw0 hrw hB.symm hdw0
    · push Not at hbw
      obtain ⟨w0, hw0⟩ := Finset.card_pos.mp (by omega : 0 < Vset.card)
      refine ⟨w0, hw0, fun d hd r hr => ?_⟩
      have hrV := (mem_erase.mp hr).2
      have hdR : d ∈ Rows := (mem_filter.mp (mem_inter.mp hd).1).1
      rcases hcross r (mem_sdiff.mp hrV).1 d hdR with hR | hB
      · exact hR.symm
      · exact (hbw d hd r hrV hB.symm).elim
  have hz_ex : ∃ z ∈ T, ∀ d ∈ D, ∀ t ∈ T.erase z, B.Adj d t := by
    by_cases hrz : ∃ d0 ∈ D, ∃ z0 ∈ T, R.Adj d0 z0
    · obtain ⟨d0, hd0, z0, hz0, hdz0⟩ := hrz
      refine ⟨z0, hz0, fun d hd t ht => ?_⟩
      obtain ⟨htz, htT⟩ := mem_erase.mp ht
      have hdR : d ∈ Rows := (mem_filter.mp (mem_inter.mp hd).1).1
      rcases hcross t (hTL htT) d hdR with hR | hB
      · exfalso
        by_cases hdd0 : d = d0
        · subst hdd0
          have h2r : 2 ≤ (T.filter (R.Adj d)).card :=
            (by rw [card_pair htz] : 2 ≤ ({t, z0} : Finset V).card).trans (card_le_card fun v hv => by
              simp only [mem_insert, mem_singleton] at hv
              rcases hv with hv | hv <;> rw [hv]
              · exact mem_filter.mpr ⟨htT, hR.symm⟩
              · exact mem_filter.mpr ⟨hz0, hdz0⟩)
          have h3b := (mem_filter.mp (mem_inter.mp hd).1).2
          rw [hBT_eq d hdR] at h3b; have := card_filter_add_neg T (R.Adj d); omega
        · exact large_singleton_blue hRB.symm hLabs hdisj (fun a ha r hr => (hcross a ha r hr).symm)
            hAdmB hnoR hYL3
            (mem_inter.mp hd).2 (mem_inter.mp hd0).2 hdd0
            (hV_comp.symm ▸ htT) (hV_comp.symm ▸ hz0) htz hR.symm hdz0
      · exact hB.symm
    · push Not at hrz
      obtain ⟨z0, hz0⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
      refine ⟨z0, hz0, fun d hd t ht => ?_⟩
      have htT := (mem_erase.mp ht).2
      have hdR : d ∈ Rows := (mem_filter.mp (mem_inter.mp hd).1).1
      rcases hcross t (hTL htT) d hdR with hR | hB
      · exact (hrz d hd t htT hR.symm).elim
      · exact hB.symm
  obtain ⟨z, hz, hz_all⟩ := hz_ex
  obtain ⟨w, hw, hw_all⟩ := hw_ex
  exact ⟨hunion, ⟨hXL3, hYL3⟩, ⟨hXout1, hYout1⟩, hD4, hXout0, hYout0, z, hz, w, hw, hz_all, hw_all⟩

/-- **Four-Edge Connection (Paper §11.4 §4.1):**
    Any two distinct rows `x ≠ y` with `≥ 2` `G`-neighbors in `T` are joined in 4 `G`-edges
    via a fresh row `s ∈ S` (`s ≠ x, s ≠ y`) and two distinct labels `t1 ≠ t2 ∈ T`. -/
private lemma four_edge_conn [DecidableEq V] {G : SimpleGraph V}
    {T S : Finset V} (hT4 : T.card = 4) (hS3 : S.card = 3)
    (hSrow : ∀ s ∈ S, (T.filter fun y => ¬ G.Adj s y).card ≤ 1)
    (hScol : ∀ y ∈ T, (S.filter fun s => ¬ G.Adj s y).card ≤ 1)
    {x y : V} (hx2 : 2 ≤ (T.filter (G.Adj x)).card) (hy2 : 2 ≤ (T.filter (G.Adj y)).card)
    (_hxy : x ≠ y) :
    ∃ s ∈ S, s ≠ x ∧ s ≠ y ∧ ∃ t1 ∈ T, ∃ t2 ∈ T, t1 ≠ t2 ∧
      G.Adj x t1 ∧ G.Adj s t1 ∧ G.Adj s t2 ∧ G.Adj y t2 := by
  let S' := (S.erase x).erase y
  have hS'_pos : 0 < S'.card := by
    have := Finset.pred_card_le_card_erase (s := S) (a := x)
    have := Finset.pred_card_le_card_erase (s := S.erase x) (a := y)
    change 0 < ((S.erase x).erase y).card; omega
  by_contra hno
  push Not at hno
  obtain ⟨s0, hs0'⟩ := Finset.card_pos.mp hS'_pos
  have hs0S : s0 ∈ S := erase_subset _ _ (erase_subset _ _ hs0')
  have hs0x : s0 ≠ x := (mem_erase.mp (mem_erase.mp hs0').2).1
  have hs0y : s0 ≠ y := (mem_erase.mp hs0').1
  have hAx_pos : ∀ s ∈ S, 1 ≤ (T.filter fun t => G.Adj x t ∧ G.Adj s t).card := fun s hs => by
    have hsub : T.filter (G.Adj x) ⊆ (T.filter fun t => G.Adj x t ∧ G.Adj s t) ∪ (T.filter fun t => ¬ G.Adj s t) :=
      fun t ht => by by_cases hst : G.Adj s t <;> [exact mem_union_left _ (mem_filter.mpr ⟨(mem_filter.mp ht).1, (mem_filter.mp ht).2, hst⟩);
        exact mem_union_right _ (mem_filter.mpr ⟨(mem_filter.mp ht).1, hst⟩)]
    have := (card_le_card hsub).trans (card_union_le _ _); have := hSrow s hs; omega
  have hAy_pos : ∀ s ∈ S, 1 ≤ (T.filter fun t => G.Adj y t ∧ G.Adj s t).card := fun s hs => by
    have hsub : T.filter (G.Adj y) ⊆ (T.filter fun t => G.Adj y t ∧ G.Adj s t) ∪ (T.filter fun t => ¬ G.Adj s t) :=
      fun t ht => by by_cases hst : G.Adj s t <;> [exact mem_union_left _ (mem_filter.mpr ⟨(mem_filter.mp ht).1, (mem_filter.mp ht).2, hst⟩);
        exact mem_union_right _ (mem_filter.mpr ⟨(mem_filter.mp ht).1, hst⟩)]
    have := (card_le_card hsub).trans (card_union_le _ _); have := hSrow s hs; omega
  obtain ⟨t0, ht0x⟩ := Finset.card_pos.mp (by have := hAx_pos s0 hs0S; omega : 0 < (T.filter fun t => G.Adj x t ∧ G.Adj s0 t).card)
  obtain ⟨t0', ht0y⟩ := Finset.card_pos.mp (by have := hAy_pos s0 hs0S; omega : 0 < (T.filter fun t => G.Adj y t ∧ G.Adj s0 t).card)
  have ht0_eq : t0 = t0' := by
    by_contra hne
    exact hno s0 hs0S hs0x hs0y t0 (mem_filter.mp ht0x).1 t0' (mem_filter.mp ht0y).1 hne
      (mem_filter.mp ht0x).2.1 (mem_filter.mp ht0x).2.2 (mem_filter.mp ht0y).2.2 (mem_filter.mp ht0y).2.1
  subst ht0_eq
  -- Any `t1 ∈ (T.filter (G.Adj x)).erase t0` must be missed by `s0` (otherwise `t1 ≠ t0` closes via `s0`), same for `y`!
  obtain ⟨t1, ht1e⟩ := Finset.card_pos.mp (by
    have := Finset.pred_card_le_card_erase (s := T.filter (G.Adj x)) (a := t0); omega :
    0 < ((T.filter (G.Adj x)).erase t0).card)
  obtain ⟨t1', ht1'e⟩ := Finset.card_pos.mp (by
    have := Finset.pred_card_le_card_erase (s := T.filter (G.Adj y)) (a := t0); omega :
    0 < ((T.filter (G.Adj y)).erase t0).card)
  have ht1_miss : ¬ G.Adj s0 t1 := fun h =>
    hno s0 hs0S hs0x hs0y t1 (mem_filter.mp (mem_erase.mp ht1e).2).1 t0 (mem_filter.mp ht0y).1
      (mem_erase.mp ht1e).1 (mem_filter.mp (mem_erase.mp ht1e).2).2 h (mem_filter.mp ht0y).2.2 (mem_filter.mp ht0y).2.1
  have ht1'_miss : ¬ G.Adj s0 t1' := fun h =>
    hno s0 hs0S hs0x hs0y t0 (mem_filter.mp ht0x).1 t1' (mem_filter.mp (mem_erase.mp ht1'e).2).1
      (mem_erase.mp ht1'e).1.symm (mem_filter.mp ht0x).2.1 (mem_filter.mp ht0x).2.2 h (mem_filter.mp (mem_erase.mp ht1'e).2).2
  have ht1_eq : t1 = t1' := by
    by_contra hne
    have h2 : 2 ≤ (T.filter fun t => ¬ G.Adj s0 t).card :=
      (by rw [card_pair hne] : 2 ≤ ({t1, t1'} : Finset V).card).trans (card_le_card fun t ht => by
        simp only [mem_insert, mem_singleton] at ht
        rcases ht with rfl | rfl
        · exact mem_filter.mpr ⟨(mem_filter.mp (mem_erase.mp ht1e).2).1, ht1_miss⟩
        · exact mem_filter.mpr ⟨(mem_filter.mp (mem_erase.mp ht1'e).2).1, ht1'_miss⟩)
    have := hSrow s0 hs0S; omega
  subst ht1_eq
  -- Neither `x` nor `y` can lie in `S` (since any `u ∈ S` has `≥ 3` neighbors in `T`, so `≥ 2` common with `s0`!)
  have hxnotS : x ∉ S := fun hxS => by
    have hx3 : 3 ≤ (T.filter (G.Adj x)).card := by have := hSrow x hxS; have := card_filter_add_neg T (G.Adj x); omega
    have h2 : 2 ≤ (T.filter fun t => G.Adj x t ∧ G.Adj s0 t).card := by
      have hsub : T.filter (G.Adj x) ⊆ (T.filter fun t => G.Adj x t ∧ G.Adj s0 t) ∪ (T.filter fun t => ¬ G.Adj s0 t) :=
        fun t ht => by by_cases hst : G.Adj s0 t <;> [exact mem_union_left _ (mem_filter.mpr ⟨(mem_filter.mp ht).1, (mem_filter.mp ht).2, hst⟩);
          exact mem_union_right _ (mem_filter.mpr ⟨(mem_filter.mp ht).1, hst⟩)]
      have := (card_le_card hsub).trans (card_union_le _ _); have := hSrow s0 hs0S; omega
    obtain ⟨t2, ht2e⟩ := Finset.card_pos.mp (by
      have := Finset.pred_card_le_card_erase (s := T.filter fun t => G.Adj x t ∧ G.Adj s0 t) (a := t0); omega :
      0 < ((T.filter fun t => G.Adj x t ∧ G.Adj s0 t).erase t0).card)
    exact hno s0 hs0S hs0x hs0y t2 (mem_filter.mp (mem_erase.mp ht2e).2).1 t0 (mem_filter.mp ht0y).1
      (mem_erase.mp ht2e).1 (mem_filter.mp (mem_erase.mp ht2e).2).2.1 (mem_filter.mp (mem_erase.mp ht2e).2).2.2
      (mem_filter.mp ht0y).2.2 (mem_filter.mp ht0y).2.1
  have hynotS : y ∉ S := fun hyS => by
    have hy3 : 3 ≤ (T.filter (G.Adj y)).card := by have := hSrow y hyS; have := card_filter_add_neg T (G.Adj y); omega
    have h2 : 2 ≤ (T.filter fun t => G.Adj y t ∧ G.Adj s0 t).card := by
      have hsub : T.filter (G.Adj y) ⊆ (T.filter fun t => G.Adj y t ∧ G.Adj s0 t) ∪ (T.filter fun t => ¬ G.Adj s0 t) :=
        fun t ht => by by_cases hst : G.Adj s0 t <;> [exact mem_union_left _ (mem_filter.mpr ⟨(mem_filter.mp ht).1, (mem_filter.mp ht).2, hst⟩);
          exact mem_union_right _ (mem_filter.mpr ⟨(mem_filter.mp ht).1, hst⟩)]
      have := (card_le_card hsub).trans (card_union_le _ _); have := hSrow s0 hs0S; omega
    obtain ⟨t2, ht2e⟩ := Finset.card_pos.mp (by
      have := Finset.pred_card_le_card_erase (s := T.filter fun t => G.Adj y t ∧ G.Adj s0 t) (a := t0); omega :
      0 < ((T.filter fun t => G.Adj y t ∧ G.Adj s0 t).erase t0).card)
    exact hno s0 hs0S hs0x hs0y t0 (mem_filter.mp ht0x).1 t2 (mem_filter.mp (mem_erase.mp ht2e).2).1
      (mem_erase.mp ht2e).1.symm (mem_filter.mp ht0x).2.1 (mem_filter.mp ht0x).2.2
      (mem_filter.mp (mem_erase.mp ht2e).2).2.2 (mem_filter.mp (mem_erase.mp ht2e).2).2.1
  -- Some `s ∈ S` sees both `t0` and `t1` (since each is missed by `≤ 1` row of `S` and `|S| = 3`)!
  have hboth_pos : 0 < (S.filter fun s => G.Adj s t0 ∧ G.Adj s t1).card := by
    have hsub : S ⊆ (S.filter fun s => G.Adj s t0 ∧ G.Adj s t1) ∪
        (S.filter fun s => ¬ G.Adj s t0) ∪ (S.filter fun s => ¬ G.Adj s t1) := fun s hs => by
      by_cases h0 : G.Adj s t0
      · by_cases h1 : G.Adj s t1
        · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hs, h0, h1⟩))
        · exact mem_union_right _ (mem_filter.mpr ⟨hs, h1⟩)
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hs, h0⟩))
    have := (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
    have := hScol t0 (mem_filter.mp ht0x).1
    have := hScol t1 (mem_filter.mp (mem_erase.mp ht1e).2).1; omega
  obtain ⟨s, hsf⟩ := Finset.card_pos.mp hboth_pos
  have hsS := (mem_filter.mp hsf).1
  exact hno s hsS (fun h => hxnotS (h ▸ hsS)) (fun h => hynotS (h ▸ hsS))
    t0 (mem_filter.mp ht0x).1 t1 (mem_filter.mp (mem_erase.mp ht1e).2).1 (mem_erase.mp ht1e).1.symm
    (mem_filter.mp ht0x).2.1 (mem_filter.mp hsf).2.1 (mem_filter.mp hsf).2.2 (mem_filter.mp (mem_erase.mp ht1'e).2).2

/-- **Exceptional Contact Lemma (Paper §11.4 §4.1):**
    If `d0 ∈ D` sees `z ∈ T` in `G` and `D` is complete in `G` on `Vset.erase w`, then
    every row `x ∉ T ∪ Vset ∪ D` with `2 ≤ |T.filter (G.Adj x)|` has NO `G`-neighbor in `Vset.erase w`. -/
private lemma exceptional_contact [DecidableEq V] {G : SimpleGraph V}
    {S T Vset D : Finset V}
    (hS3 : S.card = 3) (hT4 : T.card = 4) (hV4 : Vset.card = 4) (hD4 : 4 ≤ D.card)
    (hdisj_TV : Disjoint T Vset) (hdisj_ST : Disjoint S T) (hdisj_SV : Disjoint S Vset)
    (hdisj_DT : Disjoint D T) (hdisj_DV : Disjoint D Vset) (hdisj_SD : Disjoint S D)
    (hSrow : ∀ s ∈ S, (T.filter fun y => ¬ G.Adj s y).card ≤ 1)
    (hScol : ∀ y ∈ T, (S.filter fun s => ¬ G.Adj s y).card ≤ 1)
    {z w d0 : V} (hz : z ∈ T) (hw : w ∈ Vset) (hd0 : d0 ∈ D)
    (hDR : ∀ d ∈ D, ∀ r ∈ Vset.erase w, G.Adj d r)
    (hd0z : G.Adj d0 z) (hnoG : ¬ (cycleGraph 12 ⊑ G))
    {x : V} (hxT : x ∉ T) (hxV : x ∉ Vset) (hxD : x ∉ D)
    (hx2 : 2 ≤ (T.filter (G.Adj x)).card) :
    ∀ r ∈ Vset.erase w, ¬ G.Adj x r := by
  intro r1 hr1 hr1_adj
  have hr1w : r1 ≠ w := (mem_erase.mp hr1).1
  have hr1V : r1 ∈ Vset := (mem_erase.mp hr1).2
  by_cases hxS : x ∈ S
  · -- Subcase `x ∈ S`: 5-edge path `x - t1 - s - t2 - t - z` + 7-edge return `z - d0 - r3 - d2 - r2 - d1 - r1 - x`!
    have hSx2 : (S.erase x).card = 2 := by rw [card_erase_of_mem hxS, hS3]
    obtain ⟨s', t', hst', hSx_eq⟩ := card_eq_two.mp hSx2
    have hs'S : s' ∈ S := erase_subset _ _ (hSx_eq ▸ mem_insert_self s' {t'})
    have ht'S : t' ∈ S := erase_subset _ _ (hSx_eq ▸ mem_insert_of_mem (mem_singleton_self t'))
    have hs'x : s' ≠ x := (mem_erase.mp (hSx_eq ▸ mem_insert_self s' {t'})).1
    have ht'x : t' ≠ x := (mem_erase.mp (hSx_eq ▸ mem_insert_of_mem (mem_singleton_self t'))).1
    have hex_z : G.Adj s' z ∨ G.Adj t' z := by
      by_contra hnot; push Not at hnot
      have h2 : 2 ≤ (S.filter fun u => ¬ G.Adj u z).card :=
        (by rw [card_pair hst'] : 2 ≤ ({s', t'} : Finset V).card).trans (card_le_card fun u hu => by
          simp only [mem_insert, mem_singleton] at hu
          rcases hu with hu | hu <;> rw [hu]
          · exact mem_filter.mpr ⟨hs'S, hnot.1⟩
          · exact mem_filter.mpr ⟨ht'S, hnot.2⟩)
      have := hScol z hz; omega
    obtain ⟨s, t, hsS, htS, hsx, htx, hst, htz⟩ :
        ∃ s t : V, s ∈ S ∧ t ∈ S ∧ s ≠ x ∧ t ≠ x ∧ s ≠ t ∧ G.Adj t z := by
      rcases hex_z with hsz | htz
      · exact ⟨t', s', ht'S, hs'S, ht'x, hs'x, hst'.symm, hsz⟩
      · exact ⟨s', t', hs'S, ht'S, hs'x, ht'x, hst', htz⟩
    let L := T.erase z
    have hL3 : L.card = 3 := by rw [card_erase_of_mem hz, hT4]
    let A := L.filter fun l => G.Adj x l ∧ G.Adj s l
    let B' := L.filter fun l => G.Adj s l ∧ G.Adj t l
    have hA_pos : 1 ≤ A.card := by
      have hsub : L ⊆ A ∪ (T.filter fun l => ¬ G.Adj x l) ∪ (T.filter fun l => ¬ G.Adj s l) := fun l hl => by
        have hlT := erase_subset _ _ hl
        by_cases h1 : G.Adj x l
        · by_cases h2 : G.Adj s l
          · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hl, h1, h2⟩))
          · exact mem_union_right _ (mem_filter.mpr ⟨hlT, h2⟩)
        · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hlT, h1⟩))
      have := (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
      have := hSrow x hxS; have := hSrow s hsS; omega
    have hB'_pos : 1 ≤ B'.card := by
      have hsub : L ⊆ B' ∪ (T.filter fun l => ¬ G.Adj s l) ∪ (T.filter fun l => ¬ G.Adj t l) := fun l hl => by
        have hlT := erase_subset _ _ hl
        by_cases h1 : G.Adj s l
        · by_cases h2 : G.Adj t l
          · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hl, h1, h2⟩))
          · exact mem_union_right _ (mem_filter.mpr ⟨hlT, h2⟩)
        · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hlT, h1⟩))
      have := (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
      have := hSrow s hsS; have := hSrow t htS; omega
    have hpair_ex : ∃ t1 ∈ A, ∃ t2 ∈ B', t1 ≠ t2 := by
      by_contra hno; push Not at hno
      obtain ⟨i0, hi0A⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
      have hi0L : i0 ∈ L := (mem_filter.mp hi0A).1
      have hL2 : (L.erase i0).card = 2 := by rw [card_erase_of_mem hi0L, hL3]
      obtain ⟨l1, l2, hl12, hL2_eq⟩ := card_eq_two.mp hL2
      have hl1L : l1 ∈ L := erase_subset _ _ (hL2_eq ▸ mem_insert_self l1 {l2})
      have hl2L : l2 ∈ L := erase_subset _ _ (hL2_eq ▸ mem_insert_of_mem (mem_singleton_self l2))
      have hl1_ne : l1 ≠ i0 := (mem_erase.mp (hL2_eq ▸ mem_insert_self l1 {l2})).1
      have hl2_ne : l2 ≠ i0 := (mem_erase.mp (hL2_eq ▸ mem_insert_of_mem (mem_singleton_self l2))).1
      have hs_sees_one : G.Adj s l1 ∨ G.Adj s l2 := by
        by_contra hnot; push Not at hnot
        have h2 : 2 ≤ (T.filter fun l => ¬ G.Adj s l).card :=
          (by rw [card_pair hl12] : 2 ≤ ({l1, l2} : Finset V).card).trans (card_le_card fun l hl => by
            simp only [mem_insert, mem_singleton] at hl
            rcases hl with hl | hl <;> rw [hl]
            · exact mem_filter.mpr ⟨erase_subset _ _ hl1L, hnot.1⟩
            · exact mem_filter.mpr ⟨erase_subset _ _ hl2L, hnot.2⟩)
        have := hSrow s hsS; omega
      obtain ⟨l0, hl0L, hl0_ne, hsl0⟩ : ∃ l0 ∈ L, l0 ≠ i0 ∧ G.Adj s l0 := by
        rcases hs_sees_one with h1 | h2
        · exact ⟨l1, hl1L, hl1_ne, h1⟩
        · exact ⟨l2, hl2L, hl2_ne, h2⟩
      obtain ⟨i0', hi0'B⟩ := Finset.card_pos.mp (by omega : 0 < B'.card)
      have hi0_eq : i0 = i0' := hno i0 hi0A i0' hi0'B
      subst hi0_eq
      have hnx : ¬ G.Adj x l0 := fun hx_l0 => hl0_ne (hno l0 (mem_filter.mpr ⟨hl0L, hx_l0, hsl0⟩) i0 hi0'B)
      have hnt : ¬ G.Adj t l0 := fun ht_l0 => hl0_ne.symm (hno i0 hi0A l0 (mem_filter.mpr ⟨hl0L, hsl0, ht_l0⟩))
      have h2 : 2 ≤ (S.filter fun u => ¬ G.Adj u l0).card :=
        (by rw [card_pair htx.symm] : 2 ≤ ({x, t} : Finset V).card).trans (card_le_card fun u hu => by
          simp only [mem_insert, mem_singleton] at hu
          rcases hu with rfl | rfl <;> exact mem_filter.mpr ⟨by assumption, by assumption⟩)
      have := hScol l0 (erase_subset _ _ hl0L); omega
    obtain ⟨t1, ht1A, t2, ht2B', ht12⟩ := hpair_ex
    have ht1L := (mem_filter.mp ht1A).1; have ht2L := (mem_filter.mp ht2B').1
    have hr23_c : ((Vset.erase w).erase r1).card = 2 := by
      rw [card_erase_of_mem hr1, card_erase_of_mem hw, hV4]
    obtain ⟨r2, r3, hr23, hr23_eq⟩ := card_eq_two.mp hr23_c
    have hr2_ne : r2 ≠ r1 := (mem_erase.mp (hr23_eq ▸ mem_insert_self r2 {r3})).1
    have hr3_ne : r3 ≠ r1 := (mem_erase.mp (hr23_eq ▸ mem_insert_of_mem (mem_singleton_self r3))).1
    have hr2R : r2 ∈ Vset.erase w := erase_subset _ _ (hr23_eq ▸ mem_insert_self r2 {r3})
    have hr3R : r3 ∈ Vset.erase w := erase_subset _ _ (hr23_eq ▸ mem_insert_of_mem (mem_singleton_self r3))
    obtain ⟨d1, hd1e, d2, hd2e, hd12⟩ := exists_two_of_card_ge2 (by rw [card_erase_of_mem hd0]; omega : 2 ≤ (D.erase d0).card)
    have hd1D : d1 ∈ D := (mem_erase.mp hd1e).2; have hd10 : d1 ≠ d0 := (mem_erase.mp hd1e).1
    have hd2D : d2 ∈ D := (mem_erase.mp hd2e).2; have hd20 : d2 ≠ d0 := (mem_erase.mp hd2e).1
    let cyc : Fin 12 → V := fun i =>
      match i.val with
      | 0 => x | 1 => t1 | 2 => s | 3 => t2 | 4 => t | 5 => z
      | 6 => d0 | 7 => r3 | 8 => d2 | 9 => r2 | 10 => d1 | _ => r1
    have hB1 : ({x, s, t} : Finset V).card = 3 := by
      rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton] <;> simp [hsx.symm, htx.symm, hst]
    have hB2 : ({t1, t2, z} : Finset V).card = 3 := by
      rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton] <;>
        simp [ht12, (mem_erase.mp ht1L).1, (mem_erase.mp ht2L).1]
    have hB3 : ({d0, d1, d2} : Finset V).card = 3 := by
      rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton] <;> simp [hd10.symm, hd20.symm, hd12]
    have hB4 : ({r1, r2, r3} : Finset V).card = 3 := by
      rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton] <;> simp [hr2_ne.symm, hr3_ne.symm, hr23]
    have hsub1 : ({x, s, t} : Finset V) ⊆ S := by intro u hu; simp at hu; rcases hu with rfl | rfl | rfl <;> assumption
    have hsub2 : ({t1, t2, z} : Finset V) ⊆ T := by
      intro u hu; simp at hu; rcases hu with rfl | rfl | rfl
      · exact erase_subset _ _ ht1L
      · exact erase_subset _ _ ht2L
      · exact hz
    have hsub3 : ({d0, d1, d2} : Finset V) ⊆ D := by intro u hu; simp at hu; rcases hu with rfl | rfl | rfl <;> assumption
    have hsub4 : ({r1, r2, r3} : Finset V) ⊆ Vset := by
      intro u hu; simp at hu; rcases hu with rfl | rfl | rfl
      · exact hr1V
      · exact erase_subset _ _ hr2R
      · exact erase_subset _ _ hr3R
    have hcard12 : (({x, s, t} : Finset V) ∪ {t1, t2, z} ∪ {d0, d1, d2} ∪ {r1, r2, r3}).card = 12 := by
      rw [card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr
            ⟨hdisj_SV.mono hsub1 hsub4, hdisj_TV.mono hsub2 hsub4⟩, hdisj_DV.mono hsub3 hsub4⟩),
        card_union_of_disjoint (Finset.disjoint_union_left.mpr
          ⟨hdisj_SD.mono hsub1 hsub3, hdisj_DT.symm.mono hsub2 hsub3⟩),
        card_union_of_disjoint (hdisj_ST.mono hsub1 hsub2), hB1, hB2, hB3, hB4]
    have hcyc_inj : Function.Injective cyc :=
      injective_of_subset_image cyc ({x, s, t} ∪ {t1, t2, z} ∪ {d0, d1, d2} ∪ {r1, r2, r3}) hcard12 (fun u hu => by
        simp only [mem_union, mem_insert, mem_singleton] at hu
        rcases hu with (((rfl | rfl | rfl) | (rfl | rfl | rfl)) | (rfl | rfl | rfl)) | (rfl | rfl | rfl)
        · exact mem_image.mpr ⟨0, mem_univ _, rfl⟩
        · exact mem_image.mpr ⟨2, mem_univ _, rfl⟩
        · exact mem_image.mpr ⟨4, mem_univ _, rfl⟩
        · exact mem_image.mpr ⟨1, mem_univ _, rfl⟩
        · exact mem_image.mpr ⟨3, mem_univ _, rfl⟩
        · exact mem_image.mpr ⟨5, mem_univ _, rfl⟩
        · exact mem_image.mpr ⟨6, mem_univ _, rfl⟩
        · exact mem_image.mpr ⟨10, mem_univ _, rfl⟩
        · exact mem_image.mpr ⟨8, mem_univ _, rfl⟩
        · exact mem_image.mpr ⟨11, mem_univ _, rfl⟩
        · exact mem_image.mpr ⟨9, mem_univ _, rfl⟩
        · exact mem_image.mpr ⟨7, mem_univ _, rfl⟩)
    have hcyc_adj : ∀ i : Fin 12, G.Adj (cyc i) (cyc ⟨(i.val + 1) % 12, Nat.mod_lt _ (by decide)⟩) := fun i => by
      fin_cases i
      · exact (mem_filter.mp ht1A).2.1
      · exact (mem_filter.mp ht1A).2.2.symm
      · exact (mem_filter.mp ht2B').2.1
      · exact (mem_filter.mp ht2B').2.2.symm
      · exact htz
      · exact hd0z.symm
      · exact hDR d0 hd0 r3 hr3R
      · exact (hDR d2 hd2D r3 hr3R).symm
      · exact hDR d2 hd2D r2 hr2R
      · exact (hDR d1 hd1D r2 hr2R).symm
      · exact hDR d1 hd1D r1 hr1
      · exact hr1_adj.symm
    exact hnoG ((cycle_copy_iff_mod (by decide) G).mpr ⟨cyc, hcyc_inj, hcyc_adj⟩)
  · -- Subcase `x ∉ S`: 7-edge path `x - ys 0 - ... - ys 3 (= z)` + 5-edge return `z - d0 - r2 - d1 - r1 - x`!
    obtain ⟨t0, ht0e⟩ := Finset.card_pos.mp (by
      have := Finset.pred_card_le_card_erase (s := T.filter (G.Adj x)) (a := z); omega :
      0 < ((T.filter (G.Adj x)).erase z).card)
    have ht0z : t0 ≠ z := (mem_erase.mp ht0e).1
    have ht0T : t0 ∈ T := (mem_filter.mp (mem_erase.mp ht0e).2).1
    have hxt0 : G.Adj x t0 := (mem_filter.mp (mem_erase.mp ht0e).2).2
    obtain ⟨xs, ys, hxs, hys, hy0, hy3, hadj⟩ := support_path6 hS3 hT4 hSrow hScol ht0T hz ht0z
    obtain ⟨r2, hr2e⟩ := Finset.card_pos.mp (by rw [card_erase_of_mem hr1, card_erase_of_mem hw, hV4]; omega :
      0 < ((Vset.erase w).erase r1).card)
    have hr21 : r2 ≠ r1 := (mem_erase.mp hr2e).1
    have hr2R : r2 ∈ Vset.erase w := (mem_erase.mp hr2e).2
    obtain ⟨d1, hd1e⟩ := Finset.card_pos.mp (by rw [card_erase_of_mem hd0]; omega : 0 < (D.erase d0).card)
    have hd10 : d1 ≠ d0 := (mem_erase.mp hd1e).1
    have hd1D : d1 ∈ D := (mem_erase.mp hd1e).2
    let cyc : Fin 12 → V := fun i =>
      match i.val with
      | 0 => x | 1 => (ys 0).1 | 2 => (xs 0).1 | 3 => (ys 1).1
      | 4 => (xs 1).1 | 5 => (ys 2).1 | 6 => (xs 2).1 | 7 => (ys 3).1
      | 8 => d0 | 9 => r2 | 10 => d1 | _ => r1
    have hys_surj : univ.image (fun i : Fin 4 => (ys i).1) = T :=
      Finset.eq_of_subset_of_card_le (image_subset_iff.mpr fun i _ => (ys i).2)
        (by rw [card_image_of_injective _ (fun _ _ h => hys (Subtype.ext h)), card_univ, Fintype.card_fin, hT4])
    have hxs_surj : univ.image (fun i : Fin 3 => (xs i).1) = S :=
      Finset.eq_of_subset_of_card_le (image_subset_iff.mpr fun i _ => (xs i).2)
        (by rw [card_image_of_injective _ (fun _ _ h => hxs (Subtype.ext h)), card_univ, Fintype.card_fin, hS3])
    have hsubD : ({d0, d1} : Finset V) ⊆ D := by intro u hu; simp at hu; rcases hu with rfl | rfl <;> assumption
    have hsubV : ({r1, r2} : Finset V) ⊆ Vset := by
      intro u hu; simp at hu; rcases hu with rfl | rfl; exact hr1V; exact erase_subset _ _ hr2R
    have hcard12 : (T ∪ S ∪ {x} ∪ {d0, d1} ∪ {r1, r2}).card = 12 := by
      have hx_not_TS : Disjoint (T ∪ S) {x} := Finset.disjoint_singleton_right.mpr fun h => by
        rcases mem_union.mp h with h | h; exact hxT h; exact hxS h
      have hD_not : Disjoint (T ∪ S ∪ {x}) {d0, d1} := Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_left.mpr ⟨hdisj_DT.symm.mono_right hsubD, hdisj_SD.mono_right hsubD⟩,
         Finset.disjoint_singleton_left.mpr fun h => hxD (hsubD h)⟩
      have hV_not : Disjoint (T ∪ S ∪ {x} ∪ {d0, d1}) {r1, r2} := Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_left.mpr
          ⟨Finset.disjoint_union_left.mpr ⟨hdisj_TV.mono_right hsubV, hdisj_SV.mono_right hsubV⟩,
           Finset.disjoint_singleton_left.mpr fun h => hxV (hsubV h)⟩,
         hdisj_DV.mono hsubD hsubV⟩
      rw [card_union_of_disjoint hV_not, card_union_of_disjoint hD_not, card_union_of_disjoint hx_not_TS,
        card_union_of_disjoint hdisj_ST.symm, hT4, hS3, card_singleton, card_pair hd10.symm, card_pair hr21.symm]
    have hcyc_inj : Function.Injective cyc :=
      injective_of_subset_image cyc (T ∪ S ∪ {x} ∪ {d0, d1} ∪ {r1, r2}) hcard12 (fun u hu => by
        simp only [mem_union, mem_insert, mem_singleton] at hu
        rcases hu with (((huT | huS) | rfl) | (rfl | rfl)) | (rfl | rfl)
        · rw [← hys_surj] at huT; obtain ⟨j, _, rfl⟩ := mem_image.mp huT
          fin_cases j
          · exact mem_image.mpr ⟨1, mem_univ _, rfl⟩
          · exact mem_image.mpr ⟨3, mem_univ _, rfl⟩
          · exact mem_image.mpr ⟨5, mem_univ _, rfl⟩
          · exact mem_image.mpr ⟨7, mem_univ _, rfl⟩
        · rw [← hxs_surj] at huS; obtain ⟨j, _, rfl⟩ := mem_image.mp huS
          fin_cases j
          · exact mem_image.mpr ⟨2, mem_univ _, rfl⟩
          · exact mem_image.mpr ⟨4, mem_univ _, rfl⟩
          · exact mem_image.mpr ⟨6, mem_univ _, rfl⟩
        · exact mem_image.mpr ⟨0, mem_univ _, rfl⟩
        · exact mem_image.mpr ⟨8, mem_univ _, rfl⟩
        · exact mem_image.mpr ⟨10, mem_univ _, rfl⟩
        · exact mem_image.mpr ⟨11, mem_univ _, rfl⟩
        · exact mem_image.mpr ⟨9, mem_univ _, rfl⟩)
    have hcyc_adj : ∀ i : Fin 12, G.Adj (cyc i) (cyc ⟨(i.val + 1) % 12, Nat.mod_lt _ (by decide)⟩) := fun i => by
      fin_cases i
      · change G.Adj x (ys ⟨0, by decide⟩).1; rw [congrArg Subtype.val hy0]; exact hxt0
      · exact (hadj 0).1.symm
      · exact (hadj 0).2
      · exact (hadj 1).1.symm
      · exact (hadj 1).2
      · exact (hadj 2).1.symm
      · exact (hadj 2).2
      · change G.Adj (ys ⟨3, by decide⟩).1 d0; rw [congrArg Subtype.val hy3]; exact hd0z.symm
      · exact hDR d0 hd0 r2 hr2R
      · exact (hDR d1 hd1D r2 hr2R).symm
      · exact hDR d1 hd1D r1 hr1
      · exact hr1_adj.symm
    exact hnoG ((cycle_copy_iff_mod (by decide) G).mpr ⟨cyc, hcyc_inj, hcyc_adj⟩)

/-- **Retained Singleton Lemma (Paper §11.4 §4.2):**
    After discarding at most one row of `HI = {x ∈ Rows | 2 ≤ |T.filter (R.Adj x)|}`,
    all remaining rows of `HI` are complete blue on `(Labs \ T).erase w0` for some `w0 ∈ Labs \ T`. -/
private theorem retain_singleton_red [DecidableEq V] {R B : SimpleGraph V} (hRB : Disjoint R B)
    {Labs Rows T S : Finset V} (hLabs : Labs.card = 8) (hRows : Rows.card = 15) (hdisj : Disjoint Labs Rows)
    (hcross : ∀ a ∈ Labs, ∀ r ∈ Rows, R.Adj a r ∨ B.Adj a r)
    (hstrB : (Rows.filter fun r => 5 ≤ (Labs.filter (B.Adj r)).card).card ≤ 4)
    (hAdm : IsAdmissible R Labs Rows T S) (hM9 : (quartetM R Labs Rows T).card ≤ 9)
    (hnoR : ¬ (cycleGraph 12 ⊑ R)) (hnoB : ¬ (cycleGraph 12 ⊑ B)) :
    let HI := Rows.filter fun x => 2 ≤ (T.filter (R.Adj x)).card
    ∃ bad ⊆ HI, bad.card ≤ 1 ∧ ∃ w0 ∈ Labs \ T, ∀ x ∈ HI \ bad, ∀ r ∈ (Labs \ T).erase w0, B.Adj x r := by
  intro HI
  have ⟨hTL, hT4, hSR, hS3, hSrow, hST, _⟩ := hAdm
  let Vset := Labs \ T
  have hV4 : Vset.card = 4 := by rw [card_sdiff_of_subset hTL, hLabs, hT4]
  let XLarge := Rows.filter fun x => 3 ≤ (T.filter (B.Adj x)).card
  let YLarge := Rows.filter fun x => 3 ≤ (Vset.filter (R.Adj x)).card
  let D := XLarge ∩ YLarge
  obtain ⟨hunion, _, ⟨_, hYout1⟩, hD4, hXout0, _, z, hzT, w, hwV, hz_all, hw_all⟩ :=
    large_structure hRB hLabs hRows hdisj hcross hAdm hM9 hnoR hnoB
  change XLarge ∪ YLarge = Rows \ quartetM R Labs Rows T at hunion
  change (YLarge \ D).card ≤ 1 at hYout1
  change 4 ≤ D.card at hD4
  change (∃ d ∈ D, ∃ w0 ∈ Vset, B.Adj d w0) → XLarge \ D = ∅ at hXout0
  change ∀ d ∈ D, ∀ t ∈ T.erase z, B.Adj d t at hz_all
  change ∀ d ∈ D, ∀ r ∈ Vset.erase w, R.Adj d r at hw_all
  have hDRows : D ⊆ Rows := inter_subset_left.trans (filter_subset _ _)
  have hdisj_HI_D : Disjoint HI D := Finset.disjoint_left.mpr fun x h1 h2 => by
    have h2r := (mem_filter.mp h1).2
    have h3b := (mem_filter.mp (mem_inter.mp h2).1).2
    have hsub : T.filter (B.Adj x) ⊆ T.filter fun y => ¬ R.Adj x y := fun y hy =>
      mem_filter.mpr ⟨(mem_filter.mp hy).1, fun hR => SimpleGraph.disjoint_left.mp hRB x y hR (mem_filter.mp hy).2⟩
    have := card_le_card hsub; have := card_filter_add_neg T (R.Adj x); omega
  -- Case 1: Some `d0 ∈ D` sees `z` in red -> `exceptional_contact` gives `bad = ∅, w0 = w`!
  by_cases hdz : ∃ d0 ∈ D, R.Adj d0 z
  · obtain ⟨d0, hd0, hd0z⟩ := hdz
    refine ⟨∅, empty_subset _, by simp, w, hwV, fun x hx r hr => ?_⟩
    have hxHI : x ∈ HI := (mem_sdiff.mp hx).1
    have hnr : ¬ R.Adj x r := exceptional_contact hS3 hT4 hV4 hD4
      Finset.disjoint_sdiff (hdisj.symm.mono hSR hTL) (hdisj.symm.mono hSR sdiff_subset)
      (hdisj.symm.mono hDRows hTL) (hdisj.symm.mono hDRows sdiff_subset)
      (hdisj_HI_D.mono_left (fun s hs => mem_filter.mpr ⟨hSR hs, by
        have := (hSrow s hs).1; have := card_filter_add_neg T (R.Adj s); omega⟩))
      (fun s hs => (hSrow s hs).1) hST hzT hwV hd0 hw_all hd0z hnoR
      (fun hm => Finset.disjoint_left.mp hdisj (hTL hm) (mem_filter.mp hxHI).1)
      (fun hm => Finset.disjoint_left.mp hdisj (mem_sdiff.mp hm).1 (mem_filter.mp hxHI).1)
      (Finset.disjoint_left.mp hdisj_HI_D hxHI) (mem_filter.mp hxHI).2 r hr
    exact (rb_adj_iff_not hRB hcross (mem_filter.mp hxHI).1 (mem_sdiff.mp (erase_subset _ _ hr)).1).mpr hnr
  · -- Case 2: No `d ∈ D` sees `z` in red -> all `D` are complete blue on `T`!
    push Not at hdz
    have hDT_blue : ∀ d ∈ D, ∀ t ∈ T, B.Adj d t := fun d hd t ht => by
      by_cases htz : t = z
      · subst htz
        exact (rb_adj_iff_not hRB hcross (hDRows hd) (hTL ht)).mpr (hdz d hd)
      · exact hz_all d hd t (mem_erase.mpr ⟨htz, ht⟩)
    -- Key claim: no two distinct `x ≠ y ∈ HI` have distinct red neighbors `rx ≠ ry ∈ Vset`!
    have hno_diff : ∀ x ∈ HI, ∀ y ∈ HI, x ≠ y → ∀ rx ∈ Vset, ∀ ry ∈ Vset, rx ≠ ry →
        R.Adj x rx → R.Adj y ry → False := by
      intro x hxHI y hyHI hxy rx hrx ry hry hrxy hex hey
      let Dfull := D.filter fun d => R.Adj d w
      have hD_miss_le4 : (D \ Dfull).card ≤ 4 := by
        have hsub : D \ Dfull ⊆ Rows.filter fun r => 5 ≤ (Labs.filter (B.Adj r)).card := fun d hd => by
          have hdD := (mem_sdiff.mp hd).1
          have hdnR : ¬ R.Adj d w := fun h => (mem_sdiff.mp hd).2 (mem_filter.mpr ⟨hdD, h⟩)
          have hdwB : B.Adj d w := (rb_adj_iff_not hRB hcross (hDRows hdD) (mem_sdiff.mp hwV).1).mpr hdnR
          have h5 : insert w T ⊆ Labs.filter (B.Adj d) := fun l hl => by
            rcases mem_insert.mp hl with rfl | hlT
            · exact mem_filter.mpr ⟨(mem_sdiff.mp hwV).1, hdwB⟩
            · exact mem_filter.mpr ⟨hTL hlT, hDT_blue d hdD l hlT⟩
          have hc5 : (insert w T).card = 5 := by
            rw [card_insert_of_notMem (mem_sdiff.mp hwV).2, hT4]
          exact mem_filter.mpr ⟨hDRows hdD, hc5 ▸ card_le_card h5⟩
        exact (card_le_card hsub).trans hstrB
      by_cases hDf2 : 2 ≤ Dfull.card
      · -- Subcase 2a (`2 ≤ |Dfull|`): 8-edge red path through `Vset` and 3 `D` rows + 4-edge red return via `four_edge_conn`!
        have hv12_c : ((Vset.erase rx).erase ry).card = 2 := by
          rw [card_erase_of_mem (mem_erase.mpr ⟨hrxy.symm, hry⟩), card_erase_of_mem hrx, hV4]
        obtain ⟨v1, v2, hv12, hv12_eq⟩ := card_eq_two.mp hv12_c
        have hv1V : v1 ∈ Vset := erase_subset _ _ (erase_subset _ _ (hv12_eq ▸ mem_insert_self v1 {v2}))
        have hv2V : v2 ∈ Vset := erase_subset _ _ (erase_subset _ _ (hv12_eq ▸ mem_insert_of_mem (mem_singleton_self v2)))
        have hv1_rx : v1 ≠ rx := (mem_erase.mp (erase_subset _ _ (hv12_eq ▸ mem_insert_self v1 {v2}))).1
        have hv1_ry : v1 ≠ ry := (mem_erase.mp (hv12_eq ▸ mem_insert_self v1 {v2})).1
        have hv2_rx : v2 ≠ rx := (mem_erase.mp (erase_subset _ _ (hv12_eq ▸ mem_insert_of_mem (mem_singleton_self v2)))).1
        have hv2_ry : v2 ≠ ry := (mem_erase.mp (hv12_eq ▸ mem_insert_of_mem (mem_singleton_self v2))).1
        obtain ⟨a1, ha1f, a2, ha2f, ha12⟩ := exists_two_of_card_ge2 hDf2
        have ha1D := (mem_filter.mp ha1f).1; have ha1w := (mem_filter.mp ha1f).2
        have ha2D := (mem_filter.mp ha2f).1; have ha2w := (mem_filter.mp ha2f).2
        have hb1_pos : 0 < ((D.erase a1).erase a2).card := by
          have := Finset.pred_card_le_card_erase (s := D) (a := a1)
          have := Finset.pred_card_le_card_erase (s := D.erase a1) (a := a2); omega
        obtain ⟨b1, hb1e⟩ := Finset.card_pos.mp hb1_pos
        have hb12 : b1 ≠ a2 := (mem_erase.mp hb1e).1
        have hb11 : b1 ≠ a1 := (mem_erase.mp (mem_erase.mp hb1e).2).1
        have hb1D : b1 ∈ D := (mem_erase.mp (mem_erase.mp hb1e).2).2
        have hfull_all : ∀ d ∈ D, R.Adj d w → ∀ v ∈ Vset, R.Adj d v := fun d hd hdw v hv => by
          by_cases hvw : v = w
          · exact hvw ▸ hdw
          · exact hw_all d hd v (mem_erase.mpr ⟨hvw, hv⟩)
        obtain ⟨d0, d1, d2, hd0D, hd1D, hd2D, hd01, hd02, hd12, he0a, he0b, he1a, he1b, he2a, he2b⟩ :
            ∃ d0 d1 d2 : V, d0 ∈ D ∧ d1 ∈ D ∧ d2 ∈ D ∧ d0 ≠ d1 ∧ d0 ≠ d2 ∧ d1 ≠ d2 ∧
              R.Adj d0 rx ∧ R.Adj d0 v1 ∧ R.Adj d1 v1 ∧ R.Adj d1 v2 ∧ R.Adj d2 v2 ∧ R.Adj d2 ry := by
          by_cases hw1 : v1 = w
          · exact ⟨a1, a2, b1, ha1D, ha2D, hb1D, ha12, hb11.symm, hb12.symm,
              hfull_all a1 ha1D ha1w rx hrx, hfull_all a1 ha1D ha1w v1 hv1V,
              hfull_all a2 ha2D ha2w v1 hv1V, hfull_all a2 ha2D ha2w v2 hv2V,
              hw_all b1 hb1D v2 (mem_erase.mpr ⟨hw1 ▸ hv12.symm, hv2V⟩),
              hw_all b1 hb1D ry (mem_erase.mpr ⟨hw1 ▸ hv1_ry.symm, hry⟩)⟩
          · by_cases hw2 : v2 = w
            · exact ⟨b1, a1, a2, hb1D, ha1D, ha2D, hb11, hb12, ha12,
                hw_all b1 hb1D rx (mem_erase.mpr ⟨hw2 ▸ hv2_rx.symm, hrx⟩),
                hw_all b1 hb1D v1 (mem_erase.mpr ⟨hw1, hv1V⟩),
                hfull_all a1 ha1D ha1w v1 hv1V, hfull_all a1 ha1D ha1w v2 hv2V,
                hfull_all a2 ha2D ha2w v2 hv2V, hfull_all a2 ha2D ha2w ry hry⟩
            · exact ⟨a1, b1, a2, ha1D, hb1D, ha2D, hb11.symm, ha12, hb12,
                hfull_all a1 ha1D ha1w rx hrx, hfull_all a1 ha1D ha1w v1 hv1V,
                hw_all b1 hb1D v1 (mem_erase.mpr ⟨hw1, hv1V⟩),
                hw_all b1 hb1D v2 (mem_erase.mpr ⟨hw2, hv2V⟩),
                hfull_all a2 ha2D ha2w v2 hv2V, hfull_all a2 ha2D ha2w ry hry⟩
        obtain ⟨s, hsS, hsx, hsy, t1, ht1T, t2, ht2T, ht12, hxt1, hst1, hst2, hyt2⟩ :=
          four_edge_conn hT4 hS3 (fun s hs => (hSrow s hs).1) hST (mem_filter.mp hxHI).2 (mem_filter.mp hyHI).2 hxy
        let cyc : Fin 12 → V := fun i =>
          match i.val with
          | 0 => x | 1 => rx | 2 => d0 | 3 => v1 | 4 => d1 | 5 => v2
          | 6 => d2 | 7 => ry | 8 => y | 9 => t2 | 10 => s | _ => t1
        have hB1 : ({rx, v1, v2, ry} : Finset V).card = 4 := by
          rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton] <;>
            simp [hv1_rx.symm, hv2_rx.symm, hrxy, hv12, hv1_ry, hv2_ry]
        have hB2 : ({d0, d1, d2} : Finset V).card = 3 := by
          rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton] <;> simp [hd01, hd02, hd12]
        have hB3 : ({x, y, s} : Finset V).card = 3 := by
          rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton] <;> simp [hxy, hsx.symm, hsy.symm]
        have hB4 : ({t1, t2} : Finset V).card = 2 := card_pair ht12
        have hsub1 : ({rx, v1, v2, ry} : Finset V) ⊆ Vset := by
          intro u hu; simp at hu; rcases hu with rfl | rfl | rfl | rfl <;> assumption
        have hsub2 : ({d0, d1, d2} : Finset V) ⊆ D := by
          intro u hu; simp at hu; rcases hu with rfl | rfl | rfl <;> assumption
        have hsub3 : ({x, y, s} : Finset V) ⊆ HI := by
          intro u hu; simp at hu; rcases hu with hu | hu | hu <;> rw [hu]
          · exact hxHI
          · exact hyHI
          · exact mem_filter.mpr ⟨hSR hsS, by have := (hSrow s hsS).1; have := card_filter_add_neg T (R.Adj s); omega⟩
        have hsub4 : ({t1, t2} : Finset V) ⊆ T := by intro u hu; simp at hu; rcases hu with rfl | rfl <;> assumption
        have hcard12 : (({rx, v1, v2, ry} : Finset V) ∪ {d0, d1, d2} ∪ {x, y, s} ∪ {t1, t2}).card = 12 := by
          have hHI_R : HI ⊆ Rows := filter_subset _ _
          rw [card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr
                ⟨Finset.disjoint_sdiff.symm.mono hsub1 hsub4, hdisj.symm.mono (hsub2.trans hDRows) (hsub4.trans hTL)⟩,
                hdisj.symm.mono (hsub3.trans hHI_R) (hsub4.trans hTL)⟩),
            card_union_of_disjoint (Finset.disjoint_union_left.mpr
              ⟨hdisj.mono (hsub1.trans sdiff_subset) (hsub3.trans hHI_R), hdisj_HI_D.symm.mono hsub2 hsub3⟩),
            card_union_of_disjoint (hdisj.mono (hsub1.trans sdiff_subset) (hsub2.trans hDRows)),
            hB1, hB2, hB3, hB4]
        have hcyc_inj : Function.Injective cyc :=
          injective_of_subset_image cyc ({rx, v1, v2, ry} ∪ {d0, d1, d2} ∪ {x, y, s} ∪ {t1, t2}) hcard12 (fun u hu => by
            simp only [mem_union, mem_insert, mem_singleton] at hu
            rcases hu with (((rfl | rfl | rfl | rfl) | (rfl | rfl | rfl)) | (rfl | rfl | rfl)) | (rfl | rfl)
            · exact mem_image.mpr ⟨1, mem_univ _, rfl⟩
            · exact mem_image.mpr ⟨3, mem_univ _, rfl⟩
            · exact mem_image.mpr ⟨5, mem_univ _, rfl⟩
            · exact mem_image.mpr ⟨7, mem_univ _, rfl⟩
            · exact mem_image.mpr ⟨2, mem_univ _, rfl⟩
            · exact mem_image.mpr ⟨4, mem_univ _, rfl⟩
            · exact mem_image.mpr ⟨6, mem_univ _, rfl⟩
            · exact mem_image.mpr ⟨0, mem_univ _, rfl⟩
            · exact mem_image.mpr ⟨8, mem_univ _, rfl⟩
            · exact mem_image.mpr ⟨10, mem_univ _, rfl⟩
            · exact mem_image.mpr ⟨11, mem_univ _, rfl⟩
            · exact mem_image.mpr ⟨9, mem_univ _, rfl⟩)
        have hcyc_adj : ∀ i : Fin 12, R.Adj (cyc i) (cyc ⟨(i.val + 1) % 12, Nat.mod_lt _ (by decide)⟩) := fun i => by
          fin_cases i
          · exact hex
          · exact he0a.symm
          · exact he0b
          · exact he1a.symm
          · exact he1b
          · exact he2a.symm
          · exact he2b
          · exact hey.symm
          · exact hyt2
          · exact hst2.symm
          · exact hst1
          · exact hxt1.symm
        exact hnoR ((cycle_copy_iff_mod (by decide) R).mpr ⟨cyc, hcyc_inj, hcyc_adj⟩)
      · -- Subcase 2b (`|Dfull| ≤ 1`): forces `|D| = 5`, `|Dfull| = 1`, `|M| = 9`, `M` complete red on `T.erase z`, 6+6 cycle!
        have hDfull_sub : Dfull ⊆ D := filter_subset _ _
        have hDfull_split : (D \ Dfull).card + Dfull.card = D.card := by
          rw [card_sdiff_of_subset hDfull_sub, Nat.sub_add_cancel (card_le_card hDfull_sub)]
        have hDmiss_pos : 0 < (D \ Dfull).card := by omega
        obtain ⟨db, hdb⟩ := Finset.card_pos.mp hDmiss_pos
        have hdbD : db ∈ D := (mem_sdiff.mp hdb).1
        have hdbwB : B.Adj db w :=
          (rb_adj_iff_not hRB hcross (hDRows hdbD) (mem_sdiff.mp hwV).1).mpr
            (fun hR => (mem_sdiff.mp hdb).2 (mem_filter.mpr ⟨hdbD, hR⟩))
        have hX0 : XLarge \ D = ∅ := hXout0 ⟨db, hdbD, w, hwV, hdbwB⟩
        have hunion_eq : Rows \ quartetM R Labs Rows T = D ∪ (YLarge \ D) := by
          rw [← hunion]; ext u; simp only [D, mem_union, mem_sdiff, mem_inter]
          have hnoX : u ∈ XLarge → u ∈ YLarge := fun hX => by
            by_contra hY
            have : u ∈ XLarge \ D := mem_sdiff.mpr ⟨hX, fun h => hY (mem_inter.mp h).2⟩
            rw [hX0] at this; exact notMem_empty u this
          tauto
        have hD_Y : D.card + (YLarge \ D).card = 15 - (quartetM R Labs Rows T).card := by
          have hMR : quartetM R Labs Rows T ⊆ Rows := filter_subset _ _
          rw [← card_union_of_disjoint Finset.disjoint_sdiff, ← hunion_eq,
            card_sdiff_of_subset hMR, hRows]
        have hD5 : D.card = 5 := by omega
        have hDf1 : Dfull.card = 1 := by omega
        have hM_eq9 : (quartetM R Labs Rows T).card = 9 := by omega
        obtain ⟨df, hDf_eq⟩ := card_eq_one.mp hDf1
        have hdf_f : df ∈ Dfull := hDf_eq.symm ▸ mem_singleton_self df
        have hdfD : df ∈ D := (mem_filter.mp hdf_f).1
        have hdfw : R.Adj df w := (mem_filter.mp hdf_f).2
        -- Every `m ∈ M` is complete red on `T.erase z` (by `exceptional_contact` in blue via `db - w`)!
        have hAdmB := isAdmissible_swap hRB hLabs hcross hAdm
        have hM_redL : ∀ m ∈ quartetM R Labs Rows T, ∀ l ∈ T.erase z, R.Adj m l := by
          intro m hm l hl
          have hmR : m ∈ Rows := (mem_filter.mp hm).1
          have hmV2 : 2 ≤ (Vset.filter (B.Adj m)).card := by
            have h2 := (mem_filter.mp hm).2.2
            have hEq : Vset.filter (B.Adj m) = Vset.filter fun v => ¬ R.Adj m v := by
              ext v; simp only [mem_filter]
              exact ⟨fun ⟨hv, hB⟩ => ⟨hv, (rb_adj_iff_not hRB hcross hmR (mem_sdiff.mp hv).1).mp hB⟩,
                fun ⟨hv, hnR⟩ => ⟨hv, (rb_adj_iff_not hRB hcross hmR (mem_sdiff.mp hv).1).mpr hnR⟩⟩
            rw [hEq]; exact h2
          have hnB : ¬ B.Adj m l := exceptional_contact hS3 hV4 hT4 hD4
            Finset.disjoint_sdiff.symm (hdisj.symm.mono hSR sdiff_subset) (hdisj.symm.mono hSR hTL)
            (hdisj.symm.mono hDRows sdiff_subset) (hdisj.symm.mono hDRows hTL)
            (hdisj_HI_D.mono_left (fun s hs => mem_filter.mpr ⟨hSR hs, by
              have := (hSrow s hs).1; have := card_filter_add_neg T (R.Adj s); omega⟩))
            (fun s hs => (hAdmB.2.2.2.2.1 s hs).1) hAdmB.2.2.2.2.2.1 hwV hzT hdbD hz_all hdbwB hnoB
            (fun h => Finset.disjoint_left.mp hdisj (mem_sdiff.mp h).1 hmR)
            (fun h => Finset.disjoint_left.mp hdisj (hTL h) hmR)
            (fun h => Finset.disjoint_left.mp hdisj_HI_D (mem_filter.mpr ⟨hmR, (mem_filter.mp hm).2.1⟩) h)
            hmV2 l hl
          rcases hcross l (hTL (erase_subset _ _ hl)) m hmR with hR | hB
          · exact hR.symm
          · exact (hnB hB.symm).elim
        -- Helper for the 6+6 cycle once `v ∈ M` and `u ∈ HI` (`u ≠ v`)!
        have hclose66 : ∀ (u v ru rv : V), u ∈ HI → v ∈ quartetM R Labs Rows T → u ≠ v →
            ru ∈ Vset → rv ∈ Vset → ru ≠ rv → R.Adj u ru → R.Adj v rv → False := by
          intro u v ru rv huHI hvM huv hru hrv hruv heu hev
          have hrm_pos : 0 < (((Vset.erase w).erase ru).erase rv).card := by
            have h0 : (Vset.erase w).card = 3 := by rw [card_erase_of_mem hwV, hV4]
            have := Finset.pred_card_le_card_erase (s := Vset.erase w) (a := ru)
            have := Finset.pred_card_le_card_erase (s := (Vset.erase w).erase ru) (a := rv); omega
          obtain ⟨rm, hrme⟩ := Finset.card_pos.mp hrm_pos
          have hrm_rv : rm ≠ rv := (mem_erase.mp hrme).1
          have hrm_ru : rm ≠ ru := (mem_erase.mp (mem_erase.mp hrme).2).1
          have hrmR : rm ∈ Vset.erase w := (mem_erase.mp (mem_erase.mp hrme).2).2
          obtain ⟨d_oth, hdoth_e⟩ := Finset.card_pos.mp (by rw [card_erase_of_mem hdfD, hD5]; omega :
            0 < (D.erase df).card)
          have hdoth_ne : d_oth ≠ df := (mem_erase.mp hdoth_e).1
          have hdoth_D : d_oth ∈ D := (mem_erase.mp hdoth_e).2
          have hdf_all : ∀ a ∈ Vset, R.Adj df a := fun a ha => by
            by_cases haw : a = w; exact haw ▸ hdfw; exact hw_all df hdfD a (mem_erase.mpr ⟨haw, ha⟩)
          obtain ⟨d1, d2, hd1D, hd2D, hd12, hd1u, hd1m, hd2m, hd2v⟩ :
              ∃ d1 d2 : V, d1 ∈ D ∧ d2 ∈ D ∧ d1 ≠ d2 ∧
                R.Adj d1 ru ∧ R.Adj d1 rm ∧ R.Adj d2 rm ∧ R.Adj d2 rv := by
            by_cases hruw : ru = w
            · exact ⟨df, d_oth, hdfD, hdoth_D, hdoth_ne.symm, hdf_all ru hru, hdf_all rm (erase_subset _ _ hrmR),
                hw_all d_oth hdoth_D rm hrmR, hw_all d_oth hdoth_D rv (mem_erase.mpr ⟨hruw ▸ hruv.symm, hrv⟩)⟩
            · by_cases hrvw : rv = w
              · exact ⟨d_oth, df, hdoth_D, hdfD, hdoth_ne,
                  hw_all d_oth hdoth_D ru (mem_erase.mpr ⟨hruw, hru⟩), hw_all d_oth hdoth_D rm hrmR,
                  hdf_all rm (erase_subset _ _ hrmR), hdf_all rv hrv⟩
              · exact ⟨df, d_oth, hdfD, hdoth_D, hdoth_ne.symm, hdf_all ru hru, hdf_all rm (erase_subset _ _ hrmR),
                  hw_all d_oth hdoth_D rm hrmR, hw_all d_oth hdoth_D rv (mem_erase.mpr ⟨hrvw, hrv⟩)⟩
          obtain ⟨l1, hl1e⟩ := Finset.card_pos.mp (by
            have := (mem_filter.mp huHI).2
            have := Finset.pred_card_le_card_erase (s := T.filter (R.Adj u)) (a := z); omega :
            0 < ((T.filter (R.Adj u)).erase z).card)
          have hl1z : l1 ≠ z := (mem_erase.mp hl1e).1
          have hl1T : l1 ∈ T := (mem_filter.mp (mem_erase.mp hl1e).2).1
          have hul1 : R.Adj u l1 := (mem_filter.mp (mem_erase.mp hl1e).2).2
          have hl1L : l1 ∈ T.erase z := mem_erase.mpr ⟨hl1z, hl1T⟩
          have hL2_c : ((T.erase z).erase l1).card = 2 := by rw [card_erase_of_mem hl1L, card_erase_of_mem hzT, hT4]
          obtain ⟨l2, l3, hl23, hL2_eq⟩ := card_eq_two.mp hL2_c
          have hl21 : l2 ≠ l1 := (mem_erase.mp (hL2_eq ▸ mem_insert_self l2 {l3})).1
          have hl31 : l3 ≠ l1 := (mem_erase.mp (hL2_eq ▸ mem_insert_of_mem (mem_singleton_self l3))).1
          have hl2L : l2 ∈ T.erase z := erase_subset _ _ (hL2_eq ▸ mem_insert_self l2 {l3})
          have hl3L : l3 ∈ T.erase z := erase_subset _ _ (hL2_eq ▸ mem_insert_of_mem (mem_singleton_self l3))
          have hm12_ge2 : 2 ≤ (((quartetM R Labs Rows T).erase u).erase v).card := by
            have := Finset.pred_card_le_card_erase (s := quartetM R Labs Rows T) (a := u)
            have := Finset.pred_card_le_card_erase (s := (quartetM R Labs Rows T).erase u) (a := v); omega
          obtain ⟨m1, hm1e, m2, hm2e, hm12⟩ := exists_two_of_card_ge2 hm12_ge2
          have hm1v : m1 ≠ v := (mem_erase.mp hm1e).1
          have hm1u : m1 ≠ u := (mem_erase.mp (mem_erase.mp hm1e).2).1
          have hm1M : m1 ∈ quartetM R Labs Rows T := (mem_erase.mp (mem_erase.mp hm1e).2).2
          have hm2v : m2 ≠ v := (mem_erase.mp hm2e).1
          have hm2u : m2 ≠ u := (mem_erase.mp (mem_erase.mp hm2e).2).1
          have hm2M : m2 ∈ quartetM R Labs Rows T := (mem_erase.mp (mem_erase.mp hm2e).2).2
          let cyc : Fin 12 → V := fun i =>
            match i.val with
            | 0 => u | 1 => ru | 2 => d1 | 3 => rm | 4 => d2 | 5 => rv
            | 6 => v | 7 => l3 | 8 => m2 | 9 => l2 | 10 => m1 | _ => l1
          have hB1 : ({ru, rm, rv} : Finset V).card = 3 := by
            rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton] <;> simp [hrm_ru.symm, hruv, hrm_rv]
          have hB2 : ({d1, d2} : Finset V).card = 2 := card_pair hd12
          have hB3 : ({u, v, m1, m2} : Finset V).card = 4 := by
            rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton] <;>
              simp [huv, hm1u.symm, hm2u.symm, hm1v.symm, hm2v.symm, hm12]
          have hB4 : ({l1, l2, l3} : Finset V).card = 3 := by
            rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton] <;> simp [hl21.symm, hl31.symm, hl23]
          have hsub1 : ({ru, rm, rv} : Finset V) ⊆ Vset := by
            intro a ha; simp at ha; rcases ha with rfl | rfl | rfl
            · exact hru
            · exact erase_subset _ _ hrmR
            · exact hrv
          have hsub2 : ({d1, d2} : Finset V) ⊆ D := by intro a ha; simp at ha; rcases ha with rfl | rfl <;> assumption
          have hsub3 : ({u, v, m1, m2} : Finset V) ⊆ HI := by
            intro a ha; simp at ha; rcases ha with rfl | rfl | rfl | rfl
            · exact huHI
            · exact mem_filter.mpr ⟨(mem_filter.mp hvM).1, (mem_filter.mp hvM).2.1⟩
            · exact mem_filter.mpr ⟨(mem_filter.mp hm1M).1, (mem_filter.mp hm1M).2.1⟩
            · exact mem_filter.mpr ⟨(mem_filter.mp hm2M).1, (mem_filter.mp hm2M).2.1⟩
          have hsub4 : ({l1, l2, l3} : Finset V) ⊆ T := by
            intro a ha; simp at ha; rcases ha with rfl | rfl | rfl
            · exact hl1T
            · exact erase_subset _ _ hl2L
            · exact erase_subset _ _ hl3L
          have hcard12 : (({ru, rm, rv} : Finset V) ∪ {d1, d2} ∪ {u, v, m1, m2} ∪ {l1, l2, l3}).card = 12 := by
            have hHI_R : HI ⊆ Rows := filter_subset _ _
            rw [card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr
                  ⟨Finset.disjoint_sdiff.symm.mono hsub1 hsub4, hdisj.symm.mono (hsub2.trans hDRows) (hsub4.trans hTL)⟩,
                  hdisj.symm.mono (hsub3.trans hHI_R) (hsub4.trans hTL)⟩),
              card_union_of_disjoint (Finset.disjoint_union_left.mpr
                ⟨hdisj.mono (hsub1.trans sdiff_subset) (hsub3.trans hHI_R), hdisj_HI_D.symm.mono hsub2 hsub3⟩),
              card_union_of_disjoint (hdisj.mono (hsub1.trans sdiff_subset) (hsub2.trans hDRows)),
              hB1, hB2, hB3, hB4]
          have hcyc_inj : Function.Injective cyc :=
            injective_of_subset_image cyc ({ru, rm, rv} ∪ {d1, d2} ∪ {u, v, m1, m2} ∪ {l1, l2, l3}) hcard12 (fun a ha => by
              simp only [mem_union, mem_insert, mem_singleton] at ha
              rcases ha with (((rfl | rfl | rfl) | (rfl | rfl)) | (rfl | rfl | rfl | rfl)) | (rfl | rfl | rfl)
              · exact mem_image.mpr ⟨1, mem_univ _, rfl⟩
              · exact mem_image.mpr ⟨3, mem_univ _, rfl⟩
              · exact mem_image.mpr ⟨5, mem_univ _, rfl⟩
              · exact mem_image.mpr ⟨2, mem_univ _, rfl⟩
              · exact mem_image.mpr ⟨4, mem_univ _, rfl⟩
              · exact mem_image.mpr ⟨0, mem_univ _, rfl⟩
              · exact mem_image.mpr ⟨6, mem_univ _, rfl⟩
              · exact mem_image.mpr ⟨10, mem_univ _, rfl⟩
              · exact mem_image.mpr ⟨8, mem_univ _, rfl⟩
              · exact mem_image.mpr ⟨11, mem_univ _, rfl⟩
              · exact mem_image.mpr ⟨9, mem_univ _, rfl⟩
              · exact mem_image.mpr ⟨7, mem_univ _, rfl⟩)
          have hcyc_adj : ∀ i : Fin 12, R.Adj (cyc i) (cyc ⟨(i.val + 1) % 12, Nat.mod_lt _ (by decide)⟩) := fun i => by
            fin_cases i
            · exact heu
            · exact hd1u.symm
            · exact hd1m
            · exact hd2m.symm
            · exact hd2v
            · exact hev.symm
            · exact hM_redL v hvM l3 hl3L
            · exact (hM_redL m2 hm2M l3 hl3L).symm
            · exact hM_redL m2 hm2M l2 hl2L
            · exact (hM_redL m1 hm1M l2 hl2L).symm
            · exact hM_redL m1 hm1M l1 hl1L
            · exact hul1.symm
          exact hnoR ((cycle_copy_iff_mod (by decide) R).mpr ⟨cyc, hcyc_inj, hcyc_adj⟩)
        by_cases hyM : y ∈ quartetM R Labs Rows T
        · exact hclose66 x y rx ry hxHI hyM hxy hrx hry hrxy hex hey
        · have hxM : x ∈ quartetM R Labs Rows T := by
            by_contra hxnotM
            have hsub2 : ({x, y} : Finset V) ⊆ YLarge \ D := fun a ha => by
              simp only [mem_insert, mem_singleton] at ha
              have haHI : a ∈ HI := by rcases ha with rfl | rfl <;> assumption
              have hanM : a ∉ quartetM R Labs Rows T := by rcases ha with rfl | rfl <;> assumption
              have haRM : a ∈ Rows \ quartetM R Labs Rows T := mem_sdiff.mpr ⟨(mem_filter.mp haHI).1, hanM⟩
              rw [hunion_eq] at haRM
              rcases mem_union.mp haRM with haD | haYD
              · exact (Finset.disjoint_left.mp hdisj_HI_D haHI haD).elim
              · exact haYD
            have := (by rw [card_pair hxy] : 2 ≤ ({x, y} : Finset V).card).trans (card_le_card hsub2); omega
          exact hclose66 y x ry rx hyHI hxM hxy.symm hry hrx hrxy.symm hey hex
    -- Now convert `hno_diff` into `bad ⊆ HI` (`bad.card ≤ 1`) and `w0 ∈ Vset`!
    by_cases hbig : ∃ x0 ∈ HI, 2 ≤ (Vset.filter (R.Adj x0)).card
    · obtain ⟨x0, hx0HI, hx02⟩ := hbig
      refine ⟨{x0}, singleton_subset_iff.mpr hx0HI, by simp, w, hwV, fun x hx r hr => ?_⟩
      have hxHI := (mem_sdiff.mp hx).1
      have hxx0 : x ≠ x0 := fun h => (mem_sdiff.mp hx).2 (h ▸ mem_singleton_self x0)
      have hrV := (mem_erase.mp hr).2
      rcases hcross r (mem_sdiff.mp hrV).1 x (mem_filter.mp hxHI).1 with hR | hB
      · exfalso
        obtain ⟨r', hr'e⟩ := Finset.card_pos.mp (by
          have := Finset.pred_card_le_card_erase (s := Vset.filter (R.Adj x0)) (a := r); omega :
          0 < ((Vset.filter (R.Adj x0)).erase r).card)
        exact hno_diff x hxHI x0 hx0HI hxx0 r hrV r' (mem_filter.mp (mem_erase.mp hr'e).2).1
          (mem_erase.mp hr'e).1.symm hR.symm (mem_filter.mp (mem_erase.mp hr'e).2).2
      · exact hB.symm
    · push Not at hbig
      by_cases hany : ∃ x0 ∈ HI, ∃ w0 ∈ Vset, R.Adj x0 w0
      · obtain ⟨x0, hx0HI, w0, hw0V, hx0w0⟩ := hany
        refine ⟨∅, empty_subset _, by simp, w0, hw0V, fun x hx r hr => ?_⟩
        have hxHI := (mem_sdiff.mp hx).1
        have hrw0 := (mem_erase.mp hr).1; have hrV := (mem_erase.mp hr).2
        rcases hcross r (mem_sdiff.mp hrV).1 x (mem_filter.mp hxHI).1 with hR | hB
        · exfalso
          by_cases hxx0 : x = x0
          · subst hxx0
            have h2 : 2 ≤ (Vset.filter (R.Adj x)).card :=
              (by rw [card_pair hrw0] : 2 ≤ ({r, w0} : Finset V).card).trans (card_le_card fun v hv => by
                simp only [mem_insert, mem_singleton] at hv
                rcases hv with hv | hv <;> rw [hv]
                · exact mem_filter.mpr ⟨hrV, hR.symm⟩
                · exact mem_filter.mpr ⟨hw0V, hx0w0⟩)
            have := hbig x hxHI; omega
          · exact hno_diff x hxHI x0 hx0HI hxx0 r hrV w0 hw0V hrw0 hR.symm hx0w0
        · exact hB.symm
      · push Not at hany
        refine ⟨∅, empty_subset _, by simp, w, hwV, fun x hx r hr => ?_⟩
        have hxHI := (mem_sdiff.mp hx).1; have hrV := (mem_erase.mp hr).2
        rcases hcross r (mem_sdiff.mp hrV).1 x (mem_filter.mp hxHI).1 with hR | hB
        · exact (hany x hxHI r hrV hR.symm).elim
        · exact hB.symm

/-- **Sender Rule Closure (Paper §11.4 §4.3):**
    Given `Z` complete in `G` to a label triple `U` (`|U| = 3`, `Disjoint Z U`),
    a linear forest of `j ≥ 1` pairs in `Z` of support size `≤ 3 + j ≤ |Z|` and total weight
    `j + #supplied = 6` (using distinct exterior senders outside `Z ∪ U`) yields `cycleGraph 12 ⊑ G`. -/
private lemma sender_rule_close_c12 [DecidableEq V] {G : SimpleGraph V}
    {Z U : Finset V} (hU3 : U.card = 3) (hdisj : Disjoint Z U)
    (hfull : ∀ x ∈ Z, ∀ u ∈ U, G.Adj x u)
    {j : ℕ} (hj : 1 ≤ j) (hZm : 3 + j ≤ Z.card)
    {pair : Fin j → V × V} (hlin : IsLinearForestPairs Z pair)
    (hsupp_le : (pairSupp pair).card ≤ 3 + j)
    (realize : Fin j → Option V)
    (hreal_link : ∀ r : Fin j, realize r = none → G.Adj (pair r).1 (pair r).2)
    (hreal_sup : ∀ (r : Fin j) (w : V), realize r = some w →
      w ∉ Z ∧ w ∉ U ∧ G.Adj (pair r).1 w ∧ G.Adj (pair r).2 w)
    (hreal_inj : ∀ (r1 r2 : Fin j) (w : V), realize r1 = some w → realize r2 = some w → r1 = r2)
    (hwt : j + (univ.filter fun r : Fin j => (realize r).isSome).card = 6) :
    cycleGraph 12 ⊑ G := by
  have hpad_avail : (3 + j) - (pairSupp pair).card ≤ (Z \ pairSupp pair).card := by
    rw [card_sdiff_of_subset hlin.1]; omega
  obtain ⟨F, hFsub, hFc⟩ := exists_subset_card_eq hpad_avail
  let Sel := pairSupp pair ∪ F
  have hSelZ : Sel ⊆ Z := union_subset hlin.1 (hFsub.trans sdiff_subset)
  have hSelc : Sel.card = 3 + j := by
    rw [card_union_of_disjoint (Finset.disjoint_left.mpr fun x h1 h2 => (mem_sdiff.mp (hFsub h2)).2 h1), hFc]; omega
  let H : Sel → (U ⊕ Fin j) → Prop := fun x c =>
    match c with
    | Sum.inl y => G.Adj x.1 y.1
    | Sum.inr r => x.1 = (pair r).1 ∨ x.1 = (pair r).2
  have hcyc : HasBipCycle H (3 + j) :=
    linear_forest_to_bipCycle (k := 3 + j) (m := j) (by omega) (by omega) hSelc
      (by rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_fin, hU3])
      (hlin.mono subset_union_left) Sum.inr Sum.inr_injective
      (fun r h1 h2 => ⟨Or.inl rfl, Or.inr rfl⟩)
      (fun x c hne => by
        cases c with
        | inl y => exact hfull x.1 (hSelZ x.2) y.1 y.2
        | inr r => exact (hne r rfl).elim)
  refine (quartet_dummy_cycle_to_c12 (pair := pair) (by rw [hSelc, hU3]) (hdisj.mono_left hSelZ)
    realize hreal_link (fun r w hw => ⟨fun hm => (hreal_sup r w hw).1 (hSelZ hm), (hreal_sup r w hw).2⟩)
    hreal_inj (by rw [hSelc, hU3]; omega)
    (by rw [hSelc]; convert hcyc using 1 <;> (funext x c; cases c <;> rfl))).2

/-- **Three-Senders Rule (Paper §11.4 §4.3):**
    Three distinct exterior senders outside `Z ∪ U` each with `≥ 3` `G`-neighbors in `Z` (`|Z| ≥ 6`)
    must all have the EXACT SAME 3-element neighborhood in `Z`. -/
private lemma three_senders_same_triple [DecidableEq V] {G : SimpleGraph V}
    {Z U : Finset V} (hU3 : U.card = 3) (hdisj : Disjoint Z U)
    (hfull : ∀ x ∈ Z, ∀ u ∈ U, G.Adj x u) (hZ6 : 6 ≤ Z.card) (hnoG : ¬ (cycleGraph 12 ⊑ G))
    {s1 s2 s3 : V} (hs1Z : s1 ∉ Z) (hs2Z : s2 ∉ Z) (hs3Z : s3 ∉ Z)
    (hs1U : s1 ∉ U) (hs2U : s2 ∉ U) (hs3U : s3 ∉ U)
    (h12 : s1 ≠ s2) (h13 : s1 ≠ s3) (h23 : s2 ≠ s3)
    (hd1 : 3 ≤ (Z.filter (G.Adj s1)).card)
    (hd2 : 3 ≤ (Z.filter (G.Adj s2)).card)
    (hd3 : 3 ≤ (Z.filter (G.Adj s3)).card) :
    (Z.filter (G.Adj s1)).card = 3 ∧
    (Z.filter (G.Adj s2)).card = 3 ∧
    (Z.filter (G.Adj s3)).card = 3 ∧
    Z.filter (G.Adj s1) = Z.filter (G.Adj s2) ∧
    Z.filter (G.Adj s2) = Z.filter (G.Adj s3) := by
  -- Helper: any 3 distinct senders supplying a 3-pair linear forest in `Z` contradict `hnoG`!
  have hclose3 : ∀ (x1 x2 x3 : V), x1 ∉ Z → x2 ∉ Z → x3 ∉ Z → x1 ∉ U → x2 ∉ U → x3 ∉ U →
      x1 ≠ x2 → x1 ≠ x3 → x2 ≠ x3 →
      ∀ (p3 : Fin 3 → V × V), IsLinearForestPairs Z p3 →
      G.Adj x1 (p3 0).1 → G.Adj x1 (p3 0).2 →
      G.Adj x2 (p3 1).1 → G.Adj x2 (p3 1).2 →
      G.Adj x3 (p3 2).1 → G.Adj x3 (p3 2).2 → False := by
    intro x1 x2 x3 hx1Z hx2Z hx3Z hx1U hx2U hx3U hx12 hx13 hx23 p3 hlin3 e0a e0b e1a e1b e2a e2b
    let real3 : Fin 3 → Option V := fun r => match r.val with | 0 => some x1 | 1 => some x2 | _ => some x3
    apply hnoG
    refine sender_rule_close_c12 hU3 hdisj hfull (by decide) (by omega) hlin3 (pairSupp_card_le p3) real3
      (fun r h => by fin_cases r <;> simp [real3] at h)
      (fun r w h => by
        fin_cases r <;> simp [real3] at h <;> subst h
        · exact ⟨hx1Z, hx1U, e0a.symm, e0b.symm⟩
        · exact ⟨hx2Z, hx2U, e1a.symm, e1b.symm⟩
        · exact ⟨hx3Z, hx3U, e2a.symm, e2b.symm⟩)
      (fun r1 r2 w h1 h2 => by
        fin_cases r1 <;> fin_cases r2 <;> simp [real3] at h1 h2 ⊢
        · exact hx12 (h1.trans h2.symm)
        · exact hx13 (h1.trans h2.symm)
        · exact hx12 (h2.trans h1.symm)
        · exact hx23 (h1.trans h2.symm)
        · exact hx13 (h2.trans h1.symm)
        · exact hx23 (h2.trans h1.symm))
      (by
        have h3 : (univ.filter fun r : Fin 3 => (real3 r).isSome).card = 3 := by
          have hEq : univ.filter (fun r : Fin 3 => (real3 r).isSome) = univ := by ext r; fin_cases r <;> simp [real3]
          rw [hEq, card_univ, Fintype.card_fin]
        rw [h3])
  -- Helper A: if one of 3 senders has `≥ 4` neighbors (and the others `≥ 3`), contradiction!
  have hdeg4 : ∀ (x1 x2 x3 : V), x1 ∉ Z → x2 ∉ Z → x3 ∉ Z → x1 ∉ U → x2 ∉ U → x3 ∉ U →
      x1 ≠ x2 → x1 ≠ x3 → x2 ≠ x3 →
      3 ≤ (Z.filter (G.Adj x1)).card → 3 ≤ (Z.filter (G.Adj x2)).card → 4 ≤ (Z.filter (G.Adj x3)).card → False := by
    intro x1 x2 x3 hx1Z hx2Z hx3Z hx1U hx2U hx3U hx12 hx13 hx23 h1 h2 h3
    obtain ⟨a1, ha1, b1, hb1, hab1⟩ := exists_two_of_card_ge2 (by omega : 2 ≤ (Z.filter (G.Adj x1)).card)
    obtain ⟨c1, hc1, c2, hc2, c3, hc3, h12c, h13c, h23c⟩ := exists_three_of_card_ge3 h2
    obtain ⟨a2, ha2, b2, hb2, hab2, hne_p⟩ : ∃ a2 ∈ Z.filter (G.Adj x2), ∃ b2 ∈ Z.filter (G.Adj x2),
        a2 ≠ b2 ∧ ({a1, b1} : Finset V) ≠ {a2, b2} := by
      by_cases hE : ({a1, b1} : Finset V) = {c1, c2}
      · refine ⟨c1, hc1, c3, hc3, h13c, fun h => ?_⟩
        have hm : c3 ∈ ({c1, c2} : Finset V) := hE ▸ (h ▸ mem_insert_of_mem (mem_singleton_self c3))
        simp only [mem_insert, mem_singleton] at hm
        rcases hm with h' | h' <;> [exact h13c h'.symm; exact h23c h'.symm]
      · exact ⟨c1, hc1, c2, hc2, h12c, hE⟩
    let p2 : Fin 2 → V × V := fun r => if r.val = 0 then (a1, b1) else (a2, b2)
    have hlin2 : IsLinearForestPairs Z p2 :=
      isLinearForestPairs_two (mem_filter.mp ha1).1 (mem_filter.mp hb1).1 (mem_filter.mp ha2).1 (mem_filter.mp hb2).1 hab1 hab2 hne_p
    have hsupp2_ge3 : 3 ≤ (pairSupp p2).card := by
      have hs1 : ({a1, b1} : Finset V) ⊆ pairSupp p2 := fun z hz => mem_biUnion.mpr ⟨0, mem_univ _, hz⟩
      have hs2 : ({a2, b2} : Finset V) ⊆ pairSupp p2 := fun z hz => mem_biUnion.mpr ⟨1, mem_univ _, hz⟩
      by_contra hlt3
      have h2l := card_pair hab1; have h2r := card_pair hab2
      exact hne_p ((Finset.eq_of_subset_of_card_le hs1 (by omega)).trans (Finset.eq_of_subset_of_card_le hs2 (by omega)).symm)
    obtain ⟨a3, ha3, b3, hb3, _, hlin3, _⟩ :=
      linear_forest_extend_from hlin2 (subset_refl (Z.filter (G.Adj x3))) (filter_subset _ _) (by omega) (by omega)
    exact hclose3 x1 x2 x3 hx1Z hx2Z hx3Z hx1U hx2U hx3U hx12 hx13 hx23 _ hlin3
      (mem_filter.mp ha1).2 (mem_filter.mp hb1).2 (mem_filter.mp ha2).2 (mem_filter.mp hb2).2
      (mem_filter.mp ha3).2 (mem_filter.mp hb3).2
  -- Helper B: if all 3 have size 3 and two sets differ, contradiction!
  have hdiff3 : ∀ (x1 x2 x3 : V), x1 ∉ Z → x2 ∉ Z → x3 ∉ Z → x1 ∉ U → x2 ∉ U → x3 ∉ U →
      x1 ≠ x2 → x1 ≠ x3 → x2 ≠ x3 →
      (Z.filter (G.Adj x1)).card = 3 → (Z.filter (G.Adj x2)).card = 3 → (Z.filter (G.Adj x3)).card = 3 →
      Z.filter (G.Adj x1) ≠ Z.filter (G.Adj x2) → False := by
    intro x1 x2 x3 hx1Z hx2Z hx3Z hx1U hx2U hx3U hx12 hx13 hx23 h1 h2 h3 hne
    let N1 := Z.filter (G.Adj x1)
    let N2 := Z.filter (G.Adj x2)
    change N1.card = 3 at h1
    change N2.card = 3 at h2
    change N1 ≠ N2 at hne
    have h12_pos : 0 < (N1 \ N2).card := by
      by_contra h0
      have hsub : N1 ⊆ N2 := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega))
      exact hne (Finset.eq_of_subset_of_card_le hsub (by omega))
    have h21_pos : 0 < (N2 \ N1).card := by
      by_contra h0
      have hsub : N2 ⊆ N1 := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega))
      exact hne (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
    obtain ⟨a1, ha1d⟩ := Finset.card_pos.mp h12_pos
    obtain ⟨a2, ha2d⟩ := Finset.card_pos.mp h21_pos
    have ha1N1 := (mem_sdiff.mp ha1d).1; have ha1n2 := (mem_sdiff.mp ha1d).2
    have ha2N2 := (mem_sdiff.mp ha2d).1; have ha2n1 := (mem_sdiff.mp ha2d).2
    obtain ⟨b1, hb1e⟩ := Finset.card_pos.mp (by rw [card_erase_of_mem ha1N1]; omega : 0 < (N1.erase a1).card)
    have hb11 := (mem_erase.mp hb1e).1; have hb1N1 := (mem_erase.mp hb1e).2
    have hb2_pos : 0 < ((N2.erase a2).erase b1).card := by
      have := Finset.pred_card_le_card_erase (s := N2) (a := a2)
      have := Finset.pred_card_le_card_erase (s := N2.erase a2) (a := b1); omega
    obtain ⟨b2, hb2e⟩ := Finset.card_pos.mp hb2_pos
    have hb2_b1 := (mem_erase.mp hb2e).1
    have hb2_a2 := (mem_erase.mp (mem_erase.mp hb2e).2).1
    have hb2N2 := (mem_erase.mp (mem_erase.mp hb2e).2).2
    have ha1_a2 : a1 ≠ a2 := fun h => ha1n2 (h ▸ ha2N2)
    have ha1_b2 : a1 ≠ b2 := fun h => ha1n2 (h ▸ hb2N2)
    have hb1_a2 : b1 ≠ a2 := fun h => ha2n1 (h ▸ hb1N1)
    let p2 : Fin 2 → V × V := fun r => if r.val = 0 then (a1, b1) else (a2, b2)
    have hlin2 : IsLinearForestPairs Z p2 :=
      isLinearForestPairs_two (mem_filter.mp ha1N1).1 (mem_filter.mp hb1N1).1
        (mem_filter.mp ha2N2).1 (mem_filter.mp hb2N2).1 hb11.symm hb2_a2.symm
        (fun hE => by
          have hm : a1 ∈ ({a2, b2} : Finset V) := hE ▸ mem_insert_self a1 {b1}
          simp only [mem_insert, mem_singleton] at hm
          rcases hm with h | h <;> [exact ha1_a2 h; exact ha1_b2 h])
    have hsupp4 : (pairSupp p2).card = 4 := by
      have hEq : pairSupp p2 = {a1, b1, a2, b2} := by
        ext z; simp only [pairSupp, mem_biUnion, mem_univ, true_and, mem_insert, mem_singleton]
        constructor
        · rintro ⟨r, hr⟩; fin_cases r <;> simp only [p2] at hr <;> tauto
        · rintro (rfl | rfl | rfl | rfl)
          · exact ⟨0, by simp [p2]⟩
          · exact ⟨0, by simp [p2]⟩
          · exact ⟨1, by simp [p2]⟩
          · exact ⟨1, by simp [p2]⟩
      rw [hEq, card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton] <;>
        simp [hb11.symm, ha1_a2, ha1_b2, hb1_a2, hb2_b1.symm, hb2_a2.symm]
    obtain ⟨a3, ha3, b3, hb3, _, hlin3, _⟩ :=
      linear_forest_extend_from hlin2 (subset_refl (Z.filter (G.Adj x3))) (filter_subset _ _) (by omega) (by omega)
    exact hclose3 x1 x2 x3 hx1Z hx2Z hx3Z hx1U hx2U hx3U hx12 hx13 hx23 _ hlin3
      (mem_filter.mp ha1N1).2 (mem_filter.mp hb1N1).2 (mem_filter.mp ha2N2).2 (mem_filter.mp hb2N2).2
      (mem_filter.mp ha3).2 (mem_filter.mp hb3).2
  have hc1 : (Z.filter (G.Adj s1)).card = 3 := by
    by_contra h; exact hdeg4 s2 s3 s1 hs2Z hs3Z hs1Z hs2U hs3U hs1U h23 h12.symm h13.symm hd2 hd3 (by omega)
  have hc2 : (Z.filter (G.Adj s2)).card = 3 := by
    by_contra h; exact hdeg4 s1 s3 s2 hs1Z hs3Z hs2Z hs1U hs3U hs2U h13 h12 h23.symm hd1 hd3 (by omega)
  have hc3 : (Z.filter (G.Adj s3)).card = 3 := by
    by_contra h; exact hdeg4 s1 s2 s3 hs1Z hs2Z hs3Z hs1U hs2U hs3U h12 h13 h23 hd1 hd2 (by omega)
  have heq12 : Z.filter (G.Adj s1) = Z.filter (G.Adj s2) := by
    by_contra h; exact hdiff3 s1 s2 s3 hs1Z hs2Z hs3Z hs1U hs2U hs3U h12 h13 h23 hc1 hc2 hc3 h
  have heq23 : Z.filter (G.Adj s2) = Z.filter (G.Adj s3) := by
    by_contra h; exact hdiff3 s2 s3 s1 hs2Z hs3Z hs1Z hs2U hs3U hs1U h23 h12.symm h13.symm hc2 hc3 hc1 h
  exact ⟨hc1, hc2, hc3, heq12, heq23⟩

/-- **Two-Senders Bound at `m = 8` (Paper §11.4 §4.4):**
    On 8 rows `Z` complete in `G` to a triple `U` (`|U| = 3`), two distinct senders outside `Z ∪ U`
    with `≥ 3` and `≥ 4` `G`-neighbors in `Z` force `edgeCountIn G Z ≤ 8` (when `¬ C12 ⊑ G`). -/
private lemma edgeCount_le_8_of_two_senders [DecidableEq V] {G : SimpleGraph V}
    {Z U : Finset V} (hU3 : U.card = 3) (hdisj : Disjoint Z U)
    (hfull : ∀ x ∈ Z, ∀ u ∈ U, G.Adj x u) (hZ8 : Z.card = 8) (hnoG : ¬ (cycleGraph 12 ⊑ G))
    {su sw : V} (hsuZ : su ∉ Z) (hswZ : sw ∉ Z) (hsuU : su ∉ U) (hswU : sw ∉ U) (hsuw : su ≠ sw)
    (hdu : 3 ≤ (Z.filter (G.Adj su)).card) (hdw : 4 ≤ (Z.filter (G.Adj sw)).card) :
    edgeCountIn G Z ≤ 8 := by
  obtain ⟨U3, hU3sub, hU3c⟩ := exists_subset_card_eq hdu
  obtain ⟨W4, hW4sub, hW4c⟩ := exists_subset_card_eq hdw
  have hU3Z : U3 ⊆ Z := hU3sub.trans (filter_subset _ _)
  have hW4Z : W4 ⊆ Z := hW4sub.trans (filter_subset _ _)
  have hsu_adj : ∀ x ∈ U3, G.Adj su x := fun x hx => (mem_filter.mp (hU3sub hx)).2
  have hsw_adj : ∀ x ∈ W4, G.Adj sw x := fun x hx => (mem_filter.mp (hW4sub hx)).2
  -- Helper: any 4-pair linear forest with 2 links + 1 pair from `su` + 1 pair from `sw` (support `≤ 7`) contradicts `hnoG`!
  have hkill4 : ∀ (p4 : Fin 4 → V × V), IsLinearForestPairs Z p4 → (pairSupp p4).card ≤ 7 →
      G.Adj (p4 0).1 (p4 0).2 → G.Adj (p4 1).1 (p4 1).2 →
      G.Adj su (p4 2).1 → G.Adj su (p4 2).2 →
      G.Adj sw (p4 3).1 → G.Adj sw (p4 3).2 → False := by
    intro p4 hlin4 hsupp7 e0 e1 eu1 eu2 ew1 ew2
    let real4 : Fin 4 → Option V := fun r => match r.val with | 0 => none | 1 => none | 2 => some su | _ => some sw
    apply hnoG
    refine sender_rule_close_c12 hU3 hdisj hfull (by decide) (by omega) hlin4 hsupp7 real4
      (fun r h => by fin_cases r <;> simp [real4] at h ⊢; exact e0; exact e1)
      (fun r w h => by
        fin_cases r <;> simp [real4] at h <;> subst h
        · exact ⟨hsuZ, hsuU, eu1.symm, eu2.symm⟩
        · exact ⟨hswZ, hswU, ew1.symm, ew2.symm⟩)
      (fun r1 r2 w h1 h2 => by
        fin_cases r1 <;> fin_cases r2 <;> simp [real4] at h1 h2 ⊢
        · exact hsuw (h1.trans h2.symm)
        · exact hsuw (h2.trans h1.symm))
      (by
        have h2 : (univ.filter fun r : Fin 4 => (real4 r).isSome).card = 2 := by
          have hEq : univ.filter (fun r : Fin 4 => (real4 r).isSome) = {2, 3} := by ext r; fin_cases r <;> simp [real4]
          rw [hEq, card_pair (by decide)]
        rw [h2])
  -- Key claim: every 2-edge path `a - b - c` in `Z` lies inside `K := if U3 ⊆ W4 then W4 else U3`!
  let K : Finset V := if U3 ⊆ W4 then W4 else U3
  have hKsub : K ⊆ Z := by dsimp only [K]; split_ifs <;> assumption
  have hKc : K.card ≤ 4 := by dsimp only [K]; split_ifs <;> omega
  have hpath2_in_K : ∀ a b c : V, a ∈ Z → b ∈ Z → c ∈ Z → a ≠ b → b ≠ c → a ≠ c →
      G.Adj a b → G.Adj b c → a ∈ K ∧ b ∈ K ∧ c ∈ K := by
    intro a b c haZ hbZ hcZ hab hbc hac eab ebc
    let H : Finset V := {a, b, c}
    have hHc : H.card = 3 := by
      rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton] <;> simp [hab, hac, hbc]
    have hcase_eq1 : (U3 \ H).card = 1 → U3 ⊆ W4 ∧ H ⊆ W4 := by
      intro h1
      have hU_inter2 : (U3 ∩ H).card = 2 := by
        have := card_sdiff_add_card_inter U3 H; omega
      obtain ⟨u0, hu0_eq⟩ := card_eq_one.mp h1
      have hu0_sdiff : u0 ∈ U3 \ H := hu0_eq.symm ▸ mem_singleton_self u0
      have hu0U3 : u0 ∈ U3 := (mem_sdiff.mp hu0_sdiff).1
      have hu0nH : u0 ∉ H := (mem_sdiff.mp hu0_sdiff).2
      -- At least one of `a, c` lies in `U3` (since `|(U3 ∩ H)| = 2` and `|H \ {a, c}| = 1`)!
      have hend : a ∈ U3 ∨ c ∈ U3 := by
        by_contra hnot; push Not at hnot
        have hsub : U3 ∩ H ⊆ {b} := fun x hx => by
          have hxH := (mem_inter.mp hx).2; have hxU := (mem_inter.mp hx).1
          simp only [H, mem_insert, mem_singleton] at hxH ⊢
          rcases hxH with rfl | rfl | rfl
          · exact (hnot.1 hxU).elim
          · rfl
          · exact (hnot.2 hxU).elim
        have := (card_le_card hsub).trans (by simp : ({b} : Finset V).card ≤ 1); omega
      -- Orient path as `(p, b, q)` with `q ∈ U3`!
      obtain ⟨p, q, hpZ, hqZ, hpb, hbq, hpq, epb, ebq, hqU3, hH_eq⟩ :
          ∃ p q : V, p ∈ Z ∧ q ∈ Z ∧ p ≠ b ∧ b ≠ q ∧ p ≠ q ∧ G.Adj p b ∧ G.Adj b q ∧ q ∈ U3 ∧ H = {p, b, q} := by
        rcases hend with haU | hcU
        · exact ⟨c, a, hcZ, haZ, hbc.symm, hab.symm, hac.symm, ebc.symm, eab.symm, haU,
            by ext z; simp only [H, mem_insert, mem_singleton]; tauto⟩
        · exact ⟨a, c, haZ, hcZ, hab, hbc, hac, eab, ebc, hcU, rfl⟩
      have hu0_ne_p : u0 ≠ p := fun h => hu0nH (hH_eq ▸ h ▸ by simp)
      have hu0_ne_b : u0 ≠ b := fun h => hu0nH (hH_eq ▸ h ▸ by simp)
      have hu0_ne_q : u0 ≠ q := fun h => hu0nH (hH_eq ▸ h ▸ by simp)
      have hP4_c : ({p, b, q, u0} : Finset V).card = 4 := by
        rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton] <;>
          simp [hpb, hpq, hu0_ne_p.symm, hbq, hu0_ne_b.symm, hu0_ne_q.symm]
      have hW4_eq : W4 = {p, b, q, u0} := by
        by_contra hne
        have hpos : 0 < (W4 \ {p, b, q, u0}).card := by
          by_contra h0
          have hsub : W4 ⊆ {p, b, q, u0} := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega))
          exact hne (Finset.eq_of_subset_of_card_le hsub (by omega))
        obtain ⟨w1, hw1d⟩ := Finset.card_pos.mp hpos
        have hw1W : w1 ∈ W4 := (mem_sdiff.mp hw1d).1
        have hw1n4 : w1 ∉ ({p, b, q, u0} : Finset V) := (mem_sdiff.mp hw1d).2
        have hw1p : w1 ≠ p := fun h => hw1n4 (h ▸ by simp)
        have hw1b : w1 ≠ b := fun h => hw1n4 (h ▸ by simp)
        have hw1q : w1 ≠ q := fun h => hw1n4 (h ▸ by simp)
        have hw1u : w1 ≠ u0 := fun h => hw1n4 (h ▸ by simp)
        have hw2_pos : 0 < (((W4.erase b).erase q).erase w1).card := by
          have := Finset.pred_card_le_card_erase (s := W4) (a := b)
          have := Finset.pred_card_le_card_erase (s := W4.erase b) (a := q)
          have := Finset.pred_card_le_card_erase (s := (W4.erase b).erase q) (a := w1); omega
        obtain ⟨w2, hw2e⟩ := Finset.card_pos.mp hw2_pos
        have hw21 : w2 ≠ w1 := (mem_erase.mp hw2e).1
        have hw2q : w2 ≠ q := (mem_erase.mp (mem_erase.mp hw2e).2).1
        have hw2b : w2 ≠ b := (mem_erase.mp (mem_erase.mp (mem_erase.mp hw2e).2).2).1
        have hw2W : w2 ∈ W4 := (mem_erase.mp (mem_erase.mp (mem_erase.mp hw2e).2).2).2
        by_cases hw2p : w2 = p
        · -- Single block `[w1, p, b, q, u0]` -> reindex `(p, b), (b, q), (q, u0), (w1, p)`!
          obtain ⟨hlin_bp, _⟩ := isLinearForestPairs_of_blockPairs (M := Z) (j := 4) [[w1, p, b, q, u0]]
            (by simp [hw1p, hw1b, hw1q, hw1u, hpb, hpq, hu0_ne_p.symm, hbq, hu0_ne_b.symm, hu0_ne_q.symm])
            (by simp)
            (by intro z hz; simp at hz; rcases hz with rfl | rfl | rfl | rfl | rfl
                · exact hW4Z hw1W
                · exact hpZ
                · exact hbZ
                · exact hqZ
                · exact hU3Z hu0U3)
            (by simp [blockPairs])
          let fbp : Fin 4 → V × V := fun r => (List.flatMap blockPairs [[w1, p, b, q, u0]])[r.val]'(by simp [blockPairs])
          let ι : Fin 4 → Fin 4 := fun r => match r.val with | 0 => 1 | 1 => 2 | 2 => 3 | _ => 0
          have hι : Function.Injective ι := by intro i j h; fin_cases i <;> fin_cases j <;> simp [ι] at h ⊢
          have hlin4 : IsLinearForestPairs Z (fbp ∘ ι) := isLinearForestPairs_sub_fin hlin_bp ι hι
          have hsupp5 : (pairSupp (fbp ∘ ι)).card ≤ 7 := by
            have hsub : pairSupp (fbp ∘ ι) ⊆ {w1, p, b, q, u0} := by
              intro z hz; obtain ⟨r, _, hr⟩ := mem_biUnion.mp hz
              fin_cases r <;> (simp only [Function.comp_apply, fbp, ι, List.flatMap_cons, List.flatMap_nil, List.append_nil, blockPairs,
                mem_insert, mem_singleton] at hr; rcases hr with rfl | rfl <;> simp)
            exact (card_le_card hsub).trans (by
              have := card_insert_le w1 {p, b, q, u0}; omega)
          exact hkill4 (fbp ∘ ι) hlin4 hsupp5 epb ebq (hsu_adj q hqU3) (hsu_adj u0 hu0U3) (hsw_adj w1 hw1W) (hsw_adj p (hw2p ▸ hw2W))
        · by_cases hw2u : w2 = u0
          · -- Single block `[p, b, q, u0, w1]`!
            obtain ⟨hlin_bp, _⟩ := isLinearForestPairs_of_blockPairs (M := Z) (j := 4) [[p, b, q, u0, w1]]
              (by simp [hpb, hpq, hu0_ne_p.symm, hw1p.symm, hbq, hu0_ne_b.symm, hw1b.symm, hu0_ne_q.symm, hw1q.symm, hw1u.symm])
              (by simp)
              (by intro z hz; simp at hz; rcases hz with rfl | rfl | rfl | rfl | rfl
                  · exact hpZ
                  · exact hbZ
                  · exact hqZ
                  · exact hU3Z hu0U3
                  · exact hW4Z hw1W)
              (by simp [blockPairs])
            have hsupp5 : (pairSupp (fun r : Fin 4 => (List.flatMap blockPairs [[p, b, q, u0, w1]])[r.val]'(by simp [blockPairs]))).card ≤ 7 := by
              have hsub : pairSupp (fun r : Fin 4 => (List.flatMap blockPairs [[p, b, q, u0, w1]])[r.val]'(by simp [blockPairs])) ⊆ {w1, p, b, q, u0} := by
                intro z hz; obtain ⟨r, _, hr⟩ := mem_biUnion.mp hz
                fin_cases r <;> (simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, blockPairs,
                  mem_insert, mem_singleton] at hr; rcases hr with rfl | rfl <;> simp)
              exact (card_le_card hsub).trans (by have := card_insert_le w1 {p, b, q, u0}; omega)
            exact hkill4 _ hlin_bp hsupp5 epb ebq (hsu_adj q hqU3) (hsu_adj u0 hu0U3) (hsw_adj u0 (hw2u ▸ hw2W)) (hsw_adj w1 hw1W)
          · -- Two disjoint blocks `[[p, b, q, u0], [w1, w2]]`!
            obtain ⟨hlin_bp, _⟩ := isLinearForestPairs_of_blockPairs (M := Z) (j := 4) [[p, b, q, u0], [w1, w2]]
              (by simp [hpb, hpq, hu0_ne_p.symm, hw1p.symm, Ne.symm hw2p, hbq, hu0_ne_b.symm, hw1b.symm, hw2b.symm,
                hu0_ne_q.symm, hw1q.symm, hw2q.symm, hw1u.symm, Ne.symm hw2u, hw21.symm])
              (by intro bl hbl; simp at hbl; rcases hbl with rfl | rfl <;> simp)
              (by intro z hz; simp at hz; rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
                  · exact hpZ
                  · exact hbZ
                  · exact hqZ
                  · exact hU3Z hu0U3
                  · exact hW4Z hw1W
                  · exact hW4Z hw2W)
              (by simp [blockPairs])
            have hsupp6 : (pairSupp (fun r : Fin 4 => (List.flatMap blockPairs [[p, b, q, u0], [w1, w2]])[r.val]'(by simp [blockPairs]))).card ≤ 7 := by
              have hsub : pairSupp (fun r : Fin 4 => (List.flatMap blockPairs [[p, b, q, u0], [w1, w2]])[r.val]'(by simp [blockPairs])) ⊆ {w2, w1, p, b, q, u0} := by
                intro z hz; obtain ⟨r, _, hr⟩ := mem_biUnion.mp hz
                fin_cases r <;> (simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, blockPairs,
                  List.cons_append, List.nil_append, mem_insert, mem_singleton] at hr; rcases hr with rfl | rfl <;> simp)
              exact (card_le_card hsub).trans (by
                have := card_insert_le w2 {w1, p, b, q, u0}; have := card_insert_le w1 {p, b, q, u0}; omega)
            exact hkill4 _ hlin_bp hsupp6 epb ebq (hsu_adj q hqU3) (hsu_adj u0 hu0U3) (hsw_adj w1 hw1W) (hsw_adj w2 hw2W)
      have hH_sub_W : H ⊆ W4 := by rw [hW4_eq, hH_eq]; intro z hz; simp at hz ⊢; tauto
      have hU_sub_W : U3 ⊆ W4 := fun z hz => by
        by_cases hzH : z ∈ H
        · exact hH_sub_W hzH
        · have hzu0 : z = u0 := mem_singleton.mp (hu0_eq ▸ mem_sdiff.mpr ⟨hz, hzH⟩)
          rw [hW4_eq, hzu0]; simp
      exact ⟨hU_sub_W, hH_sub_W⟩
    by_cases hge2 : 2 ≤ (U3 \ H).card
    · exfalso
      obtain ⟨u1, hu1d, u2, hu2d, hu12⟩ := exists_two_of_card_ge2 hge2
      have hu1U : u1 ∈ U3 := (mem_sdiff.mp hu1d).1; have hu1nH := (mem_sdiff.mp hu1d).2
      have hu2U : u2 ∈ U3 := (mem_sdiff.mp hu2d).1; have hu2nH := (mem_sdiff.mp hu2d).2
      have hu1a : u1 ≠ a := fun h => hu1nH (h ▸ by simp [H])
      have hu1b : u1 ≠ b := fun h => hu1nH (h ▸ by simp [H])
      have hu1c : u1 ≠ c := fun h => hu1nH (h ▸ by simp [H])
      have hu2a : u2 ≠ a := fun h => hu2nH (h ▸ by simp [H])
      have hu2b : u2 ≠ b := fun h => hu2nH (h ▸ by simp [H])
      have hu2c : u2 ≠ c := fun h => hu2nH (h ▸ by simp [H])
      obtain ⟨hlin3, _⟩ := isLinearForestPairs_of_blockPairs (M := Z) (j := 3) [[a, b, c], [u1, u2]]
        (by simp [hab, hac, hu1a.symm, hu2a.symm, hbc, hu1b.symm, hu2b.symm, hu1c.symm, hu2c.symm, hu12])
        (by intro bl hbl; simp at hbl; rcases hbl with rfl | rfl <;> simp)
        (by intro z hz; simp at hz; rcases hz with rfl | rfl | rfl | rfl | rfl
            · exact haZ
            · exact hbZ
            · exact hcZ
            · exact hU3Z hu1U
            · exact hU3Z hu2U)
        (by simp [blockPairs])
      let p3 : Fin 3 → V × V := fun r => (List.flatMap blockPairs [[a, b, c], [u1, u2]])[r.val]'(by simp [blockPairs])
      change IsLinearForestPairs Z p3 at hlin3
      have hsupp3_5 : (pairSupp p3).card = 5 := by
        have hEq : pairSupp p3 = {a, b, c, u1, u2} := by
          ext z; simp only [pairSupp, mem_biUnion, mem_univ, true_and, mem_insert, mem_singleton]
          constructor
          · rintro ⟨r, hr⟩; fin_cases r <;> (simp only [p3, List.flatMap_cons, List.flatMap_nil, List.append_nil,
              blockPairs, List.cons_append, List.nil_append] at hr; rcases hr with rfl | rfl <;> simp)
          · rintro (rfl | rfl | rfl | rfl | rfl)
            · exact ⟨0, by simp [p3, blockPairs]⟩
            · exact ⟨0, by simp [p3, blockPairs]⟩
            · exact ⟨1, by simp [p3, blockPairs]⟩
            · exact ⟨2, by simp [p3, blockPairs]⟩
            · exact ⟨2, by simp [p3, blockPairs]⟩
        rw [hEq, card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton] <;>
          simp [hab, hac, hu1a.symm, hu2a.symm, hbc, hu1b.symm, hu2b.symm, hu1c.symm, hu2c.symm, hu12]
      obtain ⟨w1, hw1W, w2, hw2W, _, hlin4, hsupp4_eq⟩ :=
        linear_forest_extend_from hlin3 (subset_refl W4) hW4Z (by omega) (by omega)
      have hsupp4_le7 : (pairSupp (fun r : Fin 4 => if hr : r.val < 3 then p3 ⟨r.val, hr⟩ else (w1, w2))).card ≤ 7 := by
        rw [hsupp4_eq]
        have := card_insert_le w1 (insert w2 (pairSupp p3)); have := card_insert_le w2 (pairSupp p3); omega
      exact hkill4 _ hlin4 hsupp4_le7 eab ebc (hsu_adj u1 hu1U) (hsu_adj u2 hu2U) (hsw_adj w1 hw1W) (hsw_adj w2 hw2W)
    · by_cases h1 : (U3 \ H).card = 1
      · obtain ⟨hUW, hHW⟩ := hcase_eq1 h1
        have hK_eq : K = W4 := ite_eq_left hUW
        rw [hK_eq]
        exact ⟨hHW (by simp [H]), hHW (by simp [H]), hHW (by simp [H])⟩
      · have h0 : (U3 \ H).card = 0 := by omega
        have hU_sub_H : U3 ⊆ H := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp h0)
        have hH_eq_U : H = U3 := (Finset.eq_of_subset_of_card_le hU_sub_H (by omega)).symm
        have hH_sub_K : H ⊆ K := by
          dsimp only [K]; split_ifs with hUW
          · rw [hH_eq_U]; exact hUW
          · rw [hH_eq_U]
        exact ⟨hH_sub_K (by simp [H]), hH_sub_K (by simp [H]), hH_sub_K (by simp [H])⟩
  -- Deduce `degIn G Z x ≤ 3` for `x ∈ K` and `degIn G Z x ≤ 1` for `x ∈ Z \ K`, hence `2 * edgeCountIn G Z ≤ 16`!
  have hdeg_out : ∀ x ∈ Z \ K, degIn G Z x ≤ 1 := fun x hx => by
    have hxZ := (mem_sdiff.mp hx).1; have hxnK := (mem_sdiff.mp hx).2
    by_contra hgt1
    unfold degIn at hgt1
    obtain ⟨y1, hy1, y2, hy2, hy12⟩ := exists_two_of_card_ge2 (by omega : 2 ≤ (Z.filter (G.Adj x)).card)
    have h1 := mem_filter.mp hy1; have h2 := mem_filter.mp hy2
    exact hxnK (hpath2_in_K y1 x y2 h1.1 hxZ h2.1 h1.2.ne.symm h2.2.ne hy12 h1.2.symm h2.2).2.1
  have hdeg_in : ∀ x ∈ K, degIn G Z x ≤ 3 := fun x hxK => by
    have hxZ := hKsub hxK
    by_cases hout : ∃ y ∈ Z \ K, G.Adj x y
    · obtain ⟨y, hy, hxy⟩ := hout
      have hyZ := (mem_sdiff.mp hy).1; have hynK := (mem_sdiff.mp hy).2
      have hsub1 : Z.filter (G.Adj x) ⊆ {y} := fun z hz => by
        rw [mem_singleton]; by_contra hzy
        have h1 := mem_filter.mp hz
        exact hynK (hpath2_in_K y x z hyZ hxZ h1.1 hxy.ne.symm h1.2.ne (Ne.symm hzy) hxy.symm h1.2).1
      exact ((card_le_card hsub1).trans (card_singleton y).le).trans (by decide)
    · push Not at hout
      have hsubK : Z.filter (G.Adj x) ⊆ K.erase x := fun z hz => by
        have h1 := mem_filter.mp hz
        have hzK : z ∈ K := by by_contra hznK; exact hout z (mem_sdiff.mpr ⟨h1.1, hznK⟩) h1.2
        exact mem_erase.mpr ⟨h1.2.ne.symm, hzK⟩
      exact (card_le_card hsubK).trans (by rw [card_erase_of_mem hxK]; omega)
  have hsum : 2 * edgeCountIn G Z = ∑ x ∈ K, degIn G Z x + ∑ x ∈ Z \ K, degIn G Z x := by
    rw [two_mul_edgeCountIn_eq_sum_degIn, ← sum_union Finset.disjoint_sdiff, union_sdiff_of_subset hKsub]
  have h1 : ∑ x ∈ K, degIn G Z x ≤ 3 * K.card :=
    (sum_le_sum hdeg_in).trans (by rw [sum_const, smul_eq_mul, mul_comm])
  have h2 : ∑ x ∈ Z \ K, degIn G Z x ≤ 8 - K.card :=
    (sum_le_sum hdeg_out).trans (by rw [sum_const, smul_eq_mul, mul_one, card_sdiff_of_subset hKsub, hZ8])
  omega

/-- **Large Dominant Class `m ∈ {9, 10}` (Paper §11.4 §4.4):**
    When `Z ⊆ C` has size `9` or `10` and is complete to disjoint red/blue label triples `UR, UB ⊆ Labs`,
    avoidance fails. -/
private theorem aug_le9_m9_10 [DecidableEq V] {R B : SimpleGraph V} (hRB : Disjoint R B)
    {Labs Rows C Z UR UB : Finset V}
    (hLabs : Labs.card = 8) (hdisj : Disjoint Labs Rows)
    (hCRows : C ⊆ Rows) (hcross : ∀ a ∈ Labs, ∀ r ∈ Rows, R.Adj a r ∨ B.Adj a r)
    (hHoles : (holePairs R B C).card ≤ 4)
    (hZC : Z ⊆ C) (hZ9 : 9 ≤ Z.card) (hZ10 : Z.card ≤ 10)
    (hURL : UR ⊆ Labs) (hUBL : UB ⊆ Labs) (hUR3 : UR.card = 3) (hUB3 : UB.card = 3) (hdisjU : Disjoint UR UB)
    (hfullR : ∀ x ∈ Z, ∀ u ∈ UR, R.Adj x u) (hfullB : ∀ x ∈ Z, ∀ u ∈ UB, B.Adj x u)
    (hnoR : ¬ (cycleGraph 12 ⊑ R)) (hnoB : ¬ (cycleGraph 12 ⊑ B)) :
    False := by
  have hSpare_pos : 0 < (Labs \ (UR ∪ UB)).card := by
    rw [card_sdiff_of_subset (union_subset hURL hUBL), card_union_of_disjoint hdisjU, hLabs, hUR3, hUB3]; omega
  obtain ⟨s0, hs0_sdiff⟩ := Finset.card_pos.mp hSpare_pos
  have hs0L : s0 ∈ Labs := (mem_sdiff.mp hs0_sdiff).1
  have hs0nU : s0 ∉ UR ∪ UB := (mem_sdiff.mp hs0_sdiff).2
  have hs0nUR : s0 ∉ UR := fun h => hs0nU (mem_union_left _ h)
  have hs0nUB : s0 ∉ UB := fun h => hs0nU (mem_union_right _ h)
  have hZR : Z ⊆ Rows := hZC.trans hCRows
  -- Symmetric helper once `s0` has `≥ 5` `G`-neighbors in `Z`!
  have hkill : ∀ (G G' : SimpleGraph V) (UG UG' : Finset V), Disjoint G G' →
      (holePairs G G' C).card ≤ 4 →
      UG ⊆ Labs → UG' ⊆ Labs → UG.card = 3 → UG'.card = 3 → s0 ∉ UG →
      (∀ x ∈ Z, ∀ u ∈ UG, G.Adj x u) → (∀ x ∈ Z, ∀ u ∈ UG', G'.Adj x u) →
      ¬ (cycleGraph 12 ⊑ G) → ¬ (cycleGraph 12 ⊑ G') →
      5 ≤ (Z.filter (G.Adj s0)).card → False := by
    intro G G' UG UG' hGG' hH' hUGL hUG'L hUG3 hUG'3 hs0nUG hfG hfG' hnoG hnoG' hd5
    let N := Z.filter (G.Adj s0)
    change 5 ≤ N.card at hd5
    -- Step 1: No 4-edge non-path linear forest in `G` on `Z` (extend via `s0` -> `sender_rule_close_c12` at `j = 5`)!
    have hno6 : ¬ ∃ pair : Fin 4 → V × V, IsLinearForestPairs Z pair ∧ 6 ≤ (pairSupp pair).card ∧
        ∀ r : Fin 4, G.Adj (pair r).1 (pair r).2 := by
      rintro ⟨pair, hlin, hv6, hadj⟩
      set Supp := pairSupp pair with hSupp_def
      have hv_le8 : Supp.card ≤ 8 := pairSupp_card_le pair
      have hNS_ge : Supp.card - 5 ≤ (N ∩ Supp).card := by
        have hcu := card_union_add_card_inter N Supp
        have hun : (N ∪ Supp).card ≤ Z.card := card_le_card (union_subset (filter_subset _ _) hlin.1)
        omega
      have hclose5 : ∀ (u v : V), u ∈ N → v ∈ N →
          let p5 : Fin 5 → V × V := fun r => if hr : r.val < 4 then pair ⟨r.val, hr⟩ else (u, v)
          IsLinearForestPairs Z p5 → (pairSupp p5).card ≤ 8 → False := by
        intro u v huN hvN p5 hlin5 hsupp5
        let real5 : Fin 5 → Option V := fun r => if r.val < 4 then none else some s0
        apply hnoG
        refine sender_rule_close_c12 hUG3 (hdisj.symm.mono hZR hUGL) hfG (by decide) (by omega) hlin5 hsupp5 real5
          (fun r h => by
            fin_cases r <;> simp [real5, p5] at h ⊢
            · exact hadj 0
            · exact hadj 1
            · exact hadj 2
            · exact hadj 3)
          (fun r w h => by
            fin_cases r <;> simp [real5] at h
            subst h; dsimp only [p5]
            exact ⟨fun hm => Finset.disjoint_left.mp hdisj hs0L (hZR hm), hs0nUG,
              (mem_filter.mp huN).2.symm, (mem_filter.mp hvN).2.symm⟩)
          (fun r1 r2 w h1 h2 => by fin_cases r1 <;> fin_cases r2 <;> simp [real5] at h1 h2 ⊢)
          (by
            have h1 : (univ.filter fun r : Fin 5 => (real5 r).isSome).card = 1 := by
              have hEq : univ.filter (fun r : Fin 5 => (real5 r).isSome) = {4} := by ext r; fin_cases r <;> simp [real5]
              rw [hEq, card_singleton]
            rw [h1])
      rcases (by omega : Supp.card = 6 ∨ Supp.card = 7 ∨ Supp.card = 8) with hv | hv | hv
      · obtain ⟨u, huN, v, hvN, _, hlin5, hsupp5⟩ :=
          linear_forest_extend_from hlin (subset_refl N) (filter_subset _ _) (by rw [← hSupp_def]; omega) (by rw [← hSupp_def]; omega)
        exact hclose5 u v huN hvN hlin5 (by rw [hsupp5, ← hSupp_def]; have := card_insert_le u (insert v Supp); have := card_insert_le v Supp; omega)
      · obtain ⟨u, huNS, v, hvN, _, hlin5, hsupp5⟩ :=
          linear_forest_extend_from (A := N ∩ Supp) (N := N) hlin inter_subset_left (filter_subset _ _)
            (by rw [← hSupp_def]; omega) (by rw [← hSupp_def]; omega)
        exact hclose5 u v (mem_inter.mp huNS).1 hvN hlin5 (by
          rw [hsupp5, ← hSupp_def, insert_eq_of_mem (mem_insert_of_mem (mem_inter.mp huNS).2)]
          have := card_insert_le v Supp; omega)
      · obtain ⟨u, huNS, v, hvNS, _, hlin5, hsupp5⟩ :=
          linear_forest_extend_from hlin (subset_refl (N ∩ Supp)) (inter_subset_left.trans (filter_subset _ _))
            (by rw [← hSupp_def]; omega) (by rw [← hSupp_def]; omega)
        exact hclose5 u v (mem_inter.mp huNS).1 (mem_inter.mp hvNS).1 hlin5 (by
          rw [hsupp5, ← hSupp_def, insert_eq_of_mem (mem_inter.mp hvNS).2, insert_eq_of_mem (mem_inter.mp huNS).2]; omega)
    -- Step 2: Bound `edgeCountIn G Z`: `≤ 10` at `m = 9`, `≤ 12` at `m = 10`!
    have hG_bound : (Z.card = 9 → edgeCountIn G Z ≤ 10) ∧ (Z.card = 10 → edgeCountIn G Z ≤ 12) := by
      by_cases hp4 : ∃ x0 x1 x2 x3 x4 : V, x0 ∈ Z ∧ x1 ∈ Z ∧ x2 ∈ Z ∧ x3 ∈ Z ∧ x4 ∈ Z ∧
          ([x0, x1, x2, x3, x4] : List V).Nodup ∧ G.Adj x0 x1 ∧ G.Adj x1 x2 ∧ G.Adj x2 x3 ∧ G.Adj x3 x4
      · obtain ⟨x0, x1, x2, x3, x4, h0, h1, h2, h3, h4, hnd, e01, e12, e23, e34⟩ := hp4
        have hle10 := edgeCount_le_10_of_path4_no_nonpath h0 h1 h2 h3 h4 hnd e01 e12 e23 e34 hno6
        exact ⟨fun _ => hle10, fun _ => by omega⟩
      · -- No 4-edge path and no support `≥ 6` 4-edge linear forest -> NO 4-edge linear forest at all on any `S8 ⊆ Z`!
        have hno_lin4 : ∀ S8 ⊆ Z, S8.card = 8 → edgeCountIn G S8 ≤ 8 := fun S8 hS8Z hS8c => by
          refine edgeCount_le_8_of_no_4linforest hS8c fun ⟨pair, hlin, hadj⟩ => ?_
          have hlinZ : IsLinearForestPairs Z pair := hlin.mono (hlin.1.trans hS8Z)
          obtain ⟨bs, hnd, _, hfinset, hflat_len, hbs_len, _, hmap, huniq⟩ := isLinearForestPairs_to_blocks hlinZ
          have hlen_pos : 1 ≤ bs.length := by
            by_contra h0; obtain ⟨b, hb, _⟩ := hmap 0
            have hnil : bs = [] := List.eq_nil_of_length_eq_zero (by omega); rw [hnil] at hb; simp at hb
          by_cases hge6 : 6 ≤ (pairSupp pair).card
          · exact hno6 ⟨pair, hlinZ, hge6, hadj⟩
          · have hbs1 : bs.length = 1 := by omega
            obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp hbs1
            have hbl5 : b.length = 5 := by simp at hflat_len hbs_len; omega
            rcases b with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | _⟩⟩⟩⟩⟩ <;> simp at hbl5
            have hnd5 : ([x0, x1, x2, x3, x4] : List V).Nodup := by simpa using hnd
            have hmem5 : ∀ x ∈ ([x0, x1, x2, x3, x4] : List V), x ∈ Z := fun x hx =>
              hlinZ.1 (hfinset ▸ List.mem_toFinset.mpr (by simpa using hx))
            have hbp_adj : ∀ p ∈ blockPairs [x0, x1, x2, x3, x4], G.Adj p.1 p.2 := by
              intro p hp
              have hcard_bp : (blockPairs [x0, x1, x2, x3, x4]).length = 4 := by simp [blockPairs]
              let bp := blockPairs [x0, x1, x2, x3, x4]
              let Sbp : Finset (Sym2 V) := bp.toFinset.image (fun q => s(q.1, q.2))
              have hSbp_le4 : Sbp.card ≤ 4 :=
                card_image_le.trans ((List.toFinset_card_le bp).trans (by rw [hcard_bp]))
              have hS_im : (univ.image fun r : Fin 4 => s((pair r).1, (pair r).2)) ⊆ Sbp := by
                intro e he; obtain ⟨r, _, rfl⟩ := mem_image.mp he
                obtain ⟨b', hb', hor⟩ := hmap r
                have hb'eq : b' = [x0, x1, x2, x3, x4] := by simpa using hb'
                subst hb'eq
                rcases hor with h | h
                · exact mem_image.mpr ⟨pair r, List.mem_toFinset.mpr h, rfl⟩
                · exact mem_image.mpr ⟨((pair r).2, (pair r).1), List.mem_toFinset.mpr h, Sym2.eq_swap⟩
              have hS_inj : Function.Injective (fun r : Fin 4 => s((pair r).1, (pair r).2)) := by
                intro r1 r2 hE
                have hpair_eq : ({(pair r1).1, (pair r1).2} : Finset V) = {(pair r2).1, (pair r2).2} := by
                  ext z; simp only [mem_insert, mem_singleton]
                  have := congrArg (fun e : Sym2 V => z ∈ e) hE; simpa [Sym2.mem_iff] using this
                exact huniq r1 r2 hpair_eq
              have hEq_im : univ.image (fun r : Fin 4 => s((pair r).1, (pair r).2)) = Sbp :=
                Finset.eq_of_subset_of_card_le hS_im (by rw [card_image_of_injective _ hS_inj, card_univ, Fintype.card_fin]; omega)
              have hp_in : s(p.1, p.2) ∈ univ.image (fun r : Fin 4 => s((pair r).1, (pair r).2)) :=
                hEq_im.symm ▸ mem_image.mpr ⟨p, List.mem_toFinset.mpr hp, rfl⟩
              obtain ⟨r, _, hrE⟩ := mem_image.mp hp_in
              rw [Sym2.eq_iff] at hrE
              rcases hrE with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · rw [← h1, ← h2]; exact hadj r
              · rw [← h1, ← h2]; exact (hadj r).symm
            exact hp4 ⟨x0, x1, x2, x3, x4, hmem5 x0 (by simp), hmem5 x1 (by simp), hmem5 x2 (by simp),
              hmem5 x3 (by simp), hmem5 x4 (by simp), hnd5,
              hbp_adj (x0, x1) (by simp [blockPairs]), hbp_adj (x1, x2) (by simp [blockPairs]),
              hbp_adj (x2, x3) (by simp [blockPairs]), hbp_adj (x3, x4) (by simp [blockPairs])⟩
        have hle9 : ∀ S9 ⊆ Z, S9.card = 9 → edgeCountIn G S9 ≤ 10 := fun S9 hS9Z hS9c => by
          have hsum := sum_edgeCountIn_erase G S9 (by omega)
          have hle : ∑ x ∈ S9, edgeCountIn G (S9.erase x) ≤ 9 * 8 :=
            (sum_le_sum fun x hx => hno_lin4 (S9.erase x) ((erase_subset _ _).trans hS9Z)
              (by rw [card_erase_of_mem hx, hS9c])).trans (by rw [sum_const, smul_eq_mul, hS9c])
          rw [hS9c] at hsum; omega
        constructor
        · intro h9; exact hle9 Z (subset_refl Z) h9
        · intro h10
          have hsum := sum_edgeCountIn_erase G Z (by omega)
          have hle : ∑ x ∈ Z, edgeCountIn G (Z.erase x) ≤ 10 * 10 :=
            (sum_le_sum fun x hx => hle9 (Z.erase x) (erase_subset _ _) (by rw [card_erase_of_mem hx, h10])).trans
              (by rw [sum_const, smul_eq_mul, h10])
          rw [h10] at hsum; omega
    -- Step 3: Opposite colour `G'` has `5 * Z.card < 2 * edgeCountIn G' Z` -> 6-edge path -> `sender_rule_close_c12` (`j = 6`)!
    have hGG'_ge := edgeCount_RB_ge hGG' hZC hH'
    have hG'_gt : 5 * Z.card < 2 * edgeCountIn G' Z := by
      rcases (by omega : Z.card = 9 ∨ Z.card = 10) with h9 | h10
      · have := hG_bound.1 h9; rw [h9] at hGG'_ge ⊢; omega
      · have := hG_bound.2 h10; rw [h10] at hGG'_ge ⊢; omega
    obtain ⟨_, _, _, _, _, f, hfinj, hfmem, _, _, hfadj⟩ := exists_path6_of_edges_gt hG'_gt
    let L7 : List V := List.ofFn f
    have hL7_nd : L7.Nodup := by
      rw [List.nodup_iff_injective_getElem]
      intro ⟨i1, h1⟩ ⟨i2, h2⟩ hEq
      simp only [L7, List.getElem_ofFn] at hEq
      have := congrArg Fin.val (hfinj hEq); dsimp only at this; exact Fin.ext this
    have hbp6_len : (List.flatMap blockPairs [L7]).length = 6 := by
      simp [L7, blockPairs, List.ofFn_succ]
    obtain ⟨hlin6, _⟩ := isLinearForestPairs_of_blockPairs (M := Z) (j := 6) [L7]
      (by simpa using hL7_nd) (by intro b hb; simp at hb; subst hb; simp [L7])
      (by intro z hz; simp only [List.flatten_cons, List.flatten_nil, List.append_nil, L7, List.mem_ofFn] at hz
          obtain ⟨i, rfl⟩ := hz; exact hfmem i) hbp6_len
    have hsupp6_le7 : (pairSupp (fun r : Fin 6 => (List.flatMap blockPairs [L7])[r.val]'(by omega))).card ≤ 9 := by
      have hsub7 : pairSupp (fun r : Fin 6 => (List.flatMap blockPairs [L7])[r.val]'(by omega)) ⊆ univ.image f := by
        intro z hz; obtain ⟨r, _, hr⟩ := mem_biUnion.mp hz
        have hp_mem : (List.flatMap blockPairs [L7])[r.val]'(by omega) ∈ blockPairs L7 := by
          have hm := List.getElem_mem (by omega : r.val < (List.flatMap blockPairs [L7]).length)
          simpa only [List.flatMap_cons, List.flatMap_nil, List.append_nil] using hm
        obtain ⟨k, hk, h1, h2⟩ := (mem_blockPairs_iff L7 _).mp hp_mem
        simp only [mem_insert, mem_singleton] at hr
        rcases hr with rfl | rfl
        · rw [← h1]; simp only [L7, List.getElem_ofFn]; exact mem_image_of_mem f (mem_univ _)
        · rw [← h2]; simp only [L7, List.getElem_ofFn]; exact mem_image_of_mem f (mem_univ _)
      exact ((card_le_card hsub7).trans card_image_le).trans (by rw [card_univ, Fintype.card_fin]; decide)
    apply hnoG'
    refine sender_rule_close_c12 hUG'3 (hdisj.symm.mono hZR hUG'L) hfG' (by decide) (by omega) hlin6 hsupp6_le7
      (fun _ => none)
      (fun r _ => by
        have hp_mem : (List.flatMap blockPairs [L7])[r.val]'(by omega) ∈ blockPairs L7 := by
          have hm := List.getElem_mem (by omega : r.val < (List.flatMap blockPairs [L7]).length)
          simpa only [List.flatMap_cons, List.flatMap_nil, List.append_nil] using hm
        obtain ⟨k, hk, h1, h2⟩ := (mem_blockPairs_iff L7 _).mp hp_mem
        rw [← h1, ← h2]
        have hk7 : k + 1 < 7 := by simpa [L7] using hk
        simp only [L7, List.getElem_ofFn]
        exact hfadj ⟨k, by omega⟩)
      (fun _ _ h => by simp at h) (fun _ _ _ h => by simp at h)
      (by simp)
  -- Dispatch on majority colour of `s0` on `Z` (`|Z| ≥ 9` -> `≥ 5` in `R` or `B`)!
  have hsum_s0 : (Z.filter (R.Adj s0)).card + (Z.filter (B.Adj s0)).card = Z.card := by
    have hEq : Z.filter (B.Adj s0) = Z.filter fun x => ¬ R.Adj s0 x := by
      ext x; simp only [mem_filter]
      exact ⟨fun ⟨hx, hB⟩ => ⟨hx, fun hR => SimpleGraph.disjoint_left.mp hRB s0 x hR hB⟩,
        fun ⟨hx, hnR⟩ => ⟨hx, (hcross s0 hs0L x (hZR hx)).resolve_left hnR⟩⟩
    rw [hEq]; exact card_filter_add_neg Z (R.Adj s0)
  by_cases hR5 : 5 ≤ (Z.filter (R.Adj s0)).card
  · exact hkill R B UR UB hRB hHoles hURL hUBL hUR3 hUB3 hs0nUR hfullR hfullB hnoR hnoB hR5
  · have hHoles' : (holePairs B R C).card ≤ 4 := by
      have hEq : holePairs B R C = holePairs R B C := by ext p; simp only [holePairs, mem_filter]; tauto
      rw [hEq]; exact hHoles
    exact hkill B R UB UR hRB.symm hHoles' hUBL hURL hUB3 hUR3 hs0nUB hfullB hfullR hnoB hnoR (by omega)

/-- **Dominant Retained Class `6 ≤ m ≤ 10` (Paper §11.4 §§4.3-4.4):**
    When `Z ⊆ C` has `6 ≤ |Z| ≤ 10`, is complete to disjoint red/blue label triples `UR, UB ⊆ Labs`,
    and (when `|Z| = 6`) admits two opposite-class rows in `C \ Z` joined by a 4-edge red path
    outside `Z ∪ UR`, avoidance fails. -/
private theorem aug_le9_dominant [DecidableEq V] {R B : SimpleGraph V} (hRB : Disjoint R B)
    {Labs Rows C Z UR UB : Finset V}
    (hLabs : Labs.card = 8) (hdisj : Disjoint Labs Rows)
    (hCRows : C ⊆ Rows) (hC : C.card = 10)
    (hcross : ∀ a ∈ Labs, ∀ r ∈ Rows, R.Adj a r ∨ B.Adj a r)
    (hHoles : (holePairs R B C).card ≤ 4)
    (hZC : Z ⊆ C) (hZ6 : 6 ≤ Z.card)
    (hURL : UR ⊆ Labs) (hUBL : UB ⊆ Labs) (hUR3 : UR.card = 3) (hUB3 : UB.card = 3) (hdisjU : Disjoint UR UB)
    (hfullR : ∀ x ∈ Z, ∀ u ∈ UR, R.Adj x u) (hfullB : ∀ x ∈ Z, ∀ u ∈ UB, B.Adj x u)
    (hOpp6 : Z.card = 6 → ∃ o1 ∈ C \ Z, ∃ o2 ∈ C \ Z, o1 ≠ o2 ∧
      ∃ p1 ∈ Labs \ UR, ∃ p2 ∈ Labs \ UR, p1 ≠ p2 ∧
      ∃ f ∈ Rows \ Z, f ≠ o1 ∧ f ≠ o2 ∧ R.Adj o1 p1 ∧ R.Adj f p1 ∧ R.Adj f p2 ∧ R.Adj o2 p2)
    (hnoR : ¬ (cycleGraph 12 ⊑ R)) (hnoB : ¬ (cycleGraph 12 ⊑ B)) :
    False := by
  have hZ_le10 : Z.card ≤ 10 := hC ▸ card_le_card hZC
  by_cases hZ9 : 9 ≤ Z.card
  · exact aug_le9_m9_10 hRB hLabs hdisj hCRows hcross hHoles hZC hZ9 hZ_le10
      hURL hUBL hUR3 hUB3 hdisjU hfullR hfullB hnoR hnoB
  · -- Now `Z.card ∈ {6, 7, 8}`: set up senders `Senders := (Labs \ (UR ∪ UB)) ∪ (C \ Z)`!
    have hZR : Z ⊆ Rows := hZC.trans hCRows
    let Spare := Labs \ (UR ∪ UB)
    let Ext := C \ Z
    let Senders := Spare ∪ Ext
    have hSpare_c : Spare.card = 2 := by
      rw [card_sdiff_of_subset (union_subset hURL hUBL), card_union_of_disjoint hdisjU, hLabs, hUR3, hUB3]
    have hExt_c : Ext.card = 10 - Z.card := by rw [card_sdiff_of_subset hZC, hC]
    have hdisj_SE : Disjoint Spare Ext := hdisj.mono sdiff_subset (sdiff_subset.trans hCRows)
    have hSend_c : Senders.card = 12 - Z.card := by rw [card_union_of_disjoint hdisj_SE, hSpare_c, hExt_c]; omega
    have hSend_notZ : ∀ s ∈ Senders, s ∉ Z := fun s hs => by
      rcases mem_union.mp hs with h | h
      · exact fun hm => Finset.disjoint_left.mp hdisj (mem_sdiff.mp h).1 (hZR hm)
      · exact (mem_sdiff.mp h).2
    have hSend_notUR : ∀ s ∈ Senders, s ∉ UR := fun s hs => by
      rcases mem_union.mp hs with h | h
      · exact fun hm => (mem_sdiff.mp h).2 (mem_union_left _ hm)
      · exact fun hm => Finset.disjoint_left.mp hdisj (hURL hm) (hCRows (mem_sdiff.mp h).1)
    have hSend_notUB : ∀ s ∈ Senders, s ∉ UB := fun s hs => by
      rcases mem_union.mp hs with h | h
      · exact fun hm => (mem_sdiff.mp h).2 (mem_union_right _ hm)
      · exact fun hm => Finset.disjoint_left.mp hdisj (hUBL hm) (hCRows (mem_sdiff.mp h).1)
    let hdeg (s : V) : ℕ := (Z.filter fun x => ¬ R.Adj s x ∧ ¬ B.Adj s x).card
    have hsum_hdeg : ∑ s ∈ Senders, hdeg s ≤ 2 := by
      rw [sum_union hdisj_SE]
      have h0 : ∑ s ∈ Spare, hdeg s = 0 := sum_eq_zero fun s hs => by
        rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro x hx
        rcases hcross s (mem_sdiff.mp hs).1 x (hZR (mem_filter.mp hx).1) with hR | hB
        · exact (mem_filter.mp hx).2.1 hR
        · exact (mem_filter.mp hx).2.2 hB
      have h2 : ∑ s ∈ Ext, hdeg s ≤ 2 :=
        sum_crossHoles_le_two sdiff_subset hZC Finset.disjoint_sdiff.symm hHoles
      omega
    have hdeg_sum : ∀ s ∈ Senders,
        (Z.filter (R.Adj s)).card + (Z.filter (B.Adj s)).card + hdeg s = Z.card := fun s _ => by
      have hd : Disjoint (Z.filter (R.Adj s)) (Z.filter (B.Adj s)) :=
        Finset.disjoint_left.mpr fun x h1 h2 => SimpleGraph.disjoint_left.mp hRB s x (mem_filter.mp h1).2 (mem_filter.mp h2).2
      have hEq : Z.filter (R.Adj s) ∪ Z.filter (B.Adj s) = Z.filter fun x => R.Adj s x ∨ B.Adj s x := by
        ext x; simp only [mem_union, mem_filter]; tauto
      have hEq2 : Z.filter (fun x => ¬ (R.Adj s x ∨ B.Adj s x)) = Z.filter fun x => ¬ R.Adj s x ∧ ¬ B.Adj s x := by
        ext x; simp only [mem_filter, not_or]
      have htot := card_filter_add_neg Z (fun x => R.Adj s x ∨ B.Adj s x)
      rw [← hEq, card_union_of_disjoint hd, hEq2] at htot; exact htot
    -- Helper: forbidden triple of senders in `G ∈ {R, B}` (`≥ 3` each, one `≥ 4`)!
    have hno_triple_R : ∀ s1 ∈ Senders, ∀ s2 ∈ Senders, ∀ s3 ∈ Senders, s1 ≠ s2 → s1 ≠ s3 → s2 ≠ s3 →
        3 ≤ (Z.filter (R.Adj s1)).card → 3 ≤ (Z.filter (R.Adj s2)).card → 4 ≤ (Z.filter (R.Adj s3)).card → False := by
      intro s1 hs1 s2 hs2 s3 hs3 h12 h13 h23 d1 d2 d3
      have h3 := three_senders_same_triple hUR3 (hdisj.symm.mono hZR hURL) hfullR hZ6 hnoR
        (hSend_notZ s1 hs1) (hSend_notZ s2 hs2) (hSend_notZ s3 hs3)
        (hSend_notUR s1 hs1) (hSend_notUR s2 hs2) (hSend_notUR s3 hs3) h12 h13 h23 d1 d2 (by omega)
      omega
    have hno_triple_B : ∀ s1 ∈ Senders, ∀ s2 ∈ Senders, ∀ s3 ∈ Senders, s1 ≠ s2 → s1 ≠ s3 → s2 ≠ s3 →
        3 ≤ (Z.filter (B.Adj s1)).card → 3 ≤ (Z.filter (B.Adj s2)).card → 4 ≤ (Z.filter (B.Adj s3)).card → False := by
      intro s1 hs1 s2 hs2 s3 hs3 h12 h13 h23 d1 d2 d3
      have h3 := three_senders_same_triple hUB3 (hdisj.symm.mono hZR hUBL) hfullB hZ6 hnoB
        (hSend_notZ s1 hs1) (hSend_notZ s2 hs2) (hSend_notZ s3 hs3)
        (hSend_notUB s1 hs1) (hSend_notUB s2 hs2) (hSend_notUB s3 hs3) h12 h13 h23 d1 d2 (by omega)
      omega
    -- Now split on `Z.card = 6`, `Z.card = 7`, `Z.card = 8`!
    rcases (by omega : Z.card = 6 ∨ Z.card = 7 ∨ Z.card = 8) with h6 | h7 | h8
    · -- **`m = 6`**: first prove every sender has `≤ 3` neighbors in each colour!
      have hle3 : ∀ (G G' : SimpleGraph V),
          (∀ s ∈ Senders, (Z.filter (G.Adj s)).card + (Z.filter (G'.Adj s)).card + hdeg s = 6) →
          (∀ s1 ∈ Senders, ∀ s2 ∈ Senders, ∀ s3 ∈ Senders, s1 ≠ s2 → s1 ≠ s3 → s2 ≠ s3 →
            3 ≤ (Z.filter (G.Adj s1)).card → 3 ≤ (Z.filter (G.Adj s2)).card → 4 ≤ (Z.filter (G.Adj s3)).card → False) →
          (∀ s1 ∈ Senders, ∀ s2 ∈ Senders, ∀ s3 ∈ Senders, s1 ≠ s2 → s1 ≠ s3 → s2 ≠ s3 →
            3 ≤ (Z.filter (G'.Adj s1)).card → 3 ≤ (Z.filter (G'.Adj s2)).card → 4 ≤ (Z.filter (G'.Adj s3)).card → False) →
          ∀ s ∈ Senders, (Z.filter (G.Adj s)).card ≤ 3 := by
        intro G G' hsumG hnoG3 hnoG'3 s0 hs0
        by_contra hgt3
        let HiG := (Senders.erase s0).filter fun s => 3 ≤ (Z.filter (G.Adj s)).card
        have hHi_le1 : HiG.card ≤ 1 := by
          by_contra hgt1
          obtain ⟨s1, hs1, s2, hs2, h12⟩ := exists_two_of_card_ge2 (by omega : 2 ≤ HiG.card)
          exact hnoG3 s1 (erase_subset _ _ (mem_filter.mp hs1).1) s2 (erase_subset _ _ (mem_filter.mp hs2).1) s0 hs0
            h12 (mem_erase.mp (mem_filter.mp hs1).1).1 (mem_erase.mp (mem_filter.mp hs2).1).1
            (mem_filter.mp hs1).2 (mem_filter.mp hs2).2 (by omega)
        let Rem := (Senders.erase s0).filter fun s => ¬ 3 ≤ (Z.filter (G.Adj s)).card
        have hRem4 : 4 ≤ Rem.card := by
          have htot := card_filter_add_neg (Senders.erase s0) (fun s => 3 ≤ (Z.filter (G.Adj s)).card)
          rw [card_erase_of_mem hs0] at htot; change HiG.card + Rem.card = Senders.card - 1 at htot; omega
        -- In `Rem`, every `s` has `d_G(s) ≤ 2`, so `d_{G'}(s) ≥ 4 - hdeg s`!
        let Rem0 := Rem.filter fun s => hdeg s = 0
        let RemLe1 := Rem.filter fun s => hdeg s ≤ 1
        have hRem0_pos : 2 ≤ Rem0.card := by
          let Bad := Rem.filter fun s => ¬ hdeg s = 0
          have hBad2 : Bad.card ≤ 2 :=
            calc Bad.card = ∑ _s ∈ Bad, 1 := by rw [sum_const, smul_eq_mul, mul_one]
              _ ≤ ∑ s ∈ Bad, hdeg s := sum_le_sum fun s hs => by have := (mem_filter.mp hs).2; omega
              _ ≤ ∑ s ∈ Senders, hdeg s := sum_le_sum_of_subset ((filter_subset _ _).trans ((filter_subset _ _).trans (erase_subset _ _)))
              _ ≤ 2 := hsum_hdeg
          have htot := card_filter_add_neg Rem (fun s => hdeg s = 0)
          change Rem0.card + Bad.card = Rem.card at htot; omega
        have hRemLe1_ge3 : 3 ≤ RemLe1.card := by
          let Bad2 := Rem.filter fun s => ¬ hdeg s ≤ 1
          have hBad1 : Bad2.card ≤ 1 := by
            have h2 : 2 * Bad2.card ≤ 2 :=
              calc 2 * Bad2.card = ∑ _s ∈ Bad2, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
                _ ≤ ∑ s ∈ Bad2, hdeg s := sum_le_sum fun s hs => by have := (mem_filter.mp hs).2; omega
                _ ≤ ∑ s ∈ Senders, hdeg s := sum_le_sum_of_subset ((filter_subset _ _).trans ((filter_subset _ _).trans (erase_subset _ _)))
                _ ≤ 2 := hsum_hdeg
            omega
          have htot := card_filter_add_neg Rem (fun s => hdeg s ≤ 1)
          change RemLe1.card + Bad2.card = Rem.card at htot; omega
        obtain ⟨a3, ha3⟩ := Finset.card_pos.mp (by omega : 0 < Rem0.card)
        have ha3_le1 : a3 ∈ RemLe1 := mem_filter.mpr ⟨(mem_filter.mp ha3).1, by have := (mem_filter.mp ha3).2; omega⟩
        obtain ⟨a1, ha1e, a2, ha2e, ha12⟩ := exists_two_of_card_ge2 (by rw [card_erase_of_mem ha3_le1]; omega : 2 ≤ (RemLe1.erase a3).card)
        have ha1R := (mem_filter.mp (mem_erase.mp ha1e).2).1
        have ha2R := (mem_filter.mp (mem_erase.mp ha2e).2).1
        have ha3R := (mem_filter.mp ha3).1
        have ha1S := erase_subset _ _ (mem_filter.mp ha1R).1
        have ha2S := erase_subset _ _ (mem_filter.mp ha2R).1
        have ha3S := erase_subset _ _ (mem_filter.mp ha3R).1
        exact hnoG'3 a1 ha1S a2 ha2S a3 ha3S ha12 (mem_erase.mp ha1e).1 (mem_erase.mp ha2e).1
          (by have := hsumG a1 ha1S; have := (mem_filter.mp ha1R).2; have := (mem_filter.mp (mem_erase.mp ha1e).2).2; omega)
          (by have := hsumG a2 ha2S; have := (mem_filter.mp ha2R).2; have := (mem_filter.mp (mem_erase.mp ha2e).2).2; omega)
          (by have := hsumG a3 ha3S; have := (mem_filter.mp ha3R).2; have := (mem_filter.mp ha3).2; omega)
      have hB_le3 : ∀ s ∈ Senders, (Z.filter (B.Adj s)).card ≤ 3 :=
        hle3 B R (fun s hs => by have := hdeg_sum s hs; omega) hno_triple_B hno_triple_R
      obtain ⟨o1, ho1, o2, ho2, ho12, p1, hp1, p2, hp2, hp12, f, hf, hfo1, hfo2, eop1, efp1, efp2, eop2⟩ := hOpp6 h6
      have ho1S : o1 ∈ Senders := mem_union_right _ ho1
      have ho2S : o2 ∈ Senders := mem_union_right _ ho2
      have hh12 : hdeg o1 + hdeg o2 ≤ 2 := by
        have hsub : ({o1, o2} : Finset V) ⊆ Senders := by intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption
        have hsum2 := (sum_le_sum_of_subset hsub).trans hsum_hdeg
        rw [sum_pair ho12] at hsum2; exact hsum2
      have hdR1 : 1 ≤ (Z.filter (R.Adj o1)).card := by have := hdeg_sum o1 ho1S; have := hB_le3 o1 ho1S; omega
      have hdR2 : 1 ≤ (Z.filter (R.Adj o2)).card := by have := hdeg_sum o2 ho2S; have := hB_le3 o2 ho2S; omega
      have hdR_sum : 4 ≤ (Z.filter (R.Adj o1)).card + (Z.filter (R.Adj o2)).card := by
        have := hdeg_sum o1 ho1S; have := hdeg_sum o2 ho2S; have := hB_le3 o1 ho1S; have := hB_le3 o2 ho2S; omega
      obtain ⟨z1, hz1f, z2, hz2f, hz12⟩ : ∃ z1 ∈ Z.filter (R.Adj o1), ∃ z2 ∈ Z.filter (R.Adj o2), z1 ≠ z2 := by
        by_cases h2 : 2 ≤ (Z.filter (R.Adj o2)).card
        · obtain ⟨z1, hz1⟩ := Finset.card_pos.mp (by omega : 0 < (Z.filter (R.Adj o1)).card)
          obtain ⟨z2, hz2e⟩ := Finset.card_pos.mp (by
            have := Finset.pred_card_le_card_erase (s := Z.filter (R.Adj o2)) (a := z1); omega :
            0 < ((Z.filter (R.Adj o2)).erase z1).card)
          exact ⟨z1, hz1, z2, (mem_erase.mp hz2e).2, (mem_erase.mp hz2e).1.symm⟩
        · obtain ⟨z2, hz2⟩ := Finset.card_pos.mp (by omega : 0 < (Z.filter (R.Adj o2)).card)
          obtain ⟨z1, hz1e⟩ := Finset.card_pos.mp (by
            have := Finset.pred_card_le_card_erase (s := Z.filter (R.Adj o1)) (a := z2); omega :
            0 < ((Z.filter (R.Adj o1)).erase z2).card)
          exact ⟨z1, (mem_erase.mp hz1e).2, z2, hz2, (mem_erase.mp hz1e).1⟩
      have hz1Z := (mem_filter.mp hz1f).1; have ho1z1 := (mem_filter.mp hz1f).2
      have hz2Z := (mem_filter.mp hz2f).1; have ho2z2 := (mem_filter.mp hz2f).2
      obtain ⟨z3, hz3e, z4, hz4e, hz34⟩ := exists_two_of_card_ge2 (by
        rw [card_erase_of_mem (mem_erase.mpr ⟨hz12.symm, hz2Z⟩), card_erase_of_mem hz1Z, h6]; decide :
        2 ≤ ((Z.erase z1).erase z2).card)
      have hz32 := (mem_erase.mp hz3e).1; have hz31 := (mem_erase.mp (mem_erase.mp hz3e).2).1
      have hz3Z := (mem_erase.mp (mem_erase.mp hz3e).2).2
      have hz42 := (mem_erase.mp hz4e).1; have hz41 := (mem_erase.mp (mem_erase.mp hz4e).2).1
      have hz4Z := (mem_erase.mp (mem_erase.mp hz4e).2).2
      obtain ⟨u1, hu1, u2, hu2, u3, hu3, hu12, hu13, hu23⟩ := exists_three_of_card_ge3 (by omega : 3 ≤ UR.card)
      let cyc : Fin 12 → V := fun i =>
        match i.val with
        | 0 => o1 | 1 => z1 | 2 => u1 | 3 => z3 | 4 => u2 | 5 => z4
        | 6 => u3 | 7 => z2 | 8 => o2 | 9 => p2 | 10 => f | _ => p1
      have hB1 : ({z1, z2, z3, z4} : Finset V).card = 4 := by
        rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton] <;>
          simp [hz12, hz31.symm, hz41.symm, hz32.symm, hz42.symm, hz34]
      have hB2 : ({u1, u2, u3} : Finset V).card = 3 := by
        rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton] <;> simp [hu12, hu13, hu23]
      have hB3 : ({o1, o2, f} : Finset V).card = 3 := by
        rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton] <;> simp [ho12, hfo1.symm, hfo2.symm]
      have hB4 : ({p1, p2} : Finset V).card = 2 := card_pair hp12
      have hsub1 : ({z1, z2, z3, z4} : Finset V) ⊆ Z := by intro a ha; simp at ha; rcases ha with rfl | rfl | rfl | rfl <;> assumption
      have hsub2 : ({u1, u2, u3} : Finset V) ⊆ UR := by intro a ha; simp at ha; rcases ha with rfl | rfl | rfl <;> assumption
      have hsub3 : ({o1, o2, f} : Finset V) ⊆ Rows \ Z := by
        intro a ha; simp at ha; rcases ha with rfl | rfl | rfl
        · exact mem_sdiff.mpr ⟨hCRows (mem_sdiff.mp ho1).1, (mem_sdiff.mp ho1).2⟩
        · exact mem_sdiff.mpr ⟨hCRows (mem_sdiff.mp ho2).1, (mem_sdiff.mp ho2).2⟩
        · exact hf
      have hsub4 : ({p1, p2} : Finset V) ⊆ Labs \ UR := by intro a ha; simp at ha; rcases ha with rfl | rfl <;> assumption
      have hcard12 : (({z1, z2, z3, z4} : Finset V) ∪ {u1, u2, u3} ∪ {o1, o2, f} ∪ {p1, p2}).card = 12 := by
        rw [card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr
              ⟨hdisj.symm.mono (hsub1.trans hZR) (hsub4.trans sdiff_subset), Finset.disjoint_sdiff.mono hsub2 hsub4⟩,
              hdisj.symm.mono (hsub3.trans sdiff_subset) (hsub4.trans sdiff_subset)⟩),
          card_union_of_disjoint (Finset.disjoint_union_left.mpr
            ⟨Finset.disjoint_sdiff.mono hsub1 hsub3, hdisj.mono (hsub2.trans hURL) (hsub3.trans sdiff_subset)⟩),
          card_union_of_disjoint (hdisj.symm.mono (hsub1.trans hZR) (hsub2.trans hURL)),
          hB1, hB2, hB3, hB4]
      have hcyc_inj : Function.Injective cyc :=
        injective_of_subset_image cyc ({z1, z2, z3, z4} ∪ {u1, u2, u3} ∪ {o1, o2, f} ∪ {p1, p2}) hcard12 (fun a ha => by
          simp only [mem_union, mem_insert, mem_singleton] at ha
          rcases ha with (((rfl | rfl | rfl | rfl) | (rfl | rfl | rfl)) | (rfl | rfl | rfl)) | (rfl | rfl)
          · exact mem_image.mpr ⟨1, mem_univ _, rfl⟩
          · exact mem_image.mpr ⟨7, mem_univ _, rfl⟩
          · exact mem_image.mpr ⟨3, mem_univ _, rfl⟩
          · exact mem_image.mpr ⟨5, mem_univ _, rfl⟩
          · exact mem_image.mpr ⟨2, mem_univ _, rfl⟩
          · exact mem_image.mpr ⟨4, mem_univ _, rfl⟩
          · exact mem_image.mpr ⟨6, mem_univ _, rfl⟩
          · exact mem_image.mpr ⟨0, mem_univ _, rfl⟩
          · exact mem_image.mpr ⟨8, mem_univ _, rfl⟩
          · exact mem_image.mpr ⟨10, mem_univ _, rfl⟩
          · exact mem_image.mpr ⟨11, mem_univ _, rfl⟩
          · exact mem_image.mpr ⟨9, mem_univ _, rfl⟩)
      have hcyc_adj : ∀ i : Fin 12, R.Adj (cyc i) (cyc ⟨(i.val + 1) % 12, Nat.mod_lt _ (by decide)⟩) := fun i => by
        fin_cases i
        · exact ho1z1
        · exact hfullR z1 hz1Z u1 hu1
        · exact (hfullR z3 hz3Z u1 hu1).symm
        · exact hfullR z3 hz3Z u2 hu2
        · exact (hfullR z4 hz4Z u2 hu2).symm
        · exact hfullR z4 hz4Z u3 hu3
        · exact (hfullR z2 hz2Z u3 hu3).symm
        · exact ho2z2.symm
        · exact eop2
        · exact efp2.symm
        · exact efp1
        · exact eop1.symm
      exact hnoR ((cycle_copy_iff_mod (by decide) R).mpr ⟨cyc, hcyc_inj, hcyc_adj⟩)
    · -- **`m = 7`**: 5 senders, at most 2 have `hdeg ≥ 1`, so 3 share max colour including one with `≥ 4`!
      let A := Senders.filter fun s => (Z.filter (B.Adj s)).card ≤ (Z.filter (R.Adj s)).card
      let B' := Senders.filter fun s => ¬ (Z.filter (B.Adj s)).card ≤ (Z.filter (R.Adj s)).card
      have hAB : A.card + B'.card = 5 := by
        have := card_filter_add_neg Senders (fun s => (Z.filter (B.Adj s)).card ≤ (Z.filter (R.Adj s)).card)
        change A.card + B'.card = Senders.card at this; omega
      have hBad_le2 : (Senders.filter fun s => 1 ≤ hdeg s).card ≤ 2 :=
        calc (Senders.filter fun s => 1 ≤ hdeg s).card = ∑ _s ∈ Senders.filter fun s => 1 ≤ hdeg s, 1 := by rw [sum_const, smul_eq_mul, mul_one]
          _ ≤ ∑ s ∈ Senders.filter fun s => 1 ≤ hdeg s, hdeg s := sum_le_sum fun s hs => (mem_filter.mp hs).2
          _ ≤ ∑ s ∈ Senders, hdeg s := sum_le_sum_of_subset (filter_subset _ _)
          _ ≤ 2 := hsum_hdeg
      have hpick_zero : ∀ S3 ⊆ Senders, 3 ≤ S3.card → ∃ x ∈ S3, hdeg x = 0 := fun S3 hS3 h3 => by
        by_contra hno; push Not at hno
        have hsub : S3 ⊆ Senders.filter fun s => 1 ≤ hdeg s := fun x hx =>
          mem_filter.mpr ⟨hS3 hx, by have := hno x hx; omega⟩
        have := card_le_card hsub; omega
      by_cases hA3 : 3 ≤ A.card
      · obtain ⟨s3, hs3A, hs3_0⟩ := hpick_zero A (filter_subset _ _) hA3
        obtain ⟨s1, hs1e, s2, hs2e, h12⟩ := exists_two_of_card_ge2 (by rw [card_erase_of_mem hs3A]; omega : 2 ≤ (A.erase s3).card)
        have hs1A := (mem_erase.mp hs1e).2; have hs2A := (mem_erase.mp hs2e).2
        have hs1S := (mem_filter.mp hs1A).1; have hs2S := (mem_filter.mp hs2A).1; have hs3S := (mem_filter.mp hs3A).1
        have hle2 : ∀ s ∈ Senders, hdeg s ≤ 2 := fun s hs => (single_le_sum (f := hdeg) (fun _ _ => Nat.zero_le _) hs).trans hsum_hdeg
        exact hno_triple_R s1 hs1S s2 hs2S s3 hs3S h12 (mem_erase.mp hs1e).1 (mem_erase.mp hs2e).1
          (by have := hdeg_sum s1 hs1S; have := (mem_filter.mp hs1A).2; have := hle2 s1 hs1S; omega)
          (by have := hdeg_sum s2 hs2S; have := (mem_filter.mp hs2A).2; have := hle2 s2 hs2S; omega)
          (by have := hdeg_sum s3 hs3S; have := (mem_filter.mp hs3A).2; omega)
      · have hB3 : 3 ≤ B'.card := by omega
        obtain ⟨s3, hs3B, hs3_0⟩ := hpick_zero B' (filter_subset _ _) hB3
        obtain ⟨s1, hs1e, s2, hs2e, h12⟩ := exists_two_of_card_ge2 (by rw [card_erase_of_mem hs3B]; omega : 2 ≤ (B'.erase s3).card)
        have hs1B := (mem_erase.mp hs1e).2; have hs2B := (mem_erase.mp hs2e).2
        have hs1S := (mem_filter.mp hs1B).1; have hs2S := (mem_filter.mp hs2B).1; have hs3S := (mem_filter.mp hs3B).1
        have hle2 : ∀ s ∈ Senders, hdeg s ≤ 2 := fun s hs => (single_le_sum (f := hdeg) (fun _ _ => Nat.zero_le _) hs).trans hsum_hdeg
        exact hno_triple_B s1 hs1S s2 hs2S s3 hs3S h12 (mem_erase.mp hs1e).1 (mem_erase.mp hs2e).1
          (by have := hdeg_sum s1 hs1S; have := (mem_filter.mp hs1B).2; have := hle2 s1 hs1S; omega)
          (by have := hdeg_sum s2 hs2S; have := (mem_filter.mp hs2B).2; have := hle2 s2 hs2S; omega)
          (by have := hdeg_sum s3 hs3S; have := (mem_filter.mp hs3B).2; omega)
    · -- **`m = 8`**: 4 senders, at most 1 has `hdeg = 2`, so 2 go red (one `≥ 4`) and 2 go blue (one `≥ 4`) -> `8 + 8 < 26`!
      let A := Senders.filter fun s => (Z.filter (B.Adj s)).card ≤ (Z.filter (R.Adj s)).card
      let B' := Senders.filter fun s => ¬ (Z.filter (B.Adj s)).card ≤ (Z.filter (R.Adj s)).card
      have hAB : A.card + B'.card = 4 := by
        have := card_filter_add_neg Senders (fun s => (Z.filter (B.Adj s)).card ≤ (Z.filter (R.Adj s)).card)
        change A.card + B'.card = Senders.card at this; omega
      have hBad2_le1 : (Senders.filter fun s => 2 ≤ hdeg s).card ≤ 1 := by
        have h2 : 2 * (Senders.filter fun s => 2 ≤ hdeg s).card ≤ 2 :=
          calc 2 * (Senders.filter fun s => 2 ≤ hdeg s).card = ∑ _s ∈ Senders.filter fun s => 2 ≤ hdeg s, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
            _ ≤ ∑ s ∈ Senders.filter fun s => 2 ≤ hdeg s, hdeg s := sum_le_sum fun s hs => (mem_filter.mp hs).2
            _ ≤ ∑ s ∈ Senders, hdeg s := sum_le_sum_of_subset (filter_subset _ _)
            _ ≤ 2 := hsum_hdeg
        omega
      have hpick_le1 : ∀ S2 ⊆ Senders, 2 ≤ S2.card → ∃ x ∈ S2, hdeg x ≤ 1 := fun S2 hS2 h2 => by
        by_contra hno; push Not at hno
        have hsub : S2 ⊆ Senders.filter fun s => 2 ≤ hdeg s := fun x hx =>
          mem_filter.mpr ⟨hS2 hx, by have := hno x hx; omega⟩
        have := card_le_card hsub; omega
      have hle2 : ∀ s ∈ Senders, hdeg s ≤ 2 := fun s hs => (single_le_sum (f := hdeg) (fun _ _ => Nat.zero_le _) hs).trans hsum_hdeg
      by_cases hA3 : 3 ≤ A.card
      · obtain ⟨s3, hs3A, hs3_1⟩ := hpick_le1 A (filter_subset _ _) (by omega)
        obtain ⟨s1, hs1e, s2, hs2e, h12⟩ := exists_two_of_card_ge2 (by rw [card_erase_of_mem hs3A]; omega : 2 ≤ (A.erase s3).card)
        have hs1A := (mem_erase.mp hs1e).2; have hs2A := (mem_erase.mp hs2e).2
        have hs1S := (mem_filter.mp hs1A).1; have hs2S := (mem_filter.mp hs2A).1; have hs3S := (mem_filter.mp hs3A).1
        exact hno_triple_R s1 hs1S s2 hs2S s3 hs3S h12 (mem_erase.mp hs1e).1 (mem_erase.mp hs2e).1
          (by have := hdeg_sum s1 hs1S; have := (mem_filter.mp hs1A).2; have := hle2 s1 hs1S; omega)
          (by have := hdeg_sum s2 hs2S; have := (mem_filter.mp hs2A).2; have := hle2 s2 hs2S; omega)
          (by have := hdeg_sum s3 hs3S; have := (mem_filter.mp hs3A).2; omega)
      · by_cases hB3 : 3 ≤ B'.card
        · obtain ⟨s3, hs3B, hs3_1⟩ := hpick_le1 B' (filter_subset _ _) (by omega)
          obtain ⟨s1, hs1e, s2, hs2e, h12⟩ := exists_two_of_card_ge2 (by rw [card_erase_of_mem hs3B]; omega : 2 ≤ (B'.erase s3).card)
          have hs1B := (mem_erase.mp hs1e).2; have hs2B := (mem_erase.mp hs2e).2
          have hs1S := (mem_filter.mp hs1B).1; have hs2S := (mem_filter.mp hs2B).1; have hs3S := (mem_filter.mp hs3B).1
          exact hno_triple_B s1 hs1S s2 hs2S s3 hs3S h12 (mem_erase.mp hs1e).1 (mem_erase.mp hs2e).1
            (by have := hdeg_sum s1 hs1S; have := (mem_filter.mp hs1B).2; have := hle2 s1 hs1S; omega)
            (by have := hdeg_sum s2 hs2S; have := (mem_filter.mp hs2B).2; have := hle2 s2 hs2S; omega)
            (by have := hdeg_sum s3 hs3S; have := (mem_filter.mp hs3B).2; omega)
        · have hA2 : A.card = 2 := by omega
          have hB2 : B'.card = 2 := by omega
          obtain ⟨swR, hswRA, hswR_1⟩ := hpick_le1 A (filter_subset _ _) (by omega)
          obtain ⟨suR, hsuRe⟩ := Finset.card_pos.mp (by rw [card_erase_of_mem hswRA, hA2]; decide : 0 < (A.erase swR).card)
          have hsuRA := (mem_erase.mp hsuRe).2; have hsuwR := (mem_erase.mp hsuRe).1
          have hsuRS := (mem_filter.mp hsuRA).1; have hswRS := (mem_filter.mp hswRA).1
          have hR8 : edgeCountIn R Z ≤ 8 := edgeCount_le_8_of_two_senders hUR3 (hdisj.symm.mono hZR hURL) hfullR h8 hnoR
            (hSend_notZ suR hsuRS) (hSend_notZ swR hswRS) (hSend_notUR suR hsuRS) (hSend_notUR swR hswRS) hsuwR
            (by have := hdeg_sum suR hsuRS; have := (mem_filter.mp hsuRA).2; have := hle2 suR hsuRS; omega)
            (by have := hdeg_sum swR hswRS; have := (mem_filter.mp hswRA).2; omega)
          obtain ⟨swB, hswBB, hswB_1⟩ := hpick_le1 B' (filter_subset _ _) (by omega)
          obtain ⟨suB, hsuBe⟩ := Finset.card_pos.mp (by rw [card_erase_of_mem hswBB, hB2]; decide : 0 < (B'.erase swB).card)
          have hsuBB := (mem_erase.mp hsuBe).2; have hsuwB := (mem_erase.mp hsuBe).1
          have hsuBS := (mem_filter.mp hsuBB).1; have hswBS := (mem_filter.mp hswBB).1
          have hB8 : edgeCountIn B Z ≤ 8 := edgeCount_le_8_of_two_senders hUB3 (hdisj.symm.mono hZR hUBL) hfullB h8 hnoB
            (hSend_notZ suB hsuBS) (hSend_notZ swB hswBS) (hSend_notUB suB hsuBS) (hSend_notUB swB hswBS) hsuwB
            (by have := hdeg_sum suB hsuBS; have := (mem_filter.mp hsuBB).2; have := hle2 suB hsuBS; omega)
            (by have := hdeg_sum swB hswBS; have := (mem_filter.mp hswBB).2; omega)
          have hRB26 := edgeCount_RB_ge hRB hZC hHoles
          rw [h8] at hRB26; omega

/-- **Complete `|M| ≤ 9` Case (Paper §11.4 §4):** -/
private theorem aug_le9 [DecidableEq V] {R B : SimpleGraph V} (hRB : Disjoint R B)
    {Labs Rows C T S : Finset V}
    (hLabs : Labs.card = 8) (hRows : Rows.card = 15) (hdisj : Disjoint Labs Rows)
    (hCRows : C ⊆ Rows) (hC : C.card = 10)
    (hcross : ∀ a ∈ Labs, ∀ r ∈ Rows, R.Adj a r ∨ B.Adj a r)
    (hHoles : (holePairs R B C).card ≤ 4)
    (hstrR : (Rows.filter fun r => 5 ≤ (Labs.filter (R.Adj r)).card).card ≤ 4)
    (hstrB : (Rows.filter fun r => 5 ≤ (Labs.filter (B.Adj r)).card).card ≤ 4)
    (hAdm : IsAdmissible R Labs Rows T S) (hM9 : (quartetM R Labs Rows T).card ≤ 9)
    (hnoR : ¬ (cycleGraph 12 ⊑ R)) (hnoB : ¬ (cycleGraph 12 ⊑ B)) :
    False := by
  have ⟨hTL, hT4, hSR, hS3, hSrow, hST, _⟩ := hAdm
  let Vset := Labs \ T
  have hV4 : Vset.card = 4 := by rw [card_sdiff_of_subset hTL, hLabs, hT4]
  let M := quartetM R Labs Rows T
  let XLarge := Rows.filter fun x => 3 ≤ (T.filter (B.Adj x)).card
  let YLarge := Rows.filter fun x => 3 ≤ (Vset.filter (R.Adj x)).card
  let D := XLarge ∩ YLarge
  obtain ⟨hunion, _, _, hD4, _, _, z, hzT, w, hwV, hz_all, hw_all⟩ :=
    large_structure hRB hLabs hRows hdisj hcross hAdm hM9 hnoR hnoB
  change XLarge ∪ YLarge = Rows \ M at hunion
  change 4 ≤ D.card at hD4
  change ∀ d ∈ D, ∀ t ∈ T.erase z, B.Adj d t at hz_all
  change ∀ d ∈ D, ∀ r ∈ Vset.erase w, R.Adj d r at hw_all
  let HI := Rows.filter fun x => 2 ≤ (T.filter (R.Adj x)).card
  let HJ := Rows.filter fun x => 2 ≤ (Vset.filter (B.Adj x)).card
  -- Apply `retain_singleton_red` on `(R, B, T)` and on `(B, R, Vset)`!
  obtain ⟨bad1, hbad1_sub, hbad1_c, w0, hw0V, hHI_blue⟩ :=
    retain_singleton_red hRB hLabs hRows hdisj hcross hstrB hAdm hM9 hnoR hnoB
  change bad1 ⊆ HI at hbad1_sub
  change ∀ x ∈ HI \ bad1, ∀ r ∈ Vset.erase w0, B.Adj x r at hHI_blue
  have hAdmB := isAdmissible_swap hRB hLabs hcross hAdm
  have hMswap := quartetM_swap hRB hTL hcross
  have hV_comp : Labs \ Vset = T := Finset.sdiff_sdiff_eq_self hTL
  obtain ⟨bad2, hbad2_sub, hbad2_c, z0, hz0T', hHJ_red⟩ :=
    retain_singleton_red hRB.symm hLabs hRows hdisj (fun a ha r hr => (hcross a ha r hr).symm)
      hstrR hAdmB (by rw [hMswap]; exact hM9) hnoB hnoR
  have hz0T : z0 ∈ T := hV_comp ▸ hz0T'
  have hHJ_red' : ∀ x ∈ HJ \ bad2, ∀ t ∈ T.erase z0, R.Adj x t := fun x hx t ht =>
    hHJ_red x hx t (hV_comp.symm ▸ ht)
  let M' := M \ (bad1 ∪ bad2)
  have hDRows : D ⊆ Rows := inter_subset_left.trans (filter_subset _ _)
  have hM'R : M' ⊆ Rows := sdiff_subset.trans (filter_subset _ _)
  have hM_HI : M ⊆ HI := fun x hx => mem_filter.mpr ⟨(mem_filter.mp hx).1, (mem_filter.mp hx).2.1⟩
  have hM_HJ : M ⊆ HJ := fun x hx => mem_filter.mpr ⟨(mem_filter.mp hx).1, by
    have h2 := (mem_filter.mp hx).2.2; have hxR := (mem_filter.mp hx).1
    have hEq : Vset.filter (B.Adj x) = Vset.filter fun y => ¬ R.Adj x y := by
      ext y; simp only [mem_filter]
      exact ⟨fun ⟨hy, hB⟩ => ⟨hy, (rb_adj_iff_not hRB hcross hxR (mem_sdiff.mp hy).1).mp hB⟩,
        fun ⟨hy, hnR⟩ => ⟨hy, (rb_adj_iff_not hRB hcross hxR (mem_sdiff.mp hy).1).mpr hnR⟩⟩
    rw [hEq]; exact h2⟩
  have hdisj_DM : Disjoint D M := Finset.disjoint_left.mpr fun x h1 h2 => by
    have hrm : x ∈ Rows \ M := hunion ▸ mem_union_left _ (mem_inter.mp h1).1
    exact (mem_sdiff.mp hrm).2 h2
  have hdisj_DM' : Disjoint D M' := hdisj_DM.mono_right sdiff_subset
  -- Every row of `YLarge \ D` lies in `bad1`, and every row of `XLarge \ D` lies in `bad2`, so `Rows \ (D ∪ M') ⊆ bad1 ∪ bad2`!
  have hcover : Rows \ (D ∪ M') ⊆ bad1 ∪ bad2 := by
    intro x hx
    have hxR := (mem_sdiff.mp hx).1; have hxnDM' := (mem_sdiff.mp hx).2
    by_cases hxM : x ∈ M
    · by_contra hnb
      exact hxnDM' (mem_union_right _ (mem_sdiff.mpr ⟨hxM, hnb⟩))
    · have hxXY : x ∈ XLarge ∪ YLarge := hunion.symm ▸ mem_sdiff.mpr ⟨hxR, hxM⟩
      have hxnD : x ∉ D := fun h => hxnDM' (mem_union_left _ h)
      rcases mem_union.mp hxXY with hxX | hxY
      · rw [mem_union]; right; by_contra hnb2
        have hxnY : x ∉ YLarge := fun hY => hxnD (mem_inter.mpr ⟨hxX, hY⟩)
        have hxHJ : x ∈ HJ := mem_filter.mpr ⟨hxR, by
          have hlt3 : ¬ 3 ≤ (Vset.filter (R.Adj x)).card := fun h => hxnY (mem_filter.mpr ⟨hxR, h⟩)
          have hEq : Vset.filter (B.Adj x) = Vset.filter fun y => ¬ R.Adj x y := by
            ext y; simp only [mem_filter]
            exact ⟨fun ⟨hy, hB⟩ => ⟨hy, (rb_adj_iff_not hRB hcross hxR (mem_sdiff.mp hy).1).mp hB⟩,
              fun ⟨hy, hnR⟩ => ⟨hy, (rb_adj_iff_not hRB hcross hxR (mem_sdiff.mp hy).1).mpr hnR⟩⟩
          rw [hEq]; have := card_filter_add_neg Vset (R.Adj x); omega⟩
        -- Since `x ∈ HJ \ bad2`, `x` is complete red on `T.erase z0` (card 3), contradicting `x ∈ XLarge` (3 blue in `T`)!
        have h3r : 3 ≤ (T.filter (R.Adj x)).card :=
          (by rw [card_erase_of_mem hz0T, hT4] : 3 ≤ (T.erase z0).card).trans
            (card_le_card fun t ht => mem_filter.mpr ⟨erase_subset _ _ ht, hHJ_red' x (mem_sdiff.mpr ⟨hxHJ, hnb2⟩) t ht⟩)
        have h3b := (mem_filter.mp hxX).2
        have hEq : T.filter (B.Adj x) = T.filter fun y => ¬ R.Adj x y := by
          ext y; simp only [mem_filter]
          exact ⟨fun ⟨hy, hB⟩ => ⟨hy, (rb_adj_iff_not hRB hcross hxR (hTL hy)).mp hB⟩,
            fun ⟨hy, hnR⟩ => ⟨hy, (rb_adj_iff_not hRB hcross hxR (hTL hy)).mpr hnR⟩⟩
        rw [hEq] at h3b; have := card_filter_add_neg T (R.Adj x); omega
      · rw [mem_union]; left; by_contra hnb1
        have hxnX : x ∉ XLarge := fun hX => hxnD (mem_inter.mpr ⟨hX, hxY⟩)
        have hxHI : x ∈ HI := mem_filter.mpr ⟨hxR, by
          have hlt3 : ¬ 3 ≤ (T.filter (B.Adj x)).card := fun h => hxnX (mem_filter.mpr ⟨hxR, h⟩)
          have hEq : T.filter (B.Adj x) = T.filter fun y => ¬ R.Adj x y := by
            ext y; simp only [mem_filter]
            exact ⟨fun ⟨hy, hB⟩ => ⟨hy, (rb_adj_iff_not hRB hcross hxR (hTL hy)).mp hB⟩,
              fun ⟨hy, hnR⟩ => ⟨hy, (rb_adj_iff_not hRB hcross hxR (hTL hy)).mpr hnR⟩⟩
          rw [hEq] at hlt3; have := card_filter_add_neg T (R.Adj x); omega⟩
        have h3b : 3 ≤ (Vset.filter (B.Adj x)).card :=
          (by rw [card_erase_of_mem hw0V, hV4] : 3 ≤ (Vset.erase w0).card).trans
            (card_le_card fun r hr => mem_filter.mpr ⟨erase_subset _ _ hr, hHI_blue x (mem_sdiff.mpr ⟨hxHI, hnb1⟩) r hr⟩)
        have h3r := (mem_filter.mp hxY).2
        have hEq : Vset.filter (B.Adj x) = Vset.filter fun y => ¬ R.Adj x y := by
          ext y; simp only [mem_filter]
          exact ⟨fun ⟨hy, hB⟩ => ⟨hy, (rb_adj_iff_not hRB hcross hxR (mem_sdiff.mp hy).1).mp hB⟩,
            fun ⟨hy, hnR⟩ => ⟨hy, (rb_adj_iff_not hRB hcross hxR (mem_sdiff.mp hy).1).mpr hnR⟩⟩
        rw [hEq] at h3b; have := card_filter_add_neg Vset (R.Adj x); omega
  have h8_rem : 8 ≤ (D ∩ C).card + (M' ∩ C).card := by
    have hd : Disjoint (D ∩ C) (M' ∩ C) := hdisj_DM'.mono inter_subset_left inter_subset_left
    have hsub : C \ ((D ∩ C) ∪ (M' ∩ C)) ⊆ bad1 ∪ bad2 := fun x hx =>
      hcover (mem_sdiff.mpr ⟨hCRows (mem_sdiff.mp hx).1, fun hm => (mem_sdiff.mp hx).2 (by
        rcases mem_union.mp hm with h | h
        · exact mem_union_left _ (mem_inter.mpr ⟨h, (mem_sdiff.mp hx).1⟩)
        · exact mem_union_right _ (mem_inter.mpr ⟨h, (mem_sdiff.mp hx).1⟩))⟩)
    have hle2 : (C \ ((D ∩ C) ∪ (M' ∩ C))).card ≤ 2 :=
      (card_le_card hsub).trans ((card_union_le bad1 bad2).trans (by omega))
    have hsubC : (D ∩ C) ∪ (M' ∩ C) ⊆ C := union_subset inter_subset_right inter_subset_right
    rw [card_sdiff_of_subset hsubC, card_union_of_disjoint hd, hC] at hle2; omega
  -- Common triples on `D` and `M'`:
  let UR_D := Vset.erase w; let UB_D := T.erase z
  let UR_M := T.erase z0; let UB_M := Vset.erase w0
  have hUR_D3 : UR_D.card = 3 := by rw [card_erase_of_mem hwV, hV4]
  have hUB_D3 : UB_D.card = 3 := by rw [card_erase_of_mem hzT, hT4]
  have hUR_M3 : UR_M.card = 3 := by rw [card_erase_of_mem hz0T, hT4]
  have hUB_M3 : UB_M.card = 3 := by rw [card_erase_of_mem hw0V, hV4]
  have hM'_red : ∀ x ∈ M', ∀ t ∈ UR_M, R.Adj x t := fun x hx t ht =>
    hHJ_red' x (mem_sdiff.mpr ⟨hM_HJ (mem_sdiff.mp hx).1, fun h => (mem_sdiff.mp hx).2 (mem_union_right _ h)⟩) t ht
  have hM'_blue : ∀ x ∈ M', ∀ r ∈ UB_M, B.Adj x r := fun x hx r hr =>
    hHI_blue x (mem_sdiff.mpr ⟨hM_HI (mem_sdiff.mp hx).1, fun h => (mem_sdiff.mp hx).2 (mem_union_left _ h)⟩) r hr
  -- Case 1 (Balanced): `3 ≤ (D ∩ C).card ∧ 3 ≤ (M' ∩ C).card` -> 3-matching via 3 cyclic shifts vs ≤ 2 holes -> 12-cycle!
  by_cases hbal : 3 ≤ (D ∩ C).card ∧ 3 ≤ (M' ∩ C).card
  · obtain ⟨a0, ha0, a1, ha1, a2, ha2, ha01, ha02, ha12⟩ := exists_three_of_card_ge3 hbal.1
    obtain ⟨b0, hb0, b1, hb1, b2, hb2, hb01, hb02, hb12⟩ := exists_three_of_card_ge3 hbal.2
    let D3 : Finset V := {a0, a1, a2}
    let M3 : Finset V := {b0, b1, b2}
    have hD3C : D3 ⊆ C := by intro x hx; simp [D3] at hx; rcases hx with rfl | rfl | rfl <;> exact (mem_inter.mp ‹_›).2
    have hM3C : M3 ⊆ C := by intro x hx; simp [M3] at hx; rcases hx with rfl | rfl | rfl <;> exact (mem_inter.mp ‹_›).2
    have hD3M3 : Disjoint D3 M3 := hdisj_DM'.mono
      (by intro x hx; simp [D3] at hx; rcases hx with rfl | rfl | rfl <;> exact (mem_inter.mp ‹_›).1)
      (by intro x hx; simp [M3] at hx; rcases hx with rfl | rfl | rfl <;> exact (mem_inter.mp ‹_›).1)
    have hholes2 := crossHoles_le_two hD3C hM3C hD3M3 hHoles
    let as : Fin 3 → V := fun i => match i.val with | 0 => a0 | 1 => a1 | _ => a2
    let bs : Fin 3 → V := fun i => match i.val with | 0 => b0 | 1 => b1 | _ => b2
    have has_inj : Function.Injective as := by
      intro i j h; fin_cases i <;> fin_cases j <;> simp [as] at h ⊢
      all_goals first | exact ha01 h | exact ha02 h | exact ha01 h.symm | exact ha12 h | exact ha02 h.symm | exact ha12 h.symm
    have hbs_inj : Function.Injective bs := by
      intro i j h; fin_cases i <;> fin_cases j <;> simp [bs] at h ⊢
      all_goals first | exact hb01 h | exact hb02 h | exact hb01 h.symm | exact hb12 h | exact hb02 h.symm | exact hb12 h.symm
    -- One of the 3 disjoint cyclic matchings `s ∈ Fin 3` hits ZERO holes!
    have hex_shift : ∃ sh : Fin 3, ∀ i : Fin 3,
        R.Adj (as i) (bs ⟨(i.val + sh.val) % 3, Nat.mod_lt _ (by decide)⟩) ∨
        B.Adj (as i) (bs ⟨(i.val + sh.val) % 3, Nat.mod_lt _ (by decide)⟩) := by
      by_contra hno; push Not at hno
      have h3 : 3 ≤ ((D3 ×ˢ M3).filter fun p => ¬ R.Adj p.1 p.2 ∧ ¬ B.Adj p.1 p.2).card := by
        let pick : Fin 3 → V × V := fun sh =>
          let i := (hno sh).choose
          (as i, bs ⟨(i.val + sh.val) % 3, Nat.mod_lt _ (by decide)⟩)
        have hpick_inj : Function.Injective pick := by
          intro sh1 sh2 hEq
          dsimp only [pick] at hEq
          have hi : (hno sh1).choose = (hno sh2).choose := has_inj (congrArg Prod.fst hEq)
          have hmod := congrArg Fin.val (hbs_inj (congrArg Prod.snd hEq))
          dsimp only at hmod; rw [hi] at hmod
          have h1 := sh1.isLt; have h2 := sh2.isLt; have h3 := (hno sh2).choose.isLt
          exact Fin.ext (by omega)
        have hpick_mem : ∀ sh : Fin 3, pick sh ∈ (D3 ×ˢ M3).filter fun p => ¬ R.Adj p.1 p.2 ∧ ¬ B.Adj p.1 p.2 := fun sh => by
          dsimp only [pick]
          refine mem_filter.mpr ⟨mem_product.mpr ⟨?_, ?_⟩, (hno sh).choose_spec⟩
          · generalize (hno sh).choose = i; fin_cases i <;> simp [D3, as]
          · generalize (⟨((hno sh).choose.val + sh.val) % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) = j; fin_cases j <;> simp [M3, bs]
        calc 3 = (univ : Finset (Fin 3)).card := by rw [card_univ, Fintype.card_fin]
          _ = (univ.image pick).card := (card_image_of_injective _ hpick_inj).symm
          _ ≤ _ := card_le_card (image_subset_iff.mpr fun sh _ => hpick_mem sh)
      omega
    obtain ⟨sh, hsh⟩ := hex_shift
    let q : Fin 3 → V := fun i => bs ⟨(i.val + sh.val) % 3, Nat.mod_lt _ (by decide)⟩
    have hq_inj : Function.Injective q := fun i j hEq => by
      have hmod := congrArg Fin.val (hbs_inj hEq); dsimp only at hmod
      have hi := i.isLt; have hj := j.isLt; have hs := sh.isLt; exact Fin.ext (by omega)
    have has_D : ∀ i : Fin 3, as i ∈ D := fun i => by fin_cases i <;> exact (mem_inter.mp ‹_›).1
    have hq_M' : ∀ i : Fin 3, q i ∈ M' := fun i => by
      dsimp only [q]
      generalize (⟨(i.val + sh.val) % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) = j
      fin_cases j <;> exact (mem_inter.mp ‹_›).1
    -- Close 12-cycle from any 2 monochromatic matching edges `(x1, y1), (x2, y2)` in `G ∈ {R, B}`!
    have hclose_match : ∀ (G : SimpleGraph V) (UD UM : Finset V),
        UD ⊆ Labs → UM ⊆ Labs → UD.card = 3 → UM.card = 3 → Disjoint UD UM →
        (∀ d ∈ D, ∀ u ∈ UD, G.Adj d u) → (∀ m ∈ M', ∀ v ∈ UM, G.Adj m v) → ¬ (cycleGraph 12 ⊑ G) →
        ∀ (x1 x2 y1 y2 : V), x1 ∈ D → x2 ∈ D → x1 ≠ x2 → y1 ∈ M' → y2 ∈ M' → y1 ≠ y2 →
        G.Adj x1 y1 → G.Adj x2 y2 → False := by
      intro G UD UM hUDL hUML hUD3 hUM3 hdisjU hfD hfM hnoG x1 x2 y1 y2 hx1 hx2 hx12 hy1 hy2 hy12 e1 e2
      obtain ⟨x3, hx3e, x4, hx4e, hx34⟩ := exists_two_of_card_ge2 (by
        rw [card_erase_of_mem (mem_erase.mpr ⟨hx12.symm, hx2⟩), card_erase_of_mem hx1]; omega : 2 ≤ ((D.erase x1).erase x2).card)
      have hx32 := (mem_erase.mp hx3e).1; have hx31 := (mem_erase.mp (mem_erase.mp hx3e).2).1
      have hx3D := (mem_erase.mp (mem_erase.mp hx3e).2).2
      have hx42 := (mem_erase.mp hx4e).1; have hx41 := (mem_erase.mp (mem_erase.mp hx4e).2).1
      have hx4D := (mem_erase.mp (mem_erase.mp hx4e).2).2
      have hM'3 : 3 ≤ M'.card := hbal.2.trans (card_le_card inter_subset_left)
      obtain ⟨y3, hy3e⟩ := Finset.card_pos.mp (by
        rw [card_erase_of_mem (mem_erase.mpr ⟨hy12.symm, hy2⟩), card_erase_of_mem hy1]; omega : 0 < ((M'.erase y1).erase y2).card)
      have hy32 := (mem_erase.mp hy3e).1; have hy31 := (mem_erase.mp (mem_erase.mp hy3e).2).1
      have hy3M := (mem_erase.mp (mem_erase.mp hy3e).2).2
      obtain ⟨u1, hu1, u2, hu2, u3, hu3, hu12, hu13, hu23⟩ := exists_three_of_card_ge3 (by omega : 3 ≤ UD.card)
      obtain ⟨v1, hv1, v2, hv2, hv12⟩ := exists_two_of_card_ge2 (by omega : 2 ≤ UM.card)
      let cyc : Fin 12 → V := fun i =>
        match i.val with
        | 0 => x1 | 1 => u1 | 2 => x3 | 3 => u2 | 4 => x4 | 5 => u3
        | 6 => x2 | 7 => y2 | 8 => v2 | 9 => y3 | 10 => v1 | _ => y1
      have hB1 : ({x1, x2, x3, x4} : Finset V).card = 4 := by
        rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton] <;>
          simp [hx12, hx31.symm, hx41.symm, hx32.symm, hx42.symm, hx34]
      have hB2 : ({u1, u2, u3} : Finset V).card = 3 := by
        rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton] <;> simp [hu12, hu13, hu23]
      have hB3 : ({y1, y2, y3} : Finset V).card = 3 := by
        rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton] <;> simp [hy12, hy31.symm, hy32.symm]
      have hB4 : ({v1, v2} : Finset V).card = 2 := card_pair hv12
      have hsub1 : ({x1, x2, x3, x4} : Finset V) ⊆ D := by intro a ha; simp at ha; rcases ha with rfl | rfl | rfl | rfl <;> assumption
      have hsub2 : ({u1, u2, u3} : Finset V) ⊆ UD := by intro a ha; simp at ha; rcases ha with rfl | rfl | rfl <;> assumption
      have hsub3 : ({y1, y2, y3} : Finset V) ⊆ M' := by intro a ha; simp at ha; rcases ha with rfl | rfl | rfl <;> assumption
      have hsub4 : ({v1, v2} : Finset V) ⊆ UM := by intro a ha; simp at ha; rcases ha with rfl | rfl <;> assumption
      have hcard12 : (({x1, x2, x3, x4} : Finset V) ∪ {u1, u2, u3} ∪ {y1, y2, y3} ∪ {v1, v2}).card = 12 := by
        rw [card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr
              ⟨hdisj.symm.mono (hsub1.trans hDRows) (hsub4.trans hUML), hdisjU.mono hsub2 hsub4⟩,
              hdisj.symm.mono (hsub3.trans hM'R) (hsub4.trans hUML)⟩),
          card_union_of_disjoint (Finset.disjoint_union_left.mpr
            ⟨hdisj_DM'.mono hsub1 hsub3, hdisj.mono (hsub2.trans hUDL) (hsub3.trans hM'R)⟩),
          card_union_of_disjoint (hdisj.symm.mono (hsub1.trans hDRows) (hsub2.trans hUDL)),
          hB1, hB2, hB3, hB4]
      have hcyc_inj : Function.Injective cyc :=
        injective_of_subset_image cyc ({x1, x2, x3, x4} ∪ {u1, u2, u3} ∪ {y1, y2, y3} ∪ {v1, v2}) hcard12 (fun a ha => by
          simp only [mem_union, mem_insert, mem_singleton] at ha
          rcases ha with (((rfl | rfl | rfl | rfl) | (rfl | rfl | rfl)) | (rfl | rfl | rfl)) | (rfl | rfl)
          · exact mem_image.mpr ⟨0, mem_univ _, rfl⟩
          · exact mem_image.mpr ⟨6, mem_univ _, rfl⟩
          · exact mem_image.mpr ⟨2, mem_univ _, rfl⟩
          · exact mem_image.mpr ⟨4, mem_univ _, rfl⟩
          · exact mem_image.mpr ⟨1, mem_univ _, rfl⟩
          · exact mem_image.mpr ⟨3, mem_univ _, rfl⟩
          · exact mem_image.mpr ⟨5, mem_univ _, rfl⟩
          · exact mem_image.mpr ⟨11, mem_univ _, rfl⟩
          · exact mem_image.mpr ⟨7, mem_univ _, rfl⟩
          · exact mem_image.mpr ⟨9, mem_univ _, rfl⟩
          · exact mem_image.mpr ⟨10, mem_univ _, rfl⟩
          · exact mem_image.mpr ⟨8, mem_univ _, rfl⟩)
      have hcyc_adj : ∀ i : Fin 12, G.Adj (cyc i) (cyc ⟨(i.val + 1) % 12, Nat.mod_lt _ (by decide)⟩) := fun i => by
        fin_cases i
        · exact hfD x1 hx1 u1 hu1
        · exact (hfD x3 hx3D u1 hu1).symm
        · exact hfD x3 hx3D u2 hu2
        · exact (hfD x4 hx4D u2 hu2).symm
        · exact hfD x4 hx4D u3 hu3
        · exact (hfD x2 hx2 u3 hu3).symm
        · exact e2
        · exact hfM y2 hy2 v2 hv2
        · exact (hfM y3 hy3M v2 hv2).symm
        · exact hfM y3 hy3M v1 hv1
        · exact (hfM y1 hy1 v1 hv1).symm
        · exact e1.symm
      exact hnoG ((cycle_copy_iff_mod (by decide) G).mpr ⟨cyc, hcyc_inj, hcyc_adj⟩)
    -- Pigeonhole on the 3 matching edges `hsh 0`, `hsh 1`, `hsh 2`!
    have hdisj_RD : Disjoint UR_D UR_M := Finset.disjoint_sdiff.symm.mono (erase_subset _ _) (erase_subset _ _)
    have hdisj_BD : Disjoint UB_D UB_M := Finset.disjoint_sdiff.mono (erase_subset _ _) (erase_subset _ _)
    have h01 : (0 : Fin 3) ≠ 1 := by decide
    have h02 : (0 : Fin 3) ≠ 2 := by decide
    have h12 : (1 : Fin 3) ≠ 2 := by decide
    rcases hsh 0 with h0R | h0B <;> rcases hsh 1 with h1R | h1B <;> rcases hsh 2 with h2R | h2B
    · exact hclose_match R UR_D UR_M ((erase_subset _ _).trans sdiff_subset) ((erase_subset _ _).trans hTL)
        hUR_D3 hUR_M3 hdisj_RD hw_all hM'_red hnoR (as 0) (as 1) (q 0) (q 1) (has_D 0) (has_D 1) (has_inj.ne h01)
        (hq_M' 0) (hq_M' 1) (hq_inj.ne h01) h0R h1R
    · exact hclose_match R UR_D UR_M ((erase_subset _ _).trans sdiff_subset) ((erase_subset _ _).trans hTL)
        hUR_D3 hUR_M3 hdisj_RD hw_all hM'_red hnoR (as 0) (as 1) (q 0) (q 1) (has_D 0) (has_D 1) (has_inj.ne h01)
        (hq_M' 0) (hq_M' 1) (hq_inj.ne h01) h0R h1R
    · exact hclose_match R UR_D UR_M ((erase_subset _ _).trans sdiff_subset) ((erase_subset _ _).trans hTL)
        hUR_D3 hUR_M3 hdisj_RD hw_all hM'_red hnoR (as 0) (as 2) (q 0) (q 2) (has_D 0) (has_D 2) (has_inj.ne h02)
        (hq_M' 0) (hq_M' 2) (hq_inj.ne h02) h0R h2R
    · exact hclose_match B UB_D UB_M ((erase_subset _ _).trans hTL) ((erase_subset _ _).trans sdiff_subset)
        hUB_D3 hUB_M3 hdisj_BD hz_all hM'_blue hnoB (as 1) (as 2) (q 1) (q 2) (has_D 1) (has_D 2) (has_inj.ne h12)
        (hq_M' 1) (hq_M' 2) (hq_inj.ne h12) h1B h2B
    · exact hclose_match R UR_D UR_M ((erase_subset _ _).trans sdiff_subset) ((erase_subset _ _).trans hTL)
        hUR_D3 hUR_M3 hdisj_RD hw_all hM'_red hnoR (as 1) (as 2) (q 1) (q 2) (has_D 1) (has_D 2) (has_inj.ne h12)
        (hq_M' 1) (hq_M' 2) (hq_inj.ne h12) h1R h2R
    · exact hclose_match B UB_D UB_M ((erase_subset _ _).trans hTL) ((erase_subset _ _).trans sdiff_subset)
        hUB_D3 hUB_M3 hdisj_BD hz_all hM'_blue hnoB (as 0) (as 2) (q 0) (q 2) (has_D 0) (has_D 2) (has_inj.ne h02)
        (hq_M' 0) (hq_M' 2) (hq_inj.ne h02) h0B h2B
    · exact hclose_match B UB_D UB_M ((erase_subset _ _).trans hTL) ((erase_subset _ _).trans sdiff_subset)
        hUB_D3 hUB_M3 hdisj_BD hz_all hM'_blue hnoB (as 0) (as 1) (q 0) (q 1) (has_D 0) (has_D 1) (has_inj.ne h01)
        (hq_M' 0) (hq_M' 1) (hq_inj.ne h01) h0B h1B
    · exact hclose_match B UB_D UB_M ((erase_subset _ _).trans hTL) ((erase_subset _ _).trans sdiff_subset)
        hUB_D3 hUB_M3 hdisj_BD hz_all hM'_blue hnoB (as 0) (as 1) (q 0) (q 1) (has_D 0) (has_D 1) (has_inj.ne h01)
        (hq_M' 0) (hq_M' 1) (hq_inj.ne h01) h0B h1B
  · -- Case 2 (Dominant class): either `6 ≤ (D ∩ C).card` or `6 ≤ (M' ∩ C).card`!
    by_cases hD6 : 6 ≤ (D ∩ C).card
    · refine aug_le9_dominant hRB hLabs hdisj hCRows hC hcross hHoles inter_subset_right hD6
        ((erase_subset _ _).trans sdiff_subset) ((erase_subset _ _).trans hTL) hUR_D3 hUB_D3
        (Finset.disjoint_sdiff.symm.mono (erase_subset _ _) (erase_subset _ _))
        (fun x hx u hu => hw_all x (mem_inter.mp hx).1 u hu)
        (fun x hx u hu => hz_all x (mem_inter.mp hx).1 u hu)
        (fun h6 => by
          obtain ⟨o1, ho1, o2, ho2, ho12⟩ := exists_two_of_card_ge2 (by omega : 2 ≤ (M' ∩ C).card)
          have ho1M : o1 ∈ M := (mem_sdiff.mp (mem_inter.mp ho1).1).1
          have ho2M : o2 ∈ M := (mem_sdiff.mp (mem_inter.mp ho2).1).1
          obtain ⟨s, hsS, hso1, hso2, p1, hp1T, p2, hp2T, hp12, e1, e2, e3, e4⟩ :=
            four_edge_conn hT4 hS3 (fun s hs => (hSrow s hs).1) hST (mem_filter.mp ho1M).2.1 (mem_filter.mp ho2M).2.1 ho12
          have hsM : s ∈ M := support_sub_quartetM hLabs hAdm hsS
          exact ⟨o1, mem_sdiff.mpr ⟨(mem_inter.mp ho1).2, fun h => Finset.disjoint_left.mp hdisj_DM (mem_inter.mp h).1 ho1M⟩,
            o2, mem_sdiff.mpr ⟨(mem_inter.mp ho2).2, fun h => Finset.disjoint_left.mp hdisj_DM (mem_inter.mp h).1 ho2M⟩, ho12,
            p1, mem_sdiff.mpr ⟨hTL hp1T, fun h => (mem_sdiff.mp (erase_subset _ _ h)).2 hp1T⟩,
            p2, mem_sdiff.mpr ⟨hTL hp2T, fun h => (mem_sdiff.mp (erase_subset _ _ h)).2 hp2T⟩, hp12,
            s, mem_sdiff.mpr ⟨hSR hsS, fun h => Finset.disjoint_left.mp hdisj_DM (mem_inter.mp h).1 hsM⟩,
            hso1, hso2, e1, e2, e3, e4⟩)
        hnoR hnoB
    · have hM6 : 6 ≤ (M' ∩ C).card := by omega
      refine aug_le9_dominant hRB hLabs hdisj hCRows hC hcross hHoles inter_subset_right hM6
        ((erase_subset _ _).trans hTL) ((erase_subset _ _).trans sdiff_subset) hUR_M3 hUB_M3
        (Finset.disjoint_sdiff.mono (erase_subset _ _) (erase_subset _ _))
        (fun x hx u hu => hM'_red x (mem_inter.mp hx).1 u hu)
        (fun x hx u hu => hM'_blue x (mem_inter.mp hx).1 u hu)
        (fun h6 => by
          obtain ⟨o1, ho1, o2, ho2, ho12⟩ := exists_two_of_card_ge2 (by omega : 2 ≤ (D ∩ C).card)
          have ho1D : o1 ∈ D := (mem_inter.mp ho1).1; have ho2D : o2 ∈ D := (mem_inter.mp ho2).1
          obtain ⟨p1, hp1, p2, hp2, hp12⟩ := exists_two_of_card_ge2 (by omega : 2 ≤ UR_D.card)
          obtain ⟨f, hfe⟩ := Finset.card_pos.mp (by
            rw [card_erase_of_mem (mem_erase.mpr ⟨ho12.symm, ho2D⟩), card_erase_of_mem ho1D]; omega :
            0 < ((D.erase o1).erase o2).card)
          have hfo2 := (mem_erase.mp hfe).1; have hfo1 := (mem_erase.mp (mem_erase.mp hfe).2).1
          have hfD := (mem_erase.mp (mem_erase.mp hfe).2).2
          exact ⟨o1, mem_sdiff.mpr ⟨(mem_inter.mp ho1).2, fun h => Finset.disjoint_left.mp hdisj_DM' ho1D (mem_inter.mp h).1⟩,
            o2, mem_sdiff.mpr ⟨(mem_inter.mp ho2).2, fun h => Finset.disjoint_left.mp hdisj_DM' ho2D (mem_inter.mp h).1⟩, ho12,
            p1, mem_sdiff.mpr ⟨(mem_sdiff.mp (erase_subset _ _ hp1)).1, fun h => (mem_sdiff.mp (erase_subset _ _ hp1)).2 (erase_subset _ _ h)⟩,
            p2, mem_sdiff.mpr ⟨(mem_sdiff.mp (erase_subset _ _ hp2)).1, fun h => (mem_sdiff.mp (erase_subset _ _ hp2)).2 (erase_subset _ _ h)⟩, hp12,
            f, mem_sdiff.mpr ⟨hDRows hfD, fun h => Finset.disjoint_left.mp hdisj_DM' hfD (mem_inter.mp h).1⟩,
            hfo1, hfo2, hw_all o1 ho1D p1 hp1, hw_all f hfD p1 hp1, hw_all f hfD p2 hp2, hw_all o2 ho2D p2 hp2⟩)
        hnoR hnoB

end AugTiesTools

/-- **Unconditional Mixed/Ties Branch of Aug-C12 (Paper §11.4):**
    When both strict-majority classes on `Rows` (`|Rows| = 15`, `|Labs| = 8`) have size `≤ 4`
    and `C ⊆ Rows` (`|C| = 10`) has at most 4 ordered non-`R ∪ B` pairs (at most 2 undirected holes),
    either `R` or `B` contains a 12-cycle. -/
theorem aug_mixed_ties {V : Type*} [Fintype V] [DecidableEq V]
    {R B : SimpleGraph V} [DecidableRel R.Adj] [DecidableRel B.Adj]
    (hRB : Disjoint R B)
    {Labs Rows C : Finset V}
    (hLabs : Labs.card = 8) (hRows : Rows.card = 15) (hdisj : Disjoint Labs Rows)
    (hCRows : C ⊆ Rows) (hC : C.card = 10)
    (hcross : ∀ a ∈ Labs, ∀ r ∈ Rows, R.Adj a r ∨ B.Adj a r)
    (hC_holes : ((C ×ˢ C).filter fun p => p.1 ≠ p.2 ∧ ¬ R.Adj p.1 p.2 ∧ ¬ B.Adj p.1 p.2).card ≤ 4)
    (hstrR : (Rows.filter fun r => 5 ≤ (Labs.filter (R.Adj r)).card).card ≤ 4)
    (hstrB : (Rows.filter fun r => 5 ≤ (Labs.filter (B.Adj r)).card).card ≤ 4) :
    cycleGraph 12 ⊑ R ∨ cycleGraph 12 ⊑ B := by
  by_contra hno
  have hnoR : ¬ (cycleGraph 12 ⊑ R) := fun h => hno (Or.inl h)
  have hnoB : ¬ (cycleGraph 12 ⊑ B) := fun h => hno (Or.inr h)
  classical
  have hHoles : (holePairs R B C).card ≤ 4 := by
    unfold holePairs; convert hC_holes using 2 <;> (ext p; simp)
  have hstrR' : (Rows.filter fun r => 5 ≤ (@Finset.filter V (R.Adj r) (fun a => Classical.propDecidable (R.Adj r a)) Labs).card).card ≤ 4 := by
    convert hstrR using 2; ext r; simp only [Finset.mem_filter]
    constructor <;> rintro ⟨hr, h5⟩ <;> refine ⟨hr, ?_⟩
    · convert h5 using 2 <;> (ext a; simp)
    · convert h5 using 2 <;> (ext a; simp)
  have hstrB' : (Rows.filter fun r => 5 ≤ (@Finset.filter V (B.Adj r) (fun a => Classical.propDecidable (B.Adj r a)) Labs).card).card ≤ 4 := by
    convert hstrB using 2; ext r; simp only [Finset.mem_filter]
    constructor <;> rintro ⟨hr, h5⟩ <;> refine ⟨hr, ?_⟩
    · convert h5 using 2 <;> (ext a; simp)
    · convert h5 using 2 <;> (ext a; simp)
  have hsupp := ties_exists_supporting_triple hRB hLabs hRows hdisj hCRows hC hcross hHoles hstrR' hstrB' hnoR hnoB
  obtain ⟨T, S, hAdm, hMax⟩ := exists_max_admissible hsupp
  by_cases hM10 : 10 ≤ (quartetM R Labs Rows T).card
  · exact aug_ge10 hRB hLabs hRows hdisj hCRows hC hcross hHoles hAdm hMax hM10 hnoR hnoB
  · exact aug_le9 hRB hLabs hRows hdisj hCRows hC hcross hHoles hstrR' hstrB' hAdm (by omega) hnoR hnoB

end
end C1
