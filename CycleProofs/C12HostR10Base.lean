module

public import CycleProofs.C12Common

@[expose] public section

/-!
# C12HostR10Base: Unconditional Ten-Row Substitution `R10` Base (Section 4.2)

Proves the base toolkit for `C1.host_R10` completely analytically (zero computer certificates):
Given 10 rows complete in `R ∪ B` to 13 labels with `edgeCountIn G Y ≤ 54` (at least 24 nongreen
internal pairs), one of `R`, `B`, or `G` contains a `C_{12}`.
-/

open SimpleGraph Finset

namespace C1

section R10BipTools

variable {α β : Type*}

private lemma fin_add_mod_inj (n c : ℕ) (hn : 0 < n) :
    Function.Injective (fun i : Fin n => (⟨(c + i.val) % n, Nat.mod_lt _ hn⟩ : Fin n)) := by
  intro a b hab
  have hv := congrArg Fin.val hab; dsimp only at hv
  have ha := a.isLt; have hb := b.isLt
  have h1 := Nat.div_add_mod (c + a.val) n
  have h2 := Nat.div_add_mod (c + b.val) n
  have hq : (c + a.val) / n = (c + b.val) / n := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : n * ((c + a.val) / n + 1) ≤ n * ((c + b.val) / n) := Nat.mul_le_mul_left n hlt
      rw [Nat.mul_succ] at this; omega
    · have : n * ((c + b.val) / n + 1) ≤ n * ((c + a.val) / n) := Nat.mul_le_mul_left n hgt
      rw [Nat.mul_succ] at this; omega
  rw [hq] at h1
  exact Fin.ext (by omega)

private lemma fin_sub_mod_inj (n c : ℕ) (hn : 0 < n) (hc : n ≤ c) :
    Function.Injective (fun i : Fin n => (⟨(c - i.val) % n, Nat.mod_lt _ hn⟩ : Fin n)) := by
  intro a b hab
  have hv := congrArg Fin.val hab; dsimp only at hv
  have ha := a.isLt; have hb := b.isLt
  have h1 := Nat.div_add_mod (c - a.val) n
  have h2 := Nat.div_add_mod (c - b.val) n
  have hq : (c - a.val) / n = (c - b.val) / n := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : n * ((c - a.val) / n + 1) ≤ n * ((c - b.val) / n) := Nat.mul_le_mul_left n hlt
      rw [Nat.mul_succ] at this; omega
    · have : n * ((c - b.val) / n + 1) ≤ n * ((c - a.val) / n) := Nat.mul_le_mul_left n hgt
      rw [Nat.mul_succ] at this; omega
  rw [hq] at h1
  exact Fin.ext (by omega)

lemma card_fin_filter_lt (n k : ℕ) (hk : k ≤ n) :
    ((univ : Finset (Fin n)).filter fun i => i.val < k).card = k := by
  let f : Fin k → Fin n := fun j => ⟨j.val, by omega⟩
  have hf : Function.Injective f := fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp only [f] at this; exact this)
  have heq : ((univ : Finset (Fin n)).filter fun i => i.val < k) = (univ : Finset (Fin k)).image f := by
    ext i; simp only [mem_filter, mem_univ, true_and, mem_image, f]
    exact ⟨fun h => ⟨⟨i.val, h⟩, rfl⟩, fun ⟨j, hj⟩ => by rw [← hj]; exact j.isLt⟩
  rw [heq, card_image_of_injective _ hf, card_univ, Fintype.card_fin]

lemma card_fin_filter_le (n k : ℕ) (hk : k < n) :
    ((univ : Finset (Fin n)).filter fun i => i.val ≤ k).card = k + 1 := by
  have heq : ((univ : Finset (Fin n)).filter fun i => i.val ≤ k) =
      ((univ : Finset (Fin n)).filter fun i => i.val < k + 1) := by
    ext i; simp only [mem_filter, mem_univ, true_and]; omega
  rw [heq, card_fin_filter_lt n (k + 1) (by omega)]

lemma card_fin_filter_ge (n k : ℕ) (hk : k ≤ n) :
    ((univ : Finset (Fin n)).filter fun i => k ≤ i.val).card = n - k := by
  have h1 := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (p := fun i => i.val < k)
  rw [card_fin_filter_lt n k hk, card_univ, Fintype.card_fin] at h1
  have heq : ((univ : Finset (Fin n)).filter fun i => ¬ i.val < k) =
      ((univ : Finset (Fin n)).filter fun i => k ≤ i.val) := by
    ext i; simp only [mem_filter, mem_univ, true_and]; omega
  rw [heq] at h1; omega

/-- Any `6 × 6` bipartite graph with at most `4` missing edges contains a `C_{12}` (closure at
    threshold `7`: for every missing `(u, v)`, `miss(u) + miss(v) - 1 ≤ 4`, so `deg(u) + deg(v) ≥ 7`). -/
lemma bip_ham_6x6_le4_missing [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (hA : Fintype.card α = 6) (hB : Fintype.card β = 6)
    (H : α → β → Prop) [DecidableRel H]
    (hmiss : ((univ ×ˢ univ : Finset (α × β)).filter fun p => ¬ H p.1 p.2).card ≤ 4) :
    HasBipCycle H 6 := by
  classical
  by_contra hno
  obtain ⟨K, hHK, hnoK, hcl⟩ := exists_maximal_bip_no_cycle (k := 6) (by decide) hA hB H hno
  have hall : ∀ a b, K a b := by
    intro a b
    by_contra hnab
    have hKmiss : ((univ ×ˢ univ : Finset (α × β)).filter fun p => ¬ K p.1 p.2).card ≤ 4 := by
      refine (card_le_card ?_).trans hmiss
      intro p hp
      obtain ⟨hpm, hnK⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨hpm, fun hH => hnK (hHK _ _ hH)⟩
    let Ma := (univ : Finset β).filter fun y => ¬ K a y
    let Mb := (univ : Finset α).filter fun x => ¬ K x b
    have hMa_sub : Ma.image (fun y => (a, y)) ⊆ (univ ×ˢ univ).filter fun p => ¬ K p.1 p.2 := by
      intro p hp; obtain ⟨y, hy, rfl⟩ := mem_image.mp hp
      exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩, (mem_filter.mp hy).2⟩
    have hMb_sub : Mb.image (fun x => (x, b)) ⊆ (univ ×ˢ univ).filter fun p => ¬ K p.1 p.2 := by
      intro p hp; obtain ⟨x, hx, rfl⟩ := mem_image.mp hp
      exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩, (mem_filter.mp hx).2⟩
    have hsub_inter : Ma.image (fun y => (a, y)) ∩ Mb.image (fun x => (x, b)) ⊆ {(a, b)} := by
      intro p hp
      obtain ⟨h1, h2⟩ := mem_inter.mp hp
      obtain ⟨y, _, rfl⟩ := mem_image.mp h1
      obtain ⟨x, _, heq⟩ := mem_image.mp h2
      have hxb := Prod.mk.inj heq
      rw [mem_singleton, Prod.mk.injEq]; exact ⟨rfl, hxb.2.symm⟩
    have h1 : (Ma.image (fun y => (a, y)) ∩ Mb.image (fun x => (x, b))).card ≤ 1 :=
      (card_le_card hsub_inter).trans (by simp)
    have hun : (Ma.image (fun y => (a, y)) ∪ Mb.image (fun x => (x, b))).card ≤ 4 :=
      (card_le_card (union_subset hMa_sub hMb_sub)).trans hKmiss
    have hci := card_union_add_card_inter (Ma.image (fun y => (a, y))) (Mb.image (fun x => (x, b)))
    have hc1 : (Ma.image (fun y => (a, y))).card = Ma.card :=
      card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).2
    have hc2 : (Mb.image (fun x => (x, b))).card = Mb.card :=
      card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).1
    have hda : (univ.filter (K a)).card + Ma.card = 6 := by
      have := Finset.card_filter_add_card_filter_not (s := (univ : Finset β)) (p := K a)
      rw [card_univ, hB] at this; exact this
    have hdb : (univ.filter fun x => K x b).card + Mb.card = 6 := by
      have := Finset.card_filter_add_card_filter_not (s := (univ : Finset α)) (p := fun x => K x b)
      rw [card_univ, hA] at this; exact this
    have hle := hcl a b hnab
    omega
  exact hnoK (bip_ham_complete (by decide) hA hB hall)

/-- Extract a `2 * m`-path from `y0` to `y1` through `P` (using labels in `L`) from a Hamiltonian
    cycle on `Option P × L` where the dummy row `none` is adjacent ONLY to `{y0, y1}`. -/
lemma bipPath_of_dummy_cycle [DecidableEq α] [DecidableEq β]
    {R : α → β → Prop} {m : ℕ} (hm : 1 ≤ m)
    {P : Finset α} {L : Finset β} (hP : P.card = m) (hL : L.card = m + 1)
    {y0 y1 : β} (hy0 : y0 ∈ L) (hy1 : y1 ∈ L) (_hy01 : y0 ≠ y1)
    (hcyc : HasBipCycle (fun (a : Option P) (b : L) =>
      match a with
      | none => b.1 = y0 ∨ b.1 = y1
      | some p => R p.1 b.1) (m + 1)) :
    HasBipPath (fun (a : P) (b : L) => R a.1 b.1) m ⟨y0, hy0⟩ ⟨y1, hy1⟩ := by
  classical
  obtain ⟨xs, ys, hxs, hys, hadj⟩ := hcyc
  have hcardO : Fintype.card (Option P) = m + 1 := by rw [Fintype.card_option, Fintype.card_coe, hP]
  have hxs_surj : Function.Surjective xs :=
    (Finite.injective_iff_surjective_of_equiv ((Fintype.equivFinOfCardEq hcardO).symm)).mp hxs
  obtain ⟨k0, hk0⟩ := hxs_surj none
  let shift (r : Fin (m + 1)) : Fin (m + 1) := ⟨(k0.val + 1 + r.val) % (m + 1), Nat.mod_lt _ (by omega)⟩
  have hshift_inj : Function.Injective shift := fin_add_mod_inj (m + 1) (k0.val + 1) (by omega)
  have hshift_m : shift ⟨m, Nat.lt_succ_self m⟩ = k0 := by
    apply Fin.ext; dsimp only [shift]
    have hk := k0.isLt
    rw [show k0.val + 1 + m = k0.val + (m + 1) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hk]
  have hshift_next : ∀ r : Fin (m + 1),
      (⟨((shift r).val + 1) % (m + 1), Nat.mod_lt _ (by omega)⟩ : Fin (m + 1)) =
      shift ⟨(r.val + 1) % (m + 1), Nat.mod_lt _ (by omega)⟩ := by
    intro r; apply Fin.ext; dsimp only [shift]
    rw [Nat.mod_add_mod, Nat.add_mod_mod]; congr 1
  have hne_none : ∀ r : Fin m, xs (shift ⟨r.val, by omega⟩) ≠ none := by
    intro r heq
    have h1 := hshift_inj (hxs (heq.trans (hk0.symm.trans (congrArg xs hshift_m.symm))))
    have := congrArg Fin.val h1; dsimp only at this; omega
  let xs' : Fin m → P := fun r =>
    match h : xs (shift ⟨r.val, by omega⟩) with
    | some p => p
    | none => (hne_none r h).elim
  let ys' : Fin (m + 1) → L := fun r => ys (shift ⟨(m + r.val) % (m + 1), Nat.mod_lt _ (by omega)⟩)
  have hy_start : (ys' ⟨0, by omega⟩).1 = y0 ∨ (ys' ⟨0, by omega⟩).1 = y1 := by
    have h := (hadj k0).1; rw [hk0] at h
    have heq : ys' ⟨0, by omega⟩ = ys k0 := by
      dsimp only [ys']; congr 1
      have : (⟨(m + 0) % (m + 1), Nat.mod_lt _ (by omega)⟩ : Fin (m + 1)) = ⟨m, Nat.lt_succ_self m⟩ :=
        Fin.ext (by dsimp only; rw [Nat.add_zero, Nat.mod_eq_of_lt (by omega)])
      rw [this, hshift_m]
    rw [heq]; exact h
  have hy_end : (ys' ⟨m, by omega⟩).1 = y0 ∨ (ys' ⟨m, by omega⟩).1 = y1 := by
    have hidx : (⟨((shift ⟨m - 1, by omega⟩).val + 1) % (m + 1), Nat.mod_lt _ (by omega)⟩ : Fin (m + 1)) = k0 := by
      rw [hshift_next]
      have : (⟨(m - 1 + 1) % (m + 1), Nat.mod_lt _ (by omega)⟩ : Fin (m + 1)) = ⟨m, Nat.lt_succ_self m⟩ :=
        Fin.ext (by dsimp only; rw [show m - 1 + 1 = m by omega, Nat.mod_eq_of_lt (by omega)])
      rw [this, hshift_m]
    have h := (hadj (shift ⟨m - 1, by omega⟩)).2
    rw [hidx, hk0] at h
    have heq : ys' ⟨m, by omega⟩ = ys (shift ⟨m - 1, by omega⟩) := by
      dsimp only [ys']; congr 2; apply Fin.ext; dsimp only
      rw [show m + m = (m - 1) + (m + 1) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [heq]; exact h
  have hys'_inj : Function.Injective ys' :=
    (hys.comp hshift_inj).comp (fin_add_mod_inj (m + 1) m (by omega))
  have hxs'_eq : ∀ r : Fin m, xs (shift ⟨r.val, by omega⟩) = some (xs' r) := fun r => by
    dsimp only [xs']; split
    · exact ‹_›
    · exact (hne_none r ‹_›).elim
  have hxs'_inj : Function.Injective xs' := by
    intro a b hab
    have ha := hxs'_eq a; have hb := hxs'_eq b; rw [hab] at ha
    have h1 := congrArg Fin.val (hshift_inj (hxs (ha.trans hb.symm))); dsimp only at h1
    exact Fin.ext h1
  have hinc : ∀ r : Fin m, R (xs' r).1 (ys' ⟨r.val, by omega⟩).1 ∧
      R (xs' r).1 (ys' ⟨r.val + 1, by omega⟩).1 := by
    intro r
    have hr_eq := hxs'_eq r
    have hstep1 := (hadj (shift ⟨(m + r.val) % (m + 1), Nat.mod_lt _ (by omega)⟩)).2
    have hnext_eq : (⟨((shift ⟨(m + r.val) % (m + 1), Nat.mod_lt _ (by omega)⟩).val + 1) % (m + 1),
        Nat.mod_lt _ (by omega)⟩ : Fin (m + 1)) = shift ⟨r.val, by omega⟩ := by
      rw [hshift_next]; congr 1; apply Fin.ext; dsimp only
      have hr := r.isLt
      rw [Nat.mod_add_mod, show m + r.val + 1 = r.val + (m + 1) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hnext_eq, hr_eq] at hstep1
    have hstep2 := (hadj (shift ⟨r.val, by omega⟩)).1
    rw [hr_eq] at hstep2
    have h2 : ys' ⟨r.val + 1, by omega⟩ = ys (shift ⟨r.val, by omega⟩) := by
      dsimp only [ys']; congr 2; apply Fin.ext; dsimp only
      have hr := r.isLt
      rw [show m + (r.val + 1) = r.val + (m + 1) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h2]; exact ⟨hstep1, hstep2⟩
  have hne_ends : ys' ⟨0, by omega⟩ ≠ ys' ⟨m, by omega⟩ := fun h => by
    have := congrArg Fin.val (hys'_inj h); dsimp only at this; omega
  have _ := hL
  rcases hy_start with h0 | h0 <;> rcases hy_end with h1 | h1
  · exact (hne_ends (Subtype.ext (h0.trans h1.symm))).elim
  · exact ⟨xs', ys', hxs'_inj, hys'_inj, Subtype.ext h0, Subtype.ext h1, hinc⟩
  · exact HasBipPath.symm ⟨xs', ys', hxs'_inj, hys'_inj, Subtype.ext h0, Subtype.ext h1, hinc⟩
  · exact (hne_ends (Subtype.ext (h0.trans h1.symm))).elim

/-- Build a Hamiltonian cycle on `Option P × L` whenever `K` is complete on `(some P) × L` and
    `K none y0`, `K none y1` for distinct `y0, y1 ∈ L`. -/
private lemma dummy_complete_has_cycle [DecidableEq α] [DecidableEq β]
    {m : ℕ} (hm : 1 ≤ m) {P : Finset α} {L : Finset β}
    (hP : P.card = m) (hL : L.card = m + 1)
    {y0 y1 : β} (hy0 : y0 ∈ L) (hy1 : y1 ∈ L) (hy01 : y0 ≠ y1)
    {K : Option P → L → Prop}
    (hall : ∀ (p : P) (y : L), K (some p) y)
    (hn0 : K none ⟨y0, hy0⟩) (hn1 : K none ⟨y1, hy1⟩) :
    HasBipCycle K (m + 1) := by
  let eP : Fin m ≃ P := (P.equivFinOfCardEq hP).symm
  let Lrest := (L.erase y0).erase y1
  have hy1Er : y1 ∈ L.erase y0 := mem_erase.mpr ⟨hy01.symm, hy1⟩
  have hLrest : Lrest.card = m - 1 := by rw [card_erase_of_mem hy1Er, card_erase_of_mem hy0, hL]; omega
  let eL : Fin (m - 1) ≃ Lrest := (Lrest.equivFinOfCardEq hLrest).symm
  let xs : Fin (m + 1) → Option P := fun i => if hi : i.val < m then some (eP ⟨i.val, hi⟩) else none
  -- Put `y1` at `ys (m - 1)` and `y0` at `ys m`, so `xs m = none` meets `ys (m - 1)` and `ys m`!
  let ys : Fin (m + 1) → L := fun i =>
    if hm1 : i.val = m - 1 then ⟨y1, hy1⟩
    else if hm0 : i.val = m then ⟨y0, hy0⟩
    else ⟨(eL ⟨i.val, by omega⟩).1, erase_subset _ _ (erase_subset _ _ (eL ⟨i.val, by omega⟩).2)⟩
  refine ⟨xs, ys, ?_, ?_, ?_⟩
  · intro a b hab; dsimp only [xs] at hab
    by_cases ha : a.val < m <;> by_cases hb : b.val < m
    · rw [dite_eq_left ha, dite_eq_left hb] at hab
      have := congrArg Fin.val (eP.injective (Option.some.inj hab)); dsimp only at this; exact Fin.ext this
    · rw [dite_eq_left ha, dite_eq_right hb] at hab; cases hab
    · rw [dite_eq_right ha, dite_eq_left hb] at hab; cases hab
    · have := a.isLt; have := b.isLt; exact Fin.ext (by omega)
  · intro a b hab; dsimp only [ys] at hab
    split_ifs at hab with ha1 hb1 hb0 hb1 hb0 ha0 hb1 hb0
    · exact Fin.ext (by omega)
    · exact (hy01 (congrArg Subtype.val hab).symm).elim
    · exact ((mem_erase.mp (eL _).2).1 (congrArg Subtype.val hab).symm).elim
    · exact (hy01 (congrArg Subtype.val hab)).elim
    · exact Fin.ext (by omega)
    · exact ((mem_erase.mp (erase_subset _ _ (eL _).2)).1 (congrArg Subtype.val hab).symm).elim
    · exact ((mem_erase.mp (eL _).2).1 (congrArg Subtype.val hab)).elim
    · exact ((mem_erase.mp (erase_subset _ _ (eL _).2)).1 (congrArg Subtype.val hab)).elim
    · have hv : (eL ⟨a.val, by omega⟩).1 = (eL ⟨b.val, by omega⟩).1 := congrArg (Subtype.val : L → β) hab
      have := congrArg Fin.val (eL.injective (Subtype.ext hv)); dsimp only at this
      exact Fin.ext this
  · intro i
    have hi := i.isLt
    by_cases hlt : i.val < m
    · have hx1 : xs i = some (eP ⟨i.val, hlt⟩) := by dsimp only [xs]; rw [dite_eq_left hlt]
      rw [hx1]
      by_cases hnext : i.val + 1 < m
      · have hmod : (i.val + 1) % (m + 1) = i.val + 1 := Nat.mod_eq_of_lt (by omega)
        have hx2 : xs ⟨(i.val + 1) % (m + 1), Nat.mod_lt _ (by omega)⟩ = some (eP ⟨i.val + 1, hnext⟩) := by
          dsimp only [xs]; rw [dite_eq_left (by rw [hmod]; exact hnext)]
          congr 2; exact Fin.ext (by dsimp only; exact hmod)
        rw [hx2]; exact ⟨hall _ _, hall _ _⟩
      · have him : i.val = m - 1 := by omega
        have hmod : (i.val + 1) % (m + 1) = m := by rw [show i.val + 1 = m by omega, Nat.mod_eq_of_lt (by omega)]
        have hx2 : xs ⟨(i.val + 1) % (m + 1), Nat.mod_lt _ (by omega)⟩ = none := by
          dsimp only [xs]; rw [dite_eq_right (by rw [hmod]; omega)]
        have hyi : ys i = ⟨y1, hy1⟩ := by dsimp only [ys]; rw [dite_eq_left him]
        rw [hx2, hyi]; exact ⟨hall _ _, hn1⟩
    · have him : i.val = m := by omega
      have hx1 : xs i = none := by dsimp only [xs]; rw [dite_eq_right hlt]
      have hmod : (i.val + 1) % (m + 1) = 0 := by rw [show i.val + 1 = m + 1 by omega, Nat.mod_self]
      have hx2 : xs ⟨(i.val + 1) % (m + 1), Nat.mod_lt _ (by omega)⟩ = some (eP ⟨0, by omega⟩) := by
        dsimp only [xs]; rw [dite_eq_left (by rw [hmod]; omega)]
        congr 2; exact Fin.ext (by dsimp only; exact hmod)
      have hyi : ys i = ⟨y0, hy0⟩ := by dsimp only [ys]; rw [dite_eq_right (by omega), dite_eq_left him]
      rw [hx1, hx2, hyi]; exact ⟨hn0, hall _ _⟩

/-- **Dummy-Row Closure Path Lemma:** Given `m ≥ 2` rows `P` and `m + 1` labels `L` where every
    `p ∈ P` has degree `≥ m` in `L` and every `y ∈ L` has degree `≥ 2` in `P`, ANY two distinct
    labels `y0 ≠ y1 ∈ L` are joined by a `2 * m`-path through `P` using only labels in `L`! -/
lemma bipPath_of_deg_ge_m_and_2 [DecidableEq α] [DecidableEq β]
    {R : α → β → Prop} [DecidableRel R] {m : ℕ} (hm : 2 ≤ m)
    {P : Finset α} {L : Finset β} (hP : P.card = m) (hL : L.card = m + 1)
    (hdegP : ∀ p ∈ P, m ≤ (L.filter fun y => R p y).card)
    (hdegL : ∀ y ∈ L, 2 ≤ (P.filter fun p => R p y).card)
    {y0 y1 : β} (hy0 : y0 ∈ L) (hy1 : y1 ∈ L) (hy01 : y0 ≠ y1) :
    HasBipPath (fun (a : P) (b : L) => R a.1 b.1) m ⟨y0, hy0⟩ ⟨y1, hy1⟩ := by
  classical
  let R' : Option P → L → Prop := fun a b =>
    match a with
    | none => b.1 = y0 ∨ b.1 = y1
    | some p => R p.1 b.1
  have hcyc : HasBipCycle R' (m + 1) := by
    by_contra hno
    have hcardA : Fintype.card (Option P) = m + 1 := by rw [Fintype.card_option, Fintype.card_coe, hP]
    have hcardB : Fintype.card L = m + 1 := by rw [Fintype.card_coe, hL]
    obtain ⟨K, hRK, hnoK, hcl⟩ := exists_maximal_bip_no_cycle (k := m + 1) (by omega) hcardA hcardB R' hno
    have hall_some : ∀ (p : P) (y : L), K (some p) y := by
      intro p y; by_contra hn
      have hdp : m ≤ (univ.filter (K (some p))).card := by
        refine (hdegP p.1 p.2).trans (card_le_card_of_injOn
          (fun z => if hz : z ∈ L then ⟨z, hz⟩ else ⟨y0, hy0⟩) ?_ ?_)
        · intro z hz; obtain ⟨hzL, hRp⟩ := mem_filter.mp (mem_coe.mp hz)
          rw [mem_coe]; dsimp only; rw [dite_eq_left hzL]; exact mem_filter.mpr ⟨mem_univ _, hRK (some p) ⟨z, hzL⟩ hRp⟩
        · intro z1 hz1 z2 hz2 heq; dsimp only at heq
          rw [dite_eq_left (mem_filter.mp (mem_coe.mp hz1)).1, dite_eq_left (mem_filter.mp (mem_coe.mp hz2)).1] at heq
          exact congrArg Subtype.val heq
      have hdy : 2 ≤ (univ.filter fun a : Option P => K a y).card := by
        refine (hdegL y.1 y.2).trans (card_le_card_of_injOn
          (fun q => if hq : q ∈ P then some ⟨q, hq⟩ else none) ?_ ?_)
        · intro q hq; obtain ⟨hqP, hRq⟩ := mem_filter.mp (mem_coe.mp hq)
          rw [mem_coe]; dsimp only; rw [dite_eq_left hqP]; exact mem_filter.mpr ⟨mem_univ _, hRK (some ⟨q, hqP⟩) y hRq⟩
        · intro q1 hq1 q2 hq2 heq; dsimp only at heq
          rw [dite_eq_left (mem_filter.mp (mem_coe.mp hq1)).1, dite_eq_left (mem_filter.mp (mem_coe.mp hq2)).1] at heq
          exact congrArg Subtype.val (Option.some.inj heq)
      have hle := hcl (some p) y hn; omega
    exact hnoK (dummy_complete_has_cycle (by omega) hP hL hy0 hy1 hy01 hall_some
      (hRK none ⟨y0, hy0⟩ (Or.inl rfl)) (hRK none ⟨y1, hy1⟩ (Or.inr rfl)))
  exact bipPath_of_dummy_cycle (by omega) hP hL hy0 hy1 hy01 hcyc

/-- **Two-Stage Dummy-Row Closure (`m = 5`, 4 regular rows + 1 row of degree `≥ 3`, all labels `≥ 4`):**
    Used in §4.2.3 (`h = 7, U = ∅`). First fills the 4 regular rows (`5 + 4 ≥ 7`), then fills the
    5th row (`3 + 4 ≥ 7`). -/
lemma bipPath_of_four_regular_one_deg3 [DecidableEq α] [DecidableEq β]
    {R : α → β → Prop} [DecidableRel R]
    {P : Finset α} {L : Finset β} (hP : P.card = 5) (hL : L.card = 6)
    {p0 : α} (hp0 : p0 ∈ P)
    (hreg : ∀ p ∈ P, p ≠ p0 → 5 ≤ (L.filter fun y => R p y).card)
    (hp0_deg : 3 ≤ (L.filter fun y => R p0 y).card)
    (hdegL : ∀ y ∈ L, 4 ≤ (P.filter fun p => R p y).card)
    {y0 y1 : β} (hy0 : y0 ∈ L) (hy1 : y1 ∈ L) (hy01 : y0 ≠ y1) :
    HasBipPath (fun (a : P) (b : L) => R a.1 b.1) 5 ⟨y0, hy0⟩ ⟨y1, hy1⟩ := by
  classical
  let R' : Option P → L → Prop := fun a b =>
    match a with
    | none => b.1 = y0 ∨ b.1 = y1
    | some p => R p.1 b.1
  have hcyc : HasBipCycle R' 6 := by
    by_contra hno
    have hcardA : Fintype.card (Option P) = 6 := by rw [Fintype.card_option, Fintype.card_coe, hP]
    have hcardB : Fintype.card L = 6 := by rw [Fintype.card_coe, hL]
    obtain ⟨K, hRK, hnoK, hcl⟩ := exists_maximal_bip_no_cycle (k := 6) (by decide) hcardA hcardB R' hno
    have hdy_ge4 : ∀ y : L, 4 ≤ (univ.filter fun a : Option P => K a y).card := fun y =>
      (hdegL y.1 y.2).trans (card_le_card_of_injOn
        (fun q => if hq : q ∈ P then some ⟨q, hq⟩ else none)
        (fun q hq => by
          obtain ⟨hqP, hRq⟩ := mem_filter.mp (mem_coe.mp hq)
          rw [mem_coe]; dsimp only; rw [dite_eq_left hqP]; exact mem_filter.mpr ⟨mem_univ _, hRK (some ⟨q, hqP⟩) y hRq⟩)
        (fun q1 hq1 q2 hq2 heq => by
          dsimp only at heq
          rw [dite_eq_left (mem_filter.mp (mem_coe.mp hq1)).1, dite_eq_left (mem_filter.mp (mem_coe.mp hq2)).1] at heq
          exact congrArg Subtype.val (Option.some.inj heq)))
    have hdp_ge : ∀ (p : P), (L.filter fun z => R p.1 z).card ≤ (univ.filter (K (some p))).card := fun p =>
      card_le_card_of_injOn (fun z => if hz : z ∈ L then ⟨z, hz⟩ else ⟨y0, hy0⟩)
        (fun z hz => by
          obtain ⟨hzL, hRp⟩ := mem_filter.mp (mem_coe.mp hz)
          rw [mem_coe]; dsimp only; rw [dite_eq_left hzL]; exact mem_filter.mpr ⟨mem_univ _, hRK (some p) ⟨z, hzL⟩ hRp⟩)
        (fun z1 hz1 z2 hz2 heq => by
          dsimp only at heq
          rw [dite_eq_left (mem_filter.mp (mem_coe.mp hz1)).1, dite_eq_left (mem_filter.mp (mem_coe.mp hz2)).1] at heq
          exact congrArg Subtype.val heq)
    have hall_some : ∀ (p : P) (y : L), K (some p) y := by
      intro p y; by_contra hn
      have h4 := hdy_ge4 y
      have hdp := hdp_ge p
      have hle := hcl (some p) y hn
      by_cases hpe : p.1 = p0
      · have := hpe ▸ hp0_deg; omega
      · have := hreg p.1 p.2 hpe; omega
    exact hnoK (dummy_complete_has_cycle (by omega) hP hL hy0 hy1 hy01 hall_some
      (hRK none ⟨y0, hy0⟩ (Or.inl rfl)) (hRK none ⟨y1, hy1⟩ (Or.inr rfl)))
  have _ := hp0
  exact bipPath_of_dummy_cycle (by omega) hP hL hy0 hy1 hy01 hcyc

end R10BipTools

/-! ## Section 2: Six-Row `7`-Set Row Lemma and Five-Row `7`-Set Endpoint Lemma on 13 Labels -/

section R10AltPath

variable {α β : Type*}

/-- Alternating row-ended path of `s + 1` distinct rows and `s` distinct labels in relation `R`. -/
structure AltPath6 (R : α → β → Prop) (s : ℕ) where
  x : Fin (s + 1) → α
  y : Fin s → β
  hx : Function.Injective x
  hy : Function.Injective y
  hL : ∀ r : Fin s, R (x ⟨r.val, by omega⟩) (y r)
  hR : ∀ r : Fin s, R (x ⟨r.val + 1, by omega⟩) (y r)

def apD [DecidableEq α] [DecidableEq β] (R : α → β → Prop) [DecidableRel R]
    {s : ℕ} (P : AltPath6 R s) : Finset (Fin (s + 1)) :=
  univ.filter fun i => ∃ hi : i.val < s, R (P.x ⟨0, Nat.zero_lt_succ s⟩) (P.y ⟨i.val, hi⟩)

def apE [DecidableEq α] [DecidableEq β] (R : α → β → Prop) [DecidableRel R]
    {s : ℕ} (P : AltPath6 R s) : Finset (Fin (s + 1)) :=
  univ.filter fun j => ∃ hj : 0 < j.val, R (P.x ⟨s, Nat.lt_succ_self s⟩) (P.y ⟨j.val - 1, by omega⟩)

def apI [DecidableEq β] {R : α → β → Prop} {s : ℕ} (P : AltPath6 R s) : Finset β :=
  univ.image P.y

def apExt [Fintype β] [DecidableEq β] (R : α → β → Prop) [DecidableRel R]
    {s : ℕ} (P : AltPath6 R s) (a : α) : Finset β :=
  (univ \ apI P).filter (R a)

lemma apI_card [DecidableEq β] {R : α → β → Prop} {s : ℕ} (P : AltPath6 R s) :
    (apI P).card = s := by
  rw [apI, card_image_of_injective _ P.hy, card_univ, Fintype.card_fin]

lemma apD_card_add_ext [Fintype β] [DecidableEq α] [DecidableEq β]
    (R : α → β → Prop) [DecidableRel R] {s : ℕ} (P : AltPath6 R s) :
    (apD R P).card + (apExt R P (P.x ⟨0, Nat.zero_lt_succ s⟩)).card =
      (univ.filter (R (P.x ⟨0, Nat.zero_lt_succ s⟩))).card := by
  let x0 := P.x ⟨0, Nat.zero_lt_succ s⟩
  have hD_eq : (apD R P).card = ((apI P).filter (R x0)).card := by
    refine card_bij (fun i _ => P.y ⟨i.val, by
        obtain ⟨hi, _⟩ := (mem_filter.mp ‹_›).2; exact hi⟩) ?_ ?_ ?_
    · intro i hi
      obtain ⟨h1, h2⟩ := (mem_filter.mp hi).2
      exact mem_filter.mpr ⟨mem_image.mpr ⟨⟨i.val, h1⟩, mem_univ _, rfl⟩, h2⟩
    · intro i1 hi1 i2 hi2 heq
      have hv := congrArg Fin.val (P.hy heq); dsimp only at hv; exact Fin.ext hv
    · intro b hb
      obtain ⟨hbI, hRb⟩ := mem_filter.mp hb
      obtain ⟨r, _, rfl⟩ := mem_image.mp hbI
      exact ⟨⟨r.val, by omega⟩, mem_filter.mpr ⟨mem_univ _, r.isLt, hRb⟩, rfl⟩
  rw [hD_eq]
  have hd : Disjoint ((apI P).filter (R x0)) (apExt R P x0) := by
    rw [Finset.disjoint_left]; intro b h1 h2
    exact (mem_sdiff.mp (mem_filter.mp h2).1).2 (mem_filter.mp h1).1
  rw [← card_union_of_disjoint hd]
  congr 1; ext b; simp only [mem_union, mem_filter, apExt, mem_sdiff, mem_univ, true_and]
  by_cases hI : b ∈ apI P <;> simp [hI, x0]

lemma apE_card_add_ext [Fintype β] [DecidableEq α] [DecidableEq β]
    (R : α → β → Prop) [DecidableRel R] {s : ℕ} (P : AltPath6 R s) :
    (apE R P).card + (apExt R P (P.x ⟨s, Nat.lt_succ_self s⟩)).card =
      (univ.filter (R (P.x ⟨s, Nat.lt_succ_self s⟩))).card := by
  let xs := P.x ⟨s, Nat.lt_succ_self s⟩
  have hE_eq : (apE R P).card = ((apI P).filter (R xs)).card := by
    refine card_bij (fun j _ => P.y ⟨j.val - 1, by
        obtain ⟨hj, _⟩ := (mem_filter.mp ‹_›).2; omega⟩) ?_ ?_ ?_
    · intro j hj
      obtain ⟨h1, h2⟩ := (mem_filter.mp hj).2
      exact mem_filter.mpr ⟨mem_image.mpr ⟨⟨j.val - 1, by omega⟩, mem_univ _, rfl⟩, h2⟩
    · intro j1 hj1 j2 hj2 heq
      obtain ⟨h1, _⟩ := (mem_filter.mp hj1).2
      obtain ⟨h2, _⟩ := (mem_filter.mp hj2).2
      have hv := congrArg Fin.val (P.hy heq); dsimp only at hv; exact Fin.ext (by omega)
    · intro b hb
      obtain ⟨hbI, hRb⟩ := mem_filter.mp hb
      obtain ⟨r, _, rfl⟩ := mem_image.mp hbI
      refine ⟨⟨r.val + 1, by omega⟩, mem_filter.mpr ⟨mem_univ _, by dsimp only; omega, ?_⟩, ?_⟩
      · simpa using hRb
      · rfl
  rw [hE_eq]
  have hd : Disjoint ((apI P).filter (R xs)) (apExt R P xs) := by
    rw [Finset.disjoint_left]; intro b h1 h2
    exact (mem_sdiff.mp (mem_filter.mp h2).1).2 (mem_filter.mp h1).1
  rw [← card_union_of_disjoint hd]
  congr 1; ext b; simp only [mem_union, mem_filter, apExt, mem_sdiff, mem_univ, true_and]
  by_cases hI : b ∈ apI P <;> simp [hI, xs]

/-- Reverse an entire `AltPath6`. -/
def apRev {R : α → β → Prop} {s : ℕ} (P : AltPath6 R s) : AltPath6 R s where
  x := fun i => P.x ⟨s - i.val, by omega⟩
  y := fun r => P.y ⟨s - 1 - r.val, by omega⟩
  hx := fun a b hab => by
    have hv := congrArg Fin.val (P.hx hab); dsimp only at hv
    have := a.isLt; have := b.isLt; exact Fin.ext (by omega)
  hy := fun a b hab => by
    have hv := congrArg Fin.val (P.hy hab); dsimp only at hv
    have := a.isLt; have := b.isLt; exact Fin.ext (by omega)
  hL := fun r => by
    have hr := P.hR ⟨s - 1 - r.val, by omega⟩
    have h1 : (⟨s - 1 - r.val + 1, by omega⟩ : Fin (s + 1)) = ⟨s - r.val, by omega⟩ :=
      Fin.ext (by dsimp only; have := r.isLt; omega)
    rw [h1] at hr; exact hr
  hR := fun r => by
    have hr := P.hL ⟨s - 1 - r.val, by omega⟩
    have h1 : (⟨s - 1 - r.val, by omega⟩ : Fin (s + 1)) = ⟨s - (r.val + 1), by omega⟩ :=
      Fin.ext (by dsimp only; have := r.isLt; omega)
    rw [h1] at hr; exact hr

/-- Reverse prefix `0..i` of `P` when `i ∈ apD R P` (preserving `apI P` and last vertex `P.x s`). -/
def apRevPrefix {R : α → β → Prop} {s : ℕ} (P : AltPath6 R s)
    (i : Fin (s + 1)) (hi : i.val < s) (hR0 : R (P.x ⟨0, Nat.zero_lt_succ s⟩) (P.y ⟨i.val, hi⟩)) :
    AltPath6 R s where
  x := fun t => if ht : t.val ≤ i.val then P.x ⟨i.val - t.val, by omega⟩ else P.x t
  y := fun r => if hr : r.val < i.val then P.y ⟨i.val - 1 - r.val, by omega⟩ else P.y r
  hx := fun a b hab => by
    dsimp only at hab; split_ifs at hab with ha hb hb
    · have hv := congrArg Fin.val (P.hx hab); dsimp only at hv; exact Fin.ext (by omega)
    · have hv := congrArg Fin.val (P.hx hab); dsimp only at hv; omega
    · have hv := congrArg Fin.val (P.hx hab); dsimp only at hv; omega
    · exact P.hx hab
  hy := fun a b hab => by
    dsimp only at hab; split_ifs at hab with ha hb hb
    · have hv := congrArg Fin.val (P.hy hab); dsimp only at hv; exact Fin.ext (by omega)
    · have hv := congrArg Fin.val (P.hy hab); dsimp only at hv; omega
    · have hv := congrArg Fin.val (P.hy hab); dsimp only at hv; omega
    · exact P.hy hab
  hL := fun r => by
    dsimp only
    by_cases hlt : r.val < i.val
    · rw [dite_eq_left (by omega), dite_eq_left hlt]
      have h := P.hR ⟨i.val - 1 - r.val, by omega⟩
      have h1 : (⟨i.val - 1 - r.val + 1, by omega⟩ : Fin (s + 1)) = ⟨i.val - r.val, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [h1] at h; exact h
    · by_cases heq : r.val = i.val
      · rw [dite_eq_left (by omega), dite_eq_right hlt]
        have h1 : (⟨i.val - r.val, by omega⟩ : Fin (s + 1)) = ⟨0, Nat.zero_lt_succ s⟩ :=
          Fin.ext (by dsimp only; omega)
        have h2 : r = ⟨i.val, hi⟩ := Fin.ext heq
        rw [h1, h2]; exact hR0
      · rw [dite_eq_right (by omega), dite_eq_right hlt]; exact P.hL r
  hR := fun r => by
    dsimp only
    by_cases hlt : r.val < i.val
    · rw [dite_eq_left (by omega), dite_eq_left hlt]
      have h := P.hL ⟨i.val - 1 - r.val, by omega⟩
      have h1 : (⟨i.val - 1 - r.val, by omega⟩ : Fin (s + 1)) = ⟨i.val - (r.val + 1), by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [h1] at h; exact h
    · rw [dite_eq_right (by omega), dite_eq_right hlt]; exact P.hR r

/-- Reverse suffix `j..s` of `P` when `j ∈ apE R P` (preserving `apI P` and first vertex `P.x 0`). -/
def apRevSuffix {R : α → β → Prop} {s : ℕ} (P : AltPath6 R s)
    (j : Fin (s + 1)) (hj : 0 < j.val) (hRs : R (P.x ⟨s, Nat.lt_succ_self s⟩) (P.y ⟨j.val - 1, by omega⟩)) :
    AltPath6 R s :=
  apRev (apRevPrefix (apRev P) ⟨s - j.val, by omega⟩ (by dsimp only; omega) (by
    have h1 : (⟨s - 0, by omega⟩ : Fin (s + 1)) = ⟨s, Nat.lt_succ_self s⟩ := Fin.ext (by simp)
    have h2 : (⟨s - 1 - (s - j.val), by omega⟩ : Fin s) = ⟨j.val - 1, by omega⟩ := by
      apply Fin.ext; dsimp only; have := j.isLt; omega
    dsimp only [apRev]; rw [h1, h2]; exact hRs))

lemma apI_rev [DecidableEq β] {R : α → β → Prop} {s : ℕ} (P : AltPath6 R s) :
    apI (apRev P) = apI P := by
  ext b; simp only [apI, mem_image, mem_univ, true_and, apRev]
  exact ⟨fun ⟨r, hr⟩ => ⟨_, hr⟩, fun ⟨r, hr⟩ => ⟨⟨s - 1 - r.val, by omega⟩, by
    convert hr using 2 <;> exact Fin.ext (by dsimp only; have := r.isLt; omega)⟩⟩

lemma apI_revPrefix [DecidableEq β] {R : α → β → Prop} {s : ℕ} (P : AltPath6 R s)
    (i : Fin (s + 1)) (hi : i.val < s) (hR0 : R (P.x ⟨0, Nat.zero_lt_succ s⟩) (P.y ⟨i.val, hi⟩)) :
    apI (apRevPrefix P i hi hR0) = apI P := by
  ext b; simp only [apI, mem_image, mem_univ, true_and, apRevPrefix]
  constructor
  · rintro ⟨r, hr⟩; split_ifs at hr <;> exact ⟨_, hr⟩
  · rintro ⟨r, rfl⟩
    by_cases hlt : r.val < i.val
    · refine ⟨⟨i.val - 1 - r.val, by omega⟩, ?_⟩
      rw [dite_eq_left (by dsimp only; omega)]; congr 1; exact Fin.ext (by dsimp only; omega)
    · exact ⟨r, by rw [dite_eq_right hlt]⟩

lemma apI_revSuffix [DecidableEq β] {R : α → β → Prop} {s : ℕ} (P : AltPath6 R s)
    (j : Fin (s + 1)) (hj : 0 < j.val) (hRs : R (P.x ⟨s, Nat.lt_succ_self s⟩) (P.y ⟨j.val - 1, by omega⟩)) :
    apI (apRevSuffix P j hj hRs) = apI P := by
  rw [apRevSuffix, apI_rev, apI_revPrefix, apI_rev]

/-- Closing an `AltPath6 R s` via a shared exterior label `w ∉ apI P` gives a `(s + 1)`-cycle! -/
lemma apClose [DecidableEq β] {R : α → β → Prop} {s : ℕ} (P : AltPath6 R s)
    {w : β} (hwI : w ∉ apI P) (h0 : R (P.x ⟨0, Nat.zero_lt_succ s⟩) w)
    (hs : R (P.x ⟨s, Nat.lt_succ_self s⟩) w) :
    HasBipCycle R (s + 1) := by
  let ys : Fin (s + 1) → β := fun r => if hr : r.val < s then P.y ⟨r.val, hr⟩ else w
  refine ⟨P.x, ys, P.hx, ?_, ?_⟩
  · intro a b hab; dsimp only [ys] at hab
    split_ifs at hab with ha hb hb
    · have hv := congrArg Fin.val (P.hy hab); dsimp only at hv; exact Fin.ext hv
    · exact (hwI (mem_image.mpr ⟨_, mem_univ _, hab⟩)).elim
    · exact (hwI (mem_image.mpr ⟨_, mem_univ _, hab.symm⟩)).elim
    · have := a.isLt; have := b.isLt; exact Fin.ext (by omega)
  · intro r; dsimp only [ys]
    have hr := r.isLt
    by_cases hlt : r.val < s
    · rw [dite_eq_left hlt]
      have hmod : (r.val + 1) % (s + 1) = r.val + 1 := Nat.mod_eq_of_lt (by omega)
      have hx1 : P.x r = P.x ⟨r.val, by omega⟩ := rfl
      have hx2 : P.x ⟨(r.val + 1) % (s + 1), Nat.mod_lt _ (by omega)⟩ = P.x ⟨r.val + 1, by omega⟩ :=
        congrArg P.x (Fin.ext (by dsimp only; exact hmod))
      rw [hx1, hx2]; exact ⟨P.hL ⟨r.val, hlt⟩, P.hR ⟨r.val, hlt⟩⟩
    · rw [dite_eq_right hlt]
      have hreq : r = ⟨s, Nat.lt_succ_self s⟩ := Fin.ext (by dsimp only; omega)
      have hmod : (r.val + 1) % (s + 1) = 0 := by rw [show r.val + 1 = s + 1 by omega, Nat.mod_self]
      have hx2 : P.x ⟨(r.val + 1) % (s + 1), Nat.mod_lt _ (by omega)⟩ = P.x ⟨0, Nat.zero_lt_succ s⟩ :=
        congrArg P.x (Fin.ext (by dsimp only; exact hmod))
      rw [hx2, hreq]; exact ⟨hs, h0⟩

/-- If `i ∈ apD R P`, `j ∈ apE R P`, `i < j`, and there is NO `(s+1)`-cycle using the rows of `P`,
    then `apExt R P (P.x i)` and `apExt R P (P.x j)` are DISJOINT! -/
lemma apDisjoint_ext [Fintype β] [DecidableEq α] [DecidableEq β]
    {R : α → β → Prop} [DecidableRel R] {s : ℕ} (P : AltPath6 R s)
    (hnoCyc : ∀ Q : AltPath6 R s, (∀ i, ∃ k, Q.x i = P.x k) →
      ∀ w ∉ apI Q, R (Q.x ⟨0, Nat.zero_lt_succ s⟩) w → R (Q.x ⟨s, Nat.lt_succ_self s⟩) w → False)
    {i j : Fin (s + 1)} (hi : i ∈ apD R P) (hj : j ∈ apE R P) (hij : i.val < j.val) :
    Disjoint (apExt R P (P.x i)) (apExt R P (P.x j)) := by
  rw [Finset.disjoint_left]; intro w hwi hwj
  have hwI : w ∉ apI P := (mem_sdiff.mp (mem_filter.mp hwi).1).2
  have hRi : R (P.x i) w := (mem_filter.mp hwi).2
  have hRj : R (P.x j) w := (mem_filter.mp hwj).2
  obtain ⟨hiLt, hR0⟩ := (mem_filter.mp hi).2
  obtain ⟨hjPos, hRs⟩ := (mem_filter.mp hj).2
  -- First reverse prefix `0..i` -> `P1` has `P1.x 0 = P.x i`, `P1.x s = P.x s`, and `j > i` stays at `j`!
  let P1 := apRevPrefix P i hiLt hR0
  have hP1_0 : P1.x ⟨0, Nat.zero_lt_succ s⟩ = P.x i := by
    dsimp only [P1, apRevPrefix]; rw [dite_eq_left (Nat.zero_le _)]; exact congrArg P.x (Fin.ext (by simp))
  have hP1_s : P1.x ⟨s, Nat.lt_succ_self s⟩ = P.x ⟨s, Nat.lt_succ_self s⟩ := by
    dsimp only [P1, apRevPrefix]; rw [dite_eq_right (by omega)]
  have hP1_yj : P1.y ⟨j.val - 1, by omega⟩ = P.y ⟨j.val - 1, by omega⟩ := by
    dsimp only [P1, apRevPrefix]; rw [dite_eq_right (by omega)]
  -- Next reverse suffix `j..s` of `P1` -> `P2` has `P2.x 0 = P.x i`, `P2.x s = P.x j`, `apI P2 = apI P`!
  let P2 := apRevSuffix P1 j hjPos (by rw [hP1_s, hP1_yj]; exact hRs)
  have hP2_0 : P2.x ⟨0, Nat.zero_lt_succ s⟩ = P.x i := by
    dsimp only [P2, apRevSuffix, apRev, apRevPrefix]
    have h1 : s - 0 = s := Nat.sub_zero s
    rw [dite_eq_right (by omega)]
    convert hP1_0 using 2 <;> exact Fin.ext (by dsimp only; omega)
  have hP2_s : P2.x ⟨s, Nat.lt_succ_self s⟩ = P.x j := by
    dsimp only [P2, apRevSuffix, apRev, apRevPrefix]
    rw [dite_eq_left (by omega)]
    have h1 : (⟨s - (s - j.val - (s - s)), by omega⟩ : Fin (s + 1)) = j := by
      apply Fin.ext; dsimp only; have := j.isLt; omega
    dsimp only [P1, apRevPrefix]
    rw [dite_eq_right (by have := j.isLt; omega)]
    exact congrArg P.x h1
  have hP2_sub : ∀ t, ∃ k, P2.x t = P.x k := fun t => by
    dsimp only [P2, apRevSuffix, apRev, apRevPrefix]
    split_ifs <;> (dsimp only [P1, apRevPrefix]; split_ifs <;> exact ⟨_, rfl⟩)
  have hwI2 : w ∉ apI P2 := by rw [apI_revSuffix, apI_revPrefix]; exact hwI
  exact hnoCyc P2 hP2_sub w hwI2 (hP2_0 ▸ hRi) (hP2_s ▸ hRj)

/-- A `2(s+1)`-cycle using `s+1` rows (`1 ≤ s ≤ 4`, `|α| = 6`) with an ordinary fresh row `r`
    and an ordinary row on the cycle sharing a label `w` ALWAYS produces an `AltPath6 R (s + 1)`
    preserving any designated internal row `special` (if `special` was on the cycle)! -/
private lemma extend_cycle_with_fresh [DecidableEq α] [DecidableEq β]
    {R : α → β → Prop} {s : ℕ} (hs : 2 ≤ s)
    (cx : Fin (s + 1) → α) (cy : Fin (s + 1) → β)
    (hcx : Function.Injective cx) (hcy : Function.Injective cy)
    (hcyc : ∀ i : Fin (s + 1), R (cx i) (cy i) ∧ R (cx ⟨(i.val + 1) % (s + 1), Nat.mod_lt _ (by omega)⟩) (cy i))
    {r : α} (hr : ∀ i, cx i ≠ r)
    {j0 : Fin (s + 1)} (hj0 : j0.val ≠ 0)
    {w : β} (hRw : R r w) (hCw : R (cx j0) w) :
    ∃ Q : AltPath6 R (s + 1),
      (∃ k : Fin (s + 2), 0 < k.val ∧ k.val < s + 1 ∧ Q.x k = cx ⟨0, by omega⟩) ∧
      (∀ i, Q.x i = r ∨ ∃ k, Q.x i = cx k) := by
  classical
  -- Case 1: `w = cy m` for some `m : Fin (s + 1)`.
  by_cases hon : ∃ m : Fin (s + 1), cy m = w
  · obtain ⟨m, rfl⟩ := hon
    by_cases hm0 : m.val = 0
    · -- `w = cy 0` (incident to `cx 0`): path `r - cy 0 - cx 0 - cy s - cx s - ... - cx 1`!
      let qx : Fin (s + 2) → α := fun i =>
        if h0 : i.val = 0 then r
        else if h1 : i.val = 1 then cx ⟨0, by omega⟩
        else cx ⟨s + 2 - i.val, by omega⟩
      let qy : Fin (s + 1) → β := fun i =>
        if h0 : i.val = 0 then cy ⟨0, by omega⟩
        else cy ⟨s + 1 - i.val, by omega⟩
      have hqx : Function.Injective qx := by
        intro a b hab; dsimp only [qx] at hab
        split_ifs at hab with ha0 hb0 hb1 hb0 hb1 ha1 hb0 hb1
        · exact Fin.ext (by omega)
        · exact (hr _ hab.symm).elim
        · exact (hr _ hab.symm).elim
        · exact (hr _ hab).elim
        · exact Fin.ext (by omega)
        · have := congrArg Fin.val (hcx hab); dsimp only at this; have := b.isLt; omega
        · exact (hr _ hab).elim
        · have := congrArg Fin.val (hcx hab); dsimp only at this; have := a.isLt; omega
        · have := congrArg Fin.val (hcx hab); dsimp only at this; have := a.isLt; have := b.isLt; exact Fin.ext (by omega)
      have hqy : Function.Injective qy := by
        intro a b hab; dsimp only [qy] at hab
        split_ifs at hab with ha0 hb0 hb0
        · exact Fin.ext (by omega)
        · have := congrArg Fin.val (hcy hab); dsimp only at this; have := b.isLt; omega
        · have := congrArg Fin.val (hcy hab); dsimp only at this; have := a.isLt; omega
        · have := congrArg Fin.val (hcy hab); dsimp only at this; have := a.isLt; have := b.isLt; exact Fin.ext (by omega)
      have hqL : ∀ i : Fin (s + 1), R (qx ⟨i.val, by omega⟩) (qy i) := by
        intro i; dsimp only [qx, qy]
        by_cases h0 : i.val = 0
        · rw [dite_eq_left h0, dite_eq_left h0]
          have hm' : m = ⟨0, by omega⟩ := Fin.ext hm0; rw [← hm']; exact hRw
        · rw [dite_eq_right h0, dite_eq_right h0]
          by_cases h1 : i.val = 1
          · rw [dite_eq_left h1]
            have hstep := (hcyc ⟨s, Nat.lt_succ_self s⟩).2
            have hmod : (s + 1) % (s + 1) = 0 := Nat.mod_self _
            have hidx : (⟨(s + 1) % (s + 1), Nat.mod_lt _ (by omega)⟩ : Fin (s + 1)) = ⟨0, by omega⟩ :=
              Fin.ext (by dsimp only; exact hmod)
            rw [hidx] at hstep
            convert hstep using 2 <;> exact Fin.ext (by dsimp only; omega)
          · rw [dite_eq_right h1]
            have hstep := (hcyc ⟨s + 1 - i.val, by omega⟩).2
            have hmod : (s + 1 - i.val + 1) % (s + 1) = s + 2 - i.val := by
              rw [Nat.mod_eq_of_lt (by omega)]; omega
            have hidx : (⟨(s + 1 - i.val + 1) % (s + 1), Nat.mod_lt _ (by omega)⟩ : Fin (s + 1)) =
                ⟨s + 2 - i.val, by omega⟩ := Fin.ext (by dsimp only; exact hmod)
            rw [hidx] at hstep; exact hstep
      have hqR : ∀ i : Fin (s + 1), R (qx ⟨i.val + 1, by omega⟩) (qy i) := by
        intro i; dsimp only [qx, qy]
        by_cases h0 : i.val = 0
        · rw [dite_eq_right (by omega), dite_eq_left (by omega), dite_eq_left h0]; exact (hcyc ⟨0, by omega⟩).1
        · rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right h0]
          have hstep := (hcyc ⟨s + 1 - i.val, by omega⟩).1
          convert hstep using 2 <;> exact Fin.ext (by dsimp only; omega)
      refine ⟨⟨qx, qy, hqx, hqy, hqL, hqR⟩, ⟨⟨1, by omega⟩, by simp, by dsimp only; omega, by simp [qx]⟩, fun i => by
        dsimp only [qx]; split_ifs <;> [exact Or.inl rfl; exact Or.inr ⟨_, rfl⟩; exact Or.inr ⟨_, rfl⟩]⟩
    · -- `m.val ≥ 1`: path `r - cy m - cx (m+1) - cy (m+1) - ... - cx 0 - ... - cx m`!
      -- Notice `cx 0` appears at index `k = s + 1 - m` (`1 ≤ k ≤ s`, strictly internal!)!
      let qx : Fin (s + 2) → α := fun i =>
        if h0 : i.val = 0 then r
        else cx ⟨(m.val + i.val) % (s + 1), Nat.mod_lt _ (by omega)⟩
      let qy : Fin (s + 1) → β := fun i =>
        cy ⟨(m.val + i.val) % (s + 1), Nat.mod_lt _ (by omega)⟩
      have hqx : Function.Injective qx := by
        intro a b hab; dsimp only [qx] at hab
        split_ifs at hab with ha0 hb0 hb0
        · exact Fin.ext (by omega)
        · exact (hr _ hab.symm).elim
        · exact (hr _ hab).elim
        · have ha := a.isLt; have hb := b.isLt
          have h1 : (⟨a.val - 1, by omega⟩ : Fin (s + 1)) = ⟨b.val - 1, by omega⟩ :=
            fin_add_mod_inj (s + 1) (m.val + 1) (by omega) (by
              apply Fin.ext; dsimp only
              have hv := congrArg Fin.val (hcx hab); dsimp only at hv
              rwa [show m.val + 1 + (a.val - 1) = m.val + a.val by omega,
                   show m.val + 1 + (b.val - 1) = m.val + b.val by omega])
          have hv := congrArg Fin.val h1; dsimp only at hv; exact Fin.ext (by omega)
      have hqy : Function.Injective qy := hcy.comp (fin_add_mod_inj (s + 1) m.val (by omega))
      have hqL : ∀ i : Fin (s + 1), R (qx ⟨i.val, by omega⟩) (qy i) := by
        intro i; dsimp only [qx, qy]
        by_cases h0 : i.val = 0
        · rw [dite_eq_left h0]
          have h1 : (⟨(m.val + i.val) % (s + 1), Nat.mod_lt _ (by omega)⟩ : Fin (s + 1)) = m := by
            apply Fin.ext; dsimp only; rw [h0, Nat.add_zero, Nat.mod_eq_of_lt m.isLt]
          rw [h1]; exact hRw
        · rw [dite_eq_right h0]; exact (hcyc ⟨(m.val + i.val) % (s + 1), Nat.mod_lt _ (by omega)⟩).1
      have hqR : ∀ i : Fin (s + 1), R (qx ⟨i.val + 1, by omega⟩) (qy i) := by
        intro i; dsimp only [qx, qy]
        rw [dite_eq_right (by omega)]
        have hstep := (hcyc ⟨(m.val + i.val) % (s + 1), Nat.mod_lt _ (by omega)⟩).2
        have hidx : (⟨((m.val + i.val) % (s + 1) + 1) % (s + 1), Nat.mod_lt _ (by omega)⟩ : Fin (s + 1)) =
            ⟨(m.val + (i.val + 1)) % (s + 1), Nat.mod_lt _ (by omega)⟩ := by
          apply Fin.ext; dsimp only; rw [Nat.mod_add_mod, Nat.add_assoc]
        rw [hidx] at hstep; exact hstep
      have hk_in : 0 < s + 1 - m.val ∧ s + 1 - m.val < s + 1 := by have := m.isLt; omega
      refine ⟨⟨qx, qy, hqx, hqy, hqL, hqR⟩, ⟨⟨s + 1 - m.val, by omega⟩, hk_in.1, hk_in.2, ?_⟩, fun i => by
        dsimp only [qx]; split_ifs <;> [exact Or.inl rfl; exact Or.inr ⟨_, rfl⟩]⟩
      dsimp only [qx]; rw [dite_eq_right (by omega)]; congr 1; apply Fin.ext; dsimp only
      have := m.isLt; rw [show m.val + (s + 1 - m.val) = s + 1 by omega, Nat.mod_self]
  · -- Case 2: `w ∉ Im(cy)`: delete `cy (j0 - 1)` if `j0 ≥ 2` or `cy 1` if `j0 = 1`, and prepend `r - w - cx j0`!
    push Not at hon
    by_cases hj1 : j0.val = 1
    · -- `j0 = 1`, delete `cy 1` (between `cx 1` and `cx 2`), walk `r - w - cx 1 - cy 0 - cx 0 - cy s - cx s - ... - cx 2`!
      -- `cx 0` sits at index 2 (`0 < 2 < s + 1` since `s ≥ 2`)!
      let qx : Fin (s + 2) → α := fun i =>
        if h0 : i.val = 0 then r
        else cx ⟨(s + 3 - i.val) % (s + 1), Nat.mod_lt _ (by omega)⟩
      let qy : Fin (s + 1) → β := fun i =>
        if h0 : i.val = 0 then w
        else cy ⟨(s + 2 - i.val) % (s + 1), Nat.mod_lt _ (by omega)⟩
      have hqx : Function.Injective qx := by
        intro a b hab; dsimp only [qx] at hab
        split_ifs at hab with ha0 hb0 hb0
        · exact Fin.ext (by omega)
        · exact (hr _ hab.symm).elim
        · exact (hr _ hab).elim
        · have ha := a.isLt; have hb := b.isLt
          have h1 : (⟨a.val - 1, by omega⟩ : Fin (s + 1)) = ⟨b.val - 1, by omega⟩ :=
            fin_sub_mod_inj (s + 1) (s + 2) (by omega) (by omega) (by
              apply Fin.ext; dsimp only
              have hv := congrArg Fin.val (hcx hab); dsimp only at hv
              rwa [show s + 2 - (a.val - 1) = s + 3 - a.val by omega,
                   show s + 2 - (b.val - 1) = s + 3 - b.val by omega])
          have hv := congrArg Fin.val h1; dsimp only at hv; exact Fin.ext (by omega)
      have hqy : Function.Injective qy := by
        intro a b hab; dsimp only [qy] at hab
        split_ifs at hab with ha0 hb0 hb0
        · exact Fin.ext (by omega)
        · exact (hon _ hab.symm).elim
        · exact (hon _ hab).elim
        · exact fin_sub_mod_inj (s + 1) (s + 2) (by omega) (by omega)
            (Fin.ext (congrArg Fin.val (hcy hab)))
      have hqL : ∀ i : Fin (s + 1), R (qx ⟨i.val, by omega⟩) (qy i) := by
        intro i; dsimp only [qx, qy]
        by_cases h0 : i.val = 0
        · rw [dite_eq_left h0, dite_eq_left h0]; exact hRw
        · rw [dite_eq_right h0, dite_eq_right h0]
          have hstep := (hcyc ⟨(s + 2 - i.val) % (s + 1), Nat.mod_lt _ (by omega)⟩).2
          have hidx : (⟨((s + 2 - i.val) % (s + 1) + 1) % (s + 1), Nat.mod_lt _ (by omega)⟩ : Fin (s + 1)) =
              ⟨(s + 3 - i.val) % (s + 1), Nat.mod_lt _ (by omega)⟩ := by
            apply Fin.ext; dsimp only; rw [Nat.mod_add_mod]; congr 1; have := i.isLt; omega
          rw [hidx] at hstep; exact hstep
      have hqR : ∀ i : Fin (s + 1), R (qx ⟨i.val + 1, by omega⟩) (qy i) := by
        intro i; dsimp only [qx, qy]
        by_cases h0 : i.val = 0
        · rw [dite_eq_right (by omega), dite_eq_left h0]
          have hidx : (⟨(s + 3 - (i.val + 1)) % (s + 1), Nat.mod_lt _ (by omega)⟩ : Fin (s + 1)) = j0 := by
            apply Fin.ext; dsimp only
            rw [h0, hj1, show s + 3 - 1 = 1 + (s + 1) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hidx]; exact hCw
        · rw [dite_eq_right (by omega), dite_eq_right h0]
          have hstep := (hcyc ⟨(s + 2 - i.val) % (s + 1), Nat.mod_lt _ (by omega)⟩).1
          convert hstep using 2 <;> exact Fin.ext (by dsimp only; congr 1; omega)
      refine ⟨⟨qx, qy, hqx, hqy, hqL, hqR⟩, ⟨⟨2, by omega⟩, by simp, by dsimp only; omega, ?_⟩, fun i => by
        dsimp only [qx]; split_ifs <;> [exact Or.inl rfl; exact Or.inr ⟨_, rfl⟩]⟩
      dsimp only [qx]; rw [dite_eq_right (by simp)]; congr 1; apply Fin.ext; dsimp only
      rw [show s + 3 - 2 = s + 1 by omega, Nat.mod_self]
    · -- `j0 ≥ 2`: delete `cy (j0 - 1)`, walk `r - w - cx j0 - cy j0 - ... - cx 0 - ... - cx (j0 - 1)`!
      -- `cx 0` sits at index `s + 2 - j0` (`2 ≤ s + 2 - j0 ≤ s`, strictly internal!)!
      let qx : Fin (s + 2) → α := fun i =>
        if h0 : i.val = 0 then r
        else cx ⟨(j0.val + i.val - 1) % (s + 1), Nat.mod_lt _ (by omega)⟩
      let qy : Fin (s + 1) → β := fun i =>
        if h0 : i.val = 0 then w
        else cy ⟨(j0.val + i.val - 1) % (s + 1), Nat.mod_lt _ (by omega)⟩
      have hqx : Function.Injective qx := by
        intro a b hab; dsimp only [qx] at hab
        split_ifs at hab with ha0 hb0 hb0
        · exact Fin.ext (by omega)
        · exact (hr _ hab.symm).elim
        · exact (hr _ hab).elim
        · have ha := a.isLt; have hb := b.isLt
          have h1 : (⟨a.val - 1, by omega⟩ : Fin (s + 1)) = ⟨b.val - 1, by omega⟩ :=
            fin_add_mod_inj (s + 1) j0.val (by omega) (by
              apply Fin.ext; dsimp only
              have hv := congrArg Fin.val (hcx hab); dsimp only at hv
              rwa [show j0.val + (a.val - 1) = j0.val + a.val - 1 by omega,
                   show j0.val + (b.val - 1) = j0.val + b.val - 1 by omega])
          have hv := congrArg Fin.val h1; dsimp only at hv; exact Fin.ext (by omega)
      have hqy : Function.Injective qy := by
        intro a b hab; dsimp only [qy] at hab
        split_ifs at hab with ha0 hb0 hb0
        · exact Fin.ext (by omega)
        · exact (hon _ hab.symm).elim
        · exact (hon _ hab).elim
        · exact fin_add_mod_inj (s + 1) (j0.val - 1) (by omega) (by
            apply Fin.ext; dsimp only
            have hv := congrArg Fin.val (hcy hab); dsimp only at hv
            rwa [show j0.val - 1 + a.val = j0.val + a.val - 1 by omega,
                 show j0.val - 1 + b.val = j0.val + b.val - 1 by omega])
      have hqL : ∀ i : Fin (s + 1), R (qx ⟨i.val, by omega⟩) (qy i) := by
        intro i; dsimp only [qx, qy]
        by_cases h0 : i.val = 0
        · rw [dite_eq_left h0, dite_eq_left h0]; exact hRw
        · rw [dite_eq_right h0, dite_eq_right h0]; exact (hcyc ⟨(j0.val + i.val - 1) % (s + 1), Nat.mod_lt _ (by omega)⟩).1
      have hqR : ∀ i : Fin (s + 1), R (qx ⟨i.val + 1, by omega⟩) (qy i) := by
        intro i; dsimp only [qx, qy]
        by_cases h0 : i.val = 0
        · rw [dite_eq_right (by omega), dite_eq_left h0]
          have hidx : (⟨(j0.val + (i.val + 1) - 1) % (s + 1), Nat.mod_lt _ (by omega)⟩ : Fin (s + 1)) = j0 := by
            apply Fin.ext; dsimp only; rw [h0, show j0.val + 1 - 1 = j0.val by omega, Nat.mod_eq_of_lt j0.isLt]
          rw [hidx]; exact hCw
        · rw [dite_eq_right (by omega), dite_eq_right h0]
          have hstep := (hcyc ⟨(j0.val + i.val - 1) % (s + 1), Nat.mod_lt _ (by omega)⟩).2
          have hidx : (⟨((j0.val + i.val - 1) % (s + 1) + 1) % (s + 1), Nat.mod_lt _ (by omega)⟩ : Fin (s + 1)) =
              ⟨(j0.val + (i.val + 1) - 1) % (s + 1), Nat.mod_lt _ (by omega)⟩ := by
            apply Fin.ext; dsimp only; rw [Nat.mod_add_mod]; congr 1; omega
          rw [hidx] at hstep; exact hstep
      have hk_in : 0 < s + 2 - j0.val ∧ s + 2 - j0.val < s + 1 := by have := j0.isLt; omega
      refine ⟨⟨qx, qy, hqx, hqy, hqL, hqR⟩, ⟨⟨s + 2 - j0.val, by omega⟩, hk_in.1, hk_in.2, ?_⟩, fun i => by
        dsimp only [qx]; split_ifs <;> [exact Or.inl rfl; exact Or.inr ⟨_, rfl⟩]⟩
      dsimp only [qx]; rw [dite_eq_right (by omega)]; congr 1; apply Fin.ext; dsimp only
      have := j0.isLt; rw [show j0.val + (s + 2 - j0.val) - 1 = s + 1 by omega, Nat.mod_self]

/-- **Core Disjointness & Sum Inequality on a Longest `AltPath6 R s` (`|β| = 13`):**
    If every pair `i ∈ D, j ∈ E` (`i < j`) has disjoint exterior sets, then `A`, `B`, and
    `{apExt R P (P.x i) | i ∈ D ∩ E}` are pairwise disjoint inside `univ \ apI P` (size `13 - s`)! -/
lemma ap_sum_ext_le [Fintype β] [DecidableEq α] [DecidableEq β]
    (hB13 : Fintype.card β = 13)
    {R : α → β → Prop} [DecidableRel R] {s : ℕ} (hs1 : 1 ≤ s) (hs5 : s ≤ 5)
    (P : AltPath6 R s)
    (hdisj : ∀ i ∈ apD R P, ∀ j ∈ apE R P, i.val < j.val →
      Disjoint (apExt R P (P.x i)) (apExt R P (P.x j))) :
    (apExt R P (P.x ⟨0, Nat.zero_lt_succ s⟩)).card +
    (apExt R P (P.x ⟨s, Nat.lt_succ_self s⟩)).card +
    ∑ i ∈ apD R P ∩ apE R P, (apExt R P (P.x i)).card ≤ 13 - s := by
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
  have hM_in : ∀ i ∈ M, 0 < i.val ∧ i.val < s := by
    intro i hi
    obtain ⟨hiD, hiE⟩ := mem_inter.mp hi
    exact ⟨(mem_filter.mp hiE).2.1, (mem_filter.mp hiD).2.1⟩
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
  have hsub : A ∪ B ∪ M.biUnion (fun i => apExt R P (P.x i)) ⊆ univ \ apI P := by
    refine union_subset (union_subset (filter_subset _ _) (filter_subset _ _)) ?_
    rw [biUnion_subset]; intro i _; exact filter_subset _ _
  have hc := card_le_card hsub
  rw [card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hAM, hBM⟩),
      card_union_of_disjoint hAB, card_biUnion hMpair,
      card_sdiff_of_subset (subset_univ _), card_univ, hB13, apI_card] at hc
  exact hc

/-- Rotate a `HasBipCycle` on `Option α × β` (`|α| = 5`, `none` restricted to `S`) so `none` sits
    at index `5`, yielding `EndAdj F u v` for two distinct labels `u, v ∈ S`! -/
lemma endAdj_of_option_cycle [Fintype α] [DecidableEq α] [DecidableEq β]
    (hA5 : Fintype.card α = 5) (F : α → Finset β) (S : Finset β)
    (hcyc : HasBipCycle (fun (a : Option α) (b : β) =>
      match a with | none => b ∈ S | some i => b ∈ F i) 6) :
    ∃ u ∈ S, ∃ v ∈ S, EndAdj F u v := by
  classical
  obtain ⟨xs, ys, hxs, hys, hadj⟩ := hcyc
  have hcardO : Fintype.card (Option α) = 6 := by rw [Fintype.card_option, hA5]
  have hxs_surj : Function.Surjective xs :=
    (Finite.injective_iff_surjective_of_equiv ((Fintype.equivFinOfCardEq hcardO).symm)).mp hxs
  obtain ⟨k0, hk0⟩ := hxs_surj none
  let shift (r : Fin 6) : Fin 6 := ⟨(k0.val + 1 + r.val) % 6, Nat.mod_lt _ (by decide)⟩
  have hshift_inj : Function.Injective shift := by
    intro a b hab
    have h1 := congrArg Fin.val hab; dsimp only [shift] at h1
    have ha := a.isLt; have hb := b.isLt; have hk := k0.isLt
    fin_cases a <;> fin_cases b <;> fin_cases k0 <;> simp_all
  have hshift_5 : shift ⟨5, by decide⟩ = k0 := by
    apply Fin.ext; dsimp only [shift]; fin_cases k0 <;> decide
  have hshift_next : ∀ r : Fin 6,
      (⟨((shift r).val + 1) % 6, Nat.mod_lt _ (by decide)⟩ : Fin 6) =
      shift ⟨(r.val + 1) % 6, Nat.mod_lt _ (by decide)⟩ := by
    intro r; apply Fin.ext; dsimp only [shift]; rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
  have hne_none : ∀ r : Fin 5, xs (shift ⟨r.val, by omega⟩) ≠ none := by
    intro r heq
    have h1 := hshift_inj (hxs (heq.trans (hk0.symm.trans (congrArg xs hshift_5.symm))))
    have := congrArg Fin.val h1; dsimp only at this; omega
  let xs' : Fin 5 → α := fun r =>
    match h : xs (shift ⟨r.val, by omega⟩) with
    | some i => i
    | none => (hne_none r h).elim
  let ys' : Fin 6 → β := fun r => ys (shift ⟨(r.val + 5) % 6, Nat.mod_lt _ (by decide)⟩)
  have hxs'_eq : ∀ r : Fin 5, xs (shift ⟨r.val, by omega⟩) = some (xs' r) := fun r => by
    dsimp only [xs']; split
    · exact ‹_›
    · exact (hne_none r ‹_›).elim
  have hxs'_inj : Function.Injective xs' := by
    intro a b hab
    have ha := hxs'_eq a; have hb := hxs'_eq b; rw [hab] at ha
    have h1 := congrArg Fin.val (hshift_inj (hxs (ha.trans hb.symm))); dsimp only at h1; exact Fin.ext h1
  have hys'_inj : Function.Injective ys' := by
    intro a b hab
    have h1 := congrArg Fin.val (hshift_inj (hys hab)); dsimp only at h1
    fin_cases a <;> fin_cases b <;> simp_all
  have huS : ys' ⟨0, by decide⟩ ∈ S := by
    have h := (hadj k0).1; rw [hk0] at h
    have heq : ys' ⟨0, by decide⟩ = ys k0 := by dsimp only [ys']; exact congrArg ys hshift_5
    rw [heq]; exact h
  have hvS : ys' ⟨5, by decide⟩ ∈ S := by
    have hidx : (⟨((shift ⟨4, by decide⟩).val + 1) % 6, Nat.mod_lt _ (by decide)⟩ : Fin 6) = k0 := by
      rw [hshift_next]; exact hshift_5
    have h := (hadj (shift ⟨4, by decide⟩)).2; rw [hidx, hk0] at h
    have heq : ys' ⟨5, by decide⟩ = ys (shift ⟨4, by decide⟩) := rfl
    rw [heq]; exact h
  refine ⟨ys' ⟨0, by decide⟩, huS, ys' ⟨5, by decide⟩, hvS, fun heq => by
      have := congrArg Fin.val (hys'_inj heq); dsimp only at this; omega, ?_⟩
  refine ⟨fun r => xs' ⟨r.val, by omega⟩, fun r => ys' ⟨r.val, by omega⟩,
    fun a b h => Fin.ext (by have := congrArg Fin.val (hxs'_inj h); dsimp only at this; exact this),
    fun a b h => Fin.ext (by have := congrArg Fin.val (hys'_inj h); dsimp only at this; exact this),
    rfl,
    congrArg ys' (Fin.ext (by dsimp only; omega)), ?_⟩
  intro r
  have hr_eq := hxs'_eq ⟨r.val, by omega⟩
  have hstep1 := (hadj (shift ⟨(r.val + 5) % 6, Nat.mod_lt _ (by decide)⟩)).2
  have hnext_eq : (⟨((shift ⟨(r.val + 5) % 6, Nat.mod_lt _ (by decide)⟩).val + 1) % 6,
      Nat.mod_lt _ (by decide)⟩ : Fin 6) = shift ⟨r.val, by omega⟩ := by
    rw [hshift_next]; congr 1; apply Fin.ext; dsimp only
    have hr := r.isLt; rw [Nat.mod_add_mod, show r.val + 5 + 1 = r.val + 6 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  rw [hnext_eq, hr_eq] at hstep1
  have hstep2 := (hadj (shift ⟨r.val, by omega⟩)).1
  rw [hr_eq] at hstep2
  have h2 : ys' ⟨r.val + 1, by omega⟩ = ys (shift ⟨r.val, by omega⟩) := by
    dsimp only [ys']; congr 2; apply Fin.ext; dsimp only
    have hr := r.isLt; rw [show r.val + 1 + 5 = r.val + 6 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  exact ⟨hstep1, by dsimp only; rw [h2]; exact hstep2⟩

/-- On a maximum-length `AltPath6` (`2 ≤ s ≤ 5`) on `Option α × β` (`|α| = 5, |β| = 13`, ordinary
    degrees `≥ 7`, no `C_{12}`) with `none` strictly internal, NO permutation of its rows can close
    via an exterior label! -/
lemma max_good_path_no_close [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (hA5 : Fintype.card α = 5) (hB13 : Fintype.card β = 13)
    {R' : Option α → β → Prop} [DecidableRel R']
    (hdeg7 : ∀ i : α, 7 ≤ (univ.filter (R' (some i))).card)
    (hnoC12 : ¬ HasBipCycle R' 6)
    {s : ℕ} (hs2 : 2 ≤ s) (hs5 : s ≤ 5)
    (P : AltPath6 R' s)
    (hnone_in : ∃ k : Fin (s + 1), 0 < k.val ∧ k.val < s ∧ P.x k = none)
    (hmax : ¬ ∃ Q : AltPath6 R' (s + 1), ∃ k : Fin (s + 2), 0 < k.val ∧ k.val < s + 1 ∧ Q.x k = none) :
    ∀ Q : AltPath6 R' s, (∀ i, ∃ k, Q.x i = P.x k) →
      ∀ w ∉ apI Q, R' (Q.x ⟨0, Nat.zero_lt_succ s⟩) w → R' (Q.x ⟨s, Nat.lt_succ_self s⟩) w → False := by
  intro Q hQsub w hwI h0 hs
  by_cases hs5eq : s = 5
  · subst hs5eq; exact hnoC12 (apClose Q hwI h0 hs)
  · -- `2 ≤ s ≤ 4`: close `Q` with explicit `cx = Q.x`, rotate so `none` sits at `0`, extend with a fresh row!
    let cy : Fin (s + 1) → β := fun r => if hr : r.val < s then Q.y ⟨r.val, hr⟩ else w
    have hcy : Function.Injective cy := by
      intro a b hab; dsimp only [cy] at hab; split_ifs at hab with ha hb hb
      · have hv := congrArg Fin.val (Q.hy hab); dsimp only at hv; exact Fin.ext hv
      · exact (hwI (mem_image.mpr ⟨_, mem_univ _, hab⟩)).elim
      · exact (hwI (mem_image.mpr ⟨_, mem_univ _, hab.symm⟩)).elim
      · have := a.isLt; have := b.isLt; exact Fin.ext (by omega)
    have hadj : ∀ r : Fin (s + 1), R' (Q.x r) (cy r) ∧
        R' (Q.x ⟨(r.val + 1) % (s + 1), Nat.mod_lt _ (by omega)⟩) (cy r) := by
      intro r; dsimp only [cy]; have hr := r.isLt
      by_cases hlt : r.val < s
      · rw [dite_eq_left hlt]
        have hmod : (r.val + 1) % (s + 1) = r.val + 1 := Nat.mod_eq_of_lt (by omega)
        have hx2 : Q.x ⟨(r.val + 1) % (s + 1), Nat.mod_lt _ (by omega)⟩ = Q.x ⟨r.val + 1, by omega⟩ :=
          congrArg Q.x (Fin.ext (by dsimp only; exact hmod))
        rw [hx2]; exact ⟨Q.hL ⟨r.val, hlt⟩, Q.hR ⟨r.val, hlt⟩⟩
      · rw [dite_eq_right hlt]
        have hreq : r = ⟨s, Nat.lt_succ_self s⟩ := Fin.ext (by dsimp only; omega)
        have hmod : (r.val + 1) % (s + 1) = 0 := by rw [show r.val + 1 = s + 1 by omega, Nat.mod_self]
        have hx2 : Q.x ⟨(r.val + 1) % (s + 1), Nat.mod_lt _ (by omega)⟩ = Q.x ⟨0, Nat.zero_lt_succ s⟩ :=
          congrArg Q.x (Fin.ext (by dsimp only; exact hmod))
        rw [hx2, hreq]; exact ⟨hs, h0⟩
    have hnone_Q : ∃ k0 : Fin (s + 1), Q.x k0 = none := by
      obtain ⟨kp, _, _, hkp⟩ := hnone_in
      have hcard_eq : (univ.image Q.x).card = (univ.image P.x).card := by
        rw [card_image_of_injective _ Q.hx, card_image_of_injective _ P.hx]
      have hsub_im : univ.image Q.x ⊆ univ.image P.x := by
        intro a ha; obtain ⟨i, _, rfl⟩ := mem_image.mp ha
        obtain ⟨k, hk⟩ := hQsub i; exact mem_image.mpr ⟨k, mem_univ _, hk.symm⟩
      have heq_im := eq_of_subset_of_card_le hsub_im (le_of_eq hcard_eq.symm)
      have hmem : none ∈ univ.image Q.x := by rw [heq_im]; exact mem_image.mpr ⟨kp, mem_univ _, hkp⟩
      obtain ⟨k0, _, hk0⟩ := mem_image.mp hmem
      exact ⟨k0, hk0⟩
    obtain ⟨k0, hk0⟩ := hnone_Q
    let rotX : Fin (s + 1) → Option α := fun i => Q.x ⟨(k0.val + i.val) % (s + 1), Nat.mod_lt _ (by omega)⟩
    let rotY : Fin (s + 1) → β := fun i => cy ⟨(k0.val + i.val) % (s + 1), Nat.mod_lt _ (by omega)⟩
    have hrotX_inj : Function.Injective rotX := Q.hx.comp (fin_add_mod_inj (s + 1) k0.val (by omega))
    have hrotY_inj : Function.Injective rotY := hcy.comp (fin_add_mod_inj (s + 1) k0.val (by omega))
    have hrot0 : rotX ⟨0, by omega⟩ = none := by
      dsimp only [rotX]; convert hk0 using 2 <;> exact Fin.ext (by dsimp only; rw [Nat.add_zero, Nat.mod_eq_of_lt k0.isLt])
    have hrot_cyc : ∀ i : Fin (s + 1), R' (rotX i) (rotY i) ∧
        R' (rotX ⟨(i.val + 1) % (s + 1), Nat.mod_lt _ (by omega)⟩) (rotY i) := by
      intro i; dsimp only [rotX, rotY]
      have hstep := hadj ⟨(k0.val + i.val) % (s + 1), Nat.mod_lt _ (by omega)⟩
      have hidx : (⟨((k0.val + i.val) % (s + 1) + 1) % (s + 1), Nat.mod_lt _ (by omega)⟩ : Fin (s + 1)) =
          ⟨(k0.val + (i.val + 1) % (s + 1)) % (s + 1), Nat.mod_lt _ (by omega)⟩ := by
        apply Fin.ext; dsimp only; rw [Nat.mod_add_mod, Nat.add_mod_mod]; congr 1
      rw [hidx] at hstep; exact hstep
    have hfresh : ∃ r : Option α, r ∉ univ.image rotX := by
      have hlt : (univ.image rotX).card < (univ : Finset (Option α)).card := by
        rw [card_image_of_injective _ hrotX_inj, card_univ, Fintype.card_fin, card_univ, Fintype.card_option, hA5]; omega
      obtain ⟨r, _, hr⟩ := exists_mem_notMem_of_card_lt_card hlt
      exact ⟨r, hr⟩
    obtain ⟨r, hrNot⟩ := hfresh
    have hr_some : ∃ r0 : α, r = some r0 := by
      cases r with
      | none => exact (hrNot (mem_image.mpr ⟨⟨0, by omega⟩, mem_univ _, hrot0⟩)).elim
      | some r0 => exact ⟨r0, rfl⟩
    obtain ⟨r0, rfl⟩ := hr_some
    have hc1_some : ∃ c1 : α, rotX ⟨1, by omega⟩ = some c1 := by
      cases h1 : rotX ⟨1, by omega⟩ with
      | none =>
          have := hrotX_inj (h1.trans hrot0.symm)
          have := congrArg Fin.val this; dsimp only at this; omega
      | some c1 => exact ⟨c1, rfl⟩
    obtain ⟨c1, hc1⟩ := hc1_some
    have hinter : ((univ.filter (R' (some r0))) ∩ (univ.filter (R' (some c1)))).Nonempty := by
      rw [← card_pos]
      have h1 := hdeg7 r0; have h2 := hdeg7 c1
      have hun : ((univ.filter (R' (some r0))) ∪ (univ.filter (R' (some c1)))).card ≤ 13 := by
        calc _ ≤ (univ : Finset β).card := card_le_univ _
          _ = 13 := by rw [card_univ, hB13]
      have hci := card_union_add_card_inter (univ.filter (R' (some r0))) (univ.filter (R' (some c1)))
      omega
    obtain ⟨w0, hw0⟩ := hinter
    obtain ⟨hRw0, hCw0⟩ := mem_inter.mp hw0
    obtain ⟨Q', ⟨k', hk1, hk2, hkEq⟩, _⟩ := extend_cycle_with_fresh hs2 rotX rotY
      hrotX_inj hrotY_inj hrot_cyc
      (fun i heq => hrNot (mem_image.mpr ⟨i, mem_univ _, heq⟩))
      (j0 := ⟨1, by omega⟩) (by simp)
      (mem_filter.mp hRw0).2 (hc1 ▸ (mem_filter.mp hCw0).2)
    exact hmax ⟨Q', k', hk1, hk2, hkEq.trans hrot0⟩

/-- **Second Observation of §4.2.1 (`deg8_endAdj_5_13`):**
    With `5` rows of degree `≥ 8` on `13` labels, ANY two distinct labels `u ≠ v` having distinct
    representatives `i1 ≠ i2` (`u ∈ F i1`, `v ∈ F i2`) are joined by a 10-path (`EndAdj F u v`)! -/
theorem deg8_endAdj_5_13 [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (hA5 : Fintype.card α = 5) (hB13 : Fintype.card β = 13)
    (F : α → Finset β) (hdeg8 : ∀ i : α, 8 ≤ (F i).card)
    {u v : β} (huv : u ≠ v) {i1 i2 : α} (hi12 : i1 ≠ i2) (hu : u ∈ F i1) (hv : v ∈ F i2) :
    EndAdj F u v := by
  classical
  by_contra hnoEnd
  let R' : Option α → β → Prop := fun a b =>
    match a with
    | none => b ∈ ({u, v} : Finset β)
    | some i => b ∈ F i
  let : DecidableRel R' := fun a b =>
    match a with
    | none => inferInstanceAs (Decidable (b ∈ ({u, v} : Finset β)))
    | some i => inferInstanceAs (Decidable (b ∈ F i))
  have hnoC12 : ¬ HasBipCycle R' 6 := by
    intro hcyc
    obtain ⟨a, ha, b, hb, hE⟩ := endAdj_of_option_cycle hA5 F {u, v} hcyc
    simp only [mem_insert, mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact hE.1 rfl
    · exact hnoEnd hE
    · exact hnoEnd (endAdj_symm hE)
    · exact hE.1 rfl
  -- Initial path at `s = 2`: `some i1 - u - none - v - some i2`.
  have hex2 : ∃ P : AltPath6 R' 2, ∃ k : Fin 3, 0 < k.val ∧ k.val < 2 ∧ P.x k = none := by
    let px : Fin 3 → Option α := fun i =>
      if i.val = 0 then some i1 else if i.val = 1 then none else some i2
    let py : Fin 2 → β := fun i => if i.val = 0 then u else v
    refine ⟨⟨px, py, ?_, ?_, ?_, ?_⟩, ⟨1, by decide⟩, by decide, by decide, rfl⟩
    · intro a b hab; fin_cases a <;> fin_cases b <;> simp [px] at hab ⊢
      · exact (hi12 hab).elim
      · exact (hi12 hab.symm).elim
    · intro a b hab; fin_cases a <;> fin_cases b <;> simp [py] at hab ⊢
      · exact (huv hab).elim
      · exact (huv hab.symm).elim
    · intro r; fin_cases r
      · exact hu
      · exact mem_insert_of_mem (mem_singleton_self _)
    · intro r; fin_cases r
      · exact mem_insert_self _ _
      · exact hv
  let Sset := (Finset.range 6).filter fun s => 2 ≤ s ∧
    ∃ P : AltPath6 R' s, ∃ k : Fin (s + 1), 0 < k.val ∧ k.val < s ∧ P.x k = none
  have h2S : 2 ∈ Sset := mem_filter.mpr ⟨mem_range.mpr (by decide), le_refl _, hex2⟩
  obtain ⟨s, hs_eq, hs_mem⟩ : ∃ s, s = Sset.max' ⟨2, h2S⟩ ∧ s ∈ Sset := ⟨_, rfl, max'_mem Sset ⟨2, h2S⟩⟩
  obtain ⟨hs_lt, hs2, P, k0, hk1, hk2, hknone⟩ := mem_filter.mp hs_mem
  have hs5 : s ≤ 5 := by have := mem_range.mp hs_lt; omega
  have hmax : ¬ ∃ Q : AltPath6 R' (s + 1), ∃ k : Fin (s + 2), 0 < k.val ∧ k.val < s + 1 ∧ Q.x k = none := by
    intro hnext
    by_cases hlt : s + 1 < 6
    · have hmem : s + 1 ∈ Sset := mem_filter.mpr ⟨mem_range.mpr hlt, by omega, hnext⟩
      have := le_max' Sset (s + 1) hmem; omega
    · obtain ⟨Q, _⟩ := hnext
      have hc := Fintype.card_le_of_injective Q.x Q.hx
      rw [Fintype.card_fin, Fintype.card_option, hA5] at hc; omega
  have hF_card : ∀ i : α, (univ.filter (R' (some i))).card = (F i).card := fun i => by
    congr 1; ext b; simp [R']
  have hdeg7 : ∀ i : α, 7 ≤ (univ.filter (R' (some i))).card := fun i => by
    rw [hF_card i]; have := hdeg8 i; omega
  have hnoClose := max_good_path_no_close (R' := R') hA5 hB13 hdeg7 hnoC12 hs2 hs5 P ⟨k0, hk1, hk2, hknone⟩ hmax
  have hsum := ap_sum_ext_le hB13 (by omega) hs5 P (fun i hi j hj hij => apDisjoint_ext P hnoClose hi hj hij)
  have h0_deg : 8 ≤ (univ.filter (R' (P.x ⟨0, Nat.zero_lt_succ s⟩))).card := by
    cases h0 : P.x ⟨0, Nat.zero_lt_succ s⟩ with
    | none => have := congrArg Fin.val (P.hx (h0.trans hknone.symm)); dsimp only at this; omega
    | some i => rw [hF_card i]; exact hdeg8 i
  have hs_deg : 8 ≤ (univ.filter (R' (P.x ⟨s, Nat.lt_succ_self s⟩))).card := by
    cases h1 : P.x ⟨s, Nat.lt_succ_self s⟩ with
    | none => have := congrArg Fin.val (P.hx (h1.trans hknone.symm)); dsimp only at this; omega
    | some i => rw [hF_card i]; exact hdeg8 i
  have hM_sum : (apD R' P ∩ apE R' P).card - 1 ≤ ∑ i ∈ apD R' P ∩ apE R' P, (apExt R' P (P.x i)).card := by
    have h1 : ((apD R' P ∩ apE R' P).erase k0).card ≤ ∑ i ∈ (apD R' P ∩ apE R' P).erase k0, (apExt R' P (P.x i)).card := by
      calc ((apD R' P ∩ apE R' P).erase k0).card
          = ∑ _i ∈ (apD R' P ∩ apE R' P).erase k0, 1 := by simp
        _ ≤ ∑ i ∈ (apD R' P ∩ apE R' P).erase k0, (apExt R' P (P.x i)).card := by
            refine sum_le_sum fun i hi => ?_
            have hne : P.x i ≠ none := fun h => (mem_erase.mp hi).1 (P.hx (h.trans hknone.symm))
            cases hxi : P.x i with
            | none => exact (hne hxi).elim
            | some a =>
                have hFi : 8 ≤ (univ.filter (R' (some a))).card := by rw [hF_card a]; exact hdeg8 a
                have hsplit : ((apI P).filter (R' (some a))).card + (apExt R' P (some a)).card =
                    (univ.filter (R' (some a))).card := by
                  have hd : Disjoint ((apI P).filter (R' (some a))) (apExt R' P (some a)) := by
                    rw [Finset.disjoint_left]; intro b ha hb
                    exact (mem_sdiff.mp (mem_filter.mp hb).1).2 (mem_filter.mp ha).1
                  rw [← card_union_of_disjoint hd]; congr 1; ext b
                  simp only [mem_union, mem_filter, apExt, mem_sdiff, mem_univ, true_and]
                  by_cases hI : b ∈ apI P <;> simp [hI]
                have hI_le : ((apI P).filter (R' (some a))).card ≤ s :=
                  (card_le_card (filter_subset _ _)).trans (le_of_eq (apI_card P))
                omega
    have h2 : ∑ i ∈ (apD R' P ∩ apE R' P).erase k0, (apExt R' P (P.x i)).card ≤
        ∑ i ∈ apD R' P ∩ apE R' P, (apExt R' P (P.x i)).card := sum_le_sum_of_subset (erase_subset _ _)
    have h3 : (apD R' P ∩ apE R' P).card - 1 ≤ ((apD R' P ∩ apE R' P).erase k0).card := by
      by_cases hk : k0 ∈ apD R' P ∩ apE R' P
      · rw [card_erase_of_mem hk]
      · rw [erase_eq_of_notMem hk]; omega
    omega
  have hD_add := apD_card_add_ext R' P
  have hE_add := apE_card_add_ext R' P
  have hci := card_union_add_card_inter (apD R' P) (apE R' P)
  have hun_le : (apD R' P ∪ apE R' P).card ≤ s + 1 := by
    calc _ ≤ (univ : Finset (Fin (s + 1))).card := card_le_univ _
      _ = s + 1 := by rw [card_univ, Fintype.card_fin]
  omega

/-- Helper for `s = 5` paths (`6` rows on `13` labels, `D ∪ E = univ`, `D ∩ E = ∅`, every row has
    degree `≥ 7` and `|A| + |B| = 8`): classifies all `6` rows into two `7`-sets meeting at `z`! -/
private lemma classify_spanning_empty_inter [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (hA6 : Fintype.card α = 6) (hB13 : Fintype.card β = 13)
    {R : α → β → Prop} [DecidableRel R]
    (hdeg7 : ∀ x : α, 7 ≤ (univ.filter (R x)).card)
    (hnoC12 : ¬ HasBipCycle R 6)
    (P : AltPath6 R 5) :
    ∃ (Y1 Y2 : Finset β) (z : β) (X1 X2 : Finset α),
      Y1.card = 6 ∧ Y2.card = 6 ∧ Disjoint Y1 Y2 ∧ z ∉ Y1 ∧ z ∉ Y2 ∧
      Disjoint X1 X2 ∧ X1 ∪ X2 = univ ∧ X1.Nonempty ∧ X2.Nonempty ∧
      (∀ x ∈ X1, univ.filter (R x) = insert z Y1) ∧
      (∀ x ∈ X2, univ.filter (R x) = insert z Y2) := by
  classical
  have hnoClose : ∀ Q : AltPath6 R 5, ∀ w ∉ apI Q,
      R (Q.x ⟨0, by decide⟩) w → R (Q.x ⟨5, by decide⟩) w → False :=
    fun Q w hw h0 h5 => hnoC12 (apClose Q hw h0 h5)
  have hdeg_ext_ge2 : ∀ (Q : AltPath6 R 5) (a : α), 2 ≤ (apExt R Q a).card := by
    intro Q a
    have hsplit : ((apI Q).filter (R a)).card + (apExt R Q a).card = (univ.filter (R a)).card := by
      have hd : Disjoint ((apI Q).filter (R a)) (apExt R Q a) := by
        rw [Finset.disjoint_left]; intro b h1 h2; exact (mem_sdiff.mp (mem_filter.mp h2).1).2 (mem_filter.mp h1).1
      rw [← card_union_of_disjoint hd]; congr 1; ext b
      simp only [mem_union, mem_filter, apExt, mem_sdiff, mem_univ, true_and]
      by_cases hI : b ∈ apI Q <;> simp [hI]
    have hI_le : ((apI Q).filter (R a)).card ≤ 5 :=
      (card_le_card (filter_subset _ _)).trans (le_of_eq (apI_card Q))
    have := hdeg7 a; omega
  -- For EVERY spanning path `Q : AltPath6 R 5`, `D ∩ E = ∅`, `D ∪ E = univ`, and `Ext(Q.x 0) ∪ Ext(Q.x 5) = univ \ apI Q`!
  have hQ_struct : ∀ Q : AltPath6 R 5,
      apD R Q ∩ apE R Q = ∅ ∧ apD R Q ∪ apE R Q = univ ∧
      Disjoint (apExt R Q (Q.x ⟨0, by decide⟩)) (apExt R Q (Q.x ⟨5, by decide⟩)) ∧
      apExt R Q (Q.x ⟨0, by decide⟩) ∪ apExt R Q (Q.x ⟨5, by decide⟩) = univ \ apI Q ∧
      (univ.filter (R (Q.x ⟨0, by decide⟩))).card = 7 ∧
      (univ.filter (R (Q.x ⟨5, by decide⟩))).card = 7 := by
    intro Q
    have hdisj : ∀ i ∈ apD R Q, ∀ j ∈ apE R Q, i.val < j.val →
        Disjoint (apExt R Q (Q.x i)) (apExt R Q (Q.x j)) :=
      fun i hi j hj hij => apDisjoint_ext Q (fun Q' _ w hw h0 h5 => hnoClose Q' w hw h0 h5) hi hj hij
    have hsum := ap_sum_ext_le hB13 (by decide) (by decide) Q hdisj
    have hM2 : 2 * (apD R Q ∩ apE R Q).card ≤ ∑ i ∈ apD R Q ∩ apE R Q, (apExt R Q (Q.x i)).card := by
      calc 2 * (apD R Q ∩ apE R Q).card = ∑ _i ∈ apD R Q ∩ apE R Q, 2 := by simp [Nat.mul_comm]
        _ ≤ _ := sum_le_sum fun i _ => hdeg_ext_ge2 Q (Q.x i)
    have hD_add := apD_card_add_ext R Q
    have hE_add := apE_card_add_ext R Q
    have hci := card_union_add_card_inter (apD R Q) (apE R Q)
    have hun_le : (apD R Q ∪ apE R Q).card ≤ 6 := by
      calc _ ≤ (univ : Finset (Fin 6)).card := card_le_univ _
        _ = 6 := by rw [card_univ, Fintype.card_fin]
    have hd0 := hdeg7 (Q.x ⟨0, by decide⟩)
    have hd5 := hdeg7 (Q.x ⟨5, by decide⟩)
    have hM0 : (apD R Q ∩ apE R Q).card = 0 := by omega
    have hun6 : (apD R Q ∪ apE R Q).card = 6 := by omega
    have h0D : (⟨0, by decide⟩ : Fin 6) ∈ apD R Q := mem_filter.mpr ⟨mem_univ _, by decide, Q.hL ⟨0, by decide⟩⟩
    have h5E : (⟨5, by decide⟩ : Fin 6) ∈ apE R Q := mem_filter.mpr ⟨mem_univ _, by decide, Q.hR ⟨4, by decide⟩⟩
    have hAB := hdisj _ h0D _ h5E (by decide)
    have hAB_sub : apExt R Q (Q.x ⟨0, by decide⟩) ∪ apExt R Q (Q.x ⟨5, by decide⟩) ⊆ univ \ apI Q :=
      union_subset (filter_subset _ _) (filter_subset _ _)
    have hAB_card : (apExt R Q (Q.x ⟨0, by decide⟩) ∪ apExt R Q (Q.x ⟨5, by decide⟩)).card = (univ \ apI Q).card := by
      rw [card_union_of_disjoint hAB, card_sdiff_of_subset (subset_univ _), card_univ, hB13, apI_card]; omega
    exact ⟨card_eq_zero.mp hM0, eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ, Fintype.card_fin]; omega),
      hAB, eq_of_subset_of_card_le hAB_sub (le_of_eq hAB_card.symm), by omega, by omega⟩
  -- For EVERY spanning path `Q` with `apI Q = apI P`, `apExt R Q = apExt R P`.
  let A := apExt R P (P.x ⟨0, by decide⟩)
  let B := apExt R P (P.x ⟨5, by decide⟩)
  -- For any `Q` with `apI Q = apI P`: `i ∈ D(Q)` implies `Ext(Q.x i) = Ext(Q.x 0)` and `j ∈ E(Q)` implies `Ext(Q.x j) = Ext(Q.x 5)`!
  have hExt_D : ∀ (Q : AltPath6 R 5) (i : Fin 6), i ∈ apD R Q →
      apExt R Q (Q.x i) = apExt R Q (Q.x ⟨0, by decide⟩) := by
    intro Q i hi
    obtain ⟨hiLt, hR0⟩ := (mem_filter.mp hi).2
    let Q' := apRevPrefix Q i hiLt hR0
    have hI : apI Q' = apI Q := apI_revPrefix Q i hiLt hR0
    have h0' : Q'.x ⟨0, by decide⟩ = Q.x i := by dsimp only [Q', apRevPrefix]; rw [dite_eq_left (Nat.zero_le _)]; exact congrArg Q.x (Fin.ext (by simp))
    have h5' : Q'.x ⟨5, by decide⟩ = Q.x ⟨5, by decide⟩ := by dsimp only [Q', apRevPrefix]; rw [dite_eq_right (by omega)]
    have hS1 := hQ_struct Q
    have hS2 := hQ_struct Q'
    have hEq1 : apExt R Q' (Q'.x ⟨0, by decide⟩) = apExt R Q (Q.x i) := by rw [h0']; simp [apExt, hI]
    have hEq2 : apExt R Q' (Q'.x ⟨5, by decide⟩) = apExt R Q (Q.x ⟨5, by decide⟩) := by rw [h5']; simp [apExt, hI]
    rw [hEq1, hEq2, hI] at hS2
    ext b
    have h1 := Finset.ext_iff.mp hS1.2.2.2.1 b
    have h2 := Finset.ext_iff.mp hS2.2.2.2.1 b
    simp only [mem_union] at h1 h2
    constructor
    · intro hb
      have hnb : b ∉ apExt R Q (Q.x ⟨5, by decide⟩) := Finset.disjoint_left.mp hS2.2.2.1 hb
      exact (h1.mpr (h2.mp (Or.inl hb))).resolve_right hnb
    · intro hb
      have hnb : b ∉ apExt R Q (Q.x ⟨5, by decide⟩) := Finset.disjoint_left.mp hS1.2.2.1 hb
      exact (h2.mpr (h1.mp (Or.inl hb))).resolve_right hnb
  have hExt_E : ∀ (Q : AltPath6 R 5) (j : Fin 6), j ∈ apE R Q →
      apExt R Q (Q.x j) = apExt R Q (Q.x ⟨5, by decide⟩) := by
    intro Q j hj
    obtain ⟨hjPos, hR5⟩ := (mem_filter.mp hj).2
    let Q' := apRevSuffix Q j hjPos hR5
    have hI : apI Q' = apI Q := apI_revSuffix Q j hjPos hR5
    have h0' : Q'.x ⟨0, by decide⟩ = Q.x ⟨0, by decide⟩ := by
      dsimp only [Q', apRevSuffix, apRev, apRevPrefix]; rw [dite_eq_right (by omega)]
    have h5' : Q'.x ⟨5, by decide⟩ = Q.x j := by
      dsimp only [Q', apRevSuffix, apRev, apRevPrefix]; rw [dite_eq_left (by omega)]
      congr 1; apply Fin.ext; dsimp only; have := j.isLt; omega
    have hS1 := hQ_struct Q
    have hS2 := hQ_struct Q'
    have hEq1 : apExt R Q' (Q'.x ⟨0, by decide⟩) = apExt R Q (Q.x ⟨0, by decide⟩) := by rw [h0']; simp [apExt, hI]
    have hEq2 : apExt R Q' (Q'.x ⟨5, by decide⟩) = apExt R Q (Q.x j) := by rw [h5']; simp [apExt, hI]
    rw [hEq1, hEq2, hI] at hS2
    ext b
    have h1 := Finset.ext_iff.mp hS1.2.2.2.1 b
    have h2 := Finset.ext_iff.mp hS2.2.2.2.1 b
    simp only [mem_union] at h1 h2
    constructor
    · intro hb
      have hna : b ∉ apExt R Q (Q.x ⟨0, by decide⟩) := Finset.disjoint_right.mp hS2.2.2.1 hb
      exact (h1.mpr (h2.mp (Or.inr hb))).resolve_left hna
    · intro hb
      have hna : b ∉ apExt R Q (Q.x ⟨0, by decide⟩) := Finset.disjoint_right.mp hS1.2.2.1 hb
      exact (h2.mpr (h1.mp (Or.inr hb))).resolve_left hna
  -- Monotonicity: for EVERY `Q : AltPath6 R 5`, no `j ∈ apE R Q` precedes an `i ∈ apD R Q`!
  have hmono : ∀ (Q : AltPath6 R 5) (i j : Fin 6), i ∈ apD R Q → j ∈ apE R Q → i.val < j.val := by
    intro Q i j hi hj
    by_contra hnot
    have hji : j.val ≤ i.val := by omega
    have hS := hQ_struct Q
    have hne : j ≠ i := fun h => by
      have hm : i ∈ apD R Q ∩ apE R Q := mem_inter.mpr ⟨hi, h ▸ hj⟩
      rw [hS.1] at hm; exact notMem_empty _ hm
    have hjlt : j.val < i.val := by have := Fin.val_ne_of_ne hne; omega
    -- Take the FIRST index `j0 ∈ apE R Q` (`1 ≤ j0 ≤ j < i`): then `j0 - 1 ∈ apD R Q`, and reversing `0..i` puts `Q.x (j0-1) ∈ E(Q')`!
    let j0 := (apE R Q).min' ⟨j, hj⟩
    have hj0E : j0 ∈ apE R Q := min'_mem _ _
    have hj0_le : j0.val ≤ j.val := min'_le _ j hj
    have hj0_pos : 0 < j0.val := (mem_filter.mp hj0E).2.1
    have hj0_pred_notE : (⟨j0.val - 1, by omega⟩ : Fin 6) ∉ apE R Q := fun h => by
      have := min'_le (apE R Q) ⟨j0.val - 1, by omega⟩ h; simp only [Fin.le_iff_val_le_val] at this; omega
    have hj0_pred_D : (⟨j0.val - 1, by omega⟩ : Fin 6) ∈ apD R Q := by
      have hmem : (⟨j0.val - 1, by omega⟩ : Fin 6) ∈ apD R Q ∪ apE R Q := by rw [hS.2.1]; exact mem_univ _
      exact (mem_union.mp hmem).resolve_right hj0_pred_notE
    obtain ⟨hiLt, hR0⟩ := (mem_filter.mp hi).2
    let Q' := apRevPrefix Q i hiLt hR0
    have hI : apI Q' = apI Q := apI_revPrefix Q i hiLt hR0
    let pos : Fin 6 := ⟨i.val - (j0.val - 1), by omega⟩
    have hpos_E : pos ∈ apE R Q' := by
      refine mem_filter.mpr ⟨mem_univ _, by dsimp only [pos]; omega, ?_⟩
      have h5' : Q'.x ⟨5, by decide⟩ = Q.x ⟨5, by decide⟩ := by dsimp only [Q', apRevPrefix]; rw [dite_eq_right (by omega)]
      have hy' : Q'.y ⟨pos.val - 1, by omega⟩ = Q.y ⟨j0.val - 1, by omega⟩ := by
        dsimp only [Q', apRevPrefix, pos]; rw [dite_eq_left (by omega)]
        congr 1; exact Fin.ext (by dsimp only; omega)
      rw [h5', hy']; exact (mem_filter.mp hj0E).2.2
    have hpos_x : Q'.x pos = Q.x ⟨j0.val - 1, by omega⟩ := by
      dsimp only [Q', apRevPrefix, pos]; rw [dite_eq_left (by omega)]
      congr 1; exact Fin.ext (by dsimp only; omega)
    have h0'_x : Q'.x ⟨0, by decide⟩ = Q.x i := by
      dsimp only [Q', apRevPrefix]; rw [dite_eq_left (Nat.zero_le _)]; exact congrArg Q.x (Fin.ext (by simp))
    have h0D' : (⟨0, by decide⟩ : Fin 6) ∈ apD R Q' := mem_filter.mpr ⟨mem_univ _, by decide, Q'.hL ⟨0, by decide⟩⟩
    have hd := apDisjoint_ext Q' (fun Q'' _ w hw h0 h5 => hnoClose Q'' w hw h0 h5)
      h0D' hpos_E (by dsimp only [pos]; omega)
    have hEq1 : apExt R Q' (Q'.x ⟨0, by decide⟩) = apExt R Q (Q.x ⟨0, by decide⟩) := by
      rw [h0'_x, show apExt R Q' (Q.x i) = apExt R Q (Q.x i) by simp [apExt, hI], hExt_D Q i hi]
    have hEq2 : apExt R Q' (Q'.x pos) = apExt R Q (Q.x ⟨0, by decide⟩) := by
      rw [hpos_x, show apExt R Q' (Q.x ⟨j0.val - 1, by omega⟩) = apExt R Q (Q.x ⟨j0.val - 1, by omega⟩) by simp [apExt, hI],
          hExt_D Q ⟨j0.val - 1, by omega⟩ hj0_pred_D]
    rw [hEq1, hEq2] at hd
    have hne_emp := disjoint_self.mp hd
    have hge2 := hdeg_ext_ge2 Q (Q.x ⟨0, by decide⟩)
    rw [hne_emp, Finset.bot_eq_empty, card_empty] at hge2; omega
  -- Hence for EVERY `Q : AltPath6 R 5`, `D(Q) = {0..d-1}` and `E(Q) = {d..5}` where `d = (apD R Q).card` (`1 ≤ d ≤ 5`)!
  let d := (apD R P).card
  have hSP := hQ_struct P
  have hd_bounds : 1 ≤ d ∧ d ≤ 5 := by
    have h0D : (⟨0, by decide⟩ : Fin 6) ∈ apD R P := mem_filter.mpr ⟨mem_univ _, by decide, P.hL ⟨0, by decide⟩⟩
    have h5E : (⟨5, by decide⟩ : Fin 6) ∈ apE R P := mem_filter.mpr ⟨mem_univ _, by decide, P.hR ⟨4, by decide⟩⟩
    have h5nD : (⟨5, by decide⟩ : Fin 6) ∉ apD R P := fun h => by
      have hm := mem_inter.mpr ⟨h, h5E⟩; rw [hSP.1] at hm; exact notMem_empty _ hm
    have hlt : (apD R P).card < (univ : Finset (Fin 6)).card :=
      card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _, fun h => h5nD (h ▸ mem_univ _)⟩)
    rw [card_univ, Fintype.card_fin] at hlt
    exact ⟨card_pos.mpr ⟨_, h0D⟩, by omega⟩
  have hDP_eq : ∀ i : Fin 6, i ∈ apD R P ↔ i.val < d := by
    have hcard_lt : (univ.filter fun i : Fin 6 => i.val < d).card = d := card_fin_filter_lt 6 d (by omega)
    have hsub : apD R P ⊆ univ.filter fun i : Fin 6 => i.val < d := by
      intro i hi; refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      by_contra hge
      have hsubD : (univ.filter fun t : Fin 6 => t.val ≤ i.val) ⊆ apD R P := by
        intro t ht
        have hmem : t ∈ apD R P ∪ apE R P := by rw [hSP.2.1]; exact mem_univ _
        rcases mem_union.mp hmem with hD | hE
        · exact hD
        · have := hmono P i t hi hE; have := (mem_filter.mp ht).2; omega
      have hc := card_le_card hsubD
      have hc' : (univ.filter fun t : Fin 6 => t.val ≤ i.val).card = i.val + 1 := card_fin_filter_le 6 i.val i.isLt
      omega
    have heq := eq_of_subset_of_card_le hsub (by rw [hcard_lt])
    intro i; rw [heq]; simp
  let z : β := P.y ⟨d - 1, by omega⟩
  let Y1 : Finset β := A ∪ (univ.filter fun r : Fin 5 => r.val < d - 1).image P.y
  let Y2 : Finset β := B ∪ (univ.filter fun r : Fin 5 => d ≤ r.val).image P.y
  have hzNotA : z ∉ A := fun h => (mem_sdiff.mp (mem_filter.mp h).1).2 (mem_image.mpr ⟨⟨d - 1, by omega⟩, mem_univ _, rfl⟩)
  have hzNotB : z ∉ B := fun h => (mem_sdiff.mp (mem_filter.mp h).1).2 (mem_image.mpr ⟨⟨d - 1, by omega⟩, mem_univ _, rfl⟩)
  have hzNot1 : z ∉ Y1 := by
    simp only [Y1, mem_union, mem_image, mem_filter, mem_univ, true_and, not_or, not_exists, not_and]
    refine ⟨hzNotA, fun r hr heq => ?_⟩
    have := congrArg Fin.val (P.hy heq); dsimp only at this; omega
  have hzNot2 : z ∉ Y2 := by
    simp only [Y2, mem_union, mem_image, mem_filter, mem_univ, true_and, not_or, not_exists, not_and]
    refine ⟨hzNotB, fun r hr heq => ?_⟩
    have := congrArg Fin.val (P.hy heq); dsimp only at this; omega
  have hDY12 : Disjoint Y1 Y2 := by
    rw [Finset.disjoint_left]; intro b h1 h2
    rcases mem_union.mp h1 with hA | hI1 <;> rcases mem_union.mp h2 with hB | hI2
    · exact Finset.disjoint_left.mp hSP.2.2.1 hA hB
    · obtain ⟨r, _, rfl⟩ := mem_image.mp hI2
      exact (mem_sdiff.mp (mem_filter.mp hA).1).2 (mem_image.mpr ⟨r, mem_univ _, rfl⟩)
    · obtain ⟨r, _, rfl⟩ := mem_image.mp hI1
      exact (mem_sdiff.mp (mem_filter.mp hB).1).2 (mem_image.mpr ⟨r, mem_univ _, rfl⟩)
    · obtain ⟨r1, hr1, rfl⟩ := mem_image.mp hI1
      obtain ⟨r2, hr2, heq⟩ := mem_image.mp hI2
      have hv := congrArg Fin.val (P.hy heq)
      have := (mem_filter.mp hr1).2; have := (mem_filter.mp hr2).2; omega
  have hY1_card : Y1.card = 6 := by
    have hd : Disjoint A ((univ.filter fun r : Fin 5 => r.val < d - 1).image P.y) := by
      rw [Finset.disjoint_left]; intro b hA hI
      obtain ⟨r, _, rfl⟩ := mem_image.mp hI
      exact (mem_sdiff.mp (mem_filter.mp hA).1).2 (mem_image.mpr ⟨r, mem_univ _, rfl⟩)
    have hI1c : ((univ.filter fun r : Fin 5 => r.val < d - 1).image P.y).card = d - 1 := by
      rw [card_image_of_injective _ P.hy]; exact card_fin_filter_lt 5 (d - 1) (by omega)
    have hDadd := apD_card_add_ext R P
    rw [card_union_of_disjoint hd, hI1c]; dsimp only [A, d] at *; omega
  have hY2_card : Y2.card = 6 := by
    have hd : Disjoint B ((univ.filter fun r : Fin 5 => d ≤ r.val).image P.y) := by
      rw [Finset.disjoint_left]; intro b hB hI
      obtain ⟨r, _, rfl⟩ := mem_image.mp hI
      exact (mem_sdiff.mp (mem_filter.mp hB).1).2 (mem_image.mpr ⟨r, mem_univ _, rfl⟩)
    have hI2c : ((univ.filter fun r : Fin 5 => d ≤ r.val).image P.y).card = 5 - d := by
      rw [card_image_of_injective _ P.hy]; exact card_fin_filter_ge 5 d (by omega)
    have hEadd := apE_card_add_ext R P
    have hci := card_union_add_card_inter (apD R P) (apE R P)
    rw [hSP.1, hSP.2.1, card_empty, card_univ, Fintype.card_fin] at hci
    rw [card_union_of_disjoint hd, hI2c]; dsimp only [B, d] at *; omega
  -- Identify `X1 = P.x '' D(P)` and `X2 = P.x '' E(P)`!
  let X1 : Finset α := (apD R P).image P.x
  let X2 : Finset α := (apE R P).image P.x
  have hX_surj : Function.Surjective P.x :=
    (Finite.injective_iff_surjective_of_equiv ((Fintype.equivFinOfCardEq hA6).symm)).mp P.hx
  have hDX : Disjoint X1 X2 := by
    rw [Finset.disjoint_left]; intro a h1 h2
    obtain ⟨i, hi, rfl⟩ := mem_image.mp h1
    obtain ⟨j, hj, heq⟩ := mem_image.mp h2
    have := P.hx heq; subst this
    have hm := mem_inter.mpr ⟨hi, hj⟩; rw [hSP.1] at hm; exact notMem_empty _ hm
  have hUX : X1 ∪ X2 = univ := by
    ext a; simp only [X1, X2, mem_union, mem_image, mem_univ, iff_true]
    obtain ⟨i, rfl⟩ := hX_surj a
    have hm : i ∈ apD R P ∪ apE R P := by rw [hSP.2.1]; exact mem_univ _
    rcases mem_union.mp hm with h1 | h2
    · exact Or.inl ⟨i, h1, rfl⟩
    · exact Or.inr ⟨i, h2, rfl⟩
  have hX1_ne : X1.Nonempty := ⟨P.x ⟨0, by decide⟩, mem_image.mpr ⟨⟨0, by decide⟩, mem_filter.mpr ⟨mem_univ _, by decide, P.hL ⟨0, by decide⟩⟩, rfl⟩⟩
  have hX2_ne : X2.Nonempty := ⟨P.x ⟨5, by decide⟩, mem_image.mpr ⟨⟨5, by decide⟩, mem_filter.mpr ⟨mem_univ _, by decide, P.hR ⟨4, by decide⟩⟩, rfl⟩⟩
  -- Every `x ∈ X1` has `univ.filter (R x) = insert z Y1`, and every `x ∈ X2` has `univ.filter (R x) = insert z Y2`!
  have hX1_eq : ∀ x ∈ X1, univ.filter (R x) = insert z Y1 := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    obtain ⟨hiLt, hR0⟩ := (mem_filter.mp hi).2
    let Q := apRevPrefix P i hiLt hR0
    have hI : apI Q = apI P := apI_revPrefix P i hiLt hR0
    have h0' : Q.x ⟨0, by decide⟩ = P.x i := by dsimp only [Q, apRevPrefix]; rw [dite_eq_left (Nat.zero_le _)]; exact congrArg P.x (Fin.ext (by simp))
    have hSQ := hQ_struct Q
    have hExt_eq : apExt R Q (Q.x ⟨0, by decide⟩) = A := by
      rw [h0', show apExt R Q (P.x i) = apExt R P (P.x i) by simp [apExt, hI], hExt_D P i hi]
    have hDQ_card : (apD R Q).card = d := by
      have h1 := apD_card_add_ext R Q; have h2 := apD_card_add_ext R P
      rw [hExt_eq] at h1; dsimp only [A, d] at *; omega
    -- Same initial-segment characterization on `Q`: `apD R Q = {0..d-1}`!
    have hDQ_mem : ∀ r : Fin 5, r.val < d → R (P.x i) (Q.y r) := by
      intro r hr
      have hrD : (⟨r.val, by omega⟩ : Fin 6) ∈ apD R Q := by
        have hm : (⟨r.val, by omega⟩ : Fin 6) ∈ apD R Q ∪ apE R Q := by rw [hSQ.2.1]; exact mem_univ _
        rcases mem_union.mp hm with h1 | h2
        · exact h1
        · exfalso
          have hsub : (univ.filter fun t : Fin 6 => r.val ≤ t.val) ⊆ apE R Q := by
            intro t ht
            have hm' : t ∈ apD R Q ∪ apE R Q := by rw [hSQ.2.1]; exact mem_univ _
            rcases mem_union.mp hm' with hD' | hE'
            · have hlt := hmono Q t ⟨r.val, by omega⟩ hD' h2; dsimp only at hlt
              have := (mem_filter.mp ht).2; omega
            · exact hE'
          have hc := card_le_card hsub
          have hcE : (apE R Q).card = 6 - d := by
            have hci := card_union_add_card_inter (apD R Q) (apE R Q)
            rw [hSQ.1, hSQ.2.1, card_empty, card_univ, Fintype.card_fin, hDQ_card] at hci; omega
          have hc' : (univ.filter fun t : Fin 6 => r.val ≤ t.val).card = 6 - r.val := card_fin_filter_ge 6 r.val (by omega)
          omega
      obtain ⟨_, hR⟩ := (mem_filter.mp hrD).2
      rw [h0'] at hR; exact hR
    have hsub : insert z Y1 ⊆ univ.filter (R (P.x i)) := by
      intro b hb; refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      rcases mem_insert.mp hb with rfl | hbY1
      · have hid : i.val < d := (hDP_eq i).mp hi
        by_cases hlt : d - 1 < i.val
        · have hQ := hDQ_mem ⟨i.val - 1 - (d - 1), by omega⟩ (by dsimp only; omega)
          dsimp only [Q, apRevPrefix] at hQ; rw [dite_eq_left (by omega)] at hQ
          convert hQ using 2 <;> exact Fin.ext (by dsimp only; omega)
        · have hQ := hDQ_mem ⟨d - 1, by omega⟩ (by dsimp only; omega)
          dsimp only [Q, apRevPrefix] at hQ; rw [dite_eq_right (by omega)] at hQ; exact hQ
      · rcases mem_union.mp hbY1 with hbA | hbI
        · rw [← hExt_eq] at hbA; rw [← h0']; exact (mem_filter.mp hbA).2
        · obtain ⟨r, hr, rfl⟩ := mem_image.mp hbI
          have hrl : r.val < d - 1 := (mem_filter.mp hr).2
          have hid : i.val < d := (hDP_eq i).mp hi
          by_cases hlt : r.val < i.val
          · have hQ := hDQ_mem ⟨i.val - 1 - r.val, by omega⟩ (by dsimp only; omega)
            dsimp only [Q, apRevPrefix] at hQ; rw [dite_eq_left (by omega)] at hQ
            convert hQ using 2 <;> exact Fin.ext (by dsimp only; omega)
          · have hQ := hDQ_mem r (by omega)
            dsimp only [Q, apRevPrefix] at hQ; rw [dite_eq_right hlt] at hQ; exact hQ
    exact (eq_of_subset_of_card_le hsub (by rw [card_insert_of_notMem hzNot1, hY1_card, ← h0', hSQ.2.2.2.2.1])).symm
  have hX2_eq : ∀ x ∈ X2, univ.filter (R x) = insert z Y2 := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
    obtain ⟨hjPos, hR5⟩ := (mem_filter.mp hj).2
    let Q := apRevSuffix P j hjPos hR5
    have hI : apI Q = apI P := apI_revSuffix P j hjPos hR5
    have h5' : Q.x ⟨5, by decide⟩ = P.x j := by
      dsimp only [Q, apRevSuffix, apRev, apRevPrefix]; rw [dite_eq_left (by omega)]
      congr 1; apply Fin.ext; dsimp only; have := j.isLt; omega
    have hSQ := hQ_struct Q
    have hExt_eq : apExt R Q (Q.x ⟨5, by decide⟩) = B := by
      rw [h5', show apExt R Q (P.x j) = apExt R P (P.x j) by simp [apExt, hI], hExt_E P j hj]
    have hEQ_card : (apE R Q).card = 6 - d := by
      have h1 := apE_card_add_ext R Q; have h2 := apE_card_add_ext R P
      have hci := card_union_add_card_inter (apD R P) (apE R P)
      rw [hSP.1, hSP.2.1, card_empty, card_univ, Fintype.card_fin] at hci
      rw [hExt_eq] at h1; dsimp only [B, d] at *; omega
    have hEQ_mem : ∀ r : Fin 5, d - 1 ≤ r.val → R (P.x j) (Q.y r) := by
      intro r hr
      have hrE : (⟨r.val + 1, by omega⟩ : Fin 6) ∈ apE R Q := by
        have hm : (⟨r.val + 1, by omega⟩ : Fin 6) ∈ apD R Q ∪ apE R Q := by rw [hSQ.2.1]; exact mem_univ _
        rcases mem_union.mp hm with h1 | h2
        · exfalso
          have hsub : (univ.filter fun t : Fin 6 => t.val ≤ r.val + 1) ⊆ apD R Q := by
            intro t ht
            have hm' : t ∈ apD R Q ∪ apE R Q := by rw [hSQ.2.1]; exact mem_univ _
            rcases mem_union.mp hm' with hD' | hE'
            · exact hD'
            · have hlt := hmono Q ⟨r.val + 1, by omega⟩ t h1 hE'; dsimp only at hlt
              have := (mem_filter.mp ht).2; omega
          have hc := card_le_card hsub
          have hcD : (apD R Q).card = d := by
            have hci := card_union_add_card_inter (apD R Q) (apE R Q)
            rw [hSQ.1, hSQ.2.1, card_empty, card_univ, Fintype.card_fin, hEQ_card] at hci; omega
          have hc' : (univ.filter fun t : Fin 6 => t.val ≤ r.val + 1).card = r.val + 2 :=
            card_fin_filter_le 6 (r.val + 1) (by omega)
          omega
        · exact h2
      obtain ⟨_, hR⟩ := (mem_filter.mp hrE).2
      rw [h5'] at hR; simpa using hR
    have hjd : d ≤ j.val := by
      by_contra hlt
      have hjD : j ∈ apD R P := (hDP_eq j).mpr (by omega)
      have hm := mem_inter.mpr ⟨hjD, hj⟩; rw [hSP.1] at hm; exact notMem_empty _ hm
    have hQy_ge : ∀ (r : Fin 5) (hr : j.val ≤ r.val), Q.y r = P.y ⟨j.val + 4 - r.val, by have := j.isLt; have := r.isLt; omega⟩ := by
      intro r hr
      dsimp only [Q, apRevSuffix, apRev, apRevPrefix]
      rw [dite_eq_left (by have := r.isLt; omega)]
      congr 1; apply Fin.ext; dsimp only; have := r.isLt; have := j.isLt; omega
    have hQy_lt : ∀ r : Fin 5, r.val < j.val → Q.y r = P.y r := by
      intro r hr
      dsimp only [Q, apRevSuffix, apRev, apRevPrefix]
      rw [dite_eq_right (by have := r.isLt; omega)]
      congr 1; apply Fin.ext; dsimp only; have := r.isLt; omega
    have hsub : insert z Y2 ⊆ univ.filter (R (P.x j)) := by
      intro b hb; refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      rcases mem_insert.mp hb with rfl | hbY2
      · have hQ := hEQ_mem ⟨d - 1, by omega⟩ (by dsimp only; omega)
        rw [hQy_lt ⟨d - 1, by omega⟩ (by dsimp only; omega)] at hQ; exact hQ
      · rcases mem_union.mp hbY2 with hbB | hbI
        · rw [← hExt_eq] at hbB; rw [← h5']; exact (mem_filter.mp hbB).2
        · obtain ⟨r, hr, rfl⟩ := mem_image.mp hbI
          have hrl : d ≤ r.val := (mem_filter.mp hr).2
          by_cases hlt : r.val < j.val
          · have hQ := hEQ_mem r (by omega); rw [hQy_lt r hlt] at hQ; exact hQ
          · have hj5 := j.isLt
            have hQ := hEQ_mem ⟨j.val + 4 - r.val, by have := r.isLt; omega⟩ (by dsimp only; have := r.isLt; omega)
            rw [hQy_ge ⟨j.val + 4 - r.val, by have := r.isLt; omega⟩ (by dsimp only; have := r.isLt; omega)] at hQ
            convert hQ using 2 <;> exact Fin.ext (by dsimp only; have := r.isLt; omega)
    exact (eq_of_subset_of_card_le hsub (by rw [card_insert_of_notMem hzNot2, hY2_card, ← h5', hSQ.2.2.2.2.2])).symm
  exact ⟨Y1, Y2, z, X1, X2, hY1_card, hY2_card, hDY12, hzNot1, hzNot2, hDX, hUX, hX1_ne, hX2_ne, hX1_eq, hX2_eq⟩

/-- **Larger-Label Six-Row Lemma (`row_lemma_6_13`, §4.2.2):**
    Six rows of degree `≥ 7` into `13` labels with no `C_{12}` MUST split into two nonempty classes
    whose neighbourhoods are two `7`-sets `Y1 ∪ {z}` and `Y2 ∪ {z}` meeting in a single label `z`! -/
theorem row_lemma_6_13 [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (hA6 : Fintype.card α = 6) (hB13 : Fintype.card β = 13)
    (R : α → β → Prop) [DecidableRel R]
    (hdeg7 : ∀ x : α, 7 ≤ (univ.filter (R x)).card)
    (hnoC12 : ¬ HasBipCycle R 6) :
    ∃ (Y1 Y2 : Finset β) (z : β) (X1 X2 : Finset α),
      Y1.card = 6 ∧ Y2.card = 6 ∧ Disjoint Y1 Y2 ∧ z ∉ Y1 ∧ z ∉ Y2 ∧
      Disjoint X1 X2 ∧ X1 ∪ X2 = univ ∧ X1.Nonempty ∧ X2.Nonempty ∧
      (∀ x ∈ X1, univ.filter (R x) = insert z Y1) ∧
      (∀ x ∈ X2, univ.filter (R x) = insert z Y2) := by
  classical
  -- Step 1: an `AltPath6 R 1` exists (any two distinct rows share a label since `7 + 7 > 13`).
  have hex1 : Nonempty (AltPath6 R 1) := by
    let e : Fin 6 ≃ α := (Fintype.equivFinOfCardEq hA6).symm
    let a0 := e ⟨0, by decide⟩; let a1 := e ⟨1, by decide⟩
    have hne : a0 ≠ a1 := fun h => by have := congrArg Fin.val (e.injective h); dsimp only at this; omega
    have hinter : ((univ.filter (R a0)) ∩ (univ.filter (R a1))).Nonempty := by
      rw [← card_pos]; have h1 := hdeg7 a0; have h2 := hdeg7 a1
      have hun : ((univ.filter (R a0)) ∪ (univ.filter (R a1))).card ≤ 13 :=
        (card_le_univ _).trans (by omega)
      have := card_union_add_card_inter (univ.filter (R a0)) (univ.filter (R a1)); omega
    obtain ⟨w, hw⟩ := hinter; obtain ⟨h0, h1⟩ := mem_inter.mp hw
    refine ⟨⟨fun i => if i.val = 0 then a0 else a1, fun _ => w, ?_, fun a b _ => Subsingleton.elim a b,
      fun r => by fin_cases r; exact (mem_filter.mp h0).2, fun r => by fin_cases r; exact (mem_filter.mp h1).2⟩⟩
    intro a b hab; fin_cases a <;> fin_cases b <;> simp at hab ⊢
    · exact (hne hab).elim
    · exact (hne hab.symm).elim
  let Sset := (Finset.range 6).filter fun s => 1 ≤ s ∧ Nonempty (AltPath6 R s)
  have h1S : 1 ∈ Sset := mem_filter.mpr ⟨mem_range.mpr (by decide), le_refl _, hex1⟩
  obtain ⟨s, hs_eq, hs_mem⟩ : ∃ s, s = Sset.max' ⟨1, h1S⟩ ∧ s ∈ Sset := ⟨_, rfl, max'_mem Sset ⟨1, h1S⟩⟩
  obtain ⟨hs_lt, hs1, ⟨P⟩⟩ := mem_filter.mp hs_mem
  have hs5 : s ≤ 5 := by have := mem_range.mp hs_lt; omega
  have hmax : ¬ Nonempty (AltPath6 R (s + 1)) := by
    intro ⟨Q⟩
    by_cases hlt : s + 1 < 6
    · have := le_max' Sset (s + 1) (mem_filter.mpr ⟨mem_range.mpr hlt, by omega, ⟨Q⟩⟩); omega
    · have hc := Fintype.card_le_of_injective Q.x Q.hx; rw [Fintype.card_fin, hA6] at hc; omega
  have hs_eq5 : s = 5 := by
    by_contra hs_ne5
    have hnoClose : ∀ Q : AltPath6 R s, (∀ i, ∃ k, Q.x i = P.x k) →
        ∀ w ∉ apI Q, R (Q.x ⟨0, Nat.zero_lt_succ s⟩) w → R (Q.x ⟨s, Nat.lt_succ_self s⟩) w → False := by
      intro Q _ w hwI h0 hs
      have hlt : (univ.image Q.x).card < (univ : Finset α).card := by
        rw [card_image_of_injective _ Q.hx, card_univ, Fintype.card_fin, card_univ, hA6]; omega
      obtain ⟨r, _, hrNot⟩ := exists_mem_notMem_of_card_lt_card hlt
      have hinter : ((univ.filter (R r)) ∩ (univ.filter (R (Q.x ⟨1, by omega⟩)))).Nonempty := by
        rw [← card_pos]; have h1 := hdeg7 r; have h2 := hdeg7 (Q.x ⟨1, by omega⟩)
        have hun : ((univ.filter (R r)) ∪ (univ.filter (R (Q.x ⟨1, by omega⟩)))).card ≤ 13 :=
          (card_le_univ _).trans (by omega)
        have := card_union_add_card_inter (univ.filter (R r)) (univ.filter (R (Q.x ⟨1, by omega⟩))); omega
      obtain ⟨u, hu⟩ := hinter; obtain ⟨hRu, hQu⟩ := mem_inter.mp hu
      by_cases hs1eq : s = 1
      · subst hs1eq
        have hq01 : Q.x ⟨0, by decide⟩ ≠ Q.x ⟨1, by decide⟩ := fun h => by have := congrArg Fin.val (Q.hx h); dsimp only at this; omega
        have hr0 : r ≠ Q.x ⟨0, by decide⟩ := fun h => hrNot (mem_image.mpr ⟨⟨0, by decide⟩, mem_univ _, h.symm⟩)
        have hr1 : r ≠ Q.x ⟨1, by decide⟩ := fun h => hrNot (mem_image.mpr ⟨⟨1, by decide⟩, mem_univ _, h.symm⟩)
        have hwne : w ≠ Q.y ⟨0, by decide⟩ := fun h => hwI (mem_image.mpr ⟨⟨0, by decide⟩, mem_univ _, h.symm⟩)
        by_cases hu0 : u = Q.y ⟨0, by decide⟩
        · apply hmax; refine ⟨⟨fun i => if i.val = 0 then r else if i.val = 1 then Q.x ⟨1, by decide⟩ else Q.x ⟨0, by decide⟩,
            fun i => if i.val = 0 then u else w, ?_, ?_, ?_, ?_⟩⟩
          · intro a b hab; fin_cases a <;> fin_cases b <;> simp at hab ⊢
            · exact (hr1 hab).elim
            · exact (hr0 hab).elim
            · exact (hr1 hab.symm).elim
            · exact (hq01 hab.symm).elim
            · exact (hr0 hab.symm).elim
            · exact (hq01 hab).elim
          · intro a b hab; fin_cases a <;> fin_cases b <;> simp at hab ⊢
            · exact (hwne (hu0.symm.trans hab).symm).elim
            · exact (hwne (hu0.symm.trans hab.symm).symm).elim
          · intro i; fin_cases i
            · simp only [↓reduceIte]; exact (mem_filter.mp hRu).2
            · simp only [Fin.mk_one, one_ne_zero, ↓reduceIte]; exact hs
          · intro i; fin_cases i
            · simp only [zero_add, one_ne_zero, ↓reduceIte]; exact (mem_filter.mp hQu).2
            · simp only [Nat.reduceAdd, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, one_ne_zero, ↓reduceIte]; exact h0
        · apply hmax; refine ⟨⟨fun i => if i.val = 0 then r else if i.val = 1 then Q.x ⟨1, by decide⟩ else Q.x ⟨0, by decide⟩,
            fun i => if i.val = 0 then u else Q.y ⟨0, by decide⟩, ?_, ?_, ?_, ?_⟩⟩
          · intro a b hab; fin_cases a <;> fin_cases b <;> simp at hab ⊢
            · exact (hr1 hab).elim
            · exact (hr0 hab).elim
            · exact (hr1 hab.symm).elim
            · exact (hq01 hab.symm).elim
            · exact (hr0 hab.symm).elim
            · exact (hq01 hab).elim
          · intro a b hab; fin_cases a <;> fin_cases b <;> simp at hab ⊢
            · exact (hu0 hab).elim
            · exact (hu0 hab.symm).elim
          · intro i; fin_cases i
            · simp only [↓reduceIte]; exact (mem_filter.mp hRu).2
            · simp only [Fin.mk_one, one_ne_zero, ↓reduceIte]; exact Q.hR ⟨0, by decide⟩
          · intro i; fin_cases i
            · simp only [zero_add, one_ne_zero, ↓reduceIte]; exact (mem_filter.mp hQu).2
            · simp only [Nat.reduceAdd, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, one_ne_zero, ↓reduceIte]; exact Q.hL ⟨0, by decide⟩
      · let cy : Fin (s + 1) → β := fun i => if hi : i.val < s then Q.y ⟨i.val, hi⟩ else w
        have hcy : Function.Injective cy := by
          intro a b hab; dsimp only [cy] at hab; split_ifs at hab with ha hb hb
          · exact Fin.ext (by have := congrArg Fin.val (Q.hy hab); dsimp only at this; exact this)
          · exact (hwI (mem_image.mpr ⟨_, mem_univ _, hab⟩)).elim
          · exact (hwI (mem_image.mpr ⟨_, mem_univ _, hab.symm⟩)).elim
          · have := a.isLt; have := b.isLt; exact Fin.ext (by omega)
        have hadj : ∀ i : Fin (s + 1), R (Q.x i) (cy i) ∧
            R (Q.x ⟨(i.val + 1) % (s + 1), Nat.mod_lt _ (by omega)⟩) (cy i) := by
          intro i; dsimp only [cy]; have hi := i.isLt
          by_cases hlt : i.val < s
          · rw [dite_eq_left hlt]
            have hmod : (i.val + 1) % (s + 1) = i.val + 1 := Nat.mod_eq_of_lt (by omega)
            have hx2 : Q.x ⟨(i.val + 1) % (s + 1), Nat.mod_lt _ (by omega)⟩ = Q.x ⟨i.val + 1, by omega⟩ :=
              congrArg Q.x (Fin.ext (by dsimp only; exact hmod))
            rw [hx2]; exact ⟨Q.hL ⟨i.val, hlt⟩, Q.hR ⟨i.val, hlt⟩⟩
          · rw [dite_eq_right hlt]
            have hieq : i = ⟨s, Nat.lt_succ_self s⟩ := Fin.ext (by dsimp only; omega)
            have hmod : (i.val + 1) % (s + 1) = 0 := by rw [show i.val + 1 = s + 1 by omega, Nat.mod_self]
            have hx2 : Q.x ⟨(i.val + 1) % (s + 1), Nat.mod_lt _ (by omega)⟩ = Q.x ⟨0, Nat.zero_lt_succ s⟩ :=
              congrArg Q.x (Fin.ext (by dsimp only; exact hmod))
            rw [hx2, hieq]; exact ⟨hs, h0⟩
        obtain ⟨Q', _, _⟩ := extend_cycle_with_fresh (by omega) Q.x cy Q.hx hcy hadj
          (fun i heq => hrNot (mem_image.mpr ⟨i, mem_univ _, heq⟩))
          (j0 := ⟨1, by omega⟩) (by simp) (mem_filter.mp hRu).2 (mem_filter.mp hQu).2
        exact hmax ⟨Q'⟩
    have hsum := ap_sum_ext_le hB13 hs1 hs5 P (fun i hi j hj hij => apDisjoint_ext P hnoClose hi hj hij)
    have hM2 : 2 * (apD R P ∩ apE R P).card ≤ ∑ i ∈ apD R P ∩ apE R P, (apExt R P (P.x i)).card := by
      calc 2 * (apD R P ∩ apE R P).card = ∑ _i ∈ apD R P ∩ apE R P, 2 := by simp [Nat.mul_comm]
        _ ≤ _ := sum_le_sum fun i _ => by
            have hsplit : ((apI P).filter (R (P.x i))).card + (apExt R P (P.x i)).card = (univ.filter (R (P.x i))).card := by
              have hd : Disjoint ((apI P).filter (R (P.x i))) (apExt R P (P.x i)) := by
                rw [Finset.disjoint_left]; intro b h1 h2; exact (mem_sdiff.mp (mem_filter.mp h2).1).2 (mem_filter.mp h1).1
              rw [← card_union_of_disjoint hd]; congr 1; ext b
              simp only [mem_union, mem_filter, apExt, mem_sdiff, mem_univ, true_and]
              by_cases hI : b ∈ apI P <;> simp [hI]
            have hI_le : ((apI P).filter (R (P.x i))).card ≤ s := (card_le_card (filter_subset _ _)).trans (le_of_eq (apI_card P))
            have := hdeg7 (P.x i); omega
    have hD_add := apD_card_add_ext R P
    have hE_add := apE_card_add_ext R P
    have hci := card_union_add_card_inter (apD R P) (apE R P)
    have hun_le : (apD R P ∪ apE R P).card ≤ s + 1 := (card_le_univ _).trans (by rw [Fintype.card_fin])
    have hd0 := hdeg7 (P.x ⟨0, Nat.zero_lt_succ s⟩)
    have hds := hdeg7 (P.x ⟨s, Nat.lt_succ_self s⟩)
    have h0D : (⟨0, Nat.zero_lt_succ s⟩ : Fin (s + 1)) ∈ apD R P := mem_filter.mpr ⟨mem_univ _, by dsimp only; omega, P.hL ⟨0, by omega⟩⟩
    have hsE : (⟨s, Nat.lt_succ_self s⟩ : Fin (s + 1)) ∈ apE R P := mem_filter.mpr ⟨mem_univ _, by dsimp only; omega, by
      have h := P.hR ⟨s - 1, by omega⟩
      have h1 : (⟨s - 1 + 1, by omega⟩ : Fin (s + 1)) = ⟨s, Nat.lt_succ_self s⟩ := Fin.ext (by dsimp only; omega)
      rw [h1] at h; exact h⟩
    have hAB := apDisjoint_ext P hnoClose h0D hsE (by dsimp only; omega)
    have hAB_eq : apExt R P (P.x ⟨0, Nat.zero_lt_succ s⟩) ∪ apExt R P (P.x ⟨s, Nat.lt_succ_self s⟩) = univ \ apI P :=
      eq_of_subset_of_card_le (union_subset (filter_subset _ _) (filter_subset _ _)) (by
        rw [card_union_of_disjoint hAB, card_sdiff_of_subset (subset_univ _), card_univ, hB13, apI_card]; omega)
    have hlt : (univ.image P.x).card < (univ : Finset α).card := by
      rw [card_image_of_injective _ P.hx, card_univ, Fintype.card_fin, card_univ, hA6]; omega
    obtain ⟨r, _, hrNot⟩ := exists_mem_notMem_of_card_lt_card hlt
    have hrExt_ne : (apExt R P r).Nonempty := by
      rw [← card_pos]
      have hsplit : ((apI P).filter (R r)).card + (apExt R P r).card = (univ.filter (R r)).card := by
        have hd : Disjoint ((apI P).filter (R r)) (apExt R P r) := by
          rw [Finset.disjoint_left]; intro b h1 h2; exact (mem_sdiff.mp (mem_filter.mp h2).1).2 (mem_filter.mp h1).1
        rw [← card_union_of_disjoint hd]; congr 1; ext b
        simp only [mem_union, mem_filter, apExt, mem_sdiff, mem_univ, true_and]
        by_cases hI : b ∈ apI P <;> simp [hI]
      have hI_le : ((apI P).filter (R r)).card ≤ s := (card_le_card (filter_subset _ _)).trans (le_of_eq (apI_card P))
      have := hdeg7 r; omega
    obtain ⟨w, hw⟩ := hrExt_ne
    have hw_sdiff : w ∈ univ \ apI P := (mem_filter.mp hw).1
    have hwI : w ∉ apI P := (mem_sdiff.mp hw_sdiff).2
    have hRw : R r w := (mem_filter.mp hw).2
    rw [← hAB_eq, mem_union] at hw_sdiff
    rcases hw_sdiff with hwA | hwB
    · -- Prepend `r - w - P.x 0`!
      apply hmax
      refine ⟨⟨fun i => if h0 : i.val = 0 then r else P.x ⟨i.val - 1, by omega⟩,
        fun i => if h0 : i.val = 0 then w else P.y ⟨i.val - 1, by omega⟩, ?_, ?_, ?_, ?_⟩⟩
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
    · -- Append `P.x s - w - r`!
      apply hmax
      refine ⟨⟨fun i => if hi : i.val ≤ s then P.x ⟨i.val, by omega⟩ else r,
        fun i => if hi : i.val < s then P.y ⟨i.val, hi⟩ else w, ?_, ?_, ?_, ?_⟩⟩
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
  subst hs_eq5
  exact classify_spanning_empty_inter hA6 hB13 hdeg7 hnoC12 P

end R10AltPath

end C1
