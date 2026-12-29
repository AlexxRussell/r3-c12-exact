module

public import CycleProofs.C12HostR10Endpoint

@[expose] public section

/-!
# C12HostR10: Ten-Row Substitution `R10` (`§4.2.2` and `§4.2.3`)

Proves `C1.host_R10` completely analytically using `C1.row_lemma_6_13`,
`C1.endpoint_lemma_5_13`, `C1.deg8_endAdj_5_13`, `C1.bip_ham_6x6_le4_missing`,
`C1.bipPath_of_deg_ge_m_and_2`, and `C1.bipPath_of_four_regular_one_deg3`, with
zero computer certificates.
-/

open SimpleGraph Finset

namespace C1

section R10Helpers

variable {V : Type*}

/-- Any `6 × 6` bipartite host in `G` with at most `4` missing edges yields `cycleGraph 12 ⊑ G`. -/
private lemma green_c12_of_6x6_le4 [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {A Bset : Finset V} (hA : A.card = 6) (hB : Bset.card = 6) (hD : Disjoint A Bset)
    (hmiss : ((A ×ˢ Bset).filter fun p => ¬ G.Adj p.1 p.2).card ≤ 4) :
    cycleGraph 12 ⊑ G := by
  let H : A → Bset → Prop := fun a b => G.Adj a.1 b.1
  let : DecidableRel H := fun a b => inferInstanceAs (Decidable (G.Adj a.1 b.1))
  have hmiss' : ((univ ×ˢ univ : Finset (A × Bset)).filter fun p => ¬ H p.1 p.2).card ≤ 4 := by
    refine le_trans ?_ hmiss
    refine card_le_card_of_injOn (fun p => (p.1.1, p.2.1)) ?_ ?_
    · intro p hp
      obtain ⟨_, hn⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨mem_product.mpr ⟨p.1.2, p.2.2⟩, hn⟩
    · intro p _ q _ hEq
      have h1 := congrArg Prod.fst hEq; have h2 := congrArg Prod.snd hEq
      exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)
  have hcyc := bip_ham_6x6_le4_missing (Fintype.card_coe A ▸ hA) (Fintype.card_coe Bset ▸ hB) H hmiss'
  exact bip_cycle_to_cycleGraph (t := 6) (by decide) hD hcyc

/-- Convert a bipartite `(2m)`-path on disjoint `P, L` to `HasPathIn H (P ∪ L) (2 * m) y0.1 y1.1`. -/
private lemma hasPathIn_of_bipPath [DecidableEq V] {H : SimpleGraph V}
    {P L : Finset V} (hD : Disjoint P L) {m : ℕ} {y0 y1 : L}
    (hp : HasBipPath (fun (a : P) (b : L) => H.Adj a.1 b.1) m y0 y1) :
    HasPathIn H (P ∪ L) (2 * m) y0.1 y1.1 := by
  obtain ⟨xs, ys, hxs, hys, hy0, hym, hadj⟩ := hp
  let f : Fin (2 * m + 1) → V := fun k =>
    if hk : k.val % 2 = 0 then (ys ⟨k.val / 2, by omega⟩).1 else (xs ⟨k.val / 2, by omega⟩).1
  refine ⟨f, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b hab; dsimp only [f] at hab
    by_cases ha : a.val % 2 = 0 <;> by_cases hb : b.val % 2 = 0
    · rw [dite_eq_left ha, dite_eq_left hb] at hab
      have := congrArg Fin.val (hys (Subtype.ext hab)); dsimp only at this; exact Fin.ext (by omega)
    · rw [dite_eq_left ha, dite_eq_right hb] at hab
      exact (Finset.disjoint_right.mp hD (ys _).2 (hab.symm ▸ (xs _).2)).elim
    · rw [dite_eq_right ha, dite_eq_left hb] at hab
      exact (Finset.disjoint_left.mp hD (xs _).2 (hab ▸ (ys _).2)).elim
    · rw [dite_eq_right ha, dite_eq_right hb] at hab
      have := congrArg Fin.val (hxs (Subtype.ext hab)); dsimp only at this; exact Fin.ext (by omega)
  · intro k; dsimp only [f]; split_ifs
    · exact mem_union_right _ (ys _).2
    · exact mem_union_left _ (xs _).2
  · dsimp only [f]; rw [dite_eq_left (by simp)]; exact congrArg Subtype.val hy0
  · dsimp only [f]; rw [dite_eq_left (by omega)]
    have h1 : (⟨2 * m / 2, by omega⟩ : Fin (m + 1)) = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (by dsimp only; omega)
    rw [h1, hym]
  · intro k; dsimp only [f]
    by_cases hk : k.val % 2 = 0
    · rw [dite_eq_left hk, dite_eq_right (by omega)]
      have hst := (hadj ⟨k.val / 2, by omega⟩).1
      have h1 : (⟨(k.val + 1) / 2, by omega⟩ : Fin m) = ⟨k.val / 2, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [h1]; exact hst.symm
    · rw [dite_eq_right hk, dite_eq_left (by omega)]
      have hst := (hadj ⟨k.val / 2, by omega⟩).2
      have h1 : (⟨(k.val + 1) / 2, by omega⟩ : Fin (m + 1)) = ⟨k.val / 2 + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [h1]; exact hst

/-- Close a `10`-path in `S` between `u` and `v` via an outside vertex `w ∉ S` adjacent to both `u` and `v`. -/
private lemma cycle12_of_path10_wedge [Fintype V] [DecidableEq V] {H : SimpleGraph V}
    {S : Finset V} {u v w : V} (hwS : w ∉ S) (huv : u ≠ v)
    (hp : HasPathIn H S 10 u v) (hwu : H.Adj w u) (hwv : H.Adj w v) :
    cycleGraph 12 ⊑ H := by
  obtain ⟨f, hfinj, hfmem, hf0, hf10, hfadj⟩ := hp
  let g : Fin 3 → V := fun i => if i.val = 0 then u else if i.val = 1 then w else v
  have hgu : w ≠ u := hwu.ne
  have hgv : w ≠ v := hwv.ne
  have hginj : Function.Injective g := by
    intro a b hab; fin_cases a <;> fin_cases b <;> simp [g] at hab ⊢
    · exact (hgu hab.symm).elim
    · exact (huv hab).elim
    · exact (hgu hab).elim
    · exact (hgv hab).elim
    · exact (huv hab.symm).elim
    · exact (hgv hab.symm).elim
  have hcyc : HasCycleIn H univ (10 + 2) :=
    HasCycleIn.of_two_paths (a := 10) (b := 2) (by decide) (by decide) hfinj hginj
      (fun _ => mem_univ _) (fun _ => mem_univ _) hf0 hf10 (by simp [g]) (by simp [g]) hfadj
      (fun j => by fin_cases j <;> simp [g, hwu.symm, hwv])
      (fun i j hj1 hj2 heq => by
        have hjEq : j.val = 1 := by omega
        have hgj : g j = w := by dsimp only [g]; rw [ite_eq_right (by omega), ite_eq_left hjEq]
        rw [hgj] at heq; exact hwS (heq ▸ hfmem i))
  exact hcyc.to_cycleGraph (by decide)

/-- Close two disjoint paths `p1` in `S1` (`a1..a2`, length `l1`) and `p2` in `S2` (`b1..b2`, length `l2`)
    with `l1 + l2 = 10` (`1 ≤ l1, 1 ≤ l2`) and cross-edges `a1-b1, a2-b2` into `cycleGraph 12 ⊑ H`. -/
private lemma cycle12_of_two_disj_links [Fintype V] [DecidableEq V] {H : SimpleGraph V}
    {S1 S2 : Finset V} (hD : Disjoint S1 S2) {l1 l2 : ℕ} (hl1 : 1 ≤ l1) (hl2 : 1 ≤ l2) (hsum : l1 + l2 = 10)
    {a1 a2 b1 b2 : V} (ha12 : a1 ≠ a2) (ha1 : a1 ∈ S1) (ha2 : a2 ∈ S1)
    (h1 : HasPathIn H S1 l1 a1 a2) (h2 : HasPathIn H S2 l2 b1 b2)
    (he1 : H.Adj a1 b1) (he2 : H.Adj a2 b2) :
    cycleGraph 12 ⊑ H := by
  obtain ⟨f, hfinj, hfmem, hf0, hfl1, hfadj⟩ := h1
  obtain ⟨p, hpinj, hpmem, hp0, hpl2, hpadj⟩ := h2
  let g : Fin (l2 + 2 + 1) → V := fun j =>
    if j0 : j.val = 0 then a1
    else if jlt : j.val ≤ l2 + 1 then p ⟨j.val - 1, by omega⟩
    else a2
  have hginj : Function.Injective g := by
    intro i j hij; dsimp only [g] at hij
    by_cases hi0 : i.val = 0 <;> by_cases hj0 : j.val = 0
    · exact Fin.ext (by omega)
    · rw [dite_eq_left hi0, dite_eq_right hj0] at hij; split_ifs at hij
      · exact (Finset.disjoint_left.mp hD ha1 (hij ▸ hpmem _)).elim
      · exact (ha12 hij).elim
    · rw [dite_eq_right hi0, dite_eq_left hj0] at hij; split_ifs at hij
      · exact (Finset.disjoint_left.mp hD ha1 (hij.symm ▸ hpmem _)).elim
      · exact (ha12 hij.symm).elim
    · rw [dite_eq_right hi0, dite_eq_right hj0] at hij
      by_cases hilt : i.val ≤ l2 + 1 <;> by_cases hjlt : j.val ≤ l2 + 1
      · rw [dite_eq_left hilt, dite_eq_left hjlt] at hij
        have := congrArg Fin.val (hpinj hij); dsimp only at this; exact Fin.ext (by omega)
      · rw [dite_eq_left hilt, dite_eq_right hjlt] at hij
        exact (Finset.disjoint_left.mp hD ha2 (hij.symm ▸ hpmem _)).elim
      · rw [dite_eq_right hilt, dite_eq_left hjlt] at hij
        exact (Finset.disjoint_left.mp hD ha2 (hij ▸ hpmem _)).elim
      · have := i.isLt; have := j.isLt; exact Fin.ext (by omega)
  have hgadj : ∀ j : Fin (l2 + 2), H.Adj (g ⟨j.val, by omega⟩) (g ⟨j.val + 1, by omega⟩) := by
    intro j; dsimp only [g]
    by_cases hj0 : j.val = 0
    · rw [dite_eq_left hj0, dite_eq_right (by omega), dite_eq_left (by omega)]
      have hidx : (⟨j.val + 1 - 1, by omega⟩ : Fin (l2 + 1)) = ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hidx, hp0]; exact he1
    · by_cases hjlt : j.val ≤ l2
      · rw [dite_eq_right hj0, dite_eq_left (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]
        have hst := hpadj ⟨j.val - 1, by omega⟩
        have hidx : (⟨j.val + 1 - 1, by omega⟩ : Fin (l2 + 1)) = ⟨j.val - 1 + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [hidx]; exact hst
      · rw [dite_eq_right hj0, dite_eq_left (by have := j.isLt; omega), dite_eq_right (by omega), dite_eq_right (by have := j.isLt; omega)]
        have hidx : (⟨j.val - 1, by have := j.isLt; omega⟩ : Fin (l2 + 1)) = ⟨l2, by omega⟩ := Fin.ext (by dsimp only; have := j.isLt; omega)
        rw [hidx, hpl2]; exact he2.symm
  have hcyc : HasCycleIn H univ (l1 + (l2 + 2)) :=
    HasCycleIn.of_two_paths hl1 (by omega) hfinj hginj
      (fun _ => mem_univ _) (fun _ => mem_univ _) hf0 hfl1 (by simp [g])
      (by dsimp only [g]; rw [dite_eq_right (by omega), dite_eq_right (by omega)]) hfadj hgadj
      (fun i j hj1 hj2 heq => by
        dsimp only [g] at heq; rw [dite_eq_right (by omega), dite_eq_left (by omega)] at heq
        exact Finset.disjoint_left.mp hD (hfmem i) (heq ▸ hpmem _))
  have hlen : l1 + (l2 + 2) = 12 := by omega
  rw [hlen] at hcyc
  exact hcyc.to_cycleGraph (by decide)

/-- Even alternating path of length `2 * m` (`1 ≤ m`) in a complete bipartite graph `P × L` between `y0 ≠ y1 ∈ L`. -/
private lemma full_bip_path [DecidableEq V] {H : SimpleGraph V}
    {P L : Finset V} (hD : Disjoint P L) (hfull : ∀ p ∈ P, ∀ y ∈ L, H.Adj p y)
    {m : ℕ} (hm : 1 ≤ m) (hP : m ≤ P.card) (hL : m + 1 ≤ L.card)
    {y0 y1 : V} (hy0 : y0 ∈ L) (hy1 : y1 ∈ L) (hy01 : y0 ≠ y1) :
    HasPathIn H (P ∪ L) (2 * m) y0 y1 := by
  classical
  obtain ⟨P', hP'sub, hP'c⟩ := exists_subset_card_eq hP
  have hLrem : m - 1 ≤ ((L.erase y0).erase y1).card := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hy01.symm, hy1⟩), card_erase_of_mem hy0]; omega
  obtain ⟨L', hL'sub, hL'c⟩ := exists_subset_card_eq hLrem
  let eP : Fin m ≃ P' := (P'.equivFinOfCardEq hP'c).symm
  let eL : Fin (m - 1) ≃ L' := (L'.equivFinOfCardEq hL'c).symm
  let xs : Fin m → P := fun i => ⟨(eP i).1, hP'sub (eP i).2⟩
  let ys : Fin (m + 1) → L := fun i =>
    if h0 : i.val = 0 then ⟨y0, hy0⟩
    else if hm' : i.val = m then ⟨y1, hy1⟩
    else ⟨(eL ⟨i.val - 1, by omega⟩).1, erase_subset _ _ (erase_subset _ _ (hL'sub (eL _).2))⟩
  have hbp : HasBipPath (fun (a : P) (b : L) => H.Adj a.1 b.1) m ⟨y0, hy0⟩ ⟨y1, hy1⟩ := by
    refine ⟨xs, ys, ?_, ?_, by simp [ys], by dsimp only [ys]; rw [dite_eq_right (by omega), dite_eq_left rfl],
      fun i => ⟨hfull _ (xs i).2 _ (ys _).2, hfull _ (xs i).2 _ (ys _).2⟩⟩
    · intro a b hab; dsimp only [xs] at hab
      have hval : (eP a).1 = (eP b).1 := Subtype.mk.inj hab
      exact eP.injective (Subtype.ext hval)
    · intro a b hab; have hval := congrArg Subtype.val hab; dsimp only [ys] at hval
      have hmemL : ∀ k : Fin (m - 1), (eL k).1 ≠ y0 ∧ (eL k).1 ≠ y1 := fun k =>
        ⟨(mem_erase.mp (erase_subset _ _ (hL'sub (eL k).2))).1, (mem_erase.mp (hL'sub (eL k).2)).1⟩
      by_cases ha0 : a.val = 0 <;> by_cases hb0 : b.val = 0
      · exact Fin.ext (by omega)
      · rw [dite_eq_left ha0, dite_eq_right hb0] at hval; split_ifs at hval
        · exact (hy01 hval).elim
        · exact ((hmemL _).1 hval.symm).elim
      · rw [dite_eq_right ha0, dite_eq_left hb0] at hval; split_ifs at hval
        · exact (hy01 hval.symm).elim
        · exact ((hmemL _).1 hval).elim
      · rw [dite_eq_right ha0, dite_eq_right hb0] at hval
        by_cases ham : a.val = m <;> by_cases hbm : b.val = m
        · exact Fin.ext (by omega)
        · rw [dite_eq_left ham, dite_eq_right hbm] at hval; exact ((hmemL _).2 hval.symm).elim
        · rw [dite_eq_right ham, dite_eq_left hbm] at hval; exact ((hmemL _).2 hval).elim
        · rw [dite_eq_right ham, dite_eq_right hbm] at hval
          have := congrArg Fin.val (eL.injective (Subtype.ext hval)); dsimp only at this; exact Fin.ext (by omega)
  exact hasPathIn_of_bipPath hD hbp

/-- Even alternating path of length `2 * m` (`1 ≤ m`) in complete `P × L` between `p0 ≠ p1 ∈ P`. -/
private lemma full_bip_path_row [DecidableEq V] {H : SimpleGraph V}
    {P L : Finset V} (hD : Disjoint P L) (hfull : ∀ p ∈ P, ∀ y ∈ L, H.Adj p y)
    {m : ℕ} (hm : 1 ≤ m) (hP : m + 1 ≤ P.card) (hL : m ≤ L.card)
    {p0 p1 : V} (hp0 : p0 ∈ P) (hp1 : p1 ∈ P) (hp01 : p0 ≠ p1) :
    HasPathIn H (P ∪ L) (2 * m) p0 p1 := by
  have hp := full_bip_path hD.symm (fun y hy p hp => (hfull p hp y hy).symm) hm hL hP hp0 hp1 hp01
  rwa [union_comm] at hp

/-- Odd alternating path of length `2 * m - 1` (`1 ≤ m`) in complete `P × L` from `y0 ∈ L` to `p1 ∈ P`. -/
private lemma full_bip_path_odd [DecidableEq V] {H : SimpleGraph V}
    {P L : Finset V} (hD : Disjoint P L) (hfull : ∀ p ∈ P, ∀ y ∈ L, H.Adj p y)
    {m : ℕ} (hm : 1 ≤ m) (hP : m ≤ P.card) (hL : m ≤ L.card)
    {y0 p1 : V} (hy0 : y0 ∈ L) (hp1 : p1 ∈ P) :
    HasPathIn H (P ∪ L) (2 * m - 1) y0 p1 := by
  classical
  have hPr : m - 1 ≤ (P.erase p1).card := by rw [card_erase_of_mem hp1]; omega
  have hLr : m - 1 ≤ (L.erase y0).card := by rw [card_erase_of_mem hy0]; omega
  obtain ⟨P', hP'sub, hP'c⟩ := exists_subset_card_eq hPr
  obtain ⟨L', hL'sub, hL'c⟩ := exists_subset_card_eq hLr
  let eP : Fin (m - 1) ≃ P' := (P'.equivFinOfCardEq hP'c).symm
  let eL : Fin (m - 1) ≃ L' := (L'.equivFinOfCardEq hL'c).symm
  let ys : Fin m → V := fun i => if h0 : i.val = 0 then y0 else (eL ⟨i.val - 1, by omega⟩).1
  let xs : Fin m → V := fun i => if hl : i.val + 1 = m then p1 else (eP ⟨i.val, by omega⟩).1
  have hys_mem : ∀ i : Fin m, ys i ∈ L := fun i => by
    dsimp only [ys]; split_ifs
    · exact hy0
    · exact erase_subset _ _ (hL'sub (eL _).2)
  have hxs_mem : ∀ i : Fin m, xs i ∈ P := fun i => by
    dsimp only [xs]; split_ifs
    · exact hp1
    · exact erase_subset _ _ (hP'sub (eP _).2)
  have hys_inj : Function.Injective ys := fun a b hab => by
    dsimp only [ys] at hab
    by_cases ha : a.val = 0 <;> by_cases hb : b.val = 0
    · exact Fin.ext (by omega)
    · rw [dite_eq_left ha, dite_eq_right hb] at hab; exact ((mem_erase.mp (hL'sub (eL _).2)).1 hab.symm).elim
    · rw [dite_eq_right ha, dite_eq_left hb] at hab; exact ((mem_erase.mp (hL'sub (eL _).2)).1 hab).elim
    · rw [dite_eq_right ha, dite_eq_right hb] at hab
      have := congrArg Fin.val (eL.injective (Subtype.ext hab)); dsimp only at this; exact Fin.ext (by omega)
  have hxs_inj : Function.Injective xs := fun a b hab => by
    dsimp only [xs] at hab
    by_cases ha : a.val + 1 = m <;> by_cases hb : b.val + 1 = m
    · exact Fin.ext (by omega)
    · rw [dite_eq_left ha, dite_eq_right hb] at hab; exact ((mem_erase.mp (hP'sub (eP _).2)).1 hab.symm).elim
    · rw [dite_eq_right ha, dite_eq_left hb] at hab; exact ((mem_erase.mp (hP'sub (eP _).2)).1 hab).elim
    · rw [dite_eq_right ha, dite_eq_right hb] at hab
      have := congrArg Fin.val (eP.injective (Subtype.ext hab)); dsimp only at this; exact Fin.ext this
  let f : Fin (2 * m - 1 + 1) → V := fun k =>
    if hk : k.val % 2 = 0 then ys ⟨k.val / 2, by omega⟩ else xs ⟨k.val / 2, by omega⟩
  refine ⟨f, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b hab; dsimp only [f] at hab
    by_cases ha : a.val % 2 = 0 <;> by_cases hb : b.val % 2 = 0
    · rw [dite_eq_left ha, dite_eq_left hb] at hab
      have := congrArg Fin.val (hys_inj hab); dsimp only at this; exact Fin.ext (by omega)
    · rw [dite_eq_left ha, dite_eq_right hb] at hab
      exact (Finset.disjoint_right.mp hD (hys_mem _) (hab.symm ▸ hxs_mem _)).elim
    · rw [dite_eq_right ha, dite_eq_left hb] at hab
      exact (Finset.disjoint_left.mp hD (hxs_mem _) (hab ▸ hys_mem _)).elim
    · rw [dite_eq_right ha, dite_eq_right hb] at hab
      have := congrArg Fin.val (hxs_inj hab); dsimp only at this; exact Fin.ext (by omega)
  · intro k; dsimp only [f]; split_ifs
    · exact mem_union_right _ (hys_mem _)
    · exact mem_union_left _ (hxs_mem _)
  · dsimp only [f]; rw [dite_eq_left (by simp)]; simp [ys]
  · dsimp only [f]; rw [dite_eq_right (by omega)]; dsimp only [xs]; rw [dite_eq_left (by omega)]
  · intro k; dsimp only [f]
    by_cases hk : k.val % 2 = 0
    · rw [dite_eq_left hk, dite_eq_right (by omega)]; exact (hfull _ (hxs_mem _) _ (hys_mem _)).symm
    · rw [dite_eq_right hk, dite_eq_left (by omega)]; exact hfull _ (hxs_mem _) _ (hys_mem _)

end R10Helpers

section R10SplitWings

variable {V : Type*}

/-- **§4.2.2 Split-Wing Closure (`host_R10_split_wings`):**
    If `5` rows inside `Rows` split cleanly into two nonempty classes whose exact red neighbourhoods
    in `Y` are two `7`-sets `insert z A` and `insert z Bw` (`A, Bw` disjoint `6`-sets), then
    `cycleGraph 12 ⊑ R ∨ cycleGraph 12 ⊑ B ∨ cycleGraph 12 ⊑ G`! -/
private lemma host_R10_split_wings [Fintype V] [DecidableEq V]
    {R B G : SimpleGraph V} [DecidableRel R.Adj] [DecidableRel B.Adj] [DecidableRel G.Adj]
    (hcov : ∀ u v, u ≠ v → R.Adj u v ∨ B.Adj u v ∨ G.Adj u v)
    (hRB : Disjoint R B)
    {Rows Y : Finset V} (hRows : Rows.card = 10) (_hY : Y.card = 13) (hdisj : Disjoint Rows Y)
    (hRB_cross : ∀ r ∈ Rows, ∀ y ∈ Y, R.Adj r y ∨ B.Adj r y)
    {A Bw : Finset V} {z : V} (hA : A.card = 6) (hBw : Bw.card = 6)
    (hDAB : Disjoint A Bw) (hzA : z ∉ A) (hzBw : z ∉ Bw)
    (hAsub : A ⊆ Y) (hBwsub : Bw ⊆ Y) (hzY : z ∈ Y)
    {X1 X2 : Finset V} (hX1sub : X1 ⊆ Rows) (hX2sub : X2 ⊆ Rows)
    (hDX : Disjoint X1 X2) (hX1ne : X1.Nonempty) (hX2ne : X2.Nonempty) (hXsum : X1.card + X2.card = 5)
    (hX1R : ∀ x ∈ X1, Y.filter (R.Adj x) = insert z A)
    (hX2R : ∀ x ∈ X2, Y.filter (R.Adj x) = insert z Bw) :
    cycleGraph 12 ⊑ R ∨ cycleGraph 12 ⊑ B ∨ cycleGraph 12 ⊑ G := by
  classical
  by_contra hno
  have hnoR : ¬ cycleGraph 12 ⊑ R := fun h => hno (Or.inl h)
  have hnoB : ¬ cycleGraph 12 ⊑ B := fun h => hno (Or.inr (Or.inl h))
  have hnoG : ¬ cycleGraph 12 ⊑ G := fun h => hno (Or.inr (Or.inr h))
  have hdisj_RB : ∀ u v, ¬ (R.Adj u v ∧ B.Adj u v) := fun u v ⟨h1, h2⟩ => by
    have h0 : (R ⊓ B).Adj u v := ⟨h1, h2⟩
    rw [disjoint_iff.mp hRB] at h0; exact h0
  -- Step 1: No row `r ∈ Rows` sees BOTH `a ∈ A` and `b ∈ Bw` in red!
  have hno_bridge : ∀ r ∈ Rows, ∀ a ∈ A, ∀ b ∈ Bw, ¬ (R.Adj r a ∧ R.Adj r b) := by
    intro r hr a ha b hb ⟨hra, hrb⟩
    have hrNotX1 : r ∉ X1 := fun hr1 => by
      have hb_in : b ∈ insert z A := (hX1R r hr1) ▸ mem_filter.mpr ⟨hBwsub hb, hrb⟩
      rcases mem_insert.mp hb_in with rfl | hbA
      · exact hzBw hb
      · exact Finset.disjoint_left.mp hDAB hbA hb
    have hrNotX2 : r ∉ X2 := fun hr2 => by
      have ha_in : a ∈ insert z Bw := (hX2R r hr2) ▸ mem_filter.mpr ⟨hAsub ha, hra⟩
      rcases mem_insert.mp ha_in with rfl | haBw
      · exact hzA ha
      · exact Finset.disjoint_left.mp hDAB ha haBw
    have hX1_fullA : ∀ x ∈ X1, ∀ y ∈ A, R.Adj x y := fun x hx y hy =>
      (mem_filter.mp ((hX1R x hx).symm ▸ mem_insert_of_mem hy)).2
    have hX2_fullB : ∀ x ∈ X2, ∀ y ∈ Bw, R.Adj x y := fun x hx y hy =>
      (mem_filter.mp ((hX2R x hx).symm ▸ mem_insert_of_mem hy)).2
    have hX1_z : ∀ x ∈ X1, R.Adj x z := fun x hx =>
      (mem_filter.mp ((hX1R x hx).symm ▸ mem_insert_self z A)).2
    have hX2_z : ∀ x ∈ X2, R.Adj x z := fun x hx =>
      (mem_filter.mp ((hX2R x hx).symm ▸ mem_insert_self z Bw)).2
    have hc1 : 1 ≤ X1.card := card_pos.mpr hX1ne
    have hc2 : 1 ≤ X2.card := card_pos.mpr hX2ne
    obtain ⟨x1, hx1⟩ := hX1ne
    obtain ⟨x2, hx2⟩ := hX2ne
    -- Path 1: `r - a - (odd path of length `2*c1 - 1` from `a` to `x1` in `X1 × A`) - z` (total length `2*c1 + 1`)!
    obtain ⟨f1, hf1i, hf1m, hf10, hf1e, hf1a⟩ :=
      full_bip_path_odd (hdisj.mono hX1sub hAsub) hX1_fullA hc1 (le_refl _) (by omega) ha hx1
    obtain ⟨f2, hf2i, hf2m, hf20, hf2e, hf2a⟩ :=
      full_bip_path_odd (hdisj.mono hX2sub hBwsub) hX2_fullB hc2 (le_refl _) (by omega) hb hx2
    let p1 : Fin (2 * X1.card + 1 + 1) → V := fun i =>
      if h0 : i.val = 0 then r
      else if hlast : i.val = 2 * X1.card + 1 then z
      else f1 ⟨i.val - 1, by omega⟩
    let p2 : Fin (2 * X2.card + 1 + 1) → V := fun i =>
      if h0 : i.val = 0 then r
      else if hlast : i.val = 2 * X2.card + 1 then z
      else f2 ⟨i.val - 1, by omega⟩
    have hrz : r ≠ z := fun h => Finset.disjoint_left.mp hdisj hr (h ▸ hzY)
    have hrNot1 : r ∉ X1 ∪ A := by
      simp only [mem_union, not_or]; exact ⟨hrNotX1, fun h => Finset.disjoint_left.mp hdisj hr (hAsub h)⟩
    have hzNot1 : z ∉ X1 ∪ A := by
      simp only [mem_union, not_or]; exact ⟨fun h => Finset.disjoint_left.mp hdisj (hX1sub h) hzY, hzA⟩
    have hrNot2 : r ∉ X2 ∪ Bw := by
      simp only [mem_union, not_or]; exact ⟨hrNotX2, fun h => Finset.disjoint_left.mp hdisj hr (hBwsub h)⟩
    have hzNot2 : z ∉ X2 ∪ Bw := by
      simp only [mem_union, not_or]; exact ⟨fun h => Finset.disjoint_left.mp hdisj (hX2sub h) hzY, hzBw⟩
    have hp1i : Function.Injective p1 := fun i j hij => by
      dsimp only [p1] at hij
      by_cases hi0 : i.val = 0 <;> by_cases hj0 : j.val = 0
      · exact Fin.ext (by omega)
      · rw [dite_eq_left hi0, dite_eq_right hj0] at hij; split_ifs at hij
        · exact (hrz hij).elim
        · exact (hrNot1 (hij ▸ hf1m _)).elim
      · rw [dite_eq_right hi0, dite_eq_left hj0] at hij; split_ifs at hij
        · exact (hrz hij.symm).elim
        · exact (hrNot1 (hij.symm ▸ hf1m _)).elim
      · rw [dite_eq_right hi0, dite_eq_right hj0] at hij
        by_cases hil : i.val = 2 * X1.card + 1 <;> by_cases hjl : j.val = 2 * X1.card + 1
        · exact Fin.ext (by omega)
        · rw [dite_eq_left hil, dite_eq_right hjl] at hij; exact (hzNot1 (hij ▸ hf1m _)).elim
        · rw [dite_eq_right hil, dite_eq_left hjl] at hij; exact (hzNot1 (hij.symm ▸ hf1m _)).elim
        · rw [dite_eq_right hil, dite_eq_right hjl] at hij
          have := congrArg Fin.val (hf1i hij); dsimp only at this; exact Fin.ext (by omega)
    have hp2i : Function.Injective p2 := fun i j hij => by
      dsimp only [p2] at hij
      by_cases hi0 : i.val = 0 <;> by_cases hj0 : j.val = 0
      · exact Fin.ext (by omega)
      · rw [dite_eq_left hi0, dite_eq_right hj0] at hij; split_ifs at hij
        · exact (hrz hij).elim
        · exact (hrNot2 (hij ▸ hf2m _)).elim
      · rw [dite_eq_right hi0, dite_eq_left hj0] at hij; split_ifs at hij
        · exact (hrz hij.symm).elim
        · exact (hrNot2 (hij.symm ▸ hf2m _)).elim
      · rw [dite_eq_right hi0, dite_eq_right hj0] at hij
        by_cases hil : i.val = 2 * X2.card + 1 <;> by_cases hjl : j.val = 2 * X2.card + 1
        · exact Fin.ext (by omega)
        · rw [dite_eq_left hil, dite_eq_right hjl] at hij; exact (hzNot2 (hij ▸ hf2m _)).elim
        · rw [dite_eq_right hil, dite_eq_left hjl] at hij; exact (hzNot2 (hij.symm ▸ hf2m _)).elim
        · rw [dite_eq_right hil, dite_eq_right hjl] at hij
          have := congrArg Fin.val (hf2i hij); dsimp only at this; exact Fin.ext (by omega)
    have hp1a : ∀ i : Fin (2 * X1.card + 1), R.Adj (p1 ⟨i.val, by omega⟩) (p1 ⟨i.val + 1, by omega⟩) := fun i => by
      dsimp only [p1]; by_cases hi0 : i.val = 0
      · rw [dite_eq_left hi0, dite_eq_right (by omega), dite_eq_right (by omega)]
        have hidx : (⟨i.val + 1 - 1, by omega⟩ : Fin (2 * X1.card - 1 + 1)) = ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [hidx, hf10]; exact hra
      · by_cases hil : i.val + 1 = 2 * X1.card + 1
        · rw [dite_eq_right hi0, dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left hil]
          have hidx : (⟨i.val - 1, by omega⟩ : Fin (2 * X1.card - 1 + 1)) = ⟨2 * X1.card - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [hidx, hf1e]; exact hX1_z x1 hx1
        · rw [dite_eq_right hi0, dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right hil]
          have hst := hf1a ⟨i.val - 1, by have := i.isLt; omega⟩
          have hidx : (⟨i.val + 1 - 1, by omega⟩ : Fin (2 * X1.card - 1 + 1)) = ⟨i.val - 1 + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [hidx]; exact hst
    have hp2a : ∀ i : Fin (2 * X2.card + 1), R.Adj (p2 ⟨i.val, by omega⟩) (p2 ⟨i.val + 1, by omega⟩) := fun i => by
      dsimp only [p2]; by_cases hi0 : i.val = 0
      · rw [dite_eq_left hi0, dite_eq_right (by omega), dite_eq_right (by omega)]
        have hidx : (⟨i.val + 1 - 1, by omega⟩ : Fin (2 * X2.card - 1 + 1)) = ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [hidx, hf20]; exact hrb
      · by_cases hil : i.val + 1 = 2 * X2.card + 1
        · rw [dite_eq_right hi0, dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left hil]
          have hidx : (⟨i.val - 1, by omega⟩ : Fin (2 * X2.card - 1 + 1)) = ⟨2 * X2.card - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [hidx, hf2e]; exact hX2_z x2 hx2
        · rw [dite_eq_right hi0, dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right hil]
          have hst := hf2a ⟨i.val - 1, by have := i.isLt; omega⟩
          have hidx : (⟨i.val + 1 - 1, by omega⟩ : Fin (2 * X2.card - 1 + 1)) = ⟨i.val - 1 + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [hidx]; exact hst
    have hD12 : Disjoint (X1 ∪ A) (X2 ∪ Bw) := by
      rw [Finset.disjoint_union_left]
      exact ⟨Finset.disjoint_union_right.mpr ⟨hDX, hdisj.mono hX1sub hBwsub⟩,
        Finset.disjoint_union_right.mpr ⟨(hdisj.mono hX2sub hAsub).symm, hDAB⟩⟩
    have hcyc : HasCycleIn R univ ((2 * X1.card + 1) + (2 * X2.card + 1)) :=
      HasCycleIn.of_two_paths (u := r) (v := z) (by omega) (by omega) hp1i hp2i
        (fun _ => mem_univ _) (fun _ => mem_univ _)
        (by dsimp only [p1]; rw [dite_eq_left rfl]) (by dsimp only [p1]; rw [dite_eq_right (by omega), dite_eq_left rfl])
        (by dsimp only [p2]; rw [dite_eq_left rfl]) (by dsimp only [p2]; rw [dite_eq_right (by omega), dite_eq_left rfl]) hp1a hp2a
        (fun i j hj1 hj2 heq => by
          dsimp only [p2] at heq; rw [dite_eq_right (by omega), dite_eq_right (by omega)] at heq
          dsimp only [p1] at heq; split_ifs at heq
          · exact hrNot2 (heq ▸ hf2m _)
          · exact hzNot2 (heq ▸ hf2m _)
          · exact Finset.disjoint_left.mp hD12 (hf1m _) (heq ▸ hf2m _))
    have hlen : (2 * X1.card + 1) + (2 * X2.card + 1) = 12 := by omega
    rw [hlen] at hcyc
    exact hnoR (hcyc.to_cycleGraph (by decide))
  -- Step 2: Partition `Rows = R_A ∪ R_B` with `|R_A| = 5`, `|R_B| = 5`, `X1 ⊆ R_A`, `X2 ⊆ R_B`,
  -- `R_A × Bw` full blue, and `R_B × A` full blue!
  let FA := Rows.filter fun r => ∃ a ∈ A, R.Adj r a
  let FB := Rows.filter fun r => ∃ b ∈ Bw, R.Adj r b
  have hDFAB : Disjoint FA FB := by
    rw [Finset.disjoint_left]; intro r h1 h2
    obtain ⟨a, ha, hra⟩ := (mem_filter.mp h1).2
    obtain ⟨b, hb, hrb⟩ := (mem_filter.mp h2).2
    exact hno_bridge r (mem_filter.mp h1).1 a ha b hb ⟨hra, hrb⟩
  have hno_blue_k66 : ∀ (R6 W6 : Finset V), R6 ⊆ Rows → W6 ⊆ Y → R6.card = 6 → W6.card = 6 →
      (∀ r ∈ R6, ∀ y ∈ W6, B.Adj r y) → False := fun R6 W6 hR6 hW6 hcR hcW hfull => by
    have hD6 : Disjoint R6 W6 := hdisj.mono hR6 hW6
    have hmiss0 : ((R6 ×ˢ W6).filter fun p => ¬ B.Adj p.1 p.2).card ≤ 4 := by
      have hemp : ((R6 ×ˢ W6).filter fun p => ¬ B.Adj p.1 p.2) = ∅ := by
        rw [filter_eq_empty_iff]; intro ⟨r, y⟩ hry; push Not
        exact hfull r (mem_product.mp hry).1 y (mem_product.mp hry).2
      rw [hemp, card_empty]; omega
    exact hnoB (green_c12_of_6x6_le4 hcR hcW hD6 hmiss0)
  have hFA_le5 : FA.card ≤ 5 := by
    by_contra h6; push Not at h6
    obtain ⟨R6, hR6sub, hR6c⟩ := exists_subset_card_eq (show 6 ≤ FA.card by omega)
    refine hno_blue_k66 R6 Bw (hR6sub.trans (filter_subset _ _)) hBwsub hR6c hBw fun r hr b hb => ?_
    have hrFA := hR6sub hr
    have hrRows := (mem_filter.mp hrFA).1
    obtain ⟨a, ha, hra⟩ := (mem_filter.mp hrFA).2
    exact (hRB_cross r hrRows b (hBwsub hb)).resolve_left fun hrb => hno_bridge r hrRows a ha b hb ⟨hra, hrb⟩
  have hFB_le5 : FB.card ≤ 5 := by
    by_contra h6; push Not at h6
    obtain ⟨R6, hR6sub, hR6c⟩ := exists_subset_card_eq (show 6 ≤ FB.card by omega)
    refine hno_blue_k66 R6 A (hR6sub.trans (filter_subset _ _)) hAsub hR6c hA fun r hr a ha => ?_
    have hrFB := hR6sub hr
    have hrRows := (mem_filter.mp hrFB).1
    obtain ⟨b, hb, hrb⟩ := (mem_filter.mp hrFB).2
    exact (hRB_cross r hrRows a (hAsub ha)).resolve_left fun hra => hno_bridge r hrRows a ha b hb ⟨hra, hrb⟩
  let Rest := Rows \ (FA ∪ FB)
  have hRest_card : Rest.card = 10 - (FA.card + FB.card) := by
    have hsub : FA ∪ FB ⊆ Rows := union_subset (filter_subset _ _) (filter_subset _ _)
    rw [card_sdiff_of_subset hsub, card_union_of_disjoint hDFAB, hRows]
  obtain ⟨RestA, hRestAsub, hRestAc⟩ := exists_subset_card_eq (show 5 - FA.card ≤ Rest.card by omega)
  let RA := FA ∪ RestA
  let RB := Rows \ RA
  have hRAsub : RA ⊆ Rows := union_subset (filter_subset _ _) (hRestAsub.trans sdiff_subset)
  have hRBsub : RB ⊆ Rows := sdiff_subset
  have hDRARB : Disjoint RA RB := disjoint_sdiff
  have hURARB : RA ∪ RB = Rows := union_sdiff_of_subset hRAsub
  have hRA5 : RA.card = 5 := by
    have hd : Disjoint FA RestA :=
      Finset.disjoint_of_subset_right hRestAsub (Finset.disjoint_of_subset_left subset_union_left disjoint_sdiff)
    rw [card_union_of_disjoint hd, hRestAc]; omega
  have hRB5 : RB.card = 5 := by
    rw [card_sdiff_of_subset hRAsub, hRows, hRA5]
  have hRA_fullB : ∀ r ∈ RA, ∀ b ∈ Bw, B.Adj r b := by
    intro r hr b hb
    refine (hRB_cross r (hRAsub hr) b (hBwsub hb)).resolve_left fun hrb => ?_
    have hrFB : r ∈ FB := mem_filter.mpr ⟨hRAsub hr, b, hb, hrb⟩
    rcases mem_union.mp hr with hrFA | hrRest
    · exact Finset.disjoint_left.mp hDFAB hrFA hrFB
    · exact (mem_sdiff.mp (hRestAsub hrRest)).2 (mem_union_right _ hrFB)
  have hRB_fullA : ∀ r ∈ RB, ∀ a ∈ A, B.Adj r a := by
    intro r hr a ha
    refine (hRB_cross r (hRBsub hr) a (hAsub ha)).resolve_left fun hra => ?_
    have hrFA : r ∈ FA := mem_filter.mpr ⟨hRBsub hr, a, ha, hra⟩
    exact (mem_sdiff.mp hr).2 (mem_union_left _ hrFA)
  have hX1_RA : X1 ⊆ RA := fun x hx => by
    obtain ⟨a, ha⟩ := card_pos.mp (by omega : 0 < A.card)
    have hxa : R.Adj x a := (mem_filter.mp ((hX1R x hx).symm ▸ mem_insert_of_mem ha)).2
    exact mem_union_left _ (mem_filter.mpr ⟨hX1sub hx, a, ha, hxa⟩)
  have hX2_RB : X2 ⊆ RB := fun x hx => by
    obtain ⟨b, hb⟩ := card_pos.mp (by omega : 0 < Bw.card)
    have hxb : R.Adj x b := (mem_filter.mp ((hX2R x hx).symm ▸ mem_insert_of_mem hb)).2
    refine mem_sdiff.mpr ⟨hX2sub hx, fun hRA => ?_⟩
    exact hdisj_RB x b ⟨hxb, hRA_fullB x hRA b hb⟩
  -- Step 3: Own-wing blue edges (in `RA × A` or `RB × Bw`) have NO disjoint pair and NO two at the same row!
  have hno_own_disj_same : ∀ {R1 R2 W1 W2 : Finset V},
      R1 ⊆ Rows → R2 ⊆ Rows → W1 ⊆ Y → W2 ⊆ Y →
      Disjoint R1 R2 → Disjoint W1 W2 →
      R1.card = 5 → R2.card = 5 → W1.card = 6 → W2.card = 6 →
      (∀ r ∈ R1, ∀ w ∈ W2, B.Adj r w) → (∀ r ∈ R2, ∀ w ∈ W1, B.Adj r w) →
      ∀ p1 ∈ R1, ∀ p2 ∈ R1, p1 ≠ p2 → ∀ a1 ∈ W1, ∀ a2 ∈ W1, a1 ≠ a2 →
      ¬ (B.Adj p1 a1 ∧ B.Adj p2 a2) := by
    intro R1 R2 W1 W2 hR1 hR2 hW1 hW2 hDR hDW hcR1 hcR2 hcW1 hcW2 h12 h21 p1 hp1 p2 hp2 hp12 a1 ha1 a2 ha2 ha12 ⟨he1, he2⟩
    have hpathR := full_bip_path_row (hdisj.mono hR1 hW2) h12 (m := 3) (by decide) (by omega) (by omega) hp1 hp2 hp12
    have hpathA := full_bip_path (hdisj.mono hR2 hW1) h21 (m := 2) (by decide) (by omega) (by omega) ha1 ha2 ha12
    have hD12 : Disjoint (R1 ∪ W2) (R2 ∪ W1) := by
      rw [Finset.disjoint_union_left]
      exact ⟨Finset.disjoint_union_right.mpr ⟨hDR, hdisj.mono hR1 hW1⟩,
        Finset.disjoint_union_right.mpr ⟨(hdisj.mono hR2 hW2).symm, hDW.symm⟩⟩
    exact hnoB (cycle12_of_two_disj_links hD12 (by decide) (by decide) rfl hp12 (mem_union_left _ hp1) (mem_union_left _ hp2)
      hpathR hpathA he1 he2)
  have hno_own_disj_cross : ∀ p ∈ RA, ∀ a ∈ A, ∀ q ∈ RB, ∀ b ∈ Bw, ¬ (B.Adj p a ∧ B.Adj q b) := by
    intro p hp a ha q hq b hb ⟨hpa, hqb⟩
    have hpath1 := full_bip_path_odd (hdisj.mono hRAsub hBwsub) hRA_fullB (m := 3) (by decide) (by omega) (by omega) hb hp
    have hpath2' := full_bip_path_odd (hdisj.mono hRBsub hAsub) hRB_fullA (m := 3) (by decide) (by omega) (by omega) ha hq
    have hD12 : Disjoint (RA ∪ Bw) (RB ∪ A) := by
      rw [Finset.disjoint_union_left]
      exact ⟨Finset.disjoint_union_right.mpr ⟨hDRARB, hdisj.mono hRAsub hAsub⟩,
        Finset.disjoint_union_right.mpr ⟨(hdisj.mono hRBsub hBwsub).symm, hDAB.symm⟩⟩
    have hbp : b ≠ p := fun h => Finset.disjoint_left.mp hdisj (hRAsub hp) (h ▸ hBwsub hb)
    exact hnoB (cycle12_of_two_disj_links hD12 (by decide) (by decide) rfl hbp
      (mem_union_right _ hb) (mem_union_left _ hp) hpath1 hpath2'.symm hqb.symm hpa)
  have hno_own_row_wedge : ∀ {R1 R2 W1 : Finset V},
      R1 ⊆ Rows → R2 ⊆ Rows → W1 ⊆ Y → Disjoint R1 R2 →
      R2.card = 5 → W1.card = 6 → (∀ r ∈ R2, ∀ w ∈ W1, B.Adj r w) →
      ∀ p ∈ R1, ∀ a1 ∈ W1, ∀ a2 ∈ W1, a1 ≠ a2 → ¬ (B.Adj p a1 ∧ B.Adj p a2) := by
    intro R1 R2 W1 hR1 hR2 hW1 hDR hcR2 hcW1 h21 p hp a1 ha1 a2 ha2 ha12 ⟨he1, he2⟩
    have hpath := full_bip_path (hdisj.mono hR2 hW1) h21 (m := 5) (by decide) (by omega) (by omega) ha1 ha2 ha12
    have hpNot : p ∉ R2 ∪ W1 := by
      simp only [mem_union, not_or]
      exact ⟨Finset.disjoint_left.mp hDR hp, fun h => Finset.disjoint_left.mp hdisj (hR1 hp) (hW1 h)⟩
    exact hnoB (cycle12_of_path10_wedge hpNot ha12 hpath he1 he2)
  -- Symmetric core: once all own-wing blue edges lie at a single label `u ∈ W1` (with `W2 × R2` full red!),
  -- derive `False`!
  have hcore : ∀ {R1 R2 W1 W2 X1' : Finset V},
      R1 ⊆ Rows → R2 ⊆ Rows → W1 ⊆ Y → W2 ⊆ Y →
      Disjoint R1 R2 → Disjoint W1 W2 → z ∉ W1 → z ∉ W2 →
      R1.card = 5 → R2.card = 5 → W1.card = 6 → W2.card = 6 →
      (∀ r ∈ R1, ∀ w ∈ W2, B.Adj r w) → (∀ r ∈ R2, ∀ w ∈ W1, B.Adj r w) →
      X1' ⊆ R1 → X1'.Nonempty → (∀ x ∈ X1', ∀ w ∈ W1, R.Adj x w) →
      (∃ u ∈ W1, (∀ r ∈ R1, ∀ w ∈ W1, w ≠ u → R.Adj r w) ∧ (∀ r ∈ R2, ∀ w ∈ W2, R.Adj r w)) →
      False := by
    intro R1 R2 W1 W2 X1' hR1 hR2 hW1 hW2 hDR hDW hzW1 hzW2 hcR1 hcR2 hcW1 hcW2 hB12 hB21 hX1' hX1'ne hX1'R ⟨u, huW1, hR1_all, hR2_all⟩
    -- (a) At most 1 blue link between `W1` and `W2`!
    have hB_cross_le1 : ((W1 ×ˢ W2).filter fun p => B.Adj p.1 p.2).card ≤ 1 := by
      refine card_le_one.mpr fun ⟨a1, b1⟩ h1 ⟨a2, b2⟩ h2 => ?_
      obtain ⟨h1m, h1B⟩ := mem_filter.mp h1; obtain ⟨ha1, hb1⟩ := mem_product.mp h1m
      obtain ⟨h2m, h2B⟩ := mem_filter.mp h2; obtain ⟨ha2, hb2⟩ := mem_product.mp h2m
      by_contra hne
      by_cases ha : a1 = a2
      · subst ha
        have hb : b1 ≠ b2 := fun h => hne (by subst h; rfl)
        have hpath := full_bip_path (hdisj.mono hR1 hW2) hB12 (m := 5) (by decide) (by omega) (by omega) hb1 hb2 hb
        have haNot : a1 ∉ R1 ∪ W2 := by
          simp only [mem_union, not_or]
          exact ⟨fun h => Finset.disjoint_left.mp hdisj (hR1 h) (hW1 ha1), Finset.disjoint_left.mp hDW ha1⟩
        exact hnoB (cycle12_of_path10_wedge haNot hb hpath h1B h2B)
      · by_cases hb : b1 = b2
        · subst hb
          have hpath := full_bip_path (hdisj.mono hR2 hW1) hB21 (m := 5) (by decide) (by omega) (by omega) ha1 ha2 ha
          have hbNot : b1 ∉ R2 ∪ W1 := by
            simp only [mem_union, not_or]
            exact ⟨fun h => Finset.disjoint_left.mp hdisj (hR2 h) (hW2 hb1), Finset.disjoint_right.mp hDW hb1⟩
          exact hnoB (cycle12_of_path10_wedge hbNot ha hpath h1B.symm h2B.symm)
        · have hpath1 := full_bip_path (hdisj.mono hR2 hW1) hB21 (m := 3) (by decide) (by omega) (by omega) ha1 ha2 ha
          have hpath2 := full_bip_path (hdisj.mono hR1 hW2) hB12 (m := 2) (by decide) (by omega) (by omega) hb1 hb2 hb
          have hD12 : Disjoint (R2 ∪ W1) (R1 ∪ W2) := by
            rw [Finset.disjoint_union_left]
            exact ⟨Finset.disjoint_union_right.mpr ⟨hDR.symm, hdisj.mono hR2 hW2⟩,
              Finset.disjoint_union_right.mpr ⟨(hdisj.mono hR1 hW1).symm, hDW⟩⟩
          exact hnoB (cycle12_of_two_disj_links hD12 (by decide) (by decide) rfl ha
            (mem_union_right _ ha1) (mem_union_right _ ha2) hpath1 hpath2 h1B h2B)
    -- Helper: any two `a1 ≠ a2 ∈ W1` have a red 4-path in `R1 × W1`!
    have hR1_path4 : ∀ a1 ∈ W1, ∀ a2 ∈ W1, a1 ≠ a2 → HasPathIn R (R1 ∪ W1) 4 a1 a2 := by
      intro a1 ha1 a2 ha2 ha12
      obtain ⟨x0, hx0⟩ := hX1'ne
      have hx0R1 : x0 ∈ R1 := hX1' hx0
      obtain ⟨a3, ha3⟩ := card_pos.mp (by
        have h1 : (((W1.erase u).erase a1).erase a2).card ≥ 3 := by
          have : (W1.erase u).card = 5 := by rw [card_erase_of_mem huW1, hcW1]
          have hle1 : ((W1.erase u).erase a1).card ≥ 4 := by
            by_cases h : a1 ∈ W1.erase u <;> [rw [card_erase_of_mem h]; rw [erase_eq_of_notMem h]] <;> omega
          by_cases h : a2 ∈ (W1.erase u).erase a1 <;> [rw [card_erase_of_mem h]; rw [erase_eq_of_notMem h]] <;> omega
        omega : 0 < (((W1.erase u).erase a1).erase a2).card)
      have ha3a2 : a3 ≠ a2 := (mem_erase.mp ha3).1
      have ha3a1 : a3 ≠ a1 := (mem_erase.mp (erase_subset _ _ ha3)).1
      have ha3u : a3 ≠ u := (mem_erase.mp (erase_subset _ _ (erase_subset _ _ ha3))).1
      have ha3W1 : a3 ∈ W1 := erase_subset _ _ (erase_subset _ _ (erase_subset _ _ ha3))
      obtain ⟨x1, hx1⟩ := card_pos.mp (by rw [card_erase_of_mem hx0R1, hcR1]; decide : 0 < (R1.erase x0).card)
      have hx1ne : x1 ≠ x0 := (mem_erase.mp hx1).1
      have hx1R1 : x1 ∈ R1 := erase_subset _ _ hx1
      -- Assign `p1, p2 ∈ {x0, x1}` so `R.Adj p1 a1` and `R.Adj p2 a2` (`x0` sees ALL of `W1`, `x1` sees `W1.erase u`)!
      have hex_rows : ∃ p1 ∈ R1, ∃ p2 ∈ R1, p1 ≠ p2 ∧ R.Adj p1 a1 ∧ R.Adj p2 a2 := by
        by_cases ha1u : a1 = u
        · exact ⟨x0, hx0R1, x1, hx1R1, hx1ne.symm, hX1'R x0 hx0 a1 ha1, hR1_all x1 hx1R1 a2 ha2 (fun h => ha12 (ha1u.trans h.symm))⟩
        · exact ⟨x1, hx1R1, x0, hx0R1, hx1ne, hR1_all x1 hx1R1 a1 ha1 ha1u, hX1'R x0 hx0 a2 ha2⟩
      obtain ⟨p1, hp1, p2, hp2, hp12, hr1, hr2⟩ := hex_rows
      have hpa1 : R.Adj p1 a3 := hR1_all p1 hp1 a3 ha3W1 ha3u
      have hpa2 : R.Adj p2 a3 := hR1_all p2 hp2 a3 ha3W1 ha3u
      have hD1 : Disjoint R1 W1 := hdisj.mono hR1 hW1
      let f : Fin 5 → V := fun i =>
        if i.val = 0 then a1 else if i.val = 1 then p1 else if i.val = 2 then a3 else if i.val = 3 then p2 else a2
      refine ⟨f, ?_, ?_, by simp [f], by simp [f], ?_⟩
      · intro i j hij; fin_cases i <;> fin_cases j <;> simp [f] at hij ⊢
        all_goals first
          | exact ha12 hij | exact ha12 hij.symm | exact ha3a1 hij.symm | exact ha3a1 hij
          | exact ha3a2 hij | exact ha3a2 hij.symm | exact hp12 hij | exact hp12 hij.symm
          | exact Finset.disjoint_left.mp hD1 hp1 (hij ▸ ha1) | exact Finset.disjoint_left.mp hD1 hp1 (hij.symm ▸ ha1)
          | exact Finset.disjoint_left.mp hD1 hp2 (hij ▸ ha1) | exact Finset.disjoint_left.mp hD1 hp2 (hij.symm ▸ ha1)
          | exact Finset.disjoint_left.mp hD1 hp1 (hij ▸ ha2) | exact Finset.disjoint_left.mp hD1 hp1 (hij.symm ▸ ha2)
          | exact Finset.disjoint_left.mp hD1 hp2 (hij ▸ ha2) | exact Finset.disjoint_left.mp hD1 hp2 (hij.symm ▸ ha2)
          | exact Finset.disjoint_left.mp hD1 hp1 (hij ▸ ha3W1) | exact Finset.disjoint_left.mp hD1 hp1 (hij.symm ▸ ha3W1)
          | exact Finset.disjoint_left.mp hD1 hp2 (hij ▸ ha3W1)
      · intro i; fin_cases i <;> simp [f, ha1, ha2, ha3W1, hp1, hp2]
      · intro i; fin_cases i <;> simp [f, hr1.symm, hpa1, hpa2.symm, hr2]
    -- Split on whether `u` or `z` has `≥ 2` red contacts in `R1`!
    by_cases hdeg2 : 2 ≤ (R1.filter fun r => R.Adj r u).card ∨ 2 ≤ (R1.filter fun r => R.Adj r z).card
    · -- Case 4a: ANY `a1 ≠ a2 ∈ W1` have a red `10`-path in `R1 ∪ insert z W1` (avoiding `W2`), so `≤ 1` red link `W1 × W2`!
      have hR1_path10 : ∀ a1 ∈ W1, ∀ a2 ∈ W1, a1 ≠ a2 → HasPathIn R (R1 ∪ insert z W1) 10 a1 a2 := by
        intro a1 ha1 a2 ha2 ha12
        have hD1 : Disjoint R1 W1 := hdisj.mono hR1 hW1
        rcases hdeg2 with hu2 | hz2
        · have hbp := bipPath_of_deg_ge_m_and_2 (R := R.Adj) (m := 5) (by decide) hcR1 hcW1
            (fun r hr => by
              have hsub : W1.erase u ⊆ W1.filter (R.Adj r) := fun w hw =>
                mem_filter.mpr ⟨erase_subset _ _ hw, hR1_all r hr w (erase_subset _ _ hw) (mem_erase.mp hw).1⟩
              exact (by rw [card_erase_of_mem huW1, hcW1] : 5 = (W1.erase u).card) ▸ card_le_card hsub)
            (fun w hw => by
              by_cases hwu : w = u
              · subst hwu; exact hu2
              · have hEq : R1.filter (fun r => R.Adj r w) = R1 := by
                  ext r; simp only [mem_filter, and_iff_left_iff_imp]; exact fun hr => hR1_all r hr w hw hwu
                rw [hEq, hcR1]; omega)
            ha1 ha2 ha12
          exact (hasPathIn_of_bipPath hD1 hbp).mono_set (union_subset_union_right (subset_insert z W1))
        · by_cases ha_u : a1 ≠ u ∧ a2 ≠ u
          · let L6 := insert z (W1.erase u)
            have hL6 : L6.card = 6 := by
              rw [card_insert_of_notMem (fun h => hzW1 (erase_subset _ _ h)), card_erase_of_mem huW1, hcW1]
            have hD1' : Disjoint R1 L6 := hdisj.mono hR1 (insert_subset hzY ((erase_subset _ _).trans hW1))
            have hbp := bipPath_of_deg_ge_m_and_2 (R := R.Adj) (m := 5) (by decide) hcR1 hL6
              (fun r hr => by
                have hsub : W1.erase u ⊆ L6.filter (R.Adj r) := fun w hw =>
                  mem_filter.mpr ⟨mem_insert_of_mem hw, hR1_all r hr w (erase_subset _ _ hw) (mem_erase.mp hw).1⟩
                exact (by rw [card_erase_of_mem huW1, hcW1] : 5 = (W1.erase u).card) ▸ card_le_card hsub)
              (fun w hw => by
                rcases mem_insert.mp hw with rfl | hw1
                · exact hz2
                · have hEq : R1.filter (fun r => R.Adj r w) = R1 := by
                    ext r; simp only [mem_filter, and_iff_left_iff_imp]
                    exact fun hr => hR1_all r hr w (erase_subset _ _ hw1) (mem_erase.mp hw1).1
                  rw [hEq, hcR1]; omega)
              (mem_insert_of_mem (mem_erase.mpr ⟨ha_u.1, ha1⟩))
              (mem_insert_of_mem (mem_erase.mpr ⟨ha_u.2, ha2⟩)) ha12
            exact (hasPathIn_of_bipPath hD1' hbp).mono_set
              (union_subset_union_right (insert_subset_insert z (erase_subset u W1)))
          · -- One of `a1, a2` equals `u`: start at `u - x0 - a' - (8-path in (R1.erase x0) × (W1.erase u))`!
            have hFrom_u : ∀ v ∈ W1, v ≠ u → HasPathIn R (R1 ∪ W1) 10 u v := by
              intro v hv hvu
              obtain ⟨x0, hx0⟩ := hX1'ne
              have hx0R1 : x0 ∈ R1 := hX1' hx0
              obtain ⟨a', ha'⟩ := card_pos.mp (by
                rw [card_erase_of_mem (mem_erase.mpr ⟨hvu, hv⟩), card_erase_of_mem huW1, hcW1]; decide : 0 < ((W1.erase u).erase v).card)
              have ha'v : a' ≠ v := (mem_erase.mp ha').1
              have ha'W : a' ∈ W1.erase u := erase_subset _ _ ha'
              have hfull' : ∀ r ∈ R1.erase x0, ∀ w ∈ W1.erase u, R.Adj r w := fun r hr w hw =>
                hR1_all r (erase_subset _ _ hr) w (erase_subset _ _ hw) (mem_erase.mp hw).1
              have hD' : Disjoint (R1.erase x0) (W1.erase u) := hD1.mono (erase_subset _ _) (erase_subset _ _)
              obtain ⟨p, hpi, hpm, hp0, hp8, hpa⟩ :=
                full_bip_path hD' hfull' (m := 4) (by decide) (by rw [card_erase_of_mem hx0R1, hcR1])
                  (by rw [card_erase_of_mem huW1, hcW1]) ha'W (mem_erase.mpr ⟨hvu, hv⟩) ha'v
              let f : Fin 11 → V := fun i => if i.val = 0 then u else if i.val = 1 then x0 else p ⟨i.val - 2, by omega⟩
              have huNot : u ∉ R1.erase x0 ∪ W1.erase u := by
                simp only [mem_union, not_or]
                exact ⟨fun h => Finset.disjoint_left.mp hD1 (erase_subset _ _ h) huW1, notMem_erase _ _⟩
              have hx0Not : x0 ∉ R1.erase x0 ∪ W1.erase u := by
                simp only [mem_union, not_or]
                exact ⟨notMem_erase _ _, fun h => Finset.disjoint_left.mp hD1 hx0R1 (erase_subset _ _ h)⟩
              have hux0 : u ≠ x0 := fun h => Finset.disjoint_left.mp hD1 hx0R1 (h ▸ huW1)
              refine ⟨f, ?_, ?_, by simp [f], by dsimp only [f]; rw [ite_eq_right (by decide), ite_eq_right (by decide)]; exact hp8, ?_⟩
              · intro i j hij; dsimp only [f] at hij
                by_cases hi0 : i.val = 0 <;> by_cases hj0 : j.val = 0
                · exact Fin.ext (by omega)
                · rw [ite_eq_left hi0, ite_eq_right hj0] at hij; split_ifs at hij
                  · exact (hux0 hij).elim
                  · exact (huNot (hij ▸ hpm _)).elim
                · rw [ite_eq_right hi0, ite_eq_left hj0] at hij; split_ifs at hij
                  · exact (hux0 hij.symm).elim
                  · exact (huNot (hij.symm ▸ hpm _)).elim
                · rw [ite_eq_right hi0, ite_eq_right hj0] at hij
                  by_cases hi1 : i.val = 1 <;> by_cases hj1 : j.val = 1
                  · exact Fin.ext (by omega)
                  · rw [ite_eq_left hi1, ite_eq_right hj1] at hij; exact (hx0Not (hij ▸ hpm _)).elim
                  · rw [ite_eq_right hi1, ite_eq_left hj1] at hij; exact (hx0Not (hij.symm ▸ hpm _)).elim
                  · rw [ite_eq_right hi1, ite_eq_right hj1] at hij
                    have := congrArg Fin.val (hpi hij); dsimp only at this; exact Fin.ext (by omega)
              · intro i; dsimp only [f]; split_ifs
                · exact mem_union_right _ huW1
                · exact mem_union_left _ hx0R1
                · exact union_subset_union (erase_subset _ _) (erase_subset _ _) (hpm _)
              · intro i; dsimp only [f]
                by_cases hi0 : i.val = 0
                · rw [ite_eq_left hi0, ite_eq_right (by omega), ite_eq_left (by omega)]; exact (hX1'R x0 hx0 u huW1).symm
                · by_cases hi1 : i.val = 1
                  · rw [ite_eq_right hi0, ite_eq_left hi1, ite_eq_right (by omega), ite_eq_right (by omega)]
                    have hidx : (⟨i.val + 1 - 2, by omega⟩ : Fin 9) = ⟨0, by decide⟩ := Fin.ext (by dsimp only; omega)
                    rw [hidx, hp0]; exact hX1'R x0 hx0 a' (erase_subset _ _ ha'W)
                  · rw [ite_eq_right hi0, ite_eq_right hi1, ite_eq_right (by omega), ite_eq_right (by omega)]
                    have hst := hpa ⟨i.val - 2, by have := i.isLt; omega⟩
                    have hidx : (⟨i.val + 1 - 2, by omega⟩ : Fin 9) = ⟨i.val - 2 + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
                    rw [hidx]; exact hst
            by_cases h1 : a1 = u
            · exact (h1 ▸ hFrom_u a2 ha2 (fun h => ha12 (h1.trans h.symm))).mono_set (union_subset_union_right (subset_insert z W1))
            · have h2 : a2 = u := by tauto
              exact (h2 ▸ (hFrom_u a1 ha1 h1).symm).mono_set (union_subset_union_right (subset_insert z W1))
      have hR_cross_le1 : ((W1 ×ˢ W2).filter fun p => R.Adj p.1 p.2).card ≤ 1 := by
        refine card_le_one.mpr fun ⟨a1, b1⟩ h1 ⟨a2, b2⟩ h2 => ?_
        obtain ⟨h1m, h1R⟩ := mem_filter.mp h1; obtain ⟨ha1, hb1⟩ := mem_product.mp h1m
        obtain ⟨h2m, h2R⟩ := mem_filter.mp h2; obtain ⟨ha2, hb2⟩ := mem_product.mp h2m
        by_contra hne
        by_cases ha : a1 = a2
        · subst ha
          have hb : b1 ≠ b2 := fun h => hne (by subst h; rfl)
          have hpath := full_bip_path (hdisj.mono hR2 hW2) hR2_all (m := 5) (by decide) (by omega) (by omega) hb1 hb2 hb
          have haNot : a1 ∉ R2 ∪ W2 := by
            simp only [mem_union, not_or]
            exact ⟨fun h => Finset.disjoint_left.mp hdisj (hR2 h) (hW1 ha1), Finset.disjoint_left.mp hDW ha1⟩
          exact hnoR (cycle12_of_path10_wedge haNot hb hpath h1R h2R)
        · by_cases hb : b1 = b2
          · subst hb
            have hpath := hR1_path10 a1 ha1 a2 ha2 ha
            have hbNot : b1 ∉ R1 ∪ insert z W1 := by
              simp only [mem_union, mem_insert, not_or]
              exact ⟨fun h => Finset.disjoint_left.mp hdisj (hR1 h) (hW2 hb1),
                fun h => hzW2 (h ▸ hb1), Finset.disjoint_right.mp hDW hb1⟩
            exact hnoR (cycle12_of_path10_wedge hbNot ha hpath h1R.symm h2R.symm)
          · have hpath1 := hR1_path4 a1 ha1 a2 ha2 ha
            have hpath2 := full_bip_path (hdisj.mono hR2 hW2) hR2_all (m := 3) (by decide) (by omega) (by omega) hb1 hb2 hb
            have hD12 : Disjoint (R1 ∪ W1) (R2 ∪ W2) := by
              rw [Finset.disjoint_union_left]
              exact ⟨Finset.disjoint_union_right.mpr ⟨hDR, hdisj.mono hR1 hW2⟩,
                Finset.disjoint_union_right.mpr ⟨(hdisj.mono hR2 hW1).symm, hDW⟩⟩
            exact hnoR (cycle12_of_two_disj_links hD12 (by decide) (by decide) rfl ha
              (mem_union_right _ ha1) (mem_union_right _ ha2) hpath1 hpath2 h1R h2R)
      -- Total non-green edges on `W1 × W2` is `≤ 1 + 1 = 2 ≤ 4` -> green `C_{12}`!
      have hmiss : ((W1 ×ˢ W2).filter fun p => ¬ G.Adj p.1 p.2).card ≤ 4 := by
        have hsub : ((W1 ×ˢ W2).filter fun p => ¬ G.Adj p.1 p.2) ⊆
            ((W1 ×ˢ W2).filter fun p => R.Adj p.1 p.2) ∪ ((W1 ×ˢ W2).filter fun p => B.Adj p.1 p.2) := by
          intro ⟨a, b⟩ hab
          obtain ⟨hm, hnG⟩ := mem_filter.mp hab
          obtain ⟨ha, hb⟩ := mem_product.mp hm
          have hne : a ≠ b := fun h => Finset.disjoint_left.mp hDW ha (h ▸ hb)
          rcases hcov a b hne with hR | hB | hG
          · exact mem_union_left _ (mem_filter.mpr ⟨hm, hR⟩)
          · exact mem_union_right _ (mem_filter.mpr ⟨hm, hB⟩)
          · exact (hnG hG).elim
        exact (card_le_card hsub).trans ((card_union_le _ _).trans (by omega))
      exact hnoG (green_c12_of_6x6_le4 hcW1 hcW2 hDW hmiss)
    · -- Case 4b: Both `u` and `z` have `≤ 1` red contact in `R1` -> `z` is FULL RED to `R2`, drop 1 vertex of `insert z W2`!
      push Not at hdeg2
      obtain ⟨hu1, hz1⟩ := hdeg2
      have hR2_z : ∀ q ∈ R2, R.Adj q z := by
        intro q hq
        refine (hRB_cross q (hR2 hq) z hzY).resolve_right fun hqz => ?_
        -- Pick `p ∈ R1` blue to `u` (`≥ 4` exist!) and `p' ∈ R1.erase p` blue to `z` (`≥ 4` exist!)
        have huB_ge4 : 4 ≤ (R1.filter fun r => B.Adj r u).card := by
          have hsplit := Finset.card_filter_add_card_filter_not (s := R1) (p := fun r => R.Adj r u)
          have hsub : R1.filter (fun r => ¬ R.Adj r u) ⊆ R1.filter (fun r => B.Adj r u) := fun r hr =>
            mem_filter.mpr ⟨(mem_filter.mp hr).1, (hRB_cross r (hR1 (mem_filter.mp hr).1) u (hW1 huW1)).resolve_left (mem_filter.mp hr).2⟩
          have := card_le_card hsub; omega
        have hzB_ge4 : 4 ≤ (R1.filter fun r => B.Adj r z).card := by
          have hsplit := Finset.card_filter_add_card_filter_not (s := R1) (p := fun r => R.Adj r z)
          have hsub : R1.filter (fun r => ¬ R.Adj r z) ⊆ R1.filter (fun r => B.Adj r z) := fun r hr =>
            mem_filter.mpr ⟨(mem_filter.mp hr).1, (hRB_cross r (hR1 (mem_filter.mp hr).1) z hzY).resolve_left (mem_filter.mp hr).2⟩
          have := card_le_card hsub; omega
        obtain ⟨p, hp⟩ := card_pos.mp (by omega : 0 < (R1.filter fun r => B.Adj r u).card)
        obtain ⟨p', hp'⟩ := card_pos.mp (by
          have : 3 ≤ ((R1.filter fun r => B.Adj r z).erase p).card := by
            by_cases h : p ∈ R1.filter fun r => B.Adj r z <;> [rw [card_erase_of_mem h]; rw [erase_eq_of_notMem h]] <;> omega
          omega : 0 < ((R1.filter fun r => B.Adj r z).erase p).card)
        have hpR1 : p ∈ R1 := (mem_filter.mp hp).1; have hpu : B.Adj p u := (mem_filter.mp hp).2
        have hp'ne : p' ≠ p := (mem_erase.mp hp').1
        have hp'R1 : p' ∈ R1 := (mem_filter.mp (erase_subset _ _ hp')).1
        have hp'z : B.Adj p' z := (mem_filter.mp (erase_subset _ _ hp')).2
        -- Blue 8-path `p..p'` in `R1 × W2` + blue 4-path `p - u - q - z - p'` = blue `C_{12}`!
        obtain ⟨f, hfi, hfm, hf0, hf8, hfa⟩ :=
          full_bip_path_row (hdisj.mono hR1 hW2) hB12 (m := 4) (by decide) (by omega) (by omega) hpR1 hp'R1 hp'ne.symm
        let g : Fin 5 → V := fun i =>
          if i.val = 0 then p else if i.val = 1 then u else if i.val = 2 then q else if i.val = 3 then z else p'
        have huq : u ≠ q := fun h => Finset.disjoint_left.mp hdisj (hR2 hq) (h ▸ hW1 huW1)
        have huz : u ≠ z := fun h => hzW1 (h ▸ huW1)
        have hqz_ne : q ≠ z := fun h => Finset.disjoint_left.mp hdisj (hR2 hq) (h ▸ hzY)
        have hNot : ∀ x ∈ ({u, q, z} : Finset V), x ∉ R1 ∪ W2 := fun x hx hmem => by
          simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl | rfl
          · rcases mem_union.mp hmem with h | h
            · exact Finset.disjoint_left.mp hdisj (hR1 h) (hW1 huW1)
            · exact Finset.disjoint_left.mp hDW huW1 h
          · rcases mem_union.mp hmem with h | h
            · exact Finset.disjoint_left.mp hDR h hq
            · exact Finset.disjoint_left.mp hdisj (hR2 hq) (hW2 h)
          · rcases mem_union.mp hmem with h | h
            · exact Finset.disjoint_left.mp hdisj (hR1 h) hzY
            · exact hzW2 h
        have hgi : Function.Injective g := fun i j hij => by
          fin_cases i <;> fin_cases j <;> simp [g] at hij ⊢
          all_goals first
            | exact hp'ne.symm hij | exact hp'ne.symm hij.symm
            | exact huq hij | exact huq hij.symm | exact huz hij | exact huz hij.symm
            | exact hqz_ne hij | exact hqz_ne hij.symm
            | exact hNot _ (by simp) (hij ▸ mem_union_left _ hpR1) | exact hNot _ (by simp) (hij.symm ▸ mem_union_left _ hpR1)
            | exact hNot _ (by simp) (hij ▸ mem_union_left _ hp'R1)
        have hcyc : HasCycleIn B univ (8 + 4) :=
          HasCycleIn.of_two_paths (a := 8) (b := 4) (by decide) (by decide) hfi hgi
            (fun _ => mem_univ _) (fun _ => mem_univ _) hf0 hf8 (by simp [g]) (by simp [g]) hfa
            (fun j => by fin_cases j <;> simp [g, hpu, (hB21 q hq u huW1).symm, hqz, hp'z.symm])
            (fun i j hj1 hj2 heq => by
              have hgj : g j ∈ ({u, q, z} : Finset V) := by
                fin_cases j <;> (try simp at hj1 hj2) <;> simp [g]
              exact hNot _ hgj (heq ▸ hfm i))
        exact hnoB (hcyc.to_cycleGraph (by decide))
      -- Now `R2 × insert z W2` is 100% FULL RED (`5 × 7`)!
      let W2z := insert z W2
      have hR2_full : ∀ q ∈ R2, ∀ w ∈ W2z, R.Adj q w := fun q hq w hw => by
        rcases mem_insert.mp hw with rfl | hw2
        · exact hR2_z q hq
        · exact hR2_all q hq w hw2
      have hDW2z : Disjoint W1 W2z := Finset.disjoint_insert_right.mpr ⟨hzW1, hDW⟩
      -- All red links between `W1` and `W2z` hit at most ONE vertex `y0 ∈ W2z`!
      have hR_star_W2z : ∃ y0 ∈ W2z, ∀ a ∈ W1, ∀ y ∈ W2z, R.Adj a y → y = y0 := by
        by_cases hex : ∃ a ∈ W1, ∃ y ∈ W2z, R.Adj a y
        · obtain ⟨a0, ha0, y0, hy0, h0R⟩ := hex
          refine ⟨y0, hy0, fun a ha y hy haR => ?_⟩
          by_contra hyne
          by_cases haeq : a = a0
          · subst haeq
            have hpath := full_bip_path (hdisj.mono hR2 (insert_subset hzY hW2)) hR2_full
              (m := 5) (by decide) (by omega) (by rw [card_insert_of_notMem hzW2, hcW2]; omega) hy0 hy (Ne.symm hyne)
            have haNot : a ∉ R2 ∪ W2z := by
              simp only [mem_union, not_or]
              exact ⟨fun h => Finset.disjoint_left.mp hdisj (hR2 h) (hW1 ha), Finset.disjoint_left.mp hDW2z ha⟩
            exact hnoR (cycle12_of_path10_wedge haNot (Ne.symm hyne) hpath h0R haR)
          · have hpath1 := hR1_path4 a0 ha0 a ha (Ne.symm haeq)
            have hpath2 := full_bip_path (hdisj.mono hR2 (insert_subset hzY hW2)) hR2_full
              (m := 3) (by decide) (by omega) (by rw [card_insert_of_notMem hzW2, hcW2]; omega) hy0 hy (Ne.symm hyne)
            have hD12 : Disjoint (R1 ∪ W1) (R2 ∪ W2z) := by
              rw [Finset.disjoint_union_left]
              exact ⟨Finset.disjoint_union_right.mpr ⟨hDR, hdisj.mono hR1 (insert_subset hzY hW2)⟩,
                Finset.disjoint_union_right.mpr ⟨(hdisj.mono hR2 hW1).symm, hDW2z⟩⟩
            exact hnoR (cycle12_of_two_disj_links hD12 (by decide) (by decide) rfl (Ne.symm haeq)
              (mem_union_right _ ha0) (mem_union_right _ ha) hpath1 hpath2 h0R haR)
        · push Not at hex
          exact ⟨z, mem_insert_self _ _, fun a ha y hy h => (hex a ha y hy h).elim⟩
      obtain ⟨y0, hy0, hR_only_y0⟩ := hR_star_W2z
      let W2' := W2z.erase y0
      have hW2'c : W2'.card = 6 := by rw [card_erase_of_mem hy0, card_insert_of_notMem hzW2, hcW2]
      have hDW2' : Disjoint W1 W2' := Finset.disjoint_of_subset_right (erase_subset _ _) hDW2z
      -- Blue links from `W1` to `{z}`: at most `1` (via blue 10-path in full-blue `R2 × W1`)!
      have hB_z_le1 : ((W1 ×ˢ ({z} : Finset V)).filter fun p => B.Adj p.1 p.2).card ≤ 1 := by
        refine card_le_one.mpr fun ⟨a1, z1⟩ h1 ⟨a2, z2⟩ h2 => ?_
        obtain ⟨h1m, h1B⟩ := mem_filter.mp h1; obtain ⟨ha1, hz1'⟩ := mem_product.mp h1m
        obtain ⟨h2m, h2B⟩ := mem_filter.mp h2; obtain ⟨ha2, hz2'⟩ := mem_product.mp h2m
        rw [mem_singleton] at hz1' hz2'; rw [hz1'] at h1B; rw [hz2'] at h2B
        by_contra hne
        have ha : a1 ≠ a2 := fun h => hne (Prod.ext h (hz1'.trans hz2'.symm))
        have hpath := full_bip_path (hdisj.mono hR2 hW1) hB21 (m := 5) (by decide) (by omega) (by omega) ha1 ha2 ha
        have hzNot : z ∉ R2 ∪ W1 := by
          simp only [mem_union, not_or]
          exact ⟨fun h => Finset.disjoint_left.mp hdisj (hR2 h) hzY, hzW1⟩
        exact hnoB (cycle12_of_path10_wedge hzNot ha hpath h1B.symm h2B.symm)
      -- Between `W1` and `W2'`, ZERO red links and `≤ 2` blue links -> green `C_{12}`!
      have hmiss : ((W1 ×ˢ W2').filter fun p => ¬ G.Adj p.1 p.2).card ≤ 4 := by
        have hsub : ((W1 ×ˢ W2').filter fun p => ¬ G.Adj p.1 p.2) ⊆
            ((W1 ×ˢ W2).filter fun p => B.Adj p.1 p.2) ∪ ((W1 ×ˢ ({z} : Finset V)).filter fun p => B.Adj p.1 p.2) := by
          intro ⟨a, y⟩ hay
          obtain ⟨hm, hnG⟩ := mem_filter.mp hay; obtain ⟨ha, hy⟩ := mem_product.mp hm
          have hne : a ≠ y := fun h => Finset.disjoint_left.mp hDW2' ha (h ▸ hy)
          have hnR : ¬ R.Adj a y := fun hR => (mem_erase.mp hy).1 (hR_only_y0 a ha y (erase_subset _ _ hy) hR)
          have hB : B.Adj a y := (hcov a y hne).elim (fun h => (hnR h).elim) (fun h => h.resolve_right hnG)
          rcases mem_insert.mp (erase_subset _ _ hy) with rfl | hy2
          · exact mem_union_right _ (mem_filter.mpr ⟨mem_product.mpr ⟨ha, mem_singleton_self _⟩, hB⟩)
          · exact mem_union_left _ (mem_filter.mpr ⟨mem_product.mpr ⟨ha, hy2⟩, hB⟩)
        exact (card_le_card hsub).trans ((card_union_le _ _).trans (by omega))
      exact hnoG (green_c12_of_6x6_le4 hcW1 hW2'c hDW2' hmiss)
  -- Finally apply `hcore` according to where any own-wing blue edge occurs!
  by_cases hexA : ∃ p ∈ RA, ∃ a ∈ A, B.Adj p a
  · obtain ⟨p0, hp0, u, hu, hB0⟩ := hexA
    refine hcore hRAsub hRBsub hAsub hBwsub hDRARB hDAB hzA hzBw hRA5 hRB5 hA hBw hRA_fullB hRB_fullA hX1_RA hX1ne
      (fun x hx w hw => (mem_filter.mp ((hX1R x hx).symm ▸ mem_insert_of_mem hw)).2) ⟨u, hu, ?_, ?_⟩
    · intro r hr w hw hwu
      refine (hRB_cross r (hRAsub hr) w (hAsub hw)).resolve_right fun hBrw => ?_
      by_cases hr0 : r = p0
      · subst hr0; exact hno_own_row_wedge hRAsub hRBsub hAsub hDRARB hRB5 hA hRB_fullA r hr u hu w hw hwu.symm ⟨hB0, hBrw⟩
      · exact hno_own_disj_same hRAsub hRBsub hAsub hBwsub hDRARB hDAB hRA5 hRB5 hA hBw hRA_fullB hRB_fullA
          p0 hp0 r hr (Ne.symm hr0) u hu w hw hwu.symm ⟨hB0, hBrw⟩
    · intro q hq b hb
      exact (hRB_cross q (hRBsub hq) b (hBwsub hb)).resolve_right fun hBqb =>
        hno_own_disj_cross p0 hp0 u hu q hq b hb ⟨hB0, hBqb⟩
  · push Not at hexA
    have hRA_fullR : ∀ r ∈ RA, ∀ a ∈ A, R.Adj r a := fun r hr a ha =>
      (hRB_cross r (hRAsub hr) a (hAsub ha)).resolve_right (hexA r hr a ha)
    by_cases hexB : ∃ q ∈ RB, ∃ b ∈ Bw, B.Adj q b
    · obtain ⟨q0, hq0, u, hu, hB0⟩ := hexB
      refine hcore hRBsub hRAsub hBwsub hAsub hDRARB.symm hDAB.symm hzBw hzA hRB5 hRA5 hBw hA hRB_fullA hRA_fullB hX2_RB hX2ne
        (fun x hx w hw => (mem_filter.mp ((hX2R x hx).symm ▸ mem_insert_of_mem hw)).2) ⟨u, hu, ?_, hRA_fullR⟩
      intro r hr w hw hwu
      refine (hRB_cross r (hRBsub hr) w (hBwsub hw)).resolve_right fun hBrw => ?_
      by_cases hr0 : r = q0
      · subst hr0; exact hno_own_row_wedge hRBsub hRAsub hBwsub hDRARB.symm hRA5 hBw hRA_fullB r hr u hu w hw hwu.symm ⟨hB0, hBrw⟩
      · exact hno_own_disj_same hRBsub hRAsub hBwsub hAsub hDRARB.symm hDAB.symm hRB5 hRA5 hBw hA hRB_fullA hRA_fullB
          q0 hq0 r hr (Ne.symm hr0) u hu w hw hwu.symm ⟨hB0, hBrw⟩
    · push Not at hexB
      obtain ⟨u, hu⟩ := card_pos.mp (by omega : 0 < A.card)
      exact hcore hRAsub hRBsub hAsub hBwsub hDRARB hDAB hzA hzBw hRA5 hRB5 hA hBw hRA_fullB hRB_fullA hX1_RA hX1ne
        (fun x hx w hw => (mem_filter.mp ((hX1R x hx).symm ▸ mem_insert_of_mem hw)).2)
        ⟨u, hu, fun r hr w hw _ => hRA_fullR r hr w hw,
          fun q hq b hb => (hRB_cross q (hRBsub hq) b (hBwsub hb)).resolve_right (hexB q hq b hb)⟩

end R10SplitWings

section R10TenPath

variable {V : Type*}

/-- Fill 4 interior gaps between ordered `5` rows of `Q` (`q0..q4`) from a `≥ 5`-set `K' ⊆ Y` where
    each row misses at most `1` element of `K'` (`hall_sdr` + swap of `q1, q2` on alternating misses). -/
private lemma ten_path_of_clique7 [DecidableEq V] {B : SimpleGraph V} [DecidableRel B.Adj]
    {Q Y K : Finset V} (hQ5 : Q.card = 5) (hK7 : K.card = 7) (hKY : K ⊆ Y)
    (hmiss1 : ∀ q ∈ Q, (K.filter fun y => ¬ B.Adj q y).card ≤ 1)
    {u v : V} (huY : u ∈ Y) (hvY : v ∈ Y) (huv : u ≠ v)
    {q1 q2 : V} (hq1 : q1 ∈ Q) (hq2 : q2 ∈ Q) (hq12 : q1 ≠ q2)
    (hBq1 : B.Adj q1 u) (hBq2 : B.Adj q2 v) :
    HasBipPath (fun (q : Q) (y : Y) => B.Adj q.1 y.1) 5 ⟨u, huY⟩ ⟨v, hvY⟩ := by
  classical
  let K' := (K.erase u).erase v
  have hK'5 : 5 ≤ K'.card := by
    have h1 : 6 ≤ (K.erase u).card := by
      by_cases h : u ∈ K <;> [rw [card_erase_of_mem h]; rw [erase_eq_of_notMem h]] <;> omega
    dsimp only [K']
    by_cases h : v ∈ K.erase u <;> [rw [card_erase_of_mem h]; rw [erase_eq_of_notMem h]] <;> omega
  have hK'sub : K' ⊆ K := (erase_subset _ _).trans (erase_subset _ _)
  let Qmid := (Q.erase q1).erase q2
  have hQmid3 : Qmid.card = 3 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hq12.symm, hq2⟩), card_erase_of_mem hq1, hQ5]
  let eM : Fin 3 ≃ Qmid := (Qmid.equivFinOfCardEq hQmid3).symm
  let r0 : Fin 5 → V := fun i =>
    if h0 : i.val = 0 then q1 else if h4 : i.val = 4 then q2 else (eM ⟨i.val - 1, by have := i.isLt; omega⟩).1
  let swap12 : Fin 5 → Fin 5 := fun i =>
    if i.val = 1 then ⟨2, by decide⟩ else if i.val = 2 then ⟨1, by decide⟩ else i
  let r1 : Fin 5 → V := fun i => r0 (swap12 i)
  have hr_props : ∀ (rs : Fin 5 → V),
      (∀ i, rs i ∈ Q) → Function.Injective rs → rs ⟨0, by decide⟩ = q1 → rs ⟨4, by decide⟩ = q2 →
      (∀ T : Finset (Fin 4), T.card ≤ (T.biUnion fun g => K'.filter fun y =>
        B.Adj (rs ⟨g.val, by omega⟩) y ∧ B.Adj (rs ⟨g.val + 1, by omega⟩) y).card) →
      HasBipPath (fun (q : Q) (y : Y) => B.Adj q.1 y.1) 5 ⟨u, huY⟩ ⟨v, hvY⟩ := by
    intro rs hrs_mem hrs_inj hr0s hr4s hHall
    let G : Fin 4 → Finset V := fun g => K'.filter fun y =>
      B.Adj (rs ⟨g.val, by omega⟩) y ∧ B.Adj (rs ⟨g.val + 1, by omega⟩) y
    obtain ⟨f, hf_inj, hf_mem⟩ := hall_sdr G hHall
    let xs : Fin 5 → Q := fun i => ⟨rs i, hrs_mem i⟩
    let ys : Fin 6 → Y := fun i =>
      if h0 : i.val = 0 then ⟨u, huY⟩
      else if h5 : i.val = 5 then ⟨v, hvY⟩
      else ⟨f ⟨i.val - 1, by have := i.isLt; omega⟩, hKY (hK'sub (mem_filter.mp (hf_mem _)).1)⟩
    refine ⟨xs, ys, fun a b h => hrs_inj (congrArg Subtype.val h), ?_, by simp [ys],
      by dsimp only [ys]; rw [dite_eq_right (by decide), dite_eq_left rfl], fun i => ?_⟩
    · intro a b hab; have hval := congrArg Subtype.val hab; dsimp only [ys] at hval
      have hmemK' : ∀ g : Fin 4, f g ≠ u ∧ f g ≠ v := fun g =>
        have h := (mem_filter.mp (hf_mem g)).1
        ⟨(mem_erase.mp (erase_subset _ _ h)).1, (mem_erase.mp h).1⟩
      by_cases ha0 : a.val = 0 <;> by_cases hb0 : b.val = 0
      · exact Fin.ext (by omega)
      · rw [dite_eq_left ha0, dite_eq_right hb0] at hval; split_ifs at hval
        · exact (huv hval).elim
        · exact ((hmemK' _).1 hval.symm).elim
      · rw [dite_eq_right ha0, dite_eq_left hb0] at hval; split_ifs at hval
        · exact (huv hval.symm).elim
        · exact ((hmemK' _).1 hval).elim
      · rw [dite_eq_right ha0, dite_eq_right hb0] at hval
        by_cases ha5 : a.val = 5 <;> by_cases hb5 : b.val = 5
        · exact Fin.ext (by omega)
        · rw [dite_eq_left ha5, dite_eq_right hb5] at hval; exact ((hmemK' _).2 hval.symm).elim
        · rw [dite_eq_right ha5, dite_eq_left hb5] at hval; exact ((hmemK' _).2 hval).elim
        · rw [dite_eq_right ha5, dite_eq_right hb5] at hval
          have := congrArg Fin.val (hf_inj hval); dsimp only at this; exact Fin.ext (by omega)
    · constructor
      · by_cases hi0 : i.val = 0
        · have hiEq : i = ⟨0, by decide⟩ := Fin.ext hi0
          rw [hiEq]; dsimp only [xs, ys]; rw [hr0s, dite_eq_left rfl]; exact hBq1
        · dsimp only [xs, ys]; rw [dite_eq_right hi0, dite_eq_right (by have := i.isLt; omega)]
          have hst := (mem_filter.mp (hf_mem ⟨i.val - 1, by have := i.isLt; omega⟩)).2.2
          have hidx : (⟨i.val - 1 + 1, by have := i.isLt; omega⟩ : Fin 5) = i := Fin.ext (by dsimp only; omega)
          rw [hidx] at hst; exact hst
      · by_cases hi4 : i.val = 4
        · have hiEq : i = ⟨4, by decide⟩ := Fin.ext hi4
          rw [hiEq]; dsimp only [xs, ys]; rw [hr4s, dite_eq_right (by decide), dite_eq_left rfl]; exact hBq2
        · dsimp only [xs, ys]; rw [dite_eq_right (by omega), dite_eq_right (by omega)]
          have hst := (mem_filter.mp (hf_mem ⟨i.val, by have := i.isLt; omega⟩)).2.1
          have hidx : (⟨i.val + 1 - 1, by have := i.isLt; omega⟩ : Fin 4) = ⟨i.val, by have := i.isLt; omega⟩ := Fin.ext (by dsimp only; omega)
          rw [hidx]; exact hst
  -- Basic gap-size bound: for ANY injective `rs : Fin 5 → V` into `Q`, every gap sees `≥ 3` labels in `K'`!
  have hgap_ge3 : ∀ (rs : Fin 5 → V), (∀ i, rs i ∈ Q) → ∀ g : Fin 4,
      3 ≤ (K'.filter fun y => B.Adj (rs ⟨g.val, by omega⟩) y ∧ B.Adj (rs ⟨g.val + 1, by omega⟩) y).card := by
    intro rs hrs g
    have h1 : (K'.filter fun y => ¬ B.Adj (rs ⟨g.val, by omega⟩) y).card ≤ 1 :=
      (card_le_card (filter_subset_filter _ hK'sub)).trans (hmiss1 _ (hrs _))
    have h2 : (K'.filter fun y => ¬ B.Adj (rs ⟨g.val + 1, by omega⟩) y).card ≤ 1 :=
      (card_le_card (filter_subset_filter _ hK'sub)).trans (hmiss1 _ (hrs _))
    have htot := Finset.card_filter_add_card_filter_not (s := K')
      (p := fun y => B.Adj (rs ⟨g.val, by omega⟩) y ∧ B.Adj (rs ⟨g.val + 1, by omega⟩) y)
    have hsub : (K'.filter fun y => ¬ (B.Adj (rs ⟨g.val, by omega⟩) y ∧ B.Adj (rs ⟨g.val + 1, by omega⟩) y)) ⊆
        (K'.filter fun y => ¬ B.Adj (rs ⟨g.val, by omega⟩) y) ∪ (K'.filter fun y => ¬ B.Adj (rs ⟨g.val + 1, by omega⟩) y) := by
      intro y hy; obtain ⟨hyK', hnot⟩ := mem_filter.mp hy
      rw [not_and_or] at hnot
      rcases hnot with h | h <;> [exact mem_union_left _ (mem_filter.mpr ⟨hyK', h⟩); exact mem_union_right _ (mem_filter.mpr ⟨hyK', h⟩)]
    have hle2 : (K'.filter fun y => ¬ (B.Adj (rs ⟨g.val, by omega⟩) y ∧ B.Adj (rs ⟨g.val + 1, by omega⟩) y)).card ≤ 2 :=
      (card_le_card hsub).trans ((card_union_le _ _).trans (by omega))
    omega
  have hr0_mem : ∀ i, r0 i ∈ Q := fun i => by
    dsimp only [r0]; split_ifs
    · exact hq1
    · exact hq2
    · exact erase_subset _ _ (erase_subset _ _ (eM _).2)
  have hr0_inj : Function.Injective r0 := fun a b hab => by
    dsimp only [r0] at hab
    have hm : ∀ t : Fin 3, (eM t).1 ≠ q1 ∧ (eM t).1 ≠ q2 := fun t =>
      ⟨(mem_erase.mp (erase_subset _ _ (eM t).2)).1, (mem_erase.mp (eM t).2).1⟩
    by_cases ha0 : a.val = 0 <;> by_cases hb0 : b.val = 0
    · exact Fin.ext (by omega)
    · rw [dite_eq_left ha0, dite_eq_right hb0] at hab; split_ifs at hab
      · exact (hq12 hab).elim
      · exact ((hm _).1 hab.symm).elim
    · rw [dite_eq_right ha0, dite_eq_left hb0] at hab; split_ifs at hab
      · exact (hq12 hab.symm).elim
      · exact ((hm _).1 hab).elim
    · rw [dite_eq_right ha0, dite_eq_right hb0] at hab
      by_cases ha4 : a.val = 4 <;> by_cases hb4 : b.val = 4
      · exact Fin.ext (by omega)
      · rw [dite_eq_left ha4, dite_eq_right hb4] at hab; exact ((hm _).2 hab.symm).elim
      · rw [dite_eq_right ha4, dite_eq_left hb4] at hab; exact ((hm _).2 hab).elim
      · rw [dite_eq_right ha4, dite_eq_right hb4] at hab
        have := congrArg Fin.val (eM.injective (Subtype.ext hab)); dsimp only at this; exact Fin.ext (by omega)
  let G0 : Fin 4 → Finset V := fun g => K'.filter fun y =>
    B.Adj (r0 ⟨g.val, by omega⟩) y ∧ B.Adj (r0 ⟨g.val + 1, by omega⟩) y
  by_cases hU4 : 4 ≤ (univ.biUnion G0).card
  · refine hr_props r0 hr0_mem hr0_inj (by simp [r0]) (by simp [r0]) fun T => ?_
    by_cases hT0 : T.card = 0
    · omega
    · by_cases hT3 : T.card ≤ 3
      · obtain ⟨g, hg⟩ := card_pos.mp (by omega : 0 < T.card)
        exact hT3.trans ((hgap_ge3 r0 hr0_mem g).trans (card_le_card (subset_biUnion_of_mem G0 hg)))
      · have hTun : T = univ := eq_of_subset_of_card_le (subset_univ T) (by rw [card_univ, Fintype.card_fin]; omega)
        rw [hTun, card_univ, Fintype.card_fin]; exact hU4
  · -- `|univ.biUnion G0| = 3`: every gap has `G0 g = U0` (`|U0| = 3`), and `K' \ U0` has size `≥ 2`, pick `a ≠ b ∈ K' \ U0`!
    push Not at hU4
    have hU0_card : (univ.biUnion G0).card = 3 := by
      have hge3 : 3 ≤ (univ.biUnion G0).card :=
        (hgap_ge3 r0 hr0_mem ⟨0, by decide⟩).trans (card_le_card (subset_biUnion_of_mem G0 (mem_univ _)))
      omega
    have hdiff_ge2 : 2 ≤ (K' \ univ.biUnion G0).card := by
      have hsub : univ.biUnion G0 ⊆ K' := biUnion_subset.mpr fun _ _ => filter_subset _ _
      rw [card_sdiff_of_subset hsub]; omega
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (K' \ univ.biUnion G0).card)
    have haK' : a ∈ K' := (mem_sdiff.mp ha).1; have haU : a ∉ univ.biUnion G0 := (mem_sdiff.mp ha).2
    have hbK' : b ∈ K' := (mem_sdiff.mp hb).1; have hbU : b ∉ univ.biUnion G0 := (mem_sdiff.mp hb).2
    -- Every gap `g` misses BOTH `a` and `b`, while each row `r0 i` misses AT MOST ONE of `{a, b}`!
    have hnot_both : ∀ i : Fin 5, B.Adj (r0 i) a ∨ B.Adj (r0 i) b := fun i => by
      by_contra h; push Not at h
      have hsub : ({a, b} : Finset V) ⊆ K.filter (fun y => ¬ B.Adj (r0 i) y) := by
        intro y hy; simp only [mem_insert, mem_singleton] at hy
        rcases hy with rfl | rfl
        · exact mem_filter.mpr ⟨hK'sub haK', h.1⟩
        · exact mem_filter.mpr ⟨hK'sub hbK', h.2⟩
      have h2 := card_le_card hsub
      rw [card_pair hab] at h2; have := hmiss1 (r0 i) (hr0_mem i); omega
    have hgap_miss : ∀ g : Fin 4,
        (¬ B.Adj (r0 ⟨g.val, by omega⟩) a ∨ ¬ B.Adj (r0 ⟨g.val + 1, by omega⟩) a) ∧
        (¬ B.Adj (r0 ⟨g.val, by omega⟩) b ∨ ¬ B.Adj (r0 ⟨g.val + 1, by omega⟩) b) := fun g => by
      have h1 : a ∉ G0 g := fun h => haU (mem_biUnion.mpr ⟨g, mem_univ _, h⟩)
      have h2 : b ∉ G0 g := fun h => hbU (mem_biUnion.mpr ⟨g, mem_univ _, h⟩)
      simp only [G0, mem_filter, not_and_or] at h1 h2
      exact ⟨(h1.resolve_left (not_not.mpr haK')), (h2.resolve_left (not_not.mpr hbK'))⟩
    -- Therefore `r0 0` and `r0 2` miss the SAME element of `{a, b}` (`r1 0 = r0 0`, `r1 1 = r0 2`)!
    have h02_same : (¬ B.Adj (r0 ⟨0, by decide⟩) a ∧ ¬ B.Adj (r0 ⟨2, by decide⟩) a) ∨
        (¬ B.Adj (r0 ⟨0, by decide⟩) b ∧ ¬ B.Adj (r0 ⟨2, by decide⟩) b) := by
      have hm0 := hgap_miss ⟨0, by decide⟩; have hm1 := hgap_miss ⟨1, by decide⟩
      dsimp only at hm0 hm1
      have hnb0 := hnot_both ⟨0, by decide⟩; have hnb1 := hnot_both ⟨1, by decide⟩; have hnb2 := hnot_both ⟨2, by decide⟩
      by_cases h0a : B.Adj (r0 ⟨0, by decide⟩) a
      · have h1na : ¬ B.Adj (r0 ⟨1, by decide⟩) a := hm0.1.resolve_left (not_not.mpr h0a)
        have h1b : B.Adj (r0 ⟨1, by decide⟩) b := hnb1.resolve_left h1na
        exact Or.inr ⟨hm0.2.resolve_right (not_not.mpr h1b), hm1.2.resolve_left (not_not.mpr h1b)⟩
      · have h0b : B.Adj (r0 ⟨0, by decide⟩) b := hnb0.resolve_left h0a
        have h1nb : ¬ B.Adj (r0 ⟨1, by decide⟩) b := hm0.2.resolve_left (not_not.mpr h0b)
        have h1a : B.Adj (r0 ⟨1, by decide⟩) a := hnb1.resolve_right h1nb
        exact Or.inl ⟨h0a, hm1.1.resolve_left (not_not.mpr h1a)⟩
    -- Now use `r1` (swapping `r0 1` and `r0 2`): gap `0` (`r1 0 = r0 0`, `r1 1 = r0 2`) misses AT MOST ONE label in `K'` -> `≥ 4` choices!
    have hr1_mem : ∀ i, r1 i ∈ Q := fun i => hr0_mem (swap12 i)
    have hsw_inv : ∀ i : Fin 5, swap12 (swap12 i) = i := by
      intro i; apply Fin.ext; dsimp only [swap12]
      split_ifs <;> simp_all
    have hr1_inj : Function.Injective r1 := hr0_inj.comp fun i j hij => by
      rw [← hsw_inv i, ← hsw_inv j, hij]
    let G1 : Fin 4 → Finset V := fun g => K'.filter fun y =>
      B.Adj (r1 ⟨g.val, by omega⟩) y ∧ B.Adj (r1 ⟨g.val + 1, by omega⟩) y
    have hG1_0_ge4 : 4 ≤ (G1 ⟨0, by decide⟩).card := by
      have hr10 : r1 ⟨0, by decide⟩ = r0 ⟨0, by decide⟩ := rfl
      have hr11 : r1 ⟨1, by decide⟩ = r0 ⟨2, by decide⟩ := rfl
      obtain ⟨c, hcK', hnc0, hnc2⟩ : ∃ c ∈ K', ¬ B.Adj (r0 ⟨0, by decide⟩) c ∧ ¬ B.Adj (r0 ⟨2, by decide⟩) c := by
        rcases h02_same with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨a, haK', h1, h2⟩
        · exact ⟨b, hbK', h1, h2⟩
      have hsub : K'.erase c ⊆ G1 ⟨0, by decide⟩ := fun y hy => by
        have hyc : y ≠ c := (mem_erase.mp hy).1
        have hyK' : y ∈ K' := erase_subset _ _ hy
        refine mem_filter.mpr ⟨hyK', ?_, ?_⟩
        · rw [hr10]; by_contra hnot
          exact hyc (card_le_one.mp (hmiss1 _ (hr0_mem ⟨0, by decide⟩))
            y (mem_filter.mpr ⟨hK'sub hyK', hnot⟩) c (mem_filter.mpr ⟨hK'sub hcK', hnc0⟩))
        · rw [hr11]; by_contra hnot
          exact hyc (card_le_one.mp (hmiss1 _ (hr0_mem ⟨2, by decide⟩))
            y (mem_filter.mpr ⟨hK'sub hyK', hnot⟩) c (mem_filter.mpr ⟨hK'sub hcK', hnc2⟩))
      have := card_le_card hsub; rw [card_erase_of_mem hcK'] at this; omega
    refine hr_props r1 hr1_mem hr1_inj (by change r0 ⟨0, by decide⟩ = q1; simp [r0])
      (by change r0 ⟨4, by decide⟩ = q2; simp [r0]) fun T => ?_
    by_cases hT0 : T.card = 0
    · omega
    · by_cases hT3 : T.card ≤ 3
      · obtain ⟨g, hg⟩ := card_pos.mp (by omega : 0 < T.card)
        exact hT3.trans ((hgap_ge3 r1 hr1_mem g).trans (card_le_card (subset_biUnion_of_mem G1 hg)))
      · have hTun : T = univ := eq_of_subset_of_card_le (subset_univ T) (by rw [card_univ, Fintype.card_fin]; omega)
        rw [hTun, card_univ, Fintype.card_fin]
        exact hG1_0_ge4.trans (card_le_card (subset_biUnion_of_mem G1 (mem_univ _)))

/-- **§4.2.2 Nonsplit Five-Row Ten-Path Property (`host_R10_nonsplit_ten_path`):**
    If `P` (`|P| = 5`) admits a non-split `7`-subset choice `F` of red neighbours in `Y`, then
    ANY two distinct labels `u ≠ v ∈ Y` with distinct blue representatives in `Q` (`|Q| = 5`)
    are joined by a blue `10`-path through `Q`! -/
private lemma host_R10_nonsplit_ten_path [Fintype V] [DecidableEq V]
    {R B : SimpleGraph V} [DecidableRel R.Adj] [DecidableRel B.Adj]
    {P Q Y : Finset V} (hP5 : P.card = 5) (hQ5 : Q.card = 5) (hY13 : Y.card = 13)
    (hDPQ : Disjoint P Q) (hDPY : Disjoint P Y) (hDQY : Disjoint Q Y)
    (hRB_Q : ∀ q ∈ Q, ∀ y ∈ Y, R.Adj q y ∨ B.Adj q y)
    (hnoR : ¬ cycleGraph 12 ⊑ R)
    (F : P → Finset Y) (hF7 : ∀ p : P, (F p).card = 7)
    (hFR : ∀ (p : P) (y : Y), y ∈ F p → R.Adj p.1 y.1)
    (hnonsplit : ¬ ∃ (Y1 Y2 : Finset Y) (z : Y) (X1 X2 : Finset P),
      Y1.card = 6 ∧ Y2.card = 6 ∧ Disjoint Y1 Y2 ∧ z ∉ Y1 ∧ z ∉ Y2 ∧
      Disjoint X1 X2 ∧ X1 ∪ X2 = univ ∧ X1.Nonempty ∧ X2.Nonempty ∧
      (∀ i ∈ X1, F i = insert z Y1) ∧ (∀ i ∈ X2, F i = insert z Y2)) :
    ∀ (u : V) (hu : u ∈ Y) (v : V) (hv : v ∈ Y), u ≠ v →
      (∃ q1 ∈ Q, ∃ q2 ∈ Q, q1 ≠ q2 ∧ B.Adj q1 u ∧ B.Adj q2 v) →
      HasBipPath (fun (q : Q) (y : Y) => B.Adj q.1 y.1) 5 ⟨u, hu⟩ ⟨v, hv⟩ := by
  classical
  -- No `q ∈ Q` can be red-adjacent to BOTH endpoints of an `EndAdj F` pair!
  have hQ_no_endAdj : ∀ q ∈ Q, ∀ y1 y2 : Y, R.Adj q y1.1 → R.Adj q y2.1 → ¬ EndAdj F y1 y2 := by
    intro q hq y1 y2 h1 h2 hE
    obtain ⟨hneE, xs, ys, hxs, hys, hy0, hy5, hinc⟩ := hE
    have hPcard : Fintype.card P = 5 := Fintype.card_coe P ▸ hP5
    let xs' : Fin 5 → P := fun i => xs ⟨i.val, by omega⟩
    let ys' : Fin 6 → Y := fun i => ys ⟨i.val, by omega⟩
    have hbp : HasBipPath (fun (p : P) (y : Y) => R.Adj p.1 y.1) 5 y1 y2 := by
      refine ⟨xs', ys', fun a b h => Fin.ext (by have := congrArg Fin.val (hxs h); dsimp only at this; exact this),
        fun a b h => Fin.ext (by have := congrArg Fin.val (hys h); dsimp only at this; exact this),
        hy0, by convert hy5 using 2 <;> exact Fin.ext (by dsimp only; omega),
        fun i => ⟨hFR _ _ (hinc ⟨i.val, by omega⟩).1, hFR _ _ (hinc ⟨i.val, by omega⟩).2⟩⟩
    have hpath := hasPathIn_of_bipPath hDPY hbp
    have hqNot : q ∉ P ∪ Y := by
      simp only [mem_union, not_or]
      exact ⟨Finset.disjoint_right.mp hDPQ hq, Finset.disjoint_left.mp hDQY hq⟩
    have hy12 : y1.1 ≠ y2.1 := fun h => hneE (Subtype.ext h)
    exact hnoR (cycle12_of_path10_wedge hqNot hy12 hpath h1 h2)
  intro u huY v hvY huv ⟨q1, hq1, q2, hq2, hq12, hBq1, hBq2⟩
  by_cases hind6 : ∃ S : Finset Y, S.card = 6 ∧ ∀ a ∈ S, ∀ b ∈ S, ¬ EndAdj F a b
  · -- Subcase A2a: `EndAdj F` has an independent 6-set -> `endpoint_lemma_5_13` gives a `7`-clique `K`!
    obtain ⟨S, hS6, hind⟩ := hind6
    have hPcard : Fintype.card P = 5 := Fintype.card_coe P ▸ hP5
    have hYcard : Fintype.card Y = 13 := Fintype.card_coe Y ▸ hY13
    obtain ⟨Ksub, hKsub7, hKcliq⟩ := (endpoint_lemma_5_13 hPcard hYcard F hF7 S hS6 hind).resolve_right hnonsplit
    let K : Finset V := Ksub.image Subtype.val
    have hK7 : K.card = 7 := by rw [card_image_of_injective _ Subtype.val_injective, hKsub7]
    have hKY : K ⊆ Y := fun y hy => by obtain ⟨y', _, rfl⟩ := mem_image.mp hy; exact y'.2
    have hmiss1 : ∀ q ∈ Q, (K.filter fun y => ¬ B.Adj q y).card ≤ 1 := by
      intro q hq
      refine card_le_one.mpr fun y1 h1 y2 h2 => ?_
      obtain ⟨hy1K, hnB1⟩ := mem_filter.mp h1; obtain ⟨hy2K, hnB2⟩ := mem_filter.mp h2
      obtain ⟨z1, hz1K, rfl⟩ := mem_image.mp hy1K
      obtain ⟨z2, hz2K, rfl⟩ := mem_image.mp hy2K
      by_contra hne
      have hR1 : R.Adj q z1.1 := (hRB_Q q hq z1.1 z1.2).resolve_right hnB1
      have hR2 : R.Adj q z2.1 := (hRB_Q q hq z2.1 z2.2).resolve_right hnB2
      exact hQ_no_endAdj q hq z1 z2 hR1 hR2 (hKcliq z1 hz1K z2 hz2K (fun h => hne (congrArg Subtype.val h)))
    exact ten_path_of_clique7 hQ5 hK7 hKY hmiss1 huY hvY huv hq1 hq2 hq12 hBq1 hBq2
  · -- Subcase A2b: No independent `6`-set in `EndAdj F` -> every `q ∈ Q` has `≥ 8` blue neighbours in `Y` -> `deg8_endAdj_5_13`!
    push Not at hind6
    let FB : Q → Finset Y := fun q => univ.filter fun y : Y => B.Adj q.1 y.1
    have hdeg8 : ∀ q : Q, 8 ≤ (FB q).card := by
      intro q
      have hR_le5 : (univ.filter fun y : Y => R.Adj q.1 y.1).card ≤ 5 := by
        by_contra h6; push Not at h6
        obtain ⟨S, hSsub, hS6⟩ := exists_subset_card_eq (show 6 ≤ (univ.filter fun y : Y => R.Adj q.1 y.1).card by omega)
        obtain ⟨a, ha, b, hb, hE⟩ := hind6 S hS6
        exact hQ_no_endAdj q.1 q.2 a b (mem_filter.mp (hSsub ha)).2 (mem_filter.mp (hSsub hb)).2 hE
      have htot := Finset.card_filter_add_card_filter_not (s := (univ : Finset Y)) (p := fun y : Y => R.Adj q.1 y.1)
      have hsub : (univ.filter fun y : Y => ¬ R.Adj q.1 y.1) ⊆ FB q := fun y hy =>
        mem_filter.mpr ⟨mem_univ _, (hRB_Q q.1 q.2 y.1 y.2).resolve_left (mem_filter.mp hy).2⟩
      have hcardY : (univ : Finset Y).card = 13 := by rw [card_univ, Fintype.card_coe, hY13]
      have := card_le_card hsub; omega
    have hQcard : Fintype.card Q = 5 := Fintype.card_coe Q ▸ hQ5
    have hYcard : Fintype.card Y = 13 := Fintype.card_coe Y ▸ hY13
    have hE := deg8_endAdj_5_13 hQcard hYcard FB hdeg8
      (u := ⟨u, huY⟩) (v := ⟨v, hvY⟩) (fun h => huv (congrArg Subtype.val h))
      (i1 := ⟨q1, hq1⟩) (i2 := ⟨q2, hq2⟩) (fun h => hq12 (congrArg Subtype.val h))
      (mem_filter.mpr ⟨mem_univ _, hBq1⟩) (mem_filter.mpr ⟨mem_univ _, hBq2⟩)
    obtain ⟨_, xs, ys, hxs, hys, hy0, hy5, hinc⟩ := hE
    exact ⟨fun i => xs ⟨i.val, by omega⟩, fun i => ys ⟨i.val, by omega⟩,
      fun a b h => Fin.ext (by have := congrArg Fin.val (hxs h); dsimp only at this; exact this),
      fun a b h => Fin.ext (by have := congrArg Fin.val (hys h); dsimp only at this; exact this),
      hy0, by convert hy5 using 2 <;> exact Fin.ext (by dsimp only; omega),
      fun i => ⟨(mem_filter.mp (hinc ⟨i.val, by omega⟩).1).2, (mem_filter.mp (hinc ⟨i.val, by omega⟩).2).2⟩⟩

end R10TenPath

/-! ## Section 3: Seven-Label Dummy Contraction, Internal Count (§4.2.3), and `host_R10` -/

section R10InternalCount

variable {V : Type*}

private lemma isChain_flatMap_blocks {α : Type*} {R : SimpleGraph V}
    (blk : α → List V) (hd lst : α → V)
    (hchain : ∀ a, (blk a).IsChain R.Adj)
    (hhead : ∀ a, (blk a).head? = some (hd a))
    (hlast : ∀ a, (blk a).getLast? = some (lst a)) :
    ∀ l : List α, l.IsChain (fun a b => R.Adj (lst a) (hd b)) → (l.flatMap blk).IsChain R.Adj
  | [], _ => by simp
  | [a], _ => by simpa using hchain a
  | a :: b :: t, hl => by
    have hab : R.Adj (lst a) (hd b) := (List.isChain_cons_cons.mp hl).1
    have htl : (b :: t).IsChain (fun x y => R.Adj (lst x) (hd y)) := (List.isChain_cons_cons.mp hl).2
    have hrec := isChain_flatMap_blocks blk hd lst hchain hhead hlast (b :: t) htl
    change (blk a ++ (b :: t).flatMap blk).IsChain R.Adj
    rw [List.isChain_append]
    refine ⟨hchain a, hrec, fun x hx y hy => ?_⟩
    rw [hlast a] at hx
    have hhd_b : ((b :: t).flatMap blk).head? = some (hd b) := by
      change (blk b ++ t.flatMap blk).head? = some (hd b)
      rw [List.head?_append, hhead b]; rfl
    rw [hhd_b] at hy
    cases hx; cases hy; exact hab

private lemma cycle12_of_list {R : SimpleGraph V} (L : List V)
    (hlen : L.length = 12) (hnd : L.Nodup)
    (hch : L.IsChain R.Adj)
    (hwrap : R.Adj (L.get ⟨11, by omega⟩) (L.get ⟨0, by omega⟩)) :
    cycleGraph 12 ⊑ R := by
  classical
  have hcyc : HasCycleIn R (L.toFinset) 12 := by
    refine ⟨fun i => L.get ⟨i.val, by omega⟩, ?_, fun i => List.mem_toFinset.mpr (List.get_mem _ _), ?_⟩
    · intro a b hab
      have h1 := (List.nodup_iff_injective_get.mp hnd) hab
      exact Fin.ext (by have := congrArg Fin.val h1; dsimp only at this; exact this)
    · intro i
      have hch_idx := List.isChain_iff_getElem.mp hch
      by_cases hi : i.val < 11
      · have hmod : (i.val + 1) % 12 = i.val + 1 := Nat.mod_eq_of_lt (by omega)
        have hstep := hch_idx i.val (by omega)
        simpa [hmod] using hstep
      · have hi11 : i.val = 11 := by have := i.isLt; omega
        have hmod : (i.val + 1) % 12 = 0 := by rw [hi11]
        have h0 : (⟨i.val, by omega⟩ : Fin L.length) = ⟨11, by omega⟩ := Fin.ext hi11
        have h1 : (⟨(i.val + 1) % 12, by omega⟩ : Fin L.length) = ⟨0, by omega⟩ := Fin.ext hmod
        dsimp only; rw [h0, h1]; exact hwrap
  exact hcyc.to_cycleGraph (by decide)

/-- **Seven-Label Two-Dummy Closure (§4.2.3):**
    On `P` (`|P| = 5`) and `S` (`|S| = 7`, disjoint from `P`) where every `p ∈ P` sees `≥ 6`
    of `S` in `R` and every `y ∈ S` sees `≥ 2` of `P` in `R`, two vertex-disjoint `R`-edges
    inside `S` force `cycleGraph 12 ⊑ R`! -/
private lemma no_two_disj_links_in_7pool [DecidableEq V] {R : SimpleGraph V} [DecidableRel R.Adj]
    {P S : Finset V} (hP5 : P.card = 5) (hS7 : S.card = 7) (hDPS : Disjoint P S)
    (hdegP : ∀ p ∈ P, 6 ≤ (S.filter fun y => R.Adj p y).card)
    (hdegS : ∀ y ∈ S, 2 ≤ (P.filter fun p => R.Adj p y).card)
    {a1 b1 a2 b2 : V} (ha1 : a1 ∈ S) (hb1 : b1 ∈ S) (ha2 : a2 ∈ S) (hb2 : b2 ∈ S)
    (h12 : a1 ≠ b1) (h34 : a2 ≠ b2) (h13 : a1 ≠ a2) (h14 : a1 ≠ b2) (h23 : b1 ≠ a2) (h24 : b1 ≠ b2)
    (he1 : R.Adj a1 b1) (he2 : R.Adj a2 b2) :
    cycleGraph 12 ⊑ R := by
  classical
  let R' : P ⊕ Bool → S → Prop := fun x y =>
    match x with
    | Sum.inl p => R.Adj p.1 y.1
    | Sum.inr false => y.1 = a1 ∨ y.1 = b1
    | Sum.inr true => y.1 = a2 ∨ y.1 = b2
  have hcyc : HasBipCycle R' 7 := by
    by_contra hno
    have hcardA : Fintype.card (P ⊕ Bool) = 7 := by rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_bool, hP5]
    have hcardB : Fintype.card S = 7 := by rw [Fintype.card_coe, hS7]
    obtain ⟨K, hRK, hnoK, hcl⟩ := exists_maximal_bip_no_cycle (k := 7) (by decide) hcardA hcardB R' hno
    have hall_inl : ∀ (p : P) (y : S), K (Sum.inl p) y := by
      intro p y; by_contra hn
      have hdp : 6 ≤ (univ.filter (K (Sum.inl p))).card := by
        refine (hdegP p.1 p.2).trans (card_le_card_of_injOn
          (fun z => if hz : z ∈ S then ⟨z, hz⟩ else ⟨a1, ha1⟩) ?_ ?_)
        · intro z hz; obtain ⟨hzS, hRp⟩ := mem_filter.mp (mem_coe.mp hz)
          rw [mem_coe]; dsimp only; rw [dite_eq_left hzS]
          exact mem_filter.mpr ⟨mem_univ _, hRK (Sum.inl p) ⟨z, hzS⟩ hRp⟩
        · intro z1 hz1 z2 hz2 heq; dsimp only at heq
          rw [dite_eq_left (mem_filter.mp (mem_coe.mp hz1)).1, dite_eq_left (mem_filter.mp (mem_coe.mp hz2)).1] at heq
          exact congrArg Subtype.val heq
      have hdy : 2 ≤ (univ.filter fun x : P ⊕ Bool => K x y).card := by
        refine (hdegS y.1 y.2).trans (card_le_card_of_injOn
          (fun q => if hq : q ∈ P then Sum.inl ⟨q, hq⟩ else Sum.inr false) ?_ ?_)
        · intro q hq; obtain ⟨hqP, hRq⟩ := mem_filter.mp (mem_coe.mp hq)
          rw [mem_coe]; dsimp only; rw [dite_eq_left hqP]
          exact mem_filter.mpr ⟨mem_univ _, hRK (Sum.inl ⟨q, hqP⟩) y hRq⟩
        · intro q1 hq1 q2 hq2 heq; dsimp only at heq
          rw [dite_eq_left (mem_filter.mp (mem_coe.mp hq1)).1, dite_eq_left (mem_filter.mp (mem_coe.mp hq2)).1] at heq
          exact congrArg Subtype.val (Sum.inl.inj heq)
      have hle := hcl (Sum.inl p) y hn; omega
    -- Build explicit 7-cycle in `K` using `hall_inl` and the 4 dummy edges!
    let Q4 : Finset V := {a1, b1, a2, b2}
    have hQ4sub : Q4 ⊆ S := by
      intro z hz; simp only [Q4, mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl <;> assumption
    have hQ4c : Q4.card = 4 := by
      dsimp only [Q4]
      rw [card_insert_of_notMem (by simp [h12, h13, h14]),
          card_insert_of_notMem (by simp [h23, h24]),
          card_insert_of_notMem (by simp [h34]), card_singleton]
    let Srest := S \ Q4
    have hSrest3 : Srest.card = 3 := by rw [card_sdiff_of_subset hQ4sub, hS7, hQ4c]
    let eP : Fin 5 ≃ P := (P.equivFinOfCardEq hP5).symm
    let eS : Fin 3 ≃ Srest := (Srest.equivFinOfCardEq hSrest3).symm
    let xs : Fin 7 → P ⊕ Bool := fun i =>
      match i.val with
      | 0 => Sum.inr false
      | 1 => Sum.inl (eP ⟨0, by decide⟩)
      | 2 => Sum.inr true
      | 3 => Sum.inl (eP ⟨1, by decide⟩)
      | 4 => Sum.inl (eP ⟨2, by decide⟩)
      | 5 => Sum.inl (eP ⟨3, by decide⟩)
      | _ => Sum.inl (eP ⟨4, by decide⟩)
    let ys : Fin 7 → S := fun i =>
      match i.val with
      | 0 => ⟨b1, hb1⟩
      | 1 => ⟨a2, ha2⟩
      | 2 => ⟨b2, hb2⟩
      | 3 => ⟨(eS ⟨0, by decide⟩).1, sdiff_subset (eS ⟨0, by decide⟩).2⟩
      | 4 => ⟨(eS ⟨1, by decide⟩).1, sdiff_subset (eS ⟨1, by decide⟩).2⟩
      | 5 => ⟨(eS ⟨2, by decide⟩).1, sdiff_subset (eS ⟨2, by decide⟩).2⟩
      | _ => ⟨a1, ha1⟩
    have hxs : Function.Injective xs := by
      intro i j hij; fin_cases i <;> fin_cases j <;> simp only [xs] at hij ⊢
      all_goals first | rfl | cases hij | (have h := eP.injective (Sum.inl.inj hij); cases h)
    have hys : Function.Injective ys := by
      have hneQ : ∀ k : Fin 3, (eS k).1 ≠ a1 ∧ (eS k).1 ≠ b1 ∧ (eS k).1 ≠ a2 ∧ (eS k).1 ≠ b2 := fun k => by
        have hnot := (mem_sdiff.mp (eS k).2).2
        simp only [Q4, mem_insert, mem_singleton, not_or] at hnot
        exact ⟨hnot.1, hnot.2.1, hnot.2.2.1, hnot.2.2.2⟩
      intro i j hij; have hv := congrArg Subtype.val hij
      fin_cases i <;> fin_cases j <;> dsimp only [ys] at hv
      all_goals first
        | rfl
        | exact (h12 hv).elim | exact (h12 hv.symm).elim
        | exact (h34 hv).elim | exact (h34 hv.symm).elim
        | exact (h13 hv).elim | exact (h13 hv.symm).elim
        | exact (h14 hv).elim | exact (h14 hv.symm).elim
        | exact (h23 hv).elim | exact (h23 hv.symm).elim
        | exact (h24 hv).elim | exact (h24 hv.symm).elim
        | exact ((hneQ _).1 hv).elim | exact ((hneQ _).1 hv.symm).elim
        | exact ((hneQ _).2.1 hv).elim | exact ((hneQ _).2.1 hv.symm).elim
        | exact ((hneQ _).2.2.1 hv).elim | exact ((hneQ _).2.2.1 hv.symm).elim
        | exact ((hneQ _).2.2.2 hv).elim | exact ((hneQ _).2.2.2 hv.symm).elim
        | (have h := eS.injective (Subtype.ext hv); cases h)
    apply hnoK
    refine ⟨xs, ys, hxs, hys, fun i => ?_⟩
    fin_cases i
    · exact ⟨hRK _ _ (Or.inr rfl), hall_inl _ _⟩
    · exact ⟨hall_inl _ _, hRK _ _ (Or.inl rfl)⟩
    · exact ⟨hRK _ _ (Or.inr rfl), hall_inl _ _⟩
    · exact ⟨hall_inl _ _, hall_inl _ _⟩
    · exact ⟨hall_inl _ _, hall_inl _ _⟩
    · exact ⟨hall_inl _ _, hall_inl _ _⟩
    · exact ⟨hall_inl _ _, hRK _ _ (Or.inl rfl)⟩
  -- Contract the two dummy rows in `hcyc` via `flatMap` into a 12-vertex list!
  obtain ⟨xs, ys, hxs, hys, hadj⟩ := hcyc
  let blk : Fin 7 → List V := fun i => match xs i with
    | Sum.inl p => [p.1, (ys i).1]
    | Sum.inr _ => [(ys i).1]
  let hd : Fin 7 → V := fun i => match xs i with
    | Sum.inl p => p.1
    | Sum.inr _ => (ys i).1
  let lst : Fin 7 → V := fun i => (ys i).1
  have hblk_ch : ∀ i, (blk i).IsChain R.Adj := fun i => by
    dsimp only [blk]; cases h : xs i with
    | inl p =>
      have h1 := (hadj i).1; rw [h] at h1
      exact List.isChain_cons_cons.mpr ⟨h1, List.isChain_singleton _⟩
    | inr b => exact List.isChain_singleton _
  have hblk_hd : ∀ i, (blk i).head? = some (hd i) := fun i => by
    dsimp only [blk, hd]; cases xs i <;> rfl
  have hblk_lst : ∀ i, (blk i).getLast? = some (lst i) := fun i => by
    dsimp only [blk, lst]; cases xs i <;> rfl
  have hstep : ∀ i : Fin 7, R.Adj (lst i) (hd ⟨(i.val + 1) % 7, Nat.mod_lt _ (by decide)⟩) := by
    intro i
    let j : Fin 7 := ⟨(i.val + 1) % 7, Nat.mod_lt _ (by decide)⟩
    have hij : i ≠ j := fun h => by
      have hv := congrArg Fin.val h; dsimp only [j] at hv; have := i.isLt; omega
    have hyne : (ys i).1 ≠ (ys j).1 := fun h => hij (hys (Subtype.ext h))
    have h2 := (hadj i).2
    have h1 := (hadj j).1
    dsimp only [lst, hd]
    cases hx : xs j with
    | inl q => rw [hx] at h2; exact h2.symm
    | inr b =>
      rw [hx] at h2 h1
      cases b
      · rcases h2 with hi1 | hi1 <;> rcases h1 with hj1 | hj1
        · exact (hyne (hi1.trans hj1.symm)).elim
        · rw [hi1, hj1]; exact he1
        · rw [hi1, hj1]; exact he1.symm
        · exact (hyne (hi1.trans hj1.symm)).elim
      · rcases h2 with hi1 | hi1 <;> rcases h1 with hj1 | hj1
        · exact (hyne (hi1.trans hj1.symm)).elim
        · rw [hi1, hj1]; exact he2
        · rw [hi1, hj1]; exact he2.symm
        · exact (hyne (hi1.trans hj1.symm)).elim
  let L : List V := (List.finRange 7).flatMap blk
  have hlen : L.length = 12 := by
    have hsum : L.length = ∑ i : Fin 7, (blk i).length := by
      dsimp only [L]; rw [List.length_flatMap]
      have h1 : (List.finRange 7).toFinset = (univ : Finset (Fin 7)) := List.toFinset_finRange 7
      rw [← h1, List.sum_toFinset _ (List.nodup_finRange 7)]
    rw [hsum]
    have hcardA : Fintype.card (P ⊕ Bool) = 7 := by rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_bool, hP5]
    have hsurj : Function.Surjective xs :=
      (Finite.injective_iff_surjective_of_equiv ((Fintype.equivFinOfCardEq hcardA).symm)).mp hxs
    have hbij : Function.Bijective xs := ⟨hxs, hsurj⟩
    let e : Fin 7 ≃ P ⊕ Bool := Equiv.ofBijective xs hbij
    have hlen_eq : ∀ i : Fin 7, (blk i).length = match e i with | Sum.inl _ => 2 | Sum.inr _ => 1 := fun i => by
      have he : e i = xs i := rfl
      rw [he]; dsimp only [blk]; cases xs i <;> rfl
    simp_rw [hlen_eq]
    have htot : (∑ i : Fin 7, match e i with | Sum.inl _ => 2 | Sum.inr _ => 1) =
        ∑ x : P ⊕ Bool, match x with | Sum.inl _ => 2 | Sum.inr _ => 1 :=
      Fintype.sum_equiv e _ _ (fun _ => rfl)
    rw [htot, Fintype.sum_sum_type]
    simp [hP5]
  have hnd : L.Nodup := by
    dsimp only [L]
    rw [List.nodup_flatMap]
    refine ⟨fun i _ => ?_, ?_⟩
    · dsimp only [blk]; cases h : xs i with
      | inl p =>
        rw [List.nodup_cons, List.mem_singleton]
        exact ⟨fun heq => Finset.disjoint_left.mp hDPS p.2 (heq ▸ (ys i).2), List.nodup_singleton _⟩
      | inr _ => exact List.nodup_singleton _
    · refine (List.nodup_finRange 7).imp fun {i j} hij => ?_
      intro v hvi hvj
      dsimp only [blk] at hvi hvj
      cases hi : xs i with
      | inl p =>
        rw [hi] at hvi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hvi
        cases hj : xs j with
        | inl q =>
          rw [hj] at hvj; simp only [List.mem_cons, List.not_mem_nil, or_false] at hvj
          rcases hvi with rfl | rfl <;> rcases hvj with heq | heq
          · exact hij (hxs (hi.trans (by rw [hj]; exact congrArg Sum.inl (Subtype.ext heq))))
          · exact Finset.disjoint_left.mp hDPS p.2 (heq ▸ (ys j).2)
          · exact Finset.disjoint_left.mp hDPS q.2 (heq.symm ▸ (ys i).2)
          · exact hij (hys (Subtype.ext heq))
        | inr _ =>
          rw [hj] at hvj; rw [List.mem_singleton] at hvj
          rcases hvi with rfl | rfl
          · exact Finset.disjoint_left.mp hDPS p.2 (hvj ▸ (ys j).2)
          · exact hij (hys (Subtype.ext hvj))
      | inr _ =>
        rw [hi] at hvi; rw [List.mem_singleton] at hvi
        cases hj : xs j with
        | inl q =>
          rw [hj] at hvj; simp only [List.mem_cons, List.not_mem_nil, or_false] at hvj
          rcases hvj with heq | heq
          · exact Finset.disjoint_left.mp hDPS q.2 (heq.symm ▸ hvi.symm ▸ (ys i).2)
          · exact hij (hys (Subtype.ext (hvi.symm.trans heq)))
        | inr _ =>
          rw [hj] at hvj; rw [List.mem_singleton] at hvj
          exact hij (hys (Subtype.ext (hvi.symm.trans hvj)))
  have hLch : L.IsChain R.Adj := by
    refine isChain_flatMap_blocks blk hd lst hblk_ch hblk_hd hblk_lst (List.finRange 7) ?_
    rw [List.isChain_iff_getElem]
    intro k hk
    simp only [List.length_finRange] at hk
    simp only [List.getElem_finRange]
    have hstepk := hstep ⟨k, by omega⟩
    have hmod : (k + 1) % 7 = k + 1 := Nat.mod_eq_of_lt (by omega)
    simpa [hmod] using hstepk
  have hwrap : R.Adj (L.get ⟨11, by omega⟩) (L.get ⟨0, by omega⟩) := by
    have hhd : L.head? = some (hd ⟨0, by decide⟩) := by
      have hfr : List.finRange 7 = ⟨0, by decide⟩ :: (List.finRange 7).tail := by decide
      dsimp only [L]; rw [hfr, List.flatMap_cons, List.head?_append, hblk_hd]; rfl
    have hlst : L.getLast? = some (lst ⟨6, by decide⟩) := by
      have hfr : List.finRange 7 = (List.finRange 7).dropLast ++ [⟨6, by decide⟩] := by decide
      dsimp only [L]; rw [hfr, List.flatMap_append, List.flatMap_singleton, List.getLast?_append, hblk_lst]; rfl
    have h0 : L.get ⟨0, by omega⟩ = hd ⟨0, by decide⟩ := by
      have := List.head?_eq_getElem? (l := L); rw [hhd, List.getElem?_eq_getElem (by omega)] at this
      exact (Option.some.inj this).symm
    have h11 : L.get ⟨11, by omega⟩ = lst ⟨6, by decide⟩ := by
      have := List.getLast?_eq_getElem? (l := L); rw [hlst, hlen, List.getElem?_eq_getElem (by omega)] at this
      exact (Option.some.inj this).symm
    rw [h0, h11]
    exact hstep ⟨6, by decide⟩
  exact cycle12_of_list L hlen hnd hLch hwrap

/-- Helper for §4.2.3 Subcase `h = 7`: build a red `5`-path from `t ∈ L ∪ U` to `b ∈ L` using
    `2` rows of `Q` and `3` vertices of `L` with an internal red edge `c d` inside `L`! -/
private lemma red_5path_with_L_edge [DecidableEq V] {R : SimpleGraph V} [DecidableRel R.Adj]
    {Q L : Finset V} (hQ5 : Q.card = 5) (hDQL : Disjoint Q L)
    (hQ4 : ∀ y ∈ L, 4 ≤ (Q.filter fun q => R.Adj q y).card)
    {t b c d : V} (htQ4 : 4 ≤ (Q.filter fun q => R.Adj q t).card) (htQ : t ∉ Q)
    (hb : b ∈ L) (hc : c ∈ L) (hd : d ∈ L) (hcd : R.Adj c d)
    (htb : t ≠ b) (hL_size : (t ∈ L → 5 ≤ L.card) ∧ (t ∉ L → 4 ≤ L.card))
    (ht_not_cd : b = c ∨ b = d → t ≠ c ∧ t ≠ d) :
    HasPathIn R (insert t (Q ∪ L)) 5 t b := by
  classical
  have hQ_com : ∀ x y : V, 4 ≤ (Q.filter fun q => R.Adj q x).card → 4 ≤ (Q.filter fun q => R.Adj q y).card →
      3 ≤ (Q.filter fun q => R.Adj q x ∧ R.Adj q y).card := by
    intro x y hx hy
    have hci := card_union_add_card_inter (Q.filter fun q => R.Adj q x) (Q.filter fun q => R.Adj q y)
    have hun : (Q.filter (fun q => R.Adj q x) ∪ Q.filter (fun q => R.Adj q y)).card ≤ 5 :=
      (card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))).trans (le_of_eq hQ5)
    have heq : Q.filter (fun q => R.Adj q x) ∩ Q.filter (fun q => R.Adj q y) =
        Q.filter fun q => R.Adj q x ∧ R.Adj q y := by ext q; simp only [mem_inter, mem_filter]; tauto
    rw [heq] at hci; omega
  have hcd_ne : c ≠ d := hcd.ne
  -- Helper: build 5-path `v0 - q1 - v1 - q2 - v2 - v3` where `v2 - v3` is an R-edge!
  have hbuild_end : ∀ (v0 v1 v2 v3 : V), v0 = t → v3 = b →
      v1 ∈ L → v2 ∈ L → v3 ∈ L →
      v0 ≠ v1 → v0 ≠ v2 → v0 ≠ v3 → v1 ≠ v2 → v1 ≠ v3 → v2 ≠ v3 → R.Adj v2 v3 →
      HasPathIn R (insert t (Q ∪ L)) 5 t b := by
    intro v0 v1 v2 v3 hv0 hv3 hv1L hv2L hv3L h01 h02 h03 h12 h13 h23 hR23
    subst v0; subst v3
    have h1 := hQ_com t v1 htQ4 (hQ4 v1 hv1L)
    have h2 := hQ_com v1 v2 (hQ4 v1 hv1L) (hQ4 v2 hv2L)
    obtain ⟨q1, hq1⟩ := card_pos.mp (by omega : 0 < (Q.filter fun q => R.Adj q t ∧ R.Adj q v1).card)
    have h2er : 2 ≤ ((Q.filter fun q => R.Adj q v1 ∧ R.Adj q v2).erase q1).card := by
      by_cases h : q1 ∈ Q.filter fun q => R.Adj q v1 ∧ R.Adj q v2
      · rw [card_erase_of_mem h]; omega
      · rw [erase_eq_of_notMem h]; omega
    obtain ⟨q2, hq2⟩ := card_pos.mp (by omega : 0 < ((Q.filter fun q => R.Adj q v1 ∧ R.Adj q v2).erase q1).card)
    have hq12 : q1 ≠ q2 := (mem_erase.mp hq2).1.symm
    obtain ⟨hq1Q, hRq1t, hRq1v1⟩ := mem_filter.mp hq1
    obtain ⟨hq2Q, hRq2v1, hRq2v2⟩ := mem_filter.mp (erase_subset _ _ hq2)
    have hqL : ∀ q ∈ Q, ∀ x ∈ L, q ≠ x := fun q hq x hx h => Finset.disjoint_left.mp hDQL hq (h ▸ hx)
    let f : Fin 6 → V := fun i => match i.val with
      | 0 => t | 1 => q1 | 2 => v1 | 3 => q2 | 4 => v2 | _ => b
    refine ⟨f, ?_, ?_, rfl, rfl, ?_⟩
    · intro i j hij; fin_cases i <;> fin_cases j <;> simp only [f] at hij
      all_goals first
        | rfl
        | exact (htQ (hij ▸ hq1Q)).elim | exact (htQ (hij.symm ▸ hq1Q)).elim
        | exact (htQ (hij ▸ hq2Q)).elim | exact (htQ (hij.symm ▸ hq2Q)).elim
        | exact (hq12 hij).elim | exact (hq12 hij.symm).elim
        | exact (h01 hij).elim | exact (h01 hij.symm).elim
        | exact (h02 hij).elim | exact (h02 hij.symm).elim
        | exact (h03 hij).elim | exact (h03 hij.symm).elim
        | exact (h12 hij).elim | exact (h12 hij.symm).elim
        | exact (h13 hij).elim | exact (h13 hij.symm).elim
        | exact (h23 hij).elim | exact (h23 hij.symm).elim
        | exact (hqL q1 hq1Q _ hv1L hij).elim | exact (hqL q1 hq1Q _ hv1L hij.symm).elim
        | exact (hqL q1 hq1Q _ hv2L hij).elim | exact (hqL q1 hq1Q _ hv2L hij.symm).elim
        | exact (hqL q1 hq1Q _ hv3L hij).elim | exact (hqL q1 hq1Q _ hv3L hij.symm).elim
        | exact (hqL q2 hq2Q _ hv1L hij).elim | exact (hqL q2 hq2Q _ hv1L hij.symm).elim
        | exact (hqL q2 hq2Q _ hv2L hij).elim | exact (hqL q2 hq2Q _ hv2L hij.symm).elim
        | exact (hqL q2 hq2Q _ hv3L hij).elim | exact (hqL q2 hq2Q _ hv3L hij.symm).elim
    · intro i; fin_cases i <;> simp [f, hq1Q, hq2Q, hv1L, hv2L, hv3L]
    · intro i; fin_cases i
      · exact hRq1t.symm
      · exact hRq1v1
      · exact hRq2v1.symm
      · exact hRq2v2
      · exact hR23
  -- Helper: build 5-path `v0 - q1 - v1 - v2 - q2 - v3` where `v1 - v2` is an R-edge!
  have hbuild_mid : ∀ (v0 v1 v2 v3 : V), v0 = t → v3 = b →
      v1 ∈ L → v2 ∈ L → v3 ∈ L →
      v0 ≠ v1 → v0 ≠ v2 → v0 ≠ v3 → v1 ≠ v2 → v1 ≠ v3 → v2 ≠ v3 → R.Adj v1 v2 →
      HasPathIn R (insert t (Q ∪ L)) 5 t b := by
    intro v0 v1 v2 v3 hv0 hv3 hv1L hv2L hv3L h01 h02 h03 h12 h13 h23 hR12
    subst v0; subst v3
    have h1 := hQ_com t v1 htQ4 (hQ4 v1 hv1L)
    have h2 := hQ_com v2 b (hQ4 v2 hv2L) (hQ4 b hv3L)
    obtain ⟨q1, hq1⟩ := card_pos.mp (by omega : 0 < (Q.filter fun q => R.Adj q t ∧ R.Adj q v1).card)
    have h2er : 2 ≤ ((Q.filter fun q => R.Adj q v2 ∧ R.Adj q b).erase q1).card := by
      by_cases h : q1 ∈ Q.filter fun q => R.Adj q v2 ∧ R.Adj q b
      · rw [card_erase_of_mem h]; omega
      · rw [erase_eq_of_notMem h]; omega
    obtain ⟨q2, hq2⟩ := card_pos.mp (by omega : 0 < ((Q.filter fun q => R.Adj q v2 ∧ R.Adj q b).erase q1).card)
    have hq12 : q1 ≠ q2 := (mem_erase.mp hq2).1.symm
    obtain ⟨hq1Q, hRq1t, hRq1v1⟩ := mem_filter.mp hq1
    obtain ⟨hq2Q, hRq2v2, hRq2b⟩ := mem_filter.mp (erase_subset _ _ hq2)
    have hqL : ∀ q ∈ Q, ∀ x ∈ L, q ≠ x := fun q hq x hx h => Finset.disjoint_left.mp hDQL hq (h ▸ hx)
    let f : Fin 6 → V := fun i => match i.val with
      | 0 => t | 1 => q1 | 2 => v1 | 3 => v2 | 4 => q2 | _ => b
    refine ⟨f, ?_, ?_, rfl, rfl, ?_⟩
    · intro i j hij; fin_cases i <;> fin_cases j <;> simp only [f] at hij
      all_goals first
        | rfl
        | exact (htQ (hij ▸ hq1Q)).elim | exact (htQ (hij.symm ▸ hq1Q)).elim
        | exact (htQ (hij ▸ hq2Q)).elim | exact (htQ (hij.symm ▸ hq2Q)).elim
        | exact (hq12 hij).elim | exact (hq12 hij.symm).elim
        | exact (h01 hij).elim | exact (h01 hij.symm).elim
        | exact (h02 hij).elim | exact (h02 hij.symm).elim
        | exact (h03 hij).elim | exact (h03 hij.symm).elim
        | exact (h12 hij).elim | exact (h12 hij.symm).elim
        | exact (h13 hij).elim | exact (h13 hij.symm).elim
        | exact (h23 hij).elim | exact (h23 hij.symm).elim
        | exact (hqL q1 hq1Q _ hv1L hij).elim | exact (hqL q1 hq1Q _ hv1L hij.symm).elim
        | exact (hqL q1 hq1Q _ hv2L hij).elim | exact (hqL q1 hq1Q _ hv2L hij.symm).elim
        | exact (hqL q1 hq1Q _ hv3L hij).elim | exact (hqL q1 hq1Q _ hv3L hij.symm).elim
        | exact (hqL q2 hq2Q _ hv1L hij).elim | exact (hqL q2 hq2Q _ hv1L hij.symm).elim
        | exact (hqL q2 hq2Q _ hv2L hij).elim | exact (hqL q2 hq2Q _ hv2L hij.symm).elim
        | exact (hqL q2 hq2Q _ hv3L hij).elim | exact (hqL q2 hq2Q _ hv3L hij.symm).elim
    · intro i; fin_cases i <;> simp [f, hq1Q, hq2Q, hv1L, hv2L, hv3L]
    · intro i; fin_cases i
      · exact hRq1t.symm
      · exact hRq1v1
      · exact hR12
      · exact hRq2v2.symm
      · exact hRq2b
  -- Helper: build 5-path `v0 - v1 - q1 - v2 - q2 - v3` where `v0 - v1` is an R-edge!
  have hbuild_start : ∀ (v0 v1 v2 v3 : V), v0 = t → v3 = b →
      v1 ∈ L → v2 ∈ L → v3 ∈ L →
      v0 ≠ v1 → v0 ≠ v2 → v0 ≠ v3 → v1 ≠ v2 → v1 ≠ v3 → v2 ≠ v3 → R.Adj v0 v1 →
      HasPathIn R (insert t (Q ∪ L)) 5 t b := by
    intro v0 v1 v2 v3 hv0 hv3 hv1L hv2L hv3L h01 h02 h03 h12 h13 h23 hR01
    subst v0; subst v3
    have h1 := hQ_com v1 v2 (hQ4 v1 hv1L) (hQ4 v2 hv2L)
    have h2 := hQ_com v2 b (hQ4 v2 hv2L) (hQ4 b hv3L)
    obtain ⟨q1, hq1⟩ := card_pos.mp (by omega : 0 < (Q.filter fun q => R.Adj q v1 ∧ R.Adj q v2).card)
    have h2er : 2 ≤ ((Q.filter fun q => R.Adj q v2 ∧ R.Adj q b).erase q1).card := by
      by_cases h : q1 ∈ Q.filter fun q => R.Adj q v2 ∧ R.Adj q b
      · rw [card_erase_of_mem h]; omega
      · rw [erase_eq_of_notMem h]; omega
    obtain ⟨q2, hq2⟩ := card_pos.mp (by omega : 0 < ((Q.filter fun q => R.Adj q v2 ∧ R.Adj q b).erase q1).card)
    have hq12 : q1 ≠ q2 := (mem_erase.mp hq2).1.symm
    obtain ⟨hq1Q, hRq1v1, hRq1v2⟩ := mem_filter.mp hq1
    obtain ⟨hq2Q, hRq2v2, hRq2b⟩ := mem_filter.mp (erase_subset _ _ hq2)
    have hqL : ∀ q ∈ Q, ∀ x ∈ L, q ≠ x := fun q hq x hx h => Finset.disjoint_left.mp hDQL hq (h ▸ hx)
    let f : Fin 6 → V := fun i => match i.val with
      | 0 => t | 1 => v1 | 2 => q1 | 3 => v2 | 4 => q2 | _ => b
    refine ⟨f, ?_, ?_, rfl, rfl, ?_⟩
    · intro i j hij; fin_cases i <;> fin_cases j <;> simp only [f] at hij
      all_goals first
        | rfl
        | exact (htQ (hij ▸ hq1Q)).elim | exact (htQ (hij.symm ▸ hq1Q)).elim
        | exact (htQ (hij ▸ hq2Q)).elim | exact (htQ (hij.symm ▸ hq2Q)).elim
        | exact (hq12 hij).elim | exact (hq12 hij.symm).elim
        | exact (h01 hij).elim | exact (h01 hij.symm).elim
        | exact (h02 hij).elim | exact (h02 hij.symm).elim
        | exact (h03 hij).elim | exact (h03 hij.symm).elim
        | exact (h12 hij).elim | exact (h12 hij.symm).elim
        | exact (h13 hij).elim | exact (h13 hij.symm).elim
        | exact (h23 hij).elim | exact (h23 hij.symm).elim
        | exact (hqL q1 hq1Q _ hv1L hij).elim | exact (hqL q1 hq1Q _ hv1L hij.symm).elim
        | exact (hqL q1 hq1Q _ hv2L hij).elim | exact (hqL q1 hq1Q _ hv2L hij.symm).elim
        | exact (hqL q1 hq1Q _ hv3L hij).elim | exact (hqL q1 hq1Q _ hv3L hij.symm).elim
        | exact (hqL q2 hq2Q _ hv1L hij).elim | exact (hqL q2 hq2Q _ hv1L hij.symm).elim
        | exact (hqL q2 hq2Q _ hv2L hij).elim | exact (hqL q2 hq2Q _ hv2L hij.symm).elim
        | exact (hqL q2 hq2Q _ hv3L hij).elim | exact (hqL q2 hq2Q _ hv3L hij.symm).elim
    · intro i; fin_cases i <;> simp [f, hq1Q, hq2Q, hv1L, hv2L, hv3L]
    · intro i; fin_cases i
      · exact hR01
      · exact hRq1v1.symm
      · exact hRq1v2
      · exact hRq2v2.symm
      · exact hRq2b
  -- Dispatch on `b = c`, `b = d`, `t = c`, `t = d`, or all 4 distinct!
  by_cases hbc : b = c
  · obtain ⟨htc, htd⟩ := ht_not_cd (Or.inl hbc)
    have hrem : (L \ {t, c, d}).Nonempty := by
      rw [← card_pos]
      by_cases htL : t ∈ L
      · have := hL_size.1 htL; have h1 := card_le_card (inter_subset_left (s₁ := {t, c, d}) (s₂ := L))
        have h3 : ({t, c, d} : Finset V).card ≤ 3 := (card_insert_le _ _).trans (by exact Nat.add_le_add_right ((card_insert_le _ _).trans (by simp)) 1)
        rw [card_sdiff]; omega
      · have := hL_size.2 htL
        have hsub : {t, c, d} ∩ L ⊆ {c, d} := fun z hz => by
          obtain ⟨hzt, hzL⟩ := mem_inter.mp hz
          simp only [mem_insert, mem_singleton] at hzt ⊢
          rcases hzt with rfl | h | h
          · exact (htL hzL).elim
          · exact Or.inl h
          · exact Or.inr h
        have h2 := (card_le_card hsub).trans (card_le_two)
        rw [card_sdiff]; omega
    obtain ⟨e, he⟩ := hrem
    have heL : e ∈ L := (mem_sdiff.mp he).1
    have heN := (mem_sdiff.mp he).2; simp only [mem_insert, mem_singleton, not_or] at heN
    exact hbuild_end t e d b rfl rfl heL hd hb (Ne.symm heN.1) htd htb heN.2.2 (hbc ▸ heN.2.1) (hbc ▸ hcd_ne.symm) (hbc ▸ hcd.symm)
  · by_cases hbd : b = d
    · obtain ⟨htc, htd⟩ := ht_not_cd (Or.inr hbd)
      have hrem : (L \ {t, c, d}).Nonempty := by
        rw [← card_pos]
        by_cases htL : t ∈ L
        · have := hL_size.1 htL; have h1 := card_le_card (inter_subset_left (s₁ := {t, c, d}) (s₂ := L))
          have h3 : ({t, c, d} : Finset V).card ≤ 3 := (card_insert_le _ _).trans (by exact Nat.add_le_add_right ((card_insert_le _ _).trans (by simp)) 1)
          rw [card_sdiff]; omega
        · have := hL_size.2 htL
          have hsub : {t, c, d} ∩ L ⊆ {c, d} := fun z hz => by
            obtain ⟨hzt, hzL⟩ := mem_inter.mp hz
            simp only [mem_insert, mem_singleton] at hzt ⊢
            rcases hzt with rfl | h | h
            · exact (htL hzL).elim
            · exact Or.inl h
            · exact Or.inr h
          have h2 := (card_le_card hsub).trans (card_le_two)
          rw [card_sdiff]; omega
      obtain ⟨e, he⟩ := hrem
      have heL : e ∈ L := (mem_sdiff.mp he).1
      have heN := (mem_sdiff.mp he).2; simp only [mem_insert, mem_singleton, not_or] at heN
      exact hbuild_end t e c b rfl rfl heL hc hb (Ne.symm heN.1) htc htb heN.2.1 (hbd ▸ heN.2.2) (hbd ▸ hcd_ne) (hbd ▸ hcd)
    · by_cases htc : t = c
      · have htL : t ∈ L := htc ▸ hc
        have hrem : (L \ {b, c, d}).Nonempty := by
          rw [← card_pos]; have := hL_size.1 htL
          have h1 := card_le_card (inter_subset_left (s₁ := {b, c, d}) (s₂ := L))
          have h3 : ({b, c, d} : Finset V).card ≤ 3 := (card_insert_le _ _).trans (by exact Nat.add_le_add_right ((card_insert_le _ _).trans (by simp)) 1)
          rw [card_sdiff]; omega
        obtain ⟨e, he⟩ := hrem
        have heL : e ∈ L := (mem_sdiff.mp he).1
        have heN := (mem_sdiff.mp he).2; simp only [mem_insert, mem_singleton, not_or] at heN
        exact hbuild_start t d e b rfl rfl hd heL hb (htc ▸ hcd_ne) (htc ▸ Ne.symm heN.2.1) htb (Ne.symm heN.2.2) (Ne.symm hbd) heN.1 (htc ▸ hcd)
      · by_cases htd : t = d
        · have htL : t ∈ L := htd ▸ hd
          have hrem : (L \ {b, c, d}).Nonempty := by
            rw [← card_pos]; have := hL_size.1 htL
            have h1 := card_le_card (inter_subset_left (s₁ := {b, c, d}) (s₂ := L))
            have h3 : ({b, c, d} : Finset V).card ≤ 3 := (card_insert_le _ _).trans (by exact Nat.add_le_add_right ((card_insert_le _ _).trans (by simp)) 1)
            rw [card_sdiff]; omega
          obtain ⟨e, he⟩ := hrem
          have heL : e ∈ L := (mem_sdiff.mp he).1
          have heN := (mem_sdiff.mp he).2; simp only [mem_insert, mem_singleton, not_or] at heN
          exact hbuild_start t c e b rfl rfl hc heL hb (htd ▸ hcd_ne.symm) (htd ▸ Ne.symm heN.2.2) htb (Ne.symm heN.2.1) (Ne.symm hbc) heN.1 (htd ▸ hcd.symm)
        · exact hbuild_mid t c d b rfl rfl hc hd hb htc htd htb hcd_ne (Ne.symm hbc) (Ne.symm hbd) hcd

/-- Helper for §4.2.3 Subcase `h = 7`: exclude any red edge inside `L` whenever `H-L` has a red
    edge and (`U.Nonempty` or `H-L` has `≥ 2` blue edges at one centre `cB`)! -/
private lemma r10_no_red_edge_in_L_h7 [Fintype V] [DecidableEq V] {R B : SimpleGraph V}
    [DecidableRel R.Adj] [DecidableRel B.Adj]
    {P Q Y H L U Vset : Finset V}
    (hP5 : P.card = 5) (hQ5 : Q.card = 5) (hH7 : H.card = 7)
    (hDPQ : Disjoint P Q) (hDPY : Disjoint P Y) (hDQY : Disjoint Q Y)
    (hHY : H ⊆ Y) (hLY : L ⊆ Y) (hUY : U ⊆ Y) (hVY : Vset ⊆ Y)
    (hDHL : Disjoint H L) (hDHU : Disjoint H U) (hDHV : Disjoint H Vset)
    (hDLU : Disjoint L U) (hDLV : Disjoint L Vset)
    (hHUVL : H.card + L.card + U.card + Vset.card = 13)
    (hU1 : U.card ≤ 1) (hV1 : Vset.card ≤ 1)
    (hRB_P : ∀ p ∈ P, ∀ y ∈ Y, R.Adj p y ∨ B.Adj p y)
    (_hRB_Q : ∀ q ∈ Q, ∀ y ∈ Y, R.Adj q y ∨ B.Adj q y)
    (hnoR : ¬ cycleGraph 12 ⊑ R) (hnoB : ¬ cycleGraph 12 ⊑ B)
    (hH_rdeg : ∀ y ∈ H, 2 ≤ (P.filter fun p => R.Adj p y).card)
    (hU_rdeg : ∀ y ∈ U, 2 ≤ (P.filter fun p => R.Adj p y).card)
    (hP_missH : ∀ p ∈ P, (H.filter fun y => ¬ R.Adj p y).card ≤ 1)
    (hL_rdeg1 : ∀ y ∈ L, (P.filter fun p => R.Adj p y).card ≤ 1)
    (hV_rdeg1 : ∀ y ∈ Vset, (P.filter fun p => R.Adj p y).card ≤ 1)
    (hL_Q4 : ∀ y ∈ L, 4 ≤ (Q.filter fun q => R.Adj q y).card)
    (hU_Q4 : ∀ y ∈ U, 4 ≤ (Q.filter fun q => R.Adj q y).card)
    (hL_oneP : ∀ y1 ∈ L, ∀ y2 ∈ L, ∀ p1 ∈ P, ∀ p2 ∈ P, R.Adj p1 y1 → R.Adj p2 y2 → p1 = p2)
    (hHL_red : ∃ a ∈ H, ∃ b ∈ L, R.Adj a b)
    (hU_or_B2 : U.Nonempty ∨ ∃ cB ∈ H, ∃ b1 ∈ L, ∃ b2 ∈ L, b1 ≠ b2 ∧ B.Adj cB b1 ∧ B.Adj cB b2) :
    ∀ c ∈ L, ∀ d ∈ L, ¬ R.Adj c d := by
  classical
  intro c hcL d hdL hRcd
  obtain ⟨a, haH, b, hbL, hRab⟩ := hHL_red
  -- Helper: given `t ∉ P ∪ H`, `p3 ∈ P`, `R.Adj p3 t`, build a red `6`-path from `a` to `t` in `insert t (P ∪ H)`!
  have h6path : ∀ (t p3 : V), t ∉ P → t ∉ H → p3 ∈ P → R.Adj p3 t →
      HasPathIn R (insert t (P ∪ H)) 6 a t := by
    intro t p3 htP htH hp3P hRp3t
    have hp1_ex : ∃ p1 ∈ P.erase p3, R.Adj p1 a := by
      have hge := hH_rdeg a haH
      have her : 1 ≤ ((P.filter fun p => R.Adj p a).erase p3).card := by
        by_cases h : p3 ∈ P.filter fun p => R.Adj p a
        · rw [card_erase_of_mem h]; omega
        · rw [erase_eq_of_notMem h]; omega
      obtain ⟨p1, hp1⟩ := card_pos.mp (by omega : 0 < ((P.filter fun p => R.Adj p a).erase p3).card)
      exact ⟨p1, mem_erase.mpr ⟨(mem_erase.mp hp1).1, (mem_filter.mp (erase_subset _ _ hp1)).1⟩,
        (mem_filter.mp (erase_subset _ _ hp1)).2⟩
    obtain ⟨p1, hp1e, hRp1a⟩ := hp1_ex
    have hp13 : p1 ≠ p3 := (mem_erase.mp hp1e).1
    have hp1P : p1 ∈ P := erase_subset _ _ hp1e
    have hp2_ex : ((P.erase p3).erase p1).Nonempty := by
      rw [← card_pos, card_erase_of_mem hp1e, card_erase_of_mem hp3P, hP5]; omega
    obtain ⟨p2, hp2e⟩ := hp2_ex
    have hp21 : p2 ≠ p1 := (mem_erase.mp hp2e).1
    have hp23 : p2 ≠ p3 := (mem_erase.mp (erase_subset _ _ hp2e)).1
    have hp2P : p2 ∈ P := erase_subset _ _ (erase_subset _ _ hp2e)
    have hH_com : ∀ x y : V, x ∈ P → y ∈ P → 4 ≤ ((H.erase a).filter fun h => R.Adj x h ∧ R.Adj y h).card := by
      intro x y hx hy
      have hsub : ((H.erase a).filter fun h => ¬ (R.Adj x h ∧ R.Adj y h)) ⊆
          (H.filter fun h => ¬ R.Adj x h) ∪ (H.filter fun h => ¬ R.Adj y h) := by
        intro z hz; obtain ⟨hzE, hnot⟩ := mem_filter.mp hz; rw [not_and_or] at hnot
        rcases hnot with h | h <;> [exact mem_union_left _ (mem_filter.mpr ⟨erase_subset _ _ hzE, h⟩);
          exact mem_union_right _ (mem_filter.mpr ⟨erase_subset _ _ hzE, h⟩)]
      have hle2 : ((H.erase a).filter fun h => ¬ (R.Adj x h ∧ R.Adj y h)).card ≤ 2 :=
        (card_le_card hsub).trans ((card_union_le _ _).trans (by have := hP_missH x hx; have := hP_missH y hy; omega))
      have htot := Finset.card_filter_add_card_filter_not (s := H.erase a) (p := fun h => R.Adj x h ∧ R.Adj y h)
      rw [card_erase_of_mem haH, hH7] at htot; omega
    obtain ⟨h1, hh1⟩ := card_pos.mp (by have := hH_com p1 p2 hp1P hp2P; omega : 0 < ((H.erase a).filter fun h => R.Adj p1 h ∧ R.Adj p2 h).card)
    have hh2_pos : 0 < (((H.erase a).filter fun h => R.Adj p2 h ∧ R.Adj p3 h).erase h1).card := by
      have := hH_com p2 p3 hp2P hp3P
      by_cases h : h1 ∈ (H.erase a).filter fun h => R.Adj p2 h ∧ R.Adj p3 h
      · rw [card_erase_of_mem h]; omega
      · rw [erase_eq_of_notMem h]; omega
    obtain ⟨h2, hh2⟩ := card_pos.mp hh2_pos
    have hh12 : h1 ≠ h2 := (mem_erase.mp hh2).1.symm
    obtain ⟨hh1E, hRp1h1, hRp2h1⟩ := mem_filter.mp hh1
    obtain ⟨hh2E, hRp2h2, hRp3h2⟩ := mem_filter.mp (erase_subset _ _ hh2)
    have hh1a : h1 ≠ a := (mem_erase.mp hh1E).1; have hh1H : h1 ∈ H := erase_subset _ _ hh1E
    have hh2a : h2 ≠ a := (mem_erase.mp hh2E).1; have hh2H : h2 ∈ H := erase_subset _ _ hh2E
    have hPH : ∀ p ∈ P, ∀ h ∈ H, p ≠ h := fun p hp h hh he => Finset.disjoint_left.mp hDPY hp (he ▸ hHY hh)
    let f : Fin 7 → V := fun i => match i.val with
      | 0 => a | 1 => p1 | 2 => h1 | 3 => p2 | 4 => h2 | 5 => p3 | _ => t
    refine ⟨f, ?_, ?_, rfl, rfl, ?_⟩
    · intro i j hij; fin_cases i <;> fin_cases j <;> simp only [f] at hij
      all_goals first
        | rfl
        | exact (htP (hij ▸ hp1P)).elim | exact (htP (hij.symm ▸ hp1P)).elim
        | exact (htP (hij ▸ hp2P)).elim | exact (htP (hij.symm ▸ hp2P)).elim
        | exact (htP (hij ▸ hp3P)).elim | exact (htP (hij.symm ▸ hp3P)).elim
        | exact (htH (hij ▸ haH)).elim | exact (htH (hij.symm ▸ haH)).elim
        | exact (htH (hij ▸ hh1H)).elim | exact (htH (hij.symm ▸ hh1H)).elim
        | exact (htH (hij ▸ hh2H)).elim | exact (htH (hij.symm ▸ hh2H)).elim
        | exact (hp13 hij).elim | exact (hp13 hij.symm).elim
        | exact (hp21 hij).elim | exact (hp21 hij.symm).elim
        | exact (hp23 hij).elim | exact (hp23 hij.symm).elim
        | exact (hh1a hij).elim | exact (hh1a hij.symm).elim
        | exact (hh2a hij).elim | exact (hh2a hij.symm).elim
        | exact (hh12 hij).elim | exact (hh12 hij.symm).elim
        | exact (hPH _ hp1P _ haH hij).elim | exact (hPH _ hp1P _ haH hij.symm).elim
        | exact (hPH _ hp1P _ hh1H hij).elim | exact (hPH _ hp1P _ hh1H hij.symm).elim
        | exact (hPH _ hp1P _ hh2H hij).elim | exact (hPH _ hp1P _ hh2H hij.symm).elim
        | exact (hPH _ hp2P _ haH hij).elim | exact (hPH _ hp2P _ haH hij.symm).elim
        | exact (hPH _ hp2P _ hh1H hij).elim | exact (hPH _ hp2P _ hh1H hij.symm).elim
        | exact (hPH _ hp2P _ hh2H hij).elim | exact (hPH _ hp2P _ hh2H hij.symm).elim
        | exact (hPH _ hp3P _ haH hij).elim | exact (hPH _ hp3P _ haH hij.symm).elim
        | exact (hPH _ hp3P _ hh1H hij).elim | exact (hPH _ hp3P _ hh1H hij.symm).elim
        | exact (hPH _ hp3P _ hh2H hij).elim | exact (hPH _ hp3P _ hh2H hij.symm).elim
    · intro i; fin_cases i <;> simp [f, haH, hh1H, hh2H, hp1P, hp2P, hp3P]
    · intro i; fin_cases i
      · exact hRp1a.symm
      · exact hRp1h1
      · exact hRp2h1.symm
      · exact hRp2h2
      · exact hRp3h2.symm
      · exact hRp3t
  -- Helper: glue `6`-path `a -> t` (in `insert t (P ∪ H)`) and `5`-path `t -> b` (in `insert t (Q ∪ L)`) + edge `b -> a`!
  have hclose12 : ∀ (t : V), t ∉ P → t ∉ H → t ∉ Q → t ≠ b →
      HasPathIn R (insert t (P ∪ H)) 6 a t →
      HasPathIn R (insert t (Q ∪ L)) 5 t b → False := by
    intro t htP htH htQ htb hp1 hp2
    have hdisj_int : Disjoint (P ∪ H) (Q ∪ L) := by
      rw [Finset.disjoint_left]; intro z hz1 hz2
      rcases mem_union.mp hz1 with h1 | h1 <;> rcases mem_union.mp hz2 with h2 | h2
      · exact Finset.disjoint_left.mp hDPQ h1 h2
      · exact Finset.disjoint_left.mp hDPY h1 (hLY h2)
      · exact Finset.disjoint_right.mp hDQY (hHY h1) h2
      · exact Finset.disjoint_left.mp hDHL h1 h2
    -- Extend `hp2` (`t -> b`, len 5) by `b - a` to `t -> a` (len 6) in `insert a (insert t (Q ∪ L))`!
    obtain ⟨g, hginj, hgmem, hg0, hg5, hgadj⟩ := hp2
    have haNot : a ∉ insert t (Q ∪ L) := by
      simp only [mem_insert, mem_union, not_or]
      exact ⟨fun h => htH (h ▸ haH), Finset.disjoint_right.mp hDQY (hHY haH), Finset.disjoint_left.mp hDHL haH⟩
    let g' : Fin 7 → V := fun i => if hi : i.val ≤ 5 then g ⟨i.val, by omega⟩ else a
    have hp2' : HasPathIn R (insert a (insert t (Q ∪ L))) 6 t a := by
      refine ⟨g', ?_, ?_, by dsimp only [g']; rw [dite_eq_left (by decide)]; exact hg0, by dsimp only [g']; rw [dite_eq_right (by decide)], ?_⟩
      · intro i j hij; dsimp only [g'] at hij; split_ifs at hij with hi hj hj
        · have := congrArg Fin.val (hginj hij); dsimp only at this; exact Fin.ext this
        · exact (haNot (hij ▸ hgmem _)).elim
        · exact (haNot (hij.symm ▸ hgmem _)).elim
        · have := i.isLt; have := j.isLt; exact Fin.ext (by omega)
      · intro i; dsimp only [g']; split_ifs
        · exact mem_insert_of_mem (hgmem _)
        · exact mem_insert_self _ _
      · intro i; dsimp only [g']; by_cases hi : i.val < 5
        · rw [dite_eq_left (by omega), dite_eq_left (by omega)]; exact hgadj ⟨i.val, hi⟩
        · have hi5 : i.val = 5 := by have := i.isLt; omega
          rw [dite_eq_left (by omega), dite_eq_right (by omega)]
          have hidx : (⟨i.val, by omega⟩ : Fin 6) = ⟨5, by decide⟩ := Fin.ext hi5
          rw [hidx, hg5]; exact hRab.symm
    obtain ⟨f1, hf1i, hf1m, hf10, hf16, hf1a⟩ := hp1
    obtain ⟨f2, hf2i, hf2m, hf20, hf26, hf2a⟩ := hp2'.symm
    have hcomb : HasCycleIn R univ (6 + 6) :=
      HasCycleIn.of_two_paths (a := 6) (b := 6) (by decide) (by decide) hf1i hf2i
        (fun _ => mem_univ _) (fun _ => mem_univ _) hf10 hf16 hf20 hf26 hf1a hf2a fun i j hj1 hj2 heq => by
          have hx1 := hf1m i; have hx2 := hf2m j
          rw [heq] at hx1
          have hne_a : f2 j ≠ a := fun h => by
            have := congrArg Fin.val (hf2i (h.trans hf20.symm)); dsimp only at this; omega
          have hne_t : f2 j ≠ t := fun h => by
            have := congrArg Fin.val (hf2i (h.trans hf26.symm)); dsimp only at this; omega
          rcases mem_insert.mp hx1 with h | hxPH
          · exact hne_t h
          · rcases mem_insert.mp hx2 with h | hx2'
            · exact hne_a h
            · rcases mem_insert.mp hx2' with h | hxQL
              · exact hne_t h
              · exact Finset.disjoint_left.mp hdisj_int hxPH hxQL
    exact hnoR (hcomb.to_cycleGraph (by decide))
  rcases hU_or_B2 with ⟨w, hwU⟩ | ⟨cB, hcBH, b1, hb1L, b2, hb2L, hb12, hBc1, hBc2⟩
  · -- Sub-subcase (i): `U.Nonempty` (`w ∈ U`).
    have hwP : w ∉ P := fun h => Finset.disjoint_left.mp hDPY h (hUY hwU)
    have hwH : w ∉ H := fun h => Finset.disjoint_right.mp hDHU hwU h
    have hwQ : w ∉ Q := fun h => Finset.disjoint_left.mp hDQY h (hUY hwU)
    have hwL : w ∉ L := fun h => Finset.disjoint_right.mp hDLU hwU h
    have hwb : w ≠ b := fun h => hwL (h ▸ hbL)
    obtain ⟨p3, hp3⟩ := card_pos.mp (by have := hU_rdeg w hwU; omega : 0 < (P.filter fun p => R.Adj p w).card)
    have hp1 := h6path w p3 hwP hwH (mem_filter.mp hp3).1 (mem_filter.mp hp3).2
    have hL4 : 4 ≤ L.card := by
      have : 1 ≤ U.card := card_pos.mpr ⟨w, hwU⟩
      omega
    have hp2 := red_5path_with_L_edge hQ5 (hDQY.mono Subset.rfl hLY) hL_Q4 (hU_Q4 w hwU) hwQ
      hbL hcL hdL hRcd hwb ⟨fun h => (hwL h).elim, fun _ => hL4⟩
      (fun _ => ⟨fun h => hwL (h ▸ hcL), fun h => hwL (h ▸ hdL)⟩)
    exact hclose12 w hwP hwH hwQ hwb hp1 hp2
  · -- Sub-subcase (ii): `U = ∅` (or `U.Nonempty` already handled if we check `U.Nonempty` first!).
    by_cases hUne : U.Nonempty
    · obtain ⟨w, hwU⟩ := hUne
      have hwP : w ∉ P := fun h => Finset.disjoint_left.mp hDPY h (hUY hwU)
      have hwH : w ∉ H := fun h => Finset.disjoint_right.mp hDHU hwU h
      have hwQ : w ∉ Q := fun h => Finset.disjoint_left.mp hDQY h (hUY hwU)
      have hwL : w ∉ L := fun h => Finset.disjoint_right.mp hDLU hwU h
      have hwb : w ≠ b := fun h => hwL (h ▸ hbL)
      obtain ⟨p3, hp3⟩ := card_pos.mp (by have := hU_rdeg w hwU; omega : 0 < (P.filter fun p => R.Adj p w).card)
      have hp1 := h6path w p3 hwP hwH (mem_filter.mp hp3).1 (mem_filter.mp hp3).2
      have hL4 : 4 ≤ L.card := by have : 1 ≤ U.card := card_pos.mpr ⟨w, hwU⟩; omega
      have hp2 := red_5path_with_L_edge hQ5 (hDQY.mono Subset.rfl hLY) hL_Q4 (hU_Q4 w hwU) hwQ
        hbL hcL hdL hRcd hwb ⟨fun h => (hwL h).elim, fun _ => hL4⟩
        (fun _ => ⟨fun h => hwL (h ▸ hcL), fun h => hwL (h ▸ hdL)⟩)
      exact hclose12 w hwP hwH hwQ hwb hp1 hp2
    · have hU0 : U.card = 0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hUne)
      have hLV6 : (L ∪ Vset).card = 6 := by rw [card_union_of_disjoint hDLV]; omega
      have hL5 : 5 ≤ L.card := by omega
      let M := L.filter fun y => ∃ p ∈ P, R.Adj p y
      -- Prove `3 ≤ M.card` via `bipPath_of_four_regular_one_deg3` in BLUE on `P × (L ∪ Vset)`!
      have hM3 : 3 ≤ M.card := by
        by_contra hlt; push Not at hlt
        obtain ⟨p0, hp0P, hp0_all⟩ : ∃ p0 ∈ P, ∀ y ∈ L, ∀ p ∈ P, R.Adj p y → p = p0 := by
          by_cases hMne : M.Nonempty
          · obtain ⟨y0, hy0⟩ := hMne
            obtain ⟨hy0L, p0, hp0P, hRp0⟩ := mem_filter.mp hy0
            exact ⟨p0, hp0P, fun y hyL p hpP hR => hL_oneP y hyL y0 hy0L p hpP p0 hp0P hR hRp0⟩
          · obtain ⟨p0, hp0P⟩ := card_pos.mp (by omega : 0 < P.card)
            exact ⟨p0, hp0P, fun y hyL p hpP hR => (hMne ⟨y, mem_filter.mpr ⟨hyL, p, hpP, hR⟩⟩).elim⟩
        have hreg : ∀ p ∈ P, p ≠ p0 → 5 ≤ ((L ∪ Vset).filter fun y => B.Adj p y).card := by
          intro p hpP hne
          have hsub : L ⊆ (L ∪ Vset).filter fun y => B.Adj p y := fun y hyL =>
            mem_filter.mpr ⟨mem_union_left _ hyL, (hRB_P p hpP y (hLY hyL)).resolve_left fun hR => hne (hp0_all y hyL p hpP hR)⟩
          exact hL5.trans (card_le_card hsub)
        have hp0_deg : 3 ≤ ((L ∪ Vset).filter fun y => B.Adj p0 y).card := by
          have hsub : L \ M ⊆ (L ∪ Vset).filter fun y => B.Adj p0 y := fun y hy => by
            obtain ⟨hyL, hyM⟩ := mem_sdiff.mp hy
            refine mem_filter.mpr ⟨mem_union_left _ hyL, (hRB_P p0 hp0P y (hLY hyL)).resolve_left fun hR => ?_⟩
            exact hyM (mem_filter.mpr ⟨hyL, p0, hp0P, hR⟩)
          have hLM : (L \ M).card = L.card - M.card := card_sdiff_of_subset (filter_subset _ L)
          have hle := card_le_card hsub; omega
        have hdegLV : ∀ y ∈ L ∪ Vset, 4 ≤ (P.filter fun p => B.Adj p y).card := by
          intro y hy
          have hr1 : (P.filter fun p => R.Adj p y).card ≤ 1 := by
            rcases mem_union.mp hy with h | h
            · exact hL_rdeg1 y h
            · exact hV_rdeg1 y h
          have hyY : y ∈ Y := by rcases mem_union.mp hy with h | h <;> [exact hLY h; exact hVY h]
          have htot := Finset.card_filter_add_card_filter_not (s := P) (p := fun p => R.Adj p y)
          have hsub : P.filter (fun p => ¬ R.Adj p y) ⊆ P.filter (fun p => B.Adj p y) := fun p hp =>
            mem_filter.mpr ⟨(mem_filter.mp hp).1, (hRB_P p (mem_filter.mp hp).1 y hyY).resolve_left (mem_filter.mp hp).2⟩
          have := card_le_card hsub; omega
        have hbp := bipPath_of_four_regular_one_deg3 hP5 hLV6 hp0P hreg hp0_deg hdegLV
          (mem_union_left _ hb1L) (mem_union_left _ hb2L) hb12
        have hpath := hasPathIn_of_bipPath (hDPY.mono Subset.rfl (union_subset hLY hVY)) hbp
        have hcBnot : cB ∉ P ∪ (L ∪ Vset) := by
          simp only [mem_union, not_or]
          exact ⟨fun h => Finset.disjoint_left.mp hDPY h (hHY hcBH),
            Finset.disjoint_left.mp hDHL hcBH, Finset.disjoint_left.mp hDHV hcBH⟩
        exact hnoB (cycle12_of_path10_wedge hcBnot hb12 hpath hBc1 hBc2)
      -- Pick `t ∈ M` with `t ≠ b`, and avoiding `{c, d}` when `b ∈ {c, d}`!
      have ht_ex : ∃ t ∈ M, t ≠ b ∧ (b = c ∨ b = d → t ≠ c ∧ t ≠ d) := by
        by_cases hbc : b = c ∨ b = d
        · have hpos : 0 < (M \ {c, d}).card := by
            have h1 := card_le_card (inter_subset_left (s₁ := {c, d}) (s₂ := M))
            have h2 : ({c, d} : Finset V).card ≤ 2 := card_le_two
            rw [card_sdiff]; omega
          obtain ⟨t, ht⟩ := card_pos.mp hpos
          have htM := (mem_sdiff.mp ht).1
          have htN := (mem_sdiff.mp ht).2; simp only [mem_insert, mem_singleton, not_or] at htN
          exact ⟨t, htM, by rcases hbc with rfl | rfl <;> [exact htN.1; exact htN.2], fun _ => htN⟩
        · have hpos : 0 < (M.erase b).card := by
            by_cases h : b ∈ M <;> [rw [card_erase_of_mem h]; rw [erase_eq_of_notMem h]] <;> omega
          obtain ⟨t, ht⟩ := card_pos.mp hpos
          exact ⟨t, erase_subset _ _ ht, (mem_erase.mp ht).1, fun h => (hbc h).elim⟩
      obtain ⟨t, htM, htb, ht_not_cd⟩ := ht_ex
      obtain ⟨htL, p3, hp3P, hRp3t⟩ := mem_filter.mp htM
      have htP : t ∉ P := fun h => Finset.disjoint_left.mp hDPY h (hLY htL)
      have htH : t ∉ H := fun h => Finset.disjoint_right.mp hDHL htL h
      have htQ : t ∉ Q := fun h => Finset.disjoint_left.mp hDQY h (hLY htL)
      have hp1 := h6path t p3 htP htH hp3P hRp3t
      have hp2 := red_5path_with_L_edge hQ5 (hDQY.mono Subset.rfl hLY) hL_Q4 (hL_Q4 t htL) htQ
        hbL hcL hdL hRcd htb ⟨fun _ => hL5, fun h => (h htL).elim⟩ ht_not_cd
      exact hclose12 t htP htH htQ htb hp1 hp2

/-- Helper for §4.2.3: inside `H`, if `H ⊆ Pool` (`|Pool| ≥ 7`) where every `p ∈ P` (`|P| = 5`)
    misses `≤ 1` vertex of `Pool` in `R` and every `y ∈ Pool` has `≥ 2` `R`-neighbours in `P`,
    then `edgeCountIn R H ≤ 1`! -/
private lemma r10_H_internal_le1 [Fintype V] [DecidableEq V] {R : SimpleGraph V} [DecidableRel R.Adj]
    {P Y H Pool : Finset V} (hP5 : P.card = 5) (hDPY : Disjoint P Y)
    (hHY : H ⊆ Y) (hHsubP : H ⊆ Pool) (hPsubY : Pool ⊆ Y) (hP7 : 7 ≤ Pool.card)
    (hP_m1 : ∀ p ∈ P, (Pool.filter fun y => ¬ R.Adj p y).card ≤ 1)
    (hP_r2 : ∀ y ∈ Pool, 2 ≤ (P.filter fun p => R.Adj p y).card)
    (hnoR : ¬ cycleGraph 12 ⊑ R) :
    edgeCountIn R H ≤ 1 := by
  classical
  have hno_inc : ∀ a b c : V, a ∈ H → b ∈ H → c ∈ H → b ≠ c → R.Adj a b → ¬ R.Adj a c := by
    intro a b c ha hb hc hbc hRab hRac
    have hba : b ≠ a := hRab.ne.symm; have hca : c ≠ a := hRac.ne.symm
    have hrem : 4 ≤ (((Pool.erase a).erase b).erase c).card := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hbc.symm, mem_erase.mpr ⟨hca, hHsubP hc⟩⟩),
          card_erase_of_mem (mem_erase.mpr ⟨hba, hHsubP hb⟩), card_erase_of_mem (hHsubP ha)]; omega
    obtain ⟨T4, hT4sub, hT4c⟩ := exists_subset_card_eq hrem
    let S6 := insert b (insert c T4)
    have hcNot : c ∉ T4 := fun h => (mem_erase.mp (hT4sub h)).1 rfl
    have hbNot : b ∉ insert c T4 := fun h => by
      rcases mem_insert.mp h with rfl | h'
      · exact hbc rfl
      · exact (mem_erase.mp (erase_subset _ _ (hT4sub h'))).1 rfl
    have hS6sub : S6 ⊆ Pool.erase a := insert_subset (mem_erase.mpr ⟨hba, hHsubP hb⟩)
      (insert_subset (mem_erase.mpr ⟨hca, hHsubP hc⟩) (hT4sub.trans ((erase_subset _ _).trans (erase_subset _ _))))
    have hS6c : S6.card = 6 := by rw [card_insert_of_notMem hbNot, card_insert_of_notMem hcNot, hT4c]
    have hdegP : ∀ p ∈ P, 5 ≤ (S6.filter fun y => R.Adj p y).card := fun p hp => by
      have htot := Finset.card_filter_add_card_filter_not (s := S6) (p := fun y => R.Adj p y)
      have hle := (card_le_card (filter_subset_filter _ (hS6sub.trans (erase_subset _ _)))).trans (hP_m1 p hp); omega
    have hbp := bipPath_of_deg_ge_m_and_2 (by decide) hP5 hS6c hdegP
      (fun y hy => hP_r2 y (erase_subset _ _ (hS6sub hy)))
      (mem_insert_self _ _) (mem_insert_of_mem (mem_insert_self _ _)) hbc
    have haNot : a ∉ P ∪ S6 := by
      simp only [mem_union, not_or]
      exact ⟨fun h => Finset.disjoint_left.mp hDPY h (hHY ha), fun h => (mem_erase.mp (hS6sub h)).1 rfl⟩
    exact hnoR (cycle12_of_path10_wedge haNot hbc (hasPathIn_of_bipPath (hDPY.mono Subset.rfl ((hS6sub.trans (erase_subset _ _)).trans hPsubY)) hbp) hRab hRac)
  have hno_disj : ∀ a1 b1 a2 b2 : V, a1 ∈ H → b1 ∈ H → a2 ∈ H → b2 ∈ H →
      a1 ≠ a2 → a1 ≠ b2 → b1 ≠ a2 → b1 ≠ b2 → R.Adj a1 b1 → ¬ R.Adj a2 b2 := by
    intro a1 b1 a2 b2 ha1 hb1 ha2 hb2 h13 h14 h23 h24 hR1 hR2
    have h12 : a1 ≠ b1 := hR1.ne; have h34 : a2 ≠ b2 := hR2.ne
    let Q4 : Finset V := {a1, b1, a2, b2}
    have hQ4sub : Q4 ⊆ Pool := by
      intro z hz; simp only [Q4, mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl <;> exact hHsubP ‹_›
    have hQ4c : Q4.card = 4 := by
      dsimp only [Q4]; rw [card_insert_of_notMem (by simp [h12, h13, h14]),
        card_insert_of_notMem (by simp [h23, h24]), card_insert_of_notMem (by simp [h34]), card_singleton]
    have hrem : 3 ≤ (Pool \ Q4).card := by rw [card_sdiff_of_subset hQ4sub, hQ4c]; omega
    obtain ⟨T3, hT3sub, hT3c⟩ := exists_subset_card_eq hrem
    let S7 := Q4 ∪ T3
    have hDQ4T3 : Disjoint Q4 T3 := Finset.disjoint_of_subset_right hT3sub disjoint_sdiff
    have hS7sub : S7 ⊆ Pool := union_subset hQ4sub (hT3sub.trans sdiff_subset)
    have hS7c : S7.card = 7 := by rw [card_union_of_disjoint hDQ4T3, hQ4c, hT3c]
    have hdegP : ∀ p ∈ P, 6 ≤ (S7.filter fun y => R.Adj p y).card := fun p hp => by
      have htot := Finset.card_filter_add_card_filter_not (s := S7) (p := fun y => R.Adj p y)
      have hle := (card_le_card (filter_subset_filter _ hS7sub)).trans (hP_m1 p hp); omega
    exact hnoR (no_two_disj_links_in_7pool hP5 hS7c (hDPY.mono Subset.rfl (hS7sub.trans hPsubY))
      hdegP (fun y hy => hP_r2 y (hS7sub hy))
      (mem_union_left _ (by simp [Q4])) (mem_union_left _ (by simp [Q4]))
      (mem_union_left _ (by simp [Q4])) (mem_union_left _ (by simp [Q4]))
      h12 h34 h13 h14 h23 h24 hR1 hR2)
  have hord2 : orderedEdgesIn R H ≤ 2 := by
    by_cases hex : ((H ×ˢ H).filter fun p => R.Adj p.1 p.2).Nonempty
    · obtain ⟨⟨a1, b1⟩, h1⟩ := hex
      obtain ⟨h1m, hR1⟩ := mem_filter.mp h1; obtain ⟨ha1, hb1⟩ := mem_product.mp h1m
      have hsub : ((H ×ˢ H).filter fun p => R.Adj p.1 p.2) ⊆ {(a1, b1), (b1, a1)} := by
        intro ⟨a2, b2⟩ h2
        obtain ⟨h2m, hR2⟩ := mem_filter.mp h2; obtain ⟨ha2, hb2⟩ := mem_product.mp h2m
        simp only [mem_insert, mem_singleton, Prod.mk.injEq]
        by_cases h13 : a1 = a2
        · subst h13
          by_cases h24 : b1 = b2
          · exact Or.inl ⟨rfl, h24.symm⟩
          · exact (hno_inc a1 b1 b2 ha1 hb1 hb2 h24 hR1 hR2).elim
        · by_cases h14 : a1 = b2
          · subst h14
            by_cases h23 : b1 = a2
            · exact Or.inr ⟨h23.symm, rfl⟩
            · exact (hno_inc a1 b1 a2 ha1 hb1 ha2 h23 hR1 hR2.symm).elim
          · by_cases h23 : b1 = a2
            · subst h23; exact (hno_inc b1 a1 b2 hb1 ha1 hb2 h14 hR1.symm hR2).elim
            · by_cases h24 : b1 = b2
              · subst h24; exact (hno_inc b1 a1 a2 hb1 ha1 ha2 h13 hR1.symm hR2.symm).elim
              · exact (hno_disj a1 b1 a2 b2 ha1 hb1 ha2 hb2 h13 h14 h23 h24 hR1 hR2).elim
      exact (card_le_card hsub).trans card_le_two
    · rw [not_nonempty_iff_eq_empty] at hex; unfold orderedEdgesIn; rw [hex]; simp
  have := two_mul_edgeCountIn R H; omega

/-- Helper for §4.2.3: all `R`-edges between `H` and `L` form a star centred in `H`! -/
private lemma r10_HL_star [Fintype V] [DecidableEq V] {R B : SimpleGraph V}
    [DecidableRel R.Adj] [DecidableRel B.Adj]
    (hRB_disj : ∀ u v, R.Adj u v → ¬ B.Adj u v)
    {P Q Y H L : Finset V} (hP5 : P.card = 5) (hH6 : 6 ≤ H.card)
    (hDPQ : Disjoint P Q) (hDPY : Disjoint P Y) (hDQY : Disjoint Q Y)
    (hHY : H ⊆ Y) (hLY : L ⊆ Y) (hDHL : Disjoint H L)
    (hH_rdeg : ∀ y ∈ H, 2 ≤ (P.filter fun p => R.Adj p y).card)
    (hP_compl : ∀ y ∈ H, (P.filter fun p => R.Adj p y).card + (P.filter fun p => B.Adj p y).card = 5)
    (hP_missH : ∀ p ∈ P, (H.filter fun y => ¬ R.Adj p y).card ≤ 1)
    (hP_blueH : ∀ p ∈ P, (H.filter fun y => B.Adj p y).card ≤ 1)
    (hL_shareQ : ∀ b1 ∈ L, ∀ b2 ∈ L, ∃ q ∈ Q, R.Adj q b1 ∧ R.Adj q b2)
    (hExt_red_H : ∀ b ∈ L, (H.filter fun y => R.Adj b y).card ≤ 1)
    (hnoR : ¬ cycleGraph 12 ⊑ R) :
    ∃ cR ∈ H, ∀ a ∈ H, ∀ b ∈ L, R.Adj a b → a = cR := by
  classical
  have hno_disj : ∀ a1 ∈ H, ∀ a2 ∈ H, a1 ≠ a2 → ∀ b1 ∈ L, ∀ b2 ∈ L, b1 ≠ b2 → R.Adj a1 b1 → ¬ R.Adj a2 b2 := by
    intro a1 ha1 a2 ha2 ha12 b1 hb1 b2 hb2 hb12 hR1 hR2
    have hlow1 : (H.filter fun y => (P.filter fun p => R.Adj p y).card = 2).card ≤ 1 := by
      by_contra h2; push Not at h2
      have hlb : 3 * (H.filter fun y => (P.filter fun p => R.Adj p y).card = 2).card ≤
          ∑ y ∈ H, (P.filter fun p => B.Adj p y).card := by
        calc 3 * (H.filter fun y => (P.filter fun p => R.Adj p y).card = 2).card
            = ∑ _y ∈ H.filter (fun y => (P.filter fun p => R.Adj p y).card = 2), 3 := by simp [Nat.mul_comm]
          _ ≤ ∑ y ∈ H.filter (fun y => (P.filter fun p => R.Adj p y).card = 2), (P.filter fun p => B.Adj p y).card :=
              sum_le_sum fun y hy => by
                have := (mem_filter.mp hy).2; have := hP_compl y (mem_filter.mp hy).1; omega
          _ ≤ ∑ y ∈ H, (P.filter fun p => B.Adj p y).card := sum_le_sum_of_subset (filter_subset _ _)
      have hswap : ∑ y ∈ H, (P.filter fun p => B.Adj p y).card = ∑ p ∈ P, (H.filter fun y => B.Adj p y).card := by
        simp only [card_filter]; rw [sum_comm]
      have hub : ∑ p ∈ P, (H.filter fun y => B.Adj p y).card ≤ 5 := by
        calc ∑ p ∈ P, (H.filter fun y => B.Adj p y).card
            ≤ ∑ _p ∈ P, 1 := sum_le_sum fun p hp => hP_blueH p hp
          _ = 5 := by simp [hP5]
      omega
    obtain ⟨p0, hp0P, hP4_deg⟩ : ∃ p0 ∈ P, ∀ y ∈ H, 2 ≤ ((P.erase p0).filter fun p => R.Adj p y).card := by
      by_cases hex : (H.filter fun y => (P.filter fun p => R.Adj p y).card = 2).Nonempty
      · obtain ⟨y0, hy0⟩ := hex
        have hy0H := (mem_filter.mp hy0).1; have hr0 := (mem_filter.mp hy0).2
        have hB0 := hP_compl y0 hy0H
        obtain ⟨p0, hp0⟩ := card_pos.mp (by omega : 0 < (P.filter fun p => B.Adj p y0).card)
        have hp0P := (mem_filter.mp hp0).1; have hBp0 := (mem_filter.mp hp0).2
        refine ⟨p0, hp0P, fun y hy => ?_⟩
        by_cases hyy0 : y = y0
        · subst hyy0
          have hnot : p0 ∉ P.filter fun p => R.Adj p y := fun h => hRB_disj p0 y (mem_filter.mp h).2 hBp0
          have heq : (P.erase p0).filter (fun p => R.Adj p y) = (P.filter fun p => R.Adj p y).erase p0 := by
            ext p; simp only [mem_filter, mem_erase]; tauto
          rw [heq, erase_eq_of_notMem hnot]; omega
        · have hge3 : 3 ≤ (P.filter fun p => R.Adj p y).card := by
            have h2 := hH_rdeg y hy
            by_contra hlt; exact hyy0 (card_le_one.mp hlow1 y (mem_filter.mpr ⟨hy, by omega⟩) y0 hy0)
          have heq : (P.erase p0).filter (fun p => R.Adj p y) = (P.filter fun p => R.Adj p y).erase p0 := by
            ext p; simp only [mem_filter, mem_erase]; tauto
          rw [heq]; by_cases h : p0 ∈ P.filter fun p => R.Adj p y <;> [rw [card_erase_of_mem h]; rw [erase_eq_of_notMem h]] <;> omega
      · obtain ⟨p0, hp0P⟩ := card_pos.mp (by omega : 0 < P.card)
        refine ⟨p0, hp0P, fun y hy => ?_⟩
        have hge3 : 3 ≤ (P.filter fun p => R.Adj p y).card := by
          have h2 := hH_rdeg y hy
          by_contra hlt; exact hex ⟨y, mem_filter.mpr ⟨hy, by omega⟩⟩
        have heq : (P.erase p0).filter (fun p => R.Adj p y) = (P.filter fun p => R.Adj p y).erase p0 := by
          ext p; simp only [mem_filter, mem_erase]; tauto
        rw [heq]; by_cases h : p0 ∈ P.filter fun p => R.Adj p y <;> [rw [card_erase_of_mem h]; rw [erase_eq_of_notMem h]] <;> omega
    let P4 := P.erase p0
    have hP4c : P4.card = 4 := by rw [card_erase_of_mem hp0P, hP5]
    have hrem : 3 ≤ ((H.erase a1).erase a2).card := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨ha12.symm, ha2⟩), card_erase_of_mem ha1]; omega
    obtain ⟨T3, hT3sub, hT3c⟩ := exists_subset_card_eq hrem
    let H5 := insert a1 (insert a2 T3)
    have ha2Not : a2 ∉ T3 := fun h => (mem_erase.mp (hT3sub h)).1 rfl
    have ha1Not : a1 ∉ insert a2 T3 := fun h => by
      rcases mem_insert.mp h with rfl | h'
      · exact ha12 rfl
      · exact (mem_erase.mp (erase_subset _ _ (hT3sub h'))).1 rfl
    have hH5sub : H5 ⊆ H := insert_subset ha1 (insert_subset ha2 (hT3sub.trans ((erase_subset _ _).trans (erase_subset _ _))))
    have hH5c : H5.card = 5 := by rw [card_insert_of_notMem ha1Not, card_insert_of_notMem ha2Not, hT3c]
    have hdegP4 : ∀ p ∈ P4, 4 ≤ (H5.filter fun y => R.Adj p y).card := fun p hp => by
      have htot := Finset.card_filter_add_card_filter_not (s := H5) (p := fun y => R.Adj p y)
      have hle := (card_le_card (filter_subset_filter _ hH5sub)).trans (hP_missH p (erase_subset _ _ hp)); omega
    have hbp := bipPath_of_deg_ge_m_and_2 (by decide) hP4c hH5c hdegP4 (fun y hy => hP4_deg y (hH5sub hy))
      (mem_insert_self _ _) (mem_insert_of_mem (mem_insert_self _ _)) ha12
    have hpath8 := hasPathIn_of_bipPath (hDPY.mono (erase_subset _ _) (hH5sub.trans hHY)) hbp
    obtain ⟨q, hqQ, hRq1, hRq2⟩ := hL_shareQ b1 hb1 b2 hb2
    have hpath2 : HasPathIn R {b1, q, b2} 2 b1 b2 := by
      let f : Fin 3 → V := fun i => match i.val with | 0 => b1 | 1 => q | _ => b2
      refine ⟨f, ?_, fun i => by fin_cases i <;> simp [f], rfl, rfl, fun i => by fin_cases i <;> [exact hRq1.symm; exact hRq2]⟩
      intro i j hij; fin_cases i <;> fin_cases j <;> simp only [f] at hij
      all_goals first
        | rfl | exact (hb12 hij).elim | exact (hb12 hij.symm).elim
        | exact (Finset.disjoint_left.mp hDQY hqQ (hij ▸ hLY hb1)).elim
        | exact (Finset.disjoint_left.mp hDQY hqQ (hij.symm ▸ hLY hb1)).elim
        | exact (Finset.disjoint_left.mp hDQY hqQ (hij ▸ hLY hb2)).elim
    have hD12 : Disjoint (P4 ∪ H5) {b1, q, b2} := by
      rw [Finset.disjoint_left]; intro z hz1 hz2
      simp only [mem_insert, mem_singleton] at hz2
      rcases mem_union.mp hz1 with hP4z | hH5z
      · rcases hz2 with rfl | rfl | rfl
        · exact Finset.disjoint_left.mp hDPY (erase_subset _ _ hP4z) (hLY hb1)
        · exact Finset.disjoint_left.mp hDPQ (erase_subset _ _ hP4z) hqQ
        · exact Finset.disjoint_left.mp hDPY (erase_subset _ _ hP4z) (hLY hb2)
      · rcases hz2 with rfl | rfl | rfl
        · exact Finset.disjoint_left.mp hDHL (hH5sub hH5z) hb1
        · exact Finset.disjoint_left.mp hDQY hqQ (hHY (hH5sub hH5z))
        · exact Finset.disjoint_left.mp hDHL (hH5sub hH5z) hb2
    exact hnoR (cycle12_of_two_disj_links hD12 (by decide) (by decide) rfl ha12
      (mem_union_right _ (mem_insert_self _ _)) (mem_union_right _ (mem_insert_of_mem (mem_insert_self _ _)))
      hpath8 hpath2 hR1 hR2)
  by_cases hex : ∃ a ∈ H, ∃ b ∈ L, R.Adj a b
  · obtain ⟨a0, ha0, b0, hb0, hR0⟩ := hex
    refine ⟨a0, ha0, fun a ha b hb hR => ?_⟩
    by_contra hne
    by_cases hbb0 : b = b0
    · subst hbb0
      exact hne (card_le_one.mp (hExt_red_H b hb) a (mem_filter.mpr ⟨ha, hR.symm⟩) a0 (mem_filter.mpr ⟨ha0, hR0.symm⟩))
    · exact hno_disj a0 ha0 a ha (Ne.symm hne) b0 hb0 b hb (Ne.symm hbb0) hR0 hR
  · obtain ⟨cR, hcR⟩ := card_pos.mp (by omega : 0 < H.card)
    exact ⟨cR, hcR, fun a ha b hb hR => (hex ⟨a, ha, b, hb, hR⟩).elim⟩

/-- **§4.2.3 Internal Nongreen Edge Count (`host_R10_internal_count`):**
    Given five red-majority rows `P` and five blue-majority rows `Q`, both satisfying the
    distinct-representative 10-path property on `Y` (`|Y| = 13`, `edgeCountIn G Y ≤ 54`),
    one of `R`, `B`, `G` contains a `C_{12}`! -/
private lemma host_R10_internal_count [Fintype V] [DecidableEq V]
    {R B G : SimpleGraph V} [DecidableRel R.Adj] [DecidableRel B.Adj] [DecidableRel G.Adj]
    (hcov : ∀ u v, u ≠ v → R.Adj u v ∨ B.Adj u v ∨ G.Adj u v)
    (hRB : Disjoint R B)
    {P Q Y : Finset V} (hP5 : P.card = 5) (hQ5 : Q.card = 5) (hY13 : Y.card = 13)
    (hDPQ : Disjoint P Q) (hDPY : Disjoint P Y) (hDQY : Disjoint Q Y)
    (hRB_P : ∀ p ∈ P, ∀ y ∈ Y, R.Adj p y ∨ B.Adj p y)
    (hRB_Q : ∀ q ∈ Q, ∀ y ∈ Y, R.Adj q y ∨ B.Adj q y)
    (hP_maj : ∀ p ∈ P, 7 ≤ (Y.filter fun y => R.Adj p y).card)
    (hQ_maj : ∀ q ∈ Q, 7 ≤ (Y.filter fun y => B.Adj q y).card)
    (hG54 : edgeCountIn G Y ≤ 54)
    (hP_ten : ∀ (u : V) (hu : u ∈ Y) (v : V) (hv : v ∈ Y), u ≠ v →
      (∃ p1 ∈ P, ∃ p2 ∈ P, p1 ≠ p2 ∧ R.Adj p1 u ∧ R.Adj p2 v) →
      HasBipPath (fun (p : P) (y : Y) => R.Adj p.1 y.1) 5 ⟨u, hu⟩ ⟨v, hv⟩)
    (hQ_ten : ∀ (u : V) (hu : u ∈ Y) (v : V) (hv : v ∈ Y), u ≠ v →
      (∃ q1 ∈ Q, ∃ q2 ∈ Q, q1 ≠ q2 ∧ B.Adj q1 u ∧ B.Adj q2 v) →
      HasBipPath (fun (q : Q) (y : Y) => B.Adj q.1 y.1) 5 ⟨u, hu⟩ ⟨v, hv⟩) :
    cycleGraph 12 ⊑ R ∨ cycleGraph 12 ⊑ B ∨ cycleGraph 12 ⊑ G := by
  classical
  by_contra hno
  have hnoR : ¬ cycleGraph 12 ⊑ R := fun h => hno (Or.inl h)
  have hnoB : ¬ cycleGraph 12 ⊑ B := fun h => hno (Or.inr (Or.inl h))
  have hnoG : ¬ cycleGraph 12 ⊑ G := fun h => hno (Or.inr (Or.inr h))
  have hRB_disj : ∀ u v, R.Adj u v → ¬ B.Adj u v := fun u v hR hB => by
    have hbot : (R ⊓ B) = ⊥ := disjoint_iff.mp hRB
    have : (R ⊓ B).Adj u v := ⟨hR, hB⟩; rw [hbot] at this; exact this
  -- Partition `Y = H ∪ L ∪ U ∪ Vset` by `rdeg` into `P` and `bdeg` into `Q`.
  let rdeg : V → ℕ := fun y => (P.filter fun p => R.Adj p y).card
  let bdeg : V → ℕ := fun y => (Q.filter fun q => B.Adj q y).card
  let H := Y.filter fun y => 2 ≤ rdeg y ∧ 2 ≤ bdeg y
  let L := Y.filter fun y => rdeg y ≤ 1 ∧ bdeg y ≤ 1
  let U := Y.filter fun y => 2 ≤ rdeg y ∧ bdeg y ≤ 1
  let Vset := Y.filter fun y => rdeg y ≤ 1 ∧ 2 ≤ bdeg y
  have hHY : H ⊆ Y := filter_subset _ _
  have hLY : L ⊆ Y := filter_subset _ _
  have hUY : U ⊆ Y := filter_subset _ _
  have hVY : Vset ⊆ Y := filter_subset _ _
  have hDHL : Disjoint H L := by rw [Finset.disjoint_left]; intro y h1 h2; simp only [H, L, mem_filter] at h1 h2; omega
  have hDHU : Disjoint H U := by rw [Finset.disjoint_left]; intro y h1 h2; simp only [H, U, mem_filter] at h1 h2; omega
  have hDHV : Disjoint H Vset := by rw [Finset.disjoint_left]; intro y h1 h2; simp only [H, Vset, mem_filter] at h1 h2; omega
  have hDLU : Disjoint L U := by rw [Finset.disjoint_left]; intro y h1 h2; simp only [L, U, mem_filter] at h1 h2; omega
  have hDLV : Disjoint L Vset := by rw [Finset.disjoint_left]; intro y h1 h2; simp only [L, Vset, mem_filter] at h1 h2; omega
  have hDUV : Disjoint U Vset := by rw [Finset.disjoint_left]; intro y h1 h2; simp only [U, Vset, mem_filter] at h1 h2; omega
  have hpartY : H ∪ L ∪ U ∪ Vset = Y := by
    ext y; simp only [H, L, U, Vset, mem_union, mem_filter]
    constructor
    · rintro (((h | h) | h) | h) <;> exact h.1
    · intro hy; by_cases hr : 2 ≤ rdeg y <;> by_cases hb : 2 ≤ bdeg y
      · exact Or.inl (Or.inl (Or.inl ⟨hy, hr, hb⟩))
      · exact Or.inl (Or.inr ⟨hy, hr, by omega⟩)
      · exact Or.inr ⟨hy, by omega, hb⟩
      · exact Or.inl (Or.inl (Or.inr ⟨hy, by omega, by omega⟩))
  have hsum13 : H.card + L.card + U.card + Vset.card = 13 := by
    have h1 := card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hDHV, hDLV⟩, hDUV⟩)
    have h2 := card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hDHU, hDLU⟩)
    have h3 := card_union_of_disjoint hDHL
    rw [hpartY, hY13] at h1; omega
  -- Opposite-colour degree helpers on `P × Y` and `Q × Y`:
  have hQ_red_compl : ∀ y ∈ Y, bdeg y + (Q.filter fun q => R.Adj q y).card = 5 := fun y hy => by
    have htot := Finset.card_filter_add_card_filter_not (s := Q) (p := fun q => B.Adj q y)
    have heq : Q.filter (fun q => ¬ B.Adj q y) = Q.filter (fun q => R.Adj q y) := by
      ext q; simp only [mem_filter]; constructor
      · rintro ⟨hq, hnB⟩; exact ⟨hq, (hRB_Q q hq y hy).resolve_right hnB⟩
      · rintro ⟨hq, hR⟩; exact ⟨hq, fun hB => hRB_disj q y hR hB⟩
    rw [heq, hQ5] at htot; exact htot
  have hP_blue_compl : ∀ y ∈ Y, rdeg y + (P.filter fun p => B.Adj p y).card = 5 := fun y hy => by
    have htot := Finset.card_filter_add_card_filter_not (s := P) (p := fun p => R.Adj p y)
    have heq : P.filter (fun p => ¬ R.Adj p y) = P.filter (fun p => B.Adj p y) := by
      ext p; simp only [mem_filter]; constructor
      · rintro ⟨hp, hnR⟩; exact ⟨hp, (hRB_P p hp y hy).resolve_left hnR⟩
      · rintro ⟨hp, hB⟩; exact ⟨hp, fun hR => hRB_disj p y hR hB⟩
    rw [heq, hP5] at htot; exact htot
  -- Row omission bounds: every `q ∈ Q` has `≤ 1` red neighbour in `H ∪ U`, and dually `p ∈ P` `≤ 1` blue in `H ∪ Vset`!
  have hQ_red_le1 : ∀ q ∈ Q, ((H ∪ U).filter fun y => R.Adj q y).card ≤ 1 := by
    intro q hq
    refine card_le_one.mpr fun y1 h1 y2 h2 => ?_
    obtain ⟨hy1HU, hRq1⟩ := mem_filter.mp h1; obtain ⟨hy2HU, hRq2⟩ := mem_filter.mp h2
    have hr1 : 2 ≤ (P.filter fun p => R.Adj p y1).card := by rcases mem_union.mp hy1HU with h | h <;> exact (mem_filter.mp h).2.1
    have hr2 : 2 ≤ (P.filter fun p => R.Adj p y2).card := by rcases mem_union.mp hy2HU with h | h <;> exact (mem_filter.mp h).2.1
    have hy1Y : y1 ∈ Y := union_subset hHY hUY hy1HU
    have hy2Y : y2 ∈ Y := union_subset hHY hUY hy2HU
    by_contra hne
    obtain ⟨p1, hp1⟩ := card_pos.mp (by omega : 0 < (P.filter fun p => R.Adj p y1).card)
    have h2pos : 0 < ((P.filter fun p => R.Adj p y2).erase p1).card := by
      by_cases h : p1 ∈ P.filter fun p => R.Adj p y2 <;> [rw [card_erase_of_mem h]; rw [erase_eq_of_notMem h]] <;> omega
    obtain ⟨p2, hp2⟩ := card_pos.mp h2pos
    have hbp := hP_ten y1 hy1Y y2 hy2Y hne ⟨p1, (mem_filter.mp hp1).1, p2,
      (mem_filter.mp (erase_subset _ _ hp2)).1, (mem_erase.mp hp2).1.symm,
      (mem_filter.mp hp1).2, (mem_filter.mp (erase_subset _ _ hp2)).2⟩
    have hqNot : q ∉ P ∪ Y := by
      simp only [mem_union, not_or]; exact ⟨Finset.disjoint_right.mp hDPQ hq, Finset.disjoint_left.mp hDQY hq⟩
    exact hnoR (cycle12_of_path10_wedge hqNot hne (hasPathIn_of_bipPath hDPY hbp) hRq1 hRq2)
  have hP_blue_le1 : ∀ p ∈ P, ((H ∪ Vset).filter fun y => B.Adj p y).card ≤ 1 := by
    intro p hp
    refine card_le_one.mpr fun y1 h1 y2 h2 => ?_
    obtain ⟨hy1HV, hBp1⟩ := mem_filter.mp h1; obtain ⟨hy2HV, hBp2⟩ := mem_filter.mp h2
    have hb1 : 2 ≤ (Q.filter fun q => B.Adj q y1).card := by rcases mem_union.mp hy1HV with h | h <;> exact (mem_filter.mp h).2.2
    have hb2 : 2 ≤ (Q.filter fun q => B.Adj q y2).card := by rcases mem_union.mp hy2HV with h | h <;> exact (mem_filter.mp h).2.2
    have hy1Y : y1 ∈ Y := union_subset hHY hVY hy1HV
    have hy2Y : y2 ∈ Y := union_subset hHY hVY hy2HV
    by_contra hne
    obtain ⟨q1, hq1⟩ := card_pos.mp (by omega : 0 < (Q.filter fun q => B.Adj q y1).card)
    have h2pos : 0 < ((Q.filter fun q => B.Adj q y2).erase q1).card := by
      by_cases h : q1 ∈ Q.filter fun q => B.Adj q y2 <;> [rw [card_erase_of_mem h]; rw [erase_eq_of_notMem h]] <;> omega
    obtain ⟨q2, hq2⟩ := card_pos.mp h2pos
    have hbp := hQ_ten y1 hy1Y y2 hy2Y hne ⟨q1, (mem_filter.mp hq1).1, q2,
      (mem_filter.mp (erase_subset _ _ hq2)).1, (mem_erase.mp hq2).1.symm,
      (mem_filter.mp hq1).2, (mem_filter.mp (erase_subset _ _ hq2)).2⟩
    have hpNot : p ∉ Q ∪ Y := by
      simp only [mem_union, not_or]; exact ⟨Finset.disjoint_left.mp hDPQ hp, Finset.disjoint_left.mp hDPY hp⟩
    exact hnoB (cycle12_of_path10_wedge hpNot hne (hasPathIn_of_bipPath hDQY hbp) hBp1 hBp2)
  -- `U.card ≤ 1` and `Vset.card ≤ 1` by double counting red/blue incidences!
  have hU1 : U.card ≤ 1 := by
    have hlb : 4 * U.card ≤ ∑ y ∈ U, (Q.filter fun q => R.Adj q y).card := by
      calc 4 * U.card = ∑ _y ∈ U, 4 := by simp [Nat.mul_comm]
        _ ≤ ∑ y ∈ U, (Q.filter fun q => R.Adj q y).card := sum_le_sum fun y hy => by
            have := (mem_filter.mp hy).2.2; have := hQ_red_compl y (hUY hy); omega
    have hswap : ∑ y ∈ U, (Q.filter fun q => R.Adj q y).card = ∑ q ∈ Q, (U.filter fun y => R.Adj q y).card := by
      simp only [card_filter]; rw [sum_comm]
    have hub : ∑ q ∈ Q, (U.filter fun y => R.Adj q y).card ≤ 5 := by
      calc ∑ q ∈ Q, (U.filter fun y => R.Adj q y).card
          ≤ ∑ q ∈ Q, ((H ∪ U).filter fun y => R.Adj q y).card := sum_le_sum fun q _ => card_le_card (filter_subset_filter _ subset_union_right)
        _ ≤ ∑ _q ∈ Q, 1 := sum_le_sum fun q hq => hQ_red_le1 q hq
        _ = 5 := by simp [hQ5]
    omega
  have hV1 : Vset.card ≤ 1 := by
    have hlb : 4 * Vset.card ≤ ∑ y ∈ Vset, (P.filter fun p => B.Adj p y).card := by
      calc 4 * Vset.card = ∑ _y ∈ Vset, 4 := by simp [Nat.mul_comm]
        _ ≤ ∑ y ∈ Vset, (P.filter fun p => B.Adj p y).card := sum_le_sum fun y hy => by
            have := (mem_filter.mp hy).2.1; have := hP_blue_compl y (hVY hy); omega
    have hswap : ∑ y ∈ Vset, (P.filter fun p => B.Adj p y).card = ∑ p ∈ P, (Vset.filter fun y => B.Adj p y).card := by
      simp only [card_filter]; rw [sum_comm]
    have hub : ∑ p ∈ P, (Vset.filter fun y => B.Adj p y).card ≤ 5 := by
      calc ∑ p ∈ P, (Vset.filter fun y => B.Adj p y).card
          ≤ ∑ p ∈ P, ((H ∪ Vset).filter fun y => B.Adj p y).card := sum_le_sum fun p _ => card_le_card (filter_subset_filter _ subset_union_right)
        _ ≤ ∑ _p ∈ P, 1 := sum_le_sum fun p hp => hP_blue_le1 p hp
        _ = 5 := by simp [hP5]
    omega
  -- Shared-neighbour properties on `L ∪ U` (red in `Q`) and `L ∪ Vset` (blue in `P`):
  have hLU_shareQ : ∀ y1 ∈ L ∪ U, ∀ y2 ∈ L ∪ U, ∃ q ∈ Q, R.Adj q y1 ∧ R.Adj q y2 := by
    intro y1 h1 y2 h2
    have hb1 : bdeg y1 ≤ 1 := by rcases mem_union.mp h1 with h | h <;> exact (mem_filter.mp h).2.2
    have hb2 : bdeg y2 ≤ 1 := by rcases mem_union.mp h2 with h | h <;> exact (mem_filter.mp h).2.2
    have hr1 : 4 ≤ (Q.filter fun q => R.Adj q y1).card := by have := hQ_red_compl y1 (union_subset hLY hUY h1); omega
    have hr2 : 4 ≤ (Q.filter fun q => R.Adj q y2).card := by have := hQ_red_compl y2 (union_subset hLY hUY h2); omega
    have hci := card_union_add_card_inter (Q.filter fun q => R.Adj q y1) (Q.filter fun q => R.Adj q y2)
    have hun : (Q.filter (fun q => R.Adj q y1) ∪ Q.filter (fun q => R.Adj q y2)).card ≤ 5 :=
      (card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))).trans (le_of_eq hQ5)
    obtain ⟨q, hq⟩ := card_pos.mp (by omega : 0 < (Q.filter (fun q => R.Adj q y1) ∩ Q.filter (fun q => R.Adj q y2)).card)
    obtain ⟨hq1, hq2⟩ := mem_inter.mp hq
    exact ⟨q, (mem_filter.mp hq1).1, (mem_filter.mp hq1).2, (mem_filter.mp hq2).2⟩
  have hLV_shareP : ∀ y1 ∈ L ∪ Vset, ∀ y2 ∈ L ∪ Vset, ∃ p ∈ P, B.Adj p y1 ∧ B.Adj p y2 := by
    intro y1 h1 y2 h2
    have hr1 : rdeg y1 ≤ 1 := by rcases mem_union.mp h1 with h | h <;> exact (mem_filter.mp h).2.1
    have hr2 : rdeg y2 ≤ 1 := by rcases mem_union.mp h2 with h | h <;> exact (mem_filter.mp h).2.1
    have hb1 : 4 ≤ (P.filter fun p => B.Adj p y1).card := by have := hP_blue_compl y1 (union_subset hLY hVY h1); omega
    have hb2 : 4 ≤ (P.filter fun p => B.Adj p y2).card := by have := hP_blue_compl y2 (union_subset hLY hVY h2); omega
    have hci := card_union_add_card_inter (P.filter fun p => B.Adj p y1) (P.filter fun p => B.Adj p y2)
    have hun : (P.filter (fun p => B.Adj p y1) ∪ P.filter (fun p => B.Adj p y2)).card ≤ 5 :=
      (card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))).trans (le_of_eq hP5)
    obtain ⟨p, hp⟩ := card_pos.mp (by omega : 0 < (P.filter (fun p => B.Adj p y1) ∩ P.filter (fun p => B.Adj p y2)).card)
    obtain ⟨hp1, hp2⟩ := mem_inter.mp hp
    exact ⟨p, (mem_filter.mp hp1).1, (mem_filter.mp hp1).2, (mem_filter.mp hp2).2⟩
  have hLU_no_diffP : ∀ y1 ∈ L ∪ U, ∀ y2 ∈ L ∪ U, y1 ≠ y2 → ∀ p1 ∈ P, ∀ p2 ∈ P, p1 ≠ p2 →
      R.Adj p1 y1 → ¬ R.Adj p2 y2 := by
    intro y1 h1 y2 h2 hne p1 hp1 p2 hp2 hp12 hR1 hR2
    obtain ⟨q, hqQ, hRq1, hRq2⟩ := hLU_shareQ y1 h1 y2 h2
    have hbp := hP_ten y1 (union_subset hLY hUY h1) y2 (union_subset hLY hUY h2) hne ⟨p1, hp1, p2, hp2, hp12, hR1, hR2⟩
    have hqNot : q ∉ P ∪ Y := by
      simp only [mem_union, not_or]; exact ⟨Finset.disjoint_right.mp hDPQ hqQ, Finset.disjoint_left.mp hDQY hqQ⟩
    exact hnoR (cycle12_of_path10_wedge hqNot hne (hasPathIn_of_bipPath hDPY hbp) hRq1 hRq2)
  have hLV_no_diffQ : ∀ y1 ∈ L ∪ Vset, ∀ y2 ∈ L ∪ Vset, y1 ≠ y2 → ∀ q1 ∈ Q, ∀ q2 ∈ Q, q1 ≠ q2 →
      B.Adj q1 y1 → ¬ B.Adj q2 y2 := by
    intro y1 h1 y2 h2 hne q1 hq1 q2 hq2 hq12 hB1 hB2
    obtain ⟨p, hpP, hBp1, hBp2⟩ := hLV_shareP y1 h1 y2 h2
    have hbp := hQ_ten y1 (union_subset hLY hVY h1) y2 (union_subset hLY hVY h2) hne ⟨q1, hq1, q2, hq2, hq12, hB1, hB2⟩
    have hpNot : p ∉ Q ∪ Y := by
      simp only [mem_union, not_or]; exact ⟨Finset.disjoint_left.mp hDPQ hpP, Finset.disjoint_left.mp hDPY hpP⟩
    exact hnoB (cycle12_of_path10_wedge hpNot hne (hasPathIn_of_bipPath hDQY hbp) hBp1 hBp2)
  have hL_oneP : ∀ y1 ∈ L, ∀ y2 ∈ L, ∀ p1 ∈ P, ∀ p2 ∈ P, R.Adj p1 y1 → R.Adj p2 y2 → p1 = p2 := by
    intro y1 h1 y2 h2 p1 hp1 p2 hp2 hR1 hR2
    by_contra hp12
    by_cases hy12 : y1 = y2
    · subst hy12
      have h2 := card_le_card (show ({p1, p2} : Finset V) ⊆ P.filter fun p => R.Adj p y1 from by
        intro p hp; simp only [mem_insert, mem_singleton] at hp
        rcases hp with rfl | rfl <;> exact mem_filter.mpr ⟨‹_›, ‹_›⟩)
      rw [card_pair hp12] at h2; have : (P.filter fun p => R.Adj p y1).card ≤ 1 := (mem_filter.mp h1).2.1; omega
    · exact hLU_no_diffP y1 (mem_union_left _ h1) y2 (mem_union_left _ h2) hy12 p1 hp1 p2 hp2 hp12 hR1 hR2
  have hL_oneQ : ∀ y1 ∈ L, ∀ y2 ∈ L, ∀ q1 ∈ Q, ∀ q2 ∈ Q, B.Adj q1 y1 → B.Adj q2 y2 → q1 = q2 := by
    intro y1 h1 y2 h2 q1 hq1 q2 hq2 hB1 hB2
    by_contra hq12
    by_cases hy12 : y1 = y2
    · subst hy12
      have h2 := card_le_card (show ({q1, q2} : Finset V) ⊆ Q.filter fun q => B.Adj q y1 from by
        intro q hq; simp only [mem_insert, mem_singleton] at hq
        rcases hq with rfl | rfl <;> exact mem_filter.mpr ⟨‹_›, ‹_›⟩)
      rw [card_pair hq12] at h2; have : (Q.filter fun q => B.Adj q y1).card ≤ 1 := (mem_filter.mp h1).2.2; omega
    · exact hLV_no_diffQ y1 (mem_union_left _ h1) y2 (mem_union_left _ h2) hy12 q1 hq1 q2 hq2 hq12 hB1 hB2
  have hU_no_Lred : ∀ w ∈ U, ∀ y ∈ L, ∀ p ∈ P, ¬ R.Adj p y := by
    intro w hw y hy p hp hRpy
    have hwy : w ≠ y := fun h => Finset.disjoint_right.mp hDLU hw (h ▸ hy)
    have hrw : 2 ≤ (P.filter fun p' => R.Adj p' w).card := (mem_filter.mp hw).2.1
    have hpos : 0 < ((P.filter fun p' => R.Adj p' w).erase p).card := by
      by_cases h : p ∈ P.filter fun p' => R.Adj p' w <;> [rw [card_erase_of_mem h]; rw [erase_eq_of_notMem h]] <;> omega
    obtain ⟨p', hp'⟩ := card_pos.mp hpos
    exact hLU_no_diffP w (mem_union_right _ hw) y (mem_union_left _ hy) hwy
      p' (mem_filter.mp (erase_subset _ _ hp')).1 p hp (mem_erase.mp hp').1
      (mem_filter.mp (erase_subset _ _ hp')).2 hRpy
  have hV_no_Lblue : ∀ v0 ∈ Vset, ∀ y ∈ L, ∀ q ∈ Q, ¬ B.Adj q y := by
    intro v0 hv0 y hy q hq hBqy
    have hvy : v0 ≠ y := fun h => Finset.disjoint_right.mp hDLV hv0 (h ▸ hy)
    have hbv : 2 ≤ (Q.filter fun q' => B.Adj q' v0).card := (mem_filter.mp hv0).2.2
    have hpos : 0 < ((Q.filter fun q' => B.Adj q' v0).erase q).card := by
      by_cases h : q ∈ Q.filter fun q' => B.Adj q' v0 <;> [rw [card_erase_of_mem h]; rw [erase_eq_of_notMem h]] <;> omega
    obtain ⟨q', hq'⟩ := card_pos.mp hpos
    exact hLV_no_diffQ v0 (mem_union_right _ hv0) y (mem_union_left _ hy) hvy
      q' (mem_filter.mp (erase_subset _ _ hq')).1 q hq (mem_erase.mp hq').1
      (mem_filter.mp (erase_subset _ _ hq')).2 hBqy
  -- `7 ≤ H.card + U.card` and `7 ≤ H.card + Vset.card` (hence `6 ≤ H.card`)!
  have hHU7 : 7 ≤ H.card + U.card := by
    let badL := P.filter fun p => ∃ y ∈ L, R.Adj p y
    let badV := P.filter fun p => ∃ y ∈ Vset, R.Adj p y
    have hbadL1 : badL.card ≤ 1 := card_le_one.mpr fun p1 h1 p2 h2 => by
      obtain ⟨hp1, y1, hy1, hR1⟩ := mem_filter.mp h1; obtain ⟨hp2, y2, hy2, hR2⟩ := mem_filter.mp h2
      exact hL_oneP y1 hy1 y2 hy2 p1 hp1 p2 hp2 hR1 hR2
    have hbadV1 : badV.card ≤ 1 := card_le_one.mpr fun p1 h1 p2 h2 => by
      obtain ⟨hp1, y1, hy1, hR1⟩ := mem_filter.mp h1; obtain ⟨hp2, y2, hy2, hR2⟩ := mem_filter.mp h2
      have hy12 : y1 = y2 := card_le_one.mp hV1 y1 hy1 y2 hy2; subst hy12
      exact card_le_one.mp (mem_filter.mp hy1).2.1 p1 (mem_filter.mpr ⟨hp1, hR1⟩) p2 (mem_filter.mpr ⟨hp2, hR2⟩)
    have hpos : 0 < (P \ (badL ∪ badV)).card := by
      have h1 : ((badL ∪ badV) ∩ P).card ≤ 2 :=
        (card_le_card (inter_subset_left (s₁ := badL ∪ badV) (s₂ := P))).trans ((card_union_le _ _).trans (Nat.add_le_add hbadL1 hbadV1))
      rw [card_sdiff, hP5]; omega
    obtain ⟨p, hp⟩ := card_pos.mp hpos
    have hpP := (mem_sdiff.mp hp).1; have hpN := (mem_sdiff.mp hp).2
    have hsub : Y.filter (fun y => R.Adj p y) ⊆ H ∪ U := by
      intro y hy; obtain ⟨hyY, hRpy⟩ := mem_filter.mp hy
      rw [← hpartY] at hyY
      rcases mem_union.mp hyY with h1 | hV
      · rcases mem_union.mp h1 with h2 | hU
        · rcases mem_union.mp h2 with hH | hL
          · exact mem_union_left _ hH
          · exact (hpN (mem_union_left _ (mem_filter.mpr ⟨hpP, y, hL, hRpy⟩))).elim
        · exact mem_union_right _ hU
      · exact (hpN (mem_union_right _ (mem_filter.mpr ⟨hpP, y, hV, hRpy⟩))).elim
    have hle := (hP_maj p hpP).trans (card_le_card hsub)
    rwa [card_union_of_disjoint hDHU] at hle
  have hHV7 : 7 ≤ H.card + Vset.card := by
    let badL := Q.filter fun q => ∃ y ∈ L, B.Adj q y
    let badU := Q.filter fun q => ∃ y ∈ U, B.Adj q y
    have hbadL1 : badL.card ≤ 1 := card_le_one.mpr fun q1 h1 q2 h2 => by
      obtain ⟨hq1, y1, hy1, hB1⟩ := mem_filter.mp h1; obtain ⟨hq2, y2, hy2, hB2⟩ := mem_filter.mp h2
      exact hL_oneQ y1 hy1 y2 hy2 q1 hq1 q2 hq2 hB1 hB2
    have hbadU1 : badU.card ≤ 1 := card_le_one.mpr fun q1 h1 q2 h2 => by
      obtain ⟨hq1, y1, hy1, hB1⟩ := mem_filter.mp h1; obtain ⟨hq2, y2, hy2, hB2⟩ := mem_filter.mp h2
      have hy12 : y1 = y2 := card_le_one.mp hU1 y1 hy1 y2 hy2; subst hy12
      exact card_le_one.mp (mem_filter.mp hy1).2.2 q1 (mem_filter.mpr ⟨hq1, hB1⟩) q2 (mem_filter.mpr ⟨hq2, hB2⟩)
    have hpos : 0 < (Q \ (badL ∪ badU)).card := by
      have h1 : ((badL ∪ badU) ∩ Q).card ≤ 2 :=
        (card_le_card (inter_subset_left (s₁ := badL ∪ badU) (s₂ := Q))).trans ((card_union_le _ _).trans (Nat.add_le_add hbadL1 hbadU1))
      rw [card_sdiff, hQ5]; omega
    obtain ⟨q, hq⟩ := card_pos.mp hpos
    have hqQ := (mem_sdiff.mp hq).1; have hqN := (mem_sdiff.mp hq).2
    have hsub : Y.filter (fun y => B.Adj q y) ⊆ H ∪ Vset := by
      intro y hy; obtain ⟨hyY, hBqy⟩ := mem_filter.mp hy
      rw [← hpartY] at hyY
      rcases mem_union.mp hyY with h1 | hV
      · rcases mem_union.mp h1 with h2 | hU
        · rcases mem_union.mp h2 with hH | hL
          · exact mem_union_left _ hH
          · exact (hqN (mem_union_left _ (mem_filter.mpr ⟨hqQ, y, hL, hBqy⟩))).elim
        · exact (hqN (mem_union_right _ (mem_filter.mpr ⟨hqQ, y, hU, hBqy⟩))).elim
      · exact mem_union_right _ hV
    have hle := (hQ_maj q hqQ).trans (card_le_card hsub)
    rwa [card_union_of_disjoint hDHV] at hle
  have hH6 : 6 ≤ H.card := by omega
  -- Helper: red `10`-path in `H` (or `H ∪ U` when `H.card = 6`) avoiding any given vertex `z ∉ {y1, y2}`!
  have hP_missH : ∀ p ∈ P, (H.filter fun y => ¬ R.Adj p y).card ≤ 1 := fun p hp => by
    have hsub : H.filter (fun y => ¬ R.Adj p y) ⊆ (H ∪ Vset).filter (fun y => B.Adj p y) := fun y hy =>
      mem_filter.mpr ⟨mem_union_left _ (mem_filter.mp hy).1, (hRB_P p hp y (hHY (mem_filter.mp hy).1)).resolve_left (mem_filter.mp hy).2⟩
    exact (card_le_card hsub).trans (hP_blue_le1 p hp)
  have hQ_missH : ∀ q ∈ Q, (H.filter fun y => ¬ B.Adj q y).card ≤ 1 := fun q hq => by
    have hsub : H.filter (fun y => ¬ B.Adj q y) ⊆ (H ∪ U).filter (fun y => R.Adj q y) := fun y hy =>
      mem_filter.mpr ⟨mem_union_left _ (mem_filter.mp hy).1, (hRB_Q q hq y (hHY (mem_filter.mp hy).1)).resolve_right (mem_filter.mp hy).2⟩
    exact (card_le_card hsub).trans (hQ_red_le1 q hq)
  -- When `H.card = 6`, every `p ∈ P` misses `≤ 1` red on `H ∪ U`, and every `q ∈ Q` misses `≤ 1` blue on `H ∪ Vset`!
  have hP_missHU6 : H.card = 6 → ∀ p ∈ P, ((H ∪ U).filter fun y => ¬ R.Adj p y).card ≤ 1 := by
    intro h6 p hp
    have hUeq1 : U.card = 1 := by omega
    obtain ⟨w, hwU⟩ := card_pos.mp (by omega : 0 < U.card)
    have hsub : Y.filter (fun y => R.Adj p y) ⊆ (H ∪ U).filter (fun y => R.Adj p y) ∪ Vset := by
      intro y hy; obtain ⟨hyY, hRpy⟩ := mem_filter.mp hy
      rw [← hpartY] at hyY
      rcases mem_union.mp hyY with h1 | hV
      · rcases mem_union.mp h1 with h2 | hU
        · rcases mem_union.mp h2 with hH | hL
          · exact mem_union_left _ (mem_filter.mpr ⟨mem_union_left _ hH, hRpy⟩)
          · exact (hU_no_Lred w hwU y hL p hp hRpy).elim
        · exact mem_union_left _ (mem_filter.mpr ⟨mem_union_right _ hU, hRpy⟩)
      · exact mem_union_right _ hV
    have h6r : 6 ≤ ((H ∪ U).filter fun y => R.Adj p y).card := by
      have := (hP_maj p hp).trans ((card_le_card hsub).trans (card_union_le _ _)); omega
    have htot := Finset.card_filter_add_card_filter_not (s := H ∪ U) (p := fun y => R.Adj p y)
    rw [card_union_of_disjoint hDHU] at htot; omega
  have hQ_missHV6 : H.card = 6 → ∀ q ∈ Q, ((H ∪ Vset).filter fun y => ¬ B.Adj q y).card ≤ 1 := by
    intro h6 q hq
    have hVeq1 : Vset.card = 1 := by omega
    obtain ⟨v0, hv0⟩ := card_pos.mp (by omega : 0 < Vset.card)
    have hsub : Y.filter (fun y => B.Adj q y) ⊆ (H ∪ Vset).filter (fun y => B.Adj q y) ∪ U := by
      intro y hy; obtain ⟨hyY, hBqy⟩ := mem_filter.mp hy
      rw [← hpartY] at hyY
      rcases mem_union.mp hyY with h1 | hV
      · rcases mem_union.mp h1 with h2 | hU
        · rcases mem_union.mp h2 with hH | hL
          · exact mem_union_left _ (mem_filter.mpr ⟨mem_union_left _ hH, hBqy⟩)
          · exact (hV_no_Lblue v0 hv0 y hL q hq hBqy).elim
        · exact mem_union_right _ hU
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_union_right _ hV, hBqy⟩)
    have h6b : 6 ≤ ((H ∪ Vset).filter fun y => B.Adj q y).card := by
      have := (hQ_maj q hq).trans ((card_le_card hsub).trans (card_union_le _ _)); omega
    have htot := Finset.card_filter_add_card_filter_not (s := H ∪ Vset) (p := fun y => B.Adj q y)
    rw [card_union_of_disjoint hDHV] at htot; omega
  -- Helper: any `z ∈ Y \ H` has AT MOST 1 red and AT MOST 1 blue neighbour in `H`!
  have hExt_red_H : ∀ z ∈ Y, z ∉ H → (H.filter fun y => R.Adj z y).card ≤ 1 := by
    intro z hzY hzH
    refine card_le_one.mpr fun y1 h1 y2 h2 => ?_
    obtain ⟨hy1H, hR1⟩ := mem_filter.mp h1; obtain ⟨hy2H, hR2⟩ := mem_filter.mp h2
    by_contra hne
    have hrem : 4 ≤ ((H.erase y1).erase y2).card := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨Ne.symm hne, hy2H⟩), card_erase_of_mem hy1H]; omega
    obtain ⟨T4, hT4sub, hT4c⟩ := exists_subset_card_eq hrem
    let H6 := insert y1 (insert y2 T4)
    have hy2Not : y2 ∉ T4 := fun h => (mem_erase.mp (hT4sub h)).1 rfl
    have hy1Not : y1 ∉ insert y2 T4 := fun h => by
      rcases mem_insert.mp h with rfl | h'
      · exact hne rfl
      · exact (mem_erase.mp (erase_subset _ _ (hT4sub h'))).1 rfl
    have hH6sub : H6 ⊆ H := insert_subset hy1H (insert_subset hy2H (hT4sub.trans ((erase_subset _ _).trans (erase_subset _ _))))
    have hH6c : H6.card = 6 := by rw [card_insert_of_notMem hy1Not, card_insert_of_notMem hy2Not, hT4c]
    have hdegP : ∀ p ∈ P, 5 ≤ (H6.filter fun y => R.Adj p y).card := fun p hp => by
      have htot := Finset.card_filter_add_card_filter_not (s := H6) (p := fun y => R.Adj p y)
      have hle := (card_le_card (filter_subset_filter _ hH6sub)).trans (hP_missH p hp); omega
    have hdegL : ∀ y ∈ H6, 2 ≤ (P.filter fun p => R.Adj p y).card := fun y hy => (mem_filter.mp (hH6sub hy)).2.1
    have hbp := bipPath_of_deg_ge_m_and_2 (by decide) hP5 hH6c hdegP hdegL
      (mem_insert_self _ _) (mem_insert_of_mem (mem_insert_self _ _)) hne
    have hzNot : z ∉ P ∪ H6 := by
      simp only [mem_union, not_or]
      exact ⟨fun h => Finset.disjoint_left.mp hDPY h hzY, fun h => hzH (hH6sub h)⟩
    exact hnoR (cycle12_of_path10_wedge hzNot hne (hasPathIn_of_bipPath (hDPY.mono Subset.rfl (hH6sub.trans hHY)) hbp) hR1 hR2)
  have hExt_blue_H : ∀ z ∈ Y, z ∉ H → (H.filter fun y => B.Adj z y).card ≤ 1 := by
    intro z hzY hzH
    refine card_le_one.mpr fun y1 h1 y2 h2 => ?_
    obtain ⟨hy1H, hB1⟩ := mem_filter.mp h1; obtain ⟨hy2H, hB2⟩ := mem_filter.mp h2
    by_contra hne
    have hrem : 4 ≤ ((H.erase y1).erase y2).card := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨Ne.symm hne, hy2H⟩), card_erase_of_mem hy1H]; omega
    obtain ⟨T4, hT4sub, hT4c⟩ := exists_subset_card_eq hrem
    let H6 := insert y1 (insert y2 T4)
    have hy2Not : y2 ∉ T4 := fun h => (mem_erase.mp (hT4sub h)).1 rfl
    have hy1Not : y1 ∉ insert y2 T4 := fun h => by
      rcases mem_insert.mp h with rfl | h'
      · exact hne rfl
      · exact (mem_erase.mp (erase_subset _ _ (hT4sub h'))).1 rfl
    have hH6sub : H6 ⊆ H := insert_subset hy1H (insert_subset hy2H (hT4sub.trans ((erase_subset _ _).trans (erase_subset _ _))))
    have hH6c : H6.card = 6 := by rw [card_insert_of_notMem hy1Not, card_insert_of_notMem hy2Not, hT4c]
    have hdegQ : ∀ q ∈ Q, 5 ≤ (H6.filter fun y => B.Adj q y).card := fun q hq => by
      have htot := Finset.card_filter_add_card_filter_not (s := H6) (p := fun y => B.Adj q y)
      have hle := (card_le_card (filter_subset_filter _ hH6sub)).trans (hQ_missH q hq); omega
    have hdegL : ∀ y ∈ H6, 2 ≤ (Q.filter fun q => B.Adj q y).card := fun y hy => (mem_filter.mp (hH6sub hy)).2.2
    have hbp := bipPath_of_deg_ge_m_and_2 (by decide) hQ5 hH6c hdegQ hdegL
      (mem_insert_self _ _) (mem_insert_of_mem (mem_insert_self _ _)) hne
    have hzNot : z ∉ Q ∪ H6 := by
      simp only [mem_union, not_or]
      exact ⟨fun h => Finset.disjoint_left.mp hDQY h hzY, fun h => hzH (hH6sub h)⟩
    exact hnoB (cycle12_of_path10_wedge hzNot hne (hasPathIn_of_bipPath (hDQY.mono Subset.rfl (hH6sub.trans hHY)) hbp) hB1 hB2)
  -- Inside `H`: AT MOST 1 red edge and AT MOST 1 blue edge (via `r10_H_internal_le1`)!
  have hH_red_le1 : edgeCountIn R H ≤ 1 := by
    by_cases h7 : 7 ≤ H.card
    · exact r10_H_internal_le1 hP5 hDPY hHY Subset.rfl hHY h7 hP_missH (fun y hy => (mem_filter.mp hy).2.1) hnoR
    · have h6 : H.card = 6 := by omega
      exact r10_H_internal_le1 hP5 hDPY hHY subset_union_left (union_subset hHY hUY)
        (by rw [card_union_of_disjoint hDHU]; omega) (hP_missHU6 h6)
        (fun y hy => by rcases mem_union.mp hy with h | h <;> exact (mem_filter.mp h).2.1) hnoR
  have hH_blue_le1 : edgeCountIn B H ≤ 1 := by
    by_cases h7 : 7 ≤ H.card
    · exact r10_H_internal_le1 hQ5 hDQY hHY Subset.rfl hHY h7 hQ_missH (fun y hy => (mem_filter.mp hy).2.2) hnoB
    · have h6 : H.card = 6 := by omega
      exact r10_H_internal_le1 hQ5 hDQY hHY subset_union_left (union_subset hHY hVY)
        (by rw [card_union_of_disjoint hDHV]; omega) (hQ_missHV6 h6)
        (fun y hy => by rcases mem_union.mp hy with h | h <;> exact (mem_filter.mp h).2.2) hnoB
  -- `H`-`L` links of each colour form a star centred in `H` (via `r10_HL_star`)!
  have hHL_red_star : ∃ cR ∈ H, ∀ a ∈ H, ∀ b ∈ L, R.Adj a b → a = cR :=
    r10_HL_star hRB_disj hP5 hH6 hDPQ hDPY hDQY hHY hLY hDHL
      (fun y hy => (mem_filter.mp hy).2.1) (fun y hy => hP_blue_compl y (hHY hy)) hP_missH
      (fun p hp => (card_le_card (filter_subset_filter _ subset_union_left)).trans (hP_blue_le1 p hp))
      (fun b1 h1 b2 h2 => hLU_shareQ b1 (mem_union_left _ h1) b2 (mem_union_left _ h2))
      (fun b hb => hExt_red_H b (hLY hb) (Finset.disjoint_right.mp hDHL hb)) hnoR
  have hHL_blue_star : ∃ cB ∈ H, ∀ a ∈ H, ∀ b ∈ L, B.Adj a b → a = cB :=
    r10_HL_star (fun u v hB hR => hRB_disj u v hR hB) hQ5 hH6 hDPQ.symm hDQY hDPY hHY hLY hDHL
      (fun y hy => (mem_filter.mp hy).2.2) (fun y hy => hQ_red_compl y (hHY hy)) hQ_missH
      (fun q hq => (card_le_card (filter_subset_filter _ subset_union_left)).trans (hQ_red_le1 q hq))
      (fun b1 h1 b2 h2 => hLV_shareP b1 (mem_union_left _ h1) b2 (mem_union_left _ h2))
      (fun b hb => hExt_blue_H b (hLY hb) (Finset.disjoint_right.mp hDHL hb)) hnoB
  obtain ⟨cR, hcRH, hcR_star⟩ := hHL_red_star
  obtain ⟨cB, hcBH, hcB_star⟩ := hHL_blue_star
  -- Master nongreen edge bound on `Y`: `24 ≤ edgeCountIn (R ⊔ B) Y`!
  let NG : SimpleGraph V := R ⊔ B
  have hNG_ge24 : 24 ≤ edgeCountIn NG Y := by
    have h2G := two_mul_edgeCountIn G Y
    have h2NG := two_mul_edgeCountIn NG Y
    have htot : ((Y ×ˢ Y).filter fun p => p.1 ≠ p.2).card = 156 := by
      have hdiag : ((Y ×ˢ Y).filter fun p => p.1 = p.2).card = 13 := by
        have heq : (Y ×ˢ Y).filter (fun p => p.1 = p.2) = Y.image (fun y => (y, y)) := by
          ext ⟨a, b⟩; simp only [mem_filter, mem_product, mem_image, Prod.mk.injEq]
          exact ⟨fun ⟨⟨ha, _⟩, h⟩ => ⟨a, ha, rfl, h⟩, fun ⟨y, hy, h1, h2⟩ => ⟨⟨h1 ▸ hy, h2 ▸ hy⟩, h1.symm.trans h2⟩⟩
        rw [heq, card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).1, hY13]
      have hsplit := Finset.card_filter_add_card_filter_not (s := Y ×ˢ Y) (p := fun p : V × V => p.1 = p.2)
      rw [card_product, hY13, hdiag] at hsplit
      change 13 + ((Y ×ˢ Y).filter fun p => p.1 ≠ p.2).card = 13 * 13 at hsplit; omega
    have hsub : ((Y ×ˢ Y).filter fun p => p.1 ≠ p.2) ⊆
        ((Y ×ˢ Y).filter fun p => G.Adj p.1 p.2) ∪ ((Y ×ˢ Y).filter fun p => NG.Adj p.1 p.2) := by
      intro ⟨x, y⟩ hxy; obtain ⟨hm, hne⟩ := mem_filter.mp hxy
      rcases hcov x y hne with hR | hB | hG
      · exact mem_union_right _ (mem_filter.mpr ⟨hm, Or.inl hR⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hm, Or.inr hB⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨hm, hG⟩)
    have hle := (card_le_card hsub).trans (card_union_le _ _)
    rw [htot] at hle
    change 156 ≤ orderedEdgesIn G Y + orderedEdgesIn NG Y at hle
    omega
  -- Decompose `edgeCountIn NG Y` across `H, L, U, Vset`:
  have hNG_bound : edgeCountIn NG Y ≤ 2 + 2 * U.card + 2 * Vset.card + U.card * Vset.card +
      edgeCountIn NG L + (2 + U.card + Vset.card) * L.card := by
    have h1 := edgeCountIn_union_disjoint NG (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hDHV, hDLV⟩, hDUV⟩)
    have h2 := edgeCountIn_union_disjoint NG (Finset.disjoint_union_left.mpr ⟨hDHU, hDLU⟩)
    have h3 := edgeCountIn_union_disjoint NG hDHL
    rw [hpartY] at h1
    have hNG_H : edgeCountIn NG H ≤ 2 := by
      have hsub : ((H ×ˢ H).filter fun p => NG.Adj p.1 p.2) ⊆
          ((H ×ˢ H).filter fun p => R.Adj p.1 p.2) ∪ ((H ×ˢ H).filter fun p => B.Adj p.1 p.2) := by
        intro p hp; obtain ⟨hm, h⟩ := mem_filter.mp hp
        rcases h with hR | hB <;> [exact mem_union_left _ (mem_filter.mpr ⟨hm, hR⟩); exact mem_union_right _ (mem_filter.mpr ⟨hm, hB⟩)]
      have hle := (card_le_card hsub).trans (card_union_le _ _)
      have := two_mul_edgeCountIn NG H; have := two_mul_edgeCountIn R H; have := two_mul_edgeCountIn B H
      change orderedEdgesIn NG H ≤ orderedEdgesIn R H + orderedEdgesIn B H at hle; omega
    have hNG_U0 : edgeCountIn NG U = 0 := by
      have hle : orderedEdgesIn NG U = 0 := by
        rw [orderedEdgesIn, card_eq_zero, eq_empty_iff_forall_notMem]
        intro ⟨x, y⟩ h; obtain ⟨hm, hadj⟩ := mem_filter.mp h; obtain ⟨hx, hy⟩ := mem_product.mp hm
        exact hadj.ne (card_le_one.mp hU1 x hx y hy)
      have := two_mul_edgeCountIn NG U; omega
    have hNG_V0 : edgeCountIn NG Vset = 0 := by
      have hle : orderedEdgesIn NG Vset = 0 := by
        rw [orderedEdgesIn, card_eq_zero, eq_empty_iff_forall_notMem]
        intro ⟨x, y⟩ h; obtain ⟨hm, hadj⟩ := mem_filter.mp h; obtain ⟨hx, hy⟩ := mem_product.mp hm
        exact hadj.ne (card_le_one.mp hV1 x hx y hy)
      have := two_mul_edgeCountIn NG Vset; omega
    have hcr_HU : crossEdges NG H U ≤ 2 * U.card := by
      have hsum : crossEdges NG H U = ∑ u ∈ U, (H.filter fun h => NG.Adj u h).card := by
        unfold crossEdges; rw [card_filter, sum_product_right]
        refine sum_congr rfl fun u _ => ?_; rw [card_filter]; refine sum_congr rfl fun h _ => ?_
        simp [NG.adj_comm]
      rw [hsum]
      calc ∑ u ∈ U, (H.filter fun h => NG.Adj u h).card
          ≤ ∑ _u ∈ U, 2 := sum_le_sum fun u hu => by
            have hsub : H.filter (fun h => NG.Adj u h) ⊆ H.filter (fun h => R.Adj u h) ∪ H.filter (fun h => B.Adj u h) := by
              intro h hh; obtain ⟨hH, hadj⟩ := mem_filter.mp hh
              rcases hadj with hR | hB <;> [exact mem_union_left _ (mem_filter.mpr ⟨hH, hR⟩); exact mem_union_right _ (mem_filter.mpr ⟨hH, hB⟩)]
            exact (card_le_card hsub).trans ((card_union_le _ _).trans (by
              have := hExt_red_H u (hUY hu) (Finset.disjoint_right.mp hDHU hu)
              have := hExt_blue_H u (hUY hu) (Finset.disjoint_right.mp hDHU hu); omega))
        _ = 2 * U.card := by simp [Nat.mul_comm]
    have hcr_HV : crossEdges NG H Vset ≤ 2 * Vset.card := by
      have hsum : crossEdges NG H Vset = ∑ v0 ∈ Vset, (H.filter fun h => NG.Adj v0 h).card := by
        unfold crossEdges; rw [card_filter, sum_product_right]
        refine sum_congr rfl fun v0 _ => ?_; rw [card_filter]; refine sum_congr rfl fun h _ => ?_
        simp [NG.adj_comm]
      rw [hsum]
      calc ∑ v0 ∈ Vset, (H.filter fun h => NG.Adj v0 h).card
          ≤ ∑ _v0 ∈ Vset, 2 := sum_le_sum fun v0 hv0 => by
            have hsub : H.filter (fun h => NG.Adj v0 h) ⊆ H.filter (fun h => R.Adj v0 h) ∪ H.filter (fun h => B.Adj v0 h) := by
              intro h hh; obtain ⟨hH, hadj⟩ := mem_filter.mp hh
              rcases hadj with hR | hB <;> [exact mem_union_left _ (mem_filter.mpr ⟨hH, hR⟩); exact mem_union_right _ (mem_filter.mpr ⟨hH, hB⟩)]
            exact (card_le_card hsub).trans ((card_union_le _ _).trans (by
              have := hExt_red_H v0 (hVY hv0) (Finset.disjoint_right.mp hDHV hv0)
              have := hExt_blue_H v0 (hVY hv0) (Finset.disjoint_right.mp hDHV hv0); omega))
        _ = 2 * Vset.card := by simp [Nat.mul_comm]
    have hcr_HL : crossEdges NG H L ≤ 2 * L.card := by
      have hsub : ((H ×ˢ L).filter fun p => NG.Adj p.1 p.2) ⊆
          (L.image fun b => (cR, b)) ∪ (L.image fun b => (cB, b)) := by
        intro ⟨a, b⟩ hab; obtain ⟨hm, hadj⟩ := mem_filter.mp hab; obtain ⟨ha, hb⟩ := mem_product.mp hm
        rcases hadj with hR | hB
        · exact mem_union_left _ (mem_image.mpr ⟨b, hb, Prod.ext (hcR_star a ha b hb hR).symm rfl⟩)
        · exact mem_union_right _ (mem_image.mpr ⟨b, hb, Prod.ext (hcB_star a ha b hb hB).symm rfl⟩)
      have h1 := (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le))
      unfold crossEdges; omega
    have hcr_triv : ∀ A B' : Finset V, crossEdges NG A B' ≤ A.card * B'.card := fun A B' =>
      (card_le_card (filter_subset _ _)).trans (by rw [card_product])
    have hcr_split1 : crossEdges NG (H ∪ L) U = crossEdges NG H U + crossEdges NG L U := by
      unfold crossEdges; rw [union_product, filter_union, card_union_of_disjoint]
      exact Finset.disjoint_left.mpr fun ⟨x, _⟩ h1 h2 =>
        Finset.disjoint_left.mp hDHL (mem_product.mp (mem_filter.mp h1).1).1 (mem_product.mp (mem_filter.mp h2).1).1
    have hcr_split2 : crossEdges NG (H ∪ L ∪ U) Vset = crossEdges NG H Vset + crossEdges NG L Vset + crossEdges NG U Vset := by
      have hs1 : crossEdges NG ((H ∪ L) ∪ U) Vset = crossEdges NG (H ∪ L) Vset + crossEdges NG U Vset := by
        unfold crossEdges; rw [union_product, filter_union, card_union_of_disjoint]
        exact Finset.disjoint_left.mpr fun ⟨x, _⟩ h1 h2 =>
          Finset.disjoint_left.mp (Finset.disjoint_union_left.mpr ⟨hDHU, hDLU⟩)
            (mem_product.mp (mem_filter.mp h1).1).1 (mem_product.mp (mem_filter.mp h2).1).1
      have hs2 : crossEdges NG (H ∪ L) Vset = crossEdges NG H Vset + crossEdges NG L Vset := by
        unfold crossEdges; rw [union_product, filter_union, card_union_of_disjoint]
        exact Finset.disjoint_left.mpr fun ⟨x, _⟩ h1 h2 =>
          Finset.disjoint_left.mp hDHL (mem_product.mp (mem_filter.mp h1).1).1 (mem_product.mp (mem_filter.mp h2).1).1
      omega
    have hLU_le := hcr_triv L U
    have hLV_le := hcr_triv L Vset
    have hUV_le := hcr_triv U Vset
    have hmul : (2 + U.card + Vset.card) * L.card = 2 * L.card + L.card * U.card + L.card * Vset.card := by ring
    omega
  -- Dispatch on `H.card ≥ 8`, `H.card = 6`, `H.card = 7`!
  by_cases hH8 : 8 ≤ H.card
  · -- Case 1: `h ≥ 8` -> `D ≤ 22 < 24`!
    have hL_edges : 2 * edgeCountIn NG L ≤ L.card * (L.card - 1) := by
      have h2 := two_mul_edgeCountIn NG L
      have hsub : (L ×ˢ L).filter (fun p => NG.Adj p.1 p.2) ⊆ (L ×ˢ L).filter (fun p => p.1 ≠ p.2) :=
        fun p hp => mem_filter.mpr ⟨(mem_filter.mp hp).1, (mem_filter.mp hp).2.ne⟩
      have hdiag : ((L ×ˢ L).filter fun p => p.1 = p.2).card = L.card := by
        have heq : (L ×ˢ L).filter (fun p => p.1 = p.2) = L.image (fun y => (y, y)) := by
          ext ⟨a, b⟩; simp only [mem_filter, mem_product, mem_image, Prod.mk.injEq]
          exact ⟨fun ⟨⟨ha, _⟩, h⟩ => ⟨a, ha, rfl, h⟩, fun ⟨y, hy, h1, h2⟩ => ⟨⟨h1 ▸ hy, h2 ▸ hy⟩, h1.symm.trans h2⟩⟩
        rw [heq, card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).1]
      have hsp := Finset.card_filter_add_card_filter_not (s := L ×ˢ L) (p := fun p : V × V => p.1 = p.2)
      rw [card_product, hdiag] at hsp
      change L.card + ((L ×ˢ L).filter fun p => p.1 ≠ p.2).card = L.card * L.card at hsp
      have hle := card_le_card hsub
      change orderedEdgesIn NG L ≤ ((L ×ˢ L).filter fun p => p.1 ≠ p.2).card at hle
      have : L.card * (L.card - 1) + L.card = L.card * L.card := by
        cases hc : L.card with | zero => simp | succ n => simp [Nat.mul_succ, Nat.add_comm]
      omega
    have hLle5 : L.card ≤ 5 := by omega
    have hUcases : U.card = 0 ∨ U.card = 1 := by omega
    have hVcases : Vset.card = 0 ∨ Vset.card = 1 := by omega
    rcases hUcases with hU0 | hU1' <;> rcases hVcases with hV0 | hV1'
    all_goals
      try rw [hU0] at hNG_bound hsum13
      try rw [hU1'] at hNG_bound hsum13
      try rw [hV0] at hNG_bound hsum13
      try rw [hV1'] at hNG_bound hsum13
      have hLl : L.card ≤ 5 := by omega
      interval_cases L.card <;> omega
  · by_cases hH6 : H.card = 6
    · -- Case 2: `h = 6`, `u = 1`, `v = 1`, `l = 5`: `Q × (L ∪ U)` red 10-paths, `P × (L ∪ Vset)` blue 10-paths -> green `6 × 6` on `H × (L ∪ U)`!
      have hUeq1 : U.card = 1 := by omega
      have hVeq1 : Vset.card = 1 := by omega
      have hLeq5 : L.card = 5 := by omega
      obtain ⟨w, hwU⟩ := card_pos.mp (by omega : 0 < U.card)
      obtain ⟨v0, hv0V⟩ := card_pos.mp (by omega : 0 < Vset.card)
      have hLU6 : (L ∪ U).card = 6 := by rw [card_union_of_disjoint hDLU, hLeq5, hUeq1]
      have hLV6 : (L ∪ Vset).card = 6 := by rw [card_union_of_disjoint hDLV, hLeq5, hVeq1]
      -- Red `H-L` star has `≤ 1` edge (via red 10-path in `Q × (L ∪ U)`):
      have hsR1 : (L.filter fun b => R.Adj cR b).card ≤ 1 := by
        refine card_le_one.mpr fun b1 h1 b2 h2 => ?_
        obtain ⟨hb1L, hR1⟩ := mem_filter.mp h1; obtain ⟨hb2L, hR2⟩ := mem_filter.mp h2
        by_contra hne
        have hdegQ : ∀ q ∈ Q, 5 ≤ ((L ∪ U).filter fun y => R.Adj q y).card := fun q hq => by
          have hsub : L ⊆ (L ∪ U).filter fun y => R.Adj q y := fun y hy =>
            mem_filter.mpr ⟨mem_union_left _ hy, (hRB_Q q hq y (hLY hy)).resolve_right (hV_no_Lblue v0 hv0V y hy q hq)⟩
          exact hLeq5.symm.le.trans (card_le_card hsub)
        have hdegLU : ∀ y ∈ L ∪ U, 2 ≤ (Q.filter fun q => R.Adj q y).card := fun y hy => by
          have hb1 : bdeg y ≤ 1 := by rcases mem_union.mp hy with h | h <;> exact (mem_filter.mp h).2.2
          have := hQ_red_compl y (union_subset hLY hUY hy); omega
        have hbp := bipPath_of_deg_ge_m_and_2 (by decide) hQ5 hLU6 hdegQ hdegLU
          (mem_union_left _ hb1L) (mem_union_left _ hb2L) hne
        have hcRnot : cR ∉ Q ∪ (L ∪ U) := by
          simp only [mem_union, not_or]
          exact ⟨fun h => Finset.disjoint_left.mp hDQY h (hHY hcRH),
            Finset.disjoint_left.mp hDHL hcRH, Finset.disjoint_left.mp hDHU hcRH⟩
        exact hnoR (cycle12_of_path10_wedge hcRnot hne (hasPathIn_of_bipPath (hDQY.mono Subset.rfl (union_subset hLY hUY)) hbp) hR1 hR2)
      -- Blue `H-L` star has `≤ 1` edge (via blue 10-path in `P × (L ∪ Vset)`):
      have hsB1 : (L.filter fun b => B.Adj cB b).card ≤ 1 := by
        refine card_le_one.mpr fun b1 h1 b2 h2 => ?_
        obtain ⟨hb1L, hB1⟩ := mem_filter.mp h1; obtain ⟨hb2L, hB2⟩ := mem_filter.mp h2
        by_contra hne
        have hdegP : ∀ p ∈ P, 5 ≤ ((L ∪ Vset).filter fun y => B.Adj p y).card := fun p hp => by
          have hsub : L ⊆ (L ∪ Vset).filter fun y => B.Adj p y := fun y hy =>
            mem_filter.mpr ⟨mem_union_left _ hy, (hRB_P p hp y (hLY hy)).resolve_left (hU_no_Lred w hwU y hy p hp)⟩
          exact hLeq5.symm.le.trans (card_le_card hsub)
        have hdegLV : ∀ y ∈ L ∪ Vset, 2 ≤ (P.filter fun p => B.Adj p y).card := fun y hy => by
          have hr1 : rdeg y ≤ 1 := by rcases mem_union.mp hy with h | h <;> exact (mem_filter.mp h).2.1
          have := hP_blue_compl y (union_subset hLY hVY hy); omega
        have hbp := bipPath_of_deg_ge_m_and_2 (by decide) hP5 hLV6 hdegP hdegLV
          (mem_union_left _ hb1L) (mem_union_left _ hb2L) hne
        have hcBnot : cB ∉ P ∪ (L ∪ Vset) := by
          simp only [mem_union, not_or]
          exact ⟨fun h => Finset.disjoint_left.mp hDPY h (hHY hcBH),
            Finset.disjoint_left.mp hDHL hcBH, Finset.disjoint_left.mp hDHV hcBH⟩
        exact hnoB (cycle12_of_path10_wedge hcBnot hne (hasPathIn_of_bipPath (hDPY.mono Subset.rfl (union_subset hLY hVY)) hbp) hB1 hB2)
      -- Green `6 × 6` on `H × (L ∪ U)` misses `≤ 4` edges!
      have hDH_LU : Disjoint H (L ∪ U) := Finset.disjoint_union_right.mpr ⟨hDHL, hDHU⟩
      have hmiss : ((H ×ˢ (L ∪ U)).filter fun p => ¬ G.Adj p.1 p.2).card ≤ 4 := by
        have hsub : ((H ×ˢ (L ∪ U)).filter fun p => ¬ G.Adj p.1 p.2) ⊆
            ((L.filter fun b => R.Adj cR b).image fun b => (cR, b)) ∪
            ((L.filter fun b => B.Adj cB b).image fun b => (cB, b)) ∪
            ((H.filter fun a => R.Adj w a).image fun a => (a, w)) ∪
            ((H.filter fun a => B.Adj w a).image fun a => (a, w)) := by
          intro ⟨a, y⟩ hay; obtain ⟨hm, hnG⟩ := mem_filter.mp hay; obtain ⟨ha, hy⟩ := mem_product.mp hm
          have hne : a ≠ y := fun h => Finset.disjoint_left.mp hDH_LU ha (h ▸ hy)
          rcases (hcov a y hne).elim Or.inl (fun h => Or.inr (h.resolve_right hnG)) with hR | hB
          · rcases mem_union.mp hy with hyL | hyU
            · have haeq := hcR_star a ha y hyL hR; subst haeq
              exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_image.mpr ⟨y, mem_filter.mpr ⟨hyL, hR⟩, rfl⟩)))
            · have hyw : y = w := card_le_one.mp hUeq1.le y hyU w hwU; subst hyw
              exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨a, mem_filter.mpr ⟨ha, hR.symm⟩, rfl⟩))
          · rcases mem_union.mp hy with hyL | hyU
            · have haeq := hcB_star a ha y hyL hB; subst haeq
              exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨y, mem_filter.mpr ⟨hyL, hB⟩, rfl⟩)))
            · have hyw : y = w := card_le_one.mp hUeq1.le y hyU w hwU; subst hyw
              exact mem_union_right _ (mem_image.mpr ⟨a, mem_filter.mpr ⟨ha, hB.symm⟩, rfl⟩)
        have h1 := (card_le_card hsub).trans ((card_union_le _ _).trans
          (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add (card_union_le _ _) le_rfl)) le_rfl))
        have hR_w := hExt_red_H w (hUY hwU) (Finset.disjoint_right.mp hDHU hwU)
        have hB_w := hExt_blue_H w (hUY hwU) (Finset.disjoint_right.mp hDHU hwU)
        have hc1 : ((L.filter fun b => R.Adj cR b).image fun b => (cR, b)).card ≤ 1 := card_image_le.trans hsR1
        have hc2 : ((L.filter fun b => B.Adj cB b).image fun b => (cB, b)).card ≤ 1 := card_image_le.trans hsB1
        have hc3 : ((H.filter fun a => R.Adj w a).image fun a => (a, w)).card ≤ 1 := card_image_le.trans hR_w
        have hc4 : ((H.filter fun a => B.Adj w a).image fun a => (a, w)).card ≤ 1 := card_image_le.trans hB_w
        omega
      exact hnoG (green_c12_of_6x6_le4 hH6 hLU6 hDH_LU hmiss)
    · -- Case 3: `h = 7`!
      have hH7 : H.card = 7 := by omega
      let sR := (L.filter fun b => R.Adj cR b).card
      let sB := (L.filter fun b => B.Adj cB b).card
      let W := L ∪ U ∪ Vset
      have hW6 : W.card = 6 := by
        have h1 := card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hDLV, hDUV⟩)
        have h2 := card_union_of_disjoint hDLU
        dsimp only [W]; rw [h1, h2]; omega
      have hDHW : Disjoint H W := Finset.disjoint_union_right.mpr ⟨Finset.disjoint_union_right.mpr ⟨hDHL, hDHU⟩, hDHV⟩
      -- Helper: deleting `cB` leaves `≤ sR + 2*(u + v)` nongreen edges on `(H.erase cB) × W`, and dually for `cR`!
      have hgreen_dropB : sR + 2 * U.card + 2 * Vset.card ≤ 4 → False := by
        intro hle4
        have hH'6 : (H.erase cB).card = 6 := by rw [card_erase_of_mem hcBH, hH7]
        have hDH'W : Disjoint (H.erase cB) W := hDHW.mono (erase_subset _ _) Subset.rfl
        have hmiss : (((H.erase cB) ×ˢ W).filter fun p => ¬ G.Adj p.1 p.2).card ≤ 4 := by
          have hsub : (((H.erase cB) ×ˢ W).filter fun p => ¬ G.Adj p.1 p.2) ⊆
              ((L.filter fun b => R.Adj cR b).image fun b => (cR, b)) ∪
              ((H ×ˢ U).filter fun p => NG.Adj p.1 p.2) ∪
              ((H ×ˢ Vset).filter fun p => NG.Adj p.1 p.2) := by
            intro ⟨a, y⟩ hay; obtain ⟨hm, hnG⟩ := mem_filter.mp hay; obtain ⟨haE, hyW⟩ := mem_product.mp hm
            have haH : a ∈ H := erase_subset _ _ haE; have hacB : a ≠ cB := (mem_erase.mp haE).1
            have hne : a ≠ y := fun h => Finset.disjoint_left.mp hDH'W haE (h ▸ hyW)
            have hNG : NG.Adj a y := (hcov a y hne).elim Or.inl (fun h => Or.inr (h.resolve_right hnG))
            rcases mem_union.mp hyW with hyLU | hyV
            · rcases mem_union.mp hyLU with hyL | hyU
              · rcases hNG with hR | hB
                · have := hcR_star a haH y hyL hR; subst this
                  exact mem_union_left _ (mem_union_left _ (mem_image.mpr ⟨y, mem_filter.mpr ⟨hyL, hR⟩, rfl⟩))
                · exact (hacB (hcB_star a haH y hyL hB)).elim
              · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_product.mpr ⟨haH, hyU⟩, hNG⟩))
            · exact mem_union_right _ (mem_filter.mpr ⟨mem_product.mpr ⟨haH, hyV⟩, hNG⟩)
          have h1 := (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add (card_union_le _ _) le_rfl))
          have hcr_HU : ((H ×ˢ U).filter fun p => NG.Adj p.1 p.2).card ≤ 2 * U.card := by
            rw [card_filter, sum_product_right]
            calc ∑ u ∈ U, ∑ a ∈ H, (if NG.Adj a u then 1 else 0)
                ≤ ∑ _u ∈ U, 2 := sum_le_sum fun u hu => by
                  rw [← card_filter]
                  have hs : H.filter (fun a => NG.Adj a u) ⊆ H.filter (fun a => R.Adj u a) ∪ H.filter (fun a => B.Adj u a) := by
                    intro a ha; obtain ⟨haH, h⟩ := mem_filter.mp ha
                    rcases h with hR | hB <;> [exact mem_union_left _ (mem_filter.mpr ⟨haH, hR.symm⟩); exact mem_union_right _ (mem_filter.mpr ⟨haH, hB.symm⟩)]
                  exact (card_le_card hs).trans ((card_union_le _ _).trans (by
                    have := hExt_red_H u (hUY hu) (Finset.disjoint_right.mp hDHU hu)
                    have := hExt_blue_H u (hUY hu) (Finset.disjoint_right.mp hDHU hu); omega))
              _ = 2 * U.card := by simp [Nat.mul_comm]
          have hcr_HV : ((H ×ˢ Vset).filter fun p => NG.Adj p.1 p.2).card ≤ 2 * Vset.card := by
            rw [card_filter, sum_product_right]
            calc ∑ v0 ∈ Vset, ∑ a ∈ H, (if NG.Adj a v0 then 1 else 0)
                ≤ ∑ _v0 ∈ Vset, 2 := sum_le_sum fun v0 hv0 => by
                  rw [← card_filter]
                  have hs : H.filter (fun a => NG.Adj a v0) ⊆ H.filter (fun a => R.Adj v0 a) ∪ H.filter (fun a => B.Adj v0 a) := by
                    intro a ha; obtain ⟨haH, h⟩ := mem_filter.mp ha
                    rcases h with hR | hB <;> [exact mem_union_left _ (mem_filter.mpr ⟨haH, hR.symm⟩); exact mem_union_right _ (mem_filter.mpr ⟨haH, hB.symm⟩)]
                  exact (card_le_card hs).trans ((card_union_le _ _).trans (by
                    have := hExt_red_H v0 (hVY hv0) (Finset.disjoint_right.mp hDHV hv0)
                    have := hExt_blue_H v0 (hVY hv0) (Finset.disjoint_right.mp hDHV hv0); omega))
              _ = 2 * Vset.card := by simp [Nat.mul_comm]
          have hc1 : ((L.filter fun b => R.Adj cR b).image fun b => (cR, b)).card ≤ sR := card_image_le
          omega
        exact hnoG (green_c12_of_6x6_le4 hH'6 hW6 hDH'W hmiss)
      have hgreen_dropR : sB + 2 * U.card + 2 * Vset.card ≤ 4 → False := by
        intro hle4
        have hH'6 : (H.erase cR).card = 6 := by rw [card_erase_of_mem hcRH, hH7]
        have hDH'W : Disjoint (H.erase cR) W := hDHW.mono (erase_subset _ _) Subset.rfl
        have hmiss : (((H.erase cR) ×ˢ W).filter fun p => ¬ G.Adj p.1 p.2).card ≤ 4 := by
          have hsub : (((H.erase cR) ×ˢ W).filter fun p => ¬ G.Adj p.1 p.2) ⊆
              ((L.filter fun b => B.Adj cB b).image fun b => (cB, b)) ∪
              ((H ×ˢ U).filter fun p => NG.Adj p.1 p.2) ∪
              ((H ×ˢ Vset).filter fun p => NG.Adj p.1 p.2) := by
            intro ⟨a, y⟩ hay; obtain ⟨hm, hnG⟩ := mem_filter.mp hay; obtain ⟨haE, hyW⟩ := mem_product.mp hm
            have haH : a ∈ H := erase_subset _ _ haE; have hacR : a ≠ cR := (mem_erase.mp haE).1
            have hne : a ≠ y := fun h => Finset.disjoint_left.mp hDH'W haE (h ▸ hyW)
            have hNG : NG.Adj a y := (hcov a y hne).elim Or.inl (fun h => Or.inr (h.resolve_right hnG))
            rcases mem_union.mp hyW with hyLU | hyV
            · rcases mem_union.mp hyLU with hyL | hyU
              · rcases hNG with hR | hB
                · exact (hacR (hcR_star a haH y hyL hR)).elim
                · have := hcB_star a haH y hyL hB; subst this
                  exact mem_union_left _ (mem_union_left _ (mem_image.mpr ⟨y, mem_filter.mpr ⟨hyL, hB⟩, rfl⟩))
              · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_product.mpr ⟨haH, hyU⟩, hNG⟩))
            · exact mem_union_right _ (mem_filter.mpr ⟨mem_product.mpr ⟨haH, hyV⟩, hNG⟩)
          have h1 := (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add (card_union_le _ _) le_rfl))
          have hcr_HU : ((H ×ˢ U).filter fun p => NG.Adj p.1 p.2).card ≤ 2 * U.card := by
            rw [card_filter, sum_product_right]
            calc ∑ u ∈ U, ∑ a ∈ H, (if NG.Adj a u then 1 else 0)
                ≤ ∑ _u ∈ U, 2 := sum_le_sum fun u hu => by
                  rw [← card_filter]
                  have hs : H.filter (fun a => NG.Adj a u) ⊆ H.filter (fun a => R.Adj u a) ∪ H.filter (fun a => B.Adj u a) := by
                    intro a ha; obtain ⟨haH, h⟩ := mem_filter.mp ha
                    rcases h with hR | hB <;> [exact mem_union_left _ (mem_filter.mpr ⟨haH, hR.symm⟩); exact mem_union_right _ (mem_filter.mpr ⟨haH, hB.symm⟩)]
                  exact (card_le_card hs).trans ((card_union_le _ _).trans (by
                    have := hExt_red_H u (hUY hu) (Finset.disjoint_right.mp hDHU hu)
                    have := hExt_blue_H u (hUY hu) (Finset.disjoint_right.mp hDHU hu); omega))
              _ = 2 * U.card := by simp [Nat.mul_comm]
          have hcr_HV : ((H ×ˢ Vset).filter fun p => NG.Adj p.1 p.2).card ≤ 2 * Vset.card := by
            rw [card_filter, sum_product_right]
            calc ∑ v0 ∈ Vset, ∑ a ∈ H, (if NG.Adj a v0 then 1 else 0)
                ≤ ∑ _v0 ∈ Vset, 2 := sum_le_sum fun v0 hv0 => by
                  rw [← card_filter]
                  have hs : H.filter (fun a => NG.Adj a v0) ⊆ H.filter (fun a => R.Adj v0 a) ∪ H.filter (fun a => B.Adj v0 a) := by
                    intro a ha; obtain ⟨haH, h⟩ := mem_filter.mp ha
                    rcases h with hR | hB <;> [exact mem_union_left _ (mem_filter.mpr ⟨haH, hR.symm⟩); exact mem_union_right _ (mem_filter.mpr ⟨haH, hB.symm⟩)]
                  exact (card_le_card hs).trans ((card_union_le _ _).trans (by
                    have := hExt_red_H v0 (hVY hv0) (Finset.disjoint_right.mp hDHV hv0)
                    have := hExt_blue_H v0 (hVY hv0) (Finset.disjoint_right.mp hDHV hv0); omega))
              _ = 2 * Vset.card := by simp [Nat.mul_comm]
          have hc1 : ((L.filter fun b => B.Adj cB b).image fun b => (cB, b)).card ≤ sB := card_image_le
          omega
        exact hnoG (green_c12_of_6x6_le4 hH'6 hW6 hDH'W hmiss)
      -- Subcase 3a/3b: if either bound holds, done immediately!
      by_cases h3a : sR + 2 * U.card + 2 * Vset.card ≤ 4
      · exact hgreen_dropB h3a
      · by_cases h3b : sB + 2 * U.card + 2 * Vset.card ≤ 4
        · exact hgreen_dropR h3b
        · -- Subcase 3c: `1 ≤ sR`, `1 ≤ sB`, and `U = ∅ → 2 ≤ sB`, `Vset = ∅ → 2 ≤ sR` -> ZERO nongreen edges inside `L`!
          have hsR_pos : 1 ≤ sR := by omega
          have hsB_pos : 1 ≤ sB := by omega
          obtain ⟨bR, hbR⟩ := card_pos.mp hsR_pos
          obtain ⟨bB, hbB⟩ := card_pos.mp hsB_pos
          have hno_R_L : ∀ c ∈ L, ∀ d ∈ L, ¬ R.Adj c d :=
            r10_no_red_edge_in_L_h7 hP5 hQ5 hH7 hDPQ hDPY hDQY hHY hLY hUY hVY hDHL hDHU hDHV hDLU hDLV hsum13
              hU1 hV1 hRB_P hRB_Q hnoR hnoB
              (fun y hy => (mem_filter.mp hy).2.1) (fun y hy => (mem_filter.mp hy).2.1) hP_missH
              (fun y hy => (mem_filter.mp hy).2.1) (fun y hy => (mem_filter.mp hy).2.1)
              (fun y hy => by have := (mem_filter.mp hy).2.2; have := hQ_red_compl y (hLY hy); omega)
              (fun y hy => by have := (mem_filter.mp hy).2.2; have := hQ_red_compl y (hUY hy); omega)
              hL_oneP ⟨cR, hcRH, bR, (mem_filter.mp hbR).1, (mem_filter.mp hbR).2⟩
              (by
                by_cases hUpos : 0 < U.card
                · exact Or.inl (card_pos.mp hUpos)
                · right; have hsB2 : 2 ≤ sB := by omega
                  obtain ⟨x1, hx1, x2, hx2, hx12⟩ := Finset.one_lt_card.mp (by omega : 1 < sB)
                  exact ⟨cB, hcBH, x1, (mem_filter.mp hx1).1, x2, (mem_filter.mp hx2).1, hx12,
                    (mem_filter.mp hx1).2, (mem_filter.mp hx2).2⟩)
          have hno_B_L : ∀ c ∈ L, ∀ d ∈ L, ¬ B.Adj c d :=
            r10_no_red_edge_in_L_h7 hQ5 hP5 hH7 hDPQ.symm hDQY hDPY hHY hLY hVY hUY hDHL hDHV hDHU hDLV hDLU
              (by omega) hV1 hU1
              (fun q hq y hy => (hRB_Q q hq y hy).symm) (fun p hp y hy => (hRB_P p hp y hy).symm) hnoB hnoR
              (fun y hy => (mem_filter.mp hy).2.2) (fun y hy => (mem_filter.mp hy).2.2) hQ_missH
              (fun y hy => (mem_filter.mp hy).2.2) (fun y hy => (mem_filter.mp hy).2.2)
              (fun y hy => by have := (mem_filter.mp hy).2.1; have := hP_blue_compl y (hLY hy); omega)
              (fun y hy => by have := (mem_filter.mp hy).2.1; have := hP_blue_compl y (hVY hy); omega)
              hL_oneQ ⟨cB, hcBH, bB, (mem_filter.mp hbB).1, (mem_filter.mp hbB).2⟩
              (by
                by_cases hVpos : 0 < Vset.card
                · exact Or.inl (card_pos.mp hVpos)
                · right; have hsR2 : 2 ≤ sR := by omega
                  obtain ⟨x1, hx1, x2, hx2, hx12⟩ := Finset.one_lt_card.mp (by omega : 1 < sR)
                  exact ⟨cR, hcRH, x1, (mem_filter.mp hx1).1, x2, (mem_filter.mp hx2).1, hx12,
                    (mem_filter.mp hx1).2, (mem_filter.mp hx2).2⟩)
          have hNG_L0 : edgeCountIn NG L = 0 := by
            have hord : orderedEdgesIn NG L = 0 := by
              rw [orderedEdgesIn, card_eq_zero, eq_empty_iff_forall_notMem]
              intro ⟨c, d⟩ hcd; obtain ⟨hm, hadj⟩ := mem_filter.mp hcd; obtain ⟨hc, hd⟩ := mem_product.mp hm
              rcases hadj with hR | hB
              · exact hno_R_L c hc d hd hR
              · exact hno_B_L c hc d hd hB
            have := two_mul_edgeCountIn NG L; omega
          rw [hNG_L0] at hNG_bound
          have hUcases : U.card = 0 ∨ U.card = 1 := by omega
          have hVcases : Vset.card = 0 ∨ Vset.card = 1 := by omega
          rcases hUcases with hU0 | hU1' <;> rcases hVcases with hV0 | hV1'
          all_goals
            try rw [hU0] at hNG_bound hsum13
            try rw [hU1'] at hNG_bound hsum13
            try rw [hV0] at hNG_bound hsum13
            try rw [hV1'] at hNG_bound hsum13
            omega

/-- Helper for §4.2.2: if EVERY `7`-subset choice `F : P → Finset Y` of red neighbours on `P`
    (`|P| = 5`) is a two-wing split, then the FULL red neighbourhood of each row in `P` is already
    exact on those two wings (`host_R10_split_wings` applies directly)! -/
private lemma host_R10_all_split_finish [Fintype V] [DecidableEq V]
    {R B G : SimpleGraph V} [DecidableRel R.Adj] [DecidableRel B.Adj] [DecidableRel G.Adj]
    (hcov : ∀ u v, u ≠ v → R.Adj u v ∨ B.Adj u v ∨ G.Adj u v)
    (hRB : Disjoint R B)
    {Rows P Y : Finset V} (hRows : Rows.card = 10) (hPsub : P ⊆ Rows) (hP5 : P.card = 5) (hY13 : Y.card = 13)
    (hdisj : Disjoint Rows Y)
    (hRB_cross : ∀ r ∈ Rows, ∀ y ∈ Y, R.Adj r y ∨ B.Adj r y)
    (hP_maj : ∀ p ∈ P, 7 ≤ (Y.filter fun y => R.Adj p y).card)
    (hall_split : ∀ (F : P → Finset Y), (∀ p : P, (F p).card = 7) → (∀ p y, y ∈ F p → R.Adj p.1 y.1) →
      ∃ (Y1 Y2 : Finset Y) (z : Y) (X1 X2 : Finset P),
        Y1.card = 6 ∧ Y2.card = 6 ∧ Disjoint Y1 Y2 ∧ z ∉ Y1 ∧ z ∉ Y2 ∧
        Disjoint X1 X2 ∧ X1 ∪ X2 = univ ∧ X1.Nonempty ∧ X2.Nonempty ∧
        (∀ i ∈ X1, F i = insert z Y1) ∧ (∀ i ∈ X2, F i = insert z Y2)) :
    cycleGraph 12 ⊑ R ∨ cycleGraph 12 ⊑ B ∨ cycleGraph 12 ⊑ G := by
  classical
  have hYne : Y.Nonempty := card_pos.mp (by omega)
  obtain ⟨y_def, hy_def⟩ := hYne
  have hchoice : ∀ p : P, ∃ S : Finset Y, S.card = 7 ∧ ∀ y ∈ S, R.Adj p.1 y.1 := fun p => by
    have hge7 : 7 ≤ ((univ : Finset Y).filter fun y => R.Adj p.1 y.1).card := by
      refine (hP_maj p.1 p.2).trans (card_le_card_of_injOn
        (fun y => if hy : y ∈ Y then ⟨y, hy⟩ else ⟨y_def, hy_def⟩) ?_ ?_)
      · intro y hy; obtain ⟨hyY, hRpy⟩ := mem_filter.mp (mem_coe.mp hy)
        rw [mem_coe]; dsimp only; rw [dite_eq_left hyY]; exact mem_filter.mpr ⟨mem_univ _, hRpy⟩
      · intro y1 hy1 y2 hy2 heq; dsimp only at heq
        rw [dite_eq_left (mem_filter.mp (mem_coe.mp hy1)).1, dite_eq_left (mem_filter.mp (mem_coe.mp hy2)).1] at heq
        exact congrArg Subtype.val heq
    obtain ⟨S, hSsub, hSc⟩ := exists_subset_card_eq hge7
    exact ⟨S, hSc, fun y hy => (mem_filter.mp (hSsub hy)).2⟩
  choose F0 hF0_card hF0_R using hchoice
  obtain ⟨Y1, Y2, z, X1, X2, hY1, hY2, hDY12, hzY1, hzY2, hDX12, hX12un, hX1ne, hX2ne, hX1F, hX2F⟩ :=
    hall_split F0 hF0_card hF0_R
  -- Show that every vertex of `Y` is in `insert z Y1 ∪ Y2`, and no `p ∈ P` has any extra red neighbour!
  have hY_cover : ∀ y : Y, y = z ∨ y ∈ Y1 ∨ y ∈ Y2 := by
    have hcard : (insert z (Y1 ∪ Y2)).card = 13 := by
      rw [card_insert_of_notMem (by simp [hzY1, hzY2]), card_union_of_disjoint hDY12, hY1, hY2]
    have heq : insert z (Y1 ∪ Y2) = univ :=
      eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ, Fintype.card_coe, hY13, hcard])
    intro y
    have hy : y ∈ insert z (Y1 ∪ Y2) := heq.symm ▸ mem_univ y
    rcases mem_insert.mp hy with rfl | h12
    · exact Or.inl rfl
    · rcases mem_union.mp h12 with h1 | h2
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr h2)
  have hsplit_inter : ∀ (F : P → Finset Y), (∀ p : P, (F p).card = 7) → (∀ p y, y ∈ F p → R.Adj p.1 y.1) →
      ∀ p1 p2 : P, (F p1 ∩ F p2).card = 7 ∨ (F p1 ∩ F p2).card = 1 := by
    intro F hFc hFR p1 p2
    obtain ⟨W1, W2, w, A1, A2, hW1, hW2, hDW12, hwW1, hwW2, _, hAun, _, _, hA1, hA2⟩ := hall_split F hFc hFR
    have hp1 : p1 ∈ A1 ∨ p1 ∈ A2 := mem_union.mp (hAun.symm ▸ mem_univ p1)
    have hp2 : p2 ∈ A1 ∨ p2 ∈ A2 := mem_union.mp (hAun.symm ▸ mem_univ p2)
    rcases hp1 with h1 | h1 <;> rcases hp2 with h2 | h2
    · left; rw [hA1 p1 h1, hA1 p2 h2, inter_self, card_insert_of_notMem hwW1, hW1]
    · right; rw [hA1 p1 h1, hA2 p2 h2]
      have heq : insert w W1 ∩ insert w W2 = {w} := by
        ext y; simp only [mem_inter, mem_insert, mem_singleton]
        constructor
        · rintro ⟨hyw | hy1, hyw2 | hy2⟩
          · exact hyw
          · exact hyw
          · exact hyw2
          · exact (Finset.disjoint_left.mp hDW12 hy1 hy2).elim
        · rintro rfl; exact ⟨Or.inl rfl, Or.inl rfl⟩
      rw [heq, card_singleton]
    · right; rw [hA2 p1 h1, hA1 p2 h2]
      have heq : insert w W2 ∩ insert w W1 = {w} := by
        ext y; simp only [mem_inter, mem_insert, mem_singleton]
        constructor
        · rintro ⟨hyw | hy2, hyw2 | hy1⟩
          · exact hyw
          · exact hyw
          · exact hyw2
          · exact (Finset.disjoint_left.mp hDW12 hy1 hy2).elim
        · rintro rfl; exact ⟨Or.inl rfl, Or.inl rfl⟩
      rw [heq, card_singleton]
    · left; rw [hA2 p1 h1, hA2 p2 h2, inter_self, card_insert_of_notMem hwW2, hW2]
  have hX1_exact : ∀ p ∈ X1, (Y.filter fun y => R.Adj p.1 y) = insert z.1 (Y1.image Subtype.val) := by
    intro p hp
    ext y; simp only [mem_filter, mem_insert, mem_image]
    constructor
    · rintro ⟨hyY, hRpy⟩
      rcases hY_cover ⟨y, hyY⟩ with h1 | h2 | h3
      · exact Or.inl (congrArg Subtype.val h1)
      · exact Or.inr ⟨⟨y, hyY⟩, h2, rfl⟩
      · -- Extra red neighbour `y_ex = ⟨y, hyY⟩ ∈ Y2`: swap out any `y_drop ∈ Y1` -> intersection `2` with `p2 ∈ X2`!
        exfalso
        obtain ⟨y_drop, hy_drop⟩ := card_pos.mp (by omega : 0 < Y1.card)
        obtain ⟨p2, hp2⟩ := hX2ne
        have hpne : p ≠ p2 := fun h => Finset.disjoint_left.mp hDX12 hp (h ▸ hp2)
        let y_ex : Y := ⟨y, hyY⟩
        let F1 : P → Finset Y := fun q => if q = p then insert y_ex ((F0 p).erase y_drop) else F0 q
        have hF1_card : ∀ q : P, (F1 q).card = 7 := fun q => by
          dsimp only [F1]; split_ifs with hqp
          · subst hqp
            have hmem : y_drop ∈ F0 q := hX1F q hp ▸ mem_insert_of_mem hy_drop
            have hnot : y_ex ∉ (F0 q).erase y_drop := fun h => by
              have hm := erase_subset _ _ h; rw [hX1F q hp] at hm
              rcases mem_insert.mp hm with heq | h1
              · exact hzY2 (heq ▸ h3)
              · exact Finset.disjoint_left.mp hDY12 h1 h3
            rw [card_insert_of_notMem hnot, card_erase_of_mem hmem, hF0_card q]
          · exact hF0_card q
        have hF1_R : ∀ q u, u ∈ F1 q → R.Adj q.1 u.1 := fun q u hu => by
          dsimp only [F1] at hu; split_ifs at hu with hqp
          · subst hqp; rcases mem_insert.mp hu with rfl | h'
            · exact hRpy
            · exact hF0_R q u (erase_subset _ _ h')
          · exact hF0_R q u hu
        have hinter2 : (F1 p ∩ F1 p2).card = 2 := by
          have heq : F1 p ∩ F1 p2 = {z, y_ex} := by
            ext u; simp only [F1, ite_eq_left rfl, ite_eq_right hpne.symm, hX1F p hp, hX2F p2 hp2,
              mem_inter, mem_insert, mem_erase, mem_singleton]
            constructor
            · rintro ⟨huy | ⟨_, huz | hu1⟩, huz2 | hu2⟩
              · exact Or.inr huy
              · exact Or.inr huy
              · exact Or.inl huz
              · exact Or.inl huz
              · exact (hzY1 (huz2 ▸ hu1)).elim
              · exact (Finset.disjoint_left.mp hDY12 hu1 hu2).elim
            · rintro (rfl | rfl)
              · refine ⟨Or.inr ⟨fun h => hzY1 (h ▸ hy_drop), Or.inl rfl⟩, Or.inl rfl⟩
              · exact ⟨Or.inl rfl, Or.inr h3⟩
          have hne_zy : z ≠ y_ex := fun h => hzY2 (h ▸ h3)
          rw [heq, card_pair hne_zy]
        have h71 := hsplit_inter F1 hF1_card hF1_R p p2
        omega
    · rintro (rfl | ⟨u, hu1, rfl⟩)
      · exact ⟨z.2, hF0_R p z (hX1F p hp ▸ mem_insert_self _ _)⟩
      · exact ⟨u.2, hF0_R p u (hX1F p hp ▸ mem_insert_of_mem hu1)⟩
  have hX2_exact : ∀ p ∈ X2, (Y.filter fun y => R.Adj p.1 y) = insert z.1 (Y2.image Subtype.val) := by
    intro p hp
    ext y; simp only [mem_filter, mem_insert, mem_image]
    constructor
    · rintro ⟨hyY, hRpy⟩
      rcases hY_cover ⟨y, hyY⟩ with h1 | h2 | h3
      · exact Or.inl (congrArg Subtype.val h1)
      · exfalso
        obtain ⟨y_drop, hy_drop⟩ := card_pos.mp (by omega : 0 < Y2.card)
        obtain ⟨p1, hp1⟩ := hX1ne
        have hpne : p ≠ p1 := fun h => Finset.disjoint_left.mp hDX12 hp1 (h.symm ▸ hp)
        let y_ex : Y := ⟨y, hyY⟩
        let F1 : P → Finset Y := fun q => if q = p then insert y_ex ((F0 p).erase y_drop) else F0 q
        have hF1_card : ∀ q : P, (F1 q).card = 7 := fun q => by
          dsimp only [F1]; split_ifs with hqp
          · subst hqp
            have hmem : y_drop ∈ F0 q := hX2F q hp ▸ mem_insert_of_mem hy_drop
            have hnot : y_ex ∉ (F0 q).erase y_drop := fun h => by
              have hm := erase_subset _ _ h; rw [hX2F q hp] at hm
              rcases mem_insert.mp hm with heq | h1
              · exact hzY1 (heq ▸ h2)
              · exact Finset.disjoint_left.mp hDY12 h2 h1
            rw [card_insert_of_notMem hnot, card_erase_of_mem hmem, hF0_card q]
          · exact hF0_card q
        have hF1_R : ∀ q u, u ∈ F1 q → R.Adj q.1 u.1 := fun q u hu => by
          dsimp only [F1] at hu; split_ifs at hu with hqp
          · subst hqp; rcases mem_insert.mp hu with rfl | h'
            · exact hRpy
            · exact hF0_R q u (erase_subset _ _ h')
          · exact hF0_R q u hu
        have hinter2 : (F1 p ∩ F1 p1).card = 2 := by
          have heq : F1 p ∩ F1 p1 = {z, y_ex} := by
            ext u; simp only [F1, ite_eq_left rfl, ite_eq_right hpne.symm, hX2F p hp, hX1F p1 hp1,
              mem_inter, mem_insert, mem_erase, mem_singleton]
            constructor
            · rintro ⟨huy | ⟨_, huz | hu2⟩, huz2 | hu1⟩
              · exact Or.inr huy
              · exact Or.inr huy
              · exact Or.inl huz
              · exact Or.inl huz
              · exact (hzY2 (huz2 ▸ hu2)).elim
              · exact (Finset.disjoint_left.mp hDY12 hu1 hu2).elim
            · rintro (rfl | rfl)
              · refine ⟨Or.inr ⟨fun h => hzY2 (h ▸ hy_drop), Or.inl rfl⟩, Or.inl rfl⟩
              · exact ⟨Or.inl rfl, Or.inr h2⟩
          have hne_zy : z ≠ y_ex := fun h => hzY1 (h ▸ h2)
          rw [heq, card_pair hne_zy]
        have h71 := hsplit_inter F1 hF1_card hF1_R p p1
        omega
      · exact Or.inr ⟨⟨y, hyY⟩, h3, rfl⟩
    · rintro (rfl | ⟨u, hu2, rfl⟩)
      · exact ⟨z.2, hF0_R p z (hX2F p hp ▸ mem_insert_self _ _)⟩
      · exact ⟨u.2, hF0_R p u (hX2F p hp ▸ mem_insert_of_mem hu2)⟩
  -- Invoke `host_R10_split_wings` on `A = Y1.image val`, `Bw = Y2.image val`, `z.1`, `X1.image val`, `X2.image val`!
  let A : Finset V := Y1.image Subtype.val
  let Bw : Finset V := Y2.image Subtype.val
  let X1V : Finset V := X1.image Subtype.val
  let X2V : Finset V := X2.image Subtype.val
  refine host_R10_split_wings hcov hRB hRows hY13 hdisj hRB_cross
    (A := A) (Bw := Bw) (z := z.1) (X1 := X1V) (X2 := X2V)
    (by rw [card_image_of_injective _ Subtype.val_injective, hY1])
    (by rw [card_image_of_injective _ Subtype.val_injective, hY2])
    (by rw [Finset.disjoint_left]; intro y h1 h2
        obtain ⟨u1, hu1, rfl⟩ := mem_image.mp h1; obtain ⟨u2, hu2, heq⟩ := mem_image.mp h2
        exact Finset.disjoint_left.mp hDY12 hu1 (Subtype.ext heq ▸ hu2))
    (fun h => by obtain ⟨u, hu, heq⟩ := mem_image.mp h; exact hzY1 (Subtype.ext heq ▸ hu))
    (fun h => by obtain ⟨u, hu, heq⟩ := mem_image.mp h; exact hzY2 (Subtype.ext heq ▸ hu))
    (fun y hy => by obtain ⟨u, _, rfl⟩ := mem_image.mp hy; exact u.2)
    (fun y hy => by obtain ⟨u, _, rfl⟩ := mem_image.mp hy; exact u.2)
    z.2
    (fun x hx => by obtain ⟨u, _, rfl⟩ := mem_image.mp hx; exact hPsub u.2)
    (fun x hx => by obtain ⟨u, _, rfl⟩ := mem_image.mp hx; exact hPsub u.2)
    (by rw [Finset.disjoint_left]; intro x h1 h2
        obtain ⟨u1, hu1, rfl⟩ := mem_image.mp h1; obtain ⟨u2, hu2, heq⟩ := mem_image.mp h2
        exact Finset.disjoint_left.mp hDX12 hu1 (Subtype.ext heq ▸ hu2))
    (by obtain ⟨u, hu⟩ := hX1ne; exact ⟨u.1, mem_image.mpr ⟨u, hu, rfl⟩⟩)
    (by obtain ⟨u, hu⟩ := hX2ne; exact ⟨u.1, mem_image.mpr ⟨u, hu, rfl⟩⟩)
    (by rw [card_image_of_injective _ Subtype.val_injective, card_image_of_injective _ Subtype.val_injective,
            ← card_union_of_disjoint hDX12, hX12un, card_univ, Fintype.card_coe, hP5])
    (fun x hx => by obtain ⟨u, hu, rfl⟩ := mem_image.mp hx; exact hX1_exact u hu)
    (fun x hx => by obtain ⟨u, hu, rfl⟩ := mem_image.mp hx; exact hX2_exact u hu)

/-- Helper for §4.2.2 Case 1: if `6 ≤ P.card` rows have red degree `≥ 7` in `Y`, apply
    `row_lemma_6_13` -> either red `C_{12}` or exact split on 5 rows -> `host_R10_split_wings`! -/
private lemma host_R10_six_majority [Fintype V] [DecidableEq V]
    {R B G : SimpleGraph V} [DecidableRel R.Adj] [DecidableRel B.Adj] [DecidableRel G.Adj]
    (hcov : ∀ u v, u ≠ v → R.Adj u v ∨ B.Adj u v ∨ G.Adj u v)
    (hRB : Disjoint R B)
    {Rows P Y : Finset V} (hRows : Rows.card = 10) (hPsub : P ⊆ Rows) (hP6 : P.card = 6) (hY13 : Y.card = 13)
    (hdisj : Disjoint Rows Y)
    (hRB_cross : ∀ r ∈ Rows, ∀ y ∈ Y, R.Adj r y ∨ B.Adj r y)
    (hP_maj : ∀ p ∈ P, 7 ≤ (Y.filter fun y => R.Adj p y).card) :
    cycleGraph 12 ⊑ R ∨ cycleGraph 12 ⊑ B ∨ cycleGraph 12 ⊑ G := by
  classical
  have hPcard : Fintype.card P = 6 := Fintype.card_coe P ▸ hP6
  have hYcard : Fintype.card Y = 13 := Fintype.card_coe Y ▸ hY13
  have hdeg7 : ∀ p : P, 7 ≤ (univ.filter fun y : Y => R.Adj p.1 y.1).card := fun p => by
    obtain ⟨y_def, hy_def⟩ := card_pos.mp (by omega : 0 < Y.card)
    refine (hP_maj p.1 p.2).trans (card_le_card_of_injOn
      (fun y => if hy : y ∈ Y then ⟨y, hy⟩ else ⟨y_def, hy_def⟩) ?_ ?_)
    · intro y hy; obtain ⟨hyY, hRpy⟩ := mem_filter.mp (mem_coe.mp hy)
      rw [mem_coe]; dsimp only; rw [dite_eq_left hyY]; exact mem_filter.mpr ⟨mem_univ _, hRpy⟩
    · intro y1 hy1 y2 hy2 heq; dsimp only at heq
      rw [dite_eq_left (mem_filter.mp (mem_coe.mp hy1)).1, dite_eq_left (mem_filter.mp (mem_coe.mp hy2)).1] at heq
      exact congrArg Subtype.val heq
  by_cases hcyc : HasBipCycle (fun (p : P) (y : Y) => R.Adj p.1 y.1) 6
  · exact Or.inl (bip_cycle_to_cycleGraph (by decide) (hdisj.mono hPsub Subset.rfl) hcyc)
  · obtain ⟨Y1, Y2, z, X1, X2, hY1, hY2, hDY12, hzY1, hzY2, hDX12, hX12un, hX1ne, hX2ne, hX1R, hX2R⟩ :=
      row_lemma_6_13 hPcard hYcard (fun (p : P) (y : Y) => R.Adj p.1 y.1) hdeg7 hcyc
    -- Trim `X1 ∪ X2` (card 6) to card 5 keeping both parts nonempty!
    have hsum6 : X1.card + X2.card = 6 := by rw [← card_union_of_disjoint hDX12, hX12un, card_univ, hPcard]
    obtain ⟨X1', X2', hX1'sub, hX2'sub, hX1'ne, hX2'ne, hsum5⟩ :
        ∃ X1' X2' : Finset P, X1' ⊆ X1 ∧ X2' ⊆ X2 ∧ X1'.Nonempty ∧ X2'.Nonempty ∧ X1'.card + X2'.card = 5 := by
      by_cases h1ge2 : 2 ≤ X1.card
      · obtain ⟨x0, hx0⟩ := hX1ne
        exact ⟨X1.erase x0, X2, erase_subset _ _, Subset.rfl, card_pos.mp (by rw [card_erase_of_mem hx0]; omega),
          hX2ne, by rw [card_erase_of_mem hx0]; omega⟩
      · obtain ⟨x0, hx0⟩ := hX2ne
        have h2ge2 : 2 ≤ X2.card := by have := card_pos.mpr hX1ne; omega
        exact ⟨X1, X2.erase x0, Subset.rfl, erase_subset _ _, hX1ne,
          card_pos.mp (by rw [card_erase_of_mem hx0]; omega), by rw [card_erase_of_mem hx0]; omega⟩
    let A : Finset V := Y1.image Subtype.val
    let Bw : Finset V := Y2.image Subtype.val
    let X1V : Finset V := X1'.image Subtype.val
    let X2V : Finset V := X2'.image Subtype.val
    have hX_exact : ∀ (S : Finset Y) (p : P), (univ.filter fun y : Y => R.Adj p.1 y.1) = insert z S →
        (Y.filter fun y => R.Adj p.1 y) = insert z.1 (S.image Subtype.val) := by
      intro S p heq; ext y; simp only [mem_filter, mem_insert, mem_image]
      constructor
      · rintro ⟨hyY, hR⟩
        have hm : (⟨y, hyY⟩ : Y) ∈ insert z S := heq ▸ mem_filter.mpr ⟨mem_univ _, hR⟩
        rcases mem_insert.mp hm with h1 | h2
        · exact Or.inl (congrArg Subtype.val h1)
        · exact Or.inr ⟨⟨y, hyY⟩, h2, rfl⟩
      · rintro (rfl | ⟨u, hu, rfl⟩)
        · have hm : z ∈ univ.filter fun y : Y => R.Adj p.1 y.1 := heq.symm ▸ mem_insert_self _ _
          exact ⟨z.2, (mem_filter.mp hm).2⟩
        · have hm : u ∈ univ.filter fun y : Y => R.Adj p.1 y.1 := heq.symm ▸ mem_insert_of_mem hu
          exact ⟨u.2, (mem_filter.mp hm).2⟩
    refine host_R10_split_wings hcov hRB hRows hY13 hdisj hRB_cross
      (A := A) (Bw := Bw) (z := z.1) (X1 := X1V) (X2 := X2V)
      (by rw [card_image_of_injective _ Subtype.val_injective, hY1])
      (by rw [card_image_of_injective _ Subtype.val_injective, hY2])
      (by rw [Finset.disjoint_left]; intro y h1 h2
          obtain ⟨u1, hu1, rfl⟩ := mem_image.mp h1; obtain ⟨u2, hu2, heq⟩ := mem_image.mp h2
          exact Finset.disjoint_left.mp hDY12 hu1 (Subtype.ext heq ▸ hu2))
      (fun h => by obtain ⟨u, hu, heq⟩ := mem_image.mp h; exact hzY1 (Subtype.ext heq ▸ hu))
      (fun h => by obtain ⟨u, hu, heq⟩ := mem_image.mp h; exact hzY2 (Subtype.ext heq ▸ hu))
      (fun y hy => by obtain ⟨u, _, rfl⟩ := mem_image.mp hy; exact u.2)
      (fun y hy => by obtain ⟨u, _, rfl⟩ := mem_image.mp hy; exact u.2)
      z.2
      (fun x hx => by obtain ⟨u, _, rfl⟩ := mem_image.mp hx; exact hPsub u.2)
      (fun x hx => by obtain ⟨u, _, rfl⟩ := mem_image.mp hx; exact hPsub u.2)
      (by rw [Finset.disjoint_left]; intro x h1 h2
          obtain ⟨u1, hu1, rfl⟩ := mem_image.mp h1; obtain ⟨u2, hu2, heq⟩ := mem_image.mp h2
          exact Finset.disjoint_left.mp (hDX12.mono hX1'sub hX2'sub) hu1 (Subtype.ext heq ▸ hu2))
      (by obtain ⟨u, hu⟩ := hX1'ne; exact ⟨u.1, mem_image.mpr ⟨u, hu, rfl⟩⟩)
      (by obtain ⟨u, hu⟩ := hX2'ne; exact ⟨u.1, mem_image.mpr ⟨u, hu, rfl⟩⟩)
      (by rw [card_image_of_injective _ Subtype.val_injective, card_image_of_injective _ Subtype.val_injective, hsum5])
      (fun x hx => by obtain ⟨u, hu, rfl⟩ := mem_image.mp hx; exact hX_exact Y1 u (hX1R u (hX1'sub hu)))
      (fun x hx => by obtain ⟨u, hu, rfl⟩ := mem_image.mp hx; exact hX_exact Y2 u (hX2R u (hX2'sub hu)))

/-- **Unconditional Ten-Row Substitution `R10` (Paper §4.2, Theorem 2):**
    Given `10` rows complete in `R ∪ B` to `13` labels carrying at most `54` green edges
    (equivalently at least `24` nongreen internal pairs), one of `R`, `B`, or `G` contains `C_{12}`. -/
theorem host_R10 [Fintype V] [DecidableEq V] {R B G : SimpleGraph V}
    [DecidableRel R.Adj] [DecidableRel B.Adj] [DecidableRel G.Adj]
    (hcov : ∀ u v, u ≠ v → R.Adj u v ∨ B.Adj u v ∨ G.Adj u v)
    (hRB : Disjoint R B)
    {Rows Y : Finset V} (hRows : Rows.card = 10) (hY : Y.card = 13) (hdisj : Disjoint Rows Y)
    (hRB_cross : ∀ r ∈ Rows, ∀ y ∈ Y, R.Adj r y ∨ B.Adj r y)
    (hG : edgeCountIn G Y ≤ 54) :
    cycleGraph 12 ⊑ R ∨ cycleGraph 12 ⊑ B ∨ cycleGraph 12 ⊑ G := by
  classical
  let P := Rows.filter fun r => 7 ≤ (Y.filter fun y => R.Adj r y).card
  let Q := Rows \ P
  have hPsub : P ⊆ Rows := filter_subset _ _
  have hQsub : Q ⊆ Rows := sdiff_subset
  have hDPQ : Disjoint P Q := disjoint_sdiff
  have hPQ_card : P.card + Q.card = 10 := by rw [card_sdiff_of_subset hPsub, hRows]; have := card_le_card hPsub; omega
  have hP_maj : ∀ p ∈ P, 7 ≤ (Y.filter fun y => R.Adj p y).card := fun p hp => (mem_filter.mp hp).2
  have hQ_maj : ∀ q ∈ Q, 7 ≤ (Y.filter fun y => B.Adj q y).card := fun q hq => by
    have hqR := (mem_sdiff.mp hq).1
    have hnot : ¬ 7 ≤ (Y.filter fun y => R.Adj q y).card := fun h => (mem_sdiff.mp hq).2 (mem_filter.mpr ⟨hqR, h⟩)
    have htot := Finset.card_filter_add_card_filter_not (s := Y) (p := fun y => R.Adj q y)
    have hsub : Y.filter (fun y => ¬ R.Adj q y) ⊆ Y.filter (fun y => B.Adj q y) := fun y hy =>
      mem_filter.mpr ⟨(mem_filter.mp hy).1, (hRB_cross q hqR y (mem_filter.mp hy).1).resolve_left (mem_filter.mp hy).2⟩
    have := card_le_card hsub; omega
  by_cases hP6 : 6 ≤ P.card
  · obtain ⟨P6, hP6sub, hP6c⟩ := exists_subset_card_eq hP6
    exact host_R10_six_majority hcov hRB hRows (hP6sub.trans hPsub) hP6c hY hdisj hRB_cross (fun p hp => hP_maj p (hP6sub hp))
  · by_cases hQ6 : 6 ≤ Q.card
    · obtain ⟨Q6, hQ6sub, hQ6c⟩ := exists_subset_card_eq hQ6
      rcases host_R10_six_majority (R := B) (B := R) (G := G)
        (fun u v hne => by rcases hcov u v hne with hR | hB | hG' <;> [exact Or.inr (Or.inl hR); exact Or.inl hB; exact Or.inr (Or.inr hG')])
        hRB.symm hRows (hQ6sub.trans hQsub) hQ6c hY hdisj
        (fun r hr y hy => (hRB_cross r hr y hy).symm) (fun q hq => hQ_maj q (hQ6sub hq))
        with hB | hR | hG'
      · exact Or.inr (Or.inl hB)
      · exact Or.inl hR
      · exact Or.inr (Or.inr hG')
    · -- Balanced `5 + 5` case (`P.card = 5`, `Q.card = 5`)!
      have hP5 : P.card = 5 := by omega
      have hQ5 : Q.card = 5 := by omega
      by_cases hR_nonsplit : ∃ (FP : P → Finset Y), (∀ p : P, (FP p).card = 7) ∧ (∀ p y, y ∈ FP p → R.Adj p.1 y.1) ∧
          ¬ ∃ (Y1 Y2 : Finset Y) (z : Y) (X1 X2 : Finset P),
            Y1.card = 6 ∧ Y2.card = 6 ∧ Disjoint Y1 Y2 ∧ z ∉ Y1 ∧ z ∉ Y2 ∧
            Disjoint X1 X2 ∧ X1 ∪ X2 = univ ∧ X1.Nonempty ∧ X2.Nonempty ∧
            (∀ i ∈ X1, FP i = insert z Y1) ∧ (∀ i ∈ X2, FP i = insert z Y2)
      · by_cases hB_nonsplit : ∃ (FQ : Q → Finset Y), (∀ q : Q, (FQ q).card = 7) ∧ (∀ q y, y ∈ FQ q → B.Adj q.1 y.1) ∧
            ¬ ∃ (Y1 Y2 : Finset Y) (z : Y) (X1 X2 : Finset Q),
              Y1.card = 6 ∧ Y2.card = 6 ∧ Disjoint Y1 Y2 ∧ z ∉ Y1 ∧ z ∉ Y2 ∧
              Disjoint X1 X2 ∧ X1 ∪ X2 = univ ∧ X1.Nonempty ∧ X2.Nonempty ∧
              (∀ i ∈ X1, FQ i = insert z Y1) ∧ (∀ i ∈ X2, FQ i = insert z Y2)
        · -- Both `P` and `Q` have nonsplit 7-subset choices -> `host_R10_nonsplit_ten_path` + `host_R10_internal_count`!
          by_contra hno
          have hnoR : ¬ cycleGraph 12 ⊑ R := fun h => hno (Or.inl h)
          have hnoB : ¬ cycleGraph 12 ⊑ B := fun h => hno (Or.inr (Or.inl h))
          obtain ⟨FP, hFP7, hFPR, hFPns⟩ := hR_nonsplit
          obtain ⟨FQ, hFQ7, hFQB, hFQns⟩ := hB_nonsplit
          have hQ_ten := host_R10_nonsplit_ten_path hP5 hQ5 hY hDPQ (hdisj.mono hPsub Subset.rfl) (hdisj.mono hQsub Subset.rfl)
            (fun q hq y hy => hRB_cross q (hQsub hq) y hy) hnoR FP hFP7 hFPR hFPns
          have hP_ten := host_R10_nonsplit_ten_path (R := B) (B := R) hQ5 hP5 hY hDPQ.symm (hdisj.mono hQsub Subset.rfl) (hdisj.mono hPsub Subset.rfl)
            (fun p hp y hy => (hRB_cross p (hPsub hp) y hy).symm) hnoB FQ hFQ7 hFQB hFQns
          exact hno (host_R10_internal_count hcov hRB hP5 hQ5 hY hDPQ (hdisj.mono hPsub Subset.rfl) (hdisj.mono hQsub Subset.rfl)
            (fun p hp y hy => hRB_cross p (hPsub hp) y hy) (fun q hq y hy => hRB_cross q (hQsub hq) y hy)
            hP_maj hQ_maj hG hP_ten hQ_ten)
        · push Not at hB_nonsplit
          rcases host_R10_all_split_finish (R := B) (B := R) (G := G)
            (fun u v hne => by rcases hcov u v hne with hR | hB | hG' <;> [exact Or.inr (Or.inl hR); exact Or.inl hB; exact Or.inr (Or.inr hG')])
            hRB.symm hRows hQsub hQ5 hY hdisj
            (fun r hr y hy => (hRB_cross r hr y hy).symm) hQ_maj hB_nonsplit with hB | hR | hG'
          · exact Or.inr (Or.inl hB)
          · exact Or.inl hR
          · exact Or.inr (Or.inr hG')
      · push Not at hR_nonsplit
        exact host_R10_all_split_finish hcov hRB hRows hPsub hP5 hY hdisj hRB_cross hP_maj hR_nonsplit

end R10InternalCount

end C1
