module

public import CycleProofs.C12Common
public import CycleProofs.C12HostR9
public import CycleProofs.C12HostR10Base

@[expose] public section

/-!
# C12HostOneHole: Nine Rows with at Most One Missing Incidence (§6)

Proves `C1.host_NineRowOneHole` (Section 6, including the
large-set repair in §6.7) completely analytically with zero finite search tables:
Given disjoint `Rows` (`|Rows| = 9`) and `Y` (`|Y| = 14`) with every pair in `Y` covered by
`R ∪ B ∪ G`, `Disjoint R B`, at most one missing `(R ∪ B)` incidence in `Rows × Y`, and
`edgeCountIn G Y <= 56` (at least 35 nongreen pairs in `Y`), one of `R`, `B`, or `G` contains
a `cycleGraph 12`.
-/

open SimpleGraph Finset

namespace C1

noncomputable section
open scoped Classical

/-! ## Section 1: One-Hole Quartet, Linear Forest, and Red/Blue Path Tools (§6.1) -/

section OneHoleTools

variable {V : Type*} [DecidableEq V]

omit [DecidableEq V] in
/-- Extract a designated faulty position `(f0, z0) ∈ Rows × Y` covering the at most one hole. -/
private lemma oh_exists_fault {R B : SimpleGraph V} {Rows Y : Finset V}
    (hRows : Rows.Nonempty) (hY : Y.Nonempty)
    (hholes : ((Rows ×ˢ Y).filter fun p => ¬ R.Adj p.1 p.2 ∧ ¬ B.Adj p.1 p.2).card ≤ 1) :
    ∃ f0 ∈ Rows, ∃ z0 ∈ Y,
      ∀ r ∈ Rows, ∀ y ∈ Y, ¬ R.Adj r y → ¬ B.Adj r y → r = f0 ∧ y = z0 := by
  let H := (Rows ×ˢ Y).filter fun p => ¬ R.Adj p.1 p.2 ∧ ¬ B.Adj p.1 p.2
  have hHle : H.card ≤ 1 := hholes
  by_cases h0 : H.card = 0
  · obtain ⟨f0, hf0⟩ := hRows; obtain ⟨z0, hz0⟩ := hY
    refine ⟨f0, hf0, z0, hz0, fun r hr y hy hnr hnb => ?_⟩
    exfalso
    have hm : (r, y) ∈ H := mem_filter.mpr ⟨mem_product.mpr ⟨hr, hy⟩, hnr, hnb⟩
    rw [card_eq_zero.mp h0] at hm; exact notMem_empty _ hm
  · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp (by omega : H.card = 1)
    have hpH : p ∈ H := hp ▸ mem_singleton_self p
    refine ⟨p.1, (mem_product.mp (mem_filter.mp hpH).1).1,
      p.2, (mem_product.mp (mem_filter.mp hpH).1).2, fun r hr y hy hnr hnb => ?_⟩
    have hm : (r, y) ∈ H := mem_filter.mpr ⟨mem_product.mpr ⟨hr, hy⟩, hnr, hnb⟩
    rw [hp, mem_singleton] at hm
    exact Prod.mk.inj hm

omit [DecidableEq V] in
/-- Any bipartite relation on `S × T` with no two vertex-disjoint edges is empty or a star. -/
private lemma oh_bip_no_two_disj_is_star {S T : Finset V} {Adj : V → V → Prop}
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
    refine Or.inr (Or.inr ⟨t0, ht0, fun t ht htt0 s hs' hst => ?_⟩)
    by_cases hss0 : s = s0
    · rw [hss0] at hst; exact hnd s0 hs0 s1 hs1 hs10.symm t ht t0 ht0 htt0 ⟨hst, h1⟩
    · exact hnd s0 hs0 s hs' (Ne.symm hss0) t0 ht0 t ht htt0.symm ⟨h0, hst⟩
  · push Not at hs
    exact Or.inr (Or.inl ⟨s0, hs0, fun s hsm hne t ht => hs s hsm hne t ht⟩)

private def ohVec4 {α : Type*} (a0 a1 a2 a3 : α) : Fin 4 → α
  | ⟨0, _⟩ => a0 | ⟨1, _⟩ => a1 | ⟨2, _⟩ => a2 | ⟨3, _⟩ => a3

private def ohVec5 {α : Type*} (a0 a1 a2 a3 a4 : α) : Fin 5 → α
  | ⟨0, _⟩ => a0 | ⟨1, _⟩ => a1 | ⟨2, _⟩ => a2 | ⟨3, _⟩ => a3 | ⟨4, _⟩ => a4

private def ohVec6 {α : Type*} (a0 a1 a2 a3 a4 a5 : α) : Fin 6 → α
  | ⟨0, _⟩ => a0 | ⟨1, _⟩ => a1 | ⟨2, _⟩ => a2 | ⟨3, _⟩ => a3 | ⟨4, _⟩ => a4 | ⟨5, _⟩ => a5

private def ohVec7 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 : α) : Fin 7 → α
  | ⟨0, _⟩ => a0 | ⟨1, _⟩ => a1 | ⟨2, _⟩ => a2 | ⟨3, _⟩ => a3
  | ⟨4, _⟩ => a4 | ⟨5, _⟩ => a5 | ⟨6, _⟩ => a6

private lemma oh_inj7 {α : Type*} {a0 a1 a2 a3 a4 a5 a6 : α}
    (h01 : a0 ≠ a1) (h02 : a0 ≠ a2) (h03 : a0 ≠ a3) (h04 : a0 ≠ a4) (h05 : a0 ≠ a5) (h06 : a0 ≠ a6)
    (h12 : a1 ≠ a2) (h13 : a1 ≠ a3) (h14 : a1 ≠ a4) (h15 : a1 ≠ a5) (h16 : a1 ≠ a6)
    (h23 : a2 ≠ a3) (h24 : a2 ≠ a4) (h25 : a2 ≠ a5) (h26 : a2 ≠ a6)
    (h34 : a3 ≠ a4) (h35 : a3 ≠ a5) (h36 : a3 ≠ a6)
    (h45 : a4 ≠ a5) (h46 : a4 ≠ a6) (h56 : a5 ≠ a6) :
    Function.Injective (ohVec7 a0 a1 a2 a3 a4 a5 a6) := by
  intro i j h; fin_cases i <;> fin_cases j <;> simp only [ohVec7] at h <;>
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

private lemma oh_inj4 {α : Type*} {a0 a1 a2 a3 : α}
    (h01 : a0 ≠ a1) (h02 : a0 ≠ a2) (h03 : a0 ≠ a3)
    (h12 : a1 ≠ a2) (h13 : a1 ≠ a3) (h23 : a2 ≠ a3) :
    Function.Injective (ohVec4 a0 a1 a2 a3) := by
  intro i j h; fin_cases i <;> fin_cases j <;> simp only [ohVec4] at h <;>
    first | rfl | exact (h01 h).elim | exact (h01 h.symm).elim |
      exact (h02 h).elim | exact (h02 h.symm).elim |
      exact (h03 h).elim | exact (h03 h.symm).elim |
      exact (h12 h).elim | exact (h12 h.symm).elim |
      exact (h13 h).elim | exact (h13 h.symm).elim |
      exact (h23 h).elim | exact (h23 h.symm).elim

/-- Three-color edge sum identity on a finite set `S`. -/
private lemma oh_three_color_edge_sum {R B G : SimpleGraph V}
    (hRB : Disjoint R B) (hRG : Disjoint R G) (hBG : Disjoint B G)
    {S : Finset V} (hcov : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → R.Adj x y ∨ B.Adj x y ∨ G.Adj x y) :
    2 * (edgeCountIn R S + edgeCountIn B S + edgeCountIn G S) = S.card * (S.card - 1) := by
  have h1 := two_mul_edgeCountIn R S
  have h2 := two_mul_edgeCountIn B S
  have h3 := two_mul_edgeCountIn G S
  let ER := (S ×ˢ S).filter fun p => R.Adj p.1 p.2
  let EB := (S ×ˢ S).filter fun p => B.Adj p.1 p.2
  let EG := (S ×ˢ S).filter fun p => G.Adj p.1 p.2
  have hdRB : Disjoint ER EB := Finset.disjoint_left.mpr fun p h1 h2 =>
    SimpleGraph.disjoint_left.mp hRB p.1 p.2 (mem_filter.mp h1).2 (mem_filter.mp h2).2
  have hdRG : Disjoint ER EG := Finset.disjoint_left.mpr fun p h1 h2 =>
    SimpleGraph.disjoint_left.mp hRG p.1 p.2 (mem_filter.mp h1).2 (mem_filter.mp h2).2
  have hdBG : Disjoint EB EG := Finset.disjoint_left.mpr fun p h1 h2 =>
    SimpleGraph.disjoint_left.mp hBG p.1 p.2 (mem_filter.mp h1).2 (mem_filter.mp h2).2
  have hun : ER ∪ (EB ∪ EG) = S.offDiag := by
    ext ⟨x, y⟩; simp only [ER, EB, EG, mem_union, mem_filter, mem_product, mem_offDiag]
    constructor
    · rintro (⟨⟨hx, hy⟩, h⟩ | (⟨⟨hx, hy⟩, h⟩ | ⟨⟨hx, hy⟩, h⟩)) <;> exact ⟨hx, hy, h.ne⟩
    · rintro ⟨hx, hy, hne⟩
      rcases hcov x hx y hy hne with h | h | h
      · exact Or.inl ⟨⟨hx, hy⟩, h⟩
      · exact Or.inr (Or.inl ⟨⟨hx, hy⟩, h⟩)
      · exact Or.inr (Or.inr ⟨⟨hx, hy⟩, h⟩)
  have hc := congrArg Finset.card hun
  rw [card_union_of_disjoint (disjoint_union_right.mpr ⟨hdRB, hdRG⟩),
      card_union_of_disjoint hdBG, offDiag_card] at hc
  change orderedEdgesIn R S + (orderedEdgesIn B S + orderedEdgesIn G S) = S.card * S.card - S.card at hc
  have hsq : S.card * S.card - S.card = S.card * (S.card - 1) := by
    cases S.card with
    | zero => simp
    | succ n => simp [Nat.mul_succ, Nat.succ_mul]
  omega

/-- Build a Hamiltonian cycle on `(Option P) × L` whenever `K` is complete on `(some P) × L`
    and `K none y0`, `K none y1` for distinct `y0, y1 ∈ L`. -/
private lemma oh_one_dummy_complete_has_cycle {α β : Type*} [DecidableEq α] [DecidableEq β]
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
      have := congrArg Fin.val (eL.injective (Subtype.ext hv)); dsimp only at this; exact Fin.ext this
  · intro i; have hi := i.isLt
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

/-- **§6.1 Blue Quartet 8-Path (allowing one row missing `<= 2`):**
    On 5 labels `S` against 4 rows `Q`, if `q3 ∈ Q` misses `<= 2`, all `q ∈ Q \ {q3}` miss `<= 1`,
    and every `y ∈ S` sees `>= 2` of `Q` in `B`, then ANY `u ≠ v ∈ S` have a blue 8-path via `Q`. -/
private lemma oh_blue_quartet_eight_path {B : SimpleGraph V} {Q S : Finset V}
    (hQ : Q.card = 4) (hS : S.card = 5)
    {q3 : V} (hq3 : q3 ∈ Q)
    (hQord : ∀ q ∈ Q, q ≠ q3 → (S.filter fun y => ¬ B.Adj q y).card ≤ 1)
    (hq3m : (S.filter fun y => ¬ B.Adj q3 y).card ≤ 2)
    (hSdeg : ∀ y ∈ S, 2 ≤ (Q.filter (B.Adj y)).card)
    {u v : V} (hu : u ∈ S) (hv : v ∈ S) (huv : u ≠ v) :
    HasBipPath (fun (q : Q) (y : S) => B.Adj q.1 y.1) 4 ⟨u, hu⟩ ⟨v, hv⟩ := by
  let R' : Option Q → S → Prop := fun a b =>
    match a with
    | none => b.1 = u ∨ b.1 = v
    | some q => B.Adj q.1 b.1
  have hcyc : HasBipCycle R' 5 := by
    by_contra hno
    have hcardA : Fintype.card (Option Q) = 5 := by rw [Fintype.card_option, Fintype.card_coe, hQ]
    have hcardB : Fintype.card S = 5 := by rw [Fintype.card_coe, hS]
    obtain ⟨K, hRK, hnoK, hcl⟩ := exists_maximal_bip_no_cycle (k := 5) (by decide) hcardA hcardB R' hno
    have hdeg_y2 : ∀ y : S, 2 ≤ (univ.filter fun a : Option Q => K a y).card := fun y =>
      (hSdeg y.1 y.2).trans (card_le_card_of_injOn (fun q => if hq : q ∈ Q then some ⟨q, hq⟩ else none)
        (fun q hq => by
          obtain ⟨hqQ, hBq⟩ := mem_filter.mp (mem_coe.mp hq)
          rw [mem_coe]; dsimp only; rw [dite_eq_left hqQ]
          exact mem_filter.mpr ⟨mem_univ _, hRK (some ⟨q, hqQ⟩) y hBq.symm⟩)
        (fun q1 hq1 q2 hq2 hEq => by
          dsimp only at hEq
          rw [dite_eq_left (mem_filter.mp (mem_coe.mp hq1)).1, dite_eq_left (mem_filter.mp (mem_coe.mp hq2)).1] at hEq
          exact congrArg Subtype.val (Option.some.inj hEq)))
    have hdeg_q : ∀ q : Q, (S.filter (B.Adj q.1)).card ≤ (univ.filter (K (some q))).card := fun q =>
      card_le_card_of_injOn (fun y => if hy : y ∈ S then ⟨y, hy⟩ else ⟨u, hu⟩)
        (fun y hy => by
          obtain ⟨hyS, hBy⟩ := mem_filter.mp (mem_coe.mp hy)
          rw [mem_coe]; dsimp only; rw [dite_eq_left hyS]
          exact mem_filter.mpr ⟨mem_univ _, hRK (some q) ⟨y, hyS⟩ hBy⟩)
        (fun y1 hy1 y2 hy2 hEq => by
          dsimp only at hEq
          rw [dite_eq_left (mem_filter.mp (mem_coe.mp hy1)).1, dite_eq_left (mem_filter.mp (mem_coe.mp hy2)).1] at hEq
          exact congrArg Subtype.val hEq)
    -- Step 1: Fill all ordinary rows `q ≠ q3` (`4 + 2 = 6`)!
    have hord_full : ∀ (q : Q), q.1 ≠ q3 → ∀ y : S, K (some q) y := fun q hne y => by
      by_contra hnot
      have hpart := Finset.card_filter_add_card_filter_not (s := S) (p := B.Adj q.1)
      rw [hS] at hpart
      have hm1 := hQord q.1 q.2 hne
      have hdq := hdeg_q q
      have hdy := hdeg_y2 y
      have hle := hcl (some q) y hnot
      omega
    -- Step 2: Now every `y : S` has degree `>= 3` (from the 3 ordinary rows), so `q3` fills (`3 + 3 = 6`)!
    have hall_some : ∀ (q : Q) (y : S), K (some q) y := fun q y => by
      by_cases hne : q.1 ≠ q3
      · exact hord_full q hne y
      · push Not at hne
        by_contra hnot
        have hpart := Finset.card_filter_add_card_filter_not (s := S) (p := B.Adj q.1)
        rw [hS] at hpart
        have hm2 : (S.filter fun z => ¬ B.Adj q.1 z).card ≤ 2 := hne ▸ hq3m
        have hdq := hdeg_q q
        have hdy3 : 3 ≤ (univ.filter fun a : Option Q => K a y).card := by
          have hcard3 : (Q.erase q3).card = 3 := by rw [card_erase_of_mem hq3, hQ]
          rw [← hcard3]
          refine card_le_card_of_injOn (fun r => if hr : r ∈ Q then some ⟨r, hr⟩ else none) ?_ ?_
          · intro r hr
            have hrQ : r ∈ Q := erase_subset _ _ hr
            have hrne : r ≠ q3 := (mem_erase.mp hr).1
            rw [mem_coe]; dsimp only; rw [dite_eq_left hrQ]
            exact mem_filter.mpr ⟨mem_univ _, hord_full ⟨r, hrQ⟩ hrne y⟩
          · intro r1 hr1 r2 hr2 hEq
            dsimp only at hEq
            rw [dite_eq_left (erase_subset _ _ hr1), dite_eq_left (erase_subset _ _ hr2)] at hEq
            exact congrArg Subtype.val (Option.some.inj hEq)
        have hle := hcl (some q) y hnot
        omega
    exact hnoK (oh_one_dummy_complete_has_cycle (by omega) hQ hS hu hv huv hall_some
      (hRK none ⟨u, hu⟩ (Or.inl rfl)) (hRK none ⟨v, hv⟩ (Or.inr rfl)))
  exact bipPath_of_dummy_cycle (by omega) hQ hS hu hv huv hcyc

/-- **§6.1 Analytic Four-Row Linear Forest Theorem (allowing one row missing `<= 2`):**
    Proves all one-hole four-row linear forest cases analytically with a single
    completely analytic proof (working for any 4 vertex-disjoint blue paths of total length 4!). -/
private lemma oh_four_row_linear_forest_c12 {B : SimpleGraph V} {Q H : Finset V}
    (hQ : Q.card = 4) (_hdisjQH : Disjoint Q H)
    {q3 : V} (hq3 : q3 ∈ Q)
    (hQord : ∀ q ∈ Q, q ≠ q3 → (H.filter fun h => ¬ B.Adj q h).card ≤ 1)
    (hq3m : (H.filter fun h => ¬ B.Adj q3 h).card ≤ 2)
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
  let Q0 : Finset V := Q.erase q3
  have hQ0c : Q0.card = 3 := by rw [card_erase_of_mem hq3, hQ]
  let ordBad (h : V) : Finset V := Q0.filter fun q => ¬ B.Adj q h
  have htot_le2 : ∀ h ∈ H, (ordBad h).card + (if B.Adj q3 h then 0 else 1) ≤ 2 := fun h hh => by
    have hpart := Finset.card_filter_add_card_filter_not (s := Q) (p := fun q => B.Adj q h)
    have hEq : (Q.filter fun q => B.Adj q h) = Q.filter (B.Adj h) := by
      ext q; simp only [mem_filter]; exact ⟨fun ⟨hq, hr⟩ => ⟨hq, hr.symm⟩, fun ⟨hq, hr⟩ => ⟨hq, hr.symm⟩⟩
    rw [hEq, hQ] at hpart
    have htot2 : (Q.filter fun q => ¬ B.Adj q h).card ≤ 2 := by have := hHdeg h hh; omega
    have hsplit : (Q.filter fun q => ¬ B.Adj q h).card = (ordBad h).card + (if B.Adj q3 h then 0 else 1) := by
      have hdisj : Disjoint (ordBad h) (if B.Adj q3 h then ∅ else {q3}) := by
        split_ifs
        · exact disjoint_empty_right _
        · exact disjoint_singleton_right.mpr fun hm => (mem_erase.mp (mem_filter.mp hm).1).1 rfl
      have hun : Q.filter (fun q => ¬ B.Adj q h) = ordBad h ∪ (if B.Adj q3 h then ∅ else {q3}) := by
        ext q; simp only [ordBad, Q0, mem_union, mem_filter, mem_erase]
        split_ifs with h3
        · simp only [notMem_empty, or_false]
          exact ⟨fun ⟨hq, hn⟩ => ⟨⟨fun e => hn (e ▸ h3), hq⟩, hn⟩, fun ⟨⟨_, hq⟩, hn⟩ => ⟨hq, hn⟩⟩
        · simp only [mem_singleton]
          constructor
          · rintro ⟨hq, hn⟩; by_cases e : q = q3; exact Or.inr e; exact Or.inl ⟨⟨e, hq⟩, hn⟩
          · rintro (⟨⟨_, hq⟩, hn⟩ | rfl); exact ⟨hq, hn⟩; exact ⟨hq3, h3⟩
      rw [hun, card_union_of_disjoint hdisj]; split_ifs <;> simp
    omega
  have hord_sum_le3 : ∑ h ∈ H, (ordBad h).card ≤ 3 := by
    calc ∑ h ∈ H, (ordBad h).card
        = ∑ q ∈ Q0, (H.filter fun h => ¬ B.Adj q h).card := by
          simp_rw [ordBad, card_filter]; exact sum_comm
      _ ≤ ∑ _q ∈ Q0, 1 := sum_le_sum fun q hq => hQord q (erase_subset _ _ hq) (mem_erase.mp hq).1
      _ = 3 := by rw [sum_const, smul_eq_mul, hQ0c, mul_one]
  -- For distinct `h1 ≠ h2 ∈ H`, `ordBad h1` and `ordBad h2` are disjoint!
  have hord_disj : ∀ h1 ∈ H, ∀ h2 ∈ H, h1 ≠ h2 → Disjoint (ordBad h1) (ordBad h2) := fun h1 hh1 h2 hh2 h12 => by
    rw [Finset.disjoint_left]; intro q hq1 hq2
    have hsub : ({h1, h2} : Finset V) ⊆ H.filter fun h => ¬ B.Adj q h := fun x hx => by
      simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl
      · exact mem_filter.mpr ⟨hh1, (mem_filter.mp hq1).2⟩
      · exact mem_filter.mpr ⟨hh2, (mem_filter.mp hq2).2⟩
    have hle := card_le_card hsub; rw [card_pair h12] at hle
    have := hQord q (erase_subset _ _ (mem_filter.mp hq1).1) (mem_erase.mp (mem_filter.mp hq1).1).1; omega
  let hd (i : Fin 4) : V := (L i).head (hne i)
  let tl (i : Fin 4) : V := (L i).getLast (hne i)
  have hhd_inj : Function.Injective hd := fun i j hEq => by
    by_contra hne'; exact hpw i j hne' (hd i) (List.head_mem (hne i)) (hEq ▸ List.head_mem (hne j))
  have htl_inj : Function.Injective tl := fun i j hEq => by
    by_contra hne'; exact hpw i j hne' (tl i) (List.getLast_mem (hne i)) (hEq ▸ List.getLast_mem (hne j))
  -- Build a bijection `σ : Fin 4 ≃ Fin 4` so:
  -- (1) `B.Adj q3 (tl (σ 3))` and `B.Adj q3 (hd (σ 0))` (so `q3` bridges gap 3 -> 0),
  -- (2) For each `r ∈ {0, 1, 2}`, `(ordBad (tl (σ r))).card + (ordBad (hd (σ (r+1)))).card <= 2`,
  -- (3) Neither `hd (σ 1)` nor `hd (σ 2)` has `(ordBad _).card = 2` (when singleton).
  have h_ex_perm : ∃ σ : Fin 4 ≃ Fin 4,
      B.Adj q3 (tl (σ 3)) ∧ B.Adj q3 (hd (σ 0)) ∧
      (∀ r : Fin 3, (ordBad (tl (σ ⟨r.val, by omega⟩))).card + (ordBad (hd (σ ⟨r.val + 1, by omega⟩))).card ≤ 2) ∧
      (ordBad (hd (σ 1))).card ≤ 1 ∧ (ordBad (hd (σ 2))).card ≤ 1 := by
    have hq3_good_hd : ∀ S : Finset (Fin 4), 3 ≤ S.card → ∃ i ∈ S, B.Adj q3 (hd i) := fun S hS3 => by
      by_contra hall; push Not at hall
      have hle : S.card ≤ (H.filter fun h => ¬ B.Adj q3 h).card :=
        card_le_card_of_injOn hd (fun i hi => mem_filter.mpr ⟨hhead i, hall i hi⟩) (fun _ _ _ _ h => hhd_inj h)
      omega
    have hq3_good_tl : ∀ S : Finset (Fin 4), 3 ≤ S.card → ∃ i ∈ S, B.Adj q3 (tl i) := fun S hS3 => by
      by_contra hall; push Not at hall
      have hle : S.card ≤ (H.filter fun h => ¬ B.Adj q3 h).card :=
        card_le_card_of_injOn tl (fun i hi => mem_filter.mpr ⟨hlast i, hall i hi⟩) (fun _ _ _ _ h => htl_inj h)
      omega
    have hmk_perm : ∀ (i0 i1 i2 i3 : Fin 4),
        i0 ≠ i1 → i0 ≠ i2 → i0 ≠ i3 → i1 ≠ i2 → i1 ≠ i3 → i2 ≠ i3 →
        ∃ σ : Fin 4 ≃ Fin 4, σ 0 = i0 ∧ σ 1 = i1 ∧ σ 2 = i2 ∧ σ 3 = i3 := by
      intro i0 i1 i2 i3 h01 h02 h03 h12 h13 h23
      let f := ohVec4 i0 i1 i2 i3
      have hf := oh_inj4 h01 h02 h03 h12 h13 h23
      exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf, rfl⟩), rfl, rfl, rfl, rfl⟩
    by_cases hexW : ∃ w ∈ H, (ordBad w).card = 2 ∧ ∃ k : Fin 4, w = hd k ∨ w = tl k
    · obtain ⟨w, hwH, hw2, k, hk_or⟩ := hexW
      have hw_q3 : B.Adj q3 w := by
        have := htot_le2 w hwH; split_ifs at this with h; exact h; omega
      have hother_le1 : ∀ x ∈ H, x ≠ w → (ordBad x).card ≤ 1 := fun x hx hxw => by
        have hsub : ({x, w} : Finset V) ⊆ H := insert_subset hx (singleton_subset_iff.mpr hwH)
        have hle := sum_le_sum_of_subset (f := fun y => (ordBad y).card) hsub
        rw [sum_pair hxw] at hle; omega
      have hat_most_one_pos : ∀ x y : V, x ∈ H → y ∈ H → x ≠ w → y ≠ w → x ≠ y →
          (ordBad x).card = 0 ∨ (ordBad y).card = 0 := fun x y hx hy hxw hyw hxy => by
        by_contra hnot; push Not at hnot
        have hsub : ({x, y, w} : Finset V) ⊆ H :=
          insert_subset hx (insert_subset hy (singleton_subset_iff.mpr hwH))
        have hle := sum_le_sum_of_subset (f := fun z => (ordBad z).card) hsub
        rw [sum_insert (by simp [hxy, hxw]), sum_pair hyw] at hle; omega
      rcases hk_or with hwhd | hwtl
      · -- Subcase B1: `w = hd k`. Put `i0 := k`!
        have hrem3 : (univ.erase k : Finset (Fin 4)).card = 3 := by rw [card_erase_of_mem (mem_univ k), card_univ, Fintype.card_fin]
        obtain ⟨i3, hi3E, hi3_q3⟩ := hq3_good_tl (univ.erase k) (by omega)
        have hk3 : k ≠ i3 := (mem_erase.mp hi3E).1.symm
        have hrem2 : ((univ.erase k).erase i3 : Finset (Fin 4)).card = 2 := by rw [card_erase_of_mem hi3E, hrem3]
        obtain ⟨a, b, hab, hremEq⟩ := card_eq_two.mp hrem2
        have ha_mem : a ∈ (univ.erase k).erase i3 := hremEq.symm ▸ mem_insert_self _ _
        have hb_mem : b ∈ (univ.erase k).erase i3 := hremEq.symm ▸ mem_insert_of_mem (mem_singleton_self _)
        have ha3 : a ≠ i3 := (mem_erase.mp ha_mem).1; have hak : a ≠ k := (mem_erase.mp (erase_subset _ _ ha_mem)).1
        have hb3 : b ≠ i3 := (mem_erase.mp hb_mem).1; have hbk : b ≠ k := (mem_erase.mp (erase_subset _ _ hb_mem)).1
        have hne_w : ∀ j : Fin 4, j ≠ k → hd j ≠ w ∧ tl j ≠ w := fun j hjk =>
          ⟨fun h => hpw j k hjk w (h ▸ List.head_mem (hne j)) (hwhd ▸ List.head_mem (hne k)),
           fun h => hpw j k hjk w (h ▸ List.getLast_mem (hne j)) (hwhd ▸ List.head_mem (hne k))⟩
        have hpair0 : (ordBad (hd a)).card = 0 ∨ (ordBad (hd b)).card = 0 :=
          hat_most_one_pos (hd a) (hd b) (hhead a) (hhead b) (hne_w a hak).1 (hne_w b hbk).1 (fun h => hab (hhd_inj h))
        obtain ⟨i1, i2, h12, h1k, h2k, h13, h23, hi1_0⟩ :
            ∃ i1 i2 : Fin 4, i1 ≠ i2 ∧ i1 ≠ k ∧ i2 ≠ k ∧ i1 ≠ i3 ∧ i2 ≠ i3 ∧ (ordBad (hd i1)).card = 0 := by
          rcases hpair0 with ha0 | hb0
          · exact ⟨a, b, hab, hak, hbk, ha3, hb3, ha0⟩
          · exact ⟨b, a, hab.symm, hbk, hak, hb3, ha3, hb0⟩
        obtain ⟨σ, h0, h1, h2, h3⟩ := hmk_perm k i1 i2 i3 h1k.symm h2k.symm hk3 h12 h13 h23
        refine ⟨σ, h3 ▸ hi3_q3, h0 ▸ hwhd ▸ hw_q3, fun r => ?_, ?_, ?_⟩
        · fin_cases r
          · change (ordBad (tl (σ 0))).card + (ordBad (hd (σ 1))).card ≤ 2
            rw [h0, h1, hi1_0]; have := htot_le2 (tl k) (hlast k); omega
          · change (ordBad (tl (σ 1))).card + (ordBad (hd (σ 2))).card ≤ 2
            rw [h1, h2]; have := hother_le1 (tl i1) (hlast i1) (hne_w i1 h1k).2; have := hother_le1 (hd i2) (hhead i2) (hne_w i2 h2k).1; omega
          · change (ordBad (tl (σ 2))).card + (ordBad (hd (σ 3))).card ≤ 2
            rw [h2, h3]; have := hother_le1 (tl i2) (hlast i2) (hne_w i2 h2k).2; have := hother_le1 (hd i3) (hhead i3) (hne_w i3 hk3.symm).1; omega
        · rw [h1]; exact hother_le1 _ (hhead i1) (hne_w i1 h1k).1
        · rw [h2]; exact hother_le1 _ (hhead i2) (hne_w i2 h2k).1
      · -- Subcase B2: `w = tl k`. If `w = hd k` too, handled above; here assume `w ≠ hd k`!
        by_cases hsame : w = hd k
        · -- Same as Subcase B1!
          have hrem3 : (univ.erase k : Finset (Fin 4)).card = 3 := by rw [card_erase_of_mem (mem_univ k), card_univ, Fintype.card_fin]
          obtain ⟨i3, hi3E, hi3_q3⟩ := hq3_good_tl (univ.erase k) (by omega)
          have hk3 : k ≠ i3 := (mem_erase.mp hi3E).1.symm
          have hrem2 : ((univ.erase k).erase i3 : Finset (Fin 4)).card = 2 := by rw [card_erase_of_mem hi3E, hrem3]
          obtain ⟨a, b, hab, hremEq⟩ := card_eq_two.mp hrem2
          have ha_mem : a ∈ (univ.erase k).erase i3 := hremEq.symm ▸ mem_insert_self _ _
          have hb_mem : b ∈ (univ.erase k).erase i3 := hremEq.symm ▸ mem_insert_of_mem (mem_singleton_self _)
          have ha3 : a ≠ i3 := (mem_erase.mp ha_mem).1; have hak : a ≠ k := (mem_erase.mp (erase_subset _ _ ha_mem)).1
          have hb3 : b ≠ i3 := (mem_erase.mp hb_mem).1; have hbk : b ≠ k := (mem_erase.mp (erase_subset _ _ hb_mem)).1
          have hne_w : ∀ j : Fin 4, j ≠ k → hd j ≠ w ∧ tl j ≠ w := fun j hjk =>
            ⟨fun h => hpw j k hjk w (h ▸ List.head_mem (hne j)) (hsame ▸ List.head_mem (hne k)),
             fun h => hpw j k hjk w (h ▸ List.getLast_mem (hne j)) (hsame ▸ List.head_mem (hne k))⟩
          have hpair0 : (ordBad (hd a)).card = 0 ∨ (ordBad (hd b)).card = 0 :=
            hat_most_one_pos (hd a) (hd b) (hhead a) (hhead b) (hne_w a hak).1 (hne_w b hbk).1 (fun h => hab (hhd_inj h))
          obtain ⟨i1, i2, h12, h1k, h2k, h13, h23, hi1_0⟩ :
              ∃ i1 i2 : Fin 4, i1 ≠ i2 ∧ i1 ≠ k ∧ i2 ≠ k ∧ i1 ≠ i3 ∧ i2 ≠ i3 ∧ (ordBad (hd i1)).card = 0 := by
            rcases hpair0 with ha0 | hb0
            · exact ⟨a, b, hab, hak, hbk, ha3, hb3, ha0⟩
            · exact ⟨b, a, hab.symm, hbk, hak, hb3, ha3, hb0⟩
          obtain ⟨σ, h0, h1, h2, h3⟩ := hmk_perm k i1 i2 i3 h1k.symm h2k.symm hk3 h12 h13 h23
          refine ⟨σ, h3 ▸ hi3_q3, h0 ▸ hsame ▸ hw_q3, fun r => ?_, ?_, ?_⟩
          · fin_cases r
            · change (ordBad (tl (σ 0))).card + (ordBad (hd (σ 1))).card ≤ 2
              rw [h0, h1, hi1_0]; have := htot_le2 (tl k) (hlast k); omega
            · change (ordBad (tl (σ 1))).card + (ordBad (hd (σ 2))).card ≤ 2
              rw [h1, h2]; have := hother_le1 (tl i1) (hlast i1) (hne_w i1 h1k).2; have := hother_le1 (hd i2) (hhead i2) (hne_w i2 h2k).1; omega
            · change (ordBad (tl (σ 2))).card + (ordBad (hd (σ 3))).card ≤ 2
              rw [h2, h3]; have := hother_le1 (tl i2) (hlast i2) (hne_w i2 h2k).2; have := hother_le1 (hd i3) (hhead i3) (hne_w i3 hk3.symm).1; omega
          · rw [h1]; exact hother_le1 _ (hhead i1) (hne_w i1 h1k).1
          · rw [h2]; exact hother_le1 _ (hhead i2) (hne_w i2 h2k).1
        · -- `w = tl k` and `hd k ≠ w`. Put `i3 := k`!
          have hrem3 : (univ.erase k : Finset (Fin 4)).card = 3 := by rw [card_erase_of_mem (mem_univ k), card_univ, Fintype.card_fin]
          obtain ⟨i0, hi0E, hi0_q3⟩ := hq3_good_hd (univ.erase k) (by omega)
          have h0k : i0 ≠ k := (mem_erase.mp hi0E).1
          have hrem2 : ((univ.erase k).erase i0 : Finset (Fin 4)).card = 2 := by rw [card_erase_of_mem hi0E, hrem3]
          obtain ⟨i1, i2, h12, hremEq⟩ := card_eq_two.mp hrem2
          have h1m : i1 ∈ (univ.erase k).erase i0 := hremEq.symm ▸ mem_insert_self _ _
          have h2m : i2 ∈ (univ.erase k).erase i0 := hremEq.symm ▸ mem_insert_of_mem (mem_singleton_self _)
          have h10 : i1 ≠ i0 := (mem_erase.mp h1m).1; have h1k : i1 ≠ k := (mem_erase.mp (erase_subset _ _ h1m)).1
          have h20 : i2 ≠ i0 := (mem_erase.mp h2m).1; have h2k : i2 ≠ k := (mem_erase.mp (erase_subset _ _ h2m)).1
          have hne_w : ∀ j : Fin 4, j ≠ k → hd j ≠ w ∧ tl j ≠ w := fun j hjk =>
            ⟨fun h => hpw j k hjk w (h ▸ List.head_mem (hne j)) (hwtl ▸ List.getLast_mem (hne k)),
             fun h => hpw j k hjk w (h ▸ List.getLast_mem (hne j)) (hwtl ▸ List.getLast_mem (hne k))⟩
          obtain ⟨σ, h0, h1, h2, h3⟩ := hmk_perm i0 i1 i2 k h10.symm h20.symm h0k h12 h1k h2k
          refine ⟨σ, h3 ▸ hwtl ▸ hw_q3, h0 ▸ hi0_q3, fun r => ?_, ?_, ?_⟩
          · fin_cases r
            · change (ordBad (tl (σ 0))).card + (ordBad (hd (σ 1))).card ≤ 2
              rw [h0, h1]; have := hother_le1 (tl i0) (hlast i0) (hne_w i0 h0k).2; have := hother_le1 (hd i1) (hhead i1) (hne_w i1 h1k).1; omega
            · change (ordBad (tl (σ 1))).card + (ordBad (hd (σ 2))).card ≤ 2
              rw [h1, h2]; have := hother_le1 (tl i1) (hlast i1) (hne_w i1 h1k).2; have := hother_le1 (hd i2) (hhead i2) (hne_w i2 h2k).1; omega
            · change (ordBad (tl (σ 2))).card + (ordBad (hd (σ 3))).card ≤ 2
              rw [h2, h3]; have := hother_le1 (tl i2) (hlast i2) (hne_w i2 h2k).2; have := hother_le1 (hd k) (hhead k) (Ne.symm hsame); omega
          · rw [h1]; exact hother_le1 _ (hhead i1) (hne_w i1 h1k).1
          · rw [h2]; exact hother_le1 _ (hhead i2) (hne_w i2 h2k).1
    · -- Case A: Every endpoint `hd i`, `tl i` has `(ordBad _).card <= 1`!
      push Not at hexW
      have hend_le1 : ∀ i : Fin 4, (ordBad (hd i)).card ≤ 1 ∧ (ordBad (tl i)).card ≤ 1 := fun i => by
        have h1 := htot_le2 (hd i) (hhead i); have h2 := htot_le2 (tl i) (hlast i)
        constructor
        · by_contra hgt; exact (hexW (hd i) (hhead i) (by omega) i).1 rfl
        · by_contra hgt; exact (hexW (tl i) (hlast i) (by omega) i).2 rfl
      obtain ⟨i3, _, hi3_q3⟩ := hq3_good_tl univ (by rw [card_univ, Fintype.card_fin]; decide)
      have hrem3 : (univ.erase i3 : Finset (Fin 4)).card = 3 := by rw [card_erase_of_mem (mem_univ i3), card_univ, Fintype.card_fin]
      obtain ⟨i0, hi0E, hi0_q3⟩ := hq3_good_hd (univ.erase i3) (by omega)
      have h03 : i0 ≠ i3 := (mem_erase.mp hi0E).1
      have hrem2 : ((univ.erase i3).erase i0 : Finset (Fin 4)).card = 2 := by rw [card_erase_of_mem hi0E, hrem3]
      obtain ⟨i1, i2, h12, hremEq⟩ := card_eq_two.mp hrem2
      have h1m : i1 ∈ (univ.erase i3).erase i0 := hremEq.symm ▸ mem_insert_self _ _
      have h2m : i2 ∈ (univ.erase i3).erase i0 := hremEq.symm ▸ mem_insert_of_mem (mem_singleton_self _)
      have h10 : i1 ≠ i0 := (mem_erase.mp h1m).1; have h13 : i1 ≠ i3 := (mem_erase.mp (erase_subset _ _ h1m)).1
      have h20 : i2 ≠ i0 := (mem_erase.mp h2m).1; have h23 : i2 ≠ i3 := (mem_erase.mp (erase_subset _ _ h2m)).1
      obtain ⟨σ, h0, h1, h2, h3⟩ := hmk_perm i0 i1 i2 i3 h10.symm h20.symm h03 h12 h13 h23
      refine ⟨σ, h3 ▸ hi3_q3, h0 ▸ hi0_q3, fun r => ?_, (hend_le1 (σ 1)).1, (hend_le1 (σ 2)).1⟩
      have := (hend_le1 (σ ⟨r.val, by omega⟩)).2; have := (hend_le1 (σ ⟨r.val + 1, by omega⟩)).1; omega
  obtain ⟨σ, hq3_tl, hq3_hd, hgap_le2, hhd1_le1, hhd2_le1⟩ := h_ex_perm
  -- Match the 3 gaps `r : Fin 3` (`tl (σ r)` to `hd (σ (r+1))`) to `Q0` via Hall's theorem!
  let t : Fin 3 → Finset V := fun r =>
    Q0.filter fun q => B.Adj q (tl (σ ⟨r.val, by omega⟩)) ∧ B.Adj q (hd (σ ⟨r.val + 1, by omega⟩))
  have ht_pos : ∀ r : Fin 3, 1 ≤ (t r).card := fun r => by
    have hEq : t r = Q0 \ (ordBad (tl (σ ⟨r.val, by omega⟩)) ∪ ordBad (hd (σ ⟨r.val + 1, by omega⟩))) := by
      ext q; simp only [t, ordBad, mem_filter, mem_sdiff, mem_union]; tauto
    have hsub : ordBad (tl (σ ⟨r.val, by omega⟩)) ∪ ordBad (hd (σ ⟨r.val + 1, by omega⟩)) ⊆ Q0 :=
      union_subset (filter_subset _ _) (filter_subset _ _)
    have hsd := card_sdiff_add_card_eq_card hsub
    have hu := card_union_le (ordBad (tl (σ ⟨r.val, by omega⟩))) (ordBad (hd (σ ⟨r.val + 1, by omega⟩)))
    have h2 := hgap_le2 r
    rw [← hEq, hQ0c] at hsd; omega
  have hHall : ∀ s : Finset (Fin 3), s.card ≤ (s.biUnion t).card := fun s => by
    have hsle3 : s.card ≤ 3 := (card_le_univ s).trans (by rw [Fintype.card_fin])
    by_cases hs0 : s.card = 0
    · omega
    · by_cases hs1 : s.card = 1
      · obtain ⟨r, hr⟩ := card_eq_one.mp hs1; rw [hs1, hr, singleton_biUnion]; exact ht_pos r
      · by_cases hs3 : s.card = 3
        · -- Every `q ∈ Q0` misses `<= 1` vertex of `H`, so misses `<= 2` of the 3 gaps (`g0 ∩ g1 ∩ g2 = ∅`)!
          have hQ0sub : Q0 ⊆ s.biUnion t := fun q hq => by
            by_contra hnot
            have hs_eq : s = univ := eq_of_subset_of_card_le (subset_univ s) (by rw [card_univ, Fintype.card_fin]; omega)
            have hmiss : ∀ r : Fin 3, ¬ B.Adj q (tl (σ ⟨r.val, by omega⟩)) ∨ ¬ B.Adj q (hd (σ ⟨r.val + 1, by omega⟩)) := fun r => by
              have hqt : q ∉ t r := fun hm => hnot (mem_biUnion.mpr ⟨r, hs_eq ▸ mem_univ r, hm⟩)
              simp only [t, mem_filter, not_and] at hqt
              by_cases h1 : B.Adj q (tl (σ ⟨r.val, by omega⟩)); exact Or.inr (hqt hq h1); exact Or.inl h1
            -- Compare `r = 0` and `r = 2`: their 4 endpoints lie in distinct blocks `σ 0, σ 1, σ 2, σ 3` -> pairwise distinct!
            have huniq : ∀ x ∈ H, ∀ y ∈ H, ¬ B.Adj q x → ¬ B.Adj q y → x = y := fun x hx y hy hnx hny => by
              by_contra hne'
              have hsub2 : ({x, y} : Finset V) ⊆ H.filter fun z => ¬ B.Adj q z :=
                insert_subset (mem_filter.mpr ⟨hx, hnx⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨hy, hny⟩))
              have hle := card_le_card hsub2; rw [card_pair hne'] at hle
              have := hQord q (erase_subset _ _ hq) (mem_erase.mp hq).1; omega
            rcases hmiss 0 with h0 | h0 <;> rcases hmiss 2 with h2 | h2
            · have heq := huniq (tl (σ 0)) (hlast (σ 0)) (tl (σ 2)) (hlast (σ 2)) h0 h2
              exact hpw (σ 0) (σ 2) (fun e => absurd (σ.injective e) (by decide))
                (tl (σ 0)) (List.getLast_mem (hne _)) (heq.symm ▸ List.getLast_mem (hne (σ 2)))
            · have heq := huniq (tl (σ 0)) (hlast (σ 0)) (hd (σ 3)) (hhead (σ 3)) h0 h2
              exact hpw (σ 0) (σ 3) (fun e => absurd (σ.injective e) (by decide))
                (tl (σ 0)) (List.getLast_mem (hne _)) (heq.symm ▸ List.head_mem (hne (σ 3)))
            · have heq := huniq (hd (σ 1)) (hhead (σ 1)) (tl (σ 2)) (hlast (σ 2)) h0 h2
              exact hpw (σ 1) (σ 2) (fun e => absurd (σ.injective e) (by decide))
                (hd (σ 1)) (List.head_mem (hne _)) (heq.symm ▸ List.getLast_mem (hne (σ 2)))
            · have heq := huniq (hd (σ 1)) (hhead (σ 1)) (hd (σ 3)) (hhead (σ 3)) h0 h2
              exact hpw (σ 1) (σ 3) (fun e => absurd (σ.injective e) (by decide))
                (hd (σ 1)) (List.head_mem (hne _)) (heq.symm ▸ List.head_mem (hne (σ 3)))
          exact hs3.le.trans (hQ0c.symm.le.trans (card_le_card hQ0sub))
        · -- `s.card = 2`: `s = {r1, r2}`. At most 1 row of `Q0` can miss BOTH gaps!
          have hs2 : s.card = 2 := by omega
          obtain ⟨r1, r2, hr12, hsEq⟩ := card_eq_two.mp hs2
          have hmiss_le1 : (Q0 \ (t r1 ∪ t r2)).card ≤ 1 := by
            have huniq_q : ∀ q ∈ Q0, ∀ x ∈ H, ∀ y ∈ H, ¬ B.Adj q x → ¬ B.Adj q y → x = y := fun q hq x hx y hy hnx hny => by
              by_contra hne'
              have hsub2 : ({x, y} : Finset V) ⊆ H.filter fun z => ¬ B.Adj q z :=
                insert_subset (mem_filter.mpr ⟨hx, hnx⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨hy, hny⟩))
              have hle := card_le_card hsub2; rw [card_pair hne'] at hle
              have := hQord q (erase_subset _ _ hq) (mem_erase.mp hq).1; omega
            have hshared : ∀ q ∈ Q0 \ (t r1 ∪ t r2),
                ((r1 = 0 ∧ r2 = 1) ∨ (r1 = 1 ∧ r2 = 0) → q ∈ ordBad (hd (σ 1))) ∧
                ((r1 = 1 ∧ r2 = 2) ∨ (r1 = 2 ∧ r2 = 1) → q ∈ ordBad (hd (σ 2))) ∧
                ((r1 = 0 ∧ r2 = 2) ∨ (r1 = 2 ∧ r2 = 0) → False) := fun q hq => by
              have hq0 : q ∈ Q0 := (mem_sdiff.mp hq).1
              have hnot := (mem_sdiff.mp hq).2; rw [mem_union, not_or] at hnot
              have hm : ∀ r : Fin 3, q ∉ t r → ¬ B.Adj q (tl (σ ⟨r.val, by omega⟩)) ∨ ¬ B.Adj q (hd (σ ⟨r.val + 1, by omega⟩)) := fun r hqt => by
                simp only [t, mem_filter, not_and] at hqt
                by_cases h1 : B.Adj q (tl (σ ⟨r.val, by omega⟩)); exact Or.inr (hqt hq0 h1); exact Or.inl h1
              have hm1 := hm r1 hnot.1; have hm2 := hm r2 hnot.2
              have hbl : ∀ (a b : Fin 4), a ≠ b → ∀ (x y : V), x ∈ L (σ a) → y ∈ L (σ b) → x ≠ y := fun a b hab x y hx hy hEq =>
                hpw (σ a) (σ b) (fun e => hab (σ.injective e)) x hx (hEq ▸ hy)
              refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
              · have h01 : (¬ B.Adj q (tl (σ 0)) ∨ ¬ B.Adj q (hd (σ 1))) ∧ (¬ B.Adj q (tl (σ 1)) ∨ ¬ B.Adj q (hd (σ 2))) := by
                  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ⟨hm1, hm2⟩; exact ⟨hm2, hm1⟩
                rcases h01.1 with ha | ha <;> rcases h01.2 with hb | hb
                · exact (hbl 0 1 (by decide) _ _ (List.getLast_mem _) (List.getLast_mem _) (huniq_q q hq0 _ (hlast _) _ (hlast _) ha hb)).elim
                · exact (hbl 0 2 (by decide) _ _ (List.getLast_mem _) (List.head_mem _) (huniq_q q hq0 _ (hlast _) _ (hhead _) ha hb)).elim
                · exact mem_filter.mpr ⟨hq0, ha⟩
                · exact (hbl 1 2 (by decide) _ _ (List.head_mem _) (List.head_mem _) (huniq_q q hq0 _ (hhead _) _ (hhead _) ha hb)).elim
              · have h12' : (¬ B.Adj q (tl (σ 1)) ∨ ¬ B.Adj q (hd (σ 2))) ∧ (¬ B.Adj q (tl (σ 2)) ∨ ¬ B.Adj q (hd (σ 3))) := by
                  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ⟨hm1, hm2⟩; exact ⟨hm2, hm1⟩
                rcases h12'.1 with ha | ha <;> rcases h12'.2 with hb | hb
                · exact (hbl 1 2 (by decide) _ _ (List.getLast_mem _) (List.getLast_mem _) (huniq_q q hq0 _ (hlast _) _ (hlast _) ha hb)).elim
                · exact (hbl 1 3 (by decide) _ _ (List.getLast_mem _) (List.head_mem _) (huniq_q q hq0 _ (hlast _) _ (hhead _) ha hb)).elim
                · exact mem_filter.mpr ⟨hq0, ha⟩
                · exact (hbl 2 3 (by decide) _ _ (List.head_mem _) (List.head_mem _) (huniq_q q hq0 _ (hhead _) _ (hhead _) ha hb)).elim
              · have h02 : (¬ B.Adj q (tl (σ 0)) ∨ ¬ B.Adj q (hd (σ 1))) ∧ (¬ B.Adj q (tl (σ 2)) ∨ ¬ B.Adj q (hd (σ 3))) := by
                  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ⟨hm1, hm2⟩; exact ⟨hm2, hm1⟩
                rcases h02.1 with ha | ha <;> rcases h02.2 with hb | hb
                · exact hbl 0 2 (by decide) _ _ (List.getLast_mem _) (List.getLast_mem _) (huniq_q q hq0 _ (hlast _) _ (hlast _) ha hb)
                · exact hbl 0 3 (by decide) _ _ (List.getLast_mem _) (List.head_mem _) (huniq_q q hq0 _ (hlast _) _ (hhead _) ha hb)
                · exact hbl 1 2 (by decide) _ _ (List.head_mem _) (List.getLast_mem _) (huniq_q q hq0 _ (hhead _) _ (hlast _) ha hb)
                · exact hbl 1 3 (by decide) _ _ (List.head_mem _) (List.head_mem _) (huniq_q q hq0 _ (hhead _) _ (hhead _) ha hb)
            fin_cases r1 <;> fin_cases r2
            · exact (hr12 rfl).elim
            · exact (card_le_card fun q hq => (hshared q hq).1 (Or.inl ⟨rfl, rfl⟩)).trans hhd1_le1
            · rw [card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun q hq => (hshared q hq).2.2 (Or.inl ⟨rfl, rfl⟩))]; omega
            · exact (card_le_card fun q hq => (hshared q hq).1 (Or.inr ⟨rfl, rfl⟩)).trans hhd1_le1
            · exact (hr12 rfl).elim
            · exact (card_le_card fun q hq => (hshared q hq).2.1 (Or.inl ⟨rfl, rfl⟩)).trans hhd2_le1
            · rw [card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun q hq => (hshared q hq).2.2 (Or.inr ⟨rfl, rfl⟩))]; omega
            · exact (card_le_card fun q hq => (hshared q hq).2.1 (Or.inr ⟨rfl, rfl⟩)).trans hhd2_le1
            · exact (hr12 rfl).elim
          have hsub : t r1 ∪ t r2 ⊆ Q0 := union_subset (filter_subset _ _) (filter_subset _ _)
          have hsd := card_sdiff_add_card_eq_card hsub
          rw [hQ0c] at hsd
          have hbi : s.biUnion t = t r1 ∪ t r2 := by rw [hsEq, biUnion_insert, singleton_biUnion]
          rw [hbi, hs2]; omega
  obtain ⟨f0, hf0_inj, hf0_mem⟩ := hall_sdr t hHall
  -- Assemble the 12-cycle `L (σ 0) ++ [f0 0] ++ L (σ 1) ++ [f0 1] ++ L (σ 2) ++ [f0 2] ++ L (σ 3) ++ [q3]`!
  let q_gap : Fin 4 → V := fun r => if hr : r.val < 3 then f0 ⟨r.val, hr⟩ else q3
  have hq_mem : ∀ r : Fin 4, q_gap r ∈ Q := fun r => by
    dsimp only [q_gap]; split_ifs with hr
    · exact erase_subset _ _ (mem_filter.mp (hf0_mem ⟨r.val, hr⟩)).1
    · exact hq3
  have hq_inj : Function.Injective q_gap := fun a b hEq => by
    dsimp only [q_gap] at hEq; split_ifs at hEq with ha hb hb
    · have := congrArg Fin.val (hf0_inj hEq); dsimp only at this; exact Fin.ext this
    · exact ((mem_erase.mp (mem_filter.mp (hf0_mem ⟨a.val, ha⟩)).1).1 hEq).elim
    · exact ((mem_erase.mp (mem_filter.mp (hf0_mem ⟨b.val, hb⟩)).1).1 hEq.symm).elim
    · have := a.isLt; have := b.isLt; exact Fin.ext (by omega)
  let blk (r : Fin 4) : List V := L (σ r) ++ [q_gap r]
  let C : List V := blk 0 ++ blk 1 ++ blk 2 ++ blk 3
  have hlen_σ : (∑ r : Fin 4, ((L (σ r)).length - 1)) = 4 := by
    rw [Equiv.sum_comp σ fun i => (L i).length - 1]; exact hlen_sum
  have hC_len : C.length = 12 := by
    have hsum4 : ∑ r : Fin 4, ((L (σ r)).length - 1) =
        ((L (σ 0)).length - 1) + ((L (σ 1)).length - 1) + ((L (σ 2)).length - 1) + ((L (σ 3)).length - 1) := by
      rw [show (univ : Finset (Fin 4)) = {0, 1, 2, 3} by decide]
      simp only [sum_insert, mem_insert, mem_singleton, Fin.reduceEq, or_self, not_false_eq_true, sum_singleton]; omega
    have hpos : ∀ r : Fin 4, 1 ≤ (L (σ r)).length := fun r => List.length_pos_iff.mpr (hne (σ r))
    have h0 := hpos 0; have h1 := hpos 1; have h2 := hpos 2; have h3 := hpos 3
    simp only [C, blk, List.length_append, List.length_singleton]
    omega
  have hblk_nd : ∀ r : Fin 4, (blk r).Nodup := fun r =>
    List.nodup_append.mpr ⟨hnd (σ r), List.nodup_singleton _, fun x hx y hy hEq => by
      rw [List.mem_singleton.mp hy] at hEq; exact hdisjQ (σ r) x hx (hEq ▸ hq_mem r)⟩
  have hblk_disj : ∀ r1 r2 : Fin 4, r1 ≠ r2 → ∀ x ∈ blk r1, x ∉ blk r2 := fun r1 r2 h12 x hx1 hx2 => by
    rcases List.mem_append.mp hx1 with h1 | h1 <;> rcases List.mem_append.mp hx2 with h2 | h2
    · exact hpw (σ r1) (σ r2) (fun e => h12 (σ.injective e)) x h1 h2
    · rw [List.mem_singleton.mp h2] at h1; exact hdisjQ (σ r1) _ h1 (hq_mem r2)
    · rw [List.mem_singleton.mp h1] at h2; exact hdisjQ (σ r2) _ h2 (hq_mem r1)
    · exact h12 (hq_inj ((List.mem_singleton.mp h1).symm.trans (List.mem_singleton.mp h2)))
  have hC_nd : C.Nodup := by
    have h01 : (blk 0 ++ blk 1).Nodup := List.nodup_append.mpr ⟨hblk_nd 0, hblk_nd 1, fun x hx y hy hEq => hblk_disj 0 1 (by decide) x hx (hEq ▸ hy)⟩
    have h02 : (blk 0 ++ blk 1 ++ blk 2).Nodup := List.nodup_append.mpr ⟨h01, hblk_nd 2, fun x hx y hy hEq => by
      rcases List.mem_append.mp hx with h | h; exact hblk_disj 0 2 (by decide) x h (hEq ▸ hy); exact hblk_disj 1 2 (by decide) x h (hEq ▸ hy)⟩
    exact List.nodup_append.mpr ⟨h02, hblk_nd 3, fun x hx y hy hEq => by
      rcases List.mem_append.mp hx with h | h
      · rcases List.mem_append.mp h with h' | h'; exact hblk_disj 0 3 (by decide) x h' (hEq ▸ hy); exact hblk_disj 1 3 (by decide) x h' (hEq ▸ hy)
      · exact hblk_disj 2 3 (by decide) x h (hEq ▸ hy)⟩
  have hgap_adj : ∀ r : Fin 4, B.Adj (tl (σ r)) (q_gap r) ∧ B.Adj (q_gap r) (hd (σ ⟨(r.val + 1) % 4, Nat.mod_lt _ (by decide)⟩)) := fun r => by
    fin_cases r
    · have h := (mem_filter.mp (hf0_mem 0)).2; exact ⟨h.1.symm, h.2⟩
    · have h := (mem_filter.mp (hf0_mem 1)).2; exact ⟨h.1.symm, h.2⟩
    · have h := (mem_filter.mp (hf0_mem 2)).2; exact ⟨h.1.symm, h.2⟩
    · exact ⟨hq3_tl.symm, hq3_hd⟩
  have hblk_ch : ∀ r : Fin 4, (blk r).IsChain B.Adj := fun r =>
    List.IsChain.append (hch (σ r)) (List.isChain_singleton _) fun x hx y hy => by
      obtain ⟨_, rfl⟩ := List.mem_getLast?_eq_getLast hx
      have hy' : y = q_gap r := Option.some.inj (Option.mem_def.mp hy).symm
      rw [hy']; exact (hgap_adj r).1
  have hblk_ne : ∀ r : Fin 4, blk r ≠ [] := fun r => by simp [blk]
  have hblk_hd : ∀ r : Fin 4, (blk r).head (hblk_ne r) = hd (σ r) := fun r => by
    simp only [blk, hd]; exact List.head_append_of_ne_nil (hne (σ r))
  have hblk_last : ∀ r : Fin 4, (blk r).getLast (hblk_ne r) = q_gap r := fun r => by simp [blk]
  have hC_ch : C.IsChain B.Adj := by
    have hmem_hd : ∀ (l : List V) (h : l ≠ []) (y : V), y ∈ l.head? → y = l.head h := fun l h y hy => by
      rw [List.head?_eq_some_head h] at hy; exact Option.some.inj (Option.mem_def.mp hy).symm
    have h01 : (blk 0 ++ blk 1).IsChain B.Adj := List.IsChain.append (hblk_ch 0) (hblk_ch 1) fun x hx y hy => by
      obtain ⟨_, rfl⟩ := List.mem_getLast?_eq_getLast hx
      rw [hblk_last 0, hmem_hd (blk 1) (hblk_ne 1) y hy, hblk_hd 1]; exact (hgap_adj 0).2
    have h02 : (blk 0 ++ blk 1 ++ blk 2).IsChain B.Adj := List.IsChain.append h01 (hblk_ch 2) fun x hx y hy => by
      obtain ⟨_, rfl⟩ := List.mem_getLast?_eq_getLast hx
      rw [List.getLast_append_of_ne_nil _ (hblk_ne 1), hblk_last 1, hmem_hd (blk 2) (hblk_ne 2) y hy, hblk_hd 2]; exact (hgap_adj 1).2
    exact List.IsChain.append h02 (hblk_ch 3) fun x hx y hy => by
      obtain ⟨_, rfl⟩ := List.mem_getLast?_eq_getLast hx
      rw [List.getLast_append_of_ne_nil _ (hblk_ne 2), hblk_last 2, hmem_hd (blk 3) (hblk_ne 3) y hy, hblk_hd 3]; exact (hgap_adj 2).2
  have hC_ne : C ≠ [] := by intro h; rw [h] at hC_len; simp at hC_len
  have hC_wrap : B.Adj (C.getLast hC_ne) (C.head hC_ne) := by
    have hlastC : C.getLast hC_ne = q_gap 3 := by
      simp only [C]; rw [List.getLast_append_of_ne_nil _ (hblk_ne 3), hblk_last 3]
    have hheadC : C.head hC_ne = hd (σ 0) := by
      simp only [C]
      rw [List.head_append_of_ne_nil (by simp [blk]), List.head_append_of_ne_nil (by simp [blk]),
          List.head_append_of_ne_nil (hblk_ne 0), hblk_hd 0]
    rw [hlastC, hheadC]; exact (hgap_adj 3).2
  refine (cycle_copy_iff_mod (L := 12) (by decide) B).mpr ⟨fun i => C.get ⟨i.val, by omega⟩, ?_, ?_⟩
  · intro i j hEq
    have h1 := (List.nodup_iff_injective_get.mp hC_nd) hEq
    have hv := congrArg Fin.val h1; dsimp only at hv; exact Fin.ext hv
  · intro i
    dsimp only
    have hi := i.isLt
    by_cases hlt : i.val + 1 < 12
    · have hmod : (i.val + 1) % 12 = i.val + 1 := Nat.mod_eq_of_lt hlt
      have hidx : (⟨(i.val + 1) % 12, by omega⟩ : Fin C.length) = ⟨i.val + 1, by omega⟩ := Fin.ext (by dsimp only; exact hmod)
      rw [hidx]
      exact List.isChain_iff_getElem.mp hC_ch i.val (by omega)
    · have hi11 : i.val = 11 := by omega
      have hmod : (i.val + 1) % 12 = 0 := by rw [show i.val + 1 = 12 by omega, Nat.mod_self]
      have h1 : C.get ⟨i.val, by omega⟩ = C.getLast hC_ne := by
        rw [List.getLast_eq_getElem]; simp [List.get_eq_getElem, hi11, hC_len]
      have h2 : C.get ⟨(i.val + 1) % 12, by omega⟩ = C.head hC_ne := by
        rw [List.head_eq_getElem]; simp [List.get_eq_getElem, hmod]
      rw [h1, h2]; exact hC_wrap

/-- Padding wrapper: 1 path of length 4 (`L0.length = 5`) + 3 singletons from `H`. -/
private lemma oh_forest_5_1_1_1 {B : SimpleGraph V} {Q H : Finset V}
    (hQ : Q.card = 4) (hdisjQH : Disjoint Q H)
    {q3 : V} (hq3 : q3 ∈ Q)
    (hQord : ∀ q ∈ Q, q ≠ q3 → (H.filter fun h => ¬ B.Adj q h).card ≤ 1)
    (hq3m : (H.filter fun h => ¬ B.Adj q3 h).card ≤ 2)
    (hHdeg : ∀ h ∈ H, 2 ≤ (Q.filter (B.Adj h)).card)
    (L0 : List V) (hlen : L0.length = 5) (hnd : L0.Nodup) (hch : L0.IsChain B.Adj)
    (hhd : L0.head (by intro h; rw [h] at hlen; simp at hlen) ∈ H)
    (htl : L0.getLast (by intro h; rw [h] at hlen; simp at hlen) ∈ H)
    (hQ0 : ∀ x ∈ L0, x ∉ Q)
    (hrem : 3 ≤ (H.filter fun h => h ∉ L0).card) :
    cycleGraph 12 ⊑ B := by
  obtain ⟨S3, hS3_sub, hS3_card⟩ := exists_subset_card_eq hrem
  let e3 : Fin 3 ≃ S3 := (S3.equivFinOfCardEq hS3_card).symm
  let s1 := (e3 0).1; let s2 := (e3 1).1; let s3 := (e3 2).1
  have hs1 := mem_filter.mp (hS3_sub (e3 0).2)
  have hs2 := mem_filter.mp (hS3_sub (e3 1).2)
  have hs3 := mem_filter.mp (hS3_sub (e3 2).2)
  have hs12 : s1 ≠ s2 := fun h => (by decide : (0 : Fin 3) ≠ 1) (e3.injective (Subtype.ext h))
  have hs13 : s1 ≠ s3 := fun h => (by decide : (0 : Fin 3) ≠ 2) (e3.injective (Subtype.ext h))
  have hs23 : s2 ≠ s3 := fun h => (by decide : (1 : Fin 3) ≠ 2) (e3.injective (Subtype.ext h))
  let L : Fin 4 → List V := ohVec4 L0 [s1] [s2] [s3]
  refine oh_four_row_linear_forest_c12 hQ hdisjQH hq3 hQord hq3m hHdeg L ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i; fin_cases i
    · dsimp only [L, ohVec4]; intro h; rw [h] at hlen; simp at hlen
    · simp [L, ohVec4]
    · simp [L, ohVec4]
    · simp [L, ohVec4]
  · intro i; fin_cases i
    · exact hnd
    · exact List.nodup_singleton _
    · exact List.nodup_singleton _
    · exact List.nodup_singleton _
  · intro i; fin_cases i
    · exact hch
    · exact List.isChain_singleton _
    · exact List.isChain_singleton _
    · exact List.isChain_singleton _
  · intro i; fin_cases i; exact hhd; exact hs1.1; exact hs2.1; exact hs3.1
  · intro i; fin_cases i; exact htl; exact hs1.1; exact hs2.1; exact hs3.1
  · intro i x hx; fin_cases i
    · exact hQ0 x hx
    · rw [List.mem_singleton.mp hx]; exact Finset.disjoint_right.mp hdisjQH hs1.1
    · rw [List.mem_singleton.mp hx]; exact Finset.disjoint_right.mp hdisjQH hs2.1
    · rw [List.mem_singleton.mp hx]; exact Finset.disjoint_right.mp hdisjQH hs3.1
  · intro i j hij x hxi hxj
    fin_cases i <;> fin_cases j <;> simp only [L, ohVec4] at hxi hxj
    all_goals first
      | exact (hij rfl).elim
      | (rw [List.mem_singleton.mp hxj] at hxi; exact hs1.2 hxi)
      | (rw [List.mem_singleton.mp hxj] at hxi; exact hs2.2 hxi)
      | (rw [List.mem_singleton.mp hxj] at hxi; exact hs3.2 hxi)
      | (rw [List.mem_singleton.mp hxi] at hxj; exact hs1.2 hxj)
      | (rw [List.mem_singleton.mp hxi] at hxj; exact hs2.2 hxj)
      | (rw [List.mem_singleton.mp hxi] at hxj; exact hs3.2 hxj)
      | exact hs12 ((List.mem_singleton.mp hxi).symm.trans (List.mem_singleton.mp hxj))
      | exact hs12.symm ((List.mem_singleton.mp hxi).symm.trans (List.mem_singleton.mp hxj))
      | exact hs13 ((List.mem_singleton.mp hxi).symm.trans (List.mem_singleton.mp hxj))
      | exact hs13.symm ((List.mem_singleton.mp hxi).symm.trans (List.mem_singleton.mp hxj))
      | exact hs23 ((List.mem_singleton.mp hxi).symm.trans (List.mem_singleton.mp hxj))
      | exact hs23.symm ((List.mem_singleton.mp hxi).symm.trans (List.mem_singleton.mp hxj))
  · rw [show (univ : Finset (Fin 4)) = {0, 1, 2, 3} by decide]
    simp only [sum_insert, mem_insert, mem_singleton, Fin.reduceEq, or_self, not_false_eq_true, sum_singleton, L, ohVec4]
    rw [hlen]; simp

/-- Padding wrapper: 2 paths of lengths 2 and 2 (`L0.length = 3`, `L1.length = 3`) + 2 singletons from `H`. -/
private lemma oh_forest_3_3_1_1 {B : SimpleGraph V} {Q H : Finset V}
    (hQ : Q.card = 4) (hdisjQH : Disjoint Q H)
    {q3 : V} (hq3 : q3 ∈ Q)
    (hQord : ∀ q ∈ Q, q ≠ q3 → (H.filter fun h => ¬ B.Adj q h).card ≤ 1)
    (hq3m : (H.filter fun h => ¬ B.Adj q3 h).card ≤ 2)
    (hHdeg : ∀ h ∈ H, 2 ≤ (Q.filter (B.Adj h)).card)
    (L0 L1 : List V) (hl0 : L0.length = 3) (hl1 : L1.length = 3)
    (hnd0 : L0.Nodup) (hnd1 : L1.Nodup) (hch0 : L0.IsChain B.Adj) (hch1 : L1.IsChain B.Adj)
    (hhd0 : L0.head (by intro h; rw [h] at hl0; simp at hl0) ∈ H)
    (htl0 : L0.getLast (by intro h; rw [h] at hl0; simp at hl0) ∈ H)
    (hhd1 : L1.head (by intro h; rw [h] at hl1; simp at hl1) ∈ H)
    (htl1 : L1.getLast (by intro h; rw [h] at hl1; simp at hl1) ∈ H)
    (hQ0 : ∀ x ∈ L0, x ∉ Q) (hQ1 : ∀ x ∈ L1, x ∉ Q)
    (h01 : ∀ x ∈ L0, x ∉ L1)
    (hrem : 2 ≤ (H.filter fun h => h ∉ L0 ∧ h ∉ L1).card) :
    cycleGraph 12 ⊑ B := by
  obtain ⟨S2, hS2_sub, hS2_card⟩ := exists_subset_card_eq hrem
  obtain ⟨s1, s2, hs12, hEq⟩ := card_eq_two.mp hS2_card
  have hs1 := mem_filter.mp (hS2_sub (hEq.symm ▸ mem_insert_self _ _))
  have hs2 := mem_filter.mp (hS2_sub (hEq.symm ▸ mem_insert_of_mem (mem_singleton_self _)))
  let L : Fin 4 → List V := ohVec4 L0 L1 [s1] [s2]
  refine oh_four_row_linear_forest_c12 hQ hdisjQH hq3 hQord hq3m hHdeg L ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i; fin_cases i
    · dsimp only [L, ohVec4]; intro h; rw [h] at hl0; simp at hl0
    · dsimp only [L, ohVec4]; intro h; rw [h] at hl1; simp at hl1
    · simp [L, ohVec4]
    · simp [L, ohVec4]
  · intro i; fin_cases i; exact hnd0; exact hnd1; exact List.nodup_singleton _; exact List.nodup_singleton _
  · intro i; fin_cases i; exact hch0; exact hch1; exact List.isChain_singleton _; exact List.isChain_singleton _
  · intro i; fin_cases i; exact hhd0; exact hhd1; exact hs1.1; exact hs2.1
  · intro i; fin_cases i; exact htl0; exact htl1; exact hs1.1; exact hs2.1
  · intro i x hx; fin_cases i
    · exact hQ0 x hx
    · exact hQ1 x hx
    · rw [List.mem_singleton.mp hx]; exact Finset.disjoint_right.mp hdisjQH hs1.1
    · rw [List.mem_singleton.mp hx]; exact Finset.disjoint_right.mp hdisjQH hs2.1
  · intro i j hij x hxi hxj
    fin_cases i <;> fin_cases j <;> simp only [L, ohVec4] at hxi hxj
    all_goals first
      | exact (hij rfl).elim
      | exact h01 x hxi hxj
      | exact h01 x hxj hxi
      | (rw [List.mem_singleton.mp hxj] at hxi; exact hs1.2.1 hxi)
      | (rw [List.mem_singleton.mp hxj] at hxi; exact hs2.2.1 hxi)
      | (rw [List.mem_singleton.mp hxj] at hxi; exact hs1.2.2 hxi)
      | (rw [List.mem_singleton.mp hxj] at hxi; exact hs2.2.2 hxi)
      | (rw [List.mem_singleton.mp hxi] at hxj; exact hs1.2.1 hxj)
      | (rw [List.mem_singleton.mp hxi] at hxj; exact hs2.2.1 hxj)
      | (rw [List.mem_singleton.mp hxi] at hxj; exact hs1.2.2 hxj)
      | (rw [List.mem_singleton.mp hxi] at hxj; exact hs2.2.2 hxj)
      | exact hs12 ((List.mem_singleton.mp hxi).symm.trans (List.mem_singleton.mp hxj))
      | exact hs12.symm ((List.mem_singleton.mp hxi).symm.trans (List.mem_singleton.mp hxj))
  · rw [show (univ : Finset (Fin 4)) = {0, 1, 2, 3} by decide]
    simp only [sum_insert, mem_insert, mem_singleton, Fin.reduceEq, or_self, not_false_eq_true, sum_singleton, L, ohVec4]
    rw [hl0, hl1]; simp

/-- Padding wrapper: 2 paths of lengths 3 and 1 (`L0.length = 4`, `L1.length = 2`) + 2 singletons from `H`. -/
private lemma oh_forest_4_2_1_1 {B : SimpleGraph V} {Q H : Finset V}
    (hQ : Q.card = 4) (hdisjQH : Disjoint Q H)
    {q3 : V} (hq3 : q3 ∈ Q)
    (hQord : ∀ q ∈ Q, q ≠ q3 → (H.filter fun h => ¬ B.Adj q h).card ≤ 1)
    (hq3m : (H.filter fun h => ¬ B.Adj q3 h).card ≤ 2)
    (hHdeg : ∀ h ∈ H, 2 ≤ (Q.filter (B.Adj h)).card)
    (L0 L1 : List V) (hl0 : L0.length = 4) (hl1 : L1.length = 2)
    (hnd0 : L0.Nodup) (hnd1 : L1.Nodup) (hch0 : L0.IsChain B.Adj) (hch1 : L1.IsChain B.Adj)
    (hhd0 : L0.head (by intro h; rw [h] at hl0; simp at hl0) ∈ H)
    (htl0 : L0.getLast (by intro h; rw [h] at hl0; simp at hl0) ∈ H)
    (hhd1 : L1.head (by intro h; rw [h] at hl1; simp at hl1) ∈ H)
    (htl1 : L1.getLast (by intro h; rw [h] at hl1; simp at hl1) ∈ H)
    (hQ0 : ∀ x ∈ L0, x ∉ Q) (hQ1 : ∀ x ∈ L1, x ∉ Q)
    (h01 : ∀ x ∈ L0, x ∉ L1)
    (hrem : 2 ≤ (H.filter fun h => h ∉ L0 ∧ h ∉ L1).card) :
    cycleGraph 12 ⊑ B := by
  obtain ⟨S2, hS2_sub, hS2_card⟩ := exists_subset_card_eq hrem
  obtain ⟨s1, s2, hs12, hEq⟩ := card_eq_two.mp hS2_card
  have hs1 := mem_filter.mp (hS2_sub (hEq.symm ▸ mem_insert_self _ _))
  have hs2 := mem_filter.mp (hS2_sub (hEq.symm ▸ mem_insert_of_mem (mem_singleton_self _)))
  let L : Fin 4 → List V := ohVec4 L0 L1 [s1] [s2]
  refine oh_four_row_linear_forest_c12 hQ hdisjQH hq3 hQord hq3m hHdeg L ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i; fin_cases i
    · dsimp only [L, ohVec4]; intro h; rw [h] at hl0; simp at hl0
    · dsimp only [L, ohVec4]; intro h; rw [h] at hl1; simp at hl1
    · simp [L, ohVec4]
    · simp [L, ohVec4]
  · intro i; fin_cases i; exact hnd0; exact hnd1; exact List.nodup_singleton _; exact List.nodup_singleton _
  · intro i; fin_cases i; exact hch0; exact hch1; exact List.isChain_singleton _; exact List.isChain_singleton _
  · intro i; fin_cases i; exact hhd0; exact hhd1; exact hs1.1; exact hs2.1
  · intro i; fin_cases i; exact htl0; exact htl1; exact hs1.1; exact hs2.1
  · intro i x hx; fin_cases i
    · exact hQ0 x hx
    · exact hQ1 x hx
    · rw [List.mem_singleton.mp hx]; exact Finset.disjoint_right.mp hdisjQH hs1.1
    · rw [List.mem_singleton.mp hx]; exact Finset.disjoint_right.mp hdisjQH hs2.1
  · intro i j hij x hxi hxj
    fin_cases i <;> fin_cases j <;> simp only [L, ohVec4] at hxi hxj
    all_goals first
      | exact (hij rfl).elim
      | exact h01 x hxi hxj
      | exact h01 x hxj hxi
      | (rw [List.mem_singleton.mp hxj] at hxi; exact hs1.2.1 hxi)
      | (rw [List.mem_singleton.mp hxj] at hxi; exact hs2.2.1 hxi)
      | (rw [List.mem_singleton.mp hxj] at hxi; exact hs1.2.2 hxi)
      | (rw [List.mem_singleton.mp hxj] at hxi; exact hs2.2.2 hxi)
      | (rw [List.mem_singleton.mp hxi] at hxj; exact hs1.2.1 hxj)
      | (rw [List.mem_singleton.mp hxi] at hxj; exact hs2.2.1 hxj)
      | (rw [List.mem_singleton.mp hxi] at hxj; exact hs1.2.2 hxj)
      | (rw [List.mem_singleton.mp hxi] at hxj; exact hs2.2.2 hxj)
      | exact hs12 ((List.mem_singleton.mp hxi).symm.trans (List.mem_singleton.mp hxj))
      | exact hs12.symm ((List.mem_singleton.mp hxi).symm.trans (List.mem_singleton.mp hxj))
  · rw [show (univ : Finset (Fin 4)) = {0, 1, 2, 3} by decide]
    simp only [sum_insert, mem_insert, mem_singleton, Fin.reduceEq, or_self, not_false_eq_true, sum_singleton, L, ohVec4]
    rw [hl0, hl1]; simp

/-- Padding wrapper: 3 paths of lengths 2, 1, 1 (`L0.length = 3`, `L1.length = 2`, `L2.length = 2`) + 1 singleton from `H`. -/
private lemma oh_forest_3_2_2_1 {B : SimpleGraph V} {Q H : Finset V}
    (hQ : Q.card = 4) (hdisjQH : Disjoint Q H)
    {q3 : V} (hq3 : q3 ∈ Q)
    (hQord : ∀ q ∈ Q, q ≠ q3 → (H.filter fun h => ¬ B.Adj q h).card ≤ 1)
    (hq3m : (H.filter fun h => ¬ B.Adj q3 h).card ≤ 2)
    (hHdeg : ∀ h ∈ H, 2 ≤ (Q.filter (B.Adj h)).card)
    (L0 L1 L2 : List V) (hl0 : L0.length = 3) (hl1 : L1.length = 2) (hl2 : L2.length = 2)
    (hnd0 : L0.Nodup) (hnd1 : L1.Nodup) (hnd2 : L2.Nodup)
    (hch0 : L0.IsChain B.Adj) (hch1 : L1.IsChain B.Adj) (hch2 : L2.IsChain B.Adj)
    (hhd0 : L0.head (by intro h; rw [h] at hl0; simp at hl0) ∈ H)
    (htl0 : L0.getLast (by intro h; rw [h] at hl0; simp at hl0) ∈ H)
    (hhd1 : L1.head (by intro h; rw [h] at hl1; simp at hl1) ∈ H)
    (htl1 : L1.getLast (by intro h; rw [h] at hl1; simp at hl1) ∈ H)
    (hhd2 : L2.head (by intro h; rw [h] at hl2; simp at hl2) ∈ H)
    (htl2 : L2.getLast (by intro h; rw [h] at hl2; simp at hl2) ∈ H)
    (hQ0 : ∀ x ∈ L0, x ∉ Q) (hQ1 : ∀ x ∈ L1, x ∉ Q) (hQ2 : ∀ x ∈ L2, x ∉ Q)
    (h01 : ∀ x ∈ L0, x ∉ L1) (h02 : ∀ x ∈ L0, x ∉ L2) (h12 : ∀ x ∈ L1, x ∉ L2)
    (hrem : 1 ≤ (H.filter fun h => h ∉ L0 ∧ h ∉ L1 ∧ h ∉ L2).card) :
    cycleGraph 12 ⊑ B := by
  obtain ⟨s1, hs1F⟩ := card_pos.mp (by omega : 0 < (H.filter fun h => h ∉ L0 ∧ h ∉ L1 ∧ h ∉ L2).card)
  have hs1 := mem_filter.mp hs1F
  let L : Fin 4 → List V := ohVec4 L0 L1 L2 [s1]
  refine oh_four_row_linear_forest_c12 hQ hdisjQH hq3 hQord hq3m hHdeg L ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i; fin_cases i
    · dsimp only [L, ohVec4]; intro h; rw [h] at hl0; simp at hl0
    · dsimp only [L, ohVec4]; intro h; rw [h] at hl1; simp at hl1
    · dsimp only [L, ohVec4]; intro h; rw [h] at hl2; simp at hl2
    · simp [L, ohVec4]
  · intro i; fin_cases i; exact hnd0; exact hnd1; exact hnd2; exact List.nodup_singleton _
  · intro i; fin_cases i; exact hch0; exact hch1; exact hch2; exact List.isChain_singleton _
  · intro i; fin_cases i; exact hhd0; exact hhd1; exact hhd2; exact hs1.1
  · intro i; fin_cases i; exact htl0; exact htl1; exact htl2; exact hs1.1
  · intro i x hx; fin_cases i
    · exact hQ0 x hx
    · exact hQ1 x hx
    · exact hQ2 x hx
    · rw [List.mem_singleton.mp hx]; exact Finset.disjoint_right.mp hdisjQH hs1.1
  · intro i j hij x hxi hxj
    fin_cases i <;> fin_cases j <;> simp only [L, ohVec4] at hxi hxj
    all_goals first
      | exact (hij rfl).elim
      | exact h01 x hxi hxj | exact h01 x hxj hxi
      | exact h02 x hxi hxj | exact h02 x hxj hxi
      | exact h12 x hxi hxj | exact h12 x hxj hxi
      | (rw [List.mem_singleton.mp hxj] at hxi; exact hs1.2.1 hxi)
      | (rw [List.mem_singleton.mp hxj] at hxi; exact hs1.2.2.1 hxi)
      | (rw [List.mem_singleton.mp hxj] at hxi; exact hs1.2.2.2 hxi)
      | (rw [List.mem_singleton.mp hxi] at hxj; exact hs1.2.1 hxj)
      | (rw [List.mem_singleton.mp hxi] at hxj; exact hs1.2.2.1 hxj)
      | (rw [List.mem_singleton.mp hxi] at hxj; exact hs1.2.2.2 hxj)
  · rw [show (univ : Finset (Fin 4)) = {0, 1, 2, 3} by decide]
    simp only [sum_insert, mem_insert, mem_singleton, Fin.reduceEq, or_self, not_false_eq_true, sum_singleton, L, ohVec4]
    rw [hl0, hl1, hl2]; simp

/-- **§6.1 Consequence: Weight-2 Blue Pair Uniqueness (allowing one row missing `<= 2`).** -/
private lemma oh_blue_weight2_pair_unique {B : SimpleGraph V} {Q H : Finset V}
    (hQ : Q.card = 4) (hH : 6 ≤ H.card) (hdisjQH : Disjoint Q H)
    {q3 : V} (hq3 : q3 ∈ Q)
    (hQord : ∀ q ∈ Q, q ≠ q3 → (H.filter fun h => ¬ B.Adj q h).card ≤ 1)
    (hq3m : (H.filter fun h => ¬ B.Adj q3 h).card ≤ 2)
    (hHdeg : ∀ h ∈ H, 2 ≤ (Q.filter (B.Adj h)).card)
    (hnoB : ¬ (cycleGraph 12 ⊑ B))
    {z1 z2 a1 b1 a2 b2 : V} (hz12 : z1 ≠ z2)
    (hz1Q : z1 ∉ Q) (hz1H : z1 ∉ H) (hz2Q : z2 ∉ Q) (hz2H : z2 ∉ H)
    (ha1 : a1 ∈ H) (hb1 : b1 ∈ H) (hab1 : a1 ≠ b1) (hB1a : B.Adj z1 a1) (hB1b : B.Adj z1 b1)
    (ha2 : a2 ∈ H) (hb2 : b2 ∈ H) (hab2 : a2 ≠ b2) (hB2a : B.Adj z2 a2) (hB2b : B.Adj z2 b2) :
    ({a1, b1} : Finset V) = {a2, b2} := by
  by_contra hne
  have hz1_ne : ∀ h ∈ H, z1 ≠ h := fun h hh e => hz1H (e ▸ hh)
  have hz2_ne : ∀ h ∈ H, z2 ≠ h := fun h hh e => hz2H (e ▸ hh)
  have hrem_lb : ∀ (U : Finset V) (k : ℕ), U.card ≤ k → H.card - k ≤ (H \ U).card := fun U k hk => by
    have h1 := card_sdiff_add_card_inter H U
    have h2 := card_le_card (inter_subset_right (s₁ := H) (s₂ := U)); omega
  have hcase_share : ∀ (x c y : V), x ∈ H → c ∈ H → y ∈ H → x ≠ c → c ≠ y → x ≠ y →
      B.Adj z1 x → B.Adj z1 c → B.Adj z2 c → B.Adj z2 y → False := by
    intro x c y hx hc hy hxc hcy hxy h1x h1c h2c h2y
    apply hnoB
    refine oh_forest_5_1_1_1 hQ hdisjQH hq3 hQord hq3m hHdeg [x, z1, c, z2, y] rfl
      (by simp [(hz1_ne x hx).symm, hxc, (hz2_ne x hx).symm, hxy, hz1_ne c hc, hz12, hz1_ne y hy, (hz2_ne c hc).symm, hcy, hz2_ne y hy])
      (by simp [h1x.symm, h1c, h2c.symm, h2y]) hx hy
      (fun w hw => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl | rfl | rfl | rfl; exact Finset.disjoint_right.mp hdisjQH hx; exact hz1Q; exact Finset.disjoint_right.mp hdisjQH hc; exact hz2Q; exact Finset.disjoint_right.mp hdisjQH hy) ?_
    have hcard3 : ({x, c, y} : Finset V).card ≤ 3 := (card_insert_le _ _).trans (by rw [card_pair hcy])
    have hsub : H \ ({x, c, y} : Finset V) ⊆ H.filter fun h => h ∉ [x, z1, c, z2, y] := fun h hh =>
      mem_filter.mpr ⟨(mem_sdiff.mp hh).1, fun hm => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl | rfl
        · exact (mem_sdiff.mp hh).2 (by simp)
        · exact hz1H (mem_sdiff.mp hh).1
        · exact (mem_sdiff.mp hh).2 (by simp)
        · exact hz2H (mem_sdiff.mp hh).1
        · exact (mem_sdiff.mp hh).2 (by simp)⟩
    have := hrem_lb ({x, c, y} : Finset V) 3 hcard3; have := card_le_card hsub; omega
  by_cases ha1_in : a1 ∈ ({a2, b2} : Finset V)
  · simp only [mem_insert, mem_singleton] at ha1_in
    have hb1_not : b1 ∉ ({a2, b2} : Finset V) := fun hb1_in => hne (by
      ext x; simp only [mem_insert, mem_singleton] at hb1_in ⊢
      rcases ha1_in with rfl | rfl <;> rcases hb1_in with h | h
      · exact (hab1 h.symm).elim
      · subst h; exact Iff.rfl
      · subst h; exact or_comm
      · exact (hab1 h.symm).elim)
    simp only [mem_insert, mem_singleton, not_or] at hb1_not
    rcases ha1_in with h | h
    · exact hcase_share b1 a1 b2 hb1 ha1 hb2 hab1.symm (h ▸ hab2) hb1_not.2 hB1b hB1a (h ▸ hB2a) hB2b
    · exact hcase_share b1 a1 a2 hb1 ha1 ha2 hab1.symm (h ▸ hab2.symm) hb1_not.1 hB1b hB1a (h ▸ hB2b) hB2a
  · simp only [mem_insert, mem_singleton, not_or] at ha1_in
    by_cases hb1_in : b1 ∈ ({a2, b2} : Finset V)
    · simp only [mem_insert, mem_singleton] at hb1_in
      rcases hb1_in with h | h
      · exact hcase_share a1 b1 b2 ha1 hb1 hb2 hab1 (h ▸ hab2) ha1_in.2 hB1a hB1b (h ▸ hB2a) hB2b
      · exact hcase_share a1 b1 a2 ha1 hb1 ha2 hab1 (h ▸ hab2.symm) ha1_in.1 hB1a hB1b (h ▸ hB2b) hB2a
    · simp only [mem_insert, mem_singleton, not_or] at hb1_in
      apply hnoB
      refine oh_forest_3_3_1_1 hQ hdisjQH hq3 hQord hq3m hHdeg [a1, z1, b1] [a2, z2, b2] rfl rfl
        (by simp [(hz1_ne a1 ha1).symm, hab1, hz1_ne b1 hb1])
        (by simp [(hz2_ne a2 ha2).symm, hab2, hz2_ne b2 hb2])
        (by simp [hB1a.symm, hB1b]) (by simp [hB2a.symm, hB2b]) ha1 hb1 ha2 hb2
        (fun w hw => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl | rfl; exact Finset.disjoint_right.mp hdisjQH ha1; exact hz1Q; exact Finset.disjoint_right.mp hdisjQH hb1)
        (fun w hw => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl | rfl; exact Finset.disjoint_right.mp hdisjQH ha2; exact hz2Q; exact Finset.disjoint_right.mp hdisjQH hb2)
        (fun w hw1 hw2 => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hw1 hw2
          rcases hw1 with rfl | rfl | rfl <;> rcases hw2 with h | h | h
          · exact ha1_in.1 h
          · exact hz2_ne w ha1 h.symm
          · exact ha1_in.2 h
          · exact hz1_ne a2 ha2 h
          · exact hz12 h
          · exact hz1_ne b2 hb2 h
          · exact hb1_in.1 h
          · exact hz2_ne w hb1 h.symm
          · exact hb1_in.2 h) ?_
      have hcard4 : ({a1, b1, a2, b2} : Finset V).card ≤ 4 :=
        (card_insert_le _ _).trans (by have := card_insert_le b1 ({a2, b2} : Finset V); rw [card_pair hab2] at this; omega)
      have hsub : H \ ({a1, b1, a2, b2} : Finset V) ⊆ H.filter fun h => h ∉ [a1, z1, b1] ∧ h ∉ [a2, z2, b2] := fun h hh =>
        mem_filter.mpr ⟨(mem_sdiff.mp hh).1,
          fun hm => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; rcases hm with rfl | rfl | rfl; exact (mem_sdiff.mp hh).2 (by simp); exact hz1H (mem_sdiff.mp hh).1; exact (mem_sdiff.mp hh).2 (by simp),
          fun hm => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; rcases hm with rfl | rfl | rfl; exact (mem_sdiff.mp hh).2 (by simp); exact hz2H (mem_sdiff.mp hh).1; exact (mem_sdiff.mp hh).2 (by simp)⟩
      have := hrem_lb ({a1, b1, a2, b2} : Finset V) 4 hcard4; have := card_le_card hsub; omega

/-- Two distinct outside vertices with blue deg `>= 2` into a one-hole quartet `(Q, H)` (`|H| >= 6`)
    have identical 2-element blue neighborhoods. -/
private lemma oh_blue_two_outside_deg2 {B : SimpleGraph V} {Q H : Finset V}
    (hQ : Q.card = 4) (hH : 6 ≤ H.card) (hdisjQH : Disjoint Q H)
    {q3 : V} (hq3 : q3 ∈ Q)
    (hQord : ∀ q ∈ Q, q ≠ q3 → (H.filter fun h => ¬ B.Adj q h).card ≤ 1)
    (hq3m : (H.filter fun h => ¬ B.Adj q3 h).card ≤ 2)
    (hHdeg : ∀ h ∈ H, 2 ≤ (Q.filter (B.Adj h)).card)
    (hnoB : ¬ (cycleGraph 12 ⊑ B))
    {z1 z2 : V} (hz12 : z1 ≠ z2)
    (hz1Q : z1 ∉ Q) (hz1H : z1 ∉ H) (hz2Q : z2 ∉ Q) (hz2H : z2 ∉ H)
    (hd1 : 2 ≤ (H.filter (B.Adj z1)).card) (hd2 : 2 ≤ (H.filter (B.Adj z2)).card) :
    H.filter (B.Adj z1) = H.filter (B.Adj z2) ∧ (H.filter (B.Adj z1)).card = 2 := by
  obtain ⟨a1, ha1F, b1, hb1F, hab1⟩ := one_lt_card.mp (by omega : 1 < (H.filter (B.Adj z1)).card)
  obtain ⟨a2, ha2F, b2, hb2F, hab2⟩ := one_lt_card.mp (by omega : 1 < (H.filter (B.Adj z2)).card)
  have hEq0 : ({a1, b1} : Finset V) = {a2, b2} :=
    oh_blue_weight2_pair_unique hQ hH hdisjQH hq3 hQord hq3m hHdeg hnoB hz12 hz1Q hz1H hz2Q hz2H
      (mem_filter.mp ha1F).1 (mem_filter.mp hb1F).1 hab1 (mem_filter.mp ha1F).2 (mem_filter.mp hb1F).2
      (mem_filter.mp ha2F).1 (mem_filter.mp hb2F).1 hab2 (mem_filter.mp ha2F).2 (mem_filter.mp hb2F).2
  have h1 : H.filter (B.Adj z1) = {a1, b1} := by
    ext x; constructor
    · intro hx; by_contra hnot
      have hxa1 : x ≠ a1 := fun h => hnot (h ▸ mem_insert_self _ _)
      have hEq1 : ({x, a1} : Finset V) = {a2, b2} :=
        oh_blue_weight2_pair_unique hQ hH hdisjQH hq3 hQord hq3m hHdeg hnoB hz12 hz1Q hz1H hz2Q hz2H
          (mem_filter.mp hx).1 (mem_filter.mp ha1F).1 hxa1 (mem_filter.mp hx).2 (mem_filter.mp ha1F).2
          (mem_filter.mp ha2F).1 (mem_filter.mp hb2F).1 hab2 (mem_filter.mp ha2F).2 (mem_filter.mp hb2F).2
      exact hnot ((hEq1.trans hEq0.symm) ▸ mem_insert_self _ _)
    · intro hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl; exact ha1F; exact hb1F
  have h2 : H.filter (B.Adj z2) = {a2, b2} := by
    ext x; constructor
    · intro hx; by_contra hnot
      have hxa2 : x ≠ a2 := fun h => hnot (h ▸ mem_insert_self _ _)
      have hEq1 : ({a1, b1} : Finset V) = {x, a2} :=
        oh_blue_weight2_pair_unique hQ hH hdisjQH hq3 hQord hq3m hHdeg hnoB hz12 hz1Q hz1H hz2Q hz2H
          (mem_filter.mp ha1F).1 (mem_filter.mp hb1F).1 hab1 (mem_filter.mp ha1F).2 (mem_filter.mp hb1F).2
          (mem_filter.mp hx).1 (mem_filter.mp ha2F).1 hxa2 (mem_filter.mp hx).2 (mem_filter.mp ha2F).2
      exact hnot ((hEq0.symm.trans hEq1).symm ▸ mem_insert_self _ _)
    · intro hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl; exact ha2F; exact hb2F
  exact ⟨h1.trans (hEq0.trans h2.symm), by rw [h1, card_pair hab1]⟩

/-- No two disjoint blue edges cross between a one-hole blue quartet `(Q, H)` (`|H| >= 5`) and
    a set `Y_sub` whose pairs share an outside blue vertex. -/
private lemma oh_blue_cross_no_two_disjoint {B : SimpleGraph V} {Q H Y_sub : Finset V}
    (hQ : Q.card = 4) (hH : 5 ≤ H.card) (hdisjQH : Disjoint Q H)
    (hdisjHY : Disjoint H Y_sub) (hdisjQY : Disjoint Q Y_sub)
    {q3 : V} (hq3 : q3 ∈ Q)
    (hQord : ∀ q ∈ Q, q ≠ q3 → (H.filter fun h => ¬ B.Adj q h).card ≤ 1)
    (hq3m : (H.filter fun h => ¬ B.Adj q3 h).card ≤ 2)
    (hHdeg : ∀ h ∈ H, 2 ≤ (Q.filter (B.Adj h)).card)
    (hshare : ∀ y1 ∈ Y_sub, ∀ y2 ∈ Y_sub, y1 ≠ y2 →
      ∃ p : V, p ∉ Q ∧ p ∉ H ∧ p ∉ Y_sub ∧ B.Adj p y1 ∧ B.Adj p y2)
    (hnoB : ¬ (cycleGraph 12 ⊑ B))
    {h1 h2 y1 y2 : V} (hh1 : h1 ∈ H) (hh2 : h2 ∈ H) (hh12 : h1 ≠ h2)
    (hy1 : y1 ∈ Y_sub) (hy2 : y2 ∈ Y_sub) (hy12 : y1 ≠ y2)
    (hB1 : B.Adj h1 y1) (hB2 : B.Adj h2 y2) :
    False := by
  obtain ⟨p, hpQ, hpH, hpY, hBpy1, hBpy2⟩ := hshare y1 hy1 y2 hy2 hy12
  have hrem : 3 ≤ ((H.erase h1).erase h2).card := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hh12.symm, hh2⟩), card_erase_of_mem hh1]; omega
  obtain ⟨S3, hS3s, hS3c⟩ := exists_subset_card_eq hrem
  let S : Finset V := insert h1 (insert h2 S3)
  have hh2S3 : h2 ∉ S3 := fun hm => (mem_erase.mp (hS3s hm)).1 rfl
  have hh1S3 : h1 ∉ insert h2 S3 := fun hm => by
    rcases mem_insert.mp hm with h | h; exact hh12 h; exact (mem_erase.mp (erase_subset _ _ (hS3s h))).1 rfl
  have hSc : S.card = 5 := by rw [card_insert_of_notMem hh1S3, card_insert_of_notMem hh2S3, hS3c]
  have hSH : S ⊆ H := insert_subset hh1 (insert_subset hh2 (hS3s.trans ((erase_subset _ _).trans (erase_subset _ _))))
  have hQordS : ∀ q ∈ Q, q ≠ q3 → (S.filter fun y => ¬ B.Adj q y).card ≤ 1 := fun q hq hne =>
    (card_le_card fun y hy => mem_filter.mpr ⟨hSH (mem_filter.mp hy).1, (mem_filter.mp hy).2⟩).trans (hQord q hq hne)
  have hq3mS : (S.filter fun y => ¬ B.Adj q3 y).card ≤ 2 :=
    (card_le_card fun y hy => mem_filter.mpr ⟨hSH (mem_filter.mp hy).1, (mem_filter.mp hy).2⟩).trans hq3m
  have hpath := oh_blue_quartet_eight_path hQ hSc hq3 hQordS hq3mS (fun y hy => hHdeg y (hSH hy))
    (mem_insert_self _ _) (mem_insert_of_mem (mem_insert_self _ _)) hh12
  obtain ⟨xs, ys, hxs, hys, hy0, hy4, hadj⟩ := hpath
  -- Close the 8-path `ys 0 (= h1) .. ys 4 (= h2)` with `h2 - y2 - p - y1 - h1` (`8 + 4 = 12`)!
  let f : Fin 12 → V := fun i =>
    if h9 : i.val < 9 then
      if he : i.val % 2 = 0 then (ys ⟨i.val / 2, by omega⟩).1 else (xs ⟨i.val / 2, by omega⟩).1
    else if i.val = 9 then y2
    else if i.val = 10 then p
    else y1
  have hf_blk : ∀ i : Fin 12,
      (i.val < 9 ∧ i.val % 2 = 0 → f i ∈ H) ∧
      (i.val < 9 ∧ i.val % 2 = 1 → f i ∈ Q) ∧
      (i.val = 9 → f i = y2) ∧ (i.val = 10 → f i = p) ∧ (i.val = 11 → f i = y1) := fun i => by
    dsimp only [f]
    refine ⟨fun ⟨h1, h2⟩ => ?_, fun ⟨h1, h2⟩ => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
    · rw [dite_eq_left h1, dite_eq_left h2]; exact hSH (ys _).2
    · rw [dite_eq_left h1, dite_eq_right (by omega)]; exact (xs _).2
    · rw [dite_eq_right (by omega), ite_eq_left h]
    · rw [dite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h]
    · rw [dite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  apply hnoB
  refine (cycle_copy_iff_mod (L := 12) (by decide) B).mpr ⟨f, ?_, ?_⟩
  · intro i j hEq
    have hi := i.isLt; have hj := j.isLt
    by_cases ci0 : i.val < 9 ∧ i.val % 2 = 0
    · have him : f i ∈ H := (hf_blk i).1 ci0
      by_cases cj0 : j.val < 9 ∧ j.val % 2 = 0
      · dsimp only [f] at hEq; rw [dite_eq_left ci0.1, dite_eq_left ci0.2, dite_eq_left cj0.1, dite_eq_left cj0.2] at hEq
        have := congrArg Fin.val (hys (Subtype.ext hEq)); dsimp only at this; exact Fin.ext (by omega)
      · by_cases cj1 : j.val < 9 ∧ j.val % 2 = 1
        · exact (Finset.disjoint_right.mp hdisjQH him (hEq ▸ (hf_blk j).2.1 cj1)).elim
        · by_cases cj9 : j.val = 9
          · exact (Finset.disjoint_left.mp hdisjHY him (((hf_blk j).2.2.1 cj9 ▸ hEq) ▸ hy2)).elim
          · by_cases cj10 : j.val = 10
            · exact (hpH ((hf_blk j).2.2.2.1 cj10 ▸ hEq ▸ him)).elim
            · exact (Finset.disjoint_left.mp hdisjHY him (((hf_blk j).2.2.2.2 (by omega) ▸ hEq) ▸ hy1)).elim
    · by_cases ci1 : i.val < 9 ∧ i.val % 2 = 1
      · have him : f i ∈ Q := (hf_blk i).2.1 ci1
        by_cases cj0 : j.val < 9 ∧ j.val % 2 = 0
        · exact (Finset.disjoint_left.mp hdisjQH him (hEq ▸ (hf_blk j).1 cj0)).elim
        · by_cases cj1 : j.val < 9 ∧ j.val % 2 = 1
          · dsimp only [f] at hEq; rw [dite_eq_left ci1.1, dite_eq_right (by omega), dite_eq_left cj1.1, dite_eq_right (by omega)] at hEq
            have := congrArg Fin.val (hxs (Subtype.ext hEq)); dsimp only at this; exact Fin.ext (by omega)
          · by_cases cj9 : j.val = 9
            · exact (Finset.disjoint_left.mp hdisjQY him (((hf_blk j).2.2.1 cj9 ▸ hEq) ▸ hy2)).elim
            · by_cases cj10 : j.val = 10
              · exact (hpQ ((hf_blk j).2.2.2.1 cj10 ▸ hEq ▸ him)).elim
              · exact (Finset.disjoint_left.mp hdisjQY him (((hf_blk j).2.2.2.2 (by omega) ▸ hEq) ▸ hy1)).elim
      · by_cases ci9 : i.val = 9
        · have him : f i = y2 := (hf_blk i).2.2.1 ci9
          by_cases cj0 : j.val < 9 ∧ j.val % 2 = 0
          · exact (Finset.disjoint_right.mp hdisjHY hy2 (him ▸ hEq ▸ (hf_blk j).1 cj0)).elim
          · by_cases cj1 : j.val < 9 ∧ j.val % 2 = 1
            · exact (Finset.disjoint_right.mp hdisjQY hy2 (him ▸ hEq ▸ (hf_blk j).2.1 cj1)).elim
            · by_cases cj9 : j.val = 9
              · exact Fin.ext (by omega)
              · by_cases cj10 : j.val = 10
                · exact (hpY ((hf_blk j).2.2.2.1 cj10 ▸ hEq.symm ▸ him ▸ hy2)).elim
                · exact (hy12 (((hf_blk j).2.2.2.2 (by omega)).symm.trans (hEq.symm.trans him))).elim
        · by_cases ci10 : i.val = 10
          · have him : f i = p := (hf_blk i).2.2.2.1 ci10
            by_cases cj0 : j.val < 9 ∧ j.val % 2 = 0
            · exact (hpH (him ▸ hEq ▸ (hf_blk j).1 cj0)).elim
            · by_cases cj1 : j.val < 9 ∧ j.val % 2 = 1
              · exact (hpQ (him ▸ hEq ▸ (hf_blk j).2.1 cj1)).elim
              · by_cases cj9 : j.val = 9
                · exact (hpY (him ▸ hEq ▸ (hf_blk j).2.2.1 cj9 ▸ hy2)).elim
                · by_cases cj10 : j.val = 10
                  · exact Fin.ext (by omega)
                  · exact (hpY (him ▸ hEq ▸ (hf_blk j).2.2.2.2 (by omega) ▸ hy1)).elim
          · have ci11 : i.val = 11 := by omega
            have him : f i = y1 := (hf_blk i).2.2.2.2 ci11
            by_cases cj0 : j.val < 9 ∧ j.val % 2 = 0
            · exact (Finset.disjoint_right.mp hdisjHY hy1 (him ▸ hEq ▸ (hf_blk j).1 cj0)).elim
            · by_cases cj1 : j.val < 9 ∧ j.val % 2 = 1
              · exact (Finset.disjoint_right.mp hdisjQY hy1 (him ▸ hEq ▸ (hf_blk j).2.1 cj1)).elim
              · by_cases cj9 : j.val = 9
                · exact (hy12 (him.symm.trans (hEq.trans ((hf_blk j).2.2.1 cj9)))).elim
                · by_cases cj10 : j.val = 10
                  · exact (hpY ((hf_blk j).2.2.2.1 cj10 ▸ hEq.symm ▸ him ▸ hy1)).elim
                  · exact Fin.ext (by omega)
  · intro i; fin_cases i
    · exact (hadj 0).1.symm
    · exact (hadj 0).2
    · exact (hadj 1).1.symm
    · exact (hadj 1).2
    · exact (hadj 2).1.symm
    · exact (hadj 2).2
    · exact (hadj 3).1.symm
    · exact (hadj 3).2
    · change B.Adj (ys ⟨4, by decide⟩).1 y2; rw [hy4]; exact hB2
    · exact hBpy2.symm
    · exact hBpy1
    · change B.Adj y1 (ys ⟨0, by decide⟩).1; rw [hy0]; exact hB1.symm

/-- Helper: given `z ∉ H ∪ Q` with blue pair `a ≠ b ∈ H` (`7 <= H.card`) in a one-hole blue quartet,
    NO two disjoint blue edges in `H` both distinct from `{a, b}` can exist! -/
private lemma oh_blue_pair_no_two_disj_edges {B : SimpleGraph V} {Q H : Finset V}
    (hQ : Q.card = 4) (hH : 7 ≤ H.card) (hdisjQH : Disjoint Q H)
    {q3 : V} (hq3 : q3 ∈ Q)
    (hQord : ∀ q ∈ Q, q ≠ q3 → (H.filter fun h => ¬ B.Adj q h).card ≤ 1)
    (hq3m : (H.filter fun h => ¬ B.Adj q3 h).card ≤ 2)
    (hHdeg : ∀ h ∈ H, 2 ≤ (Q.filter (B.Adj h)).card)
    (hnoB : ¬ (cycleGraph 12 ⊑ B))
    {z a b : V} (hzQ : z ∉ Q) (hzH : z ∉ H)
    (ha : a ∈ H) (hb : b ∈ H) (hab : a ≠ b) (hza : B.Adj z a) (hzb : B.Adj z b)
    {u1 v1 u2 v2 : V} (hu1 : u1 ∈ H) (hv1 : v1 ∈ H) (hu2 : u2 ∈ H) (hv2 : v2 ∈ H)
    (huv1 : u1 ≠ v1) (huv2 : u2 ≠ v2) (hdisj12 : Disjoint ({u1, v1} : Finset V) {u2, v2})
    (hB1 : B.Adj u1 v1) (hB2 : B.Adj u2 v2)
    (hne1 : ({u1, v1} : Finset V) ≠ {a, b}) (hne2 : ({u2, v2} : Finset V) ≠ {a, b}) :
    False := by
  have hz_ne_H : ∀ x ∈ H, z ≠ x := fun x hx h => hzH (h ▸ hx)
  have hu1u2 : u1 ≠ u2 := fun h => Finset.disjoint_left.mp hdisj12 (mem_insert_self _ _) (h ▸ mem_insert_self _ _)
  have hu1v2 : u1 ≠ v2 := fun h => Finset.disjoint_left.mp hdisj12 (mem_insert_self _ _) (h ▸ mem_insert_of_mem (mem_singleton_self _))
  have hv1u2 : v1 ≠ u2 := fun h => Finset.disjoint_left.mp hdisj12 (mem_insert_of_mem (mem_singleton_self _)) (h ▸ mem_insert_self _ _)
  have hv1v2 : v1 ≠ v2 := fun h => Finset.disjoint_left.mp hdisj12 (mem_insert_of_mem (mem_singleton_self _)) (h ▸ mem_insert_of_mem (mem_singleton_self _))
  have hrem_lb : ∀ (U : Finset V) (k : ℕ), U.card ≤ k → H.card - k ≤ (H \ U).card := fun U k hk => by
    have h1 := card_sdiff_add_card_inter H U
    have h2 := card_le_card (inter_subset_right (s₁ := H) (s₂ := U)); omega
  have hcase_one : ∀ (p q r s t : V), p ∈ H → q ∈ H → r ∈ H → s ∈ H → t ∈ H →
      p ≠ q → r ≠ s → p ≠ r → p ≠ s → q ≠ r → q ≠ s →
      t ≠ p → t ≠ q → t ≠ r → t ≠ s → B.Adj z p → B.Adj z t → B.Adj p q → B.Adj r s → False := by
    intro p q r s t hp hq hr hs ht hpq hrs hpr hps hqr hqs htp htq htr hts hzp hzt hBpq hBrs
    apply hnoB
    refine oh_forest_4_2_1_1 hQ hdisjQH hq3 hQord hq3m hHdeg [t, z, p, q] [r, s] rfl rfl
      (by simp [(hz_ne_H t ht).symm, htp, htq, hz_ne_H p hp, hz_ne_H q hq, hpq]) (by simp [hrs])
      (by simp [hzt.symm, hzp, hBpq]) (by simp [hBrs]) ht hq hr hs
      (fun w hw => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl | rfl | rfl; exact Finset.disjoint_right.mp hdisjQH ht; exact hzQ; exact Finset.disjoint_right.mp hdisjQH hp; exact Finset.disjoint_right.mp hdisjQH hq)
      (fun w hw => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl; exact Finset.disjoint_right.mp hdisjQH hr; exact Finset.disjoint_right.mp hdisjQH hs)
      (fun w hw1 hw2 => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hw1 hw2; rcases hw1 with rfl | rfl | rfl | rfl <;> rcases hw2 with h | h; exact htr h; exact hts h; exact hz_ne_H r hr h; exact hz_ne_H s hs h; exact hpr h; exact hps h; exact hqr h; exact hqs h) ?_
    have hcard5 : ({t, p, q, r, s} : Finset V).card ≤ 5 :=
      (card_insert_le _ _).trans (by have := card_insert_le p ({q, r, s} : Finset V); have := card_insert_le q ({r, s} : Finset V); rw [card_pair hrs] at this; omega)
    have hsub : H \ ({t, p, q, r, s} : Finset V) ⊆ H.filter fun h => h ∉ [t, z, p, q] ∧ h ∉ [r, s] := fun h hh =>
      mem_filter.mpr ⟨(mem_sdiff.mp hh).1,
        fun hm => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; rcases hm with rfl | rfl | rfl | rfl; exact (mem_sdiff.mp hh).2 (by simp); exact hzH (mem_sdiff.mp hh).1; exact (mem_sdiff.mp hh).2 (by simp); exact (mem_sdiff.mp hh).2 (by simp),
        fun hm => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; rcases hm with rfl | rfl <;> exact (mem_sdiff.mp hh).2 (by simp)⟩
    have := hrem_lb ({t, p, q, r, s} : Finset V) 5 hcard5; have := card_le_card hsub; omega
  have hcase_both : ∀ (p q r s : V), p ∈ H → q ∈ H → r ∈ H → s ∈ H →
      p ≠ q → r ≠ s → p ≠ r → p ≠ s → q ≠ r → q ≠ s →
      B.Adj z p → B.Adj z r → B.Adj p q → B.Adj r s → False := by
    intro p q r s hp hq hr hs hpq hrs hpr hps hqr hqs hzp hzr hBpq hBrs
    apply hnoB
    refine oh_forest_5_1_1_1 hQ hdisjQH hq3 hQord hq3m hHdeg [q, p, z, r, s] rfl
      (by simp [hpq.symm, (hz_ne_H q hq).symm, hqr, hqs, (hz_ne_H p hp).symm, hpr, hps, hz_ne_H r hr, hz_ne_H s hs, hrs])
      (by simp [hBpq.symm, hzp.symm, hzr, hBrs]) hq hs
      (fun w hw => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl | rfl | rfl | rfl; exact Finset.disjoint_right.mp hdisjQH hq; exact Finset.disjoint_right.mp hdisjQH hp; exact hzQ; exact Finset.disjoint_right.mp hdisjQH hr; exact Finset.disjoint_right.mp hdisjQH hs) ?_
    have hcard4 : ({q, p, r, s} : Finset V).card ≤ 4 :=
      (card_insert_le _ _).trans (by have := card_insert_le p ({r, s} : Finset V); rw [card_pair hrs] at this; omega)
    have hsub : H \ ({q, p, r, s} : Finset V) ⊆ H.filter fun h => h ∉ [q, p, z, r, s] := fun h hh =>
      mem_filter.mpr ⟨(mem_sdiff.mp hh).1, fun hm => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl | rfl
        · exact (mem_sdiff.mp hh).2 (by simp)
        · exact (mem_sdiff.mp hh).2 (by simp)
        · exact hzH (mem_sdiff.mp hh).1
        · exact (mem_sdiff.mp hh).2 (by simp)
        · exact (mem_sdiff.mp hh).2 (by simp)⟩
    have := hrem_lb ({q, p, r, s} : Finset V) 4 hcard4; have := card_le_card hsub; omega
  by_cases ha1 : a ∈ ({u1, v1} : Finset V)
  · have hb1 : b ∉ ({u1, v1} : Finset V) := fun hb1' => hne1 (by
      ext x; simp only [mem_insert, mem_singleton] at ha1 hb1' ⊢
      rcases ha1 with rfl | rfl <;> rcases hb1' with h | h
      · exact (hab h.symm).elim
      · subst h; exact Iff.rfl
      · subst h; exact or_comm
      · exact (hab h.symm).elim)
    simp only [mem_insert, mem_singleton, not_or] at hb1
    by_cases hb2 : b ∈ ({u2, v2} : Finset V)
    · simp only [mem_insert, mem_singleton] at ha1 hb2
      rcases ha1 with ha1 | ha1 <;> rcases hb2 with hb2 | hb2
      · exact hcase_both u1 v1 u2 v2 hu1 hv1 hu2 hv2 huv1 huv2 hu1u2 hu1v2 hv1u2 hv1v2 (ha1 ▸ hza) (hb2 ▸ hzb) hB1 hB2
      · exact hcase_both u1 v1 v2 u2 hu1 hv1 hv2 hu2 huv1 huv2.symm hu1v2 hu1u2 hv1v2 hv1u2 (ha1 ▸ hza) (hb2 ▸ hzb) hB1 hB2.symm
      · exact hcase_both v1 u1 u2 v2 hv1 hu1 hu2 hv2 huv1.symm huv2 hv1u2 hv1v2 hu1u2 hu1v2 (ha1 ▸ hza) (hb2 ▸ hzb) hB1.symm hB2
      · exact hcase_both v1 u1 v2 u2 hv1 hu1 hv2 hu2 huv1.symm huv2.symm hv1v2 hv1u2 hu1v2 hu1u2 (ha1 ▸ hza) (hb2 ▸ hzb) hB1.symm hB2.symm
    · simp only [mem_insert, mem_singleton, not_or] at hb2
      simp only [mem_insert, mem_singleton] at ha1
      rcases ha1 with ha1 | ha1
      · exact hcase_one u1 v1 u2 v2 b hu1 hv1 hu2 hv2 hb huv1 huv2 hu1u2 hu1v2 hv1u2 hv1v2 hb1.1 hb1.2 hb2.1 hb2.2 (ha1 ▸ hza) hzb hB1 hB2
      · exact hcase_one v1 u1 u2 v2 b hv1 hu1 hu2 hv2 hb huv1.symm huv2 hv1u2 hv1v2 hu1u2 hu1v2 hb1.2 hb1.1 hb2.1 hb2.2 (ha1 ▸ hza) hzb hB1.symm hB2
  · by_cases ha2 : a ∈ ({u2, v2} : Finset V)
    · have hb2 : b ∉ ({u2, v2} : Finset V) := fun hb2' => hne2 (by
        ext x; simp only [mem_insert, mem_singleton] at ha2 hb2' ⊢
        rcases ha2 with rfl | rfl <;> rcases hb2' with h | h
        · exact (hab h.symm).elim
        · subst h; exact Iff.rfl
        · subst h; exact or_comm
        · exact (hab h.symm).elim)
      simp only [mem_insert, mem_singleton, not_or] at hb2
      by_cases hb1 : b ∈ ({u1, v1} : Finset V)
      · simp only [mem_insert, mem_singleton] at ha2 hb1
        rcases ha2 with ha2 | ha2 <;> rcases hb1 with hb1 | hb1
        · exact hcase_both u2 v2 u1 v1 hu2 hv2 hu1 hv1 huv2 huv1 hu1u2.symm hv1u2.symm hu1v2.symm hv1v2.symm (ha2 ▸ hza) (hb1 ▸ hzb) hB2 hB1
        · exact hcase_both u2 v2 v1 u1 hu2 hv2 hv1 hu1 huv2 huv1.symm hv1u2.symm hu1u2.symm hv1v2.symm hu1v2.symm (ha2 ▸ hza) (hb1 ▸ hzb) hB2 hB1.symm
        · exact hcase_both v2 u2 u1 v1 hv2 hu2 hu1 hv1 huv2.symm huv1 hu1v2.symm hv1v2.symm hu1u2.symm hv1u2.symm (ha2 ▸ hza) (hb1 ▸ hzb) hB2.symm hB1
        · exact hcase_both v2 u2 v1 u1 hv2 hu2 hv1 hu1 huv2.symm huv1.symm hv1v2.symm hu1v2.symm hv1u2.symm hu1u2.symm (ha2 ▸ hza) (hb1 ▸ hzb) hB2.symm hB1.symm
      · simp only [mem_insert, mem_singleton, not_or] at hb1
        simp only [mem_insert, mem_singleton] at ha2
        rcases ha2 with ha2 | ha2
        · exact hcase_one u2 v2 u1 v1 b hu2 hv2 hu1 hv1 hb huv2 huv1 hu1u2.symm hv1u2.symm hu1v2.symm hv1v2.symm hb2.1 hb2.2 hb1.1 hb1.2 (ha2 ▸ hza) hzb hB2 hB1
        · exact hcase_one v2 u2 u1 v1 b hv2 hu2 hu1 hv1 hb huv2.symm huv1 hu1v2.symm hv1v2.symm hu1u2.symm hv1u2.symm hb2.2 hb2.1 hb1.1 hb1.2 (ha2 ▸ hza) hzb hB2.symm hB1
    · simp only [mem_insert, mem_singleton, not_or] at ha1 ha2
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
        · simp only [mem_insert, mem_singleton, not_or] at hb1 hb2
          apply hnoB
          refine oh_forest_3_2_2_1 hQ hdisjQH hq3 hQord hq3m hHdeg [a, z, b] [u1, v1] [u2, v2] rfl rfl rfl
            (by simp [(hz_ne_H a ha).symm, hab, hz_ne_H b hb]) (by simp [huv1]) (by simp [huv2])
            (by simp [hza.symm, hzb]) (by simp [hB1]) (by simp [hB2]) ha hb hu1 hv1 hu2 hv2
            (fun w hw => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl | rfl; exact Finset.disjoint_right.mp hdisjQH ha; exact hzQ; exact Finset.disjoint_right.mp hdisjQH hb)
            (fun w hw => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl; exact Finset.disjoint_right.mp hdisjQH hu1; exact Finset.disjoint_right.mp hdisjQH hv1)
            (fun w hw => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl; exact Finset.disjoint_right.mp hdisjQH hu2; exact Finset.disjoint_right.mp hdisjQH hv2)
            (fun w hw1 hw2 => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hw1 hw2; rcases hw1 with rfl | rfl | rfl <;> rcases hw2 with h | h; exact ha1.1 h; exact ha1.2 h; exact hz_ne_H u1 hu1 h; exact hz_ne_H v1 hv1 h; exact hb1.1 h; exact hb1.2 h)
            (fun w hw1 hw2 => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hw1 hw2; rcases hw1 with rfl | rfl | rfl <;> rcases hw2 with h | h; exact ha2.1 h; exact ha2.2 h; exact hz_ne_H u2 hu2 h; exact hz_ne_H v2 hv2 h; exact hb2.1 h; exact hb2.2 h)
            (fun w hw1 hw2 => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hw1 hw2; rcases hw1 with rfl | rfl <;> rcases hw2 with h | h; exact hu1u2 h; exact hu1v2 h; exact hv1u2 h; exact hv1v2 h) ?_
          have hcard6 : ({a, b, u1, v1, u2, v2} : Finset V).card ≤ 6 :=
            (card_insert_le _ _).trans (by
              have := card_insert_le b ({u1, v1, u2, v2} : Finset V)
              have := card_insert_le u1 ({v1, u2, v2} : Finset V)
              have := card_insert_le v1 ({u2, v2} : Finset V)
              rw [card_pair huv2] at this; omega)
          have hsub : H \ ({a, b, u1, v1, u2, v2} : Finset V) ⊆ H.filter fun h => h ∉ [a, z, b] ∧ h ∉ [u1, v1] ∧ h ∉ [u2, v2] := fun h hh =>
            mem_filter.mpr ⟨(mem_sdiff.mp hh).1,
              fun hm => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; rcases hm with rfl | rfl | rfl; exact (mem_sdiff.mp hh).2 (by simp); exact hzH (mem_sdiff.mp hh).1; exact (mem_sdiff.mp hh).2 (by simp),
              fun hm => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; rcases hm with rfl | rfl <;> exact (mem_sdiff.mp hh).2 (by simp),
              fun hm => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; rcases hm with rfl | rfl <;> exact (mem_sdiff.mp hh).2 (by simp)⟩
          have := hrem_lb ({a, b, u1, v1, u2, v2} : Finset V) 6 hcard6; have := card_le_card hsub; omega

/-- Helper: given `z ∉ H ∪ Q` with blue pair `a ≠ b ∈ H` (`7 <= H.card`) in a one-hole blue quartet,
    NO `P_3` (`u-w-v`) inside `B[H]` with `w ∉ {a, b}` and `{u, v} ≠ {a, b}` can exist! -/
private lemma oh_blue_pair_no_p3_outside {B : SimpleGraph V} {Q H : Finset V}
    (hQ : Q.card = 4) (hH : 7 ≤ H.card) (hdisjQH : Disjoint Q H)
    {q3 : V} (hq3 : q3 ∈ Q)
    (hQord : ∀ q ∈ Q, q ≠ q3 → (H.filter fun h => ¬ B.Adj q h).card ≤ 1)
    (hq3m : (H.filter fun h => ¬ B.Adj q3 h).card ≤ 2)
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
    refine oh_forest_5_1_1_1 hQ hdisjQH hq3 hQord hq3m hHdeg [y, z, p, w, q] rfl
      (by simp [(hz_ne_H y hy).symm, hyp, hyw, hyq, hz_ne_H p hp, hz_ne_H w hw, hz_ne_H q hq, hpw, hpq, hqw.symm])
      (by simp [hzy.symm, hzp, hBpw, hBwq]) hy hq
      (fun t ht => by simp only [List.mem_cons, List.not_mem_nil, or_false] at ht; rcases ht with rfl | rfl | rfl | rfl | rfl; exact Finset.disjoint_right.mp hdisjQH hy; exact hzQ; exact Finset.disjoint_right.mp hdisjQH hp; exact Finset.disjoint_right.mp hdisjQH hw; exact Finset.disjoint_right.mp hdisjQH hq) ?_
    have hcard4 : ({y, p, w, q} : Finset V).card ≤ 4 :=
      (card_insert_le _ _).trans (by have := card_insert_le p ({w, q} : Finset V); rw [card_pair hqw.symm] at this; omega)
    have hsub : H \ ({y, p, w, q} : Finset V) ⊆ H.filter fun h => h ∉ [y, z, p, w, q] := fun h hh =>
      mem_filter.mpr ⟨(mem_sdiff.mp hh).1, fun hm => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl | rfl
        · exact (mem_sdiff.mp hh).2 (by simp)
        · exact hzH (mem_sdiff.mp hh).1
        · exact (mem_sdiff.mp hh).2 (by simp)
        · exact (mem_sdiff.mp hh).2 (by simp)
        · exact (mem_sdiff.mp hh).2 (by simp)⟩
    have := hrem_lb ({y, p, w, q} : Finset V) 4 hcard4; have := card_le_card hsub; omega
  by_cases ha_in : a ∈ ({u, v} : Finset V)
  · have hb_out : b ∉ ({u, v} : Finset V) := fun hb' => huv_ne (by
      ext x; simp only [mem_insert, mem_singleton] at ha_in hb' ⊢
      rcases ha_in with rfl | rfl <;> rcases hb' with h | h
      · exact (hab h.symm).elim
      · subst h; exact Iff.rfl
      · subst h; exact or_comm
      · exact (hab h.symm).elim)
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
      refine oh_forest_3_3_1_1 hQ hdisjQH hq3 hQord hq3m hHdeg [a, z, b] [u, w, v] rfl rfl
        (by simp [(hz_ne_H a ha).symm, hab, hz_ne_H b hb]) (by simp [huw, huv, hwv])
        (by simp [hza.symm, hzb]) (by simp [hBuw, hBwv]) ha hb hu hv
        (fun t ht => by simp only [List.mem_cons, List.not_mem_nil, or_false] at ht; rcases ht with rfl | rfl | rfl; exact Finset.disjoint_right.mp hdisjQH ha; exact hzQ; exact Finset.disjoint_right.mp hdisjQH hb)
        (fun t ht => by simp only [List.mem_cons, List.not_mem_nil, or_false] at ht; rcases ht with rfl | rfl | rfl; exact Finset.disjoint_right.mp hdisjQH hu; exact Finset.disjoint_right.mp hdisjQH hw; exact Finset.disjoint_right.mp hdisjQH hv)
        (fun t ht1 ht2 => by simp only [List.mem_cons, List.not_mem_nil, or_false] at ht1 ht2; rcases ht1 with rfl | rfl | rfl <;> rcases ht2 with h | h | h; exact ha_in.1 h; exact hwa.symm h; exact ha_in.2 h; exact hz_ne_H u hu h; exact hz_ne_H w hw h; exact hz_ne_H v hv h; exact hb_in.1 h; exact hwb.symm h; exact hb_in.2 h) ?_
      have hcard5 : ({a, b, u, w, v} : Finset V).card ≤ 5 :=
        (card_insert_le _ _).trans (by have := card_insert_le b ({u, w, v} : Finset V); have := card_insert_le u ({w, v} : Finset V); rw [card_pair hwv] at this; omega)
      have hsub : H \ ({a, b, u, w, v} : Finset V) ⊆ H.filter fun h => h ∉ [a, z, b] ∧ h ∉ [u, w, v] := fun h hh =>
        mem_filter.mpr ⟨(mem_sdiff.mp hh).1,
          fun hm => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; rcases hm with rfl | rfl | rfl; exact (mem_sdiff.mp hh).2 (by simp); exact hzH (mem_sdiff.mp hh).1; exact (mem_sdiff.mp hh).2 (by simp),
          fun hm => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; rcases hm with rfl | rfl | rfl <;> exact (mem_sdiff.mp hh).2 (by simp)⟩
      have := hrem_lb ({a, b, u, w, v} : Finset V) 5 hcard5; have := card_le_card hsub; omega

/-- **§6.1 Blue Internal Structure at `deg_B(z, H) >= 2` (allowing one row missing `<= 2`).** -/
private lemma oh_blue_deg2_star_or_tri {B : SimpleGraph V} {Q H : Finset V}
    (hQ : Q.card = 4) (hH : 7 ≤ H.card) (hdisjQH : Disjoint Q H)
    {q3 : V} (hq3 : q3 ∈ Q)
    (hQord : ∀ q ∈ Q, q ≠ q3 → (H.filter fun h => ¬ B.Adj q h).card ≤ 1)
    (hq3m : (H.filter fun h => ¬ B.Adj q3 h).card ≤ 2)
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
  have hne_pair_of_out : ∀ x y : V, x ∉ ({a, b} : Finset V) → ({x, y} : Finset V) ≠ {a, b} :=
    fun x y hx hEq => hx (hEq ▸ mem_insert_self _ _)
  by_cases hex0 : ∃ x ∈ H0, ∃ y ∈ H0, B.Adj x y
  · obtain ⟨x, hx0, y, hy0, hBxy⟩ := hex0
    have hx := hmem0 x hx0; have hy := hmem0 y hy0
    have hxy_ne_ab : ({x, y} : Finset V) ≠ {a, b} := hne_pair_of_out x y (by simp [hx.2.1, hx.2.2])
    have he_erase_a : edgeCountIn B (H.erase a) ≤ 1 := by
      have hmul := two_mul_edgeCountIn B (H.erase a)
      have hsub : ((H.erase a ×ˢ H.erase a).filter fun p => B.Adj p.1 p.2) ⊆ {(x, y), (y, x)} := by
        intro p hp; obtain ⟨hpP, hBp⟩ := mem_filter.mp hp; obtain ⟨hp1, hp2⟩ := mem_product.mp hpP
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
            exact oh_blue_pair_no_p3_outside hQ hH hdisjQH hq3 hQord hq3m hHdeg hnoB hzQ hzH ha hb hab hza hzb
              hy.1 hx.1 hp2H hBxy.ne.symm hBp.ne (Ne.symm h2y) hBxy.symm hBp hx.2.2 hx.2.1
              (hne_pair_of_out y p.2 (by simp [hy.2.1, hy.2.2]))
        · by_cases h1y : p.1 = y
          · by_cases h2x : p.2 = x
            · exact mem_insert.mpr (Or.inr (mem_singleton.mpr (Prod.ext h1y h2x)))
            · exfalso; subst h1y
              exact oh_blue_pair_no_p3_outside hQ hH hdisjQH hq3 hQord hq3m hHdeg hnoB hzQ hzH ha hb hab hza hzb
                hx.1 hy.1 hp2H hBxy.ne hBp.ne (Ne.symm h2x) hBxy hBp hy.2.2 hy.2.1
                (hne_pair_of_out x p.2 (by simp [hx.2.1, hx.2.2]))
          · by_cases h2x : p.2 = x
            · exfalso; subst h2x
              exact oh_blue_pair_no_p3_outside hQ hH hdisjQH hq3 hQord hq3m hHdeg hnoB hzQ hzH ha hb hab hza hzb
                hy.1 hx.1 hp1H hBxy.ne.symm hBp.ne.symm (Ne.symm h1y) hBxy.symm hBp.symm hx.2.2 hx.2.1
                (hne_pair_of_out y p.1 (by simp [hy.2.1, hy.2.2]))
            · by_cases h2y : p.2 = y
              · exfalso; subst h2y
                exact oh_blue_pair_no_p3_outside hQ hH hdisjQH hq3 hQord hq3m hHdeg hnoB hzQ hzH ha hb hab hza hzb
                  hx.1 hy.1 hp1H hBxy.ne hBp.ne.symm (Ne.symm h1x) hBxy hBp.symm hy.2.2 hy.2.1
                  (hne_pair_of_out x p.1 (by simp [hx.2.1, hx.2.2]))
              · exfalso
                exact oh_blue_pair_no_two_disj_edges hQ hH hdisjQH hq3 hQord hq3m hHdeg hnoB hzQ hzH ha hb hab hza hzb
                  hx.1 hy.1 hp1H hp2H hBxy.ne hBp.ne
                  (Finset.disjoint_left.mpr fun w hw1 hw2 => by
                    simp only [mem_insert, mem_singleton] at hw1 hw2
                    rcases hw1 with rfl | rfl <;> rcases hw2 with h | h; exact h1x h.symm; exact h2x h.symm; exact h1y h.symm; exact h2y h.symm)
                  hBxy hBp hxy_ne_ab hp_ne_ab
      have hle := card_le_card hsub; have hle2 : ({(x, y), (y, x)} : Finset (V × V)).card ≤ 2 := card_le_two
      change orderedEdgesIn B (H.erase a) ≤ _ at hle; omega
    have hsplit := edgeCountIn_erase B ha; have hda := degIn_le_card_sub_one B H ha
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
    · have hb_in : b ∈ H.erase a := mem_erase.mpr ⟨hab.symm, hb⟩
      have hsplit_a := edgeCountIn_erase B (S := H.erase a) hb_in
      change edgeCountIn B (H.erase a) = edgeCountIn B H0 + degIn B (H.erase a) b at hsplit_a
      have hb_deg2 : 2 ≤ (H0.filter (B.Adj b)).card := by
        rw [← degIn_erase_self] at hsplit_a; change _ = _ + (H0.filter (B.Adj b)).card at hsplit_a; omega
      obtain ⟨x1, hx1F, x2, hx2F, hx12⟩ := one_lt_card.mp (by omega : 1 < (H0.filter (B.Adj b)).card)
      have hx1 := hmem0 x1 (mem_filter.mp hx1F).1; have hbx1 := (mem_filter.mp hx1F).2
      have hx2 := hmem0 x2 (mem_filter.mp hx2F).1; have hbx2 := (mem_filter.mp hx2F).2
      have ha_deg0 : degIn B H0 a = 0 := by
        unfold degIn; rw [card_eq_zero, filter_eq_empty_iff]; intro y hy0 hBay
        have hy := hmem0 y hy0
        by_cases hyx1 : y = x1
        · subst hyx1
          exact oh_blue_pair_no_two_disj_edges hQ hH hdisjQH hq3 hQord hq3m hHdeg hnoB hzQ hzH ha hb hab hza hzb
            ha hy.1 hb hx2.1 hy.2.2.symm hx2.2.1.symm
            (Finset.disjoint_left.mpr fun w hw1 hw2 => by
              simp only [mem_insert, mem_singleton] at hw1 hw2
              rcases hw1 with rfl | rfl <;> rcases hw2 with h | h; exact hab h; exact hx2.2.2 h.symm; exact hy.2.1 h; exact hx12 h)
            hBay hbx2 (hne_pair_of_out y a (by simp [hy.2.1, hy.2.2]) ∘ (pair_comm _ _).trans)
            (hne_pair_of_out x2 b (by simp [hx2.2.1, hx2.2.2]) ∘ (pair_comm _ _).trans)
        · exact oh_blue_pair_no_two_disj_edges hQ hH hdisjQH hq3 hQord hq3m hHdeg hnoB hzQ hzH ha hb hab hza hzb
            ha hy.1 hb hx1.1 hy.2.2.symm hx1.2.1.symm
            (Finset.disjoint_left.mpr fun w hw1 hw2 => by
              simp only [mem_insert, mem_singleton] at hw1 hw2
              rcases hw1 with rfl | rfl <;> rcases hw2 with h | h; exact hab h; exact hx1.2.2 h.symm; exact hy.2.1 h; exact hyx1 h)
            hBay hbx1 (hne_pair_of_out y a (by simp [hy.2.1, hy.2.2]) ∘ (pair_comm _ _).trans)
            (hne_pair_of_out x1 b (by simp [hx1.2.1, hx1.2.2]) ∘ (pair_comm _ _).trans)
      have ha_in : a ∈ H.erase b := mem_erase.mpr ⟨hab, ha⟩
      have hsplit_b := edgeCountIn_erase B (S := H.erase b) ha_in
      have hH0eq : (H.erase b).erase a = H0 := erase_right_comm
      rw [hH0eq, hH0_e, ← degIn_erase_self, hH0eq, ha_deg0] at hsplit_b
      have hsplit := edgeCountIn_erase B hb; have hdb := degIn_le_card_sub_one B H hb
      exact ⟨⟨b, hb, by omega⟩, by omega⟩

/-- **§6.1 Blue Internal Edge Bounds at `deg_B(z, H) >= 3` and `>= 4` (allowing one row missing `<= 2`).** -/
private lemma oh_blue_deg3_and_4_internal {B : SimpleGraph V} {Q H : Finset V}
    (hQ : Q.card = 4) (hH : 7 ≤ H.card) (hdisjQH : Disjoint Q H)
    {q3 : V} (hq3 : q3 ∈ Q)
    (hQord : ∀ q ∈ Q, q ≠ q3 → (H.filter fun h => ¬ B.Adj q h).card ≤ 1)
    (hq3m : (H.filter fun h => ¬ B.Adj q3 h).card ≤ 2)
    (hHdeg : ∀ h ∈ H, 2 ≤ (Q.filter (B.Adj h)).card)
    (hnoB : ¬ (cycleGraph 12 ⊑ B))
    {z : V} (hzQ : z ∉ Q) (hzH : z ∉ H) :
    (3 ≤ (H.filter (B.Adj z)).card → edgeCountIn B H ≤ 3) ∧
    (4 ≤ (H.filter (B.Adj z)).card → edgeCountIn B H ≤ 1) := by
  let N : Finset V := H.filter (B.Adj z)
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
    exact oh_blue_pair_no_two_disj_edges hQ hH hdisjQH hq3 hQord hq3m hHdeg hnoB hzQ hzH ha hb hab hza hzb
      hu1 hv1 hu2 hv2 huv1 huv2 hdisj12 hB1 hB2 hne1 hne2
  have hp3_lock : 3 ≤ N.card → ∀ u w v : V, u ∈ H → w ∈ H → v ∈ H →
      u ≠ w → w ≠ v → u ≠ v → B.Adj u w → B.Adj w v →
      w ∈ N ∧ ∀ a ∈ N.erase w, ∀ b ∈ N.erase w, a ≠ b → ({u, v} : Finset V) = {a, b} := by
    intro hN3 u w v hu hw hv huw hwv huv hBuw hBwv
    have hpair_lock : ∀ a ∈ N.erase w, ∀ b ∈ N.erase w, a ≠ b → ({u, v} : Finset V) = {a, b} := by
      intro a haN b hbN hab; by_contra hne
      have ha' := mem_filter.mp (erase_subset _ _ haN); have hb' := mem_filter.mp (erase_subset _ _ hbN)
      exact oh_blue_pair_no_p3_outside hQ hH hdisjQH hq3 hQord hq3m hHdeg hnoB hzQ hzH ha'.1 hb'.1 hab ha'.2 hb'.2
        hu hw hv huw hwv huv hBuw hBwv (mem_erase.mp haN).1.symm (mem_erase.mp hbN).1.symm hne
    have hwN : w ∈ N := by
      by_contra hwnot
      have hcard3 : 3 ≤ (N.erase w).card := by rw [erase_eq_of_notMem hwnot]; exact hN3
      obtain ⟨S3, hS3s, hS3c⟩ := exists_subset_card_eq hcard3
      let e3 : Fin 3 ≃ S3 := (S3.equivFinOfCardEq hS3c).symm
      have h01 := hpair_lock (e3 0).1 (hS3s (e3 0).2) (e3 1).1 (hS3s (e3 1).2) (fun h => (by decide : (0 : Fin 3) ≠ 1) (e3.injective (Subtype.ext h)))
      have h02 := hpair_lock (e3 0).1 (hS3s (e3 0).2) (e3 2).1 (hS3s (e3 2).2) (fun h => (by decide : (0 : Fin 3) ≠ 2) (e3.injective (Subtype.ext h)))
      have : (e3 1).1 ∈ ({(e3 0).1, (e3 2).1} : Finset V) := (h01.symm.trans h02) ▸ mem_insert_of_mem (mem_singleton_self _)
      simp only [mem_insert, mem_singleton] at this
      rcases this with h | h
      · exact (by decide : (1 : Fin 3) ≠ 0) (e3.injective (Subtype.ext h))
      · exact (by decide : (1 : Fin 3) ≠ 2) (e3.injective (Subtype.ext h))
    exact ⟨hwN, hpair_lock⟩
  have hcardN : N.card = (H.filter (B.Adj z)).card := rfl
  constructor
  · intro hN3
    rw [← hcardN] at hN3
    by_cases hp3 : ∃ u ∈ H, ∃ w ∈ H, ∃ v ∈ H, u ≠ v ∧ B.Adj u w ∧ B.Adj w v
    · obtain ⟨u, hu, w, hw, v, hv, huv, hBuw, hBwv⟩ := hp3
      obtain ⟨hwN, hlock⟩ := hp3_lock hN3 u w v hu hw hv hBuw.ne hBwv.ne huv hBuw hBwv
      -- Every edge in `H` must lie inside `{u, w, v}`!
      have hsub3 : ∀ x ∈ H, ∀ y ∈ H, B.Adj x y → x ∈ ({u, w, v} : Finset V) ∧ y ∈ ({u, w, v} : Finset V) := by
        intro x hx y hy hBxy
        have hmem_deg : ∀ a b : V, a ∈ H → b ∈ H → B.Adj a b → a = w → b ∈ ({u, v} : Finset V) := fun a b ha hb hBab haw => by
          subst haw; by_contra hnot
          have hbu : b ≠ u := fun h => hnot (h ▸ mem_insert_self _ _)
          have hbv : b ≠ v := fun h => hnot (h ▸ mem_insert_of_mem (mem_singleton_self _))
          obtain ⟨_, hlock2⟩ := hp3_lock hN3 u a b hu ha hb hBuw.ne hBab.ne hbu.symm hBuw hBab
          have hcard2 : 2 ≤ (N.erase a).card := by rw [card_erase_of_mem hwN]; omega
          obtain ⟨p, hp, q, hq, hpq⟩ := one_lt_card.mp (by omega : 1 < (N.erase a).card)
          have h1 := hlock p hp q hq hpq
          have h2 := hlock2 p hp q hq hpq
          exact hnot ((h2.trans h1.symm) ▸ mem_insert_of_mem (mem_singleton_self _))
        by_cases hxw : x = w
        · exact ⟨hxw ▸ mem_insert_of_mem (mem_insert_self _ _), by
            have := hmem_deg x y hx hy hBxy hxw
            simp only [mem_insert, mem_singleton] at this ⊢; tauto⟩
        · by_cases hyw : y = w
          · exact ⟨by
              have := hmem_deg y x hy hx hBxy.symm hyw
              simp only [mem_insert, mem_singleton] at this ⊢; tauto,
              hyw ▸ mem_insert_of_mem (mem_insert_self _ _)⟩
          · -- Neither `x` nor `y` is `w`! If `{x, y}` is disjoint from `{u, w}` or `{w, v}`, `hno_disj` fires!
            have hxuv : x ∈ ({u, v} : Finset V) := by
              by_contra hnot; simp only [mem_insert, mem_singleton, not_or] at hnot
              by_cases hyu : y = u
              · exact (hno_disj hN3 x u w v hx hu hw hv (hyu ▸ hBxy.ne) hBwv.ne
                  (Finset.disjoint_left.mpr fun t ht1 ht2 => by
                    simp only [mem_insert, mem_singleton] at ht1 ht2
                    rcases ht1 with rfl | rfl <;> rcases ht2 with h | h; exact hxw h; exact hnot.2 h; exact hBuw.ne h; exact huv h)
                  (hyu ▸ hBxy) hBwv).elim
              · exact (hno_disj hN3 x y u w hx hy hu hw hBxy.ne hBuw.ne
                  (Finset.disjoint_left.mpr fun t ht1 ht2 => by
                    simp only [mem_insert, mem_singleton] at ht1 ht2
                    rcases ht1 with rfl | rfl <;> rcases ht2 with h | h; exact hnot.1 h; exact hxw h; exact hyu h; exact hyw h)
                  hBxy hBuw).elim
            have hyuv : y ∈ ({u, v} : Finset V) := by
              by_contra hnot; simp only [mem_insert, mem_singleton, not_or] at hnot
              by_cases hxu : x = u
              · exact (hno_disj hN3 u y w v hu hy hw hv (hxu ▸ hBxy.ne) hBwv.ne
                  (Finset.disjoint_left.mpr fun t ht1 ht2 => by
                    simp only [mem_insert, mem_singleton] at ht1 ht2
                    rcases ht1 with rfl | rfl <;> rcases ht2 with h | h; exact hBuw.ne h; exact huv h; exact hyw h; exact hnot.2 h)
                  (hxu ▸ hBxy) hBwv).elim
              · exact (hno_disj hN3 x y u w hx hy hu hw hBxy.ne hBuw.ne
                  (Finset.disjoint_left.mpr fun t ht1 ht2 => by
                    simp only [mem_insert, mem_singleton] at ht1 ht2
                    rcases ht1 with rfl | rfl <;> rcases ht2 with h | h; exact hxu h; exact hxw h; exact hnot.1 h; exact hyw h)
                  hBxy hBuw).elim
            simp only [mem_insert, mem_singleton] at hxuv hyuv ⊢; tauto
      have hmul := two_mul_edgeCountIn B H
      have hle := edgeCountIn_le_choose_two B ({u, w, v} : Finset V)
      have hc3 : ({u, w, v} : Finset V).card ≤ 3 := (card_insert_le _ _).trans (by rw [card_pair hBwv.ne])
      have hsub : ((H ×ˢ H).filter fun p => B.Adj p.1 p.2) ⊆ (({u, w, v} : Finset V) ×ˢ {u, w, v}).filter fun p => B.Adj p.1 p.2 :=
        fun p hp => mem_filter.mpr ⟨mem_product.mpr (hsub3 p.1 (mem_product.mp (mem_filter.mp hp).1).1 p.2 (mem_product.mp (mem_filter.mp hp).1).2 (mem_filter.mp hp).2), (mem_filter.mp hp).2⟩
      have hord := card_le_card hsub
      have hmul3 := two_mul_edgeCountIn B ({u, w, v} : Finset V)
      change orderedEdgesIn B H ≤ orderedEdgesIn B ({u, w, v} : Finset V) at hord
      have hprod : ({u, w, v} : Finset V).card * (({u, w, v} : Finset V).card - 1) ≤ 6 := by
        interval_cases ({u, w, v} : Finset V).card <;> decide
      omega
    · -- No `P_3` and no 2 disjoint edges -> `edgeCountIn B H <= 1`!
      push Not at hp3
      by_contra hgt1
      have hmul := two_mul_edgeCountIn B H
      have hpos : 0 < ((H ×ˢ H).filter fun p => B.Adj p.1 p.2).card := by change 0 < orderedEdgesIn B H; omega
      obtain ⟨e1, he1⟩ := card_pos.mp hpos
      have he1P := mem_product.mp (mem_filter.mp he1).1; have hBe1 := (mem_filter.mp he1).2
      have hgt2 : 2 < ((H ×ˢ H).filter fun p => B.Adj p.1 p.2).card := by change 2 < orderedEdgesIn B H; omega
      have hsub2 : ({(e1.1, e1.2), (e1.2, e1.1)} : Finset (V × V)) ⊆ (H ×ˢ H).filter fun p => B.Adj p.1 p.2 := fun p hp => by
        simp only [mem_insert, mem_singleton] at hp; rcases hp with rfl | rfl
        · exact he1
        · exact mem_filter.mpr ⟨mem_product.mpr ⟨he1P.2, he1P.1⟩, hBe1.symm⟩
      have hsd : 0 < (((H ×ˢ H).filter fun p => B.Adj p.1 p.2) \ {(e1.1, e1.2), (e1.2, e1.1)}).card := by
        have h1 := card_sdiff_add_card_eq_card hsub2
        have h2 : ({(e1.1, e1.2), (e1.2, e1.1)} : Finset (V × V)).card ≤ 2 := card_le_two; omega
      obtain ⟨e2, he2S⟩ := card_pos.mp hsd
      have he2 := (mem_sdiff.mp he2S).1; have he2_not := (mem_sdiff.mp he2S).2
      have he2P := mem_product.mp (mem_filter.mp he2).1; have hBe2 := (mem_filter.mp he2).2
      simp only [mem_insert, mem_singleton, not_or] at he2_not
      by_cases h11 : e2.1 = e1.1
      · exact hp3 e1.2 he1P.2 e1.1 he1P.1 e2.2 he2P.2 (fun h => he2_not.1 (Prod.ext h11 h.symm)) hBe1.symm (h11 ▸ hBe2)
      · by_cases h12 : e2.1 = e1.2
        · exact hp3 e1.1 he1P.1 e1.2 he1P.2 e2.2 he2P.2 (fun h => he2_not.2 (Prod.ext h12 h.symm)) hBe1 (h12 ▸ hBe2)
        · by_cases h21 : e2.2 = e1.1
          · exact hp3 e1.2 he1P.2 e1.1 he1P.1 e2.1 he2P.1 (fun h => he2_not.2 (Prod.ext h.symm h21)) hBe1.symm (h21 ▸ hBe2.symm)
          · by_cases h22 : e2.2 = e1.2
            · exact hp3 e1.1 he1P.1 e1.2 he1P.2 e2.1 he2P.1 (fun h => he2_not.1 (Prod.ext h.symm h22)) hBe1 (h22 ▸ hBe2.symm)
            · exact hno_disj hN3 e1.1 e1.2 e2.1 e2.2 he1P.1 he1P.2 he2P.1 he2P.2 hBe1.ne hBe2.ne
                (Finset.disjoint_left.mpr fun t ht1 ht2 => by
                  simp only [mem_insert, mem_singleton] at ht1 ht2
                  rcases ht1 with rfl | rfl <;> rcases ht2 with h | h; exact h11 h.symm; exact h21 h.symm; exact h12 h.symm; exact h22 h.symm)
                hBe1 hBe2
  · intro hN4
    rw [← hcardN] at hN4
    -- If `4 <= N.card`, NO `P_3` can exist (since `N.erase w` has `>= 3` vertices, giving two distinct pairs!)
    have hno_p3 : ∀ u ∈ H, ∀ w ∈ H, ∀ v ∈ H, u ≠ v → ¬ (B.Adj u w ∧ B.Adj w v) := by
      intro u hu w hw v hv huv ⟨hBuw, hBwv⟩
      obtain ⟨hwN, hlock⟩ := hp3_lock (by omega) u w v hu hw hv hBuw.ne hBwv.ne huv hBuw hBwv
      have hcard3 : 3 ≤ (N.erase w).card := by rw [card_erase_of_mem hwN]; omega
      obtain ⟨S3, hS3s, hS3c⟩ := exists_subset_card_eq hcard3
      let e3 : Fin 3 ≃ S3 := (S3.equivFinOfCardEq hS3c).symm
      have h01 := hlock (e3 0).1 (hS3s (e3 0).2) (e3 1).1 (hS3s (e3 1).2) (fun h => (by decide : (0 : Fin 3) ≠ 1) (e3.injective (Subtype.ext h)))
      have h02 := hlock (e3 0).1 (hS3s (e3 0).2) (e3 2).1 (hS3s (e3 2).2) (fun h => (by decide : (0 : Fin 3) ≠ 2) (e3.injective (Subtype.ext h)))
      have : (e3 1).1 ∈ ({(e3 0).1, (e3 2).1} : Finset V) := (h01.symm.trans h02) ▸ mem_insert_of_mem (mem_singleton_self _)
      simp only [mem_insert, mem_singleton] at this
      rcases this with h | h
      · exact (by decide : (1 : Fin 3) ≠ 0) (e3.injective (Subtype.ext h))
      · exact (by decide : (1 : Fin 3) ≠ 2) (e3.injective (Subtype.ext h))
    by_contra hgt1
    have hmul := two_mul_edgeCountIn B H
    have hpos : 0 < ((H ×ˢ H).filter fun p => B.Adj p.1 p.2).card := by change 0 < orderedEdgesIn B H; omega
    obtain ⟨e1, he1⟩ := card_pos.mp hpos
    have he1P := mem_product.mp (mem_filter.mp he1).1; have hBe1 := (mem_filter.mp he1).2
    have hgt2 : 2 < ((H ×ˢ H).filter fun p => B.Adj p.1 p.2).card := by change 2 < orderedEdgesIn B H; omega
    have hsub2 : ({(e1.1, e1.2), (e1.2, e1.1)} : Finset (V × V)) ⊆ (H ×ˢ H).filter fun p => B.Adj p.1 p.2 := fun p hp => by
      simp only [mem_insert, mem_singleton] at hp; rcases hp with rfl | rfl
      · exact he1
      · exact mem_filter.mpr ⟨mem_product.mpr ⟨he1P.2, he1P.1⟩, hBe1.symm⟩
    have hsd : 0 < (((H ×ˢ H).filter fun p => B.Adj p.1 p.2) \ {(e1.1, e1.2), (e1.2, e1.1)}).card := by
      have h1 := card_sdiff_add_card_eq_card hsub2
      have h2 : ({(e1.1, e1.2), (e1.2, e1.1)} : Finset (V × V)).card ≤ 2 := card_le_two; omega
    obtain ⟨e2, he2S⟩ := card_pos.mp hsd
    have he2 := (mem_sdiff.mp he2S).1; have he2_not := (mem_sdiff.mp he2S).2
    have he2P := mem_product.mp (mem_filter.mp he2).1; have hBe2 := (mem_filter.mp he2).2
    simp only [mem_insert, mem_singleton, not_or] at he2_not
    by_cases h11 : e2.1 = e1.1
    · exact hno_p3 e1.2 he1P.2 e1.1 he1P.1 e2.2 he2P.2 (fun h => he2_not.1 (Prod.ext h11 h.symm)) ⟨hBe1.symm, h11 ▸ hBe2⟩
    · by_cases h12 : e2.1 = e1.2
      · exact hno_p3 e1.1 he1P.1 e1.2 he1P.2 e2.2 he2P.2 (fun h => he2_not.2 (Prod.ext h12 h.symm)) ⟨hBe1, h12 ▸ hBe2⟩
      · by_cases h21 : e2.2 = e1.1
        · exact hno_p3 e1.2 he1P.2 e1.1 he1P.1 e2.1 he2P.1 (fun h => he2_not.2 (Prod.ext h.symm h21)) ⟨hBe1.symm, h21 ▸ hBe2.symm⟩
        · by_cases h22 : e2.2 = e1.2
          · exact hno_p3 e1.1 he1P.1 e1.2 he1P.2 e2.1 he2P.1 (fun h => he2_not.1 (Prod.ext h.symm h22)) ⟨hBe1, h22 ▸ hBe2.symm⟩
          · exact hno_disj (by omega) e1.1 e1.2 e2.1 e2.2 he1P.1 he1P.2 he2P.1 he2P.2 hBe1.ne hBe2.ne
              (Finset.disjoint_left.mpr fun t ht1 ht2 => by
                simp only [mem_insert, mem_singleton] at ht1 ht2
                rcases ht1 with rfl | rfl <;> rcases ht2 with h | h; exact h11 h.symm; exact h21 h.symm; exact h12 h.symm; exact h22 h.symm)
              hBe1 hBe2

/-- Two-dummy-row bipartite relation on `(P ⊕ Fin 2) × S`. -/
private def ohAug2 (P : Finset V) {S : Finset V} (R : SimpleGraph V) (u1 v1 u2 v2 : S) : (P ⊕ Fin 2) → S → Prop
  | Sum.inl p, s => R.Adj p.1 s.1
  | Sum.inr ⟨0, _⟩, s => s = u1 ∨ s = v1
  | Sum.inr ⟨1, _⟩, s => s = u2 ∨ s = v2

omit [DecidableEq V] in
/-- Convert `HasBipCycle (ohAug2 P R u1 v1 u2 v2) 7` into `cycleGraph 12 ⊑ R`. -/
private lemma oh_two_dummies_to_c12 {R : SimpleGraph V} {P S : Finset V}
    (hP : P.card = 5) (hdisj : Disjoint P S)
    {u1 v1 u2 v2 : S} (hR1 : R.Adj u1.1 v1.1) (hR2 : R.Adj u2.1 v2.1)
    (hcyc : HasBipCycle (ohAug2 P R u1 v1 u2 v2) 7) :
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
    have hsplit : ∑ i : Fin 7, (blk i).length = ∑ i : Fin 7, (1 + if (xs i).isLeft then 1 else 0) :=
      sum_congr rfl fun i _ => by dsimp only [blk, mkBlk]; cases xs i <;> simp
    rw [hsplit, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one, ← card_filter]
    have hcardL : (univ.filter fun i : Fin 7 => (xs i).isLeft = true).card = 5 := by
      have hbijL : (univ : Finset P).card = (univ.filter fun i : Fin 7 => (xs i).isLeft = true).card := by
        refine card_bij (fun p _ => Function.surjInv hbij.2 (Sum.inl p)) ?_ ?_ ?_
        · intro p _; exact mem_filter.mpr ⟨mem_univ _, by rw [Function.surjInv_eq hbij.2]; rfl⟩
        · intro p1 _ p2 _ hEq
          have h := congrArg xs hEq
          rw [Function.surjInv_eq hbij.2, Function.surjInv_eq hbij.2] at h; exact Sum.inl.inj h
        · intro i hi
          cases hx : xs i with
          | inr _ => exfalso; have := (mem_filter.mp hi).2; rw [hx] at this; exact Bool.noConfusion this
          | inl p => refine ⟨p, mem_univ _, hxs ?_⟩; rw [Function.surjInv_eq hbij.2, hx]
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
    intro i j hij x hxi hxj; dsimp only [blk, mkBlk] at hxi hxj
    cases hi : xs i with
    | inr _ =>
      rw [hi] at hxi; rw [List.mem_singleton.mp hxi] at hxj
      cases hj : xs j with
      | inr _ => rw [hj] at hxj; exact hij (hys (Subtype.ext (List.mem_singleton.mp hxj)))
      | inl pj =>
        rw [hj] at hxj; simp only [List.mem_cons, List.not_mem_nil, or_false] at hxj
        rcases hxj with h | h; exact Finset.disjoint_right.mp hdisj (ys i).2 (h ▸ pj.2); exact hij (hys (Subtype.ext h))
    | inl pi =>
      rw [hi] at hxi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hxi
      cases hj : xs j with
      | inr _ =>
        rw [hj] at hxj; rw [List.mem_singleton.mp hxj] at hxi
        rcases hxi with h | h; exact Finset.disjoint_left.mp hdisj pi.2 (h.symm ▸ (ys j).2); exact hij (hys (Subtype.ext h.symm))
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
    dsimp only [blk, mkBlk]
    cases hi : xs i with
    | inr _ => exact List.isChain_singleton _
    | inl p =>
      have h1 := (hadj i).1; rw [hi] at h1
      exact List.isChain_pair.mpr h1
  have hlink : ∀ i : Fin 7, R.Adj (ys i).1 ((blk ⟨(i.val + 1) % 7, Nat.mod_lt _ (by decide)⟩).head (hblk_ne _)) := fun i => by
    let j : Fin 7 := ⟨(i.val + 1) % 7, Nat.mod_lt _ (by decide)⟩
    have hstep1 : ohAug2 P R u1 v1 u2 v2 (xs j) (ys i) := (hadj i).2
    have hstep2 : ohAug2 P R u1 v1 u2 v2 (xs j) (ys j) := (hadj j).1
    change R.Adj (ys i).1 ((mkBlk (xs j) (ys j)).head (hmk_ne (xs j) (ys j)))
    cases hj : xs j with
    | inl p =>
      rw [hj] at hstep1; exact hstep1.symm
    | inr d =>
      rw [hj] at hstep1 hstep2
      have hne_y : ys i ≠ ys j := fun h => by
        have hv := congrArg Fin.val (hys h); dsimp only [j] at hv; fin_cases i <;> simp at hv
      fin_cases d
      · rcases hstep1 with h1 | h1 <;> rcases hstep2 with h2 | h2
        · exact (hne_y (h1.trans h2.symm)).elim
        · rw [h1, h2]; exact hR1
        · rw [h1, h2]; exact hR1.symm
        · exact (hne_y (h1.trans h2.symm)).elim
      · rcases hstep1 with h1 | h1 <;> rcases hstep2 with h2 | h2
        · exact (hne_y (h1.trans h2.symm)).elim
        · rw [h1, h2]; exact hR2
        · rw [h1, h2]; exact hR2.symm
        · exact (hne_y (h1.trans h2.symm)).elim
  have hmem_hd : ∀ (l : List V) (h : l ≠ []) (y : V), y ∈ l.head? → y = l.head h := fun l h y hy => by
    rw [List.head?_eq_some_head h] at hy; exact Option.some.inj (Option.mem_def.mp hy).symm
  have hC_ch : C.IsChain R.Adj := by
    have h01 : (blk 0 ++ blk 1).IsChain R.Adj := List.IsChain.append (hblk_ch 0) (hblk_ch 1) fun x hx y hy => by
      obtain ⟨_, rfl⟩ := List.mem_getLast?_eq_getLast hx
      rw [hblk_last 0, hmem_hd (blk 1) (hblk_ne 1) y hy]; exact hlink 0
    have h02 : (blk 0 ++ blk 1 ++ blk 2).IsChain R.Adj := List.IsChain.append h01 (hblk_ch 2) fun x hx y hy => by
      obtain ⟨_, rfl⟩ := List.mem_getLast?_eq_getLast hx
      rw [List.getLast_append_of_ne_nil _ (hblk_ne 1), hblk_last 1, hmem_hd (blk 2) (hblk_ne 2) y hy]; exact hlink 1
    have h03 : (blk 0 ++ blk 1 ++ blk 2 ++ blk 3).IsChain R.Adj := List.IsChain.append h02 (hblk_ch 3) fun x hx y hy => by
      obtain ⟨_, rfl⟩ := List.mem_getLast?_eq_getLast hx
      rw [List.getLast_append_of_ne_nil _ (hblk_ne 2), hblk_last 2, hmem_hd (blk 3) (hblk_ne 3) y hy]; exact hlink 2
    have h04 : (blk 0 ++ blk 1 ++ blk 2 ++ blk 3 ++ blk 4).IsChain R.Adj := List.IsChain.append h03 (hblk_ch 4) fun x hx y hy => by
      obtain ⟨_, rfl⟩ := List.mem_getLast?_eq_getLast hx
      rw [List.getLast_append_of_ne_nil _ (hblk_ne 3), hblk_last 3, hmem_hd (blk 4) (hblk_ne 4) y hy]; exact hlink 3
    have h05 : (blk 0 ++ blk 1 ++ blk 2 ++ blk 3 ++ blk 4 ++ blk 5).IsChain R.Adj := List.IsChain.append h04 (hblk_ch 5) fun x hx y hy => by
      obtain ⟨_, rfl⟩ := List.mem_getLast?_eq_getLast hx
      rw [List.getLast_append_of_ne_nil _ (hblk_ne 4), hblk_last 4, hmem_hd (blk 5) (hblk_ne 5) y hy]; exact hlink 4
    exact List.IsChain.append h05 (hblk_ch 6) fun x hx y hy => by
      obtain ⟨_, rfl⟩ := List.mem_getLast?_eq_getLast hx
      rw [List.getLast_append_of_ne_nil _ (hblk_ne 5), hblk_last 5, hmem_hd (blk 6) (hblk_ne 6) y hy]; exact hlink 5
  have hC_ne : C ≠ [] := by intro h; rw [h] at hC_len; simp at hC_len
  have hC_wrap : R.Adj (C.getLast hC_ne) (C.head hC_ne) := by
    have hlastC : C.getLast hC_ne = (ys 6).1 := by
      simp only [C]; rw [List.getLast_append_of_ne_nil _ (hblk_ne 6), hblk_last 6]
    have hheadC : C.head hC_ne = (blk 0).head (hblk_ne 0) := by
      simp only [C]
      rw [List.head_append_of_ne_nil (by simp [hblk_ne]), List.head_append_of_ne_nil (by simp [hblk_ne]),
          List.head_append_of_ne_nil (by simp [hblk_ne]), List.head_append_of_ne_nil (by simp [hblk_ne]),
          List.head_append_of_ne_nil (by simp [hblk_ne]), List.head_append_of_ne_nil (hblk_ne 0)]
    rw [hlastC, hheadC]; exact hlink 6
  refine (cycle_copy_iff_mod (L := 12) (by decide) R).mpr ⟨fun i => C.get ⟨i.val, by omega⟩, ?_, ?_⟩
  · intro i j hEq
    have h1 := (List.nodup_iff_injective_get.mp hC_nd) hEq
    have hv := congrArg Fin.val h1; dsimp only at hv; exact Fin.ext hv
  · intro i; dsimp only; have hi := i.isLt
    by_cases hlt : i.val + 1 < 12
    · have hmod : (i.val + 1) % 12 = i.val + 1 := Nat.mod_eq_of_lt hlt
      have hidx : (⟨(i.val + 1) % 12, by omega⟩ : Fin C.length) = ⟨i.val + 1, by omega⟩ := Fin.ext (by dsimp only; exact hmod)
      rw [hidx]; exact List.isChain_iff_getElem.mp hC_ch i.val (by omega)
    · have hi11 : i.val = 11 := by omega
      have hmod : (i.val + 1) % 12 = 0 := by rw [show i.val + 1 = 12 by omega, Nat.mod_self]
      have h1 : C.get ⟨i.val, by omega⟩ = C.getLast hC_ne := by rw [List.getLast_eq_getElem]; simp [List.get_eq_getElem, hi11, hC_len]
      have h2 : C.get ⟨(i.val + 1) % 12, by omega⟩ = C.head hC_ne := by rw [List.head_eq_getElem]; simp [List.get_eq_getElem, hmod]
      rw [h1, h2]; exact hC_wrap

/-- Build `HasBipCycle K 7` on `(P ⊕ Fin 2) × S` (`|P| = 5, |S| = 7`) whenever `K` is complete on
    `(inl P) × S` and `inr 0` sees `{u1, v1}`, `inr 1` sees `{u2, v2}` with `{u1, v1} ≠ {u2, v2}`! -/
private lemma oh_two_dummies_complete_has_cycle {P S : Finset V}
    (hP : P.card = 5) (hS : S.card = 7)
    {u1 v1 u2 v2 : S} (h1 : u1 ≠ v1) (h2 : u2 ≠ v2)
    (hne : ({u1, v1} : Finset S) ≠ {u2, v2})
    {K : (P ⊕ Fin 2) → S → Prop}
    (hall : ∀ (p : P) (s : S), K (Sum.inl p) s)
    (hd0 : K (Sum.inr 0) u1 ∧ K (Sum.inr 0) v1)
    (hd1 : K (Sum.inr 1) u2 ∧ K (Sum.inr 1) v2) :
    HasBipCycle K 7 := by
  let eP : Fin 5 ≃ P := (P.equivFinOfCardEq hP).symm
  have hmk : ∀ (y0 y1 y2 y3 y4 y5 y6 : S) (x0 x1 x2 x3 x4 x5 x6 : P ⊕ Fin 2),
      Function.Injective (ohVec7 x0 x1 x2 x3 x4 x5 x6) →
      Function.Injective (ohVec7 y0 y1 y2 y3 y4 y5 y6) →
      (K x0 y0 ∧ K x1 y0) → (K x1 y1 ∧ K x2 y1) → (K x2 y2 ∧ K x3 y2) →
      (K x3 y3 ∧ K x4 y3) → (K x4 y4 ∧ K x5 y4) → (K x5 y5 ∧ K x6 y5) → (K x6 y6 ∧ K x0 y6) →
      HasBipCycle K 7 := by
    intro y0 y1 y2 y3 y4 y5 y6 x0 x1 x2 x3 x4 x5 x6 hx hy c0 c1 c2 c3 c4 c5 c6
    refine ⟨ohVec7 x0 x1 x2 x3 x4 x5 x6, ohVec7 y0 y1 y2 y3 y4 y5 y6, hx, hy, fun i => ?_⟩
    fin_cases i <;> assumption
  have hP_ne : ∀ i j : Fin 5, i ≠ j → (Sum.inl (eP i) : P ⊕ Fin 2) ≠ Sum.inl (eP j) := fun i j hij h =>
    hij (eP.injective (Sum.inl.inj h))
  have h01_inr : (Sum.inr (0 : Fin 2) : P ⊕ Fin 2) ≠ Sum.inr 1 := fun h => (by decide : (0 : Fin 2) ≠ 1) (Sum.inr.inj h)
  have hcase_share : ∀ (a b c : S), a ≠ b → b ≠ c → a ≠ c →
      K (Sum.inr 0) a → K (Sum.inr 0) b → K (Sum.inr 1) b → K (Sum.inr 1) c → HasBipCycle K 7 := by
    intro a b c hab hbc hac ha0 hb0 hb1 hc1
    let R4 : Finset S := (((univ : Finset S).erase a).erase b).erase c
    have hR4c : R4.card = 4 := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hbc.symm, mem_erase.mpr ⟨hac.symm, mem_univ c⟩⟩),
          card_erase_of_mem (mem_erase.mpr ⟨hab.symm, mem_univ b⟩), card_erase_of_mem (mem_univ a),
          card_univ, Fintype.card_coe, hS]
    let e4 : Fin 4 ≃ R4 := (R4.equivFinOfCardEq hR4c).symm
    let r0 := (e4 0).1; let r1 := (e4 1).1; let r2 := (e4 2).1; let r3 := (e4 3).1
    have hr_out : ∀ k : Fin 4, (e4 k).1 ≠ a ∧ (e4 k).1 ≠ b ∧ (e4 k).1 ≠ c := fun k => by
      have hm := (e4 k).2
      exact ⟨(mem_erase.mp (erase_subset _ _ (erase_subset _ _ hm))).1,
        (mem_erase.mp (erase_subset _ _ hm)).1, (mem_erase.mp hm).1⟩
    have hr_ne : ∀ i j : Fin 4, i ≠ j → (e4 i).1 ≠ (e4 j).1 := fun i j hij h => hij (e4.injective (Subtype.ext h))
    refine hmk a b c r0 r1 r2 r3
      (Sum.inl (eP 0)) (Sum.inr 0) (Sum.inr 1) (Sum.inl (eP 1)) (Sum.inl (eP 2)) (Sum.inl (eP 3)) (Sum.inl (eP 4)) ?_ ?_
      ⟨hall _ _, ha0⟩ ⟨hb0, hb1⟩ ⟨hc1, hall _ _⟩ ⟨hall _ _, hall _ _⟩ ⟨hall _ _, hall _ _⟩ ⟨hall _ _, hall _ _⟩ ⟨hall _ _, hall _ _⟩
    · exact oh_inj7 (by simp) (by simp) (hP_ne 0 1 (by decide)) (hP_ne 0 2 (by decide)) (hP_ne 0 3 (by decide)) (hP_ne 0 4 (by decide))
        h01_inr (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
        (hP_ne 1 2 (by decide)) (hP_ne 1 3 (by decide)) (hP_ne 1 4 (by decide)) (hP_ne 2 3 (by decide)) (hP_ne 2 4 (by decide)) (hP_ne 3 4 (by decide))
    · exact oh_inj7 hab hac (hr_out 0).1.symm (hr_out 1).1.symm (hr_out 2).1.symm (hr_out 3).1.symm
        hbc (hr_out 0).2.1.symm (hr_out 1).2.1.symm (hr_out 2).2.1.symm (hr_out 3).2.1.symm
        (hr_out 0).2.2.symm (hr_out 1).2.2.symm (hr_out 2).2.2.symm (hr_out 3).2.2.symm
        (hr_ne 0 1 (by decide)) (hr_ne 0 2 (by decide)) (hr_ne 0 3 (by decide))
        (hr_ne 1 2 (by decide)) (hr_ne 1 3 (by decide)) (hr_ne 2 3 (by decide))
  by_cases hu12 : u1 = u2
  · have hv12 : v1 ≠ v2 := fun h => hne (by rw [hu12, h])
    exact hcase_share v1 u1 v2 h1.symm (hu12 ▸ h2) hv12 hd0.2 hd0.1 (hu12 ▸ hd1.1) hd1.2
  · by_cases hu1v2 : u1 = v2
    · have hv1u2 : v1 ≠ u2 := fun h => hne (by rw [hu1v2, h, pair_comm])
      exact hcase_share v1 u1 u2 h1.symm (hu1v2 ▸ h2.symm) hv1u2 hd0.2 hd0.1 (hu1v2 ▸ hd1.2) hd1.1
    · by_cases hv1u2 : v1 = u2
      · exact hcase_share u1 v1 v2 h1 (hv1u2 ▸ h2) hu1v2 hd0.1 hd0.2 (hv1u2 ▸ hd1.1) hd1.2
      · by_cases hv1v2 : v1 = v2
        · exact hcase_share u1 v1 u2 h1 (hv1v2 ▸ h2.symm) hu12 hd0.1 hd0.2 (hv1v2 ▸ hd1.2) hd1.1
        · let R3 : Finset S := ((((univ : Finset S).erase u1).erase v1).erase u2).erase v2
          have hR3c : R3.card = 3 := by
            rw [card_erase_of_mem (mem_erase.mpr ⟨h2.symm, mem_erase.mpr ⟨Ne.symm hv1v2, mem_erase.mpr ⟨Ne.symm hu1v2, mem_univ v2⟩⟩⟩),
                card_erase_of_mem (mem_erase.mpr ⟨Ne.symm hv1u2, mem_erase.mpr ⟨Ne.symm hu12, mem_univ u2⟩⟩),
                card_erase_of_mem (mem_erase.mpr ⟨h1.symm, mem_univ v1⟩), card_erase_of_mem (mem_univ u1),
                card_univ, Fintype.card_coe, hS]
          let e3 : Fin 3 ≃ R3 := (R3.equivFinOfCardEq hR3c).symm
          let r0 := (e3 0).1; let r1 := (e3 1).1; let r2 := (e3 2).1
          have hr_out : ∀ k : Fin 3, (e3 k).1 ≠ u1 ∧ (e3 k).1 ≠ v1 ∧ (e3 k).1 ≠ u2 ∧ (e3 k).1 ≠ v2 := fun k => by
            have hm := (e3 k).2
            exact ⟨(mem_erase.mp (erase_subset _ _ (erase_subset _ _ (erase_subset _ _ hm)))).1,
              (mem_erase.mp (erase_subset _ _ (erase_subset _ _ hm))).1,
              (mem_erase.mp (erase_subset _ _ hm)).1, (mem_erase.mp hm).1⟩
          have hr_ne : ∀ i j : Fin 3, i ≠ j → (e3 i).1 ≠ (e3 j).1 := fun i j hij h => hij (e3.injective (Subtype.ext h))
          refine hmk u1 v1 u2 v2 r0 r1 r2
            (Sum.inl (eP 0)) (Sum.inr 0) (Sum.inl (eP 1)) (Sum.inr 1) (Sum.inl (eP 2)) (Sum.inl (eP 3)) (Sum.inl (eP 4)) ?_ ?_
            ⟨hall _ _, hd0.1⟩ ⟨hd0.2, hall _ _⟩ ⟨hall _ _, hd1.1⟩ ⟨hd1.2, hall _ _⟩ ⟨hall _ _, hall _ _⟩ ⟨hall _ _, hall _ _⟩ ⟨hall _ _, hall _ _⟩
          · exact oh_inj7 (by simp) (hP_ne 0 1 (by decide)) (by simp) (hP_ne 0 2 (by decide)) (hP_ne 0 3 (by decide)) (hP_ne 0 4 (by decide))
              (by simp) h01_inr (by simp) (by simp) (by simp) (by simp) (hP_ne 1 2 (by decide)) (hP_ne 1 3 (by decide)) (hP_ne 1 4 (by decide))
              (by simp) (by simp) (by simp) (hP_ne 2 3 (by decide)) (hP_ne 2 4 (by decide)) (hP_ne 3 4 (by decide))
          · exact oh_inj7 h1 hu12 hu1v2 (hr_out 0).1.symm (hr_out 1).1.symm (hr_out 2).1.symm
              hv1u2 hv1v2 (hr_out 0).2.1.symm (hr_out 1).2.1.symm (hr_out 2).2.1.symm
              h2 (hr_out 0).2.2.1.symm (hr_out 1).2.2.1.symm (hr_out 2).2.2.1.symm
              (hr_out 0).2.2.2.symm (hr_out 1).2.2.2.symm (hr_out 2).2.2.2.symm
              (hr_ne 0 1 (by decide)) (hr_ne 0 2 (by decide)) (hr_ne 1 2 (by decide))

/-- Extract two distinct undirected edges from `edgeCountIn R H >= 2`. -/
private lemma oh_exists_two_edges {R : SimpleGraph V} {H : Finset V}
    (h2 : 2 ≤ edgeCountIn R H) :
    ∃ u1 v1 u2 v2 : V, u1 ∈ H ∧ v1 ∈ H ∧ u2 ∈ H ∧ v2 ∈ H ∧
      R.Adj u1 v1 ∧ R.Adj u2 v2 ∧ ({u1, v1} : Finset V) ≠ {u2, v2} := by
  have hmul := two_mul_edgeCountIn R H
  have hpos : 0 < ((H ×ˢ H).filter fun p => R.Adj p.1 p.2).card := by change 0 < orderedEdgesIn R H; omega
  obtain ⟨e1, he1⟩ := card_pos.mp hpos
  have he1P := mem_product.mp (mem_filter.mp he1).1; have hRe1 := (mem_filter.mp he1).2
  have hsub2 : ({(e1.1, e1.2), (e1.2, e1.1)} : Finset (V × V)) ⊆ (H ×ˢ H).filter fun p => R.Adj p.1 p.2 := fun p hp => by
    simp only [mem_insert, mem_singleton] at hp; rcases hp with rfl | rfl; exact he1
    exact mem_filter.mpr ⟨mem_product.mpr ⟨he1P.2, he1P.1⟩, hRe1.symm⟩
  have hsd : 0 < (((H ×ˢ H).filter fun p => R.Adj p.1 p.2) \ {(e1.1, e1.2), (e1.2, e1.1)}).card := by
    have h1 := card_sdiff_add_card_eq_card hsub2
    have h2' : ({(e1.1, e1.2), (e1.2, e1.1)} : Finset (V × V)).card ≤ 2 := card_le_two
    change _ + _ = orderedEdgesIn R H at h1; omega
  obtain ⟨e2, he2S⟩ := card_pos.mp hsd
  have he2 := (mem_sdiff.mp he2S).1; have he2_not := (mem_sdiff.mp he2S).2
  have he2P := mem_product.mp (mem_filter.mp he2).1; have hRe2 := (mem_filter.mp he2).2
  simp only [mem_insert, mem_singleton, not_or] at he2_not
  refine ⟨e1.1, e1.2, e2.1, e2.2, he1P.1, he1P.2, he2P.1, he2P.2, hRe1, hRe2, fun hEq => ?_⟩
  have h1 : e2.1 ∈ ({e1.1, e1.2} : Finset V) := hEq.symm ▸ mem_insert_self _ _
  have h2' : e2.2 ∈ ({e1.1, e1.2} : Finset V) := hEq.symm ▸ mem_insert_of_mem (mem_singleton_self _)
  simp only [mem_insert, mem_singleton] at h1 h2'
  rcases h1 with h1 | h1 <;> rcases h2' with h2' | h2'
  · exact hRe2.ne (h1.trans h2'.symm)
  · exact he2_not.1 (Prod.ext h1 h2')
  · exact he2_not.2 (Prod.ext h1 h2')
  · exact hRe2.ne (h1.trans h2'.symm)

/-- **§6.1 Red Internal Edge Bound with Outside Blue Pair (`|H| >= 8`, one hole allowed):**
    Given `|P| = 5`, `|Q| = 4`, `|H| >= 8`, at most one `(R ∪ B)`-hole in `P × H`, one-hole blue quartet
    `(Q, H)`, every `h ∈ H` seeing `>= 2` of `P` in `R`, and outside `x` with `>= 2` blue neighbors in `H`,
    proves `edgeCountIn R H <= 1`! -/
private lemma oh_red_internal_le_1_of_outside_blue2 {R B : SimpleGraph V}
    {P Q H : Finset V} (hP : P.card = 5) (hQ : Q.card = 4) (hH : 8 ≤ H.card)
    (hPQ : Disjoint P Q) (hPH_disj : Disjoint P H) (hQH : Disjoint Q H)
    {p_hole h_hole : V}
    (hPH : ∀ p ∈ P, ∀ h ∈ H, ¬ R.Adj p h → ¬ B.Adj p h → p = p_hole ∧ h = h_hole)
    {q3 : V} (hq3 : q3 ∈ Q)
    (hQord : ∀ q ∈ Q, q ≠ q3 → (H.filter fun h => ¬ B.Adj q h).card ≤ 1)
    (hq3m : (H.filter fun h => ¬ B.Adj q3 h).card ≤ 2)
    (hHdegQ : ∀ h ∈ H, 2 ≤ (Q.filter (B.Adj h)).card)
    (hHdegP : ∀ h ∈ H, 2 ≤ (P.filter (R.Adj h)).card)
    (hnoR : ¬ (cycleGraph 12 ⊑ R)) (hnoB : ¬ (cycleGraph 12 ⊑ B))
    {x : V} (hxP : x ∉ P) (hxQ : x ∉ Q) (hxH : x ∉ H)
    (hdx : 2 ≤ (H.filter (B.Adj x)).card) :
    edgeCountIn R H ≤ 1 := by
  by_contra hgt1
  obtain ⟨u1, v1, u2, v2, hu1, hv1, hu2, hv2, hR1, hR2, hne12⟩ := oh_exists_two_edges (R := R) (H := H) (by omega)
  obtain ⟨a, haF, b, hbF, hab⟩ := one_lt_card.mp (by omega : 1 < (H.filter (B.Adj x)).card)
  have ha : a ∈ H := (mem_filter.mp haF).1; have hxa : B.Adj x a := (mem_filter.mp haF).2
  have hb : b ∈ H := (mem_filter.mp hbF).1; have hxb : B.Adj x b := (mem_filter.mp hbF).2
  -- Every `p ∈ P` with `>= 2` blue neighbors in `H` has blue neighborhood EXACTLY `{a, b}`!
  have hp_blue : ∀ p ∈ P, (H.filter (B.Adj p)).card ≤ 1 ∨ H.filter (B.Adj p) = {a, b} := fun p hp => by
    by_cases h1 : (H.filter (B.Adj p)).card ≤ 1
    · exact Or.inl h1
    · right
      have hne_px : p ≠ x := fun h => hxP (h ▸ hp)
      have h2 := oh_blue_two_outside_deg2 hQ (by omega) hQH hq3 hQord hq3m hHdegQ hnoB hne_px
        (Finset.disjoint_left.mp hPQ hp) (Finset.disjoint_left.mp hPH_disj hp) hxQ hxH (by omega) hdx
      -- Wait: `H.filter (B.Adj x) = {a, b}` because its card is 2!
      have hxEq : H.filter (B.Adj x) = {a, b} := by
        have hsub : ({a, b} : Finset V) ⊆ H.filter (B.Adj x) := insert_subset haF (singleton_subset_iff.mpr hbF)
        exact (eq_of_subset_of_card_le hsub (by rw [card_pair hab, ← h2.1]; omega)).symm
      exact h2.1.trans hxEq
  let E : Finset V := {u1, v1, u2, v2}
  have hESub : E ⊆ H := insert_subset hu1 (insert_subset hv1 (insert_subset hu2 (singleton_subset_iff.mpr hv2)))
  have hEcard : E.card ≤ 4 :=
    (card_insert_le _ _).trans (by have := card_insert_le v1 ({u2, v2} : Finset V); rw [card_pair hR2.ne] at this; omega)
  have hpair_sub_ne : ∀ {S : Finset V} (a1 b1 a2 b2 : S),
      ({a1.1, b1.1} : Finset V) ≠ {a2.1, b2.1} → ({a1, b1} : Finset S) ≠ {a2, b2} := fun a1 b1 a2 b2 h hEq =>
    h (by simpa [Finset.image_insert, Finset.image_singleton] using congrArg (Finset.image Subtype.val) hEq)
  -- Helper: run two-dummy closure on any 7-subset `S ⊆ H` containing `E`!
  by_cases hab_in : a ∈ E ∧ b ∈ E
  · -- Subcase B: BOTH `a` and `b` are endpoints in `E`! Pick any 7-subset `S ⊆ H` with `E ⊆ S`.
    have hrem : 7 - E.card ≤ (H \ E).card := by rw [card_sdiff_of_subset hESub]; omega
    obtain ⟨T, hTs, hTc⟩ := exists_subset_card_eq hrem
    let S : Finset V := E ∪ T
    have hET_disj : Disjoint E T := Disjoint.mono_right hTs disjoint_sdiff_self_right
    have hSc : S.card = 7 := by rw [card_union_of_disjoint hET_disj, hTc]; omega
    have hSH : S ⊆ H := union_subset hESub (hTs.trans sdiff_subset)
    have hES : E ⊆ S := subset_union_left
    let su1 : S := ⟨u1, hES (by simp [E])⟩; let sv1 : S := ⟨v1, hES (by simp [E])⟩
    let su2 : S := ⟨u2, hES (by simp [E])⟩; let sv2 : S := ⟨v2, hES (by simp [E])⟩
    have hno7 : ¬ HasBipCycle (ohAug2 P R su1 sv1 su2 sv2) 7 := fun hc =>
      hnoR (oh_two_dummies_to_c12 hP (Disjoint.mono_right hSH hPH_disj) hR1 hR2 hc)
    have hcardA : Fintype.card (P ⊕ Fin 2) = 7 := by rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_fin, hP]
    have hcardB : Fintype.card S = 7 := by rw [Fintype.card_coe, hSc]
    obtain ⟨K, hRK, hnoK, hcl⟩ := exists_maximal_bip_no_cycle (k := 7) (by decide) hcardA hcardB (ohAug2 P R su1 sv1 su2 sv2) hno7
    have hdeg_s_ge : ∀ s : S, 2 + (if s.1 ∈ E then 1 else 0) ≤ (univ.filter fun x : P ⊕ Fin 2 => K x s).card := fun s => by
      let A1 : Finset (P ⊕ Fin 2) := univ.filter fun x => match x with | Sum.inl p => R.Adj p.1 s.1 | Sum.inr _ => False
      have hA1_sub : A1 ⊆ univ.filter fun x => K x s := fun x hx => by
        cases x with
        | inr _ => exact ((mem_filter.mp hx).2).elim
        | inl p => exact mem_filter.mpr ⟨mem_univ _, hRK (Sum.inl p) s (mem_filter.mp hx).2⟩
      have hA1_c : 2 ≤ A1.card := (hHdegP s.1 (hSH s.2)).trans (card_le_card_of_injOn
        (fun p => if hp : p ∈ P then Sum.inl ⟨p, hp⟩ else Sum.inr 0)
        (fun p hp => by
          obtain ⟨hpP, hRp⟩ := mem_filter.mp (mem_coe.mp hp)
          rw [mem_coe]; dsimp only; rw [dite_eq_left hpP]; exact mem_filter.mpr ⟨mem_univ _, hRp.symm⟩)
        (fun p1 hp1 p2 hp2 hEq => by
          dsimp only at hEq
          rw [dite_eq_left (mem_filter.mp (mem_coe.mp hp1)).1, dite_eq_left (mem_filter.mp (mem_coe.mp hp2)).1] at hEq
          exact congrArg Subtype.val (Sum.inl.inj hEq)))
      split_ifs with hsE
      · -- `s.1 ∈ E`, so some dummy `d ∈ Fin 2` sees `s`!
        have hex_d : ∃ d : Fin 2, K (Sum.inr d) s := by
          simp only [E, mem_insert, mem_singleton] at hsE
          rcases hsE with h | h | h | h
          · exact ⟨0, hRK (Sum.inr 0) s (Or.inl (Subtype.ext h))⟩
          · exact ⟨0, hRK (Sum.inr 0) s (Or.inr (Subtype.ext h))⟩
          · exact ⟨1, hRK (Sum.inr 1) s (Or.inl (Subtype.ext h))⟩
          · exact ⟨1, hRK (Sum.inr 1) s (Or.inr (Subtype.ext h))⟩
        obtain ⟨d, hd⟩ := hex_d
        have hd_not : (Sum.inr d : P ⊕ Fin 2) ∉ A1 := fun hm => (mem_filter.mp hm).2
        have hsub : insert (Sum.inr d) A1 ⊆ univ.filter fun x => K x s :=
          insert_subset (mem_filter.mpr ⟨mem_univ _, hd⟩) hA1_sub
        have hle := card_le_card hsub; rw [card_insert_of_notMem hd_not] at hle; omega
      · exact hA1_c.trans (card_le_card hA1_sub)
    have hdeg_p_ge : ∀ p : P, (S.filter (R.Adj p.1)).card ≤ (univ.filter (K (Sum.inl p))).card := fun p =>
      card_le_card_of_injOn (fun y => if hy : y ∈ S then ⟨y, hy⟩ else su1)
        (fun y hy => by
          obtain ⟨hyS, hRy⟩ := mem_filter.mp (mem_coe.mp hy)
          rw [mem_coe]; dsimp only; rw [dite_eq_left hyS]; exact mem_filter.mpr ⟨mem_univ _, hRK (Sum.inl p) ⟨y, hyS⟩ hRy⟩)
        (fun y1 hy1 y2 hy2 hEq => by
          dsimp only at hEq
          rw [dite_eq_left (mem_filter.mp (mem_coe.mp hy1)).1, dite_eq_left (mem_filter.mp (mem_coe.mp hy2)).1] at hEq
          exact congrArg Subtype.val hEq)
    -- Step 1: Every `p ∈ P` with `p ≠ p_hole` fills completely!
    have hnonhole_full : ∀ (p : P), p.1 ≠ p_hole → ∀ s : S, K (Sum.inl p) s := fun p hpne s => by
      rcases hp_blue p.1 p.2 with hord | hpair
      · by_contra hnot
        have hmiss1 : (S.filter fun y => ¬ R.Adj p.1 y).card ≤ 1 :=
          (card_le_card fun y hy => mem_filter.mpr ⟨hSH (mem_filter.mp hy).1, by
            by_contra hnB; exact hpne (hPH p.1 p.2 y (hSH (mem_filter.mp hy).1) (mem_filter.mp hy).2 hnB).1⟩).trans hord
        have hpart := Finset.card_filter_add_card_filter_not (s := S) (p := R.Adj p.1)
        rw [hSc] at hpart
        have hdp := hdeg_p_ge p; have hds := hdeg_s_ge s; have hle := hcl (Sum.inl p) s hnot; omega
      · by_cases hsab : s.1 = a ∨ s.1 = b
        · by_contra hnot
          have hmiss2 : (S.filter fun y => ¬ R.Adj p.1 y).card ≤ 2 := by
            have hsub : S.filter (fun y => ¬ R.Adj p.1 y) ⊆ {a, b} := fun y hy => by
              have hBy : B.Adj p.1 y := by
                by_contra hnB; exact hpne (hPH p.1 p.2 y (hSH (mem_filter.mp hy).1) (mem_filter.mp hy).2 hnB).1
              exact hpair ▸ mem_filter.mpr ⟨hSH (mem_filter.mp hy).1, hBy⟩
            exact (card_le_card hsub).trans card_le_two
          have hpart := Finset.card_filter_add_card_filter_not (s := S) (p := R.Adj p.1)
          rw [hSc] at hpart
          have hsE : s.1 ∈ E := hsab.elim (fun h => h ▸ hab_in.1) (fun h => h ▸ hab_in.2)
          have hdp := hdeg_p_ge p; have hds := hdeg_s_ge s; rw [ite_eq_left hsE] at hds
          have hle := hcl (Sum.inl p) s hnot; omega
        · -- `s.1 ∉ {a, b}`, so `¬ B.Adj p.1 s.1`, hence `R.Adj p.1 s.1`!
          have hRs : R.Adj p.1 s.1 := by
            by_contra hnR
            have hBs : B.Adj p.1 s.1 := by
              by_contra hnB; exact hpne (hPH p.1 p.2 s.1 (hSH s.2) hnR hnB).1
            have hm : s.1 ∈ ({a, b} : Finset V) := hpair ▸ mem_filter.mpr ⟨hSH s.2, hBs⟩
            simp only [mem_insert, mem_singleton] at hm; exact hsab hm
          exact hRK (Sum.inl p) s hRs
    -- Step 2: Now all 4 non-hole rows of `P` are COMPLETE, so every `s : S` has degree `>= 4`, and `p_hole` has degree `>= 4` (`4 + 4 = 8`)!
    have hall_some : ∀ (p : P) (s : S), K (Sum.inl p) s := fun p s => by
      by_cases hpne : p.1 ≠ p_hole
      · exact hnonhole_full p hpne s
      · push Not at hpne
        by_contra hnot
        have hmiss3 : (S.filter fun y => ¬ R.Adj p.1 y).card ≤ 3 := by
          have hsub : S.filter (fun y => ¬ R.Adj p.1 y) ⊆ insert h_hole (H.filter (B.Adj p.1)) := fun y hy => by
            by_cases hBy : B.Adj p.1 y
            · exact mem_insert_of_mem (mem_filter.mpr ⟨hSH (mem_filter.mp hy).1, hBy⟩)
            · exact mem_insert.mpr (Or.inl (hPH p.1 p.2 y (hSH (mem_filter.mp hy).1) (mem_filter.mp hy).2 hBy).2)
          have hB2 : (H.filter (B.Adj p.1)).card ≤ 2 := by
            rcases hp_blue p.1 p.2 with h1 | h2; omega; rw [h2]; exact card_le_two
          exact (card_le_card hsub).trans ((card_insert_le _ _).trans (by omega))
        have hpart := Finset.card_filter_add_card_filter_not (s := S) (p := R.Adj p.1)
        rw [hSc] at hpart
        have hdp := hdeg_p_ge p
        have hds4 : 4 ≤ (univ.filter fun x : P ⊕ Fin 2 => K x s).card := by
          have h4c : (P.erase p_hole).card = 4 := by rw [card_erase_of_mem (hpne ▸ p.2), hP]
          rw [← h4c]
          refine card_le_card_of_injOn (fun r => if hr : r ∈ P then Sum.inl ⟨r, hr⟩ else Sum.inr 0) ?_ ?_
          · intro r hr; have hrP := erase_subset _ _ hr; have hrne := (mem_erase.mp hr).1
            rw [mem_coe]; dsimp only; rw [dite_eq_left hrP]
            exact mem_filter.mpr ⟨mem_univ _, hnonhole_full ⟨r, hrP⟩ hrne s⟩
          · intro r1 hr1 r2 hr2 hEq; dsimp only at hEq
            rw [dite_eq_left (erase_subset _ _ hr1), dite_eq_left (erase_subset _ _ hr2)] at hEq
            exact congrArg Subtype.val (Sum.inl.inj hEq)
        have hle := hcl (Sum.inl p) s hnot; omega
    exact hnoK (oh_two_dummies_complete_has_cycle hP hSc (fun h => hR1.ne (congrArg Subtype.val h))
      (fun h => hR2.ne (congrArg Subtype.val h)) (hpair_sub_ne su1 sv1 su2 sv2 hne12) hall_some
      ⟨hRK (Sum.inr 0) su1 (Or.inl rfl), hRK (Sum.inr 0) sv1 (Or.inr rfl)⟩
      ⟨hRK (Sum.inr 1) su2 (Or.inl rfl), hRK (Sum.inr 1) sv2 (Or.inr rfl)⟩)
  · -- Subcase A: At least one of `a, b` (say `c_om`) is NOT in `E`! Omit `c_om` (`|H.erase c_om| >= 7`)!
    have hex_om : ∃ c_om ∈ ({a, b} : Finset V), c_om ∉ E := by
      by_cases haE : a ∈ E
      · exact ⟨b, mem_insert_of_mem (mem_singleton_self _), fun hbE => hab_in ⟨haE, hbE⟩⟩
      · exact ⟨a, mem_insert_self _ _, haE⟩
    obtain ⟨c_om, hc_om_ab, hc_om_notE⟩ := hex_om
    have hc_om_H : c_om ∈ H := by
      simp only [mem_insert, mem_singleton] at hc_om_ab; rcases hc_om_ab with rfl | rfl; exact ha; exact hb
    let H' : Finset V := H.erase c_om
    have hH'c : 7 ≤ H'.card := by rw [card_erase_of_mem hc_om_H]; omega
    have hEH' : E ⊆ H' := fun y hy => mem_erase.mpr ⟨fun h => hc_om_notE (h ▸ hy), hESub hy⟩
    have hrem : 7 - E.card ≤ (H' \ E).card := by rw [card_sdiff_of_subset hEH']; omega
    obtain ⟨T, hTs, hTc⟩ := exists_subset_card_eq hrem
    let S : Finset V := E ∪ T
    have hET_disj : Disjoint E T := Disjoint.mono_right hTs disjoint_sdiff_self_right
    have hSc : S.card = 7 := by rw [card_union_of_disjoint hET_disj, hTc]; omega
    have hSH' : S ⊆ H' := union_subset hEH' (hTs.trans sdiff_subset)
    have hSH : S ⊆ H := hSH'.trans (erase_subset _ _)
    have hES : E ⊆ S := subset_union_left
    -- Every `p ∈ P` has `<= 1` blue neighbor in `S` (since `c_om ∉ S`)!
    have hp_blue1 : ∀ p ∈ P, (S.filter (B.Adj p)).card ≤ 1 := fun p hp => by
      rcases hp_blue p hp with h1 | h2
      · exact (card_le_card fun y hy => mem_filter.mpr ⟨hSH (mem_filter.mp hy).1, (mem_filter.mp hy).2⟩).trans h1
      · have hsub : S.filter (B.Adj p) ⊆ ({a, b} : Finset V).erase c_om := fun y hy =>
          mem_erase.mpr ⟨(mem_erase.mp (hSH' (mem_filter.mp hy).1)).1, h2 ▸ mem_filter.mpr ⟨hSH (mem_filter.mp hy).1, (mem_filter.mp hy).2⟩⟩
        have hle := card_le_card hsub; rw [card_erase_of_mem hc_om_ab, card_pair hab] at hle; exact hle
    let su1 : S := ⟨u1, hES (by simp [E])⟩; let sv1 : S := ⟨v1, hES (by simp [E])⟩
    let su2 : S := ⟨u2, hES (by simp [E])⟩; let sv2 : S := ⟨v2, hES (by simp [E])⟩
    have hno7 : ¬ HasBipCycle (ohAug2 P R su1 sv1 su2 sv2) 7 := fun hc =>
      hnoR (oh_two_dummies_to_c12 hP (Disjoint.mono_right hSH hPH_disj) hR1 hR2 hc)
    have hcardA : Fintype.card (P ⊕ Fin 2) = 7 := by rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_fin, hP]
    have hcardB : Fintype.card S = 7 := by rw [Fintype.card_coe, hSc]
    obtain ⟨K, hRK, hnoK, hcl⟩ := exists_maximal_bip_no_cycle (k := 7) (by decide) hcardA hcardB (ohAug2 P R su1 sv1 su2 sv2) hno7
    have hdeg_s2 : ∀ s : S, 2 ≤ (univ.filter fun x : P ⊕ Fin 2 => K x s).card := fun s =>
      (hHdegP s.1 (hSH s.2)).trans (card_le_card_of_injOn
        (fun p => if hp : p ∈ P then Sum.inl ⟨p, hp⟩ else Sum.inr 0)
        (fun p hp => by
          obtain ⟨hpP, hRp⟩ := mem_filter.mp (mem_coe.mp hp)
          rw [mem_coe]; dsimp only; rw [dite_eq_left hpP]; exact mem_filter.mpr ⟨mem_univ _, hRK (Sum.inl ⟨p, hpP⟩) s hRp.symm⟩)
        (fun p1 hp1 p2 hp2 hEq => by
          dsimp only at hEq
          rw [dite_eq_left (mem_filter.mp (mem_coe.mp hp1)).1, dite_eq_left (mem_filter.mp (mem_coe.mp hp2)).1] at hEq
          exact congrArg Subtype.val (Sum.inl.inj hEq)))
    have hdeg_p_ge : ∀ p : P, (S.filter (R.Adj p.1)).card ≤ (univ.filter (K (Sum.inl p))).card := fun p =>
      card_le_card_of_injOn (fun y => if hy : y ∈ S then ⟨y, hy⟩ else su1)
        (fun y hy => by
          obtain ⟨hyS, hRy⟩ := mem_filter.mp (mem_coe.mp hy)
          rw [mem_coe]; dsimp only; rw [dite_eq_left hyS]; exact mem_filter.mpr ⟨mem_univ _, hRK (Sum.inl p) ⟨y, hyS⟩ hRy⟩)
        (fun y1 hy1 y2 hy2 hEq => by
          dsimp only at hEq
          rw [dite_eq_left (mem_filter.mp (mem_coe.mp hy1)).1, dite_eq_left (mem_filter.mp (mem_coe.mp hy2)).1] at hEq
          exact congrArg Subtype.val hEq)
    have hnonhole_full : ∀ (p : P), p.1 ≠ p_hole → ∀ s : S, K (Sum.inl p) s := fun p hpne s => by
      by_contra hnot
      have hmiss1 : (S.filter fun y => ¬ R.Adj p.1 y).card ≤ 1 :=
        (card_le_card fun y hy => mem_filter.mpr ⟨(mem_filter.mp hy).1, by
          by_contra hnB; exact hpne (hPH p.1 p.2 y (hSH (mem_filter.mp hy).1) (mem_filter.mp hy).2 hnB).1⟩).trans (hp_blue1 p.1 p.2)
      have hpart := Finset.card_filter_add_card_filter_not (s := S) (p := R.Adj p.1)
      rw [hSc] at hpart
      have hdp := hdeg_p_ge p; have hds := hdeg_s2 s; have hle := hcl (Sum.inl p) s hnot; omega
    have hall_some : ∀ (p : P) (s : S), K (Sum.inl p) s := fun p s => by
      by_cases hpne : p.1 ≠ p_hole
      · exact hnonhole_full p hpne s
      · push Not at hpne
        by_contra hnot
        have hmiss2 : (S.filter fun y => ¬ R.Adj p.1 y).card ≤ 2 := by
          have hsub : S.filter (fun y => ¬ R.Adj p.1 y) ⊆ insert h_hole (S.filter (B.Adj p.1)) := fun y hy => by
            by_cases hBy : B.Adj p.1 y
            · exact mem_insert_of_mem (mem_filter.mpr ⟨(mem_filter.mp hy).1, hBy⟩)
            · exact mem_insert.mpr (Or.inl (hPH p.1 p.2 y (hSH (mem_filter.mp hy).1) (mem_filter.mp hy).2 hBy).2)
          have hB1 := hp_blue1 p.1 p.2
          exact (card_le_card hsub).trans ((card_insert_le _ _).trans (by omega))
        have hpart := Finset.card_filter_add_card_filter_not (s := S) (p := R.Adj p.1)
        rw [hSc] at hpart
        have hdp := hdeg_p_ge p
        have hds4 : 4 ≤ (univ.filter fun x : P ⊕ Fin 2 => K x s).card := by
          have h4c : (P.erase p_hole).card = 4 := by rw [card_erase_of_mem (hpne ▸ p.2), hP]
          rw [← h4c]
          refine card_le_card_of_injOn (fun r => if hr : r ∈ P then Sum.inl ⟨r, hr⟩ else Sum.inr 0) ?_ ?_
          · intro r hr; have hrP := erase_subset _ _ hr; have hrne := (mem_erase.mp hr).1
            rw [mem_coe]; dsimp only; rw [dite_eq_left hrP]
            exact mem_filter.mpr ⟨mem_univ _, hnonhole_full ⟨r, hrP⟩ hrne s⟩
          · intro r1 hr1 r2 hr2 hEq; dsimp only at hEq
            rw [dite_eq_left (erase_subset _ _ hr1), dite_eq_left (erase_subset _ _ hr2)] at hEq
            exact congrArg Subtype.val (Sum.inl.inj hEq)
        have hle := hcl (Sum.inl p) s hnot; omega
    exact hnoK (oh_two_dummies_complete_has_cycle hP hSc (fun h => hR1.ne (congrArg Subtype.val h))
      (fun h => hR2.ne (congrArg Subtype.val h)) (hpair_sub_ne su1 sv1 su2 sv2 hne12) hall_some
      ⟨hRK (Sum.inr 0) su1 (Or.inl rfl), hRK (Sum.inr 0) sv1 (Or.inr rfl)⟩
      ⟨hRK (Sum.inr 1) su2 (Or.inl rfl), hRK (Sum.inr 1) sv2 (Or.inr rfl)⟩)

/-- **Red Internal Edge Bound on `|H| = 7` (3 rows deg >= 6, 1 row deg >= 5, 1 row deg >= 4, all vertices deg >= 2).** -/
private lemma oh_red_internal_le_1_of_3_reg_deg5_deg4 {R : SimpleGraph V} {P H : Finset V}
    (hP : P.card = 5) (hH : H.card = 7) (hPH_disj : Disjoint P H)
    (hHdegP : ∀ h ∈ H, 2 ≤ (P.filter (R.Adj h)).card)
    (hnoR : ¬ (cycleGraph 12 ⊑ R))
    {p4 p5 : V} (hp4 : p4 ∈ P) (hp5 : p5 ∈ P) (hp45 : p4 ≠ p5)
    (hreg : ∀ p ∈ P, p ≠ p4 → p ≠ p5 → 6 ≤ (H.filter (R.Adj p)).card)
    (hdeg5 : 5 ≤ (H.filter (R.Adj p4)).card)
    (hdeg4 : 4 ≤ (H.filter (R.Adj p5)).card) :
    edgeCountIn R H ≤ 1 := by
  by_contra hgt1
  obtain ⟨u1, v1, u2, v2, hu1, hv1, hu2, hv2, hR1, hR2, hne12⟩ := oh_exists_two_edges (R := R) (H := H) (by omega)
  let su1 : H := ⟨u1, hu1⟩; let sv1 : H := ⟨v1, hv1⟩; let su2 : H := ⟨u2, hu2⟩; let sv2 : H := ⟨v2, hv2⟩
  have hno7 : ¬ HasBipCycle (ohAug2 P R su1 sv1 su2 sv2) 7 := fun hc =>
    hnoR (oh_two_dummies_to_c12 hP hPH_disj hR1 hR2 hc)
  have hcardA : Fintype.card (P ⊕ Fin 2) = 7 := by rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_fin, hP]
  have hcardB : Fintype.card H = 7 := by rw [Fintype.card_coe, hH]
  obtain ⟨K, hRK, hnoK, hcl⟩ := exists_maximal_bip_no_cycle (k := 7) (by decide) hcardA hcardB (ohAug2 P R su1 sv1 su2 sv2) hno7
  have hdeg_h2 : ∀ h : H, 2 ≤ (univ.filter fun x : P ⊕ Fin 2 => K x h).card := fun h =>
    (hHdegP h.1 h.2).trans (card_le_card_of_injOn (fun p => if hp : p ∈ P then Sum.inl ⟨p, hp⟩ else Sum.inr 0)
      (fun p hp => by
        obtain ⟨hpP, hRp⟩ := mem_filter.mp (mem_coe.mp hp)
        rw [mem_coe]; dsimp only; rw [dite_eq_left hpP]; exact mem_filter.mpr ⟨mem_univ _, hRK (Sum.inl ⟨p, hpP⟩) h hRp.symm⟩)
      (fun p1 hp1 p2 hp2 hEq => by
        dsimp only at hEq
        rw [dite_eq_left (mem_filter.mp (mem_coe.mp hp1)).1, dite_eq_left (mem_filter.mp (mem_coe.mp hp2)).1] at hEq
        exact congrArg Subtype.val (Sum.inl.inj hEq)))
  have hdeg_p : ∀ p : P, (H.filter (R.Adj p.1)).card ≤ (univ.filter (K (Sum.inl p))).card := fun p =>
    card_le_card_of_injOn (fun y => if hy : y ∈ H then ⟨y, hy⟩ else su1)
      (fun y hy => by
        obtain ⟨hyH, hRy⟩ := mem_filter.mp (mem_coe.mp hy)
        rw [mem_coe]; dsimp only; rw [dite_eq_left hyH]; exact mem_filter.mpr ⟨mem_univ _, hRK (Sum.inl p) ⟨y, hyH⟩ hRy⟩)
      (fun y1 hy1 y2 hy2 hEq => by
        dsimp only at hEq
        rw [dite_eq_left (mem_filter.mp (mem_coe.mp hy1)).1, dite_eq_left (mem_filter.mp (mem_coe.mp hy2)).1] at hEq
        exact congrArg Subtype.val hEq)
  have hreg_full : ∀ (p : P), p.1 ≠ p4 → p.1 ≠ p5 → ∀ h : H, K (Sum.inl p) h := fun p h1 h2 h => by
    by_contra hnot; have := hreg p.1 p.2 h1 h2; have := hdeg_p p; have := hdeg_h2 h; have := hcl (Sum.inl p) h hnot; omega
  have hp4_full : ∀ (p : P), p.1 ≠ p5 → ∀ h : H, K (Sum.inl p) h := fun p hne5 h => by
    by_cases hne4 : p.1 ≠ p4
    · exact hreg_full p hne4 hne5 h
    · push Not at hne4; by_contra hnot
      have h3c : ((P.erase p4).erase p5).card = 3 := by
        rw [card_erase_of_mem (mem_erase.mpr ⟨hp45.symm, hp5⟩), card_erase_of_mem hp4, hP]
      have hdh3 : 3 ≤ (univ.filter fun x : P ⊕ Fin 2 => K x h).card := by
        rw [← h3c]
        refine card_le_card_of_injOn (fun r => if hr : r ∈ P then Sum.inl ⟨r, hr⟩ else Sum.inr 0) ?_ ?_
        · intro r hr
          have hrP : r ∈ P := erase_subset _ _ (erase_subset _ _ hr)
          rw [mem_coe]; dsimp only; rw [dite_eq_left hrP]
          exact mem_filter.mpr ⟨mem_univ _, hreg_full ⟨r, hrP⟩ (mem_erase.mp (erase_subset _ _ hr)).1 (mem_erase.mp hr).1 h⟩
        · intro r1 hr1 r2 hr2 hEq; dsimp only at hEq
          rw [dite_eq_left (erase_subset _ _ (erase_subset _ _ hr1)), dite_eq_left (erase_subset _ _ (erase_subset _ _ hr2))] at hEq
          exact congrArg Subtype.val (Sum.inl.inj hEq)
      have hdp := hdeg_p p; rw [hne4] at hdp; have := hcl (Sum.inl p) h hnot; omega
  have hall_some : ∀ (p : P) (h : H), K (Sum.inl p) h := fun p h => by
    by_cases hne5 : p.1 ≠ p5
    · exact hp4_full p hne5 h
    · push Not at hne5; by_contra hnot
      have h4c : (P.erase p5).card = 4 := by rw [card_erase_of_mem hp5, hP]
      have hdh4 : 4 ≤ (univ.filter fun x : P ⊕ Fin 2 => K x h).card := by
        rw [← h4c]
        refine card_le_card_of_injOn (fun r => if hr : r ∈ P then Sum.inl ⟨r, hr⟩ else Sum.inr 0) ?_ ?_
        · intro r hr; have hrP := erase_subset _ _ hr
          rw [mem_coe]; dsimp only; rw [dite_eq_left hrP]
          exact mem_filter.mpr ⟨mem_univ _, hp4_full ⟨r, hrP⟩ (mem_erase.mp hr).1 h⟩
        · intro r1 hr1 r2 hr2 hEq; dsimp only at hEq
          rw [dite_eq_left (erase_subset _ _ hr1), dite_eq_left (erase_subset _ _ hr2)] at hEq
          exact congrArg Subtype.val (Sum.inl.inj hEq)
      have hdp := hdeg_p p; rw [hne5] at hdp; have := hcl (Sum.inl p) h hnot; omega
  have hne_sub : ({su1, sv1} : Finset H) ≠ {su2, sv2} := fun hEq =>
    hne12 (by simpa [Finset.image_insert, Finset.image_singleton] using congrArg (Finset.image Subtype.val) hEq)
  exact hnoK (oh_two_dummies_complete_has_cycle hP hH (fun h => hR1.ne (congrArg Subtype.val h))
    (fun h => hR2.ne (congrArg Subtype.val h)) hne_sub hall_some
    ⟨hRK (Sum.inr 0) su1 (Or.inl rfl), hRK (Sum.inr 0) sv1 (Or.inr rfl)⟩
    ⟨hRK (Sum.inr 1) su2 (Or.inl rfl), hRK (Sum.inr 1) sv2 (Or.inr rfl)⟩)

/-- **Red Internal Edge Bound on `|H| = 7` (every row deg >= 5, every vertex deg >= 3).** -/
private lemma oh_red_internal_le_1_of_deg5_and_3 {R : SimpleGraph V} {P H : Finset V}
    (hP : P.card = 5) (hH : H.card = 7) (hPH_disj : Disjoint P H)
    (hPdeg : ∀ p ∈ P, 5 ≤ (H.filter (R.Adj p)).card)
    (hHdeg : ∀ h ∈ H, 3 ≤ (P.filter (R.Adj h)).card)
    (hnoR : ¬ (cycleGraph 12 ⊑ R)) :
    edgeCountIn R H ≤ 1 := by
  by_contra hgt1
  obtain ⟨u1, v1, u2, v2, hu1, hv1, hu2, hv2, hR1, hR2, hne12⟩ := oh_exists_two_edges (R := R) (H := H) (by omega)
  let su1 : H := ⟨u1, hu1⟩; let sv1 : H := ⟨v1, hv1⟩; let su2 : H := ⟨u2, hu2⟩; let sv2 : H := ⟨v2, hv2⟩
  have hno7 : ¬ HasBipCycle (ohAug2 P R su1 sv1 su2 sv2) 7 := fun hc =>
    hnoR (oh_two_dummies_to_c12 hP hPH_disj hR1 hR2 hc)
  have hcardA : Fintype.card (P ⊕ Fin 2) = 7 := by rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_fin, hP]
  have hcardB : Fintype.card H = 7 := by rw [Fintype.card_coe, hH]
  obtain ⟨K, hRK, hnoK, hcl⟩ := exists_maximal_bip_no_cycle (k := 7) (by decide) hcardA hcardB (ohAug2 P R su1 sv1 su2 sv2) hno7
  have hall_some : ∀ (p : P) (h : H), K (Sum.inl p) h := fun p h => by
    by_contra hnot
    have hdp : 5 ≤ (univ.filter (K (Sum.inl p))).card :=
      (hPdeg p.1 p.2).trans (card_le_card_of_injOn (fun y => if hy : y ∈ H then ⟨y, hy⟩ else su1)
        (fun y hy => by
          obtain ⟨hyH, hRy⟩ := mem_filter.mp (mem_coe.mp hy)
          rw [mem_coe]; dsimp only; rw [dite_eq_left hyH]; exact mem_filter.mpr ⟨mem_univ _, hRK (Sum.inl p) ⟨y, hyH⟩ hRy⟩)
        (fun y1 hy1 y2 hy2 hEq => by
          dsimp only at hEq
          rw [dite_eq_left (mem_filter.mp (mem_coe.mp hy1)).1, dite_eq_left (mem_filter.mp (mem_coe.mp hy2)).1] at hEq
          exact congrArg Subtype.val hEq))
    have hdh : 3 ≤ (univ.filter fun x : P ⊕ Fin 2 => K x h).card :=
      (hHdeg h.1 h.2).trans (card_le_card_of_injOn (fun r => if hr : r ∈ P then Sum.inl ⟨r, hr⟩ else Sum.inr 0)
        (fun r hr => by
          obtain ⟨hrP, hRr⟩ := mem_filter.mp (mem_coe.mp hr)
          rw [mem_coe]; dsimp only; rw [dite_eq_left hrP]; exact mem_filter.mpr ⟨mem_univ _, hRK (Sum.inl ⟨r, hrP⟩) h hRr.symm⟩)
        (fun r1 hr1 r2 hr2 hEq => by
          dsimp only at hEq
          rw [dite_eq_left (mem_filter.mp (mem_coe.mp hr1)).1, dite_eq_left (mem_filter.mp (mem_coe.mp hr2)).1] at hEq
          exact congrArg Subtype.val (Sum.inl.inj hEq)))
    have := hcl (Sum.inl p) h hnot; omega
  have hne_sub : ({su1, sv1} : Finset H) ≠ {su2, sv2} := fun hEq =>
    hne12 (by simpa [Finset.image_insert, Finset.image_singleton] using congrArg (Finset.image Subtype.val) hEq)
  exact hnoK (oh_two_dummies_complete_has_cycle hP hH (fun h => hR1.ne (congrArg Subtype.val h))
    (fun h => hR2.ne (congrArg Subtype.val h)) hne_sub hall_some
    ⟨hRK (Sum.inr 0) su1 (Or.inl rfl), hRK (Sum.inr 0) sv1 (Or.inr rfl)⟩
    ⟨hRK (Sum.inr 1) su2 (Or.inl rfl), hRK (Sum.inr 1) sv2 (Or.inr rfl)⟩)

end OneHoleTools

/-! ## Section 2: Unified Anchor Construction and Path Lemmas (§6.2) -/

section AnchorConstruction

variable {V : Type*} [DecidableEq V]

/-- Unified good-anchor interface extracted by §6.2 (covers both ordinary and switched/unswitched split cases). -/
private structure OneHoleAnchor (R B : SimpleGraph V) (Rows Y : Finset V) (f0 z : V) where
  P : Finset V
  Q : Finset V
  A : Finset V
  hPsub : P ⊆ Rows
  hQsub : Q ⊆ Rows
  hPc : P.card = 5
  hQc : Q.card = 4
  hPQ : Disjoint P Q
  hPQ_eq : P ∪ Q = Rows
  hAsub : A ⊆ Y.erase z
  hAc : A.card = 7
  hten : ∀ {u v p1 p2 : V}, u ∈ Y → v ∈ Y → u ≠ v → p1 ∈ P → p2 ∈ P → p1 ≠ p2 →
    R.Adj p1 u → R.Adj p2 v →
    HasBipPath (fun (p : P) (a : ↥(insert u (insert v A))) => R.Adj p.1 a.1) 5
      ⟨u, mem_insert_self _ _⟩ ⟨v, mem_insert_of_mem (mem_insert_self _ _)⟩
  hsix : ∀ {p1 p2 a_excl : V}, p1 ∈ P → p2 ∈ P → p1 ≠ p2 →
    ∃ (rs : Fin 4 → V) (ys : Fin 3 → V),
      Function.Injective rs ∧ Function.Injective ys ∧
      (∀ i, rs i ∈ P) ∧ (∀ j, ys j ∈ A.erase a_excl) ∧
      rs 0 = p1 ∧ rs 3 = p2 ∧
      ∀ j : Fin 3, R.Adj (rs ⟨j.val, by omega⟩) (ys j) ∧ R.Adj (rs ⟨j.val + 1, by omega⟩) (ys j)
  hPdeg3 : ∀ p ∈ P, 3 ≤ (A.filter (R.Adj p)).card
  hAdeg1 : ∀ a ∈ A, 1 ≤ (P.filter (R.Adj a)).card
  hlow_unique : ∀ a ∈ A, (P.filter (R.Adj a)).card = 1 ∨ (Q.filter (B.Adj a)).card ≤ 1 →
    (∃ p5 ∈ P, (∀ p ∈ P, p ≠ p5 → ∀ x ∈ A.erase a, R.Adj p x) ∧
      3 ≤ ((A.erase a).filter (R.Adj p5)).card) ∧
    (∀ x ∈ A.erase a, 4 ≤ (P.filter (R.Adj x)).card ∧ 3 ≤ (Q.filter (B.Adj x)).card)
  hboth_low : ∀ a ∈ A, (P.filter (R.Adj a)).card = 1 → (Q.filter (B.Adj a)).card ≤ 1 →
    (∀ p ∈ P, ∀ x ∈ A.erase a, R.Adj p x) ∧
    (∀ q ∈ Q, ∀ x ∈ A.erase a, B.Adj q x) ∧
    (∀ q ∈ Q, R.Adj q a)
  hp_reg : (∃ p5 ∈ P, ∀ p ∈ P, p ≠ p5 → (A.filter fun x => ¬ R.Adj p x).card ≤ 1) ∨
    ((∀ p ∈ P, 5 ≤ (A.filter (R.Adj p)).card) ∧ (∀ a ∈ A, 3 ≤ (P.filter (R.Adj a)).card)) ∨
    ((P ×ˢ A).filter fun e => ¬ R.Adj e.1 e.2).card ≤ 4

/-- Residual zero-contact balanced split (`|E1| = |E2| = 6`, `E0 = {e0}`, `w0` sees `>= 4` of each in `R`). -/
private structure ZeroContactSplit (R B : SimpleGraph V) (Rows Y : Finset V) (f0 z : V) where
  P1 : Finset V
  P2 : Finset V
  w0 : V
  E1 : Finset V
  E2 : Finset V
  e0 : V
  hP1c : P1.card = 4
  hP2c : P2.card = 4
  hP12 : Disjoint P1 P2
  hw1 : w0 ∉ P1
  hw2 : w0 ∉ P2
  hRows_eq : insert w0 (P1 ∪ P2) = Rows
  hE1c : E1.card = 6
  hE2c : E2.card = 6
  hE12 : Disjoint E1 E2
  he1 : e0 ∉ E1
  he2 : e0 ∉ E2
  hY13_eq : insert e0 (E1 ∪ E2) = Y.erase z
  hE1_R : ∀ x ∈ E1, ∀ p ∈ P1, R.Adj x p
  hE1_B : ∀ x ∈ E1, ∀ p ∈ P2, B.Adj x p
  hE2_R : ∀ x ∈ E2, ∀ p ∈ P2, R.Adj x p
  hE2_B : ∀ x ∈ E2, ∀ p ∈ P1, B.Adj x p
  he_B1 : ∀ p ∈ P1, B.Adj e0 p
  he_B2 : ∀ p ∈ P2, B.Adj e0 p
  hw_E1 : 4 ≤ (E1.filter (R.Adj w0)).card
  hw_E2 : 4 ≤ (E2.filter (R.Adj w0)).card

/-- Helper: erasing one element reduces cardinality by at most 1. -/
private lemma oh_card_erase_ge (S : Finset V) (x : V) : S.card - 1 ≤ (S.erase x).card := by
  by_cases hx : x ∈ S
  · rw [card_erase_of_mem hx]
  · rw [erase_eq_of_notMem hx]; omega

/-- Helper: lift `HasBipPath` on `insert u (insert v A0)` to `insert u (insert v A)` when `A0 ⊆ A`. -/
private lemma oh_ten_path_mono {R : SimpleGraph V} {P A0 A : Finset V} {u v : V}
    (hsub : A0 ⊆ A)
    (hp : HasBipPath (fun (p : P) (a : ↥(insert u (insert v A0))) => R.Adj p.1 a.1) 5
      ⟨u, mem_insert_self _ _⟩ ⟨v, mem_insert_of_mem (mem_insert_self _ _)⟩) :
    HasBipPath (fun (p : P) (a : ↥(insert u (insert v A))) => R.Adj p.1 a.1) 5
      ⟨u, mem_insert_self _ _⟩ ⟨v, mem_insert_of_mem (mem_insert_self _ _)⟩ := by
  obtain ⟨xs, ys, hxs, hys, hy0, hy5, hadj⟩ := hp
  have hins : insert u (insert v A0) ⊆ insert u (insert v A) :=
    insert_subset_insert u (insert_subset_insert v hsub)
  refine ⟨xs, fun i => ⟨(ys i).1, hins (ys i).2⟩, hxs,
    fun a b h => hys (Subtype.ext (Subtype.mk.inj h)),
    Subtype.ext (by dsimp only; rw [hy0]), Subtype.ext (by dsimp only; rw [hy5]), hadj⟩

/-- Helper: build `HasBipPath` of length 10 from 5 distinct rows `r0..r4 ∈ P` and 4 distinct internal
    labels `y1..y4 ∈ (A0.erase u).erase v`. -/
private lemma oh_mk_ten_path {R : SimpleGraph V} {P A0 : Finset V} {u v : V}
    (huv : u ≠ v)
    {r0 r1 r2 r3 r4 : V} (hr0 : r0 ∈ P) (hr1 : r1 ∈ P) (hr2 : r2 ∈ P) (hr3 : r3 ∈ P) (hr4 : r4 ∈ P)
    (h01 : r0 ≠ r1) (h02 : r0 ≠ r2) (h03 : r0 ≠ r3) (h04 : r0 ≠ r4)
    (h12 : r1 ≠ r2) (h13 : r1 ≠ r3) (h14 : r1 ≠ r4) (h23 : r2 ≠ r3) (h24 : r2 ≠ r4) (h34 : r3 ≠ r4)
    {y1 y2 y3 y4 : V}
    (hy1 : y1 ∈ (A0.erase u).erase v) (hy2 : y2 ∈ (A0.erase u).erase v)
    (hy3 : y3 ∈ (A0.erase u).erase v) (hy4 : y4 ∈ (A0.erase u).erase v)
    (hy12 : y1 ≠ y2) (hy13 : y1 ≠ y3) (hy14 : y1 ≠ y4) (hy23 : y2 ≠ y3) (hy24 : y2 ≠ y4) (hy34 : y3 ≠ y4)
    (ha0 : R.Adj r0 u ∧ R.Adj r0 y1) (ha1 : R.Adj r1 y1 ∧ R.Adj r1 y2) (ha2 : R.Adj r2 y2 ∧ R.Adj r2 y3)
    (ha3 : R.Adj r3 y3 ∧ R.Adj r3 y4) (ha4 : R.Adj r4 y4 ∧ R.Adj r4 v) :
    HasBipPath (fun (p : P) (a : ↥(insert u (insert v A0))) => R.Adj p.1 a.1) 5
      ⟨u, mem_insert_self _ _⟩ ⟨v, mem_insert_of_mem (mem_insert_self _ _)⟩ := by
  let S : Finset V := insert u (insert v A0)
  have hmem : ∀ y, y ∈ (A0.erase u).erase v → y ∈ S ∧ y ≠ u ∧ y ≠ v := fun y hy =>
    ⟨mem_insert_of_mem (mem_insert_of_mem (erase_subset _ _ (erase_subset _ _ hy))),
     (mem_erase.mp (erase_subset _ _ hy)).1, (mem_erase.mp hy).1⟩
  let xs : Fin 5 → P := ohVec5 ⟨r0, hr0⟩ ⟨r1, hr1⟩ ⟨r2, hr2⟩ ⟨r3, hr3⟩ ⟨r4, hr4⟩
  let ys : Fin 6 → S := ohVec6 ⟨u, mem_insert_self _ _⟩ ⟨y1, (hmem y1 hy1).1⟩ ⟨y2, (hmem y2 hy2).1⟩
    ⟨y3, (hmem y3 hy3).1⟩ ⟨y4, (hmem y4 hy4).1⟩ ⟨v, mem_insert_of_mem (mem_insert_self _ _)⟩
  refine ⟨xs, ys, ?_, ?_, rfl, rfl, fun i => ?_⟩
  · intro i j h; fin_cases i <;> fin_cases j <;> simp only [xs, ohVec5, Subtype.mk.injEq] at h <;>
      first | rfl | exact (h01 h).elim | exact (h01 h.symm).elim | exact (h02 h).elim | exact (h02 h.symm).elim |
        exact (h03 h).elim | exact (h03 h.symm).elim | exact (h04 h).elim | exact (h04 h.symm).elim |
        exact (h12 h).elim | exact (h12 h.symm).elim | exact (h13 h).elim | exact (h13 h.symm).elim |
        exact (h14 h).elim | exact (h14 h.symm).elim | exact (h23 h).elim | exact (h23 h.symm).elim |
        exact (h24 h).elim | exact (h24 h.symm).elim | exact (h34 h).elim | exact (h34 h.symm).elim
  · intro i j h; fin_cases i <;> fin_cases j <;> simp only [ys, ohVec6, Subtype.mk.injEq] at h <;>
      first | rfl | exact (huv h).elim | exact (huv h.symm).elim |
        exact ((hmem y1 hy1).2.1 h.symm).elim | exact ((hmem y1 hy1).2.1 h).elim |
        exact ((hmem y2 hy2).2.1 h.symm).elim | exact ((hmem y2 hy2).2.1 h).elim |
        exact ((hmem y3 hy3).2.1 h.symm).elim | exact ((hmem y3 hy3).2.1 h).elim |
        exact ((hmem y4 hy4).2.1 h.symm).elim | exact ((hmem y4 hy4).2.1 h).elim |
        exact ((hmem y1 hy1).2.2 h).elim | exact ((hmem y1 hy1).2.2 h.symm).elim |
        exact ((hmem y2 hy2).2.2 h).elim | exact ((hmem y2 hy2).2.2 h.symm).elim |
        exact ((hmem y3 hy3).2.2 h).elim | exact ((hmem y3 hy3).2.2 h.symm).elim |
        exact ((hmem y4 hy4).2.2 h).elim | exact ((hmem y4 hy4).2.2 h.symm).elim |
        exact (hy12 h).elim | exact (hy12 h.symm).elim | exact (hy13 h).elim | exact (hy13 h.symm).elim |
        exact (hy14 h).elim | exact (hy14 h.symm).elim | exact (hy23 h).elim | exact (hy23 h.symm).elim |
        exact (hy24 h).elim | exact (hy24 h.symm).elim | exact (hy34 h).elim | exact (hy34 h.symm).elim
  · fin_cases i; exact ha0; exact ha1; exact ha2; exact ha3; exact ha4

/-- **Ten-Path Lemma for 4 Full Rows + 1 Row Seeing `>= 3` (`|A0| >= 6`):**
    Works uniformly for both `|A| = 7` and `|A'| = 6` (covering S1, S2a, S2b, S3, and omitted-anchor `A.erase a`)! -/
private lemma oh_ten_path_of_four_full_one_deg3 {R : SimpleGraph V} {P A0 : Finset V}
    (hP : P.card = 5) (hA0 : 6 ≤ A0.card) {p5 : V} (hp5 : p5 ∈ P)
    (hfull : ∀ p ∈ P, p ≠ p5 → ∀ a ∈ A0, R.Adj p a)
    (hp5_deg : 3 ≤ (A0.filter (R.Adj p5)).card)
    {u v p1 p2 : V} (huv : u ≠ v) (hp1 : p1 ∈ P) (hp2 : p2 ∈ P) (hp12 : p1 ≠ p2)
    (hRp1 : R.Adj p1 u) (hRp2 : R.Adj p2 v) :
    HasBipPath (fun (p : P) (a : ↥(insert u (insert v A0))) => R.Adj p.1 a.1) 5
      ⟨u, mem_insert_self _ _⟩ ⟨v, mem_insert_of_mem (mem_insert_self _ _)⟩ := by
  let I : Finset V := (A0.erase u).erase v
  have hI4 : 4 ≤ I.card := by
    dsimp only [I]
    have h1 := oh_card_erase_ge A0 u
    have h2 := oh_card_erase_ge (A0.erase u) v
    omega
  have hIsub : I ⊆ A0 := (erase_subset _ _).trans (erase_subset _ _)
  have hcase_end : ∀ (x y r0 r4 : V), x ≠ y → r0 ∈ P → r4 ∈ P → r0 ≠ r4 → r0 = p5 →
      R.Adj r0 x → R.Adj r4 y →
      HasBipPath (fun (p : P) (a : ↥(insert x (insert y A0))) => R.Adj p.1 a.1) 5
        ⟨x, mem_insert_self _ _⟩ ⟨y, mem_insert_of_mem (mem_insert_self _ _)⟩ := by
    intro x y r0 r4 hxy hr0 hr4 hr04 hr0eq hRx hRy
    let J : Finset V := (A0.erase x).erase y
    have hJ4 : 4 ≤ J.card := by
      dsimp only [J]
      have h1 := oh_card_erase_ge A0 x
      have h2 := oh_card_erase_ge (A0.erase x) y
      omega
    have hJp5 : 1 ≤ (J.filter (R.Adj p5)).card := by
      have hsub : A0.filter (R.Adj p5) ⊆ insert x (insert y (J.filter (R.Adj p5))) := fun a ha => by
        by_cases hax : a = x
        · exact hax ▸ mem_insert_self _ _
        · by_cases hay : a = y
          · exact hay ▸ mem_insert_of_mem (mem_insert_self _ _)
          · exact mem_insert_of_mem (mem_insert_of_mem (mem_filter.mpr ⟨mem_erase.mpr ⟨hay, mem_erase.mpr ⟨hax, (mem_filter.mp ha).1⟩⟩, (mem_filter.mp ha).2⟩))
      have hle1 := card_le_card hsub
      have hle2 := card_insert_le x (insert y (J.filter (R.Adj p5)))
      have hle3 := card_insert_le y (J.filter (R.Adj p5))
      omega
    obtain ⟨y1, hy1F⟩ := card_pos.mp (by omega : 0 < (J.filter (R.Adj p5)).card)
    have hy1J : y1 ∈ J := (mem_filter.mp hy1F).1; have hp5y1 : R.Adj p5 y1 := (mem_filter.mp hy1F).2
    have hremJ : 3 ≤ (J.erase y1).card := by rw [card_erase_of_mem hy1J]; omega
    obtain ⟨S3, hS3s, hS3c⟩ := exists_subset_card_eq hremJ
    let e3 : Fin 3 ≃ S3 := (S3.equivFinOfCardEq hS3c).symm
    let y2 := (e3 0).1; let y3 := (e3 1).1; let y4 := (e3 2).1
    have hy2J : y2 ∈ J := erase_subset _ _ (hS3s (e3 0).2)
    have hy3J : y3 ∈ J := erase_subset _ _ (hS3s (e3 1).2)
    have hy4J : y4 ∈ J := erase_subset _ _ (hS3s (e3 2).2)
    have hy12 : y1 ≠ y2 := (mem_erase.mp (hS3s (e3 0).2)).1.symm
    have hy13 : y1 ≠ y3 := (mem_erase.mp (hS3s (e3 1).2)).1.symm
    have hy14 : y1 ≠ y4 := (mem_erase.mp (hS3s (e3 2).2)).1.symm
    have hy23 : y2 ≠ y3 := fun h => (by decide : (0 : Fin 3) ≠ 1) (e3.injective (Subtype.ext h))
    have hy24 : y2 ≠ y4 := fun h => (by decide : (0 : Fin 3) ≠ 2) (e3.injective (Subtype.ext h))
    have hy34 : y3 ≠ y4 := fun h => (by decide : (1 : Fin 3) ≠ 2) (e3.injective (Subtype.ext h))
    have hremP : ((P.erase r0).erase r4).card = 3 := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hr04.symm, hr4⟩), card_erase_of_mem hr0, hP]
    let eP : Fin 3 ≃ ((P.erase r0).erase r4) := (((P.erase r0).erase r4).equivFinOfCardEq hremP).symm
    let r1 := (eP 0).1; let r2 := (eP 1).1; let r3 := (eP 2).1
    have hr_mem : ∀ k : Fin 3, (eP k).1 ∈ P ∧ (eP k).1 ≠ r0 ∧ (eP k).1 ≠ r4 := fun k =>
      ⟨erase_subset _ _ (erase_subset _ _ (eP k).2), (mem_erase.mp (erase_subset _ _ (eP k).2)).1, (mem_erase.mp (eP k).2).1⟩
    have hr_ne : ∀ i j : Fin 3, i ≠ j → (eP i).1 ≠ (eP j).1 := fun i j hij h => hij (eP.injective (Subtype.ext h))
    have hJsub : J ⊆ A0 := (erase_subset _ _).trans (erase_subset _ _)
    exact oh_mk_ten_path hxy hr0 (hr_mem 0).1 (hr_mem 1).1 (hr_mem 2).1 hr4
      (hr_mem 0).2.1.symm (hr_mem 1).2.1.symm (hr_mem 2).2.1.symm hr04
      (hr_ne 0 1 (by decide)) (hr_ne 0 2 (by decide)) (hr_mem 0).2.2 (hr_ne 1 2 (by decide)) (hr_mem 1).2.2 (hr_mem 2).2.2
      hy1J hy2J hy3J hy4J hy12 hy13 hy14 hy23 hy24 hy34
      ⟨hRx, hr0eq ▸ hp5y1⟩
      ⟨hfull r1 (hr_mem 0).1 (hr0eq ▸ (hr_mem 0).2.1) y1 (hJsub hy1J), hfull r1 (hr_mem 0).1 (hr0eq ▸ (hr_mem 0).2.1) y2 (hJsub hy2J)⟩
      ⟨hfull r2 (hr_mem 1).1 (hr0eq ▸ (hr_mem 1).2.1) y2 (hJsub hy2J), hfull r2 (hr_mem 1).1 (hr0eq ▸ (hr_mem 1).2.1) y3 (hJsub hy3J)⟩
      ⟨hfull r3 (hr_mem 2).1 (hr0eq ▸ (hr_mem 2).2.1) y3 (hJsub hy3J), hfull r3 (hr_mem 2).1 (hr0eq ▸ (hr_mem 2).2.1) y4 (hJsub hy4J)⟩
      ⟨hfull r4 hr4 (hr0eq ▸ hr04.symm) y4 (hJsub hy4J), hRy⟩
  by_cases h1 : p1 = p5
  · exact hcase_end u v p1 p2 huv hp1 hp2 hp12 h1 hRp1 hRp2
  · by_cases h2 : p2 = p5
    · have hs := hcase_end v u p2 p1 huv.symm hp2 hp1 hp12.symm h2 hRp2 hRp1
      have hsym := hs.symm
      have hEq : insert v (insert u A0) = insert u (insert v A0) := insert_comm v u A0
      obtain ⟨xs, ys, hxs, hys, hy0, hy5, hadj⟩ := hsym
      exact ⟨xs, fun i => ⟨(ys i).1, hEq ▸ (ys i).2⟩, hxs,
        fun a b h => hys (Subtype.ext (Subtype.mk.inj h)),
        Subtype.ext (by dsimp only; rw [hy0]), Subtype.ext (by dsimp only; rw [hy5]), hadj⟩
    · by_cases hI2 : 2 ≤ (I.filter (R.Adj p5)).card
      · obtain ⟨y2, hy2F, y3, hy3F, hy23⟩ := one_lt_card.mp (by omega : 1 < (I.filter (R.Adj p5)).card)
        have hy2I := (mem_filter.mp hy2F).1; have hy3I := (mem_filter.mp hy3F).1
        have hp5y2 := (mem_filter.mp hy2F).2; have hp5y3 := (mem_filter.mp hy3F).2
        have hremI : 2 ≤ ((I.erase y2).erase y3).card := by
          rw [card_erase_of_mem (mem_erase.mpr ⟨hy23.symm, hy3I⟩), card_erase_of_mem hy2I]; omega
        obtain ⟨y1, hy1E, y4, hy4E, hy14⟩ := one_lt_card.mp (by omega : 1 < ((I.erase y2).erase y3).card)
        have hy1I : y1 ∈ I := erase_subset _ _ (erase_subset _ _ hy1E)
        have hy4I : y4 ∈ I := erase_subset _ _ (erase_subset _ _ hy4E)
        have hy12 : y1 ≠ y2 := (mem_erase.mp (erase_subset _ _ hy1E)).1
        have hy13 : y1 ≠ y3 := (mem_erase.mp hy1E).1
        have hy24 : y2 ≠ y4 := (mem_erase.mp (erase_subset _ _ hy4E)).1.symm
        have hy34 : y3 ≠ y4 := (mem_erase.mp hy4E).1.symm
        have hremP : (((P.erase p1).erase p2).erase p5).card = 2 := by
          rw [card_erase_of_mem (mem_erase.mpr ⟨Ne.symm h2, mem_erase.mpr ⟨Ne.symm h1, hp5⟩⟩),
              card_erase_of_mem (mem_erase.mpr ⟨hp12.symm, hp2⟩), card_erase_of_mem hp1, hP]
        obtain ⟨r1, r3, hr13, hEqP⟩ := card_eq_two.mp hremP
        have hr1m : r1 ∈ ((P.erase p1).erase p2).erase p5 := hEqP.symm ▸ mem_insert_self _ _
        have hr3m : r3 ∈ ((P.erase p1).erase p2).erase p5 := hEqP.symm ▸ mem_insert_of_mem (mem_singleton_self _)
        have hr1P : r1 ∈ P := erase_subset _ _ (erase_subset _ _ (erase_subset _ _ hr1m))
        have hr3P : r3 ∈ P := erase_subset _ _ (erase_subset _ _ (erase_subset _ _ hr3m))
        have hr1_ne5 : r1 ≠ p5 := (mem_erase.mp hr1m).1
        have hr1_ne2 : r1 ≠ p2 := (mem_erase.mp (erase_subset _ _ hr1m)).1
        have hr1_ne1 : r1 ≠ p1 := (mem_erase.mp (erase_subset _ _ (erase_subset _ _ hr1m))).1
        have hr3_ne5 : r3 ≠ p5 := (mem_erase.mp hr3m).1
        have hr3_ne2 : r3 ≠ p2 := (mem_erase.mp (erase_subset _ _ hr3m)).1
        have hr3_ne1 : r3 ≠ p1 := (mem_erase.mp (erase_subset _ _ (erase_subset _ _ hr3m))).1
        exact oh_mk_ten_path huv hp1 hr1P hp5 hr3P hp2
          hr1_ne1.symm h1 hr3_ne1.symm hp12 hr1_ne5 hr13 hr1_ne2 hr3_ne5.symm (Ne.symm h2) hr3_ne2
          hy1I hy2I hy3I hy4I hy12 hy13 hy14 hy23 hy24 hy34
          ⟨hRp1, hfull p1 hp1 h1 y1 (hIsub hy1I)⟩
          ⟨hfull r1 hr1P hr1_ne5 y1 (hIsub hy1I), hfull r1 hr1P hr1_ne5 y2 (hIsub hy2I)⟩
          ⟨hp5y2, hp5y3⟩
          ⟨hfull r3 hr3P hr3_ne5 y3 (hIsub hy3I), hfull r3 hr3P hr3_ne5 y4 (hIsub hy4I)⟩
          ⟨hfull p2 hp2 h2 y4 (hIsub hy4I), hRp2⟩
      · -- `|(I.filter (R.Adj p5))| <= 1` with `|(A0.filter (R.Adj p5))| >= 3` forces `R.Adj p5 u`!
        have hRp5u : R.Adj p5 u := by
          by_contra hn
          have hsub : A0.filter (R.Adj p5) ⊆ insert v (I.filter (R.Adj p5)) := fun a ha => by
            by_cases hav : a = v; exact hav ▸ mem_insert_self _ _
            have hau : a ≠ u := fun h => hn (h ▸ (mem_filter.mp ha).2)
            exact mem_insert_of_mem (mem_filter.mpr ⟨mem_erase.mpr ⟨hav, mem_erase.mpr ⟨hau, (mem_filter.mp ha).1⟩⟩, (mem_filter.mp ha).2⟩)
          have hle := (card_le_card hsub).trans (card_insert_le _ _); omega
        exact hcase_end u v p5 p2 huv hp5 hp2 (Ne.symm h2) rfl hRp5u hRp2

/-- **Ten-Path Lemma for 3 Full Rows + 2 Rows Seeing `>= 5` on `|A| = 7` (S2c).** -/
private lemma oh_ten_path_of_three_full_two_miss2 {R : SimpleGraph V} {P A : Finset V}
    (hP : P.card = 5) (hA : A.card = 7) {q1 q2 : V} (hq1 : q1 ∈ P) (hq2 : q2 ∈ P) (hq12 : q1 ≠ q2)
    (hfull : ∀ p ∈ P, p ≠ q1 → p ≠ q2 → ∀ a ∈ A, R.Adj p a)
    (hq1m : (A.filter fun a => ¬ R.Adj q1 a).card ≤ 2)
    (hq2m : (A.filter fun a => ¬ R.Adj q2 a).card ≤ 2)
    {u v p1 p2 : V} (huv : u ≠ v) (hp1 : p1 ∈ P) (hp2 : p2 ∈ P) (hp12 : p1 ≠ p2)
    (hRp1 : R.Adj p1 u) (hRp2 : R.Adj p2 v) :
    HasBipPath (fun (p : P) (a : ↥(insert u (insert v A))) => R.Adj p.1 a.1) 5
      ⟨u, mem_insert_self _ _⟩ ⟨v, mem_insert_of_mem (mem_insert_self _ _)⟩ := by
  let I : Finset V := (A.erase u).erase v
  have hI5 : 5 ≤ I.card := by
    dsimp only [I]
    have h1 := oh_card_erase_ge A u
    have h2 := oh_card_erase_ge (A.erase u) v
    omega
  have hIsub : I ⊆ A := (erase_subset _ _).trans (erase_subset _ _)
  -- Helper: given an ordering `(r0, r1, r2, r3, r4)` of `P` with `R.Adj r0 u`, `R.Adj r4 v`,
  -- all 4 gap lists `>= 3`, and at least one gap list `>= 4`, Hall finds `y1..y4`!
  have hbuild : ∀ (r0 r1 r2 r3 r4 : V), r0 ∈ P → r1 ∈ P → r2 ∈ P → r3 ∈ P → r4 ∈ P →
      r0 ≠ r1 → r0 ≠ r2 → r0 ≠ r3 → r0 ≠ r4 → r1 ≠ r2 → r1 ≠ r3 → r1 ≠ r4 → r2 ≠ r3 → r2 ≠ r4 → r3 ≠ r4 →
      R.Adj r0 u → R.Adj r4 v →
      3 ≤ (I.filter fun a => R.Adj r0 a ∧ R.Adj r1 a).card →
      3 ≤ (I.filter fun a => R.Adj r1 a ∧ R.Adj r2 a).card →
      3 ≤ (I.filter fun a => R.Adj r2 a ∧ R.Adj r3 a).card →
      3 ≤ (I.filter fun a => R.Adj r3 a ∧ R.Adj r4 a).card →
      (4 ≤ (I.filter fun a => R.Adj r0 a ∧ R.Adj r1 a).card ∨
       4 ≤ (I.filter fun a => R.Adj r1 a ∧ R.Adj r2 a).card ∨
       4 ≤ (I.filter fun a => R.Adj r2 a ∧ R.Adj r3 a).card ∨
       4 ≤ (I.filter fun a => R.Adj r3 a ∧ R.Adj r4 a).card) →
      HasBipPath (fun (p : P) (a : ↥(insert u (insert v A))) => R.Adj p.1 a.1) 5
        ⟨u, mem_insert_self _ _⟩ ⟨v, mem_insert_of_mem (mem_insert_self _ _)⟩ := by
    intro r0 r1 r2 r3 r4 hr0 hr1 hr2 hr3 hr4 h01 h02 h03 h04 h12 h13 h14 h23 h24 h34 hRu hRv hg0 hg1 hg2 hg3 hge4
    let L0 := I.filter fun a => R.Adj r0 a ∧ R.Adj r1 a
    let L1 := I.filter fun a => R.Adj r1 a ∧ R.Adj r2 a
    let L2 := I.filter fun a => R.Adj r2 a ∧ R.Adj r3 a
    let L3 := I.filter fun a => R.Adj r3 a ∧ R.Adj r4 a
    let L : Fin 4 → Finset V := ohVec4 L0 L1 L2 L3
    have hge3 : ∀ k : Fin 4, 3 ≤ (L k).card := fun k => by fin_cases k; exact hg0; exact hg1; exact hg2; exact hg3
    have hHall : ∀ s : Finset (Fin 4), s.card ≤ (s.biUnion L).card := fun s => by
      have hsle4 : s.card ≤ 4 := (card_le_univ s).trans (by rw [Fintype.card_fin])
      by_cases hs0 : s.card = 0
      · omega
      · by_cases hsle3 : s.card ≤ 3
        · obtain ⟨k0, hk0⟩ := card_pos.mp (by omega : 0 < s.card)
          exact hsle3.trans ((hge3 k0).trans (card_le_card (subset_biUnion_of_mem L hk0)))
        · have hs_univ : s = univ := eq_of_subset_of_card_le (subset_univ s) (by rw [card_univ, Fintype.card_fin]; omega)
          rcases hge4 with h4 | h4 | h4 | h4
          · have hsub : L0 ⊆ s.biUnion L := by simpa [L, ohVec4] using subset_biUnion_of_mem L (hs_univ ▸ mem_univ (0 : Fin 4))
            exact hsle4.trans (h4.trans (card_le_card hsub))
          · have hsub : L1 ⊆ s.biUnion L := by simpa [L, ohVec4] using subset_biUnion_of_mem L (hs_univ ▸ mem_univ (1 : Fin 4))
            exact hsle4.trans (h4.trans (card_le_card hsub))
          · have hsub : L2 ⊆ s.biUnion L := by simpa [L, ohVec4] using subset_biUnion_of_mem L (hs_univ ▸ mem_univ (2 : Fin 4))
            exact hsle4.trans (h4.trans (card_le_card hsub))
          · have hsub : L3 ⊆ s.biUnion L := by simpa [L, ohVec4] using subset_biUnion_of_mem L (hs_univ ▸ mem_univ (3 : Fin 4))
            exact hsle4.trans (h4.trans (card_le_card hsub))
    obtain ⟨f, hfinj, hfmem⟩ := hall_sdr L hHall
    have hf0 := mem_filter.mp (hfmem 0); have hf1 := mem_filter.mp (hfmem 1)
    have hf2 := mem_filter.mp (hfmem 2); have hf3 := mem_filter.mp (hfmem 3)
    exact oh_mk_ten_path huv hr0 hr1 hr2 hr3 hr4 h01 h02 h03 h04 h12 h13 h14 h23 h24 h34
      hf0.1 hf1.1 hf2.1 hf3.1
      (fun h => (by decide : (0 : Fin 4) ≠ 1) (hfinj h)) (fun h => (by decide : (0 : Fin 4) ≠ 2) (hfinj h))
      (fun h => (by decide : (0 : Fin 4) ≠ 3) (hfinj h)) (fun h => (by decide : (1 : Fin 4) ≠ 2) (hfinj h))
      (fun h => (by decide : (1 : Fin 4) ≠ 3) (hfinj h)) (fun h => (by decide : (2 : Fin 4) ≠ 3) (hfinj h))
      ⟨hRu, hf0.2.1⟩ ⟨hf0.2.2, hf1.2.1⟩ ⟨hf1.2.2, hf2.2.1⟩ ⟨hf2.2.2, hf3.2.1⟩ ⟨hf3.2.2, hRv⟩
  -- Helper: size of gap list `(r, r')` when at least one is full (not in `{q1, q2}`)!
  have hmiss_le2 : ∀ p ∈ P, (I.filter fun a => ¬ R.Adj p a).card ≤ 2 := fun p hp => by
    by_cases e1 : p = q1
    · exact (card_le_card fun a ha => mem_filter.mpr ⟨hIsub (mem_filter.mp ha).1, e1 ▸ (mem_filter.mp ha).2⟩).trans hq1m
    · by_cases e2 : p = q2
      · exact (card_le_card fun a ha => mem_filter.mpr ⟨hIsub (mem_filter.mp ha).1, e2 ▸ (mem_filter.mp ha).2⟩).trans hq2m
      · rw [card_eq_zero.mpr (filter_eq_empty_iff.mpr fun a ha h => h (hfull p hp e1 e2 a (hIsub ha)))]; omega
  have hgap_full : ∀ (r r' : V), r ∈ P → r' ∈ P → r ≠ q1 → r ≠ q2 → r' ≠ q1 → r' ≠ q2 →
      I.card ≤ (I.filter fun a => R.Adj r a ∧ R.Adj r' a).card := fun r r' hr hr' h1 h2 h3 h4 => by
    rw [filter_true_of_mem fun a ha => ⟨hfull r hr h1 h2 a (hIsub ha), hfull r' hr' h3 h4 a (hIsub ha)⟩]
  have hgap_one : ∀ (r r' : V), r ∈ P → r' ∈ P → (r ≠ q1 ∧ r ≠ q2) ∨ (r' ≠ q1 ∧ r' ≠ q2) →
      I.card - 2 ≤ (I.filter fun a => R.Adj r a ∧ R.Adj r' a).card := fun r r' hr hr' hor => by
    rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hEq : (I.filter fun a => R.Adj r a ∧ R.Adj r' a) = I.filter (R.Adj r') := by
        ext a; simp only [mem_filter]; exact ⟨fun ⟨ha, _, h⟩ => ⟨ha, h⟩, fun ⟨ha, h⟩ => ⟨ha, hfull r hr h1 h2 a (hIsub ha), h⟩⟩
      rw [hEq]; have hpart := Finset.card_filter_add_card_filter_not (s := I) (p := R.Adj r'); have := hmiss_le2 r' hr'; omega
    · have hEq : (I.filter fun a => R.Adj r a ∧ R.Adj r' a) = I.filter (R.Adj r) := by
        ext a; simp only [mem_filter]; exact ⟨fun ⟨ha, h, _⟩ => ⟨ha, h⟩, fun ⟨ha, h⟩ => ⟨ha, h, hfull r' hr' h1 h2 a (hIsub ha)⟩⟩
      rw [hEq]; have hpart := Finset.card_filter_add_card_filter_not (s := I) (p := R.Adj r); have := hmiss_le2 r hr; omega
  -- Helper A: ends are `{q1, q2}` (in either order `a, b`)!
  have hcase_both_ends : ∀ (a b : V), (a = q1 ∧ b = q2) ∨ (a = q2 ∧ b = q1) → R.Adj a u → R.Adj b v →
      HasBipPath (fun (p : P) (x : ↥(insert u (insert v A))) => R.Adj p.1 x.1) 5
        ⟨u, mem_insert_self _ _⟩ ⟨v, mem_insert_of_mem (mem_insert_self _ _)⟩ := by
    intro a b hab hRa hRb
    have haP : a ∈ P := hab.elim (fun h => h.1 ▸ hq1) (fun h => h.1 ▸ hq2)
    have hbP : b ∈ P := hab.elim (fun h => h.2 ▸ hq2) (fun h => h.2 ▸ hq1)
    have hab_ne : a ≠ b := hab.elim (fun h => h.1 ▸ h.2 ▸ hq12) (fun h => h.1 ▸ h.2 ▸ hq12.symm)
    have hremP : ((P.erase a).erase b).card = 3 := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hab_ne.symm, hbP⟩), card_erase_of_mem haP, hP]
    let e3 : Fin 3 ≃ ((P.erase a).erase b) := (((P.erase a).erase b).equivFinOfCardEq hremP).symm
    let r1 := (e3 0).1; let r2 := (e3 1).1; let r3 := (e3 2).1
    have hrm : ∀ k : Fin 3, (e3 k).1 ∈ P ∧ (e3 k).1 ≠ a ∧ (e3 k).1 ≠ b ∧ (e3 k).1 ≠ q1 ∧ (e3 k).1 ≠ q2 := fun k => by
      have hm := (e3 k).2
      have h1 : (e3 k).1 ∈ P := erase_subset _ _ (erase_subset _ _ hm)
      have h2 : (e3 k).1 ≠ a := (mem_erase.mp (erase_subset _ _ hm)).1
      have h3 : (e3 k).1 ≠ b := (mem_erase.mp hm).1
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨h1, h2, h3, h2, h3⟩
      · exact ⟨h1, h2, h3, h3, h2⟩
    have hrn : ∀ i j : Fin 3, i ≠ j → (e3 i).1 ≠ (e3 j).1 := fun i j hij h => hij (e3.injective (Subtype.ext h))
    refine hbuild a r1 r2 r3 b haP (hrm 0).1 (hrm 1).1 (hrm 2).1 hbP
      (hrm 0).2.1.symm (hrm 1).2.1.symm (hrm 2).2.1.symm hab_ne
      (hrn 0 1 (by decide)) (hrn 0 2 (by decide)) (hrm 0).2.2.1 (hrn 1 2 (by decide)) (hrm 1).2.2.1 (hrm 2).2.2.1
      hRa hRb
      (by have := hgap_one a r1 haP (hrm 0).1 (Or.inr ⟨(hrm 0).2.2.2.1, (hrm 0).2.2.2.2⟩); omega)
      (by have := hgap_full r1 r2 (hrm 0).1 (hrm 1).1 (hrm 0).2.2.2.1 (hrm 0).2.2.2.2 (hrm 1).2.2.2.1 (hrm 1).2.2.2.2; omega)
      (by have := hgap_full r2 r3 (hrm 1).1 (hrm 2).1 (hrm 1).2.2.2.1 (hrm 1).2.2.2.2 (hrm 2).2.2.2.1 (hrm 2).2.2.2.2; omega)
      (by have := hgap_one r3 b (hrm 2).1 hbP (Or.inl ⟨(hrm 2).2.2.2.1, (hrm 2).2.2.2.2⟩); omega)
      (Or.inr (Or.inl (by have := hgap_full r1 r2 (hrm 0).1 (hrm 1).1 (hrm 0).2.2.2.1 (hrm 0).2.2.2.2 (hrm 1).2.2.2.1 (hrm 1).2.2.2.2; omega)))
  -- Helper B: `p1 ∈ {q1, q2}` and `p2 ∉ {q1, q2}` -> order `(p1, r1, qB, r2, p2)`!
  have hcase_left_end : ∀ (qA qB : V), (qA = q1 ∧ qB = q2) ∨ (qA = q2 ∧ qB = q1) →
      p1 = qA → p2 ≠ q1 → p2 ≠ q2 →
      HasBipPath (fun (p : P) (x : ↥(insert u (insert v A))) => R.Adj p.1 x.1) 5
        ⟨u, mem_insert_self _ _⟩ ⟨v, mem_insert_of_mem (mem_insert_self _ _)⟩ := by
    intro qA qB hAB hp1A hp21 hp22
    have hqBP : qB ∈ P := hAB.elim (fun h => h.2 ▸ hq2) (fun h => h.2 ▸ hq1)
    have hqAB : qA ≠ qB := hAB.elim (fun h => h.1 ▸ h.2 ▸ hq12) (fun h => h.1 ▸ h.2 ▸ hq12.symm)
    have hp2B : p2 ≠ qB := hAB.elim (fun h => h.2 ▸ hp22) (fun h => h.2 ▸ hp21)
    let P2 := ((P.erase qA).erase qB).erase p2
    have hP2c : P2.card = 2 := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hp2B, mem_erase.mpr ⟨hp1A ▸ hp12.symm, hp2⟩⟩),
          card_erase_of_mem (mem_erase.mpr ⟨hqAB.symm, hqBP⟩), card_erase_of_mem (hp1A ▸ hp1), hP]
    obtain ⟨r1, r2, hr12, hEqP2⟩ := card_eq_two.mp hP2c
    have hinfo : ∀ r ∈ P2, r ∈ P ∧ r ≠ qA ∧ r ≠ qB ∧ r ≠ p2 ∧ r ≠ q1 ∧ r ≠ q2 := fun r hr => by
      have h1 : r ∈ P := erase_subset _ _ (erase_subset _ _ (erase_subset _ _ hr))
      have h2 : r ≠ qA := (mem_erase.mp (erase_subset _ _ (erase_subset _ _ hr))).1
      have h3 : r ≠ qB := (mem_erase.mp (erase_subset _ _ hr)).1
      have h4 : r ≠ p2 := (mem_erase.mp hr).1
      rcases hAB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨h1, h2, h3, h4, h2, h3⟩
      · exact ⟨h1, h2, h3, h4, h3, h2⟩
    have h1 := hinfo r1 (hEqP2.symm ▸ mem_insert_self _ _)
    have h2 := hinfo r2 (hEqP2.symm ▸ mem_insert_of_mem (mem_singleton_self _))
    refine hbuild p1 r1 qB r2 p2 hp1 h1.1 hqBP h2.1 hp2
      (hp1A ▸ h1.2.1.symm) (hp1A ▸ hqAB) (hp1A ▸ h2.2.1.symm) hp12
      h1.2.2.1 hr12 h1.2.2.2.1 h2.2.2.1.symm hp2B.symm h2.2.2.2.1
      hRp1 hRp2
      (by have := hgap_one p1 r1 hp1 h1.1 (Or.inr ⟨h1.2.2.2.2.1, h1.2.2.2.2.2⟩); omega)
      (by have := hgap_one r1 qB h1.1 hqBP (Or.inl ⟨h1.2.2.2.2.1, h1.2.2.2.2.2⟩); omega)
      (by have := hgap_one qB r2 hqBP h2.1 (Or.inr ⟨h2.2.2.2.2.1, h2.2.2.2.2.2⟩); omega)
      (by have := hgap_full r2 p2 h2.1 hp2 h2.2.2.2.2.1 h2.2.2.2.2.2 hp21 hp22; omega)
      (Or.inr (Or.inr (Or.inr (by have := hgap_full r2 p2 h2.1 hp2 h2.2.2.2.2.1 h2.2.2.2.2.2 hp21 hp22; omega))))
  -- Helper C: `p2 ∈ {q1, q2}` and `p1 ∉ {q1, q2}` -> order `(p1, r1, qB, r2, p2)`!
  have hcase_right_end : ∀ (qA qB : V), (qA = q1 ∧ qB = q2) ∨ (qA = q2 ∧ qB = q1) →
      p2 = qA → p1 ≠ q1 → p1 ≠ q2 →
      HasBipPath (fun (p : P) (x : ↥(insert u (insert v A))) => R.Adj p.1 x.1) 5
        ⟨u, mem_insert_self _ _⟩ ⟨v, mem_insert_of_mem (mem_insert_self _ _)⟩ := by
    intro qA qB hAB hp2A hp11 hp12'
    have hqBP : qB ∈ P := hAB.elim (fun h => h.2 ▸ hq2) (fun h => h.2 ▸ hq1)
    have hqAB : qA ≠ qB := hAB.elim (fun h => h.1 ▸ h.2 ▸ hq12) (fun h => h.1 ▸ h.2 ▸ hq12.symm)
    have hp1B : p1 ≠ qB := hAB.elim (fun h => h.2 ▸ hp12') (fun h => h.2 ▸ hp11)
    let P2 := ((P.erase qA).erase qB).erase p1
    have hP2c : P2.card = 2 := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hp1B, mem_erase.mpr ⟨hp2A ▸ hp12, hp1⟩⟩),
          card_erase_of_mem (mem_erase.mpr ⟨hqAB.symm, hqBP⟩), card_erase_of_mem (hp2A ▸ hp2), hP]
    obtain ⟨r1, r2, hr12, hEqP2⟩ := card_eq_two.mp hP2c
    have hinfo : ∀ r ∈ P2, r ∈ P ∧ r ≠ qA ∧ r ≠ qB ∧ r ≠ p1 ∧ r ≠ q1 ∧ r ≠ q2 := fun r hr => by
      have h1 : r ∈ P := erase_subset _ _ (erase_subset _ _ (erase_subset _ _ hr))
      have h2 : r ≠ qA := (mem_erase.mp (erase_subset _ _ (erase_subset _ _ hr))).1
      have h3 : r ≠ qB := (mem_erase.mp (erase_subset _ _ hr)).1
      have h4 : r ≠ p1 := (mem_erase.mp hr).1
      rcases hAB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨h1, h2, h3, h4, h2, h3⟩
      · exact ⟨h1, h2, h3, h4, h3, h2⟩
    have h1 := hinfo r1 (hEqP2.symm ▸ mem_insert_self _ _)
    have h2 := hinfo r2 (hEqP2.symm ▸ mem_insert_of_mem (mem_singleton_self _))
    refine hbuild p1 r1 qB r2 p2 hp1 h1.1 hqBP h2.1 hp2
      h1.2.2.2.1.symm hp1B h2.2.2.2.1.symm hp12
      h1.2.2.1 hr12 (hp2A ▸ h1.2.1) h2.2.2.1.symm (hp2A ▸ hqAB.symm) (hp2A ▸ h2.2.1)
      hRp1 hRp2
      (by have := hgap_full p1 r1 hp1 h1.1 hp11 hp12' h1.2.2.2.2.1 h1.2.2.2.2.2; omega)
      (by have := hgap_one r1 qB h1.1 hqBP (Or.inl ⟨h1.2.2.2.2.1, h1.2.2.2.2.2⟩); omega)
      (by have := hgap_one qB r2 hqBP h2.1 (Or.inr ⟨h2.2.2.2.2.1, h2.2.2.2.2.2⟩); omega)
      (by have := hgap_one r2 p2 h2.1 hp2 (Or.inl ⟨h2.2.2.2.2.1, h2.2.2.2.2.2⟩); omega)
      (Or.inl (by have := hgap_full p1 r1 hp1 h1.1 hp11 hp12' h1.2.2.2.2.1 h1.2.2.2.2.2; omega))
  -- Now dispatch!
  by_cases h11 : p1 = q1
  · by_cases h22 : p2 = q2
    · exact hcase_both_ends q1 q2 (Or.inl ⟨rfl, rfl⟩) (h11 ▸ hRp1) (h22 ▸ hRp2)
    · exact hcase_left_end q1 q2 (Or.inl ⟨rfl, rfl⟩) h11 (fun h => hp12 (h11.trans h.symm)) h22
  · by_cases h12 : p1 = q2
    · by_cases h21 : p2 = q1
      · exact hcase_both_ends q2 q1 (Or.inr ⟨rfl, rfl⟩) (h12 ▸ hRp1) (h21 ▸ hRp2)
      · exact hcase_left_end q2 q1 (Or.inr ⟨rfl, rfl⟩) h12 h21 (fun h => hp12 (h12.trans h.symm))
    · by_cases h21 : p2 = q1
      · exact hcase_right_end q1 q2 (Or.inl ⟨rfl, rfl⟩) h21 h11 h12
      · by_cases h22 : p2 = q2
        · exact hcase_right_end q2 q1 (Or.inr ⟨rfl, rfl⟩) h22 h11 h12
        · -- Neither `p1` nor `p2` is in `{q1, q2}`!
          by_cases hboth : R.Adj q1 u ∧ R.Adj q2 v
          · exact hcase_both_ends q1 q2 (Or.inl ⟨rfl, rfl⟩) hboth.1 hboth.2
          · -- Order `(p1, q1, r2, q2, p2)` where `r2` is the 3rd full row!
            let P1 := (((P.erase p1).erase p2).erase q1).erase q2
            have hP1c : P1.card = 1 := by
              rw [card_erase_of_mem (mem_erase.mpr ⟨hq12.symm, mem_erase.mpr ⟨Ne.symm h22, mem_erase.mpr ⟨Ne.symm h12, hq2⟩⟩⟩),
                  card_erase_of_mem (mem_erase.mpr ⟨Ne.symm h21, mem_erase.mpr ⟨Ne.symm h11, hq1⟩⟩),
                  card_erase_of_mem (mem_erase.mpr ⟨hp12.symm, hp2⟩), card_erase_of_mem hp1, hP]
            obtain ⟨r2, hEqP1⟩ := card_eq_one.mp hP1c
            have hr2m : r2 ∈ P1 := hEqP1.symm ▸ mem_singleton_self r2
            have hr2P : r2 ∈ P := erase_subset _ _ (erase_subset _ _ (erase_subset _ _ (erase_subset _ _ hr2m)))
            have hr2q2 : r2 ≠ q2 := (mem_erase.mp hr2m).1
            have hr2q1 : r2 ≠ q1 := (mem_erase.mp (erase_subset _ _ hr2m)).1
            have hr2p2 : r2 ≠ p2 := (mem_erase.mp (erase_subset _ _ (erase_subset _ _ hr2m))).1
            have hr2p1 : r2 ≠ p1 := (mem_erase.mp (erase_subset _ _ (erase_subset _ _ (erase_subset _ _ hr2m)))).1
            refine hbuild p1 q1 r2 q2 p2 hp1 hq1 hr2P hq2 hp2
              h11 hr2p1.symm h12 hp12 hr2q1.symm hq12 (Ne.symm h21) hr2q2 hr2p2 (Ne.symm h22)
              hRp1 hRp2
              (by have := hgap_one p1 q1 hp1 hq1 (Or.inl ⟨h11, h12⟩); omega)
              (by have := hgap_one q1 r2 hq1 hr2P (Or.inr ⟨hr2q1, hr2q2⟩); omega)
              (by have := hgap_one r2 q2 hr2P hq2 (Or.inl ⟨hr2q1, hr2q2⟩); omega)
              (by have := hgap_one q2 p2 hq2 hp2 (Or.inr ⟨h21, h22⟩); omega) ?_
            by_cases hI6 : 6 ≤ I.card
            · exact Or.inl (by have := hgap_one p1 q1 hp1 hq1 (Or.inl ⟨h11, h12⟩); omega)
            · -- `I.card = 5` forces `u ∈ A` and `v ∈ A`!
              have huA : u ∈ A := by
                by_contra hn; have h1 : (A.erase u).card = 7 := by rw [erase_eq_of_notMem hn, hA]
                have h2 := oh_card_erase_ge (A.erase u) v
                change (A.erase u).card - 1 ≤ I.card at h2; omega
              have hvA : v ∈ A := by
                by_contra hn; have h1 : (A.erase u).card = 6 := by rw [card_erase_of_mem huA, hA]
                have h2 : I.card = 6 := by dsimp only [I]; rw [erase_eq_of_notMem (fun hm => hn (erase_subset _ _ hm)), h1]
                omega
              -- Since `¬ (R.Adj q1 u ∧ R.Adj q2 v)`, either `¬ R.Adj q1 u` (`q1` misses `<= 1` on `I`) or `¬ R.Adj q2 v` (`q2` misses `<= 1` on `I`)!
              by_cases hq1u : R.Adj q1 u
              · have hnq2v : ¬ R.Adj q2 v := fun h => hboth ⟨hq1u, h⟩
                have hq2I1 : (I.filter fun a => ¬ R.Adj q2 a).card ≤ 1 := by
                  have hsub : insert v (I.filter fun a => ¬ R.Adj q2 a) ⊆ A.filter fun a => ¬ R.Adj q2 a :=
                    insert_subset (mem_filter.mpr ⟨hvA, hnq2v⟩) fun a ha => mem_filter.mpr ⟨hIsub (mem_filter.mp ha).1, (mem_filter.mp ha).2⟩
                  have hvnot : v ∉ I.filter fun a => ¬ R.Adj q2 a := fun hm => (mem_erase.mp (mem_filter.mp hm).1).1 rfl
                  have hle := card_le_card hsub; rw [card_insert_of_notMem hvnot] at hle; omega
                refine Or.inr (Or.inr (Or.inr ?_))
                have hEq : (I.filter fun a => R.Adj q2 a ∧ R.Adj p2 a) = I.filter (R.Adj q2) := by
                  ext a; simp only [mem_filter]; exact ⟨fun ⟨ha, h, _⟩ => ⟨ha, h⟩, fun ⟨ha, h⟩ => ⟨ha, h, hfull p2 hp2 h21 h22 a (hIsub ha)⟩⟩
                rw [hEq]; have hpart := Finset.card_filter_add_card_filter_not (s := I) (p := R.Adj q2); omega
              · have hq1I1 : (I.filter fun a => ¬ R.Adj q1 a).card ≤ 1 := by
                  have hsub : insert u (I.filter fun a => ¬ R.Adj q1 a) ⊆ A.filter fun a => ¬ R.Adj q1 a :=
                    insert_subset (mem_filter.mpr ⟨huA, hq1u⟩) fun a ha => mem_filter.mpr ⟨hIsub (mem_filter.mp ha).1, (mem_filter.mp ha).2⟩
                  have hunot : u ∉ I.filter fun a => ¬ R.Adj q1 a := fun hm => (mem_erase.mp (erase_subset _ _ (mem_filter.mp hm).1)).1 rfl
                  have hle := card_le_card hsub; rw [card_insert_of_notMem hunot] at hle; omega
                refine Or.inl ?_
                have hEq : (I.filter fun a => R.Adj p1 a ∧ R.Adj q1 a) = I.filter (R.Adj q1) := by
                  ext a; simp only [mem_filter]; exact ⟨fun ⟨ha, _, h⟩ => ⟨ha, h⟩, fun ⟨ha, h⟩ => ⟨ha, hfull p1 hp1 h11 h12 a (hIsub ha), h⟩⟩
                rw [hEq]; have hpart := Finset.card_filter_add_card_filter_not (s := I) (p := R.Adj q1); omega

/-- **Six-Path Lemma (Property 2) for 4 Full Rows + 1 Row Seeing `>= 3` on `|A0| >= 6`.** -/
private lemma oh_six_path_of_four_full_one_deg3 {R : SimpleGraph V} {P A0 : Finset V}
    (hP : P.card = 5) (hA0 : 6 ≤ A0.card) {p5 : V} (_hp5 : p5 ∈ P)
    (hfull : ∀ p ∈ P, p ≠ p5 → ∀ a ∈ A0, R.Adj p a)
    (hp5_deg : 3 ≤ (A0.filter (R.Adj p5)).card)
    {p1 p2 a_excl : V} (hp1 : p1 ∈ P) (hp2 : p2 ∈ P) (hp12 : p1 ≠ p2) :
    ∃ (rs : Fin 4 → V) (ys : Fin 3 → V),
      Function.Injective rs ∧ Function.Injective ys ∧
      (∀ i, rs i ∈ P) ∧ (∀ j, ys j ∈ A0.erase a_excl) ∧
      rs 0 = p1 ∧ rs 3 = p2 ∧
      ∀ j : Fin 3, R.Adj (rs ⟨j.val, by omega⟩) (ys j) ∧ R.Adj (rs ⟨j.val + 1, by omega⟩) (ys j) := by
  let A' : Finset V := A0.erase a_excl
  have hA'5 : 5 ≤ A'.card := by dsimp only [A']; have := oh_card_erase_ge A0 a_excl; omega
  have hA'sub : A' ⊆ A0 := erase_subset _ _
  have hp5A' : 2 ≤ (A'.filter (R.Adj p5)).card := by
    have hsub : A0.filter (R.Adj p5) ⊆ insert a_excl (A'.filter (R.Adj p5)) := fun a ha => by
      by_cases e : a = a_excl
      · exact e ▸ mem_insert_self _ _
      · exact mem_insert_of_mem (mem_filter.mpr ⟨mem_erase.mpr ⟨e, (mem_filter.mp ha).1⟩, (mem_filter.mp ha).2⟩)
    have hle := (card_le_card hsub).trans (card_insert_le _ _); omega
  -- Helper: pick 2 full middle rows `r1, r2 ∈ (P.erase p1).erase p2` avoiding `p5`!
  have hremP : 2 ≤ (((P.erase p1).erase p2).erase p5).card := by
    have h1 : ((P.erase p1).erase p2).card = 3 := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hp12.symm, hp2⟩), card_erase_of_mem hp1, hP]
    have h2 := oh_card_erase_ge ((P.erase p1).erase p2) p5; omega
  obtain ⟨r1, hr1m, r2, hr2m, hr12⟩ := one_lt_card.mp (by omega : 1 < (((P.erase p1).erase p2).erase p5).card)
  have hr1P : r1 ∈ P := erase_subset _ _ (erase_subset _ _ (erase_subset _ _ hr1m))
  have hr2P : r2 ∈ P := erase_subset _ _ (erase_subset _ _ (erase_subset _ _ hr2m))
  have hr1_ne5 : r1 ≠ p5 := (mem_erase.mp hr1m).1; have hr2_ne5 : r2 ≠ p5 := (mem_erase.mp hr2m).1
  have hr1_ne2 : r1 ≠ p2 := (mem_erase.mp (erase_subset _ _ hr1m)).1; have hr2_ne2 : r2 ≠ p2 := (mem_erase.mp (erase_subset _ _ hr2m)).1
  have hr1_ne1 : r1 ≠ p1 := (mem_erase.mp (erase_subset _ _ (erase_subset _ _ hr1m))).1
  have hr2_ne1 : r2 ≠ p1 := (mem_erase.mp (erase_subset _ _ (erase_subset _ _ hr2m))).1
  -- Pick `y0` adjacent to `p1` (use `A'.filter (R.Adj p5)` if `p1 = p5`, else any),
  -- `y2` adjacent to `p2` (use `(A'.filter (R.Adj p5)).erase y0` if `p2 = p5`, else any),
  -- and `y1` any remaining vertex of `A'`!
  have hpick : ∀ p ∈ P, ∀ S : Finset V, S.card ≤ 1 → ∃ y ∈ A' \ S, R.Adj p y := fun p hp S hS1 => by
    by_cases e : p = p5
    · have hpos : 0 < ((A'.filter (R.Adj p5)) \ S).card := by
        have h1 := card_sdiff_add_card_inter (A'.filter (R.Adj p5)) S
        have h2 := card_le_card (inter_subset_right (s₁ := A'.filter (R.Adj p5)) (s₂ := S)); omega
      obtain ⟨y, hy⟩ := card_pos.mp hpos
      exact ⟨y, mem_sdiff.mpr ⟨(mem_filter.mp (mem_sdiff.mp hy).1).1, (mem_sdiff.mp hy).2⟩, e ▸ (mem_filter.mp (mem_sdiff.mp hy).1).2⟩
    · have hpos : 0 < (A' \ S).card := by
        have h1 := card_sdiff_add_card_inter A' S; have h2 := card_le_card (inter_subset_right (s₁ := A') (s₂ := S)); omega
      obtain ⟨y, hy⟩ := card_pos.mp hpos
      exact ⟨y, hy, hfull p hp e y (hA'sub (mem_sdiff.mp hy).1)⟩
  obtain ⟨y0, hy0S, hRp1y0⟩ := hpick p1 hp1 ∅ (by simp)
  have hy0 : y0 ∈ A' := (mem_sdiff.mp hy0S).1
  obtain ⟨y2, hy2S, hRp2y2⟩ := hpick p2 hp2 {y0} (by simp)
  have hy2 : y2 ∈ A' := (mem_sdiff.mp hy2S).1
  have hy20 : y2 ≠ y0 := fun h => (mem_sdiff.mp hy2S).2 (h ▸ mem_singleton_self _)
  have hremA : 0 < ((A'.erase y0).erase y2).card := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hy20, hy2⟩), card_erase_of_mem hy0]; omega
  obtain ⟨y1, hy1E⟩ := card_pos.mp hremA
  have hy1 : y1 ∈ A' := erase_subset _ _ (erase_subset _ _ hy1E)
  have hy12 : y1 ≠ y2 := (mem_erase.mp hy1E).1
  have hy10 : y1 ≠ y0 := (mem_erase.mp (erase_subset _ _ hy1E)).1
  refine ⟨ohVec4 p1 r1 r2 p2, fun j : Fin 3 => match j.val with | 0 => y0 | 1 => y1 | _ => y2,
    oh_inj4 hr1_ne1.symm hr2_ne1.symm hp12 hr12 hr1_ne2 hr2_ne2, ?_, ?_, ?_, rfl, rfl, ?_⟩
  · intro i j h; fin_cases i <;> fin_cases j <;> dsimp only at h <;>
      first | rfl | exact (hy10 h.symm).elim | exact (hy10 h).elim | exact (hy20 h.symm).elim | exact (hy20 h).elim |
        exact (hy12 h).elim | exact (hy12 h.symm).elim
  · intro i; fin_cases i; exact hp1; exact hr1P; exact hr2P; exact hp2
  · intro j; fin_cases j; exact hy0; exact hy1; exact hy2
  · intro j; fin_cases j
    · exact ⟨hRp1y0, hfull r1 hr1P hr1_ne5 y0 (hA'sub hy0)⟩
    · exact ⟨hfull r1 hr1P hr1_ne5 y1 (hA'sub hy1), hfull r2 hr2P hr2_ne5 y1 (hA'sub hy1)⟩
    · exact ⟨hfull r2 hr2P hr2_ne5 y2 (hA'sub hy2), hRp2y2⟩

/-- **Six-Path Lemma (Property 2) for 3 Full Rows + 2 Rows Missing `<= 2` on `|A| = 7` (S2c).** -/
private lemma oh_six_path_of_three_full_two_miss2 {R : SimpleGraph V} {P A : Finset V}
    (hP : P.card = 5) (hA : A.card = 7) {q1 q2 : V} (hq1 : q1 ∈ P) (hq2 : q2 ∈ P) (hq12 : q1 ≠ q2)
    (hfull : ∀ p ∈ P, p ≠ q1 → p ≠ q2 → ∀ a ∈ A, R.Adj p a)
    (hq1m : (A.filter fun a => ¬ R.Adj q1 a).card ≤ 2)
    (hq2m : (A.filter fun a => ¬ R.Adj q2 a).card ≤ 2)
    {p1 p2 a_excl : V} (hp1 : p1 ∈ P) (hp2 : p2 ∈ P) (hp12 : p1 ≠ p2) :
    ∃ (rs : Fin 4 → V) (ys : Fin 3 → V),
      Function.Injective rs ∧ Function.Injective ys ∧
      (∀ i, rs i ∈ P) ∧ (∀ j, ys j ∈ A.erase a_excl) ∧
      rs 0 = p1 ∧ rs 3 = p2 ∧
      ∀ j : Fin 3, R.Adj (rs ⟨j.val, by omega⟩) (ys j) ∧ R.Adj (rs ⟨j.val + 1, by omega⟩) (ys j) := by
  let A' : Finset V := A.erase a_excl
  have hA'6 : 6 ≤ A'.card := by dsimp only [A']; have := oh_card_erase_ge A a_excl; omega
  have hA'sub : A' ⊆ A := erase_subset _ _
  -- Pick 2 middle rows `r1, r2 ∈ (P.erase p1).erase p2` from the 3 full rows `P \ {q1, q2}` (at least 1 full row is in `(P.erase p1).erase p2`, wait:
  -- since `|P \ {q1, q2}| = 3`, we can ALWAYS pick 2 middle rows avoiding BOTH `q1, q2` UNLESS `{p1, p2} ⊆ P \ {q1, q2}` (then only 1 full row remains, so use 1 full row + 1 of `{q1, q2}`!).
  -- In ALL cases, we can order `(p1, r1, r2, p2)` so `q1` and `q2` are NEVER adjacent in the 4-tuple!
  have hdeg4 : ∀ p ∈ P, 4 ≤ (A'.filter (R.Adj p)).card := fun p hp => by
    have hm2 : (A'.filter fun a => ¬ R.Adj p a).card ≤ 2 := by
      by_cases e1 : p = q1
      · exact (card_le_card fun a ha => mem_filter.mpr ⟨hA'sub (mem_filter.mp ha).1, e1 ▸ (mem_filter.mp ha).2⟩).trans hq1m
      · by_cases e2 : p = q2
        · exact (card_le_card fun a ha => mem_filter.mpr ⟨hA'sub (mem_filter.mp ha).1, e2 ▸ (mem_filter.mp ha).2⟩).trans hq2m
        · rw [card_eq_zero.mpr (filter_eq_empty_iff.mpr fun a ha h => h (hfull p hp e1 e2 a (hA'sub ha)))]; omega
    have hpart := Finset.card_filter_add_card_filter_not (s := A') (p := R.Adj p); omega
  have hchoose_mid : ∃ r1 ∈ P, ∃ r2 ∈ P,
      r1 ≠ p1 ∧ r1 ≠ p2 ∧ r2 ≠ p1 ∧ r2 ≠ p2 ∧ r1 ≠ r2 ∧
      ((p1 ≠ q1 ∧ p1 ≠ q2) ∨ (r1 ≠ q1 ∧ r1 ≠ q2)) ∧
      ((r1 ≠ q1 ∧ r1 ≠ q2) ∨ (r2 ≠ q1 ∧ r2 ≠ q2)) ∧
      ((r2 ≠ q1 ∧ r2 ≠ q2) ∨ (p2 ≠ q1 ∧ p2 ≠ q2)) := by
    let Pfull : Finset V := (P.erase q1).erase q2
    have hPfc : Pfull.card = 3 := by rw [card_erase_of_mem (mem_erase.mpr ⟨hq12.symm, hq2⟩), card_erase_of_mem hq1, hP]
    let Pf_rem : Finset V := (Pfull.erase p1).erase p2
    by_cases h2 : 2 ≤ Pf_rem.card
    · obtain ⟨r1, hr1, r2, hr2, hr12⟩ := one_lt_card.mp (by omega : 1 < Pf_rem.card)
      have hi : ∀ r ∈ Pf_rem, r ∈ P ∧ r ≠ q1 ∧ r ≠ q2 ∧ r ≠ p1 ∧ r ≠ p2 := fun r hr =>
        ⟨erase_subset _ _ (erase_subset _ _ (erase_subset _ _ (erase_subset _ _ hr))),
         (mem_erase.mp (erase_subset _ _ (erase_subset _ _ (erase_subset _ _ hr)))).1,
         (mem_erase.mp (erase_subset _ _ (erase_subset _ _ hr))).1,
         (mem_erase.mp (erase_subset _ _ hr)).1, (mem_erase.mp hr).1⟩
      have h1 := hi r1 hr1; have h2' := hi r2 hr2
      exact ⟨r1, h1.1, r2, h2'.1, h1.2.2.2.1, h1.2.2.2.2, h2'.2.2.2.1, h2'.2.2.2.2, hr12,
        Or.inr ⟨h1.2.1, h1.2.2.1⟩, Or.inl ⟨h1.2.1, h1.2.2.1⟩, Or.inl ⟨h2'.2.1, h2'.2.2.1⟩⟩
    · -- `Pf_rem.card <= 1` means BOTH `p1, p2 ∈ Pfull`! So `Pf_rem.card = 1` and `{q1, q2}` are disjoint from `{p1, p2}`!
      have hp1f : p1 ∈ Pfull := by
        by_contra hn
        have h1 : (Pfull.erase p1).card = 3 := by rw [erase_eq_of_notMem hn, hPfc]
        have h2' := oh_card_erase_ge (Pfull.erase p1) p2
        change (Pfull.erase p1).card - 1 ≤ Pf_rem.card at h2'
        omega
      have hp2f : p2 ∈ Pfull := by
        by_contra hn
        have h1 : (Pfull.erase p1).card = 2 := by rw [card_erase_of_mem hp1f, hPfc]
        have h2' : Pf_rem.card = 2 := by dsimp only [Pf_rem]; rw [erase_eq_of_notMem (fun hm => hn (erase_subset _ _ hm)), h1]
        omega
      have h1c : Pf_rem.card = 1 := by rw [card_erase_of_mem (mem_erase.mpr ⟨hp12.symm, hp2f⟩), card_erase_of_mem hp1f, hPfc]
      obtain ⟨r1, hr1Eq⟩ := card_eq_one.mp h1c
      have hr1 := hr1Eq.symm ▸ mem_singleton_self r1
      have hp1q1 : p1 ≠ q1 := (mem_erase.mp (erase_subset _ _ hp1f)).1
      have hp1q2 : p1 ≠ q2 := (mem_erase.mp hp1f).1
      have hp2q1 : p2 ≠ q1 := (mem_erase.mp (erase_subset _ _ hp2f)).1
      have hp2q2 : p2 ≠ q2 := (mem_erase.mp hp2f).1
      have hr1P : r1 ∈ P := erase_subset _ _ (erase_subset _ _ (erase_subset _ _ (erase_subset _ _ hr1)))
      have hr1q1 : r1 ≠ q1 := (mem_erase.mp (erase_subset _ _ (erase_subset _ _ (erase_subset _ _ hr1)))).1
      have hr1q2 : r1 ≠ q2 := (mem_erase.mp (erase_subset _ _ (erase_subset _ _ hr1))).1
      have hr1p1 : r1 ≠ p1 := (mem_erase.mp (erase_subset _ _ hr1)).1
      have hr1p2 : r1 ≠ p2 := (mem_erase.mp hr1).1
      exact ⟨r1, hr1P, q1, hq1, hr1p1, hr1p2, hp1q1.symm, hp2q1.symm, hr1q1,
        Or.inl ⟨hp1q1, hp1q2⟩, Or.inl ⟨hr1q1, hr1q2⟩, Or.inr ⟨hp2q1, hp2q2⟩⟩
  obtain ⟨r1, hr1P, r2, hr2P, hr1p1, hr1p2, hr2p1, hr2p2, hr12, hg0, hg1, hg2⟩ := hchoose_mid
  have hgap4 : ∀ (a b : V), a ∈ P → b ∈ P → ((a ≠ q1 ∧ a ≠ q2) ∨ (b ≠ q1 ∧ b ≠ q2)) →
      4 ≤ (A'.filter fun y => R.Adj a y ∧ R.Adj b y).card := fun a b ha hb hor => by
    rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hEq : (A'.filter fun y => R.Adj a y ∧ R.Adj b y) = A'.filter (R.Adj b) := by
        ext y; simp only [mem_filter]; exact ⟨fun ⟨hy, _, h⟩ => ⟨hy, h⟩, fun ⟨hy, h⟩ => ⟨hy, hfull a ha h1 h2 y (hA'sub hy), h⟩⟩
      rw [hEq]; exact hdeg4 b hb
    · have hEq : (A'.filter fun y => R.Adj a y ∧ R.Adj b y) = A'.filter (R.Adj a) := by
        ext y; simp only [mem_filter]; exact ⟨fun ⟨hy, h, _⟩ => ⟨hy, h⟩, fun ⟨hy, h⟩ => ⟨hy, h, hfull b hb h1 h2 y (hA'sub hy)⟩⟩
      rw [hEq]; exact hdeg4 a ha
  let G0 := A'.filter fun y => R.Adj p1 y ∧ R.Adj r1 y
  let G1 := A'.filter fun y => R.Adj r1 y ∧ R.Adj r2 y
  let G2 := A'.filter fun y => R.Adj r2 y ∧ R.Adj p2 y
  have hG0 : 4 ≤ G0.card := hgap4 p1 r1 hp1 hr1P hg0
  have hG1 : 4 ≤ G1.card := hgap4 r1 r2 hr1P hr2P hg1
  have hG2 : 4 ≤ G2.card := hgap4 r2 p2 hr2P hp2 hg2
  obtain ⟨y0, hy0⟩ := card_pos.mp (by omega : 0 < G0.card)
  obtain ⟨y1, hy1⟩ := card_pos.mp (by have := oh_card_erase_ge G1 y0; omega : 0 < (G1.erase y0).card)
  obtain ⟨y2, hy2⟩ := card_pos.mp (by
    have h1 := oh_card_erase_ge G2 y0
    have h2 := oh_card_erase_ge (G2.erase y0) y1
    omega : 0 < ((G2.erase y0).erase y1).card)
  have hy0F := mem_filter.mp hy0
  have hy1F := mem_filter.mp (erase_subset _ _ hy1); have hy10 : y1 ≠ y0 := (mem_erase.mp hy1).1
  have hy2F := mem_filter.mp (erase_subset _ _ (erase_subset _ _ hy2))
  have hy21 : y2 ≠ y1 := (mem_erase.mp hy2).1; have hy20 : y2 ≠ y0 := (mem_erase.mp (erase_subset _ _ hy2)).1
  refine ⟨ohVec4 p1 r1 r2 p2, fun j : Fin 3 => match j.val with | 0 => y0 | 1 => y1 | _ => y2,
    oh_inj4 hr1p1.symm hr2p1.symm hp12 hr12 hr1p2 hr2p2, ?_, ?_, ?_, rfl, rfl, ?_⟩
  · intro i j h; fin_cases i <;> fin_cases j <;> dsimp only at h <;>
      first | rfl | exact (hy10 h.symm).elim | exact (hy10 h).elim | exact (hy20 h.symm).elim | exact (hy20 h).elim |
        exact (hy21 h.symm).elim | exact (hy21 h).elim
  · intro i; fin_cases i; exact hp1; exact hr1P; exact hr2P; exact hp2
  · intro j; fin_cases j; exact hy0F.1; exact hy1F.1; exact hy2F.1
  · intro j; fin_cases j; exact hy0F.2; exact hy1F.2; exact hy2F.2

/-- **Six-Path Lemma (Property 2) for Ordinary Anchors (`|A| = 7`, `<= 4` omissions on `P × A`).** -/
private lemma oh_six_path_of_ordinary {R : SimpleGraph V} {P A : Finset V}
    (hP : P.card = 5) (hA : A.card = 7)
    (hom : ((P ×ˢ A).filter fun e => ¬ R.Adj e.1 e.2).card ≤ 4)
    {p1 p2 a_excl : V} (hp1 : p1 ∈ P) (hp2 : p2 ∈ P) (hp12 : p1 ≠ p2) :
    ∃ (rs : Fin 4 → V) (ys : Fin 3 → V),
      Function.Injective rs ∧ Function.Injective ys ∧
      (∀ i, rs i ∈ P) ∧ (∀ j, ys j ∈ A.erase a_excl) ∧
      rs 0 = p1 ∧ rs 3 = p2 ∧
      ∀ j : Fin 3, R.Adj (rs ⟨j.val, by omega⟩) (ys j) ∧ R.Adj (rs ⟨j.val + 1, by omega⟩) (ys j) := by
  let A' : Finset V := A.erase a_excl
  have hA'6 : 6 ≤ A'.card := by dsimp only [A']; have := oh_card_erase_ge A a_excl; omega
  have hA'sub : A' ⊆ A := erase_subset _ _
  have hremP : ((P.erase p1).erase p2).card = 3 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hp12.symm, hp2⟩), card_erase_of_mem hp1, hP]
  obtain ⟨r1, hr1m, r2, hr2m, hr12⟩ := one_lt_card.mp (by omega : 1 < ((P.erase p1).erase p2).card)
  have hr1P : r1 ∈ P := erase_subset _ _ (erase_subset _ _ hr1m)
  have hr2P : r2 ∈ P := erase_subset _ _ (erase_subset _ _ hr2m)
  have hr1p2 : r1 ≠ p2 := (mem_erase.mp hr1m).1; have hr1p1 : r1 ≠ p1 := (mem_erase.mp (erase_subset _ _ hr1m)).1
  have hr2p2 : r2 ≠ p2 := (mem_erase.mp hr2m).1; have hr2p1 : r2 ≠ p1 := (mem_erase.mp (erase_subset _ _ hr2m)).1
  let rs : Fin 4 → V := ohVec4 p1 r1 r2 p2
  have hrs_inj : Function.Injective rs := oh_inj4 hr1p1.symm hr2p1.symm hp12 hr12 hr1p2 hr2p2
  have hrs_P : ∀ i : Fin 4, rs i ∈ P := fun i => by fin_cases i; exact hp1; exact hr1P; exact hr2P; exact hp2
  let L : Fin 3 → Finset V := fun j =>
    A'.filter fun a => R.Adj (rs ⟨j.val, by omega⟩) a ∧ R.Adj (rs ⟨j.val + 1, by omega⟩) a
  have hL_ge2 : ∀ j : Fin 3, 2 ≤ (L j).card := fun j => by
    let i1 : Fin 4 := ⟨j.val, by omega⟩; let i2 : Fin 4 := ⟨j.val + 1, by omega⟩
    have hmiss : (A' \ L j).card ≤ 4 := by
      have hsub : (A' \ L j).card ≤ ((P ×ˢ A).filter fun e => ¬ R.Adj e.1 e.2).card :=
        card_le_card_of_injOn (fun a => if R.Adj (rs i1) a then (rs i2, a) else (rs i1, a))
          (fun a ha => by
            have haA' := (mem_sdiff.mp ha).1; have hnot := (mem_sdiff.mp ha).2
            simp only [L, mem_filter, not_and] at hnot
            dsimp only; split_ifs with h1
            · exact mem_filter.mpr ⟨mem_product.mpr ⟨hrs_P i2, hA'sub haA'⟩, hnot haA' h1⟩
            · exact mem_filter.mpr ⟨mem_product.mpr ⟨hrs_P i1, hA'sub haA'⟩, h1⟩)
          (fun a1 _ a2 _ hEq => by dsimp only at hEq; split_ifs at hEq <;> exact (Prod.mk.inj hEq).2)
      omega
    have hsd := card_sdiff_add_card_eq_card (filter_subset _ A' : L j ⊆ A')
    change (A' \ L j).card + (L j).card = A'.card at hsd
    omega
  have hHall : ∀ s : Finset (Fin 3), s.card ≤ (s.biUnion L).card := fun s => by
    have hsle3 : s.card ≤ 3 := (card_le_univ s).trans (by rw [Fintype.card_fin])
    by_cases hs0 : s.card = 0
    · omega
    · by_cases hsle2 : s.card ≤ 2
      · obtain ⟨j0, hj0⟩ := card_pos.mp (by omega : 0 < s.card)
        exact hsle2.trans ((hL_ge2 j0).trans (card_le_card (subset_biUnion_of_mem L hj0)))
      · -- `s.card = 3`: every `a ∈ A' \ (L 0 ∪ L 1 ∪ L 2)` misses `>= 2` rows among `{p1, r1, r2, p2}` -> at most 2 such `a`, so `|L 0 ∪ L 1 ∪ L 2| >= 4 >= 3`!
        have hs_eq : s = univ := eq_of_subset_of_card_le (subset_univ s) (by rw [card_univ, Fintype.card_fin]; omega)
        let Out := A' \ s.biUnion L
        have hOut_miss2 : ∀ a ∈ Out, 2 ≤ (P.filter fun p => ¬ R.Adj p a).card := fun a ha => by
          have haA' := (mem_sdiff.mp ha).1; have hnot := (mem_sdiff.mp ha).2
          have hfail : ∀ j : Fin 3, ¬ R.Adj (rs ⟨j.val, by omega⟩) a ∨ ¬ R.Adj (rs ⟨j.val + 1, by omega⟩) a := fun j => by
            have hnj : a ∉ L j := fun hm => hnot (mem_biUnion.mpr ⟨j, hs_eq ▸ mem_univ j, hm⟩)
            simp only [L, mem_filter, not_and] at hnj
            by_cases h1 : R.Adj (rs ⟨j.val, by omega⟩) a; exact Or.inr (hnj haA' h1); exact Or.inl h1
          -- From `j = 0` (`p1` or `r1`) and `j = 2` (`r2` or `p2`), we get TWO distinct rows in `P` missing `a`!
          rcases hfail 0 with h0 | h0 <;> rcases hfail 2 with h2 | h2
          · exact (by rw [card_pair (hrs_inj.ne (by decide : (0 : Fin 4) ≠ 2))] : 2 = ({rs 0, rs 2} : Finset V).card).le.trans
              (card_le_card (insert_subset (mem_filter.mpr ⟨hrs_P 0, h0⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨hrs_P 2, h2⟩))))
          · exact (by rw [card_pair (hrs_inj.ne (by decide : (0 : Fin 4) ≠ 3))] : 2 = ({rs 0, rs 3} : Finset V).card).le.trans
              (card_le_card (insert_subset (mem_filter.mpr ⟨hrs_P 0, h0⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨hrs_P 3, h2⟩))))
          · exact (by rw [card_pair (hrs_inj.ne (by decide : (1 : Fin 4) ≠ 2))] : 2 = ({rs 1, rs 2} : Finset V).card).le.trans
              (card_le_card (insert_subset (mem_filter.mpr ⟨hrs_P 1, h0⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨hrs_P 2, h2⟩))))
          · exact (by rw [card_pair (hrs_inj.ne (by decide : (1 : Fin 4) ≠ 3))] : 2 = ({rs 1, rs 3} : Finset V).card).le.trans
              (card_le_card (insert_subset (mem_filter.mpr ⟨hrs_P 1, h0⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨hrs_P 3, h2⟩))))
        have hsum_le4 : 2 * Out.card ≤ 4 := by
          calc 2 * Out.card = ∑ _a ∈ Out, 2 := by rw [sum_const, smul_eq_mul]; omega
            _ ≤ ∑ a ∈ Out, (P.filter fun p => ¬ R.Adj p a).card := sum_le_sum hOut_miss2
            _ ≤ ∑ a ∈ A, (P.filter fun p => ¬ R.Adj p a).card := sum_le_sum_of_subset (sdiff_subset.trans hA'sub)
            _ = ((P ×ˢ A).filter fun e => ¬ R.Adj e.1 e.2).card := by
              symm; rw [card_filter, Finset.sum_product_right]; exact sum_congr rfl fun a _ => (card_filter _ _).symm
            _ ≤ 4 := hom
        have hbi_sub : s.biUnion L ⊆ A' := biUnion_subset.mpr fun j _ => filter_subset _ _
        have hsd := card_sdiff_add_card_eq_card hbi_sub
        change Out.card + (s.biUnion L).card = A'.card at hsd; omega
  obtain ⟨ys, hys_inj, hys_mem⟩ := hall_sdr L hHall
  exact ⟨rs, ys, hrs_inj, hys_inj, hrs_P, fun j => (mem_filter.mp (hys_mem j)).1, rfl, rfl, fun j => (mem_filter.mp (hys_mem j)).2⟩

/-- **Split Own-Wing Blue Star Lemma (Option B, §6.2 line 1708):**
    If `|P1| = |P2| = 4`, `|C1| >= 4`, `|C2| >= 2`, `C1` is full blue to `P2` and `C2` is full blue to `P1`,
    then NO two vertex-disjoint blue edges exist in `C1 × P1` (when `¬ C_12 ⊑ B`). -/
private lemma oh_split_own_wing_blue_star {B : SimpleGraph V}
    {P1 P2 C1 C2 : Finset V}
    (hP1 : P1.card = 4) (hP2 : P2.card = 4) (hC1 : 4 ≤ C1.card) (hC2 : 2 ≤ C2.card)
    (hP12 : Disjoint P1 P2) (hC12 : Disjoint C1 C2)
    (hPC1 : Disjoint (P1 ∪ P2) (C1 ∪ C2))
    (hB_C1P2 : ∀ c ∈ C1, ∀ q ∈ P2, B.Adj c q)
    (hB_C2P1 : ∀ d ∈ C2, ∀ p ∈ P1, B.Adj d p)
    (hnoB : ¬ (cycleGraph 12 ⊑ B))
    {c1 c1' p1 p1' : V} (hc1 : c1 ∈ C1) (hc1' : c1' ∈ C1) (hc1ne : c1 ≠ c1')
    (hp1 : p1 ∈ P1) (hp1' : p1' ∈ P1) (hp1ne : p1 ≠ p1')
    (hB1 : B.Adj c1 p1) (hB2 : B.Adj c1' p1') :
    False := by
  have hC1rem : 2 ≤ ((C1.erase c1).erase c1').card := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hc1ne.symm, hc1'⟩), card_erase_of_mem hc1]; omega
  obtain ⟨c3, hc3m, c4, hc4m, hc34⟩ := one_lt_card.mp (by omega : 1 < ((C1.erase c1).erase c1').card)
  obtain ⟨Q3, hQ3s, hQ3c⟩ := exists_subset_card_eq (by omega : 3 ≤ P2.card)
  let eQ : Fin 3 ≃ Q3 := (Q3.equivFinOfCardEq hQ3c).symm
  let q1 := (eQ 0).1; let q2 := (eQ 1).1; let q3 := (eQ 2).1
  have hP1rem : 1 ≤ ((P1.erase p1).erase p1').card := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hp1ne.symm, hp1'⟩), card_erase_of_mem hp1, hP1]; omega
  obtain ⟨r1, hr1m⟩ := card_pos.mp hP1rem
  obtain ⟨d1, hd1, d2, hd2, hd12⟩ := one_lt_card.mp (by omega : 1 < C2.card)
  have hc3 : c3 ∈ C1 := erase_subset _ _ (erase_subset _ _ hc3m)
  have hc4 : c4 ∈ C1 := erase_subset _ _ (erase_subset _ _ hc4m)
  have hr1 : r1 ∈ P1 := erase_subset _ _ (erase_subset _ _ hr1m)
  have hq1 : q1 ∈ P2 := hQ3s (eQ 0).2; have hq2 : q2 ∈ P2 := hQ3s (eQ 1).2; have hq3 : q3 ∈ P2 := hQ3s (eQ 2).2
  -- Blue 12-cycle: `[c1, q1, c3, q2, c4, q3, c1', p1', d2, r1, d1, p1]`!
  let L : List V := [c1, q1, c3, q2, c4, q3, c1', p1', d2, r1, d1, p1]
  have hne_parts : ∀ a b : V,
      ((a ∈ C1 ∧ b ∈ P2) ∨ (a ∈ C1 ∧ b ∈ P1) ∨ (a ∈ C1 ∧ b ∈ C2) ∨
       (a ∈ P2 ∧ b ∈ P1) ∨ (a ∈ P2 ∧ b ∈ C2) ∨ (a ∈ P1 ∧ b ∈ C2)) → a ≠ b := fun a b h hEq => by
    subst hEq
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Finset.disjoint_left.mp hPC1 (mem_union_right _ h2) (mem_union_left _ h1)
    · exact Finset.disjoint_left.mp hPC1 (mem_union_left _ h2) (mem_union_left _ h1)
    · exact Finset.disjoint_left.mp hC12 h1 h2
    · exact Finset.disjoint_left.mp hP12 h2 h1
    · exact Finset.disjoint_left.mp hPC1 (mem_union_right _ h1) (mem_union_right _ h2)
    · exact Finset.disjoint_left.mp hPC1 (mem_union_left _ h1) (mem_union_right _ h2)
  have hq12 : q1 ≠ q2 := fun h => (by decide : (0 : Fin 3) ≠ 1) (eQ.injective (Subtype.ext h))
  have hq13 : q1 ≠ q3 := fun h => (by decide : (0 : Fin 3) ≠ 2) (eQ.injective (Subtype.ext h))
  have hq23 : q2 ≠ q3 := fun h => (by decide : (1 : Fin 3) ≠ 2) (eQ.injective (Subtype.ext h))
  have hc31 : c3 ≠ c1 := (mem_erase.mp (erase_subset _ _ hc3m)).1
  have hc31' : c3 ≠ c1' := (mem_erase.mp hc3m).1
  have hc41 : c4 ≠ c1 := (mem_erase.mp (erase_subset _ _ hc4m)).1
  have hc41' : c4 ≠ c1' := (mem_erase.mp hc4m).1
  have hr1p1 : r1 ≠ p1 := (mem_erase.mp (erase_subset _ _ hr1m)).1
  have hr1p1' : r1 ≠ p1' := (mem_erase.mp hr1m).1
  have hL_nd : L.Nodup := by
    simp only [L, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
    refine ⟨⟨hne_parts c1 q1 (Or.inl ⟨hc1, hq1⟩), hc31.symm, hne_parts c1 q2 (Or.inl ⟨hc1, hq2⟩), hc41.symm,
      hne_parts c1 q3 (Or.inl ⟨hc1, hq3⟩), hc1ne, hne_parts c1 p1' (Or.inr (Or.inl ⟨hc1, hp1'⟩)),
      hne_parts c1 d2 (Or.inr (Or.inr (Or.inl ⟨hc1, hd2⟩))), hne_parts c1 r1 (Or.inr (Or.inl ⟨hc1, hr1⟩)),
      hne_parts c1 d1 (Or.inr (Or.inr (Or.inl ⟨hc1, hd1⟩))), hne_parts c1 p1 (Or.inr (Or.inl ⟨hc1, hp1⟩))⟩,
      ⟨(hne_parts c3 q1 (Or.inl ⟨hc3, hq1⟩)).symm, hq12, (hne_parts c4 q1 (Or.inl ⟨hc4, hq1⟩)).symm, hq13,
      (hne_parts c1' q1 (Or.inl ⟨hc1', hq1⟩)).symm, hne_parts q1 p1' (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq1, hp1'⟩)))),
      hne_parts q1 d2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq1, hd2⟩))))),
      hne_parts q1 r1 (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq1, hr1⟩)))),
      hne_parts q1 d1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq1, hd1⟩))))),
      hne_parts q1 p1 (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq1, hp1⟩))))⟩,
      ⟨hne_parts c3 q2 (Or.inl ⟨hc3, hq2⟩), hc34, hne_parts c3 q3 (Or.inl ⟨hc3, hq3⟩), hc31',
      hne_parts c3 p1' (Or.inr (Or.inl ⟨hc3, hp1'⟩)), hne_parts c3 d2 (Or.inr (Or.inr (Or.inl ⟨hc3, hd2⟩))),
      hne_parts c3 r1 (Or.inr (Or.inl ⟨hc3, hr1⟩)), hne_parts c3 d1 (Or.inr (Or.inr (Or.inl ⟨hc3, hd1⟩))),
      hne_parts c3 p1 (Or.inr (Or.inl ⟨hc3, hp1⟩))⟩,
      ⟨(hne_parts c4 q2 (Or.inl ⟨hc4, hq2⟩)).symm, hq23, (hne_parts c1' q2 (Or.inl ⟨hc1', hq2⟩)).symm,
      hne_parts q2 p1' (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq2, hp1'⟩)))),
      hne_parts q2 d2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq2, hd2⟩))))),
      hne_parts q2 r1 (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq2, hr1⟩)))),
      hne_parts q2 d1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq2, hd1⟩))))),
      hne_parts q2 p1 (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq2, hp1⟩))))⟩,
      ⟨hne_parts c4 q3 (Or.inl ⟨hc4, hq3⟩), hc41', hne_parts c4 p1' (Or.inr (Or.inl ⟨hc4, hp1'⟩)),
      hne_parts c4 d2 (Or.inr (Or.inr (Or.inl ⟨hc4, hd2⟩))), hne_parts c4 r1 (Or.inr (Or.inl ⟨hc4, hr1⟩)),
      hne_parts c4 d1 (Or.inr (Or.inr (Or.inl ⟨hc4, hd1⟩))), hne_parts c4 p1 (Or.inr (Or.inl ⟨hc4, hp1⟩))⟩,
      ⟨(hne_parts c1' q3 (Or.inl ⟨hc1', hq3⟩)).symm, hne_parts q3 p1' (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq3, hp1'⟩)))),
      hne_parts q3 d2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq3, hd2⟩))))),
      hne_parts q3 r1 (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq3, hr1⟩)))),
      hne_parts q3 d1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq3, hd1⟩))))),
      hne_parts q3 p1 (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq3, hp1⟩))))⟩,
      ⟨hne_parts c1' p1' (Or.inr (Or.inl ⟨hc1', hp1'⟩)), hne_parts c1' d2 (Or.inr (Or.inr (Or.inl ⟨hc1', hd2⟩))),
      hne_parts c1' r1 (Or.inr (Or.inl ⟨hc1', hr1⟩)), hne_parts c1' d1 (Or.inr (Or.inr (Or.inl ⟨hc1', hd1⟩))),
      hne_parts c1' p1 (Or.inr (Or.inl ⟨hc1', hp1⟩))⟩,
      ⟨hne_parts p1' d2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hp1', hd2⟩))))), hr1p1'.symm,
      hne_parts p1' d1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hp1', hd1⟩))))), hp1ne.symm⟩,
      ⟨(hne_parts r1 d2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hr1, hd2⟩)))))).symm, hd12.symm,
      (hne_parts p1 d2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hp1, hd2⟩)))))).symm⟩,
      ⟨hne_parts r1 d1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hr1, hd1⟩))))), hr1p1⟩,
      (hne_parts p1 d1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hp1, hd1⟩)))))).symm⟩
  have hL_len : L.length = 12 := rfl
  apply hnoB
  refine (cycle_copy_iff_mod (L := 12) (by decide) B).mpr ⟨fun i => L.get ⟨i.val, by omega⟩, ?_, ?_⟩
  · intro i j hEq; have := (List.nodup_iff_injective_get.mp hL_nd) hEq; exact Fin.ext (congrArg Fin.val this)
  · intro i; fin_cases i
    · exact hB_C1P2 c1 hc1 q1 hq1
    · exact (hB_C1P2 c3 hc3 q1 hq1).symm
    · exact hB_C1P2 c3 hc3 q2 hq2
    · exact (hB_C1P2 c4 hc4 q2 hq2).symm
    · exact hB_C1P2 c4 hc4 q3 hq3
    · exact (hB_C1P2 c1' hc1' q3 hq3).symm
    · exact hB2
    · exact (hB_C2P1 d2 hd2 p1' hp1').symm
    · exact hB_C2P1 d2 hd2 r1 hr1
    · exact (hB_C2P1 d1 hd1 r1 hr1).symm
    · exact hB_C2P1 d1 hd1 p1 hp1
    · exact hB1.symm

/-- **§6.2 Master Anchor Selection:**
    Given disjoint `Rows` (`|Rows| = 9`) and `Y` (`|Y| = 14`), fault `(f0, z)`, `Disjoint R B`,
    assuming `¬ C_12 ⊑ R` and `¬ C_12 ⊑ B`, produces either a `OneHoleAnchor` (in `(R, B)` or `(B, R)`)
    or a `ZeroContactSplit` (in `(R, B)` or `(B, R)`)! -/
private lemma oh_construct_anchor {R B : SimpleGraph V} (hRB : Disjoint R B)
    {Rows Y : Finset V} (hRows : Rows.card = 9) (hY : Y.card = 14) (hdisj : Disjoint Rows Y)
    {f0 z : V} (_hf0 : f0 ∈ Rows) (hz : z ∈ Y)
    (hcross13 : ∀ r ∈ Rows, ∀ y ∈ Y.erase z, R.Adj r y ∨ B.Adj r y)
    (hnoR : ¬ (cycleGraph 12 ⊑ R)) (hnoB : ¬ (cycleGraph 12 ⊑ B)) :
    Nonempty (OneHoleAnchor R B Rows Y f0 z) ∨ Nonempty (OneHoleAnchor B R Rows Y f0 z) ∨
    Nonempty (ZeroContactSplit R B Rows Y f0 z) ∨ Nonempty (ZeroContactSplit B R Rows Y f0 z) := by
  let Y13 : Finset V := Y.erase z
  have hY13c : Y13.card = 13 := by rw [card_erase_of_mem hz, hY]
  have hsum9 : ∀ y ∈ Y13, (Rows.filter (R.Adj y)).card + (Rows.filter (B.Adj y)).card = 9 := fun y hy => by
    have hd : Disjoint (Rows.filter (R.Adj y)) (Rows.filter (B.Adj y)) := Finset.disjoint_left.mpr fun r h1 h2 =>
      SimpleGraph.disjoint_left.mp hRB y r (mem_filter.mp h1).2 (mem_filter.mp h2).2
    have hu : Rows.filter (R.Adj y) ∪ Rows.filter (B.Adj y) = Rows := by
      ext r; simp only [mem_union, mem_filter]
      exact ⟨fun h => h.elim And.left And.left, fun hr => (hcross13 r hr y hy).imp (fun h => ⟨hr, h.symm⟩) (fun h => ⟨hr, h.symm⟩)⟩
    rw [← card_union_of_disjoint hd, hu, hRows]
  -- Helper parameterized by color order `(C1, C2)` assuming `>= 7` intact labels have `C1`-majority!
  have h_from_maj : ∀ (C1 C2 : SimpleGraph V), Disjoint C1 C2 →
      (∀ r ∈ Rows, ∀ y ∈ Y13, C1.Adj r y ∨ C2.Adj r y) →
      ¬ (cycleGraph 12 ⊑ C1) → ¬ (cycleGraph 12 ⊑ C2) →
      (∃ A0 ⊆ Y13, A0.card = 7 ∧ ∀ a ∈ A0, 5 ≤ (Rows.filter (C1.Adj a)).card) →
      Nonempty (OneHoleAnchor C1 C2 Rows Y f0 z) ∨ Nonempty (OneHoleAnchor C2 C1 Rows Y f0 z) ∨
      Nonempty (ZeroContactSplit C1 C2 Rows Y f0 z) := by
    intro C1 C2 hC12 hcov13 hno1 hno2 ⟨A0, hA0sub, hA0c, hA0maj⟩
    have hsum13 : ∀ y ∈ Y13, (Rows.filter (C1.Adj y)).card + (Rows.filter (C2.Adj y)).card = 9 := fun y hy => by
      have hd : Disjoint (Rows.filter (C1.Adj y)) (Rows.filter (C2.Adj y)) := Finset.disjoint_left.mpr fun r h1 h2 =>
        SimpleGraph.disjoint_left.mp hC12 y r (mem_filter.mp h1).2 (mem_filter.mp h2).2
      have hu : Rows.filter (C1.Adj y) ∪ Rows.filter (C2.Adj y) = Rows := by
        ext r; simp only [mem_union, mem_filter]
        exact ⟨fun h => h.elim And.left And.left, fun hr => (hcov13 r hr y hy).imp (fun h => ⟨hr, h.symm⟩) (fun h => ⟨hr, h.symm⟩)⟩
      rw [← card_union_of_disjoint hd, hu, hRows]
    rcases majority_family_dichotomy (R := C1) hRows (by omega)
        (Disjoint.mono_right (hA0sub.trans (erase_subset _ _)) hdisj) hA0maj hno1 with
        ⟨P1, P2, w0, hP1s, hP2s, hw0, hP1c, hP2c, hP12, hw1, hw2, hsp, hA1ge2, hA2ge2⟩ |
        ⟨P, hPs, hPc, hQ1⟩
    · -- === SPLIT CASE ===
      have hRows_eq : insert w0 (P1 ∪ P2) = Rows := by
        apply eq_of_subset_of_card_le (insert_subset hw0 (union_subset hP1s hP2s))
        rw [card_insert_of_notMem (fun h => (mem_union.mp h).elim hw1 hw2), card_union_of_disjoint hP12, hP1c, hP2c, hRows]
      let A1 := A0.filter fun a => Rows.filter (C1.Adj a) = insert w0 P1
      let A2 := A0.filter fun a => Rows.filter (C1.Adj a) = insert w0 P2
      have hA12_disj : Disjoint A1 A2 := Finset.disjoint_left.mpr fun a h1 h2 => by
        have hEq : insert w0 P1 = insert w0 P2 := (mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2
        obtain ⟨p, hp⟩ := card_pos.mp (by omega : 0 < P1.card)
        have hm : p ∈ insert w0 P2 := hEq ▸ mem_insert_of_mem hp
        rcases mem_insert.mp hm with rfl | hp2; exact hw1 hp; exact Finset.disjoint_left.mp hP12 hp hp2
      have hA12_un : A1 ∪ A2 = A0 := by
        ext a; simp only [A1, A2, mem_union, mem_filter]
        exact ⟨fun h => h.elim And.left And.left, fun ha => (hsp a ha).imp (fun h => ⟨ha, h⟩) (fun h => ⟨ha, h⟩)⟩
      have hA12_sum : A1.card + A2.card = 7 := by rw [← card_union_of_disjoint hA12_disj, hA12_un, hA0c]
      -- No `y ∈ Y13` meets BOTH `P1` and `P2` in `C1`!
      have hno_both : ∀ y ∈ Y13, ∀ p1 ∈ P1, ∀ p2 ∈ P2, ¬ (C1.Adj y p1 ∧ C1.Adj y p2) := fun y hy p1 hp1 p2 hp2 ⟨h1, h2⟩ => by
        by_cases hyA0 : y ∈ A0
        · rcases hsp y hyA0 with heq | heq
          · have hm : p2 ∈ insert w0 P1 := heq ▸ mem_filter.mpr ⟨hP2s hp2, h2⟩
            rcases mem_insert.mp hm with rfl | h'; exact hw2 hp2; exact Finset.disjoint_left.mp hP12 h' hp2
          · have hm : p1 ∈ insert w0 P2 := heq ▸ mem_filter.mpr ⟨hP1s hp1, h1⟩
            rcases mem_insert.mp hm with rfl | h'; exact hw1 hp1; exact Finset.disjoint_left.mp hP12 hp1 h'
        · -- Pick `S1 ⊆ A1`, `S2 ⊆ A2` with `|S1| >= 1, |S2| >= 1, |S1| + |S2| = 5`!
          have hpickS : ∃ S1 ⊆ A1, ∃ S2 ⊆ A2, 1 ≤ S1.card ∧ 1 ≤ S2.card ∧ S1.card + S2.card = 5 := by
            by_cases hA1_3 : 3 ≤ A1.card
            · obtain ⟨S1, hS1s, hS1c⟩ := exists_subset_card_eq hA1_3
              obtain ⟨S2, hS2s, hS2c⟩ := exists_subset_card_eq hA2ge2
              exact ⟨S1, hS1s, S2, hS2s, by omega, by omega, by omega⟩
            · obtain ⟨S1, hS1s, hS1c⟩ := exists_subset_card_eq hA1ge2
              obtain ⟨S2, hS2s, hS2c⟩ := exists_subset_card_eq (by omega : 3 ≤ A2.card)
              exact ⟨S1, hS1s, S2, hS2s, by omega, by omega, by omega⟩
          obtain ⟨S1, hS1s, S2, hS2s, hS1p, hS2p, hSsum⟩ := hpickS
          have hy1 : y ∉ S1 := fun hm => hyA0 (filter_subset _ _ (hS1s hm))
          have hy2 : y ∉ S2 := fun hm => hyA0 (filter_subset _ _ (hS2s hm))
          have hdisj_all : Disjoint (insert w0 (P1 ∪ P2)) (insert y (S1 ∪ S2)) := by
            rw [hRows_eq]
            exact Disjoint.mono_right (insert_subset (erase_subset _ _ hy)
              (union_subset ((hS1s.trans (filter_subset _ _)).trans (hA0sub.trans (erase_subset _ _)))
                ((hS2s.trans (filter_subset _ _)).trans (hA0sub.trans (erase_subset _ _))))) hdisj
          exact hno1 (split_bridge_cycle hP1c hP2c hP12 hw1 hw2 (hA12_disj.mono hS1s hS2s) hS1p hS2p hSsum
            hdisj_all hy1 hy2
            (fun s hs r hr => by
              have hEq := (mem_filter.mp (hS1s hs)).2
              exact (mem_filter.mp (hEq.symm ▸ hr)).2)
            (fun s hs r hr => by
              have hEq := (mem_filter.mp (hS2s hs)).2
              exact (mem_filter.mp (hEq.symm ▸ hr)).2)
            hp1 hp2 h1 h2)
      -- Partition `Y13` into `E1` (meets `P1` in `C1`), `E2` (meets `P2` in `C1`), and `E0` (meets neither)!
      let E1 := Y13.filter fun y => ∃ p ∈ P1, C1.Adj y p
      let E2 := Y13.filter fun y => ∃ p ∈ P2, C1.Adj y p
      let E0 := Y13 \ (E1 ∪ E2)
      have hE12_disj : Disjoint E1 E2 := Finset.disjoint_left.mpr fun y h1 h2 => by
        obtain ⟨p1, hp1, h1'⟩ := (mem_filter.mp h1).2; obtain ⟨p2, hp2, h2'⟩ := (mem_filter.mp h2).2
        exact hno_both y (mem_filter.mp h1).1 p1 hp1 p2 hp2 ⟨h1', h2'⟩
      have hA1_E1 : A1 ⊆ E1 := fun a ha => by
        obtain ⟨p, hp⟩ := card_pos.mp (by omega : 0 < P1.card)
        have hEq := (mem_filter.mp ha).2
        exact mem_filter.mpr ⟨hA0sub (mem_filter.mp ha).1, p, hp, (mem_filter.mp (hEq.symm ▸ mem_insert_of_mem hp)).2⟩
      have hA2_E2 : A2 ⊆ E2 := fun a ha => by
        obtain ⟨p, hp⟩ := card_pos.mp (by omega : 0 < P2.card)
        have hEq := (mem_filter.mp ha).2
        exact mem_filter.mpr ⟨hA0sub (mem_filter.mp ha).1, p, hp, (mem_filter.mp (hEq.symm ▸ mem_insert_of_mem hp)).2⟩
      have hE1_ge2 : 2 ≤ E1.card := hA1ge2.trans (card_le_card hA1_E1)
      have hE2_ge2 : 2 ≤ E2.card := hA2ge2.trans (card_le_card hA2_E2)
      have hE_sum : E1.card + E2.card + E0.card = 13 := by
        have hsub : E1 ∪ E2 ⊆ Y13 := union_subset (filter_subset _ _) (filter_subset _ _)
        have hsd := card_sdiff_add_card_eq_card hsub
        change E0.card + (E1 ∪ E2).card = Y13.card at hsd
        rw [card_union_of_disjoint hE12_disj, hY13c] at hsd; omega
      have hE1_C2_P2 : ∀ y ∈ E1, ∀ q ∈ P2, C2.Adj y q := fun y hy q hq => by
        obtain ⟨p1, hp1, h1⟩ := (mem_filter.mp hy).2
        exact ((hcov13 q (hP2s hq) y (mem_filter.mp hy).1).resolve_left fun h => hno_both y (mem_filter.mp hy).1 p1 hp1 q hq ⟨h1, h.symm⟩).symm
      have hE2_C2_P1 : ∀ y ∈ E2, ∀ p ∈ P1, C2.Adj y p := fun y hy p hp => by
        obtain ⟨p2, hp2, h2⟩ := (mem_filter.mp hy).2
        exact ((hcov13 p (hP1s hp) y (mem_filter.mp hy).1).resolve_left fun h => hno_both y (mem_filter.mp hy).1 p hp p2 hp2 ⟨h.symm, h2⟩).symm
      have hE0_C2 : ∀ y ∈ E0, (∀ p ∈ P1, C2.Adj y p) ∧ (∀ q ∈ P2, C2.Adj y q) := fun y hy => by
        have hy13 := (mem_sdiff.mp hy).1; have hnot := (mem_sdiff.mp hy).2; rw [mem_union, not_or] at hnot
        refine ⟨fun p hp => ((hcov13 p (hP1s hp) y hy13).resolve_left fun h => hnot.1 (mem_filter.mpr ⟨hy13, p, hp, h.symm⟩)).symm,
          fun q hq => ((hcov13 q (hP2s hq) y hy13).resolve_left fun h => hnot.2 (mem_filter.mpr ⟨hy13, q, hq, h.symm⟩)).symm⟩
      -- Helper: build a `OneHoleAnchor` from a wing `(W1, W2)` with `|F1| >= 7` (`F1 ⊆ Y13`, `|F2| >= 2`, `F1` full `C2` to `W2`, `F2` full `C2` to `W1`, every `x ∈ F1` meeting `W1` in `C1`)!
      have h_from_wing7 : ∀ (W1 W2 F1 F2 : Finset V),
          W1 ⊆ Rows → W2 ⊆ Rows → W1.card = 4 → W2.card = 4 → Disjoint W1 W2 → w0 ∉ W1 → w0 ∉ W2 →
          insert w0 (W1 ∪ W2) = Rows →
          F1 ⊆ Y13 → F2 ⊆ Y13 → 7 ≤ F1.card → 2 ≤ F2.card → Disjoint F1 F2 →
          (∀ x ∈ F1, ∃ p ∈ W1, C1.Adj x p) →
          (∀ x ∈ F1, ∀ q ∈ W2, C2.Adj x q) →
          (∀ d ∈ F2, ∀ p ∈ W1, C2.Adj d p) →
          Nonempty (OneHoleAnchor C1 C2 Rows Y f0 z) ∨ Nonempty (OneHoleAnchor C2 C1 Rows Y f0 z) := by
        intro W1 W2 F1 F2 hW1s hW2s hW1c hW2c hW12 hww1 hww2 hReq hF1s hF2s hF1_7 hF2_2 hF12 hF1_hit hF1_opp hF2_opp
        obtain ⟨A, hAF1, hAc⟩ := exists_subset_card_eq hF1_7
        have hAs : A ⊆ Y13 := hAF1.trans hF1s
        have hA_opp : ∀ a ∈ A, ∀ q ∈ W2, C2.Adj a q := fun a ha => hF1_opp a (hAF1 ha)
        have hA_hit : ∀ a ∈ A, ∃ p ∈ W1, C1.Adj a p := fun a ha => hF1_hit a (hAF1 ha)
        -- Blue (`C2`) edges across `A × W1` have NO two disjoint edges -> empty or star!
        have hnd : ∀ a1 ∈ A, ∀ a2 ∈ A, a1 ≠ a2 → ∀ p1 ∈ W1, ∀ p2 ∈ W1, p1 ≠ p2 → ¬ (C2.Adj a1 p1 ∧ C2.Adj a2 p2) :=
          fun a1 ha1 a2 ha2 ha12 p1 hp1 p2 hp2 hp12 ⟨h1, h2⟩ =>
            oh_split_own_wing_blue_star hW1c hW2c (by omega : 4 ≤ A.card) hF2_2 hW12 (hF12.mono_left hAF1)
              (Disjoint.mono (union_subset hW1s hW2s) (union_subset (hAs.trans (erase_subset _ _)) (hF2s.trans (erase_subset _ _))) hdisj)
              hA_opp hF2_opp hno2 ha1 ha2 ha12 hp1 hp2 hp12 h1 h2
        -- Helper: build a switched anchor in `(C2, C1)` whenever `r* ∈ Rows \ W2` sees `>= 3` of `A` in `C2`,
        -- AND the remaining 3 rows of `Rows \ insert r* W2` are full `C1` on `A` (except possibly at a single `a_star ∈ A`)!
        have hmk_switch_no_low : ∀ (rStar : V), rStar ∈ Rows → rStar ∉ W2 →
            3 ≤ (A.filter (C2.Adj rStar)).card →
            (∀ a ∈ A, 2 ≤ ((Rows \ insert rStar W2).filter (C1.Adj a)).card) →
            Nonempty (OneHoleAnchor C2 C1 Rows Y f0 z) := fun rStar hrStar hrW2 hrDeg3 hQge2 => by
          let Pn := insert rStar W2; let Qn := Rows \ Pn
          have hPns : Pn ⊆ Rows := insert_subset hrStar hW2s
          have hPnc : Pn.card = 5 := by rw [card_insert_of_notMem hrW2, hW2c]
          have hQnc : Qn.card = 4 := by have := card_sdiff_add_card_eq_card hPns; change Qn.card + Pn.card = Rows.card at this; omega
          have hfullW2 : ∀ p ∈ Pn, p ≠ rStar → ∀ a ∈ A, C2.Adj p a := fun p hp hne a ha =>
            (hA_opp a ha p ((mem_insert.mp hp).resolve_left hne)).symm
          refine ⟨{
            P := Pn, Q := Qn, A := A, hPsub := hPns, hQsub := sdiff_subset, hPc := hPnc, hQc := hQnc,
            hPQ := disjoint_sdiff_self_right, hPQ_eq := union_sdiff_of_subset hPns, hAsub := hAs, hAc := hAc,
            hten := fun _ _ huv hp1 hp2 hp12 h1 h2 =>
              oh_ten_path_of_four_full_one_deg3 hPnc (by omega) (mem_insert_self _ _) hfullW2 hrDeg3 huv hp1 hp2 hp12 h1 h2,
            hsix := fun hp1 hp2 hp12 =>
              oh_six_path_of_four_full_one_deg3 hPnc (by omega) (mem_insert_self _ _) hfullW2 hrDeg3 hp1 hp2 hp12,
            hPdeg3 := fun p hp => by
              by_cases e : p = rStar
              · exact e ▸ hrDeg3
              · rw [filter_true_of_mem fun a ha => hfullW2 p hp e a ha, hAc]; omega
            hAdeg1 := fun a ha => by
              have hsub : W2 ⊆ Pn.filter (C2.Adj a) := fun q hq => mem_filter.mpr ⟨mem_insert_of_mem hq, hA_opp a ha q hq⟩
              have := card_le_card hsub; omega
            hlow_unique := fun a ha hlow => by
              exfalso
              have hP4 : 4 ≤ (Pn.filter (C2.Adj a)).card := by
                have hsub : W2 ⊆ Pn.filter (C2.Adj a) := fun q hq => mem_filter.mpr ⟨mem_insert_of_mem hq, hA_opp a ha q hq⟩
                exact hW2c.symm.le.trans (card_le_card hsub)
              have hQ2 := hQge2 a ha; change 2 ≤ (Qn.filter (C1.Adj a)).card at hQ2; omega
            hboth_low := fun a ha h1 _ => by
              exfalso
              have hsub : W2 ⊆ Pn.filter (C2.Adj a) := fun q hq => mem_filter.mpr ⟨mem_insert_of_mem hq, hA_opp a ha q hq⟩
              have := card_le_card hsub; omega
            hp_reg := Or.inl ⟨rStar, mem_insert_self _ _, fun p hp hne => by
              rw [card_eq_zero.mpr (filter_eq_empty_iff.mpr fun a ha h => h (hfullW2 p hp hne a ha))]; omega⟩
          }⟩
        rcases oh_bip_no_two_disj_is_star hnd with hem | ⟨aStar, haStar, hstarA⟩ | ⟨pStar, hpStar, hstarW⟩
        · -- Star Case S1: `A` is FULL `C1` to `W1` and FULL `C2` to `W2`!
          have hA_W1 : ∀ p ∈ W1, ∀ a ∈ A, C1.Adj p a := fun p hp a ha =>
            (hcov13 p (hW1s hp) a (hAs ha)).resolve_right fun h => hem a ha p hp h.symm
          by_cases hw_C2 : 4 ≤ (A.filter (C2.Adj w0)).card
          · right; refine hmk_switch_no_low w0 (hReq ▸ mem_insert_self _ _) hww2 (by omega) fun a ha => ?_
            have hQeq : Rows \ insert w0 W2 = W1 := by
              ext r; simp only [← hReq, mem_sdiff, mem_insert, mem_union]
              constructor
              · rintro ⟨(rfl | h1 | h2), hn⟩; exact (hn (Or.inl rfl)).elim; exact h1; exact (hn (Or.inr h2)).elim
              · intro h1; refine ⟨Or.inr (Or.inl h1), fun h => ?_⟩
                rcases h with rfl | h2; exact hww1 h1; exact Finset.disjoint_left.mp hW12 h1 h2
            rw [hQeq, filter_true_of_mem fun p hp => (hA_W1 p hp a ha).symm, hW1c]; omega
          · left
            have hw_C1 : 4 ≤ (A.filter (C1.Adj w0)).card := by
              have hpart := Finset.card_filter_add_card_filter_not (s := A) (p := C1.Adj w0)
              have hsub : A.filter (fun a => ¬ C1.Adj w0 a) ⊆ A.filter (C2.Adj w0) := fun a ha =>
                mem_filter.mpr ⟨(mem_filter.mp ha).1, (hcov13 w0 (hReq ▸ mem_insert_self _ _) a (hAs (mem_filter.mp ha).1)).resolve_left (mem_filter.mp ha).2⟩
              have := card_le_card hsub; omega
            let Pn := insert w0 W1
            have hPns : Pn ⊆ Rows := insert_subset (hReq ▸ mem_insert_self _ _) hW1s
            have hPnc : Pn.card = 5 := by rw [card_insert_of_notMem hww1, hW1c]
            have hfullW1 : ∀ p ∈ Pn, p ≠ w0 → ∀ a ∈ A, C1.Adj p a := fun p hp hne a ha => hA_W1 p ((mem_insert.mp hp).resolve_left hne) a ha
            have hPQ : Disjoint Pn W2 := disjoint_insert_left.mpr ⟨hww2, hW12⟩
            have hPQ_eq : Pn ∪ W2 = Rows := by rw [← hReq]; ext r; simp [Pn]
            exact ⟨{
              P := Pn, Q := W2, A := A, hPsub := hPns, hQsub := hW2s, hPc := hPnc, hQc := hW2c,
              hPQ := hPQ, hPQ_eq := hPQ_eq, hAsub := hAs, hAc := hAc,
              hten := fun _ _ huv hp1 hp2 hp12 h1 h2 =>
                oh_ten_path_of_four_full_one_deg3 hPnc (by omega) (mem_insert_self _ _) hfullW1 (by omega) huv hp1 hp2 hp12 h1 h2,
              hsix := fun hp1 hp2 hp12 =>
                oh_six_path_of_four_full_one_deg3 hPnc (by omega) (mem_insert_self _ _) hfullW1 (by omega) hp1 hp2 hp12,
              hPdeg3 := fun p hp => by
                by_cases e : p = w0
                · exact e ▸ (by omega)
                · rw [filter_true_of_mem fun a ha => hfullW1 p hp e a ha, hAc]; omega
              hAdeg1 := fun a ha => by
                have hsub : W1 ⊆ Pn.filter (C1.Adj a) := fun p hp => mem_filter.mpr ⟨mem_insert_of_mem hp, (hA_W1 p hp a ha).symm⟩
                have := card_le_card hsub; omega
              hlow_unique := fun a ha hlow => by
                exfalso
                have hP4 : 4 ≤ (Pn.filter (C1.Adj a)).card := hW1c.symm.le.trans (card_le_card fun p hp => mem_filter.mpr ⟨mem_insert_of_mem hp, (hA_W1 p hp a ha).symm⟩)
                have hQ4 : (W2.filter (C2.Adj a)).card = 4 := by rw [filter_true_of_mem fun q hq => hA_opp a ha q hq, hW2c]
                omega
              hboth_low := fun a ha _ _ => by
                exfalso
                have hQ4 : (W2.filter (C2.Adj a)).card = 4 := by rw [filter_true_of_mem fun q hq => hA_opp a ha q hq, hW2c]
                omega
              hp_reg := Or.inl ⟨w0, mem_insert_self _ _, fun p hp hne => by
                rw [card_eq_zero.mpr (filter_eq_empty_iff.mpr fun a ha h => h (hfullW1 p hp hne a ha))]; omega⟩
            }⟩
        · -- Star Case S3: Label-centred `C2`-star at `aStar ∈ A`! `A.erase aStar` (`6` labels) is FULL `C1` to `W1`!
          have hA'_W1 : ∀ p ∈ W1, ∀ a ∈ A.erase aStar, C1.Adj p a := fun p hp a ha =>
            (hcov13 p (hW1s hp) a (hAs (erase_subset _ _ ha))).resolve_right fun h => hstarA a (erase_subset _ _ ha) (mem_erase.mp ha).1 p hp h.symm
          have hA'c : (A.erase aStar).card = 6 := by rw [card_erase_of_mem haStar, hAc]
          by_cases haStar_low : (W1.filter (C1.Adj aStar)).card ≤ 1
          · -- Subcase S3a: priority convention on `A.erase aStar`!
            by_cases hw_C2 : 3 ≤ ((A.erase aStar).filter (C2.Adj w0)).card
            · -- Switch using `w0` (`C2` becomes red, `C1` becomes blue)! `aStar` is the unique low-blue anchor!
              right
              let Pn := insert w0 W2
              have hPns : Pn ⊆ Rows := insert_subset (hReq ▸ mem_insert_self _ _) hW2s
              have hPnc : Pn.card = 5 := by rw [card_insert_of_notMem hww2, hW2c]
              have hPQ : Disjoint Pn W1 := disjoint_insert_left.mpr ⟨hww1, hW12.symm⟩
              have hPQ_eq : Pn ∪ W1 = Rows := by rw [← hReq]; ext r; simp [Pn]; tauto
              have hfullW2 : ∀ p ∈ Pn, p ≠ w0 → ∀ a ∈ A, C2.Adj p a := fun p hp hne a ha => (hA_opp a ha p ((mem_insert.mp hp).resolve_left hne)).symm
              have hw_deg3 : 3 ≤ (A.filter (C2.Adj w0)).card := hw_C2.trans (card_le_card fun a ha => mem_filter.mpr ⟨erase_subset _ _ (mem_filter.mp ha).1, (mem_filter.mp ha).2⟩)
              exact ⟨{
                P := Pn, Q := W1, A := A, hPsub := hPns, hQsub := hW1s, hPc := hPnc, hQc := hW1c,
                hPQ := hPQ, hPQ_eq := hPQ_eq, hAsub := hAs, hAc := hAc,
                hten := fun _ _ huv hp1 hp2 hp12 h1 h2 =>
                  oh_ten_path_of_four_full_one_deg3 hPnc (by omega) (mem_insert_self _ _) hfullW2 hw_deg3 huv hp1 hp2 hp12 h1 h2,
                hsix := fun hp1 hp2 hp12 =>
                  oh_six_path_of_four_full_one_deg3 hPnc (by omega) (mem_insert_self _ _) hfullW2 hw_deg3 hp1 hp2 hp12,
                hPdeg3 := fun p hp => by
                  by_cases e : p = w0
                  · exact e ▸ hw_deg3
                  · rw [filter_true_of_mem fun a ha => hfullW2 p hp e a ha, hAc]; omega
                hAdeg1 := fun a ha => by
                  have hsub : W2 ⊆ Pn.filter (C2.Adj a) := fun q hq => mem_filter.mpr ⟨mem_insert_of_mem hq, hA_opp a ha q hq⟩
                  have := card_le_card hsub; omega
                hlow_unique := fun a ha hlow => by
                  have haEq : a = aStar := by
                    by_contra hne
                    have hP4 : 4 ≤ (Pn.filter (C2.Adj a)).card := hW2c.symm.le.trans (card_le_card fun q hq => mem_filter.mpr ⟨mem_insert_of_mem hq, hA_opp a ha q hq⟩)
                    have hQ4 : (W1.filter (C1.Adj a)).card = 4 := by rw [filter_true_of_mem fun p hp => (hA'_W1 p hp a (mem_erase.mpr ⟨hne, ha⟩)).symm, hW1c]
                    omega
                  subst haEq
                  refine ⟨⟨w0, mem_insert_self _ _, fun p hp hne x hx => hfullW2 p hp hne x (erase_subset _ _ hx), hw_C2⟩, fun x hx => ⟨?_, ?_⟩⟩
                  · exact hW2c.symm.le.trans (card_le_card fun q hq => mem_filter.mpr ⟨mem_insert_of_mem hq, hA_opp x (erase_subset _ _ hx) q hq⟩)
                  · rw [filter_true_of_mem fun p hp => (hA'_W1 p hp x hx).symm, hW1c]; omega
                hboth_low := fun a ha h1 _ => by
                  exfalso
                  have hsub : W2 ⊆ Pn.filter (C2.Adj a) := fun q hq => mem_filter.mpr ⟨mem_insert_of_mem hq, hA_opp a ha q hq⟩
                  have := card_le_card hsub; omega
                hp_reg := Or.inl ⟨w0, mem_insert_self _ _, fun p hp hne => by
                  rw [card_eq_zero.mpr (filter_eq_empty_iff.mpr fun a ha h => h (hfullW2 p hp hne a ha))]; omega⟩
              }⟩
            · -- Retain original orientation (`w0` sees `>= 4` of `A.erase aStar` in `C1`, `Q = W2` full `C2` on `A`)!
              left
              have hw_C1 : 4 ≤ ((A.erase aStar).filter (C1.Adj w0)).card := by
                have hpart := Finset.card_filter_add_card_filter_not (s := A.erase aStar) (p := C1.Adj w0)
                have hsub : (A.erase aStar).filter (fun a => ¬ C1.Adj w0 a) ⊆ (A.erase aStar).filter (C2.Adj w0) := fun a ha =>
                  mem_filter.mpr ⟨(mem_filter.mp ha).1, (hcov13 w0 (hReq ▸ mem_insert_self _ _) a (hAs (erase_subset _ _ (mem_filter.mp ha).1))).resolve_left (mem_filter.mp ha).2⟩
                have := card_le_card hsub; rw [hA'c] at hpart; omega
              let Pn := insert w0 W1
              have hPns : Pn ⊆ Rows := insert_subset (hReq ▸ mem_insert_self _ _) hW1s
              have hPnc : Pn.card = 5 := by rw [card_insert_of_notMem hww1, hW1c]
              have hPQ : Disjoint Pn W2 := disjoint_insert_left.mpr ⟨hww2, hW12⟩
              have hPQ_eq : Pn ∪ W2 = Rows := by rw [← hReq]; ext r; simp [Pn]
              have hfullA' : ∀ p ∈ Pn, p ≠ w0 → ∀ a ∈ A.erase aStar, C1.Adj p a := fun p hp hne a ha => hA'_W1 p ((mem_insert.mp hp).resolve_left hne) a ha
              exact ⟨{
                P := Pn, Q := W2, A := A, hPsub := hPns, hQsub := hW2s, hPc := hPnc, hQc := hW2c,
                hPQ := hPQ, hPQ_eq := hPQ_eq, hAsub := hAs, hAc := hAc,
                hten := fun _ _ huv hp1 hp2 hp12 h1 h2 =>
                  oh_ten_path_mono (erase_subset aStar A)
                    (oh_ten_path_of_four_full_one_deg3 hPnc (by omega) (mem_insert_self _ _) hfullA' (by omega) huv hp1 hp2 hp12 h1 h2),
                hsix := fun {p1 p2 a_excl} hp1 hp2 hp12 => by
                  obtain ⟨rs, ys, hrs, hys, hrP, hyE, h0, h3, hadj⟩ :=
                    oh_six_path_of_four_full_one_deg3 hPnc (by omega) (mem_insert_self _ _) hfullA' (by omega) (a_excl := a_excl) hp1 hp2 hp12
                  exact ⟨rs, ys, hrs, hys, hrP, fun j => mem_erase.mpr ⟨(mem_erase.mp (hyE j)).1, erase_subset _ _ (erase_subset _ _ (hyE j))⟩, h0, h3, hadj⟩,
                hPdeg3 := fun p hp => by
                  by_cases e : p = w0
                  · rw [e]; exact (by omega : 3 ≤ ((A.erase aStar).filter (C1.Adj w0)).card).trans
                      (card_le_card fun a ha => mem_filter.mpr ⟨erase_subset _ _ (mem_filter.mp ha).1, (mem_filter.mp ha).2⟩)
                  · exact (by omega : 3 ≤ 6).trans (hA'c.symm.le.trans (card_le_card fun a ha => mem_filter.mpr ⟨erase_subset _ _ ha, hfullA' p hp e a ha⟩))
                hAdeg1 := fun a ha => by
                  obtain ⟨p, hp, h1⟩ := hA_hit a ha
                  exact card_pos.mpr ⟨p, mem_filter.mpr ⟨mem_insert_of_mem hp, h1⟩⟩
                hlow_unique := fun a ha hlow => by
                  have hQ4 : (W2.filter (C2.Adj a)).card = 4 := by rw [filter_true_of_mem fun q hq => hA_opp a ha q hq, hW2c]
                  have haEq : a = aStar := by
                    by_contra hne
                    have hP4 : 4 ≤ (Pn.filter (C1.Adj a)).card := hW1c.symm.le.trans (card_le_card fun p hp => mem_filter.mpr ⟨mem_insert_of_mem hp, (hA'_W1 p hp a (mem_erase.mpr ⟨hne, ha⟩)).symm⟩)
                    omega
                  subst haEq
                  refine ⟨⟨w0, mem_insert_self _ _, hfullA', by omega⟩, fun x hx => ⟨?_, ?_⟩⟩
                  · exact hW1c.symm.le.trans (card_le_card fun p hp => mem_filter.mpr ⟨mem_insert_of_mem hp, (hA'_W1 p hp x hx).symm⟩)
                  · rw [filter_true_of_mem fun q hq => hA_opp x (erase_subset _ _ hx) q hq, hW2c]; omega
                hboth_low := fun a ha _ h2 => by
                  exfalso
                  have hQ4 : (W2.filter (C2.Adj a)).card = 4 := by rw [filter_true_of_mem fun q hq => hA_opp a ha q hq, hW2c]
                  omega
                hp_reg := Or.inl ⟨w0, mem_insert_self _ _, fun p hp hne => by
                  have hsub : A.filter (fun x => ¬ C1.Adj p x) ⊆ {aStar} := fun x hx => by
                    by_contra hne'
                    exact (mem_filter.mp hx).2 (hfullA' p hp hne x (mem_erase.mpr ⟨mt mem_singleton.mpr hne', (mem_filter.mp hx).1⟩))
                  exact (card_le_card hsub).trans (by simp)⟩
              }⟩
          · -- Subcase S3b: `aStar` has `>= 2` `C1`-neighbors in `W1`!
            by_cases hw_C2 : 3 ≤ (A.filter (C2.Adj w0)).card
            · right; refine hmk_switch_no_low w0 (hReq ▸ mem_insert_self _ _) hww2 hw_C2 fun a ha => ?_
              have hQeq : Rows \ insert w0 W2 = W1 := by
                ext r; simp only [← hReq, mem_sdiff, mem_insert, mem_union]
                constructor
                · rintro ⟨(rfl | h1 | h2), hn⟩; exact (hn (Or.inl rfl)).elim; exact h1; exact (hn (Or.inr h2)).elim
                · intro h1; refine ⟨Or.inr (Or.inl h1), fun h => ?_⟩
                  rcases h with rfl | h2; exact hww1 h1; exact Finset.disjoint_left.mp hW12 h1 h2
              rw [hQeq]
              by_cases e : a = aStar
              · rw [e]; omega
              · rw [filter_true_of_mem fun p hp => (hA'_W1 p hp a (mem_erase.mpr ⟨e, ha⟩)).symm, hW1c]; omega
            · left
              have hw_C1_5 : 5 ≤ (A.filter (C1.Adj w0)).card := by
                have hpart := Finset.card_filter_add_card_filter_not (s := A) (p := C1.Adj w0)
                have hsub : A.filter (fun a => ¬ C1.Adj w0 a) ⊆ A.filter (C2.Adj w0) := fun a ha =>
                  mem_filter.mpr ⟨(mem_filter.mp ha).1, (hcov13 w0 (hReq ▸ mem_insert_self _ _) a (hAs (mem_filter.mp ha).1)).resolve_left (mem_filter.mp ha).2⟩
                have := card_le_card hsub; omega
              have hw_A'4 : 4 ≤ ((A.erase aStar).filter (C1.Adj w0)).card := by
                have hsub : A.filter (C1.Adj w0) ⊆ insert aStar ((A.erase aStar).filter (C1.Adj w0)) := fun a ha => by
                  by_cases e : a = aStar; exact e ▸ mem_insert_self _ _
                  exact mem_insert_of_mem (mem_filter.mpr ⟨mem_erase.mpr ⟨e, (mem_filter.mp ha).1⟩, (mem_filter.mp ha).2⟩)
                have := (card_le_card hsub).trans (card_insert_le _ _); omega
              let Pn := insert w0 W1
              have hPns : Pn ⊆ Rows := insert_subset (hReq ▸ mem_insert_self _ _) hW1s
              have hPnc : Pn.card = 5 := by rw [card_insert_of_notMem hww1, hW1c]
              have hPQ : Disjoint Pn W2 := disjoint_insert_left.mpr ⟨hww2, hW12⟩
              have hPQ_eq : Pn ∪ W2 = Rows := by rw [← hReq]; ext r; simp [Pn]
              have hfullA' : ∀ p ∈ Pn, p ≠ w0 → ∀ a ∈ A.erase aStar, C1.Adj p a := fun p hp hne a ha => hA'_W1 p ((mem_insert.mp hp).resolve_left hne) a ha
              exact ⟨{
                P := Pn, Q := W2, A := A, hPsub := hPns, hQsub := hW2s, hPc := hPnc, hQc := hW2c,
                hPQ := hPQ, hPQ_eq := hPQ_eq, hAsub := hAs, hAc := hAc,
                hten := fun _ _ huv hp1 hp2 hp12 h1 h2 =>
                  oh_ten_path_mono (erase_subset aStar A)
                    (oh_ten_path_of_four_full_one_deg3 hPnc (by omega) (mem_insert_self _ _) hfullA' (by omega) huv hp1 hp2 hp12 h1 h2),
                hsix := fun {p1 p2 a_excl} hp1 hp2 hp12 => by
                  obtain ⟨rs, ys, hrs, hys, hrP, hyE, h0, h3, hadj⟩ :=
                    oh_six_path_of_four_full_one_deg3 hPnc (by omega) (mem_insert_self _ _) hfullA' (by omega) (a_excl := a_excl) hp1 hp2 hp12
                  exact ⟨rs, ys, hrs, hys, hrP, fun j => mem_erase.mpr ⟨(mem_erase.mp (hyE j)).1, erase_subset _ _ (erase_subset _ _ (hyE j))⟩, h0, h3, hadj⟩,
                hPdeg3 := fun p hp => by
                  by_cases e : p = w0
                  · exact e ▸ (by omega)
                  · exact (by omega : 3 ≤ 6).trans (hA'c.symm.le.trans (card_le_card fun a ha => mem_filter.mpr ⟨erase_subset _ _ ha, hfullA' p hp e a ha⟩))
                hAdeg1 := fun a ha => by
                  obtain ⟨p, hp, h1⟩ := hA_hit a ha; exact card_pos.mpr ⟨p, mem_filter.mpr ⟨mem_insert_of_mem hp, h1⟩⟩
                hlow_unique := fun a ha hlow => by
                  exfalso
                  have hQ4 : (W2.filter (C2.Adj a)).card = 4 := by rw [filter_true_of_mem fun q hq => hA_opp a ha q hq, hW2c]
                  have hP2 : 2 ≤ (Pn.filter (C1.Adj a)).card := by
                    by_cases e : a = aStar
                    · rw [e]; exact (by omega : 2 ≤ (W1.filter (C1.Adj aStar)).card).trans
                        (card_le_card fun p hp => mem_filter.mpr ⟨mem_insert_of_mem (mem_filter.mp hp).1, (mem_filter.mp hp).2⟩)
                    · exact (by omega : 2 ≤ 4).trans (hW1c.symm.le.trans (card_le_card fun p hp => mem_filter.mpr ⟨mem_insert_of_mem hp, (hA'_W1 p hp a (mem_erase.mpr ⟨e, ha⟩)).symm⟩))
                  omega
                hboth_low := fun a ha _ h2 => by
                  exfalso
                  have hQ4 : (W2.filter (C2.Adj a)).card = 4 := by rw [filter_true_of_mem fun q hq => hA_opp a ha q hq, hW2c]
                  omega
                hp_reg := Or.inl ⟨w0, mem_insert_self _ _, fun p hp hne => by
                  have hsub : A.filter (fun x => ¬ C1.Adj p x) ⊆ {aStar} := fun x hx => by
                    by_contra hne'
                    exact (mem_filter.mp hx).2 (hfullA' p hp hne x (mem_erase.mpr ⟨mt mem_singleton.mpr hne', (mem_filter.mp hx).1⟩))
                  exact (card_le_card hsub).trans (by simp)⟩
              }⟩
        · -- Star Case S2: Row-centred `C2`-star at `pStar ∈ W1`! `W1.erase pStar` (3 rows) is FULL `C1` to `A`!
          have hW3_C1 : ∀ p ∈ W1, p ≠ pStar → ∀ a ∈ A, C1.Adj p a := fun p hp hne a ha =>
            (hcov13 p (hW1s hp) a (hAs ha)).resolve_right fun h => hstarW p hp hne a ha h.symm
          by_cases hpStar_C2 : 3 ≤ (A.filter (C2.Adj pStar)).card
          · -- Subcase S2a: switch using `pStar`!
            right; refine hmk_switch_no_low pStar (hW1s hpStar) (Finset.disjoint_left.mp hW12 hpStar) hpStar_C2 fun a ha => ?_
            have hsub : W1.erase pStar ⊆ (Rows \ insert pStar W2).filter (C1.Adj a) := fun p hp =>
              mem_filter.mpr ⟨mem_sdiff.mpr ⟨hW1s (erase_subset _ _ hp), fun hm => by
                rcases mem_insert.mp hm with h1 | h2; exact (mem_erase.mp hp).1 h1; exact Finset.disjoint_left.mp hW12 (erase_subset _ _ hp) h2⟩,
                (hW3_C1 p (erase_subset _ _ hp) (mem_erase.mp hp).1 a ha).symm⟩
            have h3 : (W1.erase pStar).card = 3 := by rw [card_erase_of_mem hpStar, hW1c]
            have := card_le_card hsub; omega
          · by_cases hw_C2 : 3 ≤ (A.filter (C2.Adj w0)).card
            · -- Subcase S2b: switch using `w0`!
              right; refine hmk_switch_no_low w0 (hReq ▸ mem_insert_self _ _) hww2 hw_C2 fun a ha => ?_
              have hsub : W1.erase pStar ⊆ (Rows \ insert w0 W2).filter (C1.Adj a) := fun p hp =>
                mem_filter.mpr ⟨mem_sdiff.mpr ⟨hW1s (erase_subset _ _ hp), fun hm => by
                  rcases mem_insert.mp hm with rfl | h2; exact hww1 (erase_subset _ _ hp); exact Finset.disjoint_left.mp hW12 (erase_subset _ _ hp) h2⟩,
                  (hW3_C1 p (erase_subset _ _ hp) (mem_erase.mp hp).1 a ha).symm⟩
              have h3 : (W1.erase pStar).card = 3 := by rw [card_erase_of_mem hpStar, hW1c]
              have := card_le_card hsub; omega
            · -- Subcase S2c: BOTH `pStar` and `w0` miss `<= 2` of `A` in `C1`, 3 rows FULL `C1`, `Q = W2` FULL `C2`!
              left
              let Pn := insert w0 W1
              have hPns : Pn ⊆ Rows := insert_subset (hReq ▸ mem_insert_self _ _) hW1s
              have hPnc : Pn.card = 5 := by rw [card_insert_of_notMem hww1, hW1c]
              have hPQ : Disjoint Pn W2 := disjoint_insert_left.mpr ⟨hww2, hW12⟩
              have hPQ_eq : Pn ∪ W2 = Rows := by rw [← hReq]; ext r; simp [Pn]
              have hfull3 : ∀ p ∈ Pn, p ≠ pStar → p ≠ w0 → ∀ a ∈ A, C1.Adj p a := fun p hp h1 h2 a ha =>
                hW3_C1 p ((mem_insert.mp hp).resolve_left h2) h1 a ha
              have hpStar_m2 : (A.filter fun a => ¬ C1.Adj pStar a).card ≤ 2 :=
                (card_le_card fun a ha => mem_filter.mpr ⟨(mem_filter.mp ha).1, (hcov13 pStar (hW1s hpStar) a (hAs (mem_filter.mp ha).1)).resolve_left (mem_filter.mp ha).2⟩).trans (by omega)
              have hw_m2 : (A.filter fun a => ¬ C1.Adj w0 a).card ≤ 2 :=
                (card_le_card fun a ha => mem_filter.mpr ⟨(mem_filter.mp ha).1, (hcov13 w0 (hReq ▸ mem_insert_self _ _) a (hAs (mem_filter.mp ha).1)).resolve_left (mem_filter.mp ha).2⟩).trans (by omega)
              have hPdeg5 : ∀ p ∈ Pn, 5 ≤ (A.filter (C1.Adj p)).card := fun p hp => by
                by_cases e1 : p = pStar
                · have hpart := Finset.card_filter_add_card_filter_not (s := A) (p := C1.Adj pStar); rw [e1]; omega
                · by_cases e2 : p = w0
                  · have hpart := Finset.card_filter_add_card_filter_not (s := A) (p := C1.Adj w0); rw [e2]; omega
                  · rw [filter_true_of_mem fun a ha => hfull3 p hp e1 e2 a ha, hAc]; omega
              have hAdeg3 : ∀ a ∈ A, 3 ≤ (Pn.filter (C1.Adj a)).card := fun a ha => by
                have h3 : (W1.erase pStar).card = 3 := by rw [card_erase_of_mem hpStar, hW1c]
                exact h3.symm.le.trans (card_le_card fun p hp => mem_filter.mpr ⟨mem_insert_of_mem (erase_subset _ _ hp), (hW3_C1 p (erase_subset _ _ hp) (mem_erase.mp hp).1 a ha).symm⟩)
              exact ⟨{
                P := Pn, Q := W2, A := A, hPsub := hPns, hQsub := hW2s, hPc := hPnc, hQc := hW2c,
                hPQ := hPQ, hPQ_eq := hPQ_eq, hAsub := hAs, hAc := hAc,
                hten := fun _ _ huv hp1 hp2 hp12 h1 h2 =>
                  oh_ten_path_of_three_full_two_miss2 hPnc hAc (mem_insert_of_mem hpStar) (mem_insert_self _ _)
                    (fun h => hww1 (h ▸ hpStar)) hfull3 hpStar_m2 hw_m2 huv hp1 hp2 hp12 h1 h2,
                hsix := fun hp1 hp2 hp12 =>
                  oh_six_path_of_three_full_two_miss2 hPnc hAc (mem_insert_of_mem hpStar) (mem_insert_self _ _)
                    (fun h => hww1 (h ▸ hpStar)) hfull3 hpStar_m2 hw_m2 hp1 hp2 hp12,
                hPdeg3 := fun p hp => (by omega : 3 ≤ 5).trans (hPdeg5 p hp),
                hAdeg1 := fun a ha => (by omega : 1 ≤ 3).trans (hAdeg3 a ha),
                hlow_unique := fun a ha hlow => by
                  exfalso
                  have h3 := hAdeg3 a ha
                  have hQ4 : (W2.filter (C2.Adj a)).card = 4 := by rw [filter_true_of_mem fun q hq => hA_opp a ha q hq, hW2c]
                  omega
                hboth_low := fun a ha _ h2 => by
                  exfalso
                  have hQ4 : (W2.filter (C2.Adj a)).card = 4 := by rw [filter_true_of_mem fun q hq => hA_opp a ha q hq, hW2c]
                  omega
                hp_reg := Or.inr (Or.inl ⟨hPdeg5, hAdeg3⟩)
              }⟩
      -- Now dispatch on `|E1|` and `|E2|`!
      by_cases hE1_7 : 7 ≤ E1.card
      · rcases h_from_wing7 P1 P2 E1 E2 hP1s hP2s hP1c hP2c hP12 hw1 hw2 hRows_eq
            (filter_subset _ _) (filter_subset _ _) hE1_7 hE2_ge2 hE12_disj
            (fun x hx => (mem_filter.mp hx).2) hE1_C2_P2 hE2_C2_P1 with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
      · by_cases hE2_7 : 7 ≤ E2.card
        · rcases h_from_wing7 P2 P1 E2 E1 hP2s hP1s hP2c hP1c hP12.symm hw2 hw1 (union_comm P2 P1 ▸ hRows_eq)
              (filter_subset _ _) (filter_subset _ _) hE2_7 hE1_ge2 hE12_disj.symm
              (fun x hx => (mem_filter.mp hx).2) hE2_C2_P1 hE1_C2_P2 with h1 | h2
          · exact Or.inl h1
          · exact Or.inr (Or.inl h2)
        · -- `|E1| <= 6` and `|E2| <= 6` -> `|E0| >= 1`!
          -- First prove `|E0| <= 1` (else putting `E0` on the larger side gives `>= 7 >= 4` with two disjoint `C2`-edges)!
          have hE0_le1 : E0.card ≤ 1 := by
            by_contra hgt1
            obtain ⟨e1, he1, e2, he2, he12⟩ := one_lt_card.mp (by omega : 1 < E0.card)
            obtain ⟨p1, hp1, p2, hp2, hp12⟩ := one_lt_card.mp (by omega : 1 < P1.card)
            obtain ⟨q1, hq1, q2, hq2, hq12⟩ := one_lt_card.mp (by omega : 1 < P2.card)
            have hdE10 : Disjoint E1 E0 := Disjoint.mono_left subset_union_left disjoint_sdiff_self_right
            have hdE20 : Disjoint E2 E0 := Disjoint.mono_left subset_union_right disjoint_sdiff_self_right
            have hc1 : (E1 ∪ E0).card = E1.card + E0.card := card_union_of_disjoint hdE10
            have hc2 : (E2 ∪ E0).card = E2.card + E0.card := card_union_of_disjoint hdE20
            by_cases hE1_ge2' : 4 ≤ (E1 ∪ E0).card
            · exact oh_split_own_wing_blue_star hP1c hP2c hE1_ge2' hE2_ge2 hP12
                (disjoint_union_left.mpr ⟨hE12_disj, Disjoint.mono_right subset_union_right disjoint_sdiff_self_left⟩)
                (Disjoint.mono (union_subset hP1s hP2s) (union_subset (union_subset ((filter_subset _ _).trans (erase_subset _ _)) (sdiff_subset.trans (erase_subset _ _))) ((filter_subset _ _).trans (erase_subset _ _))) hdisj)
                (fun c hc q hq => (mem_union.mp hc).elim (fun h => hE1_C2_P2 c h q hq) (fun h => (hE0_C2 c h).2 q hq))
                hE2_C2_P1 hno2 (mem_union_right _ he1) (mem_union_right _ he2) he12 hp1 hp2 hp12
                ((hE0_C2 e1 he1).1 p1 hp1) ((hE0_C2 e2 he2).1 p2 hp2)
            · exact oh_split_own_wing_blue_star hP2c hP1c (by omega) hE1_ge2 hP12.symm
                (disjoint_union_left.mpr ⟨hE12_disj.symm, Disjoint.mono_right subset_union_left disjoint_sdiff_self_left⟩)
                (Disjoint.mono (union_subset hP2s hP1s) (union_subset (union_subset ((filter_subset _ _).trans (erase_subset _ _)) (sdiff_subset.trans (erase_subset _ _))) ((filter_subset _ _).trans (erase_subset _ _))) hdisj)
                (fun c hc p hp => (mem_union.mp hc).elim (fun h => hE2_C2_P1 c h p hp) (fun h => (hE0_C2 c h).1 p hp))
                hE1_C2_P2 hno2 (mem_union_right _ he1) (mem_union_right _ he2) he12 hq1 hq2 hq12
                ((hE0_C2 e1 he1).2 q1 hq1) ((hE0_C2 e2 he2).2 q2 hq2)
          -- Hence `|E1| = 6`, `|E2| = 6`, `|E0| = 1`!
          have hE1_6 : E1.card = 6 := by omega
          have hE2_6 : E2.card = 6 := by omega
          have hE0_1 : E0.card = 1 := by omega
          obtain ⟨e0, he0Eq⟩ := card_eq_one.mp hE0_1
          have he0 : e0 ∈ E0 := he0Eq.symm ▸ mem_singleton_self e0
          have he0_1 : e0 ∉ E1 := fun hm => (mem_sdiff.mp he0).2 (mem_union_left _ hm)
          have he0_2 : e0 ∉ E2 := fun hm => (mem_sdiff.mp he0).2 (mem_union_right _ hm)
          have hY13_eq : insert e0 (E1 ∪ E2) = Y13 := by
            have hsub : E1 ∪ E2 ⊆ Y13 := union_subset (filter_subset _ _) (filter_subset _ _)
            have hu := union_sdiff_of_subset hsub
            change (E1 ∪ E2) ∪ E0 = Y13 at hu
            rw [union_comm, he0Eq, singleton_union] at hu; exact hu
          -- Both `E1` is FULL `C1` to `P1` AND `E2` is FULL `C1` to `P2` (by `oh_split_own_wing_blue_star` with `e0`)!
          have hE1_full1 : ∀ x ∈ E1, ∀ p ∈ P1, C1.Adj x p := fun x hx p hp => by
            refine (hcov13 p (hP1s hp) x (mem_filter.mp hx).1).resolve_right (fun hC2 => ?_) |>.symm
            obtain ⟨p', hp'⟩ := card_pos.mp (by rw [card_erase_of_mem hp, hP1c]; omega : 0 < (P1.erase p).card)
            exact oh_split_own_wing_blue_star hP1c hP2c
              (by rw [card_insert_of_notMem he0_1, hE1_6]; omega) (by omega) hP12
              (disjoint_insert_left.mpr ⟨he0_2, hE12_disj⟩)
              (Disjoint.mono (union_subset hP1s hP2s) (union_subset (insert_subset (erase_subset _ _ (mem_sdiff.mp he0).1) ((filter_subset _ _).trans (erase_subset _ _))) ((filter_subset _ _).trans (erase_subset _ _))) hdisj)
              (fun c hc q hq => (mem_insert.mp hc).elim (fun h => h ▸ (hE0_C2 e0 he0).2 q hq) (fun h => hE1_C2_P2 c h q hq))
              hE2_C2_P1 hno2 (mem_insert_of_mem hx) (mem_insert_self _ _) (fun h => he0_1 (h ▸ hx))
              hp (erase_subset _ _ hp') (mem_erase.mp hp').1.symm hC2.symm ((hE0_C2 e0 he0).1 p' (erase_subset _ _ hp'))
          have hE2_full2 : ∀ x ∈ E2, ∀ q ∈ P2, C1.Adj x q := fun x hx q hq => by
            refine (hcov13 q (hP2s hq) x (mem_filter.mp hx).1).resolve_right (fun hC2 => ?_) |>.symm
            obtain ⟨q', hq'⟩ := card_pos.mp (by rw [card_erase_of_mem hq, hP2c]; omega : 0 < (P2.erase q).card)
            exact oh_split_own_wing_blue_star hP2c hP1c
              (by rw [card_insert_of_notMem he0_2, hE2_6]; omega) (by omega) hP12.symm
              (disjoint_insert_left.mpr ⟨he0_1, hE12_disj.symm⟩)
              (Disjoint.mono (union_subset hP2s hP1s) (union_subset (insert_subset (erase_subset _ _ (mem_sdiff.mp he0).1) ((filter_subset _ _).trans (erase_subset _ _))) ((filter_subset _ _).trans (erase_subset _ _))) hdisj)
              (fun c hc p hp => (mem_insert.mp hc).elim (fun h => h ▸ (hE0_C2 e0 he0).1 p hp) (fun h => hE2_C2_P1 c h p hp))
              hE1_C2_P2 hno2 (mem_insert_of_mem hx) (mem_insert_self _ _) (fun h => he0_2 (h ▸ hx))
              hq (erase_subset _ _ hq') (mem_erase.mp hq').1.symm hC2.symm ((hE0_C2 e0 he0).2 q' (erase_subset _ _ hq'))
          -- Helper: if `w0` sees `>= 3` of `E1` (or `E2`) in `C2`, switch to a `OneHoleAnchor C2 C1`!
          have hmk_zero_switch : ∀ (W1 W2 F1 : Finset V),
              W1 ⊆ Rows → W2 ⊆ Rows → W1.card = 4 → W2.card = 4 → Disjoint W1 W2 → w0 ∉ W1 → w0 ∉ W2 →
              insert w0 (W1 ∪ W2) = Rows →
              F1 ⊆ Y13 → F1.card = 6 → e0 ∉ F1 →
              (∀ x ∈ F1, ∀ p ∈ W1, C1.Adj x p) →
              (∀ x ∈ F1, ∀ q ∈ W2, C2.Adj x q) →
              (∀ q ∈ W2, C2.Adj e0 q) →
              3 ≤ (F1.filter (C2.Adj w0)).card →
              Nonempty (OneHoleAnchor C2 C1 Rows Y f0 z) := by
            intro W1 W2 F1 hW1s hW2s hW1c hW2c hW12 hww1 hww2 hReq hF1s hF1c he0F hF1_1 hF1_2 he0_2' hw3
            let A := insert e0 F1
            have hAc : A.card = 7 := by rw [card_insert_of_notMem he0F, hF1c]
            have hAs : A ⊆ Y13 := insert_subset (mem_sdiff.mp he0).1 hF1s
            let Pn := insert w0 W2
            have hPns : Pn ⊆ Rows := insert_subset (hReq ▸ mem_insert_self _ _) hW2s
            have hPnc : Pn.card = 5 := by rw [card_insert_of_notMem hww2, hW2c]
            have hPQ : Disjoint Pn W1 := disjoint_insert_left.mpr ⟨hww1, hW12.symm⟩
            have hPQ_eq : Pn ∪ W1 = Rows := by rw [← hReq]; ext r; simp [Pn]; tauto
            have hfullW2 : ∀ p ∈ Pn, p ≠ w0 → ∀ a ∈ A, C2.Adj p a := fun p hp hne a ha =>
              (mem_insert.mp ha).elim (fun h => (h ▸ he0_2' p ((mem_insert.mp hp).resolve_left hne)).symm)
                (fun h => (hF1_2 a h p ((mem_insert.mp hp).resolve_left hne)).symm)
            have hwA3 : 3 ≤ (A.filter (C2.Adj w0)).card :=
              hw3.trans (card_le_card fun a ha => mem_filter.mpr ⟨mem_insert_of_mem (mem_filter.mp ha).1, (mem_filter.mp ha).2⟩)
            exact ⟨{
              P := Pn, Q := W1, A := A, hPsub := hPns, hQsub := hW1s, hPc := hPnc, hQc := hW1c,
              hPQ := hPQ, hPQ_eq := hPQ_eq, hAsub := hAs, hAc := hAc,
              hten := fun _ _ huv hp1 hp2 hp12 h1 h2 =>
                oh_ten_path_of_four_full_one_deg3 hPnc (by omega) (mem_insert_self _ _) hfullW2 hwA3 huv hp1 hp2 hp12 h1 h2,
              hsix := fun hp1 hp2 hp12 =>
                oh_six_path_of_four_full_one_deg3 hPnc (by omega) (mem_insert_self _ _) hfullW2 hwA3 hp1 hp2 hp12,
              hPdeg3 := fun p hp => by
                by_cases e : p = w0
                · exact e ▸ hwA3
                · rw [filter_true_of_mem fun a ha => hfullW2 p hp e a ha, hAc]; omega
              hAdeg1 := fun a ha => by
                have hsub : W2 ⊆ Pn.filter (C2.Adj a) := fun q hq => mem_filter.mpr ⟨mem_insert_of_mem hq, (hfullW2 q (mem_insert_of_mem hq) (fun h => hww2 (h ▸ hq)) a ha).symm⟩
                have := card_le_card hsub; omega
              hlow_unique := fun a ha hlow => by
                have haEq : a = e0 := by
                  by_contra hne
                  have hF := (mem_insert.mp ha).resolve_left hne
                  have hP4 : 4 ≤ (Pn.filter (C2.Adj a)).card := hW2c.symm.le.trans (card_le_card fun q hq => mem_filter.mpr ⟨mem_insert_of_mem hq, (hF1_2 a hF q hq)⟩)
                  have hQ4 : (W1.filter (C1.Adj a)).card = 4 := by rw [filter_true_of_mem fun p hp => hF1_1 a hF p hp, hW1c]
                  omega
                have hAe : A.erase a = F1 := by rw [haEq]; exact erase_insert he0F
                rw [hAe]
                refine ⟨⟨w0, mem_insert_self _ _, fun p hp hne x hx => hfullW2 p hp hne x (mem_insert_of_mem hx), hw3⟩, fun x hx => ⟨?_, ?_⟩⟩
                · exact hW2c.symm.le.trans (card_le_card fun q hq => mem_filter.mpr ⟨mem_insert_of_mem hq, hF1_2 x hx q hq⟩)
                · rw [filter_true_of_mem fun p hp => hF1_1 x hx p hp, hW1c]; omega
              hboth_low := fun a ha h1 _ => by
                exfalso
                have hsub : W2 ⊆ Pn.filter (C2.Adj a) := fun q hq => mem_filter.mpr ⟨mem_insert_of_mem hq, (hfullW2 q (mem_insert_of_mem hq) (fun h => hww2 (h ▸ hq)) a ha).symm⟩
                have := card_le_card hsub; omega
              hp_reg := Or.inl ⟨w0, mem_insert_self _ _, fun p hp hne => by
                rw [card_eq_zero.mpr (filter_eq_empty_iff.mpr fun a ha h => h (hfullW2 p hp hne a ha))]; omega⟩
            }⟩
          by_cases hwE1 : 3 ≤ (E1.filter (C2.Adj w0)).card
          · exact Or.inr (Or.inl (hmk_zero_switch P1 P2 E1 hP1s hP2s hP1c hP2c hP12 hw1 hw2 hRows_eq
              (filter_subset _ _) hE1_6 he0_1 hE1_full1 hE1_C2_P2 (hE0_C2 e0 he0).2 hwE1))
          · by_cases hwE2 : 3 ≤ (E2.filter (C2.Adj w0)).card
            · exact Or.inr (Or.inl (hmk_zero_switch P2 P1 E2 hP2s hP1s hP2c hP1c hP12.symm hw2 hw1 (union_comm P2 P1 ▸ hRows_eq)
                (filter_subset _ _) hE2_6 he0_2 hE2_full2 hE2_C2_P1 (hE0_C2 e0 he0).1 hwE2))
            · -- Genuine Zero-Contact Split! `w0` sees `>= 4` of `E1` and `>= 4` of `E2` in `C1`!
              have hw1_4 : 4 ≤ (E1.filter (C1.Adj w0)).card := by
                have hpart := Finset.card_filter_add_card_filter_not (s := E1) (p := C1.Adj w0)
                have hsub : E1.filter (fun x => ¬ C1.Adj w0 x) ⊆ E1.filter (C2.Adj w0) := fun x hx =>
                  mem_filter.mpr ⟨(mem_filter.mp hx).1, (hcov13 w0 hw0 x (mem_filter.mp (mem_filter.mp hx).1).1).resolve_left (mem_filter.mp hx).2⟩
                have := card_le_card hsub; omega
              have hw2_4 : 4 ≤ (E2.filter (C1.Adj w0)).card := by
                have hpart := Finset.card_filter_add_card_filter_not (s := E2) (p := C1.Adj w0)
                have hsub : E2.filter (fun x => ¬ C1.Adj w0 x) ⊆ E2.filter (C2.Adj w0) := fun x hx =>
                  mem_filter.mpr ⟨(mem_filter.mp hx).1, (hcov13 w0 hw0 x (mem_filter.mp (mem_filter.mp hx).1).1).resolve_left (mem_filter.mp hx).2⟩
                have := card_le_card hsub; omega
              exact Or.inr (Or.inr ⟨{
                P1 := P1, P2 := P2, w0 := w0, E1 := E1, E2 := E2, e0 := e0,
                hP1c := hP1c, hP2c := hP2c, hP12 := hP12, hw1 := hw1, hw2 := hw2, hRows_eq := hRows_eq,
                hE1c := hE1_6, hE2c := hE2_6, hE12 := hE12_disj, he1 := he0_1, he2 := he0_2, hY13_eq := hY13_eq,
                hE1_R := hE1_full1, hE1_B := hE1_C2_P2, hE2_R := hE2_full2, hE2_B := hE2_C2_P1,
                he_B1 := (hE0_C2 e0 he0).1, he_B2 := (hE0_C2 e0 he0).2, hw_E1 := hw1_4, hw_E2 := hw2_4
              }⟩)
    · -- === ORDINARY CASE ===
      left
      let Q := Rows \ P
      have hQc : Q.card = 4 := by have := card_sdiff_add_card_eq_card hPs; change Q.card + P.card = Rows.card at this; omega
      have hPQ : Disjoint P Q := disjoint_sdiff_self_right
      have hPQ_eq : P ∪ Q = Rows := union_sdiff_of_subset hPs
      have hQ_r_b : ∀ a ∈ A0, (Q.filter (C1.Adj a)).card + (Q.filter (C2.Adj a)).card = 4 := fun a ha => by
        have hd : Disjoint (Q.filter (C1.Adj a)) (Q.filter (C2.Adj a)) := Finset.disjoint_left.mpr fun q h1 h2 =>
          SimpleGraph.disjoint_left.mp hC12 a q (mem_filter.mp h1).2 (mem_filter.mp h2).2
        have hu : Q.filter (C1.Adj a) ∪ Q.filter (C2.Adj a) = Q := by
          ext q; simp only [mem_union, mem_filter]
          exact ⟨fun h => h.elim And.left And.left, fun hq => (hcov13 q (sdiff_subset hq) a (hA0sub ha)).imp (fun h => ⟨hq, h.symm⟩) (fun h => ⟨hq, h.symm⟩)⟩
        rw [← card_union_of_disjoint hd, hu, hQc]
      have hQsum4 : ∑ a ∈ A0, (Q.filter (C1.Adj a)).card ≤ 4 := by
        have hEq : ∑ a ∈ A0, (Q.filter (C1.Adj a)).card = ∑ q ∈ Q, (A0.filter (C1.Adj q)).card := by
          simp_rw [card_filter]; rw [sum_comm]
          exact sum_congr rfl fun q _ => sum_congr rfl fun a _ => if_congr ⟨fun h => h.symm, fun h => h.symm⟩ rfl rfl
        rw [hEq]; exact (sum_le_sum hQ1).trans (by rw [sum_const, smul_eq_mul, hQc, mul_one])
      have hper_a : ∀ a ∈ A0, (P.filter fun p => ¬ C1.Adj p a).card ≤ (Q.filter (C1.Adj a)).card := fun a ha => by
        have hsplit : (Rows.filter (C1.Adj a)).card = (P.filter (C1.Adj a)).card + (Q.filter (C1.Adj a)).card := by
          rw [← hPQ_eq, filter_union, card_union_of_disjoint (Finset.disjoint_left.mpr fun r h1 h2 =>
            Finset.disjoint_left.mp hPQ (mem_filter.mp h1).1 (mem_filter.mp h2).1)]
        have hpart := Finset.card_filter_add_card_filter_not (s := P) (p := fun p => C1.Adj p a)
        have hsym : (P.filter fun p => C1.Adj p a) = P.filter (C1.Adj a) := by
          ext p; simp only [mem_filter]; exact ⟨fun ⟨hp, h⟩ => ⟨hp, h.symm⟩, fun ⟨hp, h⟩ => ⟨hp, h.symm⟩⟩
        rw [hsym, hPc] at hpart; have := hA0maj a ha; omega
      have hom4 : ((P ×ˢ A0).filter fun e => ¬ C1.Adj e.1 e.2).card ≤ 4 := by
        have hprod : ((P ×ˢ A0).filter fun e => ¬ C1.Adj e.1 e.2).card = ∑ a ∈ A0, (P.filter fun p => ¬ C1.Adj p a).card := by
          rw [card_filter, Finset.sum_product_right]; exact sum_congr rfl fun a _ => (card_filter _ _).symm
        exact (hprod ▸ sum_le_sum hper_a).trans hQsum4
      exact ⟨{
        P := P, Q := Q, A := A0, hPsub := hPs, hQsub := sdiff_subset, hPc := hPc, hQc := hQc,
        hPQ := hPQ, hPQ_eq := hPQ_eq, hAsub := hA0sub, hAc := hA0c,
        hten := fun hu hv huv hp1 hp2 hp12 h1 h2 =>
          ordinary_ten_path hPc (by omega)
            (Disjoint.mono hPs (insert_subset hu (insert_subset hv (hA0sub.trans (erase_subset _ _)))) hdisj)
            hom4 huv hp1 hp2 hp12 h1 h2,
        hsix := fun hp1 hp2 hp12 => oh_six_path_of_ordinary hPc hA0c hom4 hp1 hp2 hp12,
        hPdeg3 := fun p hp => by
          have hm4 : (A0.filter fun a => ¬ C1.Adj p a).card ≤ 4 :=
            (card_le_card_of_injOn (fun a => (p, a))
              (fun a ha => mem_filter.mpr ⟨mem_product.mpr ⟨hp, (mem_filter.mp ha).1⟩, (mem_filter.mp ha).2⟩)
              (fun _ _ _ _ h => (Prod.mk.inj h).2)).trans hom4
          have hpart := Finset.card_filter_add_card_filter_not (s := A0) (p := C1.Adj p); omega
        hAdeg1 := fun a ha => by
          have hq4 : (Q.filter (C1.Adj a)).card ≤ 4 := (card_le_card (filter_subset _ _)).trans (by omega)
          have hm4 := (hper_a a ha).trans hq4
          have hpart := Finset.card_filter_add_card_filter_not (s := P) (p := fun p => C1.Adj p a)
          have hsym : (P.filter fun p => C1.Adj p a) = P.filter (C1.Adj a) := by
            ext p; simp only [mem_filter]; exact ⟨fun ⟨hp, h⟩ => ⟨hp, h.symm⟩, fun ⟨hp, h⟩ => ⟨hp, h.symm⟩⟩
          rw [hsym, hPc] at hpart; omega
        hlow_unique := fun a ha hlow => by
          -- Either `r(a) = 1` (so `r_Q(a) = 4`, remaining `A0.erase a` has 0 `Q`-red and 0 `P`-omissions!),
          -- or `b(a) <= 1` (so `r_Q(a) >= 3`, remaining `A0.erase a` has `<= 1` `Q`-red and `<= 1` `P`-omission!).
          have haQ3 : 3 ≤ (Q.filter (C1.Adj a)).card := by
            have hrb := hQ_r_b a ha
            have hsplit : (Rows.filter (C1.Adj a)).card = (P.filter (C1.Adj a)).card + (Q.filter (C1.Adj a)).card := by
              rw [← hPQ_eq, filter_union, card_union_of_disjoint (Finset.disjoint_left.mpr fun r h1 h2 =>
                Finset.disjoint_left.mp hPQ (mem_filter.mp h1).1 (mem_filter.mp h2).1)]
            have hm := hA0maj a ha; omega
          have hremQ1 : ∑ x ∈ A0.erase a, (Q.filter (C1.Adj x)).card ≤ 1 := by
            have h1 := add_sum_erase A0 (fun x => (Q.filter (C1.Adj x)).card) ha; omega
          have hremP1 : ((P ×ˢ A0.erase a).filter fun e => ¬ C1.Adj e.1 e.2).card ≤ 1 := by
            have hprod : ((P ×ˢ A0.erase a).filter fun e => ¬ C1.Adj e.1 e.2).card =
                ∑ x ∈ A0.erase a, (P.filter fun p => ¬ C1.Adj p x).card := by
              rw [card_filter, Finset.sum_product_right]; exact sum_congr rfl fun x _ => (card_filter _ _).symm
            exact (hprod ▸ sum_le_sum fun x hx => hper_a x (erase_subset _ _ hx)).trans hremQ1
          have hex_p5 : ∃ p5 ∈ P, ∀ p ∈ P, p ≠ p5 → ∀ x ∈ A0.erase a, C1.Adj p x := by
            by_cases h0 : ((P ×ˢ A0.erase a).filter fun e => ¬ C1.Adj e.1 e.2).card = 0
            · obtain ⟨p5, hp5⟩ := card_pos.mp (by omega : 0 < P.card)
              exact ⟨p5, hp5, fun p hp _ x hx => by
                by_contra hn; have hm : (p, x) ∈ (P ×ˢ A0.erase a).filter fun e => ¬ C1.Adj e.1 e.2 :=
                  mem_filter.mpr ⟨mem_product.mpr ⟨hp, hx⟩, hn⟩
                rw [card_eq_zero.mp h0] at hm; exact notMem_empty _ hm⟩
            · obtain ⟨e, heEq⟩ := card_eq_one.mp (by omega : ((P ×ˢ A0.erase a).filter fun e => ¬ C1.Adj e.1 e.2).card = 1)
              have he := heEq.symm ▸ mem_singleton_self e
              exact ⟨e.1, (mem_product.mp (mem_filter.mp he).1).1, fun p hp hne x hx => by
                by_contra hn; have hm : (p, x) ∈ (P ×ˢ A0.erase a).filter fun e => ¬ C1.Adj e.1 e.2 :=
                  mem_filter.mpr ⟨mem_product.mpr ⟨hp, hx⟩, hn⟩
                rw [heEq, mem_singleton] at hm; exact hne (Prod.mk.inj hm).1⟩
          obtain ⟨p5, hp5, hfull5⟩ := hex_p5
          refine ⟨⟨p5, hp5, hfull5, ?_⟩, fun x hx => ⟨?_, ?_⟩⟩
          · have hm1 : ((A0.erase a).filter fun x => ¬ C1.Adj p5 x).card ≤ 1 :=
              (card_le_card_of_injOn (fun x => (p5, x))
                (fun x hx => mem_filter.mpr ⟨mem_product.mpr ⟨hp5, (mem_filter.mp hx).1⟩, (mem_filter.mp hx).2⟩)
                (fun _ _ _ _ h => (Prod.mk.inj h).2)).trans hremP1
            have hpart := Finset.card_filter_add_card_filter_not (s := A0.erase a) (p := C1.Adj p5)
            rw [card_erase_of_mem ha, hA0c] at hpart; omega
          · have hx1 : (P.filter fun p => ¬ C1.Adj p x).card ≤ 1 :=
              (hper_a x (erase_subset _ _ hx)).trans ((single_le_sum (fun _ _ => Nat.zero_le _) hx).trans hremQ1)
            have hpart := Finset.card_filter_add_card_filter_not (s := P) (p := fun p => C1.Adj p x)
            have hsym : (P.filter fun p => C1.Adj p x) = P.filter (C1.Adj x) := by
              ext p; simp only [mem_filter]; exact ⟨fun ⟨hp, h⟩ => ⟨hp, h.symm⟩, fun ⟨hp, h⟩ => ⟨hp, h.symm⟩⟩
            rw [hsym, hPc] at hpart; omega
          · have hxQ1 : (Q.filter (C1.Adj x)).card ≤ 1 := (single_le_sum (fun _ _ => Nat.zero_le _) hx).trans hremQ1
            have := hQ_r_b x (erase_subset _ _ hx); omega
        hboth_low := fun a ha hP1 _ => by
          have hsplit : (Rows.filter (C1.Adj a)).card = (P.filter (C1.Adj a)).card + (Q.filter (C1.Adj a)).card := by
            rw [← hPQ_eq, filter_union, card_union_of_disjoint (Finset.disjoint_left.mpr fun r h1 h2 =>
              Finset.disjoint_left.mp hPQ (mem_filter.mp h1).1 (mem_filter.mp h2).1)]
          have hQ4le : (Q.filter (C1.Adj a)).card ≤ 4 := (card_le_card (filter_subset _ _)).trans (by omega)
          have hQ4 : (Q.filter (C1.Adj a)).card = 4 := by have := hA0maj a ha; omega
          have hremQ0 : ∑ x ∈ A0.erase a, (Q.filter (C1.Adj x)).card = 0 := by
            have h1 := add_sum_erase A0 (fun x => (Q.filter (C1.Adj x)).card) ha; omega
          have hxQ0 : ∀ x ∈ A0.erase a, (Q.filter (C1.Adj x)).card = 0 := fun x hx =>
            Nat.eq_zero_of_le_zero ((single_le_sum (fun _ _ => Nat.zero_le _) hx).trans (le_of_eq hremQ0))
          refine ⟨fun p hp x hx => ?_, fun q hq x hx => ?_, fun q hq => ?_⟩
          · by_contra hn
            have hpos : 1 ≤ (P.filter fun r => ¬ C1.Adj r x).card := card_pos.mpr ⟨p, mem_filter.mpr ⟨hp, hn⟩⟩
            have := hper_a x (erase_subset _ _ hx); have := hxQ0 x hx; omega
          · exact (hcov13 q (sdiff_subset hq) x (hA0sub (erase_subset _ _ hx))).resolve_left fun hC1 => by
              have hpos : 1 ≤ (Q.filter (C1.Adj x)).card := card_pos.mpr ⟨q, mem_filter.mpr ⟨hq, hC1.symm⟩⟩
              have := hxQ0 x hx; omega
          · have hQeq : Q.filter (C1.Adj a) = Q := eq_of_subset_of_card_le (filter_subset _ _) (by omega)
            exact (mem_filter.mp (hQeq.symm ▸ hq)).2.symm
        hp_reg := Or.inr (Or.inr hom4)
      }⟩
  let MR := Y13.filter fun y => 5 ≤ (Rows.filter (R.Adj y)).card
  let MB := Y13.filter fun y => 5 ≤ (Rows.filter (B.Adj y)).card
  have hdisjRB : Disjoint MR MB := Finset.disjoint_left.mpr fun y h1 h2 => by
    have := hsum9 y (mem_filter.mp h1).1; have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
  have hun : MR ∪ MB = Y13 := by
    ext y; simp only [MR, MB, mem_union, mem_filter]
    exact ⟨fun h => h.elim And.left And.left, fun hy => by
      have := hsum9 y hy; by_cases h5 : 5 ≤ (Rows.filter (R.Adj y)).card; exact Or.inl ⟨hy, h5⟩; exact Or.inr ⟨hy, by omega⟩⟩
  have hsum : MR.card + MB.card = 13 := by rw [← card_union_of_disjoint hdisjRB, hun, hY13c]
  by_cases hMR7 : 7 ≤ MR.card
  · obtain ⟨A0, hA0s, hA0c⟩ := exists_subset_card_eq hMR7
    rcases h_from_maj R B hRB hcross13 hnoR hnoB ⟨A0, hA0s.trans (filter_subset _ _), hA0c, fun a ha => (mem_filter.mp (hA0s ha)).2⟩ with h1 | h2 | h3
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl h3))
  · obtain ⟨A0, hA0s, hA0c⟩ := exists_subset_card_eq (by omega : 7 ≤ MB.card)
    rcases h_from_maj B R hRB.symm (fun r hr y hy => (hcross13 r hr y hy).symm) hnoB hnoR
        ⟨A0, hA0s.trans (filter_subset _ _), hA0c, fun a ha => (mem_filter.mp (hA0s ha)).2⟩ with h1 | h2 | h3
    · exact Or.inr (Or.inl h1)
    · exact Or.inl h2
    · exact Or.inr (Or.inr (Or.inr h3))

end AnchorConstruction

/-! ## Section 3: Large-Set Closures (§6.3 and §6.7) -/

section LargeSetClosures

variable {V : Type*} [DecidableEq V]

/-- **§6.3 Intact Large-Set Closure (`|H_int| >= 9`):**
    Given a `OneHoleAnchor` and the intact two-way set `H = (Y.erase z).filter (r >= 2 ∧ b >= 2)`,
    if `9 <= H.card` and `edgeCountIn G Y <= 56`, then `cycleGraph 12 ⊑ R ∨ cycleGraph 12 ⊑ B`
    (so assuming `¬ C_12 ⊑ R` and `¬ C_12 ⊑ B` yields `False`). -/
private lemma oh_large_intact_ge9 {R B G : SimpleGraph V}
    (hRB : Disjoint R B) (hRG : Disjoint R G) (hBG : Disjoint B G)
    (hcov : ∀ u v : V, u ≠ v → R.Adj u v ∨ B.Adj u v ∨ G.Adj u v)
    {Rows Y : Finset V} (_hRows : Rows.card = 9) (hY : Y.card = 14) (hdisj : Disjoint Rows Y)
    {f0 z : V} (_hz : z ∈ Y)
    (hcross13 : ∀ r ∈ Rows, ∀ y ∈ Y.erase z, R.Adj r y ∨ B.Adj r y)
    (hG : edgeCountIn G Y ≤ 56)
    (hnoR : ¬ (cycleGraph 12 ⊑ R)) (hnoB : ¬ (cycleGraph 12 ⊑ B))
    (anc : OneHoleAnchor R B Rows Y f0 z)
    (hH9 : 9 ≤ ((Y.erase z).filter fun y =>
      2 ≤ (anc.P.filter (R.Adj y)).card ∧ 2 ≤ (anc.Q.filter (B.Adj y)).card).card) :
    False := by
  let P := anc.P; let Q := anc.Q; let A := anc.A
  let H : Finset V := (Y.erase z).filter fun y =>
    2 ≤ (P.filter (R.Adj y)).card ∧ 2 ≤ (Q.filter (B.Adj y)).card
  have hH9' : 9 ≤ H.card := hH9
  have hPc : P.card = 5 := anc.hPc
  have hQc : Q.card = 4 := anc.hQc
  have hHsub13 : H ⊆ Y.erase z := filter_subset _ _
  have hHsubY : H ⊆ Y := hHsub13.trans (erase_subset _ _)
  have hPH_disj : Disjoint P H := Disjoint.mono anc.hPsub hHsubY hdisj
  have hQH_disj : Disjoint Q H := Disjoint.mono anc.hQsub hHsubY hdisj
  have hHdegP : ∀ h ∈ H, 2 ≤ (P.filter (R.Adj h)).card := fun h hh => (mem_filter.mp hh).2.1
  have hHdegQ : ∀ h ∈ H, 2 ≤ (Q.filter (B.Adj h)).card := fun h hh => (mem_filter.mp hh).2.2
  have hPH : ∀ p ∈ P, ∀ h ∈ H, R.Adj p h ∨ B.Adj p h := fun p hp h hh =>
    hcross13 p (anc.hPsub hp) h (hHsub13 hh)
  -- Helper: two distinct vertices `u, v ∈ Y` with `r(u), r(v) >= 2` cannot share a red neighbor `q ∈ Q`!
  have hno_share_Q_R : ∀ u ∈ Y, ∀ v ∈ Y, u ≠ v →
      2 ≤ (P.filter (R.Adj u)).card → 2 ≤ (P.filter (R.Adj v)).card →
      ∀ q ∈ Q, ¬ (R.Adj q u ∧ R.Adj q v) := fun u hu v hv huv hru hrv q hq ⟨hqu, hqv⟩ => by
    obtain ⟨p1, hp1F⟩ := card_pos.mp (by omega : 0 < (P.filter (R.Adj u)).card)
    have hp1P : p1 ∈ P := (mem_filter.mp hp1F).1; have hRp1u : R.Adj p1 u := (mem_filter.mp hp1F).2.symm
    have hrem2 : 0 < ((P.filter (R.Adj v)).erase p1).card := by
      have := oh_card_erase_ge (P.filter (R.Adj v)) p1; omega
    obtain ⟨p2, hp2E⟩ := card_pos.mp hrem2
    have hp2P : p2 ∈ P := (mem_filter.mp (erase_subset _ _ hp2E)).1
    have hRp2v : R.Adj p2 v := (mem_filter.mp (erase_subset _ _ hp2E)).2.symm
    have hp12 : p1 ≠ p2 := (mem_erase.mp hp2E).1.symm
    have hten := anc.hten hu hv huv hp1P hp2P hp12 hRp1u hRp2v
    have hdisj_PL : Disjoint P (insert u (insert v A)) :=
      Disjoint.mono anc.hPsub (insert_subset hu (insert_subset hv (anc.hAsub.trans (erase_subset _ _)))) hdisj
    have hqP : q ∉ P := Finset.disjoint_right.mp anc.hPQ hq
    have hqL : q ∉ insert u (insert v A) :=
      Finset.disjoint_left.mp (Disjoint.mono anc.hQsub (insert_subset hu (insert_subset hv (anc.hAsub.trans (erase_subset _ _)))) hdisj) hq
    exact hnoR (bipPath5_with_apex_c12 (mem_insert_self _ _) (mem_insert_of_mem (mem_insert_self _ _))
      hdisj_PL hqP hqL hten hqu hqv)
  -- Every `q ∈ Q` misses `<= 1` of `H` in `B`!
  have hQmiss : ∀ q ∈ Q, (H.filter fun h => ¬ B.Adj q h).card ≤ 1 := fun q hq => by
    by_contra hgt1
    obtain ⟨h1, hh1F, h2, hh2F, hh12⟩ := one_lt_card.mp (by omega : 1 < (H.filter fun h => ¬ B.Adj q h).card)
    have hh1 := (mem_filter.mp hh1F).1; have hh2 := (mem_filter.mp hh2F).1
    have hRq1 : R.Adj q h1 := (hcross13 q (anc.hQsub hq) h1 (hHsub13 hh1)).resolve_right (mem_filter.mp hh1F).2
    have hRq2 : R.Adj q h2 := (hcross13 q (anc.hQsub hq) h2 (hHsub13 hh2)).resolve_right (mem_filter.mp hh2F).2
    exact hno_share_Q_R h1 (hHsubY hh1) h2 (hHsubY hh2) hh12 (hHdegP h1 hh1) (hHdegP h2 hh2) q hq ⟨hRq1, hRq2⟩
  -- Every `p ∈ P` has `>= 3` red neighbors in `H`!
  have hPdegR : ∀ p ∈ P, 3 ≤ (H.filter (R.Adj p)).card := fun p hp => by
    by_cases hsubA : A ⊆ H
    · exact (anc.hPdeg3 p hp).trans (card_le_card fun a ha => mem_filter.mpr ⟨hsubA (mem_filter.mp ha).1, (mem_filter.mp ha).2⟩)
    · rw [subset_iff] at hsubA; push Not at hsubA
      obtain ⟨a0, ha0A, ha0notH⟩ := hsubA
      have hlow : (anc.P.filter (R.Adj a0)).card = 1 ∨ (anc.Q.filter (B.Adj a0)).card ≤ 1 := by
        have h1 := anc.hAdeg1 a0 ha0A
        by_contra hnot; push Not at hnot
        exact ha0notH (mem_filter.mpr ⟨anc.hAsub ha0A, by change 2 ≤ (anc.P.filter (R.Adj a0)).card; omega, by change 2 ≤ (anc.Q.filter (B.Adj a0)).card; omega⟩)
      obtain ⟨⟨p5, hp5P, hfull5, hp5_3⟩, hall4⟩ := anc.hlow_unique a0 ha0A hlow
      have hA'subH : A.erase a0 ⊆ H := fun x hx => by
        have h4 := hall4 x hx
        exact mem_filter.mpr ⟨anc.hAsub (erase_subset _ _ hx), by change 2 ≤ (anc.P.filter (R.Adj x)).card; omega, by change 2 ≤ (anc.Q.filter (B.Adj x)).card; omega⟩
      by_cases e : p = p5
      · rw [e]; exact hp5_3.trans (card_le_card fun x hx => mem_filter.mpr ⟨hA'subH (mem_filter.mp hx).1, (mem_filter.mp hx).2⟩)
      · have hA'c : (A.erase a0).card = 6 := by rw [card_erase_of_mem ha0A, anc.hAc]
        have hsub : A.erase a0 ⊆ H.filter (R.Adj p) := fun x hx => mem_filter.mpr ⟨hA'subH hx, hfull5 p hp e x hx⟩
        have := card_le_card hsub; omega
  let T : Finset V := Y \ H
  have hHT_disj : Disjoint H T := disjoint_sdiff_self_right
  have hHT_un : H ∪ T = Y := union_sdiff_of_subset hHsubY
  have hHT_sum : H.card + T.card = 14 := by rw [← card_union_of_disjoint hHT_disj, hHT_un, hY]
  have hTle5 : T.card ≤ 5 := by omega
  -- Every `x ∈ T` sends `<= 1` red link to `H`!
  have hR_out : ∀ x ∈ T, (H.filter (R.Adj x)).card ≤ 1 := fun x hx =>
    red_outside_deg_le_one_on_H hRB anc.hPc anc.hQc (by omega) anc.hPQ hPH_disj hQH_disj hPH hQmiss hHdegQ hPdegR hHdegP
      hnoR hnoB (Finset.disjoint_right.mp (Disjoint.mono_left anc.hPsub hdisj) (sdiff_subset hx)) (mem_sdiff.mp hx).2
  -- Total red+blue edges in `Y` is `>= 35`!
  have hRB_Y_ge35 : 35 ≤ edgeCountIn R Y + edgeCountIn B Y := by
    have hsum := oh_three_color_edge_sum hRB hRG hBG (S := Y) fun x _ y _ hxy => hcov x y hxy
    rw [hY] at hsum; omega
  have hR_split : edgeCountIn R Y = edgeCountIn R H + edgeCountIn R T + crossEdges R H T := by
    rw [← hHT_un]; exact edgeCountIn_union_disjoint R hHT_disj
  have hB_split : edgeCountIn B Y = edgeCountIn B H + edgeCountIn B T + crossEdges B H T := by
    rw [← hHT_un]; exact edgeCountIn_union_disjoint B hHT_disj
  have hcrossR_le : crossEdges R H T ≤ T.card := by
    rw [crossEdges_comm, crossEdges_eq_sum_degIn]
    exact (sum_le_sum fun x hx => hR_out x hx).trans (by rw [sum_const, smul_eq_mul, mul_one])
  have hRB_T_le : 2 * (edgeCountIn R T + edgeCountIn B T) ≤ T.card * (T.card - 1) := by
    have hsum := oh_three_color_edge_sum hRB hRG hBG (S := T) fun x _ y _ hxy => hcov x y hxy
    omega
  have hB_int_le : edgeCountIn B H ≤ H.card :=
    blue_internal_le_card anc.hQc (by omega) hQH_disj hQmiss hHdegQ hnoB
  have hR_int_le3 : edgeCountIn R H ≤ 3 :=
    red_internal_le_3 hRB anc.hPc anc.hQc (by omega) anc.hPQ hPH_disj hQH_disj hPH hQmiss hHdegQ hPdegR hHdegP hnoR hnoB
  -- Helper: bound `T.card * (T.card - 1) <= 20` since `T.card <= 5`!
  have hT_sq : T.card * (T.card - 1) ≤ 20 := by
    have h1 : T.card - 1 ≤ 4 := by omega
    exact Nat.mul_le_mul hTle5 h1
  -- Split on max blue degree from `T` into `H`!
  by_cases hex4 : ∃ x0 ∈ T, 4 ≤ (H.filter (B.Adj x0)).card
  · obtain ⟨x0, hx0T, hx0_4⟩ := hex4
    have hx0P : x0 ∉ P := Finset.disjoint_right.mp (Disjoint.mono_left anc.hPsub hdisj) (sdiff_subset hx0T)
    have hx0Q : x0 ∉ Q := Finset.disjoint_right.mp (Disjoint.mono_left anc.hQsub hdisj) (sdiff_subset hx0T)
    have hx0H : x0 ∉ H := (mem_sdiff.mp hx0T).2
    have hB1 : edgeCountIn B H ≤ 1 := (blue_deg3_and_4_internal anc.hQc (by omega) hQH_disj hQmiss hHdegQ hnoB hx0Q hx0H).2 hx0_4
    have hR1 : edgeCountIn R H ≤ 1 := red_internal_le_1_of_outside_blue2 hRB anc.hPc anc.hQc (by omega) anc.hPQ hPH_disj hQH_disj
      hPH hQmiss hHdegQ hHdegP hnoR hnoB hx0P hx0Q hx0H (by omega)
    have hother1 : ∀ x ∈ T.erase x0, (H.filter (B.Adj x)).card ≤ 1 := fun x hx => by
      by_contra hge2
      have hxT := erase_subset _ _ hx
      have h2 := (blue_two_outside_deg2 anc.hQc (by omega) hQH_disj hQmiss hHdegQ hnoB (mem_erase.mp hx).1.symm
        hx0Q hx0H (Finset.disjoint_right.mp (Disjoint.mono_left anc.hQsub hdisj) (sdiff_subset hxT)) (mem_sdiff.mp hxT).2
        (by omega) (by omega)).2
      omega
    have hcrossB : crossEdges B H T ≤ H.card + (T.card - 1) := by
      rw [crossEdges_comm, crossEdges_eq_sum_degIn, ← add_sum_erase T _ hx0T]
      have hx0le : degIn B H x0 ≤ H.card := card_le_card (filter_subset _ _)
      have hrem : ∑ x ∈ T.erase x0, degIn B H x ≤ (T.erase x0).card :=
        (sum_le_sum fun x hx => hother1 x hx).trans (by rw [sum_const, smul_eq_mul, mul_one])
      rw [card_erase_of_mem hx0T] at hrem; omega
    omega
  · by_cases hex3 : ∃ x0 ∈ T, 3 ≤ (H.filter (B.Adj x0)).card
    · obtain ⟨x0, hx0T, hx0_3⟩ := hex3
      push Not at hex4
      have hx0_eq3 : (H.filter (B.Adj x0)).card = 3 := by have := hex4 x0 hx0T; omega
      have hx0P : x0 ∉ P := Finset.disjoint_right.mp (Disjoint.mono_left anc.hPsub hdisj) (sdiff_subset hx0T)
      have hx0Q : x0 ∉ Q := Finset.disjoint_right.mp (Disjoint.mono_left anc.hQsub hdisj) (sdiff_subset hx0T)
      have hx0H : x0 ∉ H := (mem_sdiff.mp hx0T).2
      have hB3 : edgeCountIn B H ≤ 3 := (blue_deg3_and_4_internal anc.hQc (by omega) hQH_disj hQmiss hHdegQ hnoB hx0Q hx0H).1 hx0_3
      have hR1 : edgeCountIn R H ≤ 1 := red_internal_le_1_of_outside_blue2 hRB anc.hPc anc.hQc (by omega) anc.hPQ hPH_disj hQH_disj
        hPH hQmiss hHdegQ hHdegP hnoR hnoB hx0P hx0Q hx0H (by omega)
      have hother1 : ∀ x ∈ T.erase x0, (H.filter (B.Adj x)).card ≤ 1 := fun x hx => by
        by_contra hge2
        have hxT := erase_subset _ _ hx
        have h2 := (blue_two_outside_deg2 anc.hQc (by omega) hQH_disj hQmiss hHdegQ hnoB (mem_erase.mp hx).1.symm
          hx0Q hx0H (Finset.disjoint_right.mp (Disjoint.mono_left anc.hQsub hdisj) (sdiff_subset hxT)) (mem_sdiff.mp hxT).2
          (by omega) (by omega)).2
        omega
      have hcrossB : crossEdges B H T ≤ 3 + (T.card - 1) := by
        rw [crossEdges_comm, crossEdges_eq_sum_degIn, ← add_sum_erase T _ hx0T]
        have hrem : ∑ x ∈ T.erase x0, degIn B H x ≤ (T.erase x0).card :=
          (sum_le_sum (g := fun _ => 1) fun x hx => hother1 x hx).trans (by rw [sum_const, smul_eq_mul, mul_one])
        rw [card_erase_of_mem hx0T] at hrem
        have hx0d : degIn B H x0 = 3 := hx0_eq3
        omega
      omega
    · by_cases hex2 : ∃ x0 ∈ T, 2 ≤ (H.filter (B.Adj x0)).card
      · obtain ⟨x0, hx0T, hx0_2⟩ := hex2
        push Not at hex3
        have hR1 : edgeCountIn R H ≤ 1 := red_internal_le_1_of_outside_blue2 hRB anc.hPc anc.hQc (by omega) anc.hPQ hPH_disj hQH_disj
          hPH hQmiss hHdegQ hHdegP hnoR hnoB
          (Finset.disjoint_right.mp (Disjoint.mono_left anc.hPsub hdisj) (sdiff_subset hx0T))
          (Finset.disjoint_right.mp (Disjoint.mono_left anc.hQsub hdisj) (sdiff_subset hx0T))
          (mem_sdiff.mp hx0T).2 hx0_2
        -- Let `T_lowR := (T.erase z).filter (r <= 1)`: `|T \ T_lowR| <= 2` and `<= 1` vertex of `T_lowR` has blue deg `>= 2`!
        let T_lowR : Finset V := (T.erase z).filter fun x => (P.filter (R.Adj x)).card ≤ 1
        have hT_lowR_sub : T_lowR ⊆ T := (filter_subset _ _).trans (erase_subset _ _)
        have hTexc_le2 : (T \ T_lowR).card ≤ 2 := by
          have hsub : T \ T_lowR ⊆ insert z ((T.erase z).filter fun x => 2 ≤ (P.filter (R.Adj x)).card) := fun x hx => by
            have hxT := (mem_sdiff.mp hx).1; have hnot := (mem_sdiff.mp hx).2
            by_cases hxz : x = z
            · exact hxz ▸ mem_insert_self _ _
            · refine mem_insert_of_mem (mem_filter.mpr ⟨mem_erase.mpr ⟨hxz, hxT⟩, ?_⟩)
              by_contra hle1; exact hnot (mem_filter.mpr ⟨mem_erase.mpr ⟨hxz, hxT⟩, by omega⟩)
          have hhigh_le1 : ((T.erase z).filter fun x => 2 ≤ (P.filter (R.Adj x)).card).card ≤ 1 := by
            by_contra hgt1
            obtain ⟨u1, hu1F, u2, hu2F, hu12⟩ := one_lt_card.mp (by omega : 1 < ((T.erase z).filter fun x => 2 ≤ (P.filter (R.Adj x)).card).card)
            have hu1E := (mem_filter.mp hu1F).1; have hu2E := (mem_filter.mp hu2F).1
            have hu1_13 : u1 ∈ Y.erase z := mem_erase.mpr ⟨(mem_erase.mp hu1E).1, sdiff_subset (erase_subset _ _ hu1E)⟩
            have hu2_13 : u2 ∈ Y.erase z := mem_erase.mpr ⟨(mem_erase.mp hu2E).1, sdiff_subset (erase_subset _ _ hu2E)⟩
            have hu1_b1 : (Q.filter (B.Adj u1)).card ≤ 1 := by
              by_contra hge2; exact (mem_sdiff.mp (erase_subset _ _ hu1E)).2 (mem_filter.mpr ⟨hu1_13, (mem_filter.mp hu1F).2, by omega⟩)
            have hu2_b1 : (Q.filter (B.Adj u2)).card ≤ 1 := by
              by_contra hge2; exact (mem_sdiff.mp (erase_subset _ _ hu2E)).2 (mem_filter.mpr ⟨hu2_13, (mem_filter.mp hu2F).2, by omega⟩)
            have hQ_r3 : ∀ u ∈ Y.erase z, (Q.filter (B.Adj u)).card ≤ 1 → 3 ≤ (Q.filter (R.Adj u)).card := fun u hu13 hb1 => by
              have hpart := Finset.card_filter_add_card_filter_not (s := Q) (p := B.Adj u)
              have hsubR : Q.filter (fun q => ¬ B.Adj u q) ⊆ Q.filter (R.Adj u) := fun q hq =>
                mem_filter.mpr ⟨(mem_filter.mp hq).1, ((hcross13 q (anc.hQsub (mem_filter.mp hq).1) u hu13).resolve_right (fun h => (mem_filter.mp hq).2 h.symm)).symm⟩
              have := card_le_card hsubR; rw [anc.hQc] at hpart; omega
            have hr1 := hQ_r3 u1 hu1_13 hu1_b1; have hr2 := hQ_r3 u2 hu2_13 hu2_b1
            have hinter : 0 < (Q.filter (R.Adj u1) ∩ Q.filter (R.Adj u2)).card := by
              have hu := card_union_add_card_inter (Q.filter (R.Adj u1)) (Q.filter (R.Adj u2))
              have hle : (Q.filter (R.Adj u1) ∪ Q.filter (R.Adj u2)).card ≤ Q.card :=
                card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
              omega
            obtain ⟨q, hq⟩ := card_pos.mp hinter
            exact hno_share_Q_R u1 (erase_subset _ _ hu1_13) u2 (erase_subset _ _ hu2_13) hu12
              (mem_filter.mp hu1F).2 (mem_filter.mp hu2F).2 q (mem_filter.mp (mem_inter.mp hq).1).1
              ⟨(mem_filter.mp (mem_inter.mp hq).1).2.symm, (mem_filter.mp (mem_inter.mp hq).2).2.symm⟩
          exact (card_le_card hsub).trans ((card_insert_le _ _).trans (by omega))
        have hshare_low : ∀ x1 ∈ T_lowR, ∀ x2 ∈ T_lowR, x1 ≠ x2 →
            ∃ p : V, p ∉ Q ∧ p ∉ H ∧ p ∉ T_lowR ∧ B.Adj p x1 ∧ B.Adj p x2 := fun x1 hx1 x2 hx2 _ => by
          have hb4 : ∀ x ∈ T_lowR, 4 ≤ (P.filter (B.Adj x)).card := fun x hx => by
            have hx13 : x ∈ Y.erase z := mem_erase.mpr ⟨(mem_erase.mp (mem_filter.mp hx).1).1, sdiff_subset (erase_subset _ _ (mem_filter.mp hx).1)⟩
            have hpart := Finset.card_filter_add_card_filter_not (s := P) (p := R.Adj x)
            have hsubB : P.filter (fun p => ¬ R.Adj x p) ⊆ P.filter (B.Adj x) := fun p hp =>
              mem_filter.mpr ⟨(mem_filter.mp hp).1, ((hcross13 p (anc.hPsub (mem_filter.mp hp).1) x hx13).resolve_left (fun h => (mem_filter.mp hp).2 h.symm)).symm⟩
            have := card_le_card hsubB; have := (mem_filter.mp hx).2; rw [anc.hPc] at hpart; omega
          have h1 := hb4 x1 hx1; have h2 := hb4 x2 hx2
          have hinter : 0 < (P.filter (B.Adj x1) ∩ P.filter (B.Adj x2)).card := by
            have hu := card_union_add_card_inter (P.filter (B.Adj x1)) (P.filter (B.Adj x2))
            have hle : (P.filter (B.Adj x1) ∪ P.filter (B.Adj x2)).card ≤ P.card :=
              card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
            omega
          obtain ⟨p, hp⟩ := card_pos.mp hinter
          have hpP := (mem_filter.mp (mem_inter.mp hp).1).1
          exact ⟨p, Finset.disjoint_left.mp anc.hPQ hpP, Finset.disjoint_left.mp hPH_disj hpP,
            Finset.disjoint_left.mp (Disjoint.mono anc.hPsub (hT_lowR_sub.trans sdiff_subset) hdisj) hpP,
            (mem_filter.mp (mem_inter.mp hp).1).2.symm, (mem_filter.mp (mem_inter.mp hp).2).2.symm⟩
        let T2 : Finset V := T.filter fun x => 2 ≤ (H.filter (B.Adj x)).card
        have hT2_low_le1 : (T2 ∩ T_lowR).card ≤ 1 := by
          by_contra hgt1
          obtain ⟨x1, hx1I, x2, hx2I, hx12⟩ := one_lt_card.mp (by omega : 1 < (T2 ∩ T_lowR).card)
          have hd1 := (mem_filter.mp (mem_inter.mp hx1I).1).2
          have hd2 := (mem_filter.mp (mem_inter.mp hx2I).1).2
          obtain ⟨h1, hh1F⟩ := card_pos.mp (by omega : 0 < (H.filter (B.Adj x1)).card)
          obtain ⟨h2, hh2E⟩ := card_pos.mp (by have := oh_card_erase_ge (H.filter (B.Adj x2)) h1; omega : 0 < ((H.filter (B.Adj x2)).erase h1).card)
          exact blue_cross_no_two_disjoint anc.hQc (by omega) hQH_disj (Disjoint.mono_right hT_lowR_sub hHT_disj)
            (Disjoint.mono anc.hQsub (hT_lowR_sub.trans sdiff_subset) hdisj) hQmiss hHdegQ hshare_low hnoB
            (mem_filter.mp hh1F).1 (mem_filter.mp (erase_subset _ _ hh2E)).1 (mem_erase.mp hh2E).1.symm
            (mem_inter.mp hx1I).2 (mem_inter.mp hx2I).2 hx12 (mem_filter.mp hh1F).2.symm (mem_filter.mp (erase_subset _ _ hh2E)).2.symm
        have hT2_le3 : T2.card ≤ 3 := by
          have hpart := card_sdiff_add_card_inter T2 T_lowR
          have hsub : T2 \ T_lowR ⊆ T \ T_lowR := sdiff_subset_sdiff (filter_subset _ _) Subset.rfl
          have := card_le_card hsub; omega
        have hcrossB : crossEdges B H T ≤ T.card + 3 := by
          rw [crossEdges_comm, crossEdges_eq_sum_degIn]
          have hsplit : ∑ x ∈ T, degIn B H x = ∑ x ∈ T2, degIn B H x + ∑ x ∈ T \ T2, degIn B H x := by
            rw [← sum_union disjoint_sdiff_self_right, union_sdiff_of_subset (filter_subset _ _)]
          have h1 : ∑ x ∈ T2, degIn B H x ≤ 2 * T2.card :=
            (sum_le_sum (g := fun _ => 2) fun x hx => by have := hex3 x (filter_subset _ _ hx); unfold degIn; omega).trans
              (by rw [sum_const, smul_eq_mul]; omega)
          have h2 : ∑ x ∈ T \ T2, degIn B H x ≤ (T \ T2).card :=
            (sum_le_sum (g := fun _ => 1) fun x hx => by
              have hnot := (mem_sdiff.mp hx).2; simp only [T2, mem_filter, not_and] at hnot
              have := hnot (mem_sdiff.mp hx).1; unfold degIn; omega).trans (by rw [sum_const, smul_eq_mul, mul_one])
          have hsd := card_sdiff_add_card_eq_card (filter_subset _ _ : T2 ⊆ T)
          change (T \ T2).card + T2.card = T.card at hsd
          omega
        omega
      · -- Every `x ∈ T` has `deg_B(x, H) <= 1`!
        push Not at hex2
        have hcrossB : crossEdges B H T ≤ T.card := by
          rw [crossEdges_comm, crossEdges_eq_sum_degIn]
          exact (sum_le_sum (g := fun _ => 1) fun x hx => by have := hex2 x hx; unfold degIn; omega).trans (by rw [sum_const, smul_eq_mul, mul_one])
        omega

/-- **§6.7 `8 × 6` Green Bipartite Closure:**
    On disjoint `H` (`|H| = 8`) and `T` (`|T| = 6`), if total non-`G` edges in `H × T` is `<= 14`,
    and either every `x ∈ T` misses `<= 3` of `H` in `G` OR one `x0 ∈ T` misses `<= 4` while every
    other `x ∈ T.erase x0` misses `<= 2`, then `cycleGraph 12 ⊑ G`. -/
private lemma oh_green_8x6_closure {G : SimpleGraph V} {H T : Finset V}
    (hH : H.card = 8) (hT : T.card = 6) (hdisj : Disjoint H T)
    (hmiss14 : ((H ×ˢ T).filter fun e => ¬ G.Adj e.1 e.2).card ≤ 14)
    (hcap : (∀ x ∈ T, (H.filter fun h => ¬ G.Adj h x).card ≤ 3) ∨
      (∃ x0 ∈ T, (H.filter fun h => ¬ G.Adj h x0).card ≤ 4 ∧
        ∀ x ∈ T, x ≠ x0 → (H.filter fun h => ¬ G.Adj h x).card ≤ 2)) :
    cycleGraph 12 ⊑ G := by
  let mH : V → ℕ := fun h => (T.filter fun x => ¬ G.Adj h x).card
  have hsum_mH : ∑ h ∈ H, mH h ≤ 14 := by
    have hEq : ∑ h ∈ H, mH h = ((H ×ˢ T).filter fun e => ¬ G.Adj e.1 e.2).card := by
      symm; rw [card_filter, Finset.sum_product]; exact sum_congr rfl fun h _ => (card_filter _ _).symm
    omega
  -- Delete two rows `h1, h2 ∈ H` maximizing `mH`!
  obtain ⟨h1, hh1H, hh1_max⟩ := exists_max_image H mH (card_pos.mp (by omega))
  have hH1_pos : 0 < (H.erase h1).card := by rw [card_erase_of_mem hh1H, hH]; omega
  obtain ⟨h2, hh2E, hh2_max⟩ := exists_max_image (H.erase h1) mH (card_pos.mp hH1_pos)
  have hh2H : h2 ∈ H := erase_subset _ _ hh2E
  have hh12 : h1 ≠ h2 := (mem_erase.mp hh2E).1.symm
  let H6 : Finset V := (H.erase h1).erase h2
  have hH6c : H6.card = 6 := by rw [card_erase_of_mem hh2E, card_erase_of_mem hh1H, hH]
  have hH6sub : H6 ⊆ H := (erase_subset _ _).trans (erase_subset _ _)
  have hH6T_disj : Disjoint H6 T := Disjoint.mono_left hH6sub hdisj
  have hH6_le_max : ∀ h ∈ H6, mH h ≤ mH h1 ∧ mH h ≤ mH h2 := fun h hh =>
    ⟨hh1_max h (hH6sub hh), hh2_max h (erase_subset _ _ hh)⟩
  have hsum_split : mH h1 + mH h2 + ∑ h ∈ H6, mH h = ∑ h ∈ H, mH h := by
    dsimp only [H6]; rw [← add_sum_erase H mH hh1H, ← add_sum_erase (H.erase h1) mH hh2E]; omega
  by_contra hnoG
  have hno6 : ¬ HasBipCycle (fun (h : H6) (x : T) => G.Adj h.1 x.1) 6 := fun hc =>
    hnoG (bip_cycle_to_cycleGraph (by decide) hH6T_disj hc)
  have hcardH6 : Fintype.card H6 = 6 := by rw [Fintype.card_coe, hH6c]
  have hcardT : Fintype.card T = 6 := by rw [Fintype.card_coe, hT]
  obtain ⟨K, hsub, hnoK, hcl⟩ := exists_maximal_bip_no_cycle (by decide) hcardH6 hcardT
    (fun (h : H6) (x : T) => G.Adj h.1 x.1) hno6
  let kT : T → ℕ := fun x => (univ.filter fun h : H6 => ¬ K h x).card
  let kH : H6 → ℕ := fun h => (univ.filter fun x : T => ¬ K h x).card
  have hk_sum_ge6 : ∀ (h : H6) (x : T), ¬ K h x → 6 ≤ kH h + kT x := fun h x hnot => by
    have h1 := Finset.card_filter_add_card_filter_not (s := (univ : Finset T)) (p := K h)
    have h2 := Finset.card_filter_add_card_filter_not (s := (univ : Finset H6)) (p := fun h' => K h' x)
    rw [card_univ, hcardT] at h1; rw [card_univ, hcardH6] at h2
    have h3 := hcl h x hnot
    change _ + kH h = 6 at h1; change _ + kT x = 6 at h2; omega
  have hkH_le : ∀ h : H6, kH h ≤ mH h.1 := fun h =>
    card_le_card_of_injOn Subtype.val (fun x hx => mem_filter.mpr ⟨x.2, fun hG => (mem_filter.mp hx).2 (hsub h x hG)⟩)
      (fun _ _ _ _ heq => Subtype.ext heq)
  have hkT_le : ∀ x : T, kT x ≤ (H.filter fun h => ¬ G.Adj h x.1).card := fun x =>
    card_le_card_of_injOn Subtype.val (fun h hh => mem_filter.mpr ⟨hH6sub h.2, fun hG => (mem_filter.mp hh).2 (hsub h x hG)⟩)
      (fun _ _ _ _ heq => Subtype.ext heq)
  -- Step 1: No `x : T` has `1 <= kT x <= 3` (because `(j + 2) * (6 - j) >= 15 > 14`)!
  have hno_123 : ∀ x : T, ¬ (1 ≤ kT x ∧ kT x ≤ 3) := fun x ⟨hge1, hle3⟩ => by
    let S : Finset H6 := univ.filter fun h : H6 => ¬ K h x
    have hSc : S.card = kT x := rfl
    let S_V : Finset V := S.image Subtype.val
    have hSVc : S_V.card = kT x := by rw [card_image_of_injective _ Subtype.val_injective, hSc]
    have hSVsub : S_V ⊆ H6 := fun v hv => by obtain ⟨h, _, rfl⟩ := mem_image.mp hv; exact h.2
    have hSV_lb : ∀ v ∈ S_V, 6 - kT x ≤ mH v := fun v hv => by
      obtain ⟨h, hhS, rfl⟩ := mem_image.mp hv
      have h6 := hk_sum_ge6 h x (mem_filter.mp hhS).2
      have hle := hkH_le h; omega
    obtain ⟨v0, hv0⟩ := card_pos.mp (by omega : 0 < S_V.card)
    have hm0 := hSV_lb v0 hv0
    have hmax := hH6_le_max v0 (hSVsub hv0)
    have hsum_SV : S_V.card * (6 - kT x) ≤ ∑ h ∈ H6, mH h :=
      calc S_V.card * (6 - kT x) = ∑ _v ∈ S_V, (6 - kT x) := by rw [sum_const, smul_eq_mul]
        _ ≤ ∑ v ∈ S_V, mH v := sum_le_sum hSV_lb
        _ ≤ ∑ h ∈ H6, mH h := sum_le_sum_of_subset hSVsub
    have htot : (kT x + 2) * (6 - kT x) ≤ 14 := by
      have : (kT x + 2) * (6 - kT x) = kT x * (6 - kT x) + (6 - kT x) + (6 - kT x) := by ring
      rw [hSVc] at hsum_SV; omega
    interval_cases hk : kT x <;> omega
  -- Step 2: Therefore `K` is COMPLETE!
  exact hnoK (bip_ham_complete (by decide) hcardH6 hcardT fun h x => by
    by_contra hnot
    have hkx_pos : 1 ≤ kT x := card_pos.mpr ⟨h, mem_filter.mpr ⟨mem_univ _, hnot⟩⟩
    rcases hcap with hall3 | ⟨x0, hx0T, hx0_4, hother2⟩
    · have := hkT_le x; have := hall3 x.1 x.2; exact hno_123 x ⟨hkx_pos, by omega⟩
    · have hx_eq0 : x.1 = x0 := by
        by_contra hne
        have := hkT_le x; have := hother2 x.1 x.2 hne; exact hno_123 x ⟨hkx_pos, by omega⟩
      -- Every `y : T` with `y.1 ≠ x0` has `kT y = 0` (since `kT y <= 2`), so `K h y` holds!
      -- Thus `kH h <= 1`, contradicting `6 <= kH h + kT x <= 1 + 4 = 5`!
      have hkH1 : kH h ≤ 1 := by
        have hsub1 : (univ : Finset T).filter (fun y => ¬ K h y) ⊆ {x} := fun y hy => by
          rw [mem_singleton]; by_contra hne
          have hne_val : y.1 ≠ x0 := fun heq => hne (Subtype.ext (heq.trans hx_eq0.symm))
          have hy_pos : 1 ≤ kT y := card_pos.mpr ⟨h, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hy).2⟩⟩
          have := hkT_le y; have := hother2 y.1 y.2 hne_val; exact hno_123 y ⟨hy_pos, by omega⟩
        exact (card_le_card hsub1).trans (by simp)
      have h6 := hk_sum_ge6 h x hnot
      have hxle4 : kT x ≤ 4 := (hkT_le x).trans (hx_eq0 ▸ hx0_4)
      omega)

/-- **§6.7 `8 + 4` Green Closure:**
    On disjoint `H` (`|H| = 8`) and `T4` (`|T4| = 4`), if `26 <= edgeCountIn G H` (`<= 2` missing
    internal edges in `H`) and every `x ∈ T4` has `>= 6` green neighbors in `H`, then `cycleGraph 12 ⊑ G`. -/
private lemma oh_green_8_plus_4_closure {G : SimpleGraph V} {H T4 : Finset V}
    (hH : H.card = 8) (hT4 : T4.card = 4) (hdisj : Disjoint H T4)
    (hGH : 26 ≤ edgeCountIn G H)
    (hT4_deg : ∀ x ∈ T4, 6 ≤ (H.filter (G.Adj x)).card) :
    cycleGraph 12 ⊑ G := by
  by_contra hnoG
  let W : Finset V := H ∪ T4
  have hWc : W.card = 12 := by rw [card_union_of_disjoint hdisj, hH, hT4]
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
  let MissH : Finset (V × V) := H.offDiag.filter fun p => ¬ G.Adj p.1 p.2
  have hMissH4 : MissH.card ≤ 4 := by
    have hG2 := two_mul_edgeCountIn G H
    have hpart := Finset.card_filter_add_card_filter_not (s := H.offDiag) (p := fun p : V × V => G.Adj p.1 p.2)
    have hEqG : (H.offDiag.filter fun p : V × V => G.Adj p.1 p.2).card = orderedEdgesIn G H := by
      unfold orderedEdgesIn; congr 1; ext p; simp only [mem_filter, mem_offDiag, mem_product]
      exact ⟨fun ⟨⟨h1, h2, _⟩, h⟩ => ⟨⟨h1, h2⟩, h⟩, fun ⟨⟨h1, h2⟩, h⟩ => ⟨⟨h1, h2, h.ne⟩, h⟩⟩
    rw [hEqG, offDiag_card, hH] at hpart; change orderedEdgesIn G H + MissH.card = 56 at hpart; omega
  have hdegH5 : ∀ h ∈ H, 5 ≤ degIn G H h := fun h hh => by
    let Mh : Finset V := (H.erase h).filter fun y => ¬ G.Adj h y
    have hMh2 : 2 * Mh.card ≤ MissH.card := by
      let A1 := Mh.image fun y => (h, y)
      let A2 := Mh.image fun y => (y, h)
      have hdisj12 : Disjoint A1 A2 := Finset.disjoint_left.mpr fun p h1 h2 => by
        obtain ⟨y1, _, rfl⟩ := mem_image.mp h1; obtain ⟨y2, hy2, hEq⟩ := mem_image.mp h2
        exact (mem_erase.mp (mem_filter.mp hy2).1).1 (Prod.mk.inj hEq).1
      have hsub : A1 ∪ A2 ⊆ MissH := union_subset
        (fun p hp => by
          obtain ⟨y, hy, rfl⟩ := mem_image.mp hp
          exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨hh, erase_subset _ _ (mem_filter.mp hy).1, (mem_erase.mp (mem_filter.mp hy).1).1.symm⟩, (mem_filter.mp hy).2⟩)
        (fun p hp => by
          obtain ⟨y, hy, rfl⟩ := mem_image.mp hp
          exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨erase_subset _ _ (mem_filter.mp hy).1, hh, (mem_erase.mp (mem_filter.mp hy).1).1⟩, fun hG => (mem_filter.mp hy).2 hG.symm⟩)
      have hle' := card_le_card hsub
      rw [card_union_of_disjoint hdisj12, card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
          card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)] at hle'
      omega
    rw [← degIn_erase_self G H h]
    have hpart := Finset.card_filter_add_card_filter_not (s := H.erase h) (p := G.Adj h)
    rw [card_erase_of_mem hh, hH] at hpart; change degIn G (H.erase h) h + Mh.card = 7 at hpart; omega
  have hall_ge6 : ∀ w : W, 6 ≤ degIn K univ w := fun w => by
    rcases mem_union.mp w.2 with hwH | hwT4
    · by_contra hlt6
      have hwK5 : degIn K univ w = 5 := by
        have h1 := (hdegH5 w.1 hwH).trans (hdeg_ge w H subset_union_left); omega
      let Mw : Finset V := (H.erase w.1).filter fun y => ¬ G.Adj w.1 y
      have hMw_eq2 : Mw.card = 2 := by
        have hpart := Finset.card_filter_add_card_filter_not (s := H.erase w.1) (p := G.Adj w.1)
        rw [card_erase_of_mem hwH, hH] at hpart
        have h1 := hdegH5 w.1 hwH; have h2 := hdeg_ge w H subset_union_left
        rw [← degIn_erase_self G H w.1] at h1 h2
        change degIn G (H.erase w.1) w.1 + Mw.card = 7 at hpart; omega
      obtain ⟨a, b, hab, hMwEq⟩ := card_eq_two.mp hMw_eq2
      have haF : a ∈ Mw := hMwEq.symm ▸ mem_insert_self _ _
      have hbF : b ∈ Mw := hMwEq.symm ▸ mem_insert_of_mem (mem_singleton_self _)
      have haH : a ∈ H := erase_subset _ _ (mem_filter.mp haF).1; have haw : a ≠ w.1 := (mem_erase.mp (mem_filter.mp haF).1).1
      have hbH : b ∈ H := erase_subset _ _ (mem_filter.mp hbF).1; have hbw : b ≠ w.1 := (mem_erase.mp (mem_filter.mp hbF).1).1
      -- The 4 ordered pairs `(w,a),(a,w),(w,b),(b,w)` exhaust `MissH`!
      let M4 : Finset (V × V) := {(w.1, a), (a, w.1), (w.1, b), (b, w.1)}
      have hM4sub : M4 ⊆ MissH := fun p hp => by
        simp only [M4, mem_insert, mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl
        · exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨hwH, haH, haw.symm⟩, (mem_filter.mp haF).2⟩
        · exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨haH, hwH, haw⟩, fun hG => (mem_filter.mp haF).2 hG.symm⟩
        · exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨hwH, hbH, hbw.symm⟩, (mem_filter.mp hbF).2⟩
        · exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨hbH, hwH, hbw⟩, fun hG => (mem_filter.mp hbF).2 hG.symm⟩
      have hM4c : M4.card = 4 := by
        rw [card_insert_of_notMem (by simp [haw.symm, hab, hbw.symm]),
            card_insert_of_notMem (by simp [haw, hab]),
            card_pair (by intro h; exact hbw.symm (Prod.mk.inj h).1)]
      have hMissEq : MissH = M4 := eq_of_subset_of_card_le hM4sub (by omega) |>.symm
      -- Hence every pair `(u, v)` in `H` with `u ≠ w.1 ∧ v ≠ w.1 ∧ u ≠ v` is adjacent in `G`!
      have hother_G : ∀ u ∈ H, ∀ v ∈ H, u ≠ v → u ≠ w.1 → v ≠ w.1 → G.Adj u v := fun u hu v hv huv huw hvw => by
        by_contra hnG
        have hm : (u, v) ∈ M4 := hMissEq ▸ mem_filter.mpr ⟨mem_offDiag.mpr ⟨hu, hv, huv⟩, hnG⟩
        simp only [M4, mem_insert, mem_singleton, Prod.mk.injEq] at hm
        rcases hm with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨_, h2⟩ <;> [exact huw h1; exact hvw h2; exact huw h1; exact hvw h2]
      -- Since `degIn K univ w = 5` and `w` ALREADY sees all 5 of `(H.filter (G.Adj w.1))` in `K`,
      -- `w` is NOT adjacent in `K` to `a`, `b`, or any `x ∈ T4`!
      have hK_w_only_G : ∀ y : W, K.Adj w y → y.1 ∈ H ∧ G.Adj w.1 y.1 := fun y hyK => by
        let S5 : Finset W := univ.filter fun z => z.1 ∈ H ∧ G.Adj w.1 z.1
        have hS5sub : S5 ⊆ univ.filter (K.Adj w) := fun z hz => mem_filter.mpr ⟨mem_univ _, hle (mem_filter.mp hz).2.2⟩
        have hS5c : S5.card = 5 := by
          have hbij : S5.card = degIn G H w.1 :=
            card_bij (fun z _ => z.1) (fun z hz => mem_filter.mpr (mem_filter.mp hz).2) (fun _ _ _ _ h => Subtype.ext h)
              (fun z hz => ⟨⟨z, mem_union_left _ (mem_filter.mp hz).1⟩, mem_filter.mpr ⟨mem_univ _, mem_filter.mp hz⟩, rfl⟩)
          have h1 := hdegH5 w.1 hwH; have h2 := hdeg_ge w H subset_union_left; omega
        have hEq : S5 = univ.filter (K.Adj w) := eq_of_subset_of_card_le hS5sub (by change degIn K univ w ≤ S5.card; omega)
        have hyS5 : y ∈ S5 := hEq.symm ▸ mem_filter.mpr ⟨mem_univ y, hyK⟩
        exact (mem_filter.mp hyS5).2
      -- Thus for `u ∈ {a, b}`, `¬ K.Adj w ⟨u, _⟩`, so `degIn K univ ⟨u, _⟩ <= 6`, AND `u` sees all 6 of `(H.erase w.1).erase u` in `G` -> `u` sees NO `x ∈ T4` in `G`!
      have hnoT4_ab : ∀ u ∈ H, u ≠ w.1 → ¬ G.Adj w.1 u → ∀ x ∈ T4, ¬ G.Adj x u := fun u hu huw hnGwu x hxT4 hGxu => by
        let uw : W := ⟨u, mem_union_left _ hu⟩
        have hnotK : ¬ K.Adj w uw := fun hK => hnGwu (hK_w_only_G uw hK).2
        have hdeg_u_le6 : degIn K univ uw ≤ 6 := by have := hcl w uw (fun h => huw (congrArg Subtype.val h).symm) hnotK; omega
        have hsub7 : insert x ((H.erase w.1).erase u) ⊆ W.filter (G.Adj u) :=
          insert_subset (mem_filter.mpr ⟨mem_union_right _ hxT4, hGxu.symm⟩) fun v hv =>
            mem_filter.mpr ⟨mem_union_left _ (erase_subset _ _ (erase_subset _ _ hv)),
              hother_G u hu v (erase_subset _ _ (erase_subset _ _ hv)) (mem_erase.mp hv).1.symm huw (mem_erase.mp (erase_subset _ _ hv)).1⟩
        have hxnot : x ∉ (H.erase w.1).erase u := fun hm =>
          Finset.disjoint_left.mp hdisj (erase_subset _ _ (erase_subset _ _ hm)) hxT4
        have hdeg_u_ge7 : 7 ≤ degIn G W u := by
          have hle' := card_le_card hsub7
          rw [card_insert_of_notMem hxnot, card_erase_of_mem (mem_erase.mpr ⟨huw, hu⟩), card_erase_of_mem hwH, hH] at hle'
          exact hle'
        have hdg := hdeg_ge uw W Subset.rfl; change degIn G W u ≤ degIn K univ uw at hdg; omega
      obtain ⟨x, hxT4⟩ := card_pos.mp (by omega : 0 < T4.card)
      have hnxw : ¬ G.Adj x w.1 := fun hG =>
        Finset.disjoint_left.mp hdisj (hK_w_only_G ⟨x, mem_union_right _ hxT4⟩ (hle hG.symm)).1 hxT4
      have hnxa : ¬ G.Adj x a := hnoT4_ab a haH haw (mem_filter.mp haF).2 x hxT4
      have hnxb : ¬ G.Adj x b := hnoT4_ab b hbH hbw (mem_filter.mp hbF).2 x hxT4
      have hsub5 : H.filter (G.Adj x) ⊆ ((H.erase w.1).erase a).erase b := fun v hv => by
        have hvH := (mem_filter.mp hv).1; have hGxv := (mem_filter.mp hv).2
        exact mem_erase.mpr ⟨fun e => hnxb (e ▸ hGxv), mem_erase.mpr ⟨fun e => hnxa (e ▸ hGxv), mem_erase.mpr ⟨fun e => hnxw (e ▸ hGxv), hvH⟩⟩⟩
      have h5 : (((H.erase w.1).erase a).erase b).card = 5 := by
        rw [card_erase_of_mem (mem_erase.mpr ⟨hab.symm, mem_erase.mpr ⟨hbw, hbH⟩⟩),
            card_erase_of_mem (mem_erase.mpr ⟨haw, haH⟩), card_erase_of_mem hwH, hH]
      have hle' := card_le_card hsub5; have := hT4_deg x hxT4; omega
    · exact (hT4_deg w.1 hwT4).trans (hdeg_ge w H subset_union_left)
  exact hnoK (ordinary_ham_complete (n := 12) (by decide) hcardW fun u v huv => by
    by_contra hnot; have := hcl u v huv hnot; have := hall_ge6 u; have := hall_ge6 v; omega)

/-- **§6.7 Audited Size-8 Large-Set Closure (`|H| = 8`, possibly containing `z`):**
    Closes ANY two-way set `H ⊆ Y` of size `8` with a one-hole blue quartet `(Q, H)`, at most
    one hole `(f0, z)` on `P × H`, every `h ∈ H` seeing `>= 2` of `P` in `R`, every `x ∈ Y \ H`
    sending `<= 1` red link to `H`, and a subset `T_lowR ⊆ Y \ H` with `|(Y \ H) \ T_lowR| <= 2`
    whose vertices pairwise share a blue row in `P`. -/
private lemma oh_large_eq8 {R B G : SimpleGraph V}
    (hRB : Disjoint R B) (hRG : Disjoint R G) (hBG : Disjoint B G)
    (hcov : ∀ u v : V, u ≠ v → R.Adj u v ∨ B.Adj u v ∨ G.Adj u v)
    {Rows Y P Q H T_lowR : Finset V} {f0 z q3 : V}
    (_hRows : Rows.card = 9) (hY : Y.card = 14) (hdisj : Disjoint Rows Y)
    (hP : P.card = 5) (hQ : Q.card = 4) (hPQ : Disjoint P Q) (hPQ_eq : P ∪ Q = Rows)
    (hHsub : H ⊆ Y) (hH8 : H.card = 8)
    (hPH : ∀ p ∈ P, ∀ h ∈ H, ¬ R.Adj p h → ¬ B.Adj p h → p = f0 ∧ h = z)
    (hq3 : q3 ∈ Q)
    (hQord : ∀ q ∈ Q, q ≠ q3 → (H.filter fun h => ¬ B.Adj q h).card ≤ 1)
    (hq3m : (H.filter fun h => ¬ B.Adj q3 h).card ≤ 2)
    (hHdegQ : ∀ h ∈ H, 2 ≤ (Q.filter (B.Adj h)).card)
    (hHdegP : ∀ h ∈ H, 2 ≤ (P.filter (R.Adj h)).card)
    (hR_out : ∀ x ∈ Y \ H, (H.filter (R.Adj x)).card ≤ 1)
    (hT_lowR_sub : T_lowR ⊆ Y \ H)
    (hTexc_le2 : ((Y \ H) \ T_lowR).card ≤ 2)
    (hshare_low : ∀ x1 ∈ T_lowR, ∀ x2 ∈ T_lowR, x1 ≠ x2 → ∃ p ∈ P, B.Adj p x1 ∧ B.Adj p x2)
    (hnoR : ¬ (cycleGraph 12 ⊑ R)) (hnoB : ¬ (cycleGraph 12 ⊑ B)) :
    cycleGraph 12 ⊑ G := by
  let T : Finset V := Y \ H
  have hHT_disj : Disjoint H T := disjoint_sdiff_self_right
  have hT6 : T.card = 6 := by have := card_sdiff_add_card_eq_card hHsub; change T.card + H.card = Y.card at this; omega
  have hPsub : P ⊆ Rows := hPQ_eq ▸ subset_union_left
  have hQsub : Q ⊆ Rows := hPQ_eq ▸ subset_union_right
  have hPH_disj : Disjoint P H := Disjoint.mono hPsub hHsub hdisj
  have hQH_disj : Disjoint Q H := Disjoint.mono hQsub hHsub hdisj
  have hmiss_le : ∀ x ∈ T, (H.filter fun h => ¬ G.Adj h x).card ≤ 1 + (H.filter (B.Adj x)).card := fun x hx => by
    have hsub : H.filter (fun h => ¬ G.Adj h x) ⊆ H.filter (R.Adj x) ∪ H.filter (B.Adj x) := fun h hh => by
      have hhH := (mem_filter.mp hh).1; have hnG := (mem_filter.mp hh).2
      have hne : h ≠ x := fun e => (mem_sdiff.mp hx).2 (e ▸ hhH)
      rcases hcov h x hne with hR | hB | hG
      · exact mem_union_left _ (mem_filter.mpr ⟨hhH, hR.symm⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hhH, hB.symm⟩)
      · exact (hnG hG).elim
    have hle := (card_le_card hsub).trans (card_union_le _ _)
    have hR1 := hR_out x hx; omega
  have htot_miss_le : ((H ×ˢ T).filter fun e => ¬ G.Adj e.1 e.2).card ≤ 6 + crossEdges B H T := by
    have h1 : ((H ×ˢ T).filter fun e => ¬ G.Adj e.1 e.2).card = ∑ x ∈ T, (H.filter fun h => ¬ G.Adj h x).card := by
      rw [card_filter, Finset.sum_product_right]; exact sum_congr rfl fun x _ => (card_filter _ _).symm
    rw [h1, crossEdges_comm, crossEdges_eq_sum_degIn]
    calc ∑ x ∈ T, (H.filter fun h => ¬ G.Adj h x).card
        ≤ ∑ x ∈ T, (1 + degIn B H x) := sum_le_sum fun x hx => hmiss_le x hx
      _ = ∑ _x ∈ T, 1 + ∑ x ∈ T, degIn B H x := sum_add_distrib
      _ = 6 + ∑ x ∈ T, degIn B H x := by rw [sum_const, smul_eq_mul, mul_one, hT6]
  by_cases hex4 : ∃ x0 ∈ T, 4 ≤ (H.filter (B.Adj x0)).card
  · obtain ⟨x0, hx0T, hx0_4⟩ := hex4
    have hx0P : x0 ∉ P := Finset.disjoint_right.mp (Disjoint.mono_left hPsub hdisj) (sdiff_subset hx0T)
    have hx0Q : x0 ∉ Q := Finset.disjoint_right.mp (Disjoint.mono_left hQsub hdisj) (sdiff_subset hx0T)
    have hx0H : x0 ∉ H := (mem_sdiff.mp hx0T).2
    have hB1 : edgeCountIn B H ≤ 1 :=
      (oh_blue_deg3_and_4_internal hQ (by omega) hQH_disj hq3 hQord hq3m hHdegQ hnoB hx0Q hx0H).2 hx0_4
    have hR1 : edgeCountIn R H ≤ 1 :=
      oh_red_internal_le_1_of_outside_blue2 hP hQ (by omega) hPQ hPH_disj hQH_disj hPH hq3 hQord hq3m hHdegQ hHdegP
        hnoR hnoB hx0P hx0Q hx0H (by omega)
    have hGH26 : 26 ≤ edgeCountIn G H := by
      have hsum := oh_three_color_edge_sum hRB hRG hBG (S := H) fun x _ y _ hxy => hcov x y hxy
      rw [hH8] at hsum; omega
    have hT5 : 4 ≤ (T.erase x0).card := by rw [card_erase_of_mem hx0T, hT6]; omega
    obtain ⟨T4, hT4s, hT4c⟩ := exists_subset_card_eq hT5
    refine oh_green_8_plus_4_closure hH8 hT4c (Disjoint.mono_right (hT4s.trans (erase_subset _ _)) hHT_disj) hGH26 fun x hxT4 => ?_
    have hxE := hT4s hxT4; have hxT := erase_subset _ _ hxE
    have hxB1 : (H.filter (B.Adj x)).card ≤ 1 := by
      by_contra hge2
      have h2 := (oh_blue_two_outside_deg2 hQ (by omega) hQH_disj hq3 hQord hq3m hHdegQ hnoB (mem_erase.mp hxE).1.symm
        hx0Q hx0H (Finset.disjoint_right.mp (Disjoint.mono_left hQsub hdisj) (sdiff_subset hxT)) (mem_sdiff.mp hxT).2
        (by omega) (by omega)).2
      omega
    have hpart := Finset.card_filter_add_card_filter_not (s := H) (p := G.Adj x)
    have hsym : (H.filter fun h => ¬ G.Adj x h) = H.filter fun h => ¬ G.Adj h x := by
      ext h; simp only [mem_filter]; exact ⟨fun ⟨hh, hn⟩ => ⟨hh, fun hG => hn hG.symm⟩, fun ⟨hh, hn⟩ => ⟨hh, fun hG => hn hG.symm⟩⟩
    have hm := hmiss_le x hxT; rw [hsym, hH8] at hpart; omega
  · by_cases hex3 : ∃ x0 ∈ T, 3 ≤ (H.filter (B.Adj x0)).card
    · obtain ⟨x0, hx0T, hx0_3⟩ := hex3
      push Not at hex4
      have hx0_eq3 : (H.filter (B.Adj x0)).card = 3 := by have := hex4 x0 hx0T; omega
      have hx0Q : x0 ∉ Q := Finset.disjoint_right.mp (Disjoint.mono_left hQsub hdisj) (sdiff_subset hx0T)
      have hx0H : x0 ∉ H := (mem_sdiff.mp hx0T).2
      have hother1 : ∀ x ∈ T, x ≠ x0 → (H.filter (B.Adj x)).card ≤ 1 := fun x hxT hne => by
        by_contra hge2
        have h2 := (oh_blue_two_outside_deg2 hQ (by omega) hQH_disj hq3 hQord hq3m hHdegQ hnoB hne.symm
          hx0Q hx0H (Finset.disjoint_right.mp (Disjoint.mono_left hQsub hdisj) (sdiff_subset hxT)) (mem_sdiff.mp hxT).2
          (by omega) (by omega)).2
        omega
      have hcrossB8 : crossEdges B H T ≤ 8 := by
        rw [crossEdges_comm, crossEdges_eq_sum_degIn, ← add_sum_erase T _ hx0T]
        have hrem : ∑ x ∈ T.erase x0, degIn B H x ≤ (T.erase x0).card :=
          (sum_le_sum fun x hx => hother1 x (erase_subset _ _ hx) (mem_erase.mp hx).1).trans (by rw [sum_const, smul_eq_mul, mul_one])
        rw [card_erase_of_mem hx0T, hT6] at hrem; change (H.filter (B.Adj x0)).card + _ ≤ 8; omega
      refine oh_green_8x6_closure hH8 hT6 hHT_disj (by omega) (Or.inr ⟨x0, hx0T, ?_, fun x hx hne => ?_⟩)
      · have := hmiss_le x0 hx0T; omega
      · have := hmiss_le x hx; have := hother1 x hx hne; omega
    · push Not at hex3
      -- Every `x ∈ T` has `deg_B(x, H) <= 2`! Use `T_lowR` star to prove `crossEdges B H T <= 8`!
      have hshare_fmt : ∀ x1 ∈ T_lowR, ∀ x2 ∈ T_lowR, x1 ≠ x2 →
          ∃ p : V, p ∉ Q ∧ p ∉ H ∧ p ∉ T_lowR ∧ B.Adj p x1 ∧ B.Adj p x2 := fun x1 hx1 x2 hx2 hne => by
        obtain ⟨p, hpP, h1, h2⟩ := hshare_low x1 hx1 x2 hx2 hne
        exact ⟨p, Finset.disjoint_left.mp hPQ hpP, Finset.disjoint_left.mp hPH_disj hpP,
          Finset.disjoint_left.mp (Disjoint.mono hPsub (hT_lowR_sub.trans sdiff_subset) hdisj) hpP, h1, h2⟩
      have hcrossB8 : crossEdges B H T ≤ 8 := by
        rw [crossEdges_comm, crossEdges_eq_sum_degIn]
        have hsplit : ∑ x ∈ T, degIn B H x = ∑ x ∈ T_lowR, degIn B H x + ∑ x ∈ T \ T_lowR, degIn B H x := by
          rw [← sum_union disjoint_sdiff_self_right, union_sdiff_of_subset hT_lowR_sub]
        have hTexc_le2' : (T \ T_lowR).card ≤ 2 := hTexc_le2
        have hexc_sum : ∑ x ∈ T \ T_lowR, degIn B H x ≤ 2 * (T \ T_lowR).card :=
          (sum_le_sum (g := fun _ => 2) fun x hx => by have := hex3 x (sdiff_subset hx); unfold degIn; omega).trans
            (by rw [sum_const, smul_eq_mul]; omega)
        by_cases hlow2 : ∃ x1 ∈ T_lowR, 2 ≤ (H.filter (B.Adj x1)).card
        · obtain ⟨x1, hx1L, hx1_2⟩ := hlow2
          have hother0 : ∀ x ∈ T_lowR.erase x1, degIn B H x = 0 := fun x hx => by
            by_contra hne0
            have hpos : 0 < (H.filter (B.Adj x)).card := by unfold degIn at hne0; omega
            obtain ⟨h2, hh2F⟩ := card_pos.mp hpos
            obtain ⟨h1, hh1E⟩ := card_pos.mp (by have := oh_card_erase_ge (H.filter (B.Adj x1)) h2; omega : 0 < ((H.filter (B.Adj x1)).erase h2).card)
            exact oh_blue_cross_no_two_disjoint hQ (by omega) hQH_disj (Disjoint.mono_right hT_lowR_sub hHT_disj)
              (Disjoint.mono hQsub (hT_lowR_sub.trans sdiff_subset) hdisj) hq3 hQord hq3m hHdegQ hshare_fmt hnoB
              (mem_filter.mp (erase_subset _ _ hh1E)).1 (mem_filter.mp hh2F).1 (mem_erase.mp hh1E).1
              hx1L (erase_subset _ _ hx) (mem_erase.mp hx).1.symm
              (mem_filter.mp (erase_subset _ _ hh1E)).2.symm (mem_filter.mp hh2F).2.symm
          have hlow_sum : ∑ x ∈ T_lowR, degIn B H x ≤ 2 := by
            rw [← add_sum_erase T_lowR _ hx1L, sum_eq_zero hother0, add_zero]
            have := hex3 x1 (hT_lowR_sub hx1L); unfold degIn; omega
          change ∑ x ∈ T, degIn B H x ≤ 8; omega
        · push Not at hlow2
          have hlow_sum : ∑ x ∈ T_lowR, degIn B H x ≤ T_lowR.card :=
            (sum_le_sum (g := fun _ => 1) fun x hx => by have := hlow2 x hx; unfold degIn; omega).trans
              (by rw [sum_const, smul_eq_mul, mul_one])
          have hsd := card_sdiff_add_card_eq_card hT_lowR_sub
          change (T \ T_lowR).card + T_lowR.card = T.card at hsd
          change ∑ x ∈ T, degIn B H x ≤ 8; omega
      exact oh_green_8x6_closure hH8 hT6 hHT_disj (by omega) (Or.inl fun x hx => by have := hmiss_le x hx; have := hex3 x hx; omega)

end LargeSetClosures

/-! ## Section 4: Seven-Label Closures and §6.4 (`7 × 7` without `u`, `8` with `u`) -/

section SevenLabelAnd64Closures

variable {V : Type*} [DecidableEq V]

/-- Helper for `oh_seven_label_closure_star_in_B`, Case 1 (`2 <= degIn G (H ∪ B') c`).
    Depends only on `G`, identical to the nine-row closure on `12` vertices `H ∪ B'`. -/
private lemma oh_seven_label_star_case_deg2 {G : SimpleGraph V} {H B' : Finset V} {c : V}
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
    have hmx_my_le3 : ((H'.erase x.1).filter fun z => ¬ G.Adj x.1 z).card +
        ((H'.erase y.1).filter fun z => ¬ G.Adj y.1 z).card ≤ 3 := by
      let Sx := (H'.erase x.1).filter fun z => ¬ G.Adj x.1 z
      let Sy := (H'.erase y.1).filter fun z => ¬ G.Adj y.1 z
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
      let Ax := (Sx.erase y.1).image (fun z => (x.1, z)) ∪ (Sx.erase y.1).image (fun z => (z, x.1))
      let Ay := (Sy.erase x.1).image (fun w => (y.1, w)) ∪ (Sy.erase x.1).image (fun w => (w, y.1))
      have hAx_c : Ax.card = 2 * (Sx.erase y.1).card := by
        rw [card_union_of_disjoint (Finset.disjoint_left.mpr fun p h1 h2 => by
          obtain ⟨z1, _, rfl⟩ := mem_image.mp h1; obtain ⟨z2, hz2, hEq⟩ := mem_image.mp h2
          exact (mem_erase.mp (mem_filter.mp (erase_subset _ _ hz2)).1).1 (Prod.mk.inj hEq).1),
          card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
          card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)]; omega
      have hAy_c : Ay.card = 2 * (Sy.erase x.1).card := by
        rw [card_union_of_disjoint (Finset.disjoint_left.mpr fun p h1 h2 => by
          obtain ⟨w1, _, rfl⟩ := mem_image.mp h1; obtain ⟨w2, hw2, hEq⟩ := mem_image.mp h2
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
      have hle' := card_le_card (union_subset hAx_sub hAy_sub)
      rw [card_union_of_disjoint hdisj_xy, hAx_c, hAy_c, card_erase_of_mem hy_in_Sx, card_erase_of_mem hx_in_Sy] at hle'
      have hpos1 : 1 ≤ Sx.card := card_pos.mpr ⟨y.1, hy_in_Sx⟩
      have hpos2 : 1 ≤ Sy.card := card_pos.mpr ⟨x.1, hx_in_Sy⟩
      change Sx.card + Sy.card ≤ 3; omega
    have hB'_miss_sum : (B'.filter fun b => ¬ G.Adj x.1 b).card + (B'.filter fun b => ¬ G.Adj y.1 b).card ≤ 5 := by
      have hd : Disjoint (B'.filter fun b => ¬ G.Adj x.1 b) (B'.filter fun b => ¬ G.Adj y.1 b) :=
        Finset.disjoint_left.mpr fun b h1 h2 => by
          have hbB' := (mem_filter.mp h1).1
          have hsub2 : ({x.1, y.1} : Finset V) ⊆ H.filter fun h => ¬ G.Adj b h := fun t ht => by
            simp only [mem_insert, mem_singleton] at ht; rcases ht with rfl | rfl
            · exact mem_filter.mpr ⟨erase_subset _ _ hxH', fun h => (mem_filter.mp h1).2 h.symm⟩
            · exact mem_filter.mpr ⟨erase_subset _ _ hyH', fun h => (mem_filter.mp h2).2 h.symm⟩
          have hle' := card_le_card hsub2; rw [card_pair hxyv] at hle'; have := hB'_miss1 b hbB'; omega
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
  have hb_degK6 : ∀ (b : W), b.1 ∈ B' → 6 ≤ degIn K univ b := fun b hbB' => by
    have h1 := hB'_miss1 b.1 hbB'
    have hpart := Finset.card_filter_add_card_filter_not (s := H) (p := G.Adj b.1)
    rw [hH] at hpart; have h6 : 6 ≤ degIn G H b.1 := by change 6 ≤ (H.filter (G.Adj b.1)).card; omega
    exact h6.trans (hdeg_ge b H subset_union_left)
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
  let cw : W := ⟨c, mem_union_left _ hcH⟩
  have hcw2 : 2 ≤ degIn K univ cw := hc_deg2.trans (hdeg_ge cw W Subset.rfl)
  have hall_ge6 : ∀ w : W, 6 ≤ degIn K univ w := by
    by_cases hex0 : ∃ xb ∈ H', degIn G B' xb = 0
    · obtain ⟨xb, hxbH', hxb0⟩ := hex0
      have hB'_all_other : ∀ b ∈ B', ∀ h ∈ H, h ≠ xb → G.Adj b h := fun b hbB' h hh hne => by
        by_contra hnot
        have hxb_miss : ¬ G.Adj b xb := fun hG => by
          have : b ∈ B'.filter (G.Adj xb) := mem_filter.mpr ⟨hbB', hG.symm⟩
          rw [card_eq_zero.mp hxb0] at this; exact notMem_empty _ this
        have hsub2 : ({h, xb} : Finset V) ⊆ H.filter fun t => ¬ G.Adj b t := fun t ht => by
          simp only [mem_insert, mem_singleton] at ht; rcases ht with rfl | rfl
          · exact mem_filter.mpr ⟨hh, hnot⟩
          · exact mem_filter.mpr ⟨erase_subset _ _ hxbH', hxb_miss⟩
        have hle' := card_le_card hsub2; rw [card_pair hne] at hle'; have := hB'_miss1 b hbB'; omega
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
      have hcw_H' : ∀ (x : W), x.1 ∈ H' → K.Adj cw x := fun x hxH' => by
        by_contra hnot
        have hpos : 1 ≤ degIn G B' x.1 := by have := hex0 x.1 hxH'; omega
        have hx10 := hH'_deg10 x hxH' hpos
        have hne : cw ≠ x := fun h => (mem_erase.mp hxH').1 (congrArg Subtype.val h).symm
        have := hcl cw x hne hnot; omega
      have hcw6 : 6 ≤ degIn K univ cw := by
        have hle' : H'.card ≤ (univ.filter (K.Adj cw)).card :=
          card_le_card_of_injOn (fun z => if hz : z ∈ W then ⟨z, hz⟩ else cw)
            (fun z hz => by dsimp only; rw [dite_eq_left (mem_union_left _ (erase_subset _ _ hz))]; exact mem_filter.mpr ⟨mem_univ _, hcw_H' _ hz⟩)
            (fun z1 hz1 z2 hz2 hEq => by
              dsimp only at hEq; rw [dite_eq_left (mem_union_left _ (erase_subset _ _ hz1)), dite_eq_left (mem_union_left _ (erase_subset _ _ hz2))] at hEq
              exact congrArg Subtype.val hEq)
        rw [hH'c] at hle'; exact hle'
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

/-- **One-Hole Seven-Label Closure (Star in `B`):**
    Exact one-hole analog of `seven_label_closure_star_in_B` allowing one row `q3 ∈ Q` to miss `<= 2` of `H`. -/
private lemma oh_seven_label_closure_star_in_B {R B G : SimpleGraph V}
    (hRB : Disjoint R B) (hRG : Disjoint R G) (hBG : Disjoint B G)
    {Q H Bset : Finset V} {u b0 q3 : V}
    (hQ : Q.card = 4) (hH : H.card = 7) (hB : Bset.card = 6)
    (hQH : Disjoint Q H) (hQB : Disjoint Q Bset) (hHB : Disjoint H Bset)
    (huQ : u ∉ Q) (huH : u ∉ H) (huB : u ∉ Bset)
    (hq3 : q3 ∈ Q)
    (hQord : ∀ q ∈ Q, q ≠ q3 → (H.filter fun h => ¬ B.Adj q h).card ≤ 1)
    (hq3m : (H.filter fun h => ¬ B.Adj q3 h).card ≤ 2)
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
  obtain ⟨⟨c, hcH, hBc1⟩, _⟩ := oh_blue_deg2_star_or_tri hQ (by omega) hQH hq3 hQord hq3m hHdegQ hnoB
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
      have hsum := oh_three_color_edge_sum hRB hRG hBG (S := H') fun x hx y hy hxy =>
        hcovH x (erase_subset _ _ hx) y (erase_subset _ _ hy) hxy
      rw [hH'c] at hsum
      have hR1 : edgeCountIn R H' ≤ 1 := (edgeCountIn_mono_set R (erase_subset _ _)).trans hR_int
      have hB1 : edgeCountIn B H' ≤ 1 := hBc1
      omega
    exact oh_seven_label_star_case_deg2 hH hB'c hHB' hcH hH'_e hB'_miss1 hc2
  · have hc_le1 : degIn G H' c + degIn G B' c ≤ 1 := by
      have h1 : degIn G (H' ∪ B') c = degIn G H' c + degIn G B' c := by
        unfold degIn; rw [filter_union, card_union_of_disjoint (Finset.disjoint_left.mpr fun x h1 h2 =>
          Finset.disjoint_left.mp hHB' (erase_subset _ _ (mem_filter.mp h1).1) (mem_filter.mp h2).1)]
      have h2 : degIn G (H' ∪ B') c ≤ degIn G (H ∪ B') c :=
        card_le_card fun x hx => mem_filter.mpr ⟨Finset.union_subset_union (erase_subset c H) Subset.rfl (mem_filter.mp hx).1, (mem_filter.mp hx).2⟩
      omega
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
      have h3 := (oh_blue_deg3_and_4_internal hQ (by omega) hQH hq3 hQord hq3m hHdegQ hnoB
        (Finset.disjoint_right.mp hQB hb0) (Finset.disjoint_right.mp hHB hb0)).1 (by omega)
      omega
    have hu_B_le2 : (H.filter (B.Adj u)).card ≤ 2 := by
      by_contra hgt2
      have h2 := (oh_blue_two_outside_deg2 hQ (by omega) hQH hq3 hQord hq3m hHdegQ hnoB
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

/-- **§6.4 Blue 10-Path on `L6` (`|P| = 5, |L6| = 6`):**
    If every `p ∈ P` has `>= 3` blue contacts in `L6`, every `l ∈ L6 \ {z}` sees `>= 4` of `P` in blue,
    and `z` (if in `L6`) sees `>= 3` of `P` in blue, then any two distinct `y0, y1 ∈ L6` have a blue 10-path. -/
private lemma oh_blue_ten_path_on_L6 {B : SimpleGraph V} {P L6 : Finset V} {z : V}
    (hP : P.card = 5) (hL6 : L6.card = 6)
    (hdegP : ∀ p ∈ P, 3 ≤ (L6.filter (B.Adj p)).card)
    (hdegL_ord : ∀ l ∈ L6, l ≠ z → 4 ≤ (P.filter (B.Adj l)).card)
    (hdegL_z : z ∈ L6 → 3 ≤ (P.filter (B.Adj z)).card)
    {y0 y1 : V} (hy0 : y0 ∈ L6) (hy1 : y1 ∈ L6) (hy01 : y0 ≠ y1) :
    HasBipPath (fun (p : P) (l : L6) => B.Adj p.1 l.1) 5 ⟨y0, hy0⟩ ⟨y1, hy1⟩ := by
  let H0 : Option P → L6 → Prop := fun a l =>
    match a with
    | none => l.1 = y0 ∨ l.1 = y1
    | some p => B.Adj p.1 l.1
  suffices hcyc : HasBipCycle H0 6 from bipPath_of_dummy_cycle (by decide) hP hL6 hy0 hy1 hy01 hcyc
  by_contra hno
  have hcardA : Fintype.card (Option P) = 6 := by rw [Fintype.card_option, Fintype.card_coe, hP]
  have hcardB : Fintype.card L6 = 6 := by rw [Fintype.card_coe, hL6]
  obtain ⟨K, hsub, hnoK, hcl⟩ := exists_maximal_bip_no_cycle (by decide) hcardA hcardB H0 hno
  have hdp3 : ∀ p : P, 3 ≤ (univ.filter (K (some p))).card := fun p =>
    (hdegP p.1 p.2).trans (card_le_card_of_injOn (fun y => if hy : y ∈ L6 then ⟨y, hy⟩ else ⟨y0, hy0⟩)
      (fun y hy => by
        obtain ⟨hyL, hBy⟩ := mem_filter.mp (mem_coe.mp hy)
        rw [mem_coe]; dsimp only; rw [dite_eq_left hyL]; exact mem_filter.mpr ⟨mem_univ _, hsub (some p) ⟨y, hyL⟩ hBy⟩)
      (fun y1 hy1 y2 hy2 hEq => by
        dsimp only at hEq; rw [dite_eq_left (mem_filter.mp (mem_coe.mp hy1)).1, dite_eq_left (mem_filter.mp (mem_coe.mp hy2)).1] at hEq
        exact congrArg Subtype.val hEq))
  have hdl_ge : ∀ l : L6, (P.filter (B.Adj l.1)).card ≤ (univ.filter fun a : Option P => K a l).card := fun l =>
    card_le_card_of_injOn (fun p => if hp : p ∈ P then some ⟨p, hp⟩ else none)
      (fun p hp => by
        obtain ⟨hpP, hBp⟩ := mem_filter.mp (mem_coe.mp hp)
        rw [mem_coe]; dsimp only; rw [dite_eq_left hpP]; exact mem_filter.mpr ⟨mem_univ _, hsub (some ⟨p, hpP⟩) l hBp.symm⟩)
      (fun p1 hp1 p2 hp2 hEq => by
        dsimp only at hEq; rw [dite_eq_left (mem_filter.mp (mem_coe.mp hp1)).1, dite_eq_left (mem_filter.mp (mem_coe.mp hp2)).1] at hEq
        exact congrArg Subtype.val (Option.some.inj hEq))
  -- Step 1: Every `p : P` and every `l : L6` with `l.1 ≠ z` has `K (some p) l` (`3 + 4 = 7`)!
  have hord_full : ∀ (p : P) (l : L6), l.1 ≠ z → K (some p) l := fun p l hlz => by
    by_contra hnot
    have h1 := hdp3 p; have h2 := (hdegL_ord l.1 l.2 hlz).trans (hdl_ge l)
    have h3 := hcl (some p) l hnot; omega
  -- Step 2: Every `p : P` has `>= 5` neighbors in `K` (all of `L6.erase z`), so `5 + 3 = 8 >= 7` fills `z` too!
  have hall : ∀ (p : P) (l : L6), K (some p) l := fun p l => by
    by_cases hlz : l.1 = z
    · by_contra hnot
      have hdp5 : 5 ≤ (univ.filter (K (some p))).card := by
        have h1 : (L6.erase z).card = 5 := by rw [card_erase_of_mem (hlz ▸ l.2), hL6]
        exact h1.symm.le.trans (card_le_card_of_injOn (fun y => if hy : y ∈ L6 then ⟨y, hy⟩ else ⟨y0, hy0⟩)
          (fun y hy => by
            have hyE := mem_coe.mp hy; rw [mem_coe]; dsimp only; rw [dite_eq_left (erase_subset _ _ hyE)]
            exact mem_filter.mpr ⟨mem_univ _, hord_full p ⟨y, erase_subset _ _ hyE⟩ (mem_erase.mp hyE).1⟩)
          (fun y1 hy1 y2 hy2 hEq => by
            dsimp only at hEq; rw [dite_eq_left (erase_subset _ _ (mem_coe.mp hy1)), dite_eq_left (erase_subset _ _ (mem_coe.mp hy2))] at hEq
            exact congrArg Subtype.val hEq))
      have hdl3 : 3 ≤ (univ.filter fun a : Option P => K a l).card :=
        (by rw [hlz]; exact hdegL_z (hlz ▸ l.2) : 3 ≤ (P.filter (B.Adj l.1)).card).trans (hdl_ge l)
      have h3 := hcl (some p) l hnot; omega
    · exact hord_full p l hlz
  exact hnoK (oh_one_dummy_complete_has_cycle (by decide) hP hL6 hy0 hy1 hy01 hall
    (hsub none ⟨y0, hy0⟩ (Or.inl rfl)) (hsub none ⟨y1, hy1⟩ (Or.inr rfl)))

/-- **§6.4 Blue 10-Path with Swapped `q ∈ Q` (`|P4| = 4, q ∉ P4, |L6| = 6`):**
    If `P4 × L6` has `<= 3` blue omissions, every `l ∈ L6 \ {z}` sees `>= 3` of `P4` in blue,
    `z` (if in `L6`) sees `>= 2` of `P4` in blue, and `q` sees `>= 4` of `L6` in blue,
    then `(insert q P4, L6)` has a blue 10-path between any `y0 ≠ y1 ∈ L6`. -/
private lemma oh_blue_ten_path_swap_q {B : SimpleGraph V} {P4 L6 : Finset V} {q z : V}
    (hP4 : P4.card = 4) (hq : q ∉ P4) (hL6 : L6.card = 6)
    (hom3 : ((P4 ×ˢ L6).filter fun e => ¬ B.Adj e.1 e.2).card ≤ 3)
    (hdegL_ord : ∀ l ∈ L6, l ≠ z → 3 ≤ (P4.filter (B.Adj l)).card)
    (hdegL_z : z ∈ L6 → 2 ≤ (P4.filter (B.Adj z)).card)
    (hq_deg4 : 4 ≤ (L6.filter (B.Adj q)).card)
    {y0 y1 : V} (hy0 : y0 ∈ L6) (hy1 : y1 ∈ L6) (hy01 : y0 ≠ y1) :
    HasBipPath (fun (p : ↥(insert q P4)) (l : L6) => B.Adj p.1 l.1) 5 ⟨y0, hy0⟩ ⟨y1, hy1⟩ := by
  let P5 : Finset V := insert q P4
  have hP5 : P5.card = 5 := by rw [card_insert_of_notMem hq, hP4]
  let H0 : Option P5 → L6 → Prop := fun a l =>
    match a with
    | none => l.1 = y0 ∨ l.1 = y1
    | some p => B.Adj p.1 l.1
  suffices hcyc : HasBipCycle H0 6 from bipPath_of_dummy_cycle (by decide) hP5 hL6 hy0 hy1 hy01 hcyc
  by_contra hno
  have hcardA : Fintype.card (Option P5) = 6 := by rw [Fintype.card_option, Fintype.card_coe, hP5]
  have hcardB : Fintype.card L6 = 6 := by rw [Fintype.card_coe, hL6]
  obtain ⟨K, hsub, hnoK, hcl⟩ := exists_maximal_bip_no_cycle (by decide) hcardA hcardB H0 hno
  have hdeg_p_ge : ∀ p : P5, (L6.filter (B.Adj p.1)).card ≤ (univ.filter (K (some p))).card := fun p =>
    card_le_card_of_injOn (fun y => if hy : y ∈ L6 then ⟨y, hy⟩ else ⟨y0, hy0⟩)
      (fun y hy => by
        obtain ⟨hyL, hBy⟩ := mem_filter.mp (mem_coe.mp hy)
        rw [mem_coe]; dsimp only; rw [dite_eq_left hyL]; exact mem_filter.mpr ⟨mem_univ _, hsub (some p) ⟨y, hyL⟩ hBy⟩)
      (fun y1 hy1 y2 hy2 hEq => by
        dsimp only at hEq; rw [dite_eq_left (mem_filter.mp (mem_coe.mp hy1)).1, dite_eq_left (mem_filter.mp (mem_coe.mp hy2)).1] at hEq
        exact congrArg Subtype.val hEq)
  have hdeg_l_P4 : ∀ l : L6, (P4.filter (B.Adj l.1)).card ≤ (univ.filter fun a : Option P5 => K a l).card := fun l =>
    card_le_card_of_injOn (fun p => if hp : p ∈ P5 then some ⟨p, hp⟩ else none)
      (fun p hp => by
        obtain ⟨hp4, hBp⟩ := mem_filter.mp (mem_coe.mp hp)
        rw [mem_coe]; dsimp only; rw [dite_eq_left (mem_insert_of_mem hp4)]
        exact mem_filter.mpr ⟨mem_univ _, hsub (some ⟨p, mem_insert_of_mem hp4⟩) l hBp.symm⟩)
      (fun p1 hp1 p2 hp2 hEq => by
        dsimp only at hEq; rw [dite_eq_left (mem_insert_of_mem (mem_filter.mp (mem_coe.mp hp1)).1),
          dite_eq_left (mem_insert_of_mem (mem_filter.mp (mem_coe.mp hp2)).1)] at hEq
        exact congrArg Subtype.val (Option.some.inj hEq))
  let qP : P5 := ⟨q, mem_insert_self _ _⟩
  -- Step 1: `q` fills `L6 \ {z}` (`4 + 3 = 7`), then `q` fills `z` (`5 + 2 = 7`)!
  have hq_ord : ∀ l : L6, l.1 ≠ z → K (some qP) l := fun l hlz => by
    by_contra hnot
    have h1 := hq_deg4.trans (hdeg_p_ge qP)
    have h2 := (hdegL_ord l.1 l.2 hlz).trans (hdeg_l_P4 l)
    have h3 := hcl (some qP) l hnot; omega
  have hq_full : ∀ l : L6, K (some qP) l := fun l => by
    by_cases hlz : l.1 = z
    · by_contra hnot
      have hq5 : 5 ≤ (univ.filter (K (some qP))).card := by
        have h1 : (L6.erase z).card = 5 := by rw [card_erase_of_mem (hlz ▸ l.2), hL6]
        exact h1.symm.le.trans (card_le_card_of_injOn (fun y => if hy : y ∈ L6 then ⟨y, hy⟩ else ⟨y0, hy0⟩)
          (fun y hy => by
            have hyE := mem_coe.mp hy; rw [mem_coe]; dsimp only; rw [dite_eq_left (erase_subset _ _ hyE)]
            exact mem_filter.mpr ⟨mem_univ _, hq_ord ⟨y, erase_subset _ _ hyE⟩ (mem_erase.mp hyE).1⟩)
          (fun y1 hy1 y2 hy2 hEq => by
            dsimp only at hEq; rw [dite_eq_left (erase_subset _ _ (mem_coe.mp hy1)), dite_eq_left (erase_subset _ _ (mem_coe.mp hy2))] at hEq
            exact congrArg Subtype.val hEq))
      have hdl2 : 2 ≤ (univ.filter fun a : Option P5 => K a l).card :=
        (by rw [hlz]; exact hdegL_z (hlz ▸ l.2) : 2 ≤ (P4.filter (B.Adj l.1)).card).trans (hdeg_l_P4 l)
      have h3 := hcl (some qP) l hnot; omega
    · exact hq_ord l hlz
  -- Step 2: Now every `l : L6` has `deg_K l >= 1 + (P4.filter (B.Adj l.1)).card`!
  have hdeg_l_bump : ∀ l : L6, 1 + (P4.filter (B.Adj l.1)).card ≤ (univ.filter fun a : Option P5 => K a l).card := fun l => by
    have hsub1 : insert q (P4.filter (B.Adj l.1)) ⊆ P5.filter fun p => ∃ hp : p ∈ P5, K (some ⟨p, hp⟩) l :=
      insert_subset (mem_filter.mpr ⟨mem_insert_self _ _, mem_insert_self _ _, hq_full l⟩)
        fun p hp => mem_filter.mpr ⟨mem_insert_of_mem (mem_filter.mp hp).1, mem_insert_of_mem (mem_filter.mp hp).1,
          hsub (some ⟨p, mem_insert_of_mem (mem_filter.mp hp).1⟩) l (mem_filter.mp hp).2.symm⟩
    have hq_not : q ∉ P4.filter (B.Adj l.1) := fun hm => hq (mem_filter.mp hm).1
    have h1 : 1 + (P4.filter (B.Adj l.1)).card ≤ (P5.filter fun p => ∃ hp : p ∈ P5, K (some ⟨p, hp⟩) l).card := by
      have hle := card_le_card hsub1; rw [card_insert_of_notMem hq_not] at hle; omega
    exact h1.trans (card_le_card_of_injOn (fun p => if hp : p ∈ P5 then some ⟨p, hp⟩ else none)
      (fun p hp => by
        obtain ⟨hp5, _, hK⟩ := mem_filter.mp (mem_coe.mp hp)
        rw [mem_coe]; dsimp only; rw [dite_eq_left hp5]; exact mem_filter.mpr ⟨mem_univ _, hK⟩)
      (fun p1 hp1 p2 hp2 hEq => by
        dsimp only at hEq; rw [dite_eq_left (mem_filter.mp (mem_coe.mp hp1)).1, dite_eq_left (mem_filter.mp (mem_coe.mp hp2)).1] at hEq
        exact congrArg Subtype.val (Option.some.inj hEq)))
  -- Step 3: Every `p ∈ P4` misses `<= 3` of `L6` -> `deg_K (some p) >= 3` -> fills `L6 \ {z}` (`3 + 4 = 7`), then `z` (`5 + 3 = 8`)!
  have hp4_deg3 : ∀ p : P5, p.1 ∈ P4 → 3 ≤ (univ.filter (K (some p))).card := fun p hp4 => by
    have hm3 : (L6.filter fun l => ¬ B.Adj p.1 l).card ≤ 3 :=
      (card_le_card_of_injOn (fun l => (p.1, l))
        (fun l hl => mem_filter.mpr ⟨mem_product.mpr ⟨hp4, (mem_filter.mp hl).1⟩, (mem_filter.mp hl).2⟩)
        (fun _ _ _ _ h => (Prod.mk.inj h).2)).trans hom3
    have hpart := Finset.card_filter_add_card_filter_not (s := L6) (p := B.Adj p.1)
    rw [hL6] at hpart
    exact (by omega : 3 ≤ (L6.filter (B.Adj p.1)).card).trans (hdeg_p_ge p)
  have hord_all : ∀ (p : P5) (l : L6), l.1 ≠ z → K (some p) l := fun p l hlz => by
    rcases mem_insert.mp p.2 with hpq | hp4
    · have : p = qP := Subtype.ext hpq; rw [this]; exact hq_full l
    · by_contra hnot
      have h1 := hp4_deg3 p hp4
      have h2 := (by have := hdegL_ord l.1 l.2 hlz; have := hdeg_l_bump l; omega : 4 ≤ (univ.filter fun a : Option P5 => K a l).card)
      have h3 := hcl (some p) l hnot; omega
  have hall : ∀ (p : P5) (l : L6), K (some p) l := fun p l => by
    by_cases hlz : l.1 = z
    · by_contra hnot
      have hdp5 : 5 ≤ (univ.filter (K (some p))).card := by
        have h1 : (L6.erase z).card = 5 := by rw [card_erase_of_mem (hlz ▸ l.2), hL6]
        exact h1.symm.le.trans (card_le_card_of_injOn (fun y => if hy : y ∈ L6 then ⟨y, hy⟩ else ⟨y0, hy0⟩)
          (fun y hy => by
            have hyE := mem_coe.mp hy; rw [mem_coe]; dsimp only; rw [dite_eq_left (erase_subset _ _ hyE)]
            exact mem_filter.mpr ⟨mem_univ _, hord_all p ⟨y, erase_subset _ _ hyE⟩ (mem_erase.mp hyE).1⟩)
          (fun y1 hy1 y2 hy2 hEq => by
            dsimp only at hEq; rw [dite_eq_left (erase_subset _ _ (mem_coe.mp hy1)), dite_eq_left (erase_subset _ _ (mem_coe.mp hy2))] at hEq
            exact congrArg Subtype.val hEq))
      have hdl3 : 3 ≤ (univ.filter fun a : Option P5 => K a l).card := by
        have h1 : 2 ≤ (P4.filter (B.Adj l.1)).card := by rw [hlz]; exact hdegL_z (hlz ▸ l.2)
        have h2 := hdeg_l_bump l; omega
      have h3 := hcl (some p) l hnot; omega
    · exact hord_all p l hlz
  exact hnoK (oh_one_dummy_complete_has_cycle (by decide) hP5 hL6 hy0 hy1 hy01 hall
    (hsub none ⟨y0, hy0⟩ (Or.inl rfl)) (hsub none ⟨y1, hy1⟩ (Or.inr rfl)))

/-- **§6.4 `Q × L` Blue Star Lemma:**
    No two vertex-disjoint blue edges exist in `Q × L` when `(Q, H)` is a one-hole blue quartet
    (`|H| >= 6`), `|L| >= 6`, `|P| = 5`, every `l ∈ L \ {z}` sees `>= 4` of `P` in blue,
    and every `l ∈ L` sees `>= 3` of `P` in blue. -/
private lemma oh_blue_edges_QL_star {B : SimpleGraph V} {P Q H L : Finset V} {q3 z : V}
    (hP : P.card = 5) (hQ : Q.card = 4) (hH : 6 ≤ H.card) (hL : 6 ≤ L.card)
    (hPQ : Disjoint P Q) (hPH : Disjoint P H) (hPL : Disjoint P L)
    (hQH : Disjoint Q H) (hQL : Disjoint Q L) (hHL : Disjoint H L)
    (_hq3 : q3 ∈ Q)
    (hQord : ∀ q ∈ Q, q ≠ q3 → (H.filter fun h => ¬ B.Adj q h).card ≤ 1)
    (hq3m : (H.filter fun h => ¬ B.Adj q3 h).card ≤ 2)
    (hL_ord : ∀ l ∈ L, l ≠ z → 4 ≤ (P.filter (B.Adj l)).card)
    (hL_all : ∀ l ∈ L, 3 ≤ (P.filter (B.Adj l)).card)
    (hnoB : ¬ (cycleGraph 12 ⊑ B))
    {q1 q2 l1 l2 : V} (hq1 : q1 ∈ Q) (hq2 : q2 ∈ Q) (hq12 : q1 ≠ q2)
    (hl1 : l1 ∈ L) (hl2 : l2 ∈ L) (hl12 : l1 ≠ l2)
    (hB1 : B.Adj q1 l1) (hB2 : B.Adj q2 l2) :
    False := by
  -- Step 1: 4-path `[l1, p1, l3, p2, l2]` through `P × L` using an intact `l3 ∈ L \ {l1, l2, z}`!
  have hl3_pos : 0 < (((L.erase l1).erase l2).erase z).card := by
    have h1 := oh_card_erase_ge L l1
    have h2 := oh_card_erase_ge (L.erase l1) l2
    have h3 := oh_card_erase_ge ((L.erase l1).erase l2) z; omega
  obtain ⟨l3, hl3E⟩ := card_pos.mp hl3_pos
  have hl3L : l3 ∈ L := erase_subset _ _ (erase_subset _ _ (erase_subset _ _ hl3E))
  have hl3z : l3 ≠ z := (mem_erase.mp hl3E).1
  have hl32 : l3 ≠ l2 := (mem_erase.mp (erase_subset _ _ hl3E)).1
  have hl31 : l3 ≠ l1 := (mem_erase.mp (erase_subset _ _ (erase_subset _ _ hl3E))).1
  have hP13 : 2 ≤ (P.filter (B.Adj l1) ∩ P.filter (B.Adj l3)).card := by
    have hu := card_union_add_card_inter (P.filter (B.Adj l1)) (P.filter (B.Adj l3))
    have hle : (P.filter (B.Adj l1) ∪ P.filter (B.Adj l3)).card ≤ P.card :=
      card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
    have h1 := hL_all l1 hl1; have h2 := hL_ord l3 hl3L hl3z; omega
  have hP23 : 2 ≤ (P.filter (B.Adj l2) ∩ P.filter (B.Adj l3)).card := by
    have hu := card_union_add_card_inter (P.filter (B.Adj l2)) (P.filter (B.Adj l3))
    have hle : (P.filter (B.Adj l2) ∪ P.filter (B.Adj l3)).card ≤ P.card :=
      card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
    have h1 := hL_all l2 hl2; have h2 := hL_ord l3 hl3L hl3z; omega
  obtain ⟨p1, hp1I⟩ := card_pos.mp (by omega : 0 < (P.filter (B.Adj l1) ∩ P.filter (B.Adj l3)).card)
  obtain ⟨p2, hp2E⟩ := card_pos.mp (by have := oh_card_erase_ge (P.filter (B.Adj l2) ∩ P.filter (B.Adj l3)) p1; omega :
    0 < ((P.filter (B.Adj l2) ∩ P.filter (B.Adj l3)).erase p1).card)
  have hp1P : p1 ∈ P := (mem_filter.mp (mem_inter.mp hp1I).1).1
  have hBp1l1 : B.Adj l1 p1 := (mem_filter.mp (mem_inter.mp hp1I).1).2
  have hBp1l3 : B.Adj l3 p1 := (mem_filter.mp (mem_inter.mp hp1I).2).2
  have hp2I := erase_subset _ _ hp2E; have hp21 : p2 ≠ p1 := (mem_erase.mp hp2E).1
  have hp2P : p2 ∈ P := (mem_filter.mp (mem_inter.mp hp2I).1).1
  have hBp2l2 : B.Adj l2 p2 := (mem_filter.mp (mem_inter.mp hp2I).1).2
  have hBp2l3 : B.Adj l3 p2 := (mem_filter.mp (mem_inter.mp hp2I).2).2
  -- Step 2: 6-path `[q1, h1, qA, h2, qB, h3, q2]` through `Q × H` (each gap has size `>= 6 - 3 = 3`)!
  have hQrem : ((Q.erase q1).erase q2).card = 2 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hq12.symm, hq2⟩), card_erase_of_mem hq1, hQ]
  obtain ⟨qA, qB, hqAB, hQremEq⟩ := card_eq_two.mp hQrem
  have hqAm : qA ∈ (Q.erase q1).erase q2 := hQremEq.symm ▸ mem_insert_self _ _
  have hqBm : qB ∈ (Q.erase q1).erase q2 := hQremEq.symm ▸ mem_insert_of_mem (mem_singleton_self _)
  have hqAQ : qA ∈ Q := erase_subset _ _ (erase_subset _ _ hqAm)
  have hqBQ : qB ∈ Q := erase_subset _ _ (erase_subset _ _ hqBm)
  have hqA2 : qA ≠ q2 := (mem_erase.mp hqAm).1; have hqA1 : qA ≠ q1 := (mem_erase.mp (erase_subset _ _ hqAm)).1
  have hqB2 : qB ≠ q2 := (mem_erase.mp hqBm).1; have hqB1 : qB ≠ q1 := (mem_erase.mp (erase_subset _ _ hqBm)).1
  have hgap3 : ∀ r1 ∈ Q, ∀ r2 ∈ Q, r1 ≠ r2 → 3 ≤ (H.filter fun h => B.Adj r1 h ∧ B.Adj r2 h).card := fun r1 hr1 r2 hr2 hr12 => by
    have hmiss : (H.filter fun h => ¬ (B.Adj r1 h ∧ B.Adj r2 h)).card ≤ 3 := by
      have hsub : H.filter (fun h => ¬ (B.Adj r1 h ∧ B.Adj r2 h)) ⊆
          (H.filter fun h => ¬ B.Adj r1 h) ∪ (H.filter fun h => ¬ B.Adj r2 h) := fun h hh => by
        have hhH := (mem_filter.mp hh).1; have hnot := (mem_filter.mp hh).2
        by_cases h1 : B.Adj r1 h
        · exact mem_union_right _ (mem_filter.mpr ⟨hhH, fun h2 => hnot ⟨h1, h2⟩⟩)
        · exact mem_union_left _ (mem_filter.mpr ⟨hhH, h1⟩)
      have hle := (card_le_card hsub).trans (card_union_le _ _)
      by_cases e1 : r1 = q3
      · have e2 : r2 ≠ q3 := fun e => hr12 (e1.trans e.symm)
        have h1 : (H.filter fun h => ¬ B.Adj r1 h).card ≤ 2 := e1 ▸ hq3m
        have h2 := hQord r2 hr2 e2; omega
      · have h1 := hQord r1 hr1 e1
        by_cases e2 : r2 = q3
        · have h2 : (H.filter fun h => ¬ B.Adj r2 h).card ≤ 2 := e2 ▸ hq3m; omega
        · have h2 := hQord r2 hr2 e2; omega
    have hpart := Finset.card_filter_add_card_filter_not (s := H) (p := fun h => B.Adj r1 h ∧ B.Adj r2 h); omega
  let G1 := H.filter fun h => B.Adj q1 h ∧ B.Adj qA h
  let G2 := H.filter fun h => B.Adj qA h ∧ B.Adj qB h
  let G3 := H.filter fun h => B.Adj qB h ∧ B.Adj q2 h
  have hG1 : 3 ≤ G1.card := hgap3 q1 hq1 qA hqAQ hqA1.symm
  have hG2 : 3 ≤ G2.card := hgap3 qA hqAQ qB hqBQ hqAB
  have hG3 : 3 ≤ G3.card := hgap3 qB hqBQ q2 hq2 hqB2
  obtain ⟨h1, hh1⟩ := card_pos.mp (by omega : 0 < G1.card)
  obtain ⟨h2, hh2⟩ := card_pos.mp (by have := oh_card_erase_ge G2 h1; omega : 0 < (G2.erase h1).card)
  obtain ⟨h3, hh3⟩ := card_pos.mp (by
    have ha := oh_card_erase_ge G3 h1; have hb := oh_card_erase_ge (G3.erase h1) h2; omega :
    0 < ((G3.erase h1).erase h2).card)
  have hh1F := mem_filter.mp hh1
  have hh2F := mem_filter.mp (erase_subset _ _ hh2); have hh21 : h2 ≠ h1 := (mem_erase.mp hh2).1
  have hh3F := mem_filter.mp (erase_subset _ _ (erase_subset _ _ hh3))
  have hh32 : h3 ≠ h2 := (mem_erase.mp hh3).1; have hh31 : h3 ≠ h1 := (mem_erase.mp (erase_subset _ _ hh3)).1
  -- Step 3: Blue 12-cycle `[l1, p1, l3, p2, l2, q2, h3, qB, h2, qA, h1, q1]`!
  let cyc : List V := [l1, p1, l3, p2, l2, q2, h3, qB, h2, qA, h1, q1]
  have hne : ∀ a b : V,
      ((a ∈ L ∧ b ∈ P) ∨ (a ∈ L ∧ b ∈ Q) ∨ (a ∈ L ∧ b ∈ H) ∨
       (a ∈ P ∧ b ∈ Q) ∨ (a ∈ P ∧ b ∈ H) ∨ (a ∈ Q ∧ b ∈ H)) → a ≠ b := fun a b h e => by
    subst e
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Finset.disjoint_left.mp hPL h2 h1
    · exact Finset.disjoint_left.mp hQL h2 h1
    · exact Finset.disjoint_left.mp hHL h2 h1
    · exact Finset.disjoint_left.mp hPQ h1 h2
    · exact Finset.disjoint_left.mp hPH h1 h2
    · exact Finset.disjoint_left.mp hQH h1 h2
  have hnd : cyc.Nodup := by
    simp only [cyc, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
    refine ⟨⟨hne l1 p1 (Or.inl ⟨hl1, hp1P⟩), hl31.symm, hne l1 p2 (Or.inl ⟨hl1, hp2P⟩), hl12,
      hne l1 q2 (Or.inr (Or.inl ⟨hl1, hq2⟩)), hne l1 h3 (Or.inr (Or.inr (Or.inl ⟨hl1, hh3F.1⟩))),
      hne l1 qB (Or.inr (Or.inl ⟨hl1, hqBQ⟩)), hne l1 h2 (Or.inr (Or.inr (Or.inl ⟨hl1, hh2F.1⟩))),
      hne l1 qA (Or.inr (Or.inl ⟨hl1, hqAQ⟩)), hne l1 h1 (Or.inr (Or.inr (Or.inl ⟨hl1, hh1F.1⟩))),
      hne l1 q1 (Or.inr (Or.inl ⟨hl1, hq1⟩))⟩,
      ⟨(hne l3 p1 (Or.inl ⟨hl3L, hp1P⟩)).symm, hp21.symm, (hne l2 p1 (Or.inl ⟨hl2, hp1P⟩)).symm,
      hne p1 q2 (Or.inr (Or.inr (Or.inr (Or.inl ⟨hp1P, hq2⟩)))), hne p1 h3 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hp1P, hh3F.1⟩))))),
      hne p1 qB (Or.inr (Or.inr (Or.inr (Or.inl ⟨hp1P, hqBQ⟩)))), hne p1 h2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hp1P, hh2F.1⟩))))),
      hne p1 qA (Or.inr (Or.inr (Or.inr (Or.inl ⟨hp1P, hqAQ⟩)))), hne p1 h1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hp1P, hh1F.1⟩))))),
      hne p1 q1 (Or.inr (Or.inr (Or.inr (Or.inl ⟨hp1P, hq1⟩))))⟩,
      ⟨hne l3 p2 (Or.inl ⟨hl3L, hp2P⟩), hl32, hne l3 q2 (Or.inr (Or.inl ⟨hl3L, hq2⟩)),
      hne l3 h3 (Or.inr (Or.inr (Or.inl ⟨hl3L, hh3F.1⟩))), hne l3 qB (Or.inr (Or.inl ⟨hl3L, hqBQ⟩)),
      hne l3 h2 (Or.inr (Or.inr (Or.inl ⟨hl3L, hh2F.1⟩))), hne l3 qA (Or.inr (Or.inl ⟨hl3L, hqAQ⟩)),
      hne l3 h1 (Or.inr (Or.inr (Or.inl ⟨hl3L, hh1F.1⟩))), hne l3 q1 (Or.inr (Or.inl ⟨hl3L, hq1⟩))⟩,
      ⟨(hne l2 p2 (Or.inl ⟨hl2, hp2P⟩)).symm, hne p2 q2 (Or.inr (Or.inr (Or.inr (Or.inl ⟨hp2P, hq2⟩)))),
      hne p2 h3 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hp2P, hh3F.1⟩))))), hne p2 qB (Or.inr (Or.inr (Or.inr (Or.inl ⟨hp2P, hqBQ⟩)))),
      hne p2 h2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hp2P, hh2F.1⟩))))), hne p2 qA (Or.inr (Or.inr (Or.inr (Or.inl ⟨hp2P, hqAQ⟩)))),
      hne p2 h1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hp2P, hh1F.1⟩))))), hne p2 q1 (Or.inr (Or.inr (Or.inr (Or.inl ⟨hp2P, hq1⟩))))⟩,
      ⟨hne l2 q2 (Or.inr (Or.inl ⟨hl2, hq2⟩)), hne l2 h3 (Or.inr (Or.inr (Or.inl ⟨hl2, hh3F.1⟩))),
      hne l2 qB (Or.inr (Or.inl ⟨hl2, hqBQ⟩)), hne l2 h2 (Or.inr (Or.inr (Or.inl ⟨hl2, hh2F.1⟩))),
      hne l2 qA (Or.inr (Or.inl ⟨hl2, hqAQ⟩)), hne l2 h1 (Or.inr (Or.inr (Or.inl ⟨hl2, hh1F.1⟩))),
      hne l2 q1 (Or.inr (Or.inl ⟨hl2, hq1⟩))⟩,
      ⟨hne q2 h3 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hq2, hh3F.1⟩))))), hqB2.symm,
      hne q2 h2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hq2, hh2F.1⟩))))), hqA2.symm,
      hne q2 h1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hq2, hh1F.1⟩))))), hq12.symm⟩,
      ⟨(hne qB h3 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hqBQ, hh3F.1⟩)))))).symm, hh32,
      (hne qA h3 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hqAQ, hh3F.1⟩)))))).symm, hh31,
      (hne q1 h3 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hq1, hh3F.1⟩)))))).symm⟩,
      ⟨hne qB h2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hqBQ, hh2F.1⟩))))), hqAB.symm,
      hne qB h1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hqBQ, hh1F.1⟩))))), hqB1⟩,
      ⟨(hne qA h2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hqAQ, hh2F.1⟩)))))).symm, hh21,
      (hne q1 h2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hq1, hh2F.1⟩)))))).symm⟩,
      ⟨hne qA h1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hqAQ, hh1F.1⟩))))), hqA1⟩,
      (hne q1 h1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hq1, hh1F.1⟩)))))).symm⟩
  have hlen : cyc.length = 12 := rfl
  apply hnoB
  refine (cycle_copy_iff_mod (L := 12) (by decide) B).mpr ⟨fun i => cyc.get ⟨i.val, by omega⟩, ?_, ?_⟩
  · intro i j hEq; exact Fin.ext (congrArg Fin.val ((List.nodup_iff_injective_get.mp hnd) hEq))
  · intro i; fin_cases i
    · exact hBp1l1
    · exact hBp1l3.symm
    · exact hBp2l3
    · exact hBp2l2.symm
    · exact hB2.symm
    · exact hh3F.2.2
    · exact hh3F.2.1.symm
    · exact hh2F.2.2
    · exact hh2F.2.1.symm
    · exact hh1F.2.2
    · exact hh1F.2.1.symm
    · exact hB1

/-- **§6.4 Red `(7 + 4 + 1)`-Cycle Lemma:**
    Given a red 6-path in `P × (Y \ (insert u L))` from `p` to `p'`, `R.Adj p' u`, `R.Adj p l` (`l ∈ L`),
    `u` having `>= 2` red `Q`-neighbors, `l` having `>= 1` red `Q`-neighbor, and `Q × L` having no two
    disjoint blue edges (with at most one hole `(f0, z)` on `Rows × Y`), produces a red `C_12` -> `False`! -/
private lemma oh_red_7_4_1_c12 {R B : SimpleGraph V}
    {Rows Y P Q L : Finset V} {f0 z u p p' l : V}
    (hQ : Q.card = 4) (hL6 : 6 ≤ L.card)
    (hPQ : Disjoint P Q) (hPQ_eq : P ∪ Q = Rows) (hdisj : Disjoint Rows Y)
    (hLsub : L ⊆ Y) (huY : u ∈ Y) (huL : u ∉ L)
    (hcross_all : ∀ r ∈ Rows, ∀ y ∈ Y, ¬ R.Adj r y → ¬ B.Adj r y → r = f0 ∧ y = z)
    (hQL_nd : ∀ q1 ∈ Q, ∀ q2 ∈ Q, q1 ≠ q2 → ∀ l1 ∈ L, ∀ l2 ∈ L, l1 ≠ l2 → ¬ (B.Adj q1 l1 ∧ B.Adj q2 l2))
    (hu_Q2 : 2 ≤ (Q.filter (R.Adj u)).card)
    (_hp : p ∈ P) (_hp' : p' ∈ P) (hRp'u : R.Adj p' u)
    (hsix : ∃ (rs : Fin 4 → V) (ys : Fin 3 → V),
      Function.Injective rs ∧ Function.Injective ys ∧
      (∀ i, rs i ∈ P) ∧ (∀ j, ys j ∈ Y) ∧ (∀ j, ys j ≠ u) ∧ (∀ j, ys j ∉ L) ∧
      rs 0 = p ∧ rs 3 = p' ∧
      ∀ j : Fin 3, R.Adj (rs ⟨j.val, by omega⟩) (ys j) ∧ R.Adj (rs ⟨j.val + 1, by omega⟩) (ys j))
    (hl : l ∈ L) (hRpl : R.Adj p l) (hl_Q1 : ∃ q_l ∈ Q, R.Adj q_l l)
    (hnoR : ¬ (cycleGraph 12 ⊑ R)) :
    False := by
  obtain ⟨rs, ys, hrs, hys, hrP, hyY, hyu, hyL, hrs0, hrs3, hsix_adj⟩ := hsix
  have hPsub : P ⊆ Rows := hPQ_eq ▸ subset_union_left
  have hQsub : Q ⊆ Rows := hPQ_eq ▸ subset_union_right
  -- Shared 12-cycle assembly given `q_u ≠ q_l ∈ Q` and `l' ∈ L.erase l` with `R.Adj q_u u, R.Adj q_u l', R.Adj q_l l', R.Adj q_l l`!
  have hclose : ∀ (q_u q_l l' : V), q_u ∈ Q → q_l ∈ Q → q_u ≠ q_l → l' ∈ L → l' ≠ l →
      R.Adj q_u u → R.Adj q_u l' → R.Adj q_l l' → R.Adj q_l l → False := by
    intro q_u q_l l' hquQ hqlQ hqul hl'L hl'l hRqu_u hRqu_l' hRql_l' hRql_l
    let cyc : List V := [rs 0, ys 0, rs 1, ys 1, rs 2, ys 2, rs 3, u, q_u, l', q_l, l]
    have hPY : ∀ a b, a ∈ P → b ∈ Y → a ≠ b := fun a b ha hb e => Finset.disjoint_left.mp hdisj (hPsub ha) (e ▸ hb)
    have hQY : ∀ a b, a ∈ Q → b ∈ Y → a ≠ b := fun a b ha hb e => Finset.disjoint_left.mp hdisj (hQsub ha) (e ▸ hb)
    have hPQ' : ∀ a b, a ∈ P → b ∈ Q → a ≠ b := fun a b ha hb e => Finset.disjoint_left.mp hPQ ha (e ▸ hb)
    have hnd : cyc.Nodup := by
      simp only [cyc, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
      refine ⟨⟨hPY _ _ (hrP 0) (hyY 0), hrs.ne (by decide), hPY _ _ (hrP 0) (hyY 1), hrs.ne (by decide),
        hPY _ _ (hrP 0) (hyY 2), hrs.ne (by decide), hPY _ _ (hrP 0) huY, hPQ' _ _ (hrP 0) hquQ,
        hPY _ _ (hrP 0) (hLsub hl'L), hPQ' _ _ (hrP 0) hqlQ, hPY _ _ (hrP 0) (hLsub hl)⟩,
        ⟨(hPY _ _ (hrP 1) (hyY 0)).symm, hys.ne (by decide), (hPY _ _ (hrP 2) (hyY 0)).symm, hys.ne (by decide),
        (hPY _ _ (hrP 3) (hyY 0)).symm, hyu 0, (hQY _ _ hquQ (hyY 0)).symm, fun e => hyL 0 (e ▸ hl'L),
        (hQY _ _ hqlQ (hyY 0)).symm, fun e => hyL 0 (e ▸ hl)⟩,
        ⟨hPY _ _ (hrP 1) (hyY 1), hrs.ne (by decide), hPY _ _ (hrP 1) (hyY 2), hrs.ne (by decide),
        hPY _ _ (hrP 1) huY, hPQ' _ _ (hrP 1) hquQ, hPY _ _ (hrP 1) (hLsub hl'L), hPQ' _ _ (hrP 1) hqlQ,
        hPY _ _ (hrP 1) (hLsub hl)⟩,
        ⟨(hPY _ _ (hrP 2) (hyY 1)).symm, hys.ne (by decide), (hPY _ _ (hrP 3) (hyY 1)).symm, hyu 1,
        (hQY _ _ hquQ (hyY 1)).symm, fun e => hyL 1 (e ▸ hl'L), (hQY _ _ hqlQ (hyY 1)).symm, fun e => hyL 1 (e ▸ hl)⟩,
        ⟨hPY _ _ (hrP 2) (hyY 2), hrs.ne (by decide), hPY _ _ (hrP 2) huY, hPQ' _ _ (hrP 2) hquQ,
        hPY _ _ (hrP 2) (hLsub hl'L), hPQ' _ _ (hrP 2) hqlQ, hPY _ _ (hrP 2) (hLsub hl)⟩,
        ⟨(hPY _ _ (hrP 3) (hyY 2)).symm, hyu 2, (hQY _ _ hquQ (hyY 2)).symm, fun e => hyL 2 (e ▸ hl'L),
        (hQY _ _ hqlQ (hyY 2)).symm, fun e => hyL 2 (e ▸ hl)⟩,
        ⟨hPY _ _ (hrP 3) huY, hPQ' _ _ (hrP 3) hquQ, hPY _ _ (hrP 3) (hLsub hl'L), hPQ' _ _ (hrP 3) hqlQ,
        hPY _ _ (hrP 3) (hLsub hl)⟩,
        ⟨(hQY _ _ hquQ huY).symm, fun e => huL (e ▸ hl'L), (hQY _ _ hqlQ huY).symm, fun e => huL (e ▸ hl)⟩,
        ⟨hQY _ _ hquQ (hLsub hl'L), hqul, hQY _ _ hquQ (hLsub hl)⟩,
        ⟨(hQY _ _ hqlQ (hLsub hl'L)).symm, hl'l⟩,
        hQY _ _ hqlQ (hLsub hl)⟩
    have hlen : cyc.length = 12 := rfl
    apply hnoR
    refine (cycle_copy_iff_mod (L := 12) (by decide) R).mpr ⟨fun i => cyc.get ⟨i.val, by omega⟩, ?_, ?_⟩
    · intro i j hEq; exact Fin.ext (congrArg Fin.val ((List.nodup_iff_injective_get.mp hnd) hEq))
    · intro i; fin_cases i
      · exact (hsix_adj 0).1
      · exact (hsix_adj 0).2.symm
      · exact (hsix_adj 1).1
      · exact (hsix_adj 1).2.symm
      · exact (hsix_adj 2).1
      · exact (hsix_adj 2).2.symm
      · dsimp only [cyc]; rw [hrs3]; exact hRp'u
      · exact hRqu_u.symm
      · exact hRqu_l'
      · exact hRql_l'.symm
      · exact hRql_l
      · dsimp only [cyc]; rw [hrs0]; exact hRpl.symm
  -- Apply star dichotomy to `Q × L` in `B`!
  rcases oh_bip_no_two_disj_is_star hQL_nd with hem | ⟨qStar, hqStarQ, hstarQ⟩ | ⟨lStar, hlStarL, hstarL⟩
  · -- Empty `Q × L` blue edges: pick any `q_l`, `q_u ≠ q_l`, and intact `l' ∈ (L.erase l).erase z`!
    obtain ⟨q_l, hqlQ, hRql_l⟩ := hl_Q1
    obtain ⟨q_u, hquE⟩ := card_pos.mp (by have := oh_card_erase_ge (Q.filter (R.Adj u)) q_l; omega : 0 < ((Q.filter (R.Adj u)).erase q_l).card)
    have hquQ : q_u ∈ Q := (mem_filter.mp (erase_subset _ _ hquE)).1
    have hRqu_u : R.Adj q_u u := (mem_filter.mp (erase_subset _ _ hquE)).2.symm
    have hqul : q_u ≠ q_l := (mem_erase.mp hquE).1
    obtain ⟨l', hl'E⟩ := card_pos.mp (by
      have h1 := oh_card_erase_ge L l; have h2 := oh_card_erase_ge (L.erase l) z; omega : 0 < ((L.erase l).erase z).card)
    have hl'L : l' ∈ L := erase_subset _ _ (erase_subset _ _ hl'E)
    have hl'z : l' ≠ z := (mem_erase.mp hl'E).1; have hl'l : l' ≠ l := (mem_erase.mp (erase_subset _ _ hl'E)).1
    have hRqu_l' : R.Adj q_u l' := by
      by_contra hn; exact hl'z (hcross_all q_u (hQsub hquQ) l' (hLsub hl'L) hn (hem q_u hquQ l' hl'L)).2
    have hRql_l' : R.Adj q_l l' := by
      by_contra hn; exact hl'z (hcross_all q_l (hQsub hqlQ) l' (hLsub hl'L) hn (hem q_l hqlQ l' hl'L)).2
    exact hclose q_u q_l l' hquQ hqlQ hqul hl'L hl'l hRqu_u hRqu_l' hRql_l' hRql_l
  · -- Row-centred blue star at `qStar ∈ Q`: work inside `Q3 := Q.erase qStar`!
    let Q3 : Finset V := Q.erase qStar
    have hQ3c : Q3.card = 3 := by rw [card_erase_of_mem hqStarQ, hQ]
    have hQ3_noB : ∀ q ∈ Q3, ∀ x ∈ L, ¬ B.Adj q x := fun q hq => hstarQ q (erase_subset _ _ hq) (mem_erase.mp hq).1
    have hu_Q3 : 1 ≤ (Q3.filter (R.Adj u)).card := by
      have hsub : (Q.filter (R.Adj u)).erase qStar ⊆ Q3.filter (R.Adj u) := fun q hq =>
        mem_filter.mpr ⟨mem_erase.mpr ⟨(mem_erase.mp hq).1, (mem_filter.mp (erase_subset _ _ hq)).1⟩, (mem_filter.mp (erase_subset _ _ hq)).2⟩
      have h1 := oh_card_erase_ge (Q.filter (R.Adj u)) qStar; have h2 := card_le_card hsub; omega
    have hl_Q3 : 2 ≤ (Q3.filter (R.Adj l)).card := by
      have hm1 : (Q3.filter fun q => ¬ R.Adj l q).card ≤ 1 := by
        have hsub : Q3.filter (fun q => ¬ R.Adj l q) ⊆ {f0} := fun q hq => by
          rw [mem_singleton]; exact (hcross_all q (hQsub (erase_subset _ _ (mem_filter.mp hq).1)) l (hLsub hl)
            (fun h => (mem_filter.mp hq).2 h.symm) (hQ3_noB q (mem_filter.mp hq).1 l hl)).1
        exact (card_le_card hsub).trans (by simp)
      have hpart := Finset.card_filter_add_card_filter_not (s := Q3) (p := R.Adj l); omega
    obtain ⟨q_u, hquF⟩ := card_pos.mp (by omega : 0 < (Q3.filter (R.Adj u)).card)
    have hqu3 : q_u ∈ Q3 := (mem_filter.mp hquF).1; have hRqu_u : R.Adj q_u u := (mem_filter.mp hquF).2.symm
    obtain ⟨q_l, hqlE⟩ := card_pos.mp (by have := oh_card_erase_ge (Q3.filter (R.Adj l)) q_u; omega : 0 < ((Q3.filter (R.Adj l)).erase q_u).card)
    have hql3 : q_l ∈ Q3 := (mem_filter.mp (erase_subset _ _ hqlE)).1; have hRql_l : R.Adj q_l l := (mem_filter.mp (erase_subset _ _ hqlE)).2.symm
    have hqul : q_u ≠ q_l := (mem_erase.mp hqlE).1.symm
    obtain ⟨l', hl'E⟩ := card_pos.mp (by
      have h1 := oh_card_erase_ge L l; have h2 := oh_card_erase_ge (L.erase l) z; omega : 0 < ((L.erase l).erase z).card)
    have hl'L : l' ∈ L := erase_subset _ _ (erase_subset _ _ hl'E)
    have hl'z : l' ≠ z := (mem_erase.mp hl'E).1; have hl'l : l' ≠ l := (mem_erase.mp (erase_subset _ _ hl'E)).1
    have hRqu_l' : R.Adj q_u l' := by
      by_contra hn; exact hl'z (hcross_all q_u (hQsub (erase_subset _ _ hqu3)) l' (hLsub hl'L) hn (hQ3_noB q_u hqu3 l' hl'L)).2
    have hRql_l' : R.Adj q_l l' := by
      by_contra hn; exact hl'z (hcross_all q_l (hQsub (erase_subset _ _ hql3)) l' (hLsub hl'L) hn (hQ3_noB q_l hql3 l' hl'L)).2
    exact hclose q_u q_l l' (erase_subset _ _ hqu3) (erase_subset _ _ hql3) hqul hl'L hl'l hRqu_u hRqu_l' hRql_l' hRql_l
  · -- Label-centred blue star at `lStar ∈ L`: pick intact `l' ∈ ((L.erase l).erase lStar).erase z`!
    obtain ⟨q_l, hqlQ, hRql_l⟩ := hl_Q1
    obtain ⟨q_u, hquE⟩ := card_pos.mp (by have := oh_card_erase_ge (Q.filter (R.Adj u)) q_l; omega : 0 < ((Q.filter (R.Adj u)).erase q_l).card)
    have hquQ : q_u ∈ Q := (mem_filter.mp (erase_subset _ _ hquE)).1
    have hRqu_u : R.Adj q_u u := (mem_filter.mp (erase_subset _ _ hquE)).2.symm
    have hqul : q_u ≠ q_l := (mem_erase.mp hquE).1
    obtain ⟨l', hl'E⟩ := card_pos.mp (by
      have h1 := oh_card_erase_ge L l; have h2 := oh_card_erase_ge (L.erase l) lStar
      have h3 := oh_card_erase_ge ((L.erase l).erase lStar) z; omega : 0 < (((L.erase l).erase lStar).erase z).card)
    have hl'L : l' ∈ L := erase_subset _ _ (erase_subset _ _ (erase_subset _ _ hl'E))
    have hl'z : l' ≠ z := (mem_erase.mp hl'E).1
    have hl'star : l' ≠ lStar := (mem_erase.mp (erase_subset _ _ hl'E)).1
    have hl'l : l' ≠ l := (mem_erase.mp (erase_subset _ _ (erase_subset _ _ hl'E))).1
    have hRqu_l' : R.Adj q_u l' := by
      by_contra hn; exact hl'z (hcross_all q_u (hQsub hquQ) l' (hLsub hl'L) hn (hstarL l' hl'L hl'star q_u hquQ)).2
    have hRql_l' : R.Adj q_l l' := by
      by_contra hn; exact hl'z (hcross_all q_l (hQsub hqlQ) l' (hLsub hl'L) hn (hstarL l' hl'L hl'star q_l hqlQ)).2
    exact hclose q_u q_l l' hquQ hqlQ hqul hl'L hl'l hRqu_u hRqu_l' hRql_l' hRql_l

/-- **§6.4 Seven-by-Seven Without `u`:**
    `|D| = 7`, `|L| = 7`, one-hole blue quartet `(Q, D, q3)`, every `l ∈ L` having `<= 1` red link to `D`
    and `<= 1` red neighbor in `P` -> `cycleGraph 12 ⊑ G`! -/
private lemma oh_case_7x7_no_u {R B G : SimpleGraph V}
    (hcov : ∀ u v : V, u ≠ v → R.Adj u v ∨ B.Adj u v ∨ G.Adj u v)
    {Rows Y P Q D L : Finset V} {f0 z q3 : V}
    (hP : P.card = 5) (hQ : Q.card = 4) (hD : D.card = 7) (hL : L.card = 7)
    (hPQ : Disjoint P Q) (hPQ_eq : P ∪ Q = Rows)
    (hDL : Disjoint D L) (hDL_eq : D ∪ L = Y) (hdisj : Disjoint Rows Y)
    (hcross_all : ∀ r ∈ Rows, ∀ y ∈ Y, ¬ R.Adj r y → ¬ B.Adj r y → r = f0 ∧ y = z)
    (hq3 : q3 ∈ Q)
    (hQord : ∀ q ∈ Q, q ≠ q3 → (D.filter fun d => ¬ B.Adj q d).card ≤ 1)
    (hq3m : (D.filter fun d => ¬ B.Adj q3 d).card ≤ 2)
    (hDdegQ : ∀ d ∈ D, 2 ≤ (Q.filter (B.Adj d)).card)
    (hR_out : ∀ l ∈ L, (D.filter (R.Adj l)).card ≤ 1)
    (hL_r1 : ∀ l ∈ L, (P.filter (R.Adj l)).card ≤ 1)
    (hnoR : ¬ (cycleGraph 12 ⊑ R)) (hnoB : ¬ (cycleGraph 12 ⊑ B)) :
    cycleGraph 12 ⊑ G := by
  have hPsub : P ⊆ Rows := hPQ_eq ▸ subset_union_left
  have hQsub : Q ⊆ Rows := hPQ_eq ▸ subset_union_right
  have hDsub : D ⊆ Y := hDL_eq ▸ subset_union_left
  have hLsub : L ⊆ Y := hDL_eq ▸ subset_union_right
  have hPD : Disjoint P D := Disjoint.mono hPsub hDsub hdisj
  have hPL : Disjoint P L := Disjoint.mono hPsub hLsub hdisj
  have hQD : Disjoint Q D := Disjoint.mono hQsub hDsub hdisj
  have hQL : Disjoint Q L := Disjoint.mono hQsub hLsub hdisj
  -- Blue degrees of `L` into `P`: `>= 4` for `l ≠ z`, `>= 3` for all `l ∈ L`!
  have hL_blue_ord : ∀ l ∈ L, l ≠ z → 4 ≤ (P.filter (B.Adj l)).card := fun l hl hlz => by
    have hsub : P.filter (fun p => ¬ R.Adj l p) ⊆ P.filter (B.Adj l) := fun p hp =>
      mem_filter.mpr ⟨(mem_filter.mp hp).1, by
        by_contra hnB; exact hlz (hcross_all p (hPsub (mem_filter.mp hp).1) l (hLsub hl)
          (fun h => (mem_filter.mp hp).2 h.symm) (fun h => hnB h.symm)).2⟩
    have hpart := Finset.card_filter_add_card_filter_not (s := P) (p := R.Adj l)
    have := card_le_card hsub; have := hL_r1 l hl; omega
  have hL_blue_all : ∀ l ∈ L, 3 ≤ (P.filter (B.Adj l)).card := fun l hl => by
    have hm2 : (P.filter fun p => ¬ B.Adj l p).card ≤ 2 := by
      have hsub : P.filter (fun p => ¬ B.Adj l p) ⊆ insert f0 (P.filter (R.Adj l)) := fun p hp => by
        by_cases hR : R.Adj l p
        · exact mem_insert_of_mem (mem_filter.mpr ⟨(mem_filter.mp hp).1, hR⟩)
        · exact (hcross_all p (hPsub (mem_filter.mp hp).1) l (hLsub hl) (fun h => hR h.symm)
            (fun h => (mem_filter.mp hp).2 h.symm)).1 ▸ mem_insert_self _ _
      exact (card_le_card hsub).trans ((card_insert_le _ _).trans (by have := hL_r1 l hl; omega))
    have hpart := Finset.card_filter_add_card_filter_not (s := P) (p := B.Adj l); omega
  -- Every two `l1 ≠ l2 ∈ L` share a blue row in `P` (`4 + 3 = 7 > 5`)!
  have hshare : ∀ l1 ∈ L, ∀ l2 ∈ L, l1 ≠ l2 → ∃ p : V, p ∉ Q ∧ p ∉ D ∧ p ∉ L ∧ B.Adj p l1 ∧ B.Adj p l2 :=
    fun l1 hl1 l2 hl2 hne => by
      have hsum7 : 7 ≤ (P.filter (B.Adj l1)).card + (P.filter (B.Adj l2)).card := by
        by_cases e1 : l1 = z
        · have e2 : l2 ≠ z := fun e => hne (e1.trans e.symm)
          have := hL_blue_all l1 hl1; have := hL_blue_ord l2 hl2 e2; omega
        · have := hL_blue_ord l1 hl1 e1; have := hL_blue_all l2 hl2; omega
      have hinter : 0 < (P.filter (B.Adj l1) ∩ P.filter (B.Adj l2)).card := by
        have hu := card_union_add_card_inter (P.filter (B.Adj l1)) (P.filter (B.Adj l2))
        have hle : (P.filter (B.Adj l1) ∪ P.filter (B.Adj l2)).card ≤ P.card :=
          card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
        omega
      obtain ⟨p, hp⟩ := card_pos.mp hinter
      have hpP := (mem_filter.mp (mem_inter.mp hp).1).1
      exact ⟨p, Finset.disjoint_left.mp hPQ hpP, Finset.disjoint_left.mp hPD hpP, Finset.disjoint_left.mp hPL hpP,
        (mem_filter.mp (mem_inter.mp hp).1).2.symm, (mem_filter.mp (mem_inter.mp hp).2).2.symm⟩
  -- Blue edges `D × L` have no two disjoint edges -> empty or star!
  have hDL_nd : ∀ d1 ∈ D, ∀ d2 ∈ D, d1 ≠ d2 → ∀ l1 ∈ L, ∀ l2 ∈ L, l1 ≠ l2 → ¬ (B.Adj d1 l1 ∧ B.Adj d2 l2) :=
    fun d1 hd1 d2 hd2 hd12 l1 hl1 l2 hl2 hl12 ⟨h1, h2⟩ =>
      oh_blue_cross_no_two_disjoint hQ (by omega) hQD hDL hQL hq3 hQord hq3m hDdegQ hshare hnoB
        hd1 hd2 hd12 hl1 hl2 hl12 h1 h2
  -- Branch 1: Every `d ∈ D` has `<= 1` blue link to `L` -> `seven_by_seven_deg1_green_c12`!
  by_cases hB1 : ∀ d ∈ D, (L.filter (B.Adj d)).card ≤ 1
  · exact seven_by_seven_deg1_green_c12 hD hL hDL
      (fun d hd l hl => hcov d l (fun e => Finset.disjoint_left.mp hDL hd (e ▸ hl))) hR_out hB1
  push Not at hB1
  obtain ⟨d0, hd0D, hd0_B2⟩ := hB1
  -- Since `d0` has `>= 2` blue links to `L`, EVERY `d ∈ D' := D.erase d0` has ZERO blue links to `L`!
  let D' : Finset V := D.erase d0
  have hD'c : D'.card = 6 := by rw [card_erase_of_mem hd0D, hD]
  have hD'_noB : ∀ d ∈ D', ∀ l ∈ L, ¬ B.Adj d l := fun d hd l hl hBdl => by
    obtain ⟨l0, hl0E⟩ := card_pos.mp (by have := oh_card_erase_ge (L.filter (B.Adj d0)) l; omega : 0 < ((L.filter (B.Adj d0)).erase l).card)
    exact hDL_nd d0 hd0D d (erase_subset _ _ hd) (mem_erase.mp hd).1.symm
      l0 (mem_filter.mp (erase_subset _ _ hl0E)).1 l hl (mem_erase.mp hl0E).1
      ⟨(mem_filter.mp (erase_subset _ _ hl0E)).2, hBdl⟩
  -- Branch 2a: Every `v ∈ D'` sees `<= 5` of `L` in `R` -> delete one red neighbor of a max-deg vertex in `D'`, close `6 × 6` green!
  by_cases hex6 : ∃ v ∈ D', 6 ≤ (L.filter (R.Adj v)).card
  · -- Branch 2b: Some `v ∈ D'` sees `>= 6` of `L` in `R`!
    obtain ⟨v, hvD', hvR6⟩ := hex6
    have hvD : v ∈ D := erase_subset _ _ hvD'
    -- Pick 2 blue neighbors `b1 ≠ b2 ∈ L` of `d0` and a 6-subset `L6 ⊆ L` containing both!
    obtain ⟨b1, hb1F, b2, hb2F, hb12⟩ := one_lt_card.mp (by omega : 1 < (L.filter (B.Adj d0)).card)
    have hb1L := (mem_filter.mp hb1F).1; have hBd0b1 := (mem_filter.mp hb1F).2
    have hb2L := (mem_filter.mp hb2F).1; have hBd0b2 := (mem_filter.mp hb2F).2
    obtain ⟨l_out, hl_outE⟩ := card_pos.mp (by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hb12.symm, hb2L⟩), card_erase_of_mem hb1L, hL]; omega :
      0 < ((L.erase b1).erase b2).card)
    let L6 : Finset V := L.erase l_out
    have hL6c : L6.card = 6 := by rw [card_erase_of_mem (erase_subset _ _ (erase_subset _ _ hl_outE)), hL]
    have hL6sub : L6 ⊆ L := erase_subset _ _
    have hb1L6 : b1 ∈ L6 := mem_erase.mpr ⟨(mem_erase.mp (erase_subset _ _ hl_outE)).1.symm, hb1L⟩
    have hb2L6 : b2 ∈ L6 := mem_erase.mpr ⟨(mem_erase.mp hl_outE).1.symm, hb2L⟩
    -- No 5-subset `P5 ⊆ Rows` has a blue 10-path on `L6` between `b1` and `b2` (closes via `d0`)!
    have hno_Bpath : ∀ P5 : Finset V, P5 ⊆ Rows →
        ¬ HasBipPath (fun (p : P5) (l : L6) => B.Adj p.1 l.1) 5 ⟨b1, hb1L6⟩ ⟨b2, hb2L6⟩ := fun P5 hP5s hp =>
      hnoB (bipPath5_with_apex_c12 hb1L6 hb2L6 (Disjoint.mono hP5s (hL6sub.trans hLsub) hdisj)
        (Finset.disjoint_right.mp (Disjoint.mono_left hP5s hdisj) (hDsub hd0D))
        (fun hm => Finset.disjoint_left.mp hDL hd0D (hL6sub hm)) hp hBd0b1 hBd0b2)
    -- Therefore `oh_blue_ten_path_on_L6` fails on `(P, L6)` -> some `p0 ∈ P` has `<= 2` blue neighbors in `L6`!
    have hex_p0 : ∃ p0 ∈ P, (L6.filter (B.Adj p0)).card ≤ 2 := by
      by_contra hall3; push Not at hall3
      exact hno_Bpath P hPsub (oh_blue_ten_path_on_L6 hP hL6c (fun p hp => hall3 p hp)
        (fun l hl hlz => hL_blue_ord l (hL6sub hl) hlz) (fun hz => hL_blue_all z (hL6sub hz)) hb1L6 hb2L6 hb12)
    obtain ⟨p0, hp0P, hp0_B2⟩ := hex_p0
    -- `p0` has `>= 3` red neighbors in `L6`, AND `P4 := P.erase p0` has `<= 3` blue omissions on `L6`!
    have hp0_R3 : 3 ≤ (L6.filter (R.Adj p0)).card := by
      have hsub : L6.filter (fun l => ¬ B.Adj p0 l) ⊆ insert z (L6.filter (R.Adj p0)) := fun l hl => by
        by_cases hR : R.Adj p0 l
        · exact mem_insert_of_mem (mem_filter.mpr ⟨(mem_filter.mp hl).1, hR⟩)
        · exact (hcross_all p0 (hPsub hp0P) l (hLsub (hL6sub (mem_filter.mp hl).1)) hR (mem_filter.mp hl).2).2 ▸ mem_insert_self _ _
      have hpart := Finset.card_filter_add_card_filter_not (s := L6) (p := B.Adj p0)
      have hle := (card_le_card hsub).trans (card_insert_le _ _); omega
    let P4 : Finset V := P.erase p0
    have hP4c : P4.card = 4 := by rw [card_erase_of_mem hp0P, hP]
    have hP4_om3 : ((P4 ×ˢ L6).filter fun e => ¬ B.Adj e.1 e.2).card ≤ 3 := by
      -- Every `l ∈ L6` with `R.Adj p0 l` already used its sole `P`-red edge at `p0`, so has 0 red edges in `P4`!
      have hR_P4_eq : ∀ l ∈ L6, (P4.filter (R.Adj l)).card ≤ if R.Adj p0 l then 0 else 1 := fun l hl => by
        split_ifs with hR0
        · exact Nat.le_zero.mpr (card_eq_zero.mpr (filter_eq_empty_iff.mpr fun p hp hRl => by
            have hsub2 : ({p0, p} : Finset V) ⊆ P.filter (R.Adj l) :=
              insert_subset (mem_filter.mpr ⟨hp0P, hR0.symm⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨erase_subset _ _ hp, hRl⟩))
            have hle := card_le_card hsub2; rw [card_pair (mem_erase.mp hp).1.symm] at hle; have := hL_r1 l (hL6sub hl); omega))
        · exact (card_le_card (filter_subset_filter _ (erase_subset p0 P))).trans (hL_r1 l (hL6sub hl))
      have hsum_R_P4 : ((P4 ×ˢ L6).filter fun e => R.Adj e.1 e.2).card ≤ 6 - (L6.filter (R.Adj p0)).card := by
        have hprod : ((P4 ×ˢ L6).filter fun e => R.Adj e.1 e.2).card = ∑ l ∈ L6, (P4.filter (R.Adj l)).card := by
          rw [card_filter, Finset.sum_product_right]
          exact sum_congr rfl fun l _ => by
            rw [card_filter]; exact sum_congr rfl fun p _ => if_congr ⟨fun h => h.symm, fun h => h.symm⟩ rfl rfl
        rw [hprod]
        calc ∑ l ∈ L6, (P4.filter (R.Adj l)).card
            ≤ ∑ l ∈ L6, (if R.Adj p0 l then 0 else 1) := sum_le_sum hR_P4_eq
          _ = (L6.filter fun l => ¬ R.Adj p0 l).card := by
            rw [card_filter]; exact sum_congr rfl fun l _ => by split_ifs <;> rfl
          _ = 6 - (L6.filter (R.Adj p0)).card := by
            have := Finset.card_filter_add_card_filter_not (s := L6) (p := R.Adj p0); omega
      by_cases hhole_p0 : ∃ l ∈ L6, ¬ R.Adj p0 l ∧ ¬ B.Adj p0 l
      · -- The sole hole is at `p0`, so `P4 × L6` has ZERO holes -> non-blue = red `<= 6 - 3 = 3`!
        obtain ⟨lh, hlhL6, hnr, hnb⟩ := hhole_p0
        have hp0_eq : p0 = f0 := (hcross_all p0 (hPsub hp0P) lh (hLsub (hL6sub hlhL6)) hnr hnb).1
        have hsub : (P4 ×ˢ L6).filter (fun e => ¬ B.Adj e.1 e.2) ⊆ (P4 ×ˢ L6).filter fun e => R.Adj e.1 e.2 := fun e he => by
          have heP4 := (mem_product.mp (mem_filter.mp he).1).1; have heL6 := (mem_product.mp (mem_filter.mp he).1).2
          refine mem_filter.mpr ⟨(mem_filter.mp he).1, ?_⟩
          by_contra hnR
          exact (mem_erase.mp heP4).1 ((hcross_all e.1 (hPsub (erase_subset _ _ heP4)) e.2 (hLsub (hL6sub heL6)) hnR (mem_filter.mp he).2).1.trans hp0_eq.symm)
        exact (card_le_card hsub).trans (by omega)
      · -- No hole at `p0`, so `p0` has `>= 4` red neighbors in `L6` -> `<= 2` red + `<= 1` hole `<= 3`!
        push Not at hhole_p0
        have hp0_R4 : 4 ≤ (L6.filter (R.Adj p0)).card := by
          have hsub : L6.filter (fun l => ¬ B.Adj p0 l) ⊆ L6.filter (R.Adj p0) := fun l hl =>
            mem_filter.mpr ⟨(mem_filter.mp hl).1, by by_contra hnR; exact (mem_filter.mp hl).2 (hhole_p0 l (mem_filter.mp hl).1 hnR)⟩
          have hpart := Finset.card_filter_add_card_filter_not (s := L6) (p := B.Adj p0)
          have := card_le_card hsub; omega
        have hsub : (P4 ×ˢ L6).filter (fun e => ¬ B.Adj e.1 e.2) ⊆
            insert (f0, z) ((P4 ×ˢ L6).filter fun e => R.Adj e.1 e.2) := fun e he => by
          by_cases hR : R.Adj e.1 e.2
          · exact mem_insert_of_mem (mem_filter.mpr ⟨(mem_filter.mp he).1, hR⟩)
          · have hfz := hcross_all e.1 (hPsub (erase_subset _ _ (mem_product.mp (mem_filter.mp he).1).1))
              e.2 (hLsub (hL6sub (mem_product.mp (mem_filter.mp he).1).2)) hR (mem_filter.mp he).2
            have hEq : e = (f0, z) := Prod.ext hfz.1 hfz.2
            rw [hEq]; exact mem_insert_self _ _
        exact (card_le_card hsub).trans ((card_insert_le _ _).trans (by omega))
    -- Therefore NO `q ∈ Q` has `>= 4` blue neighbors in `L6` (by `oh_blue_ten_path_swap_q`)!
    have hQ_B3 : ∀ q ∈ Q, (L6.filter (B.Adj q)).card ≤ 3 := fun q hq => by
      by_contra hge4
      have hL_P4_ord : ∀ l ∈ L6, l ≠ z → 3 ≤ (P4.filter (B.Adj l)).card := fun l hl hlz => by
        have h1 := oh_card_erase_ge (P.filter (B.Adj l)) p0
        have h2 := hL_blue_ord l (hL6sub hl) hlz
        have hsub : (P.filter (B.Adj l)).erase p0 ⊆ P4.filter (B.Adj l) := fun p hp =>
          mem_filter.mpr ⟨mem_erase.mpr ⟨(mem_erase.mp hp).1, (mem_filter.mp (erase_subset _ _ hp)).1⟩, (mem_filter.mp (erase_subset _ _ hp)).2⟩
        have := card_le_card hsub; omega
      have hL_P4_z : z ∈ L6 → 2 ≤ (P4.filter (B.Adj z)).card := fun hz => by
        have h1 := oh_card_erase_ge (P.filter (B.Adj z)) p0
        have h2 := hL_blue_all z (hL6sub hz)
        have hsub : (P.filter (B.Adj z)).erase p0 ⊆ P4.filter (B.Adj z) := fun p hp =>
          mem_filter.mpr ⟨mem_erase.mpr ⟨(mem_erase.mp hp).1, (mem_filter.mp (erase_subset _ _ hp)).1⟩, (mem_filter.mp (erase_subset _ _ hp)).2⟩
        have := card_le_card hsub; omega
      exact hno_Bpath (insert q P4) (insert_subset (hQsub hq) ((erase_subset _ _).trans hPsub))
        (oh_blue_ten_path_swap_q hP4c (fun hm => Finset.disjoint_left.mp hPQ (erase_subset _ _ hm) hq) hL6c
          hP4_om3 hL_P4_ord hL_P4_z (by omega) hb1L6 hb2L6 hb12)
    -- Apply `oh_blue_edges_QL_star` to `Q × L`!
    have hQL_nd : ∀ q1 ∈ Q, ∀ q2 ∈ Q, q1 ≠ q2 → ∀ l1 ∈ L, ∀ l2 ∈ L, l1 ≠ l2 → ¬ (B.Adj q1 l1 ∧ B.Adj q2 l2) :=
      fun q1 hq1 q2 hq2 hq12 l1 hl1 l2 hl2 hl12 ⟨h1, h2⟩ =>
        oh_blue_edges_QL_star hP hQ (by omega) (by omega) hPQ hPD hPL hQD hQL hDL hq3 hQord hq3m
          hL_blue_ord hL_blue_all hnoB hq1 hq2 hq12 hl1 hl2 hl12 h1 h2
    -- Helper for Empty / Label-centred `Q × L` blue star: delete `lStar`, apply `oh_blue_two_outside_deg2` in `R` to `p0` and `v`!
    have hcase_no_row_star : ∀ lStar ∈ L, (∀ l ∈ L, l ≠ lStar → ∀ q ∈ Q, ¬ B.Adj q l) → False := fun lStar hlStar hnoB_QL => by
      let L6' : Finset V := L.erase lStar
      have hL6'c : L6'.card = 6 := by rw [card_erase_of_mem hlStar, hL]
      have hQ_R_miss1 : ∀ q ∈ Q, (L6'.filter fun l => ¬ R.Adj q l).card ≤ 1 := fun q hq => by
        have hsub : L6'.filter (fun l => ¬ R.Adj q l) ⊆ {z} := fun l hl => by
          rw [mem_singleton]; exact (hcross_all q (hQsub hq) l (hLsub (erase_subset _ _ (mem_filter.mp hl).1))
            (mem_filter.mp hl).2 (hnoB_QL l (erase_subset _ _ (mem_filter.mp hl).1) (mem_erase.mp (mem_filter.mp hl).1).1 q hq)).2
        exact (card_le_card hsub).trans (by simp)
      have hL6'_Rdeg2 : ∀ l ∈ L6', 2 ≤ (Q.filter (R.Adj l)).card := fun l hl => by
        have hm1 : (Q.filter fun q => ¬ R.Adj l q).card ≤ 1 := by
          have hsub : Q.filter (fun q => ¬ R.Adj l q) ⊆ {f0} := fun q hq => by
            rw [mem_singleton]; exact (hcross_all q (hQsub (mem_filter.mp hq).1) l (hLsub (erase_subset _ _ hl))
              (fun h => (mem_filter.mp hq).2 h.symm) (hnoB_QL l (erase_subset _ _ hl) (mem_erase.mp hl).1 q (mem_filter.mp hq).1)).1
          exact (card_le_card hsub).trans (by simp)
        have hpart := Finset.card_filter_add_card_filter_not (s := Q) (p := R.Adj l); omega
      have hp0_L6' : 2 ≤ (L6'.filter (R.Adj p0)).card := by
        have hsub : (L6.filter (R.Adj p0)).erase lStar ⊆ L6'.filter (R.Adj p0) := fun l hl =>
          mem_filter.mpr ⟨mem_erase.mpr ⟨(mem_erase.mp hl).1, hL6sub (mem_filter.mp (erase_subset _ _ hl)).1⟩, (mem_filter.mp (erase_subset _ _ hl)).2⟩
        have h1 := oh_card_erase_ge (L6.filter (R.Adj p0)) lStar; have h2 := card_le_card hsub; omega
      have hv_L6' : 5 ≤ (L6'.filter (R.Adj v)).card := by
        have hsub : (L.filter (R.Adj v)).erase lStar ⊆ L6'.filter (R.Adj v) := fun l hl =>
          mem_filter.mpr ⟨mem_erase.mpr ⟨(mem_erase.mp hl).1, (mem_filter.mp (erase_subset _ _ hl)).1⟩, (mem_filter.mp (erase_subset _ _ hl)).2⟩
        have h1 := oh_card_erase_ge (L.filter (R.Adj v)) lStar; have h2 := card_le_card hsub; omega
      have h2 := (oh_blue_two_outside_deg2 (B := R) (Q := Q) (H := L6') hQ (by omega)
        (Disjoint.mono_right (erase_subset _ _) hQL) hq3
        (fun q hq _ => hQ_R_miss1 q hq) ((hQ_R_miss1 q3 hq3).trans (by omega)) hL6'_Rdeg2 hnoR
        (fun (e : v = p0) => Finset.disjoint_left.mp hPD hp0P (e ▸ hvD))
        (Finset.disjoint_right.mp hQD hvD) (fun hm => Finset.disjoint_left.mp hDL hvD (erase_subset _ _ hm))
        (Finset.disjoint_left.mp hPQ hp0P) (fun hm => Finset.disjoint_left.mp hPL hp0P (erase_subset _ _ hm))
        (by omega) hp0_L6').2
      omega
    rcases oh_bip_no_two_disj_is_star hQL_nd with hem | ⟨q0, hq0Q, hstarQ⟩ | ⟨lStar, hlStarL, hstarL⟩
    · obtain ⟨l0, hl0⟩ := card_pos.mp (by omega : 0 < L.card)
      exact (hcase_no_row_star l0 hl0 fun l hl _ q hq => hem q hq l hl).elim
    · -- Row-centred blue star at `q0 ∈ Q`: `6 × 6` RED closure on `S6 := insert p0 (insert v Q) × L6`!
      exfalso
      let Q3 : Finset V := Q.erase q0
      have hQ3c : Q3.card = 3 := by rw [card_erase_of_mem hq0Q, hQ]
      let S6 : Finset V := insert p0 (insert v Q)
      have hvQ : v ∉ Q := Finset.disjoint_right.mp hQD hvD
      have hp0_vQ : p0 ∉ insert v Q := fun hm => by
        rcases mem_insert.mp hm with rfl | hq
        · exact Finset.disjoint_left.mp hPD hp0P hvD
        · exact Finset.disjoint_left.mp hPQ hp0P hq
      have hS6c : S6.card = 6 := by rw [card_insert_of_notMem hp0_vQ, card_insert_of_notMem hvQ, hQ]
      have hS6L6 : Disjoint S6 L6 :=
        disjoint_insert_left.mpr ⟨fun hm => Finset.disjoint_left.mp hPL hp0P (hL6sub hm),
          disjoint_insert_left.mpr ⟨fun hm => Finset.disjoint_left.mp hDL hvD (hL6sub hm), Disjoint.mono_right hL6sub hQL⟩⟩
      have hno6 : ¬ HasBipCycle (fun (s : S6) (l : L6) => R.Adj s.1 l.1) 6 := fun hc =>
        hnoR (bip_cycle_to_cycleGraph (by decide) hS6L6 hc)
      have hcardS6 : Fintype.card S6 = 6 := by rw [Fintype.card_coe, hS6c]
      have hcardL6 : Fintype.card L6 = 6 := by rw [Fintype.card_coe, hL6c]
      obtain ⟨K, hsub, hnoK, hcl⟩ := exists_maximal_bip_no_cycle (by decide) hcardS6 hcardL6
        (fun (s : S6) (l : L6) => R.Adj s.1 l.1) hno6
      have hds : ∀ s : S6, (L6.filter (R.Adj s.1)).card ≤ (univ.filter (K s)).card := fun s =>
        card_le_card_of_injOn (fun y => if hy : y ∈ L6 then ⟨y, hy⟩ else ⟨b1, hb1L6⟩)
          (fun y hy => by
            obtain ⟨hyL, hRy⟩ := mem_filter.mp (mem_coe.mp hy)
            rw [mem_coe]; dsimp only; rw [dite_eq_left hyL]; exact mem_filter.mpr ⟨mem_univ _, hsub s ⟨y, hyL⟩ hRy⟩)
          (fun y1 hy1 y2 hy2 hEq => by
            dsimp only at hEq; rw [dite_eq_left (mem_filter.mp (mem_coe.mp hy1)).1, dite_eq_left (mem_filter.mp (mem_coe.mp hy2)).1] at hEq
            exact congrArg Subtype.val hEq)
      -- Every `q ∈ Q3` sees `>= 5` of `L6` in `R`, and every `l ∈ L6` sees `>= 2` of `Q3` in `R`!
      have hQ3_deg5 : ∀ q ∈ Q3, 5 ≤ (L6.filter (R.Adj q)).card := fun q hq => by
        have hm1 : (L6.filter fun l => ¬ R.Adj q l).card ≤ 1 := by
          have hsub1 : L6.filter (fun l => ¬ R.Adj q l) ⊆ {z} := fun l hl => by
            rw [mem_singleton]; exact (hcross_all q (hQsub (erase_subset _ _ hq)) l (hLsub (hL6sub (mem_filter.mp hl).1))
              (mem_filter.mp hl).2 (hstarQ q (erase_subset _ _ hq) (mem_erase.mp hq).1 l (hL6sub (mem_filter.mp hl).1))).2
          exact (card_le_card hsub1).trans (by simp)
        have hpart := Finset.card_filter_add_card_filter_not (s := L6) (p := R.Adj q); omega
      have hL6_Q3_2 : ∀ l : L6, 2 ≤ (univ.filter fun s : S6 => K s l).card := fun l => by
        have h2 : 2 ≤ (Q3.filter (R.Adj l.1)).card := by
          have hm1 : (Q3.filter fun q => ¬ R.Adj l.1 q).card ≤ 1 := by
            have hsub1 : Q3.filter (fun q => ¬ R.Adj l.1 q) ⊆ {f0} := fun q hq => by
              rw [mem_singleton]; exact (hcross_all q (hQsub (erase_subset _ _ (mem_filter.mp hq).1)) l.1 (hLsub (hL6sub l.2))
                (fun h => (mem_filter.mp hq).2 h.symm) (hstarQ q (erase_subset _ _ (mem_filter.mp hq).1) (mem_erase.mp (mem_filter.mp hq).1).1 l.1 (hL6sub l.2))).1
            exact (card_le_card hsub1).trans (by simp)
          have hpart := Finset.card_filter_add_card_filter_not (s := Q3) (p := R.Adj l.1); omega
        exact h2.trans (card_le_card_of_injOn (fun q => if hq : q ∈ S6 then ⟨q, hq⟩ else ⟨p0, mem_insert_self _ _⟩)
          (fun q hq => by
            obtain ⟨hq3', hRq⟩ := mem_filter.mp (mem_coe.mp hq)
            have hqS6 : q ∈ S6 := mem_insert_of_mem (mem_insert_of_mem (erase_subset _ _ hq3'))
            rw [mem_coe]; dsimp only; rw [dite_eq_left hqS6]; exact mem_filter.mpr ⟨mem_univ _, hsub ⟨q, hqS6⟩ l hRq.symm⟩)
          (fun q1 hq1 q2 hq2 hEq => by
            dsimp only at hEq
            rw [dite_eq_left (mem_insert_of_mem (mem_insert_of_mem (erase_subset _ _ (mem_filter.mp (mem_coe.mp hq1)).1))),
                dite_eq_left (mem_insert_of_mem (mem_insert_of_mem (erase_subset _ _ (mem_filter.mp (mem_coe.mp hq2)).1)))] at hEq
            exact congrArg Subtype.val hEq))
      -- Helper: lift any subset `T ⊆ S6` full to `l` into `T.card <= deg_K l`!
      have hdl_of_sub : ∀ (T : Finset V) (l : L6), T ⊆ S6 → (∀ s : S6, s.1 ∈ T → K s l) →
          T.card ≤ (univ.filter fun s : S6 => K s l).card := fun T l hTs hK =>
        card_le_card_of_injOn (fun x => if hx : x ∈ S6 then ⟨x, hx⟩ else ⟨p0, mem_insert_self _ _⟩)
          (fun x hx => by
            have hxT := mem_coe.mp hx; rw [mem_coe]; dsimp only; rw [dite_eq_left (hTs hxT)]
            exact mem_filter.mpr ⟨mem_univ _, hK ⟨x, hTs hxT⟩ hxT⟩)
          (fun x1 hx1 x2 hx2 hEq => by
            dsimp only at hEq; rw [dite_eq_left (hTs (mem_coe.mp hx1)), dite_eq_left (hTs (mem_coe.mp hx2))] at hEq
            exact congrArg Subtype.val hEq)
      -- Cascade 1: `Q3` fills `L6` (`5 + 2 = 7`)!
      have hQ3_full : ∀ (s : S6) (l : L6), s.1 ∈ Q3 → K s l := fun s l hsQ3 => by
        by_contra hnot; have h1 := (hQ3_deg5 s.1 hsQ3).trans (hds s); have h2 := hL6_Q3_2 l; have h3 := hcl s l hnot; omega
      -- Cascade 2: `v` fills `L6` (`5 + 3 = 8`)!
      have hv_deg5 : 5 ≤ (L6.filter (R.Adj v)).card := by
        have h1 := oh_card_erase_ge (L.filter (R.Adj v)) l_out
        have hsub : (L.filter (R.Adj v)).erase l_out ⊆ L6.filter (R.Adj v) := fun l hl =>
          mem_filter.mpr ⟨mem_erase.mpr ⟨(mem_erase.mp hl).1, (mem_filter.mp (erase_subset _ _ hl)).1⟩, (mem_filter.mp (erase_subset _ _ hl)).2⟩
        have h2 := card_le_card hsub; omega
      have hv_full : ∀ (s : S6) (l : L6), s.1 = v → K s l := fun s l hsv => by
        by_contra hnot
        have h1 := (hsv ▸ hv_deg5).trans (hds s)
        have h2 := hQ3c.symm.le.trans (hdl_of_sub Q3 l (fun x hx => mem_insert_of_mem (mem_insert_of_mem (erase_subset _ _ hx))) fun x hx => hQ3_full x l hx)
        have h3 := hcl s l hnot; omega
      -- Cascade 3: `p0` fills `L6` (`3 + 4 = 7`)!
      have hp0_full : ∀ (s : S6) (l : L6), s.1 = p0 → K s l := fun s l hsp0 => by
        by_contra hnot
        have h1 := (hsp0 ▸ hp0_R3).trans (hds s)
        have h4 : (insert v Q3).card = 4 := by rw [card_insert_of_notMem (fun hm => hvQ (erase_subset _ _ hm)), hQ3c]
        have h2 := h4.symm.le.trans (hdl_of_sub (insert v Q3) l
          (insert_subset (mem_insert_of_mem (mem_insert_self _ _)) fun x hx => mem_insert_of_mem (mem_insert_of_mem (erase_subset _ _ hx)))
          fun x hx => (mem_insert.mp hx).elim (hv_full x l) (hQ3_full x l))
        have h3 := hcl s l hnot; omega
      -- Cascade 4: `q0` fills `L6` (`2 + 5 = 7`)!
      have hq0_deg2 : 2 ≤ (L6.filter (R.Adj q0)).card := by
        have hm4 : (L6.filter fun l => ¬ R.Adj q0 l).card ≤ 4 := by
          have hsub1 : L6.filter (fun l => ¬ R.Adj q0 l) ⊆ insert z (L6.filter (B.Adj q0)) := fun l hl => by
            by_cases hB : B.Adj q0 l
            · exact mem_insert_of_mem (mem_filter.mpr ⟨(mem_filter.mp hl).1, hB⟩)
            · exact (hcross_all q0 (hQsub hq0Q) l (hLsub (hL6sub (mem_filter.mp hl).1)) (mem_filter.mp hl).2 hB).2 ▸ mem_insert_self _ _
          exact (card_le_card hsub1).trans ((card_insert_le _ _).trans (by have := hQ_B3 q0 hq0Q; omega))
        have hpart := Finset.card_filter_add_card_filter_not (s := L6) (p := R.Adj q0); omega
      exact hnoK (bip_ham_complete (by decide) hcardS6 hcardL6 fun s l => by
        rcases mem_insert.mp s.2 with hsp0 | hs1
        · exact hp0_full s l hsp0
        · rcases mem_insert.mp hs1 with hsv | hsQ
          · exact hv_full s l hsv
          · by_cases hsq0 : s.1 = q0
            · by_contra hnot
              have h1 := (hsq0 ▸ hq0_deg2).trans (hds s)
              have h5 : (insert p0 (insert v Q3)).card = 5 := by
                rw [card_insert_of_notMem (fun hm => hp0_vQ (insert_subset_insert v (erase_subset _ _) hm)),
                    card_insert_of_notMem (fun hm => hvQ (erase_subset _ _ hm)), hQ3c]
              have h2 := h5.symm.le.trans (hdl_of_sub (insert p0 (insert v Q3)) l
                (insert_subset (mem_insert_self _ _) (insert_subset (mem_insert_of_mem (mem_insert_self _ _))
                  fun x hx => mem_insert_of_mem (mem_insert_of_mem (erase_subset _ _ hx))))
                fun x hx => (mem_insert.mp hx).elim (hp0_full x l) fun hx' => (mem_insert.mp hx').elim (hv_full x l) (hQ3_full x l))
              have h3 := hcl s l hnot; omega
            · exact hQ3_full s l (mem_erase.mpr ⟨hsq0, hsQ⟩))
    · exact (hcase_no_row_star lStar hlStarL hstarL).elim
  · -- Branch 2a: Every `v ∈ D'` sees `<= 5` of `L` in `R`!
    push Not at hex6
    obtain ⟨vMax, hvMaxD', hvMax⟩ := exists_max_image D' (fun v => (L.filter (R.Adj v)).card) (card_pos.mp (by omega))
    -- Pick `lStar ∈ L` to delete (a red neighbor of `vMax` if it has one, else arbitrary)!
    have hex_lStar : ∃ lStar ∈ L, ∀ v ∈ D', ((L.erase lStar).filter (R.Adj v)).card ≤ 4 := by
      by_cases h5 : (L.filter (R.Adj vMax)).card = 5
      · obtain ⟨lStar, hlStarF⟩ := card_pos.mp (by omega : 0 < (L.filter (R.Adj vMax)).card)
        refine ⟨lStar, (mem_filter.mp hlStarF).1, fun v hv => ?_⟩
        by_cases hvEq : v = vMax
        · rw [hvEq]
          have hEq : (L.erase lStar).filter (R.Adj vMax) = (L.filter (R.Adj vMax)).erase lStar := by
            ext l; simp only [mem_filter, mem_erase]; tauto
          rw [hEq, card_erase_of_mem hlStarF, h5]
        · -- `v ≠ vMax` has `<= 7 - 5 = 2 <= 4` red neighbors in `L` (since every `l ∈ L` has `<= 1` red link to `D`)!
          have hdisj_vv : Disjoint (L.filter (R.Adj v)) (L.filter (R.Adj vMax)) :=
            Finset.disjoint_left.mpr fun l h1 h2 => by
              have hsub2 : ({v, vMax} : Finset V) ⊆ D.filter (R.Adj l) :=
                insert_subset (mem_filter.mpr ⟨erase_subset _ _ hv, (mem_filter.mp h1).2.symm⟩)
                  (singleton_subset_iff.mpr (mem_filter.mpr ⟨erase_subset _ _ hvMaxD', (mem_filter.mp h2).2.symm⟩))
              have hle := card_le_card hsub2; rw [card_pair hvEq] at hle; have := hR_out l (mem_filter.mp h1).1; omega
          have hsum7 : (L.filter (R.Adj v)).card + (L.filter (R.Adj vMax)).card ≤ 7 := by
            rw [← card_union_of_disjoint hdisj_vv]
            exact (card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))).trans (by omega)
          exact (card_le_card (filter_subset_filter _ (erase_subset _ _))).trans (by omega)
      · obtain ⟨lStar, hlStarL⟩ := card_pos.mp (by omega : 0 < L.card)
        refine ⟨lStar, hlStarL, fun v hv => (card_le_card (filter_subset_filter _ (erase_subset _ _))).trans ?_⟩
        have h1 := hvMax v hv; have h2 := hex6 vMax hvMaxD'; omega
    obtain ⟨lStar, hlStarL, hD'_R4⟩ := hex_lStar
    let L' : Finset V := L.erase lStar
    have hL'c : L'.card = 6 := by rw [card_erase_of_mem hlStarL, hL]
    have hD'L' : Disjoint D' L' := Disjoint.mono (erase_subset _ _) (erase_subset _ _) hDL
    -- In `D' × L'` (`6 × 6`), every `d ∈ D'` misses `<= 4` (`>= 2` green) and every `l ∈ L'` misses `<= 1` (`>= 5` green) -> `2 + 5 = 7`!
    by_contra hnoG
    have hno6 : ¬ HasBipCycle (fun (d : D') (l : L') => G.Adj d.1 l.1) 6 := fun hc =>
      hnoG (bip_cycle_to_cycleGraph (by decide) hD'L' hc)
    have hcardD' : Fintype.card D' = 6 := by rw [Fintype.card_coe, hD'c]
    have hcardL' : Fintype.card L' = 6 := by rw [Fintype.card_coe, hL'c]
    obtain ⟨K, hsub, hnoK, hcl⟩ := exists_maximal_bip_no_cycle (by decide) hcardD' hcardL'
      (fun (d : D') (l : L') => G.Adj d.1 l.1) hno6
    exact hnoK (bip_ham_complete (by decide) hcardD' hcardL' fun d l => by
      by_contra hnot
      have hmd4 : (univ.filter fun l' : L' => ¬ K d l').card ≤ 4 :=
        (card_le_card_of_injOn Subtype.val
          (fun l' hl' => mem_filter.mpr ⟨l'.2, by
            rcases hcov d.1 l'.1 (fun e => Finset.disjoint_left.mp hD'L' d.2 (e ▸ l'.2)) with hR | hB | hG
            · exact hR
            · exact (hD'_noB d.1 d.2 l'.1 (erase_subset _ _ l'.2) hB).elim
            · exact ((mem_filter.mp hl').2 (hsub d l' hG)).elim⟩)
          (fun _ _ _ _ e => Subtype.ext e)).trans (hD'_R4 d.1 d.2)
      have hml1 : (univ.filter fun d' : D' => ¬ K d' l).card ≤ 1 :=
        (card_le_card_of_injOn Subtype.val
          (fun d' hd' => mem_filter.mpr ⟨erase_subset _ _ d'.2, by
            rcases hcov d'.1 l.1 (fun e => Finset.disjoint_left.mp hD'L' d'.2 (e ▸ l.2)) with hR | hB | hG
            · exact hR.symm
            · exact (hD'_noB d'.1 d'.2 l.1 (erase_subset _ _ l.2) hB).elim
            · exact ((mem_filter.mp hd').2 (hsub d' l hG)).elim⟩)
          (fun _ _ _ _ e => Subtype.ext e)).trans (hR_out l.1 (erase_subset _ _ l.2))
      have h1 := Finset.card_filter_add_card_filter_not (s := (univ : Finset L')) (p := K d)
      have h2 := Finset.card_filter_add_card_filter_not (s := (univ : Finset D')) (p := fun d' => K d' l)
      rw [card_univ, hcardL'] at h1; rw [card_univ, hcardD'] at h2
      have h3 := hcl d l hnot; omega)

/-- **§6.4 Eight with `u`:**
    `|H| = 7`, `|L| = 6`, `u ∈ Y \ (H ∪ L)` with `r(u) >= 2` and `b(u) <= 1`, anchored by `anc`,
    one-hole blue quartet `(Q, H, q3)`, every `v ∈ insert u L` having `<= 1` red link to `H`,
    and every `l ∈ L` having `r(l) <= 1` -> `cycleGraph 12 ⊑ G`! -/
private lemma oh_case_8_with_u {R B G : SimpleGraph V}
    (hRB : Disjoint R B) (hRG : Disjoint R G) (hBG : Disjoint B G)
    (hcov : ∀ u v : V, u ≠ v → R.Adj u v ∨ B.Adj u v ∨ G.Adj u v)
    {Rows Y H L : Finset V} {f0 z u q3 : V}
    (hdisj : Disjoint Rows Y)
    (anc : OneHoleAnchor R B Rows Y f0 z)
    (hH7 : H.card = 7) (hL6 : L.card = 6)
    (hHsub : H ⊆ Y) (hLsub : L ⊆ Y) (huY : u ∈ Y)
    (hHL : Disjoint H L) (huH : u ∉ H) (huL : u ∉ L)
    (hcross_all : ∀ r ∈ Rows, ∀ y ∈ Y, ¬ R.Adj r y → ¬ B.Adj r y → r = f0 ∧ y = z)
    (hq3 : q3 ∈ anc.Q)
    (hQord : ∀ q ∈ anc.Q, q ≠ q3 → (H.filter fun h => ¬ B.Adj q h).card ≤ 1)
    (hq3m : (H.filter fun h => ¬ B.Adj q3 h).card ≤ 2)
    (hHdegQ : ∀ h ∈ H, 2 ≤ (anc.Q.filter (B.Adj h)).card)
    (hHdegP : ∀ h ∈ H, 2 ≤ (anc.P.filter (R.Adj h)).card)
    (hu_r2 : 2 ≤ (anc.P.filter (R.Adj u)).card)
    (hu_b1 : (anc.Q.filter (B.Adj u)).card ≤ 1)
    (hR_out : ∀ v ∈ insert u L, (H.filter (R.Adj v)).card ≤ 1)
    (hL_r1 : ∀ l ∈ L, (anc.P.filter (R.Adj l)).card ≤ 1)
    (hA_rel : anc.A = H ∨ ∃ a_out ∈ anc.A, anc.A.erase a_out ⊆ H ∧
      ((anc.P.filter (R.Adj a_out)).card = 1 ∨ (anc.Q.filter (B.Adj a_out)).card ≤ 1))
    (hnoR : ¬ (cycleGraph 12 ⊑ R)) (hnoB : ¬ (cycleGraph 12 ⊑ B)) :
    cycleGraph 12 ⊑ G := by
  let P := anc.P; let Q := anc.Q
  have hP : P.card = 5 := anc.hPc; have hQ : Q.card = 4 := anc.hQc
  have hu_r2' : 2 ≤ (P.filter (R.Adj u)).card := hu_r2
  have hu_b1' : (Q.filter (B.Adj u)).card ≤ 1 := hu_b1
  have hL_r1' : ∀ l ∈ L, (P.filter (R.Adj l)).card ≤ 1 := hL_r1
  have hPH : Disjoint P H := Disjoint.mono anc.hPsub hHsub hdisj
  have hPL : Disjoint P L := Disjoint.mono anc.hPsub hLsub hdisj
  have hQH : Disjoint Q H := Disjoint.mono anc.hQsub hHsub hdisj
  have hQL : Disjoint Q L := Disjoint.mono anc.hQsub hLsub hdisj
  have huQ : u ∉ Q := Finset.disjoint_left.mp (Disjoint.mono_left anc.hQsub hdisj) |> fun _ => Finset.disjoint_right.mp (Disjoint.mono_left anc.hQsub hdisj) huY
  have huP : u ∉ P := Finset.disjoint_right.mp (Disjoint.mono_left anc.hPsub hdisj) huY
  -- Blue degrees of `L` into `P`: `>= 4` for `l ≠ z`, `>= 3` for all `l ∈ L`!
  have hL_blue_ord : ∀ l ∈ L, l ≠ z → 4 ≤ (P.filter (B.Adj l)).card := fun l hl hlz => by
    have hsub : P.filter (fun p => ¬ R.Adj l p) ⊆ P.filter (B.Adj l) := fun p hp =>
      mem_filter.mpr ⟨(mem_filter.mp hp).1, by
        by_contra hnB; exact hlz (hcross_all p (anc.hPsub (mem_filter.mp hp).1) l (hLsub hl)
          (fun h => (mem_filter.mp hp).2 h.symm) (fun h => hnB h.symm)).2⟩
    have hpart := Finset.card_filter_add_card_filter_not (s := P) (p := R.Adj l)
    have := card_le_card hsub; have := hL_r1' l hl; omega
  have hL_blue_all : ∀ l ∈ L, 3 ≤ (P.filter (B.Adj l)).card := fun l hl => by
    have hm2 : (P.filter fun p => ¬ B.Adj l p).card ≤ 2 := by
      have hsub : P.filter (fun p => ¬ B.Adj l p) ⊆ insert f0 (P.filter (R.Adj l)) := fun p hp => by
        by_cases hR : R.Adj l p
        · exact mem_insert_of_mem (mem_filter.mpr ⟨(mem_filter.mp hp).1, hR⟩)
        · exact (hcross_all p (anc.hPsub (mem_filter.mp hp).1) l (hLsub hl) (fun h => hR h.symm)
            (fun h => (mem_filter.mp hp).2 h.symm)).1 ▸ mem_insert_self _ _
      exact (card_le_card hsub).trans ((card_insert_le _ _).trans (by have := hL_r1' l hl; omega))
    have hpart := Finset.card_filter_add_card_filter_not (s := P) (p := B.Adj l); omega
  -- `Q × L` has no two disjoint blue edges (`oh_blue_edges_QL_star`)!
  have hQL_nd : ∀ q1 ∈ Q, ∀ q2 ∈ Q, q1 ≠ q2 → ∀ l1 ∈ L, ∀ l2 ∈ L, l1 ≠ l2 → ¬ (B.Adj q1 l1 ∧ B.Adj q2 l2) :=
    fun q1 hq1 q2 hq2 hq12 l1 hl1 l2 hl2 hl12 ⟨h1, h2⟩ =>
      oh_blue_edges_QL_star hP hQ (by omega) (by omega) anc.hPQ hPH hPL hQH hQL hHL hq3 hQord hq3m
        hL_blue_ord hL_blue_all hnoB hq1 hq2 hq12 hl1 hl2 hl12 h1 h2
  -- At most one `l ∈ L` has NO red `Q`-neighbor!
  have hnoQred_le1 : (L.filter fun l => ∀ q ∈ Q, ¬ R.Adj q l).card ≤ 1 := by
    by_contra hgt1
    obtain ⟨l1, hl1F, l2, hl2F, hl12⟩ := one_lt_card.mp (by omega : 1 < (L.filter fun l => ∀ q ∈ Q, ¬ R.Adj q l).card)
    have hl1 := (mem_filter.mp hl1F).1; have hl2 := (mem_filter.mp hl2F).1
    have hB3 : ∀ l ∈ L, (∀ q ∈ Q, ¬ R.Adj q l) → 3 ≤ (Q.filter (B.Adj l)).card := fun l hl hnr => by
      have hm1 : (Q.filter fun q => ¬ B.Adj l q).card ≤ 1 := by
        have hsub : Q.filter (fun q => ¬ B.Adj l q) ⊆ {f0} := fun q hq => by
          rw [mem_singleton]; exact (hcross_all q (anc.hQsub (mem_filter.mp hq).1) l (hLsub hl)
            (hnr q (mem_filter.mp hq).1) (fun h => (mem_filter.mp hq).2 h.symm)).1
        exact (card_le_card hsub).trans (by simp)
      have hpart := Finset.card_filter_add_card_filter_not (s := Q) (p := B.Adj l); omega
    obtain ⟨q1, hq1F⟩ := card_pos.mp (by have := hB3 l1 hl1 (mem_filter.mp hl1F).2; omega : 0 < (Q.filter (B.Adj l1)).card)
    obtain ⟨q2, hq2E⟩ := card_pos.mp (by have := oh_card_erase_ge (Q.filter (B.Adj l2)) q1; have := hB3 l2 hl2 (mem_filter.mp hl2F).2; omega :
      0 < ((Q.filter (B.Adj l2)).erase q1).card)
    exact hQL_nd q1 (mem_filter.mp hq1F).1 q2 (mem_filter.mp (erase_subset _ _ hq2E)).1 (mem_erase.mp hq2E).1.symm
      l1 hl1 l2 hl2 hl12 ⟨(mem_filter.mp hq1F).2.symm, (mem_filter.mp (erase_subset _ _ hq2E)).2.symm⟩
  -- `u` has `>= 2` red `Q`-neighbors!
  have hu_Q2 : 2 ≤ (Q.filter (R.Adj u)).card := by
    have hm2 : (Q.filter fun q => ¬ R.Adj u q).card ≤ 2 := by
      have hsub : Q.filter (fun q => ¬ R.Adj u q) ⊆ insert f0 (Q.filter (B.Adj u)) := fun q hq => by
        by_cases hB : B.Adj u q
        · exact mem_insert_of_mem (mem_filter.mpr ⟨(mem_filter.mp hq).1, hB⟩)
        · exact (hcross_all q (anc.hQsub (mem_filter.mp hq).1) u huY (fun h => (mem_filter.mp hq).2 h.symm)
            (fun h => hB h.symm)).1 ▸ mem_insert_self _ _
      exact (card_le_card hsub).trans ((card_insert_le _ _).trans (by omega))
    have hpart := Finset.card_filter_add_card_filter_not (s := Q) (p := R.Adj u); omega
  -- Red 6-path in `P × H` between any `p ≠ p' ∈ P`!
  have hsix_H : ∀ {p1 p2 : V}, p1 ∈ P → p2 ∈ P → p1 ≠ p2 →
      ∃ (rs : Fin 4 → V) (ys : Fin 3 → V),
        Function.Injective rs ∧ Function.Injective ys ∧
        (∀ i, rs i ∈ P) ∧ (∀ j, ys j ∈ Y) ∧ (∀ j, ys j ≠ u) ∧ (∀ j, ys j ∉ L) ∧
        rs 0 = p1 ∧ rs 3 = p2 ∧
        ∀ j : Fin 3, R.Adj (rs ⟨j.val, by omega⟩) (ys j) ∧ R.Adj (rs ⟨j.val + 1, by omega⟩) (ys j) := fun {p1 p2} hp1 hp2 hp12 => by
    rcases hA_rel with hAH | ⟨a_out, ha_out, hA'subH, hlow⟩
    · obtain ⟨rs, ys, hrs, hys, hrP, hyA, h0, h3, hadj⟩ := anc.hsix (a_excl := u) hp1 hp2 hp12
      exact ⟨rs, ys, hrs, hys, hrP, fun j => hHsub (hAH ▸ erase_subset _ _ (hyA j)),
        fun j => (mem_erase.mp (hyA j)).1, fun j => Finset.disjoint_left.mp hHL (hAH ▸ erase_subset _ _ (hyA j)), h0, h3, hadj⟩
    · obtain ⟨⟨p5, hp5P, hfull5, hp5_3⟩, _⟩ := anc.hlow_unique a_out ha_out hlow
      have hA'6 : 6 ≤ (anc.A.erase a_out).card := by rw [card_erase_of_mem ha_out, anc.hAc]
      obtain ⟨rs, ys, hrs, hys, hrP, hyE, h0, h3, hadj⟩ :=
        oh_six_path_of_four_full_one_deg3 hP hA'6 hp5P hfull5 hp5_3 (a_excl := u) hp1 hp2 hp12
      exact ⟨rs, ys, hrs, hys, hrP, fun j => hHsub (hA'subH (erase_subset _ _ (hyE j))),
        fun j => (mem_erase.mp (hyE j)).1, fun j => Finset.disjoint_left.mp hHL (hA'subH (erase_subset _ _ (hyE j))), h0, h3, hadj⟩
  -- Hence every `p ∈ P` has `>= 4 >= 3` blue neighbors in `L` (by `oh_red_7_4_1_c12`)!
  have hP_B3 : ∀ p ∈ P, 3 ≤ (L.filter (B.Adj p)).card := fun p hp => by
    have hm2 : (L.filter fun l => ¬ B.Adj p l).card ≤ 2 := by
      have hsub : L.filter (fun l => ¬ B.Adj p l) ⊆ insert z (L.filter fun l => ∀ q ∈ Q, ¬ R.Adj q l) := fun l hl => by
        by_cases hR : R.Adj p l
        · refine mem_insert_of_mem (mem_filter.mpr ⟨(mem_filter.mp hl).1, fun q hq hRql => ?_⟩)
          obtain ⟨p', hp'E⟩ := card_pos.mp (by have := oh_card_erase_ge (P.filter (R.Adj u)) p; omega : 0 < ((P.filter (R.Adj u)).erase p).card)
          have hp'P := (mem_filter.mp (erase_subset _ _ hp'E)).1
          have hRp'u := (mem_filter.mp (erase_subset _ _ hp'E)).2.symm
          exact oh_red_7_4_1_c12 hQ (by omega) anc.hPQ anc.hPQ_eq hdisj hLsub huY huL hcross_all hQL_nd hu_Q2
            hp hp'P hRp'u (hsix_H hp hp'P (mem_erase.mp hp'E).1.symm) (mem_filter.mp hl).1 hR ⟨q, hq, hRql⟩ hnoR
        · exact (hcross_all p (anc.hPsub hp) l (hLsub (mem_filter.mp hl).1) hR (mem_filter.mp hl).2).2 ▸ mem_insert_self _ _
      exact (card_le_card hsub).trans ((card_insert_le _ _).trans (by omega))
    have hpart := Finset.card_filter_add_card_filter_not (s := L) (p := B.Adj p); omega
  -- Hence every `h ∈ H` has `<= 1` blue link to `L` (via `oh_blue_ten_path_on_L6` + `bipPath5_with_apex_c12`)!
  have hH_B1 : ∀ h ∈ H, (L.filter (B.Adj h)).card ≤ 1 := fun h hh => by
    by_contra hgt1
    obtain ⟨l1, hl1F, l2, hl2F, hl12⟩ := one_lt_card.mp (by omega : 1 < (L.filter (B.Adj h)).card)
    exact hnoB (bipPath5_with_apex_c12 (mem_filter.mp hl1F).1 (mem_filter.mp hl2F).1 hPL
      (Finset.disjoint_right.mp hPH hh) (Finset.disjoint_left.mp hHL hh)
      (oh_blue_ten_path_on_L6 hP hL6 hP_B3 hL_blue_ord (fun hz => hL_blue_all z hz)
        (mem_filter.mp hl1F).1 (mem_filter.mp hl2F).1 hl12)
      (mem_filter.mp hl1F).2 (mem_filter.mp hl2F).2)
  -- Blue links `H × L` form a star (`oh_blue_cross_no_two_disjoint`)!
  have hshare : ∀ l1 ∈ L, ∀ l2 ∈ L, l1 ≠ l2 → ∃ p : V, p ∉ Q ∧ p ∉ H ∧ p ∉ L ∧ B.Adj p l1 ∧ B.Adj p l2 :=
    fun l1 hl1 l2 hl2 hne => by
      have hsum7 : 7 ≤ (P.filter (B.Adj l1)).card + (P.filter (B.Adj l2)).card := by
        by_cases e1 : l1 = z
        · have := hL_blue_all l1 hl1; have := hL_blue_ord l2 hl2 (fun e => hne (e1.trans e.symm)); omega
        · have := hL_blue_ord l1 hl1 e1; have := hL_blue_all l2 hl2; omega
      have hinter : 0 < (P.filter (B.Adj l1) ∩ P.filter (B.Adj l2)).card := by
        have hu := card_union_add_card_inter (P.filter (B.Adj l1)) (P.filter (B.Adj l2))
        have hle : (P.filter (B.Adj l1) ∪ P.filter (B.Adj l2)).card ≤ P.card :=
          card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
        omega
      obtain ⟨p, hp⟩ := card_pos.mp hinter
      have hpP := (mem_filter.mp (mem_inter.mp hp).1).1
      exact ⟨p, Finset.disjoint_left.mp anc.hPQ hpP, Finset.disjoint_left.mp hPH hpP, Finset.disjoint_left.mp hPL hpP,
        (mem_filter.mp (mem_inter.mp hp).1).2.symm, (mem_filter.mp (mem_inter.mp hp).2).2.symm⟩
  have hHL_nd : ∀ h1 ∈ H, ∀ h2 ∈ H, h1 ≠ h2 → ∀ l1 ∈ L, ∀ l2 ∈ L, l1 ≠ l2 → ¬ (B.Adj h1 l1 ∧ B.Adj h2 l2) :=
    fun h1 hh1 h2 hh2 hh12 l1 hl1 l2 hl2 hl12 ⟨h1B, h2B⟩ =>
      oh_blue_cross_no_two_disjoint hQ (by omega) hQH hHL hQL hq3 hQord hq3m hHdegQ hshare hnoB
        hh1 hh2 hh12 hl1 hl2 hl12 h1B h2B
  -- Dispatch on `crossEdges B H L <= 1` vs blue star centred at `b0 ∈ L` with deg `>= 2`!
  by_cases hB_le1 : crossEdges B H L ≤ 1
  · exact seven_label_closure_one_blue hH7 hL6 hHL
      (fun h hh l hl => hcov h l (fun e => Finset.disjoint_left.mp hHL hh (e ▸ hl)))
      (fun l hl => hR_out l (mem_insert_of_mem hl)) hB_le1
  · rcases oh_bip_no_two_disj_is_star hHL_nd with hem | ⟨h0, hh0H, hstarH⟩ | ⟨b0, hb0L, hstarL⟩
    · exfalso
      have h0 : crossEdges B H L = 0 := by
        rw [crossEdges_eq_sum_degIn]; exact sum_eq_zero fun h hh => card_eq_zero.mpr (filter_eq_empty_iff.mpr fun l hl => hem h hh l hl)
      omega
    · exfalso
      have hle1 : crossEdges B H L ≤ 1 := by
        rw [crossEdges_eq_sum_degIn, ← add_sum_erase H _ hh0H]
        have hrem : ∑ h ∈ H.erase h0, degIn B L h = 0 :=
          sum_eq_zero fun h hh => card_eq_zero.mpr (filter_eq_empty_iff.mpr fun l hl => hstarH h (erase_subset _ _ hh) (mem_erase.mp hh).1 l hl)
        rw [hrem, add_zero]; exact hH_B1 h0 hh0H
      omega
    · have hb0_deg2 : 2 ≤ (H.filter (B.Adj b0)).card := by
        by_contra hlt2
        have hle1 : crossEdges B H L ≤ 1 := by
          rw [crossEdges_comm, crossEdges_eq_sum_degIn, ← add_sum_erase L _ hb0L]
          have hrem : ∑ l ∈ L.erase b0, degIn B H l = 0 :=
            sum_eq_zero fun l hl => card_eq_zero.mpr (filter_eq_empty_iff.mpr fun h hh hBlh => hstarL l (erase_subset _ _ hl) (mem_erase.mp hl).1 h hh hBlh.symm)
          rw [hrem, add_zero]; change (H.filter (B.Adj b0)).card ≤ 1; omega
        omega
      -- Prove `edgeCountIn R H <= 1` using `oh_blue_two_outside_deg2` (`b0` forces every `p ∈ P` to have `<= 2` blue in `H`) + `hA_rel`!
      have hP_blue_le2 : ∀ p ∈ P, (H.filter (B.Adj p)).card ≤ 2 := fun p hp => by
        by_contra hgt2
        have h2 := (oh_blue_two_outside_deg2 hQ (by omega) hQH hq3 hQord hq3m hHdegQ hnoB
          (fun (e : p = b0) => Finset.disjoint_left.mp hPL hp (e ▸ hb0L))
          (Finset.disjoint_left.mp anc.hPQ hp) (Finset.disjoint_left.mp hPH hp)
          (Finset.disjoint_right.mp hQL hb0L) (Finset.disjoint_right.mp hHL hb0L)
          (by omega) hb0_deg2).2
        omega
      have hP_red_ge4 : ∀ p ∈ P, 4 ≤ (H.filter (R.Adj p)).card := fun p hp => by
        have hm3 : (H.filter fun h => ¬ R.Adj p h).card ≤ 3 := by
          have hsub : H.filter (fun h => ¬ R.Adj p h) ⊆ insert z (H.filter (B.Adj p)) := fun h hh => by
            by_cases hB : B.Adj p h
            · exact mem_insert_of_mem (mem_filter.mpr ⟨(mem_filter.mp hh).1, hB⟩)
            · exact (hcross_all p (anc.hPsub hp) h (hHsub (mem_filter.mp hh).1) (mem_filter.mp hh).2 hB).2 ▸ mem_insert_self _ _
          exact (card_le_card hsub).trans ((card_insert_le _ _).trans (by have := hP_blue_le2 p hp; omega))
        have hpart := Finset.card_filter_add_card_filter_not (s := H) (p := R.Adj p); omega
      have hR_int : edgeCountIn R H ≤ 1 := by
        rcases hA_rel with hAH | ⟨a_out, ha_out, hA'subH, hlow⟩
        · -- `H = anc.A` (intact!), so every `p ∈ P` has `>= 5` red neighbors in `H`!
          have hP_red_ge5 : ∀ p ∈ P, 5 ≤ (H.filter (R.Adj p)).card := fun p hp => by
            have hm2 : (H.filter fun h => ¬ R.Adj p h).card ≤ 2 :=
              (card_le_card fun h hh => mem_filter.mpr ⟨(mem_filter.mp hh).1, by
                by_contra hnB
                have hz_mem : h ∈ anc.A := hAH ▸ (mem_filter.mp hh).1
                have hne_z := (mem_erase.mp (anc.hAsub hz_mem)).1
                exact hne_z (hcross_all p (anc.hPsub hp) h (hHsub (mem_filter.mp hh).1) (mem_filter.mp hh).2 hnB).2⟩).trans (hP_blue_le2 p hp)
            have hpart := Finset.card_filter_add_card_filter_not (s := H) (p := R.Adj p); omega
          rcases anc.hp_reg with ⟨p5, hp5P, hreg⟩ | ⟨_, hAdeg3⟩ | hom4
          · exact red_internal_le_1_of_4_reg_and_deg4 hP (by omega) hPH hHdegP hnoR hp5P
              (fun p hp hne => hAH ▸ hreg p hp hne) (by have := hP_red_ge5 p5 hp5P; omega)
          · exact oh_red_internal_le_1_of_deg5_and_3 hP hH7 hPH hP_red_ge5 (fun h hh => by rw [← hAH] at hh; exact hAdeg3 h hh) hnoR
          · -- Total omissions on `P × H` is `<= 4`, so at most 2 rows miss `>= 2` -> pick 2 rows `p4, p5` covering all `>= 2`-missers!
            let Bad : Finset V := P.filter fun p => 2 ≤ (H.filter fun h => ¬ R.Adj p h).card
            have hBad_le2 : Bad.card ≤ 2 := by
              have h1 : 2 * Bad.card ≤ ((P ×ˢ H).filter fun e => ¬ R.Adj e.1 e.2).card := by
                have hprod : ((P ×ˢ H).filter fun e => ¬ R.Adj e.1 e.2).card = ∑ p ∈ P, (H.filter fun h => ¬ R.Adj p h).card := by
                  rw [card_filter, Finset.sum_product]; exact sum_congr rfl fun p _ => (card_filter _ _).symm
                rw [hprod]
                calc 2 * Bad.card = ∑ _p ∈ Bad, 2 := by rw [sum_const, smul_eq_mul]; omega
                  _ ≤ ∑ p ∈ Bad, (H.filter fun h => ¬ R.Adj p h).card := sum_le_sum fun p hp => (mem_filter.mp hp).2
                  _ ≤ ∑ p ∈ P, (H.filter fun h => ¬ R.Adj p h).card := sum_le_sum_of_subset (filter_subset _ _)
              have hom4' : ((P ×ˢ H).filter fun e => ¬ R.Adj e.1 e.2).card ≤ 4 := hAH ▸ hom4
              omega
            have hpad : 2 - Bad.card ≤ (P \ Bad).card := by
              have hsd := card_sdiff_add_card_eq_card (filter_subset _ _ : Bad ⊆ P)
              change (P \ Bad).card + Bad.card = P.card at hsd; omega
            obtain ⟨Pad, hPads, hPadc⟩ := exists_subset_card_eq hpad
            let B2 := Bad ∪ Pad
            have hB2c : B2.card = 2 := by rw [card_union_of_disjoint (Disjoint.mono_right hPads disjoint_sdiff_self_right), hPadc]; omega
            obtain ⟨p4, p5, hp45, hB2Eq⟩ := card_eq_two.mp hB2c
            have hp4P : p4 ∈ P := union_subset (filter_subset _ _) (hPads.trans sdiff_subset) (hB2Eq.symm ▸ mem_insert_self _ _)
            have hp5P : p5 ∈ P := union_subset (filter_subset _ _) (hPads.trans sdiff_subset) (hB2Eq.symm ▸ mem_insert_of_mem (mem_singleton_self _))
            refine oh_red_internal_le_1_of_3_reg_deg5_deg4 hP hH7 hPH hHdegP hnoR hp4P hp5P hp45 (fun p hp hne4 hne5 => ?_)
              (hP_red_ge5 p4 hp4P) (by have := hP_red_ge5 p5 hp5P; omega)
            have hpnot : p ∉ Bad := fun hm => by
              have hmem : p ∈ ({p4, p5} : Finset V) := hB2Eq ▸ mem_union_left _ hm
              simp only [mem_insert, mem_singleton] at hmem; rcases hmem with rfl | rfl <;> [exact hne4 rfl; exact hne5 rfl]
            have hm1 : (H.filter fun h => ¬ R.Adj p h).card ≤ 1 := by
              by_contra hge2; exact hpnot (mem_filter.mpr ⟨hp, by omega⟩)
            have hpart := Finset.card_filter_add_card_filter_not (s := H) (p := R.Adj p); omega
        · -- `anc.A.erase a_out ⊆ H` (`|A.erase a_out| = 6`): 4 rows of `P` are full on `A.erase a_out` (so miss `<= 1` of `H`), and `p5` sees `>= 4` of `H`!
          obtain ⟨⟨p5, hp5P, hfull5, _⟩, _⟩ := anc.hlow_unique a_out ha_out hlow
          have hA'6 : (anc.A.erase a_out).card = 6 := by rw [card_erase_of_mem ha_out, anc.hAc]
          refine red_internal_le_1_of_4_reg_and_deg4 hP (by omega) hPH hHdegP hnoR hp5P (fun p hp hne => ?_) (hP_red_ge4 p5 hp5P)
          have hsub : anc.A.erase a_out ⊆ H.filter (R.Adj p) := fun x hx => mem_filter.mpr ⟨hA'subH hx, hfull5 p hp hne x hx⟩
          have h6 : 6 ≤ (H.filter (R.Adj p)).card := hA'6.symm.le.trans (card_le_card hsub)
          have hpart := Finset.card_filter_add_card_filter_not (s := H) (p := R.Adj p); omega
      exact oh_seven_label_closure_star_in_B hRB hRG hBG hQ hH7 hL6 hQH hQL hHL huQ huH huL hq3 hQord hq3m hHdegQ
        (fun x _ y _ hxy => hcov x y hxy)
        (fun h hh v hv => hcov h v (fun e => by
          rcases mem_insert.mp hv with rfl | hvL
          · exact huH (e ▸ hh)
          · exact Finset.disjoint_left.mp hHL hh (e ▸ hvL)))
        hR_int hR_out hb0L hb0_deg2 (fun b hb hne h hh hB => hstarL b hb hne h hh hB.symm) hnoB

end SevenLabelAnd64Closures

/-! ## Section 5: Small Exceptions (§6.5) -/

section SmallExceptions

variable {V : Type*} [DecidableEq V]

/-- **§6.5 Red 10-Path for 3 Almost-Full Rows + Deg 4 + Deg 3 on `|J| = 7`:**
    Given `|Q5| = 5`, `|J| = 7`, distinct `r1, r2 ∈ Q5` with `4 <= deg_R(r1, J)`, `3 <= deg_R(r2, J)`,
    and `Q3 := (Q5.erase r1).erase r2` having `<= 1` total non-red pair on `Q3 × J`,
    every pair `j1 ≠ j2 ∈ J` has a red 10-path in `Q5 × J`! -/
private lemma oh_red_ten_path_3full_deg4_deg3 {R : SimpleGraph V} {Q5 J : Finset V} {r1 r2 : V}
    (hQ5 : Q5.card = 5) (hJ7 : J.card = 7)
    (hr1 : r1 ∈ Q5) (hr2 : r2 ∈ Q5) (hr12 : r1 ≠ r2)
    (hQ3_om1 : ((((Q5.erase r1).erase r2) ×ˢ J).filter fun e => ¬ R.Adj e.1 e.2).card ≤ 1)
    (hr1_4 : 4 ≤ (J.filter (R.Adj r1)).card)
    (hr2_3 : 3 ≤ (J.filter (R.Adj r2)).card)
    {j1 j2 : V} (hj1 : j1 ∈ J) (hj2 : j2 ∈ J) (hj12 : j1 ≠ j2) :
    HasBipPath (fun (q : Q5) (j : J) => R.Adj q.1 j.1) 5 ⟨j1, hj1⟩ ⟨j2, hj2⟩ := by
  let Q3 : Finset V := (Q5.erase r1).erase r2
  have hQ3c : Q3.card = 3 := by rw [card_erase_of_mem (mem_erase.mpr ⟨hr12.symm, hr2⟩), card_erase_of_mem hr1, hQ5]
  have hQ3_om1' : ((Q3 ×ˢ J).filter fun e => ¬ R.Adj e.1 e.2).card ≤ 1 := hQ3_om1
  let N1 : Finset V := J.filter (R.Adj r1)
  let N2 : Finset V := J.filter (R.Adj r2)
  have hN1_ge4 : 4 ≤ N1.card := hr1_4
  have hN2_ge3 : 3 ≤ N2.card := hr2_3
  let F : Finset V := (J.erase j1).erase j2
  have hFc : F.card = 5 := by rw [card_erase_of_mem (mem_erase.mpr ⟨hj12.symm, hj2⟩), card_erase_of_mem hj1, hJ7]
  have hFsub : F ⊆ J := (erase_subset _ _).trans (erase_subset _ _)
  -- Case 1: There exists `j_drop ∈ F` keeping `4 <= |(N1.erase j_drop)|` and `3 <= |(N2.erase j_drop)|`!
  by_cases hex_drop : ∃ j_drop ∈ F, 4 ≤ (N1.erase j_drop).card ∧ 3 ≤ (N2.erase j_drop).card
  · obtain ⟨j_drop, hj_dropF, hN1_4, hN2_3⟩ := hex_drop
    let J6 : Finset V := J.erase j_drop
    have hJ6c : J6.card = 6 := by rw [card_erase_of_mem (hFsub hj_dropF), hJ7]
    have hJ6sub : J6 ⊆ J := erase_subset _ _
    have hj1_6 : j1 ∈ J6 := mem_erase.mpr ⟨(mem_erase.mp (erase_subset _ _ hj_dropF)).1.symm, hj1⟩
    have hj2_6 : j2 ∈ J6 := mem_erase.mpr ⟨(mem_erase.mp hj_dropF).1.symm, hj2⟩
    suffices hp6 : HasBipPath (fun (q : Q5) (j : J6) => R.Adj q.1 j.1) 5 ⟨j1, hj1_6⟩ ⟨j2, hj2_6⟩ by
      obtain ⟨xs, ys, hxs, hys, hy0, hy5, hadj⟩ := hp6
      exact ⟨xs, fun i => ⟨(ys i).1, hJ6sub (ys i).2⟩, hxs, fun a b h => hys (Subtype.ext (Subtype.mk.inj h)),
        Subtype.ext (by dsimp only; rw [hy0]), Subtype.ext (by dsimp only; rw [hy5]), hadj⟩
    let H0 : Option Q5 → J6 → Prop := fun a j =>
      match a with
      | none => j.1 = j1 ∨ j.1 = j2
      | some q => R.Adj q.1 j.1
    suffices hcyc : HasBipCycle H0 6 from bipPath_of_dummy_cycle (by decide) hQ5 hJ6c hj1_6 hj2_6 hj12 hcyc
    by_contra hno
    have hcardA : Fintype.card (Option Q5) = 6 := by rw [Fintype.card_option, Fintype.card_coe, hQ5]
    have hcardB : Fintype.card J6 = 6 := by rw [Fintype.card_coe, hJ6c]
    obtain ⟨K, hsub, hnoK, hcl⟩ := exists_maximal_bip_no_cycle (by decide) hcardA hcardB H0 hno
    have hdq : ∀ q : Q5, (J6.filter (R.Adj q.1)).card ≤ (univ.filter (K (some q))).card := fun q =>
      card_le_card_of_injOn (fun y => if hy : y ∈ J6 then ⟨y, hy⟩ else ⟨j1, hj1_6⟩)
        (fun y hy => by
          obtain ⟨hy6, hRy⟩ := mem_filter.mp (mem_coe.mp hy)
          rw [mem_coe]; dsimp only; rw [dite_eq_left hy6]; exact mem_filter.mpr ⟨mem_univ _, hsub (some q) ⟨y, hy6⟩ hRy⟩)
        (fun y1 hy1 y2 hy2 hEq => by
          dsimp only at hEq; rw [dite_eq_left (mem_filter.mp (mem_coe.mp hy1)).1, dite_eq_left (mem_filter.mp (mem_coe.mp hy2)).1] at hEq
          exact congrArg Subtype.val hEq)
    have hdj_Q3 : ∀ j : J6, 2 ≤ (univ.filter fun a : Option Q5 => K a j).card := fun j => by
      have hm1 : (Q3.filter fun q => ¬ R.Adj q j.1).card ≤ 1 :=
        (card_le_card_of_injOn (fun q => (q, j.1))
          (fun q hq => mem_filter.mpr ⟨mem_product.mpr ⟨(mem_filter.mp hq).1, hJ6sub j.2⟩, (mem_filter.mp hq).2⟩)
          (fun _ _ _ _ h => (Prod.mk.inj h).1)).trans hQ3_om1
      have hpart := Finset.card_filter_add_card_filter_not (s := Q3) (p := fun q => R.Adj q j.1)
      have h2 : 2 ≤ (Q3.filter fun q => R.Adj q j.1).card := by omega
      exact h2.trans (card_le_card_of_injOn (fun q => if hq : q ∈ Q5 then some ⟨q, hq⟩ else none)
        (fun q hq => by
          obtain ⟨hq3, hRq⟩ := mem_filter.mp (mem_coe.mp hq)
          have hq5 : q ∈ Q5 := erase_subset _ _ (erase_subset _ _ hq3)
          rw [mem_coe]; dsimp only; rw [dite_eq_left hq5]; exact mem_filter.mpr ⟨mem_univ _, hsub (some ⟨q, hq5⟩) j hRq⟩)
        (fun q1 hq1 q2 hq2 hEq => by
          dsimp only at hEq
          rw [dite_eq_left (erase_subset _ _ (erase_subset _ _ (mem_filter.mp (mem_coe.mp hq1)).1)),
              dite_eq_left (erase_subset _ _ (erase_subset _ _ (mem_filter.mp (mem_coe.mp hq2)).1))] at hEq
          exact congrArg Subtype.val (Option.some.inj hEq)))
    have hdj_of_sub : ∀ (T : Finset V) (j : J6), T ⊆ Q5 → (∀ q : Q5, q.1 ∈ T → K (some q) j) →
        T.card ≤ (univ.filter fun a : Option Q5 => K a j).card := fun T j hTs hK =>
      card_le_card_of_injOn (fun q => if hq : q ∈ Q5 then some ⟨q, hq⟩ else none)
        (fun q hq => by
          have hqT := mem_coe.mp hq; rw [mem_coe]; dsimp only; rw [dite_eq_left (hTs hqT)]
          exact mem_filter.mpr ⟨mem_univ _, hK ⟨q, hTs hqT⟩ hqT⟩)
        (fun q1 hq1 q2 hq2 hEq => by
          dsimp only at hEq; rw [dite_eq_left (hTs (mem_coe.mp hq1)), dite_eq_left (hTs (mem_coe.mp hq2))] at hEq
          exact congrArg Subtype.val (Option.some.inj hEq))
    -- Cascade 1: `Q3` fills `J6` (`5 + 2 = 7`)!
    have hQ3_full : ∀ (q : Q5) (j : J6), q.1 ∈ Q3 → K (some q) j := fun q j hq3 => by
      by_contra hnot
      have hm1 : (J6.filter fun y => ¬ R.Adj q.1 y).card ≤ 1 :=
        (card_le_card_of_injOn (fun y => (q.1, y))
          (fun y hy => mem_filter.mpr ⟨mem_product.mpr ⟨hq3, hJ6sub (mem_filter.mp hy).1⟩, (mem_filter.mp hy).2⟩)
          (fun _ _ _ _ h => (Prod.mk.inj h).2)).trans hQ3_om1
      have hpart := Finset.card_filter_add_card_filter_not (s := J6) (p := R.Adj q.1)
      have h1 : 5 ≤ (univ.filter (K (some q))).card := (by omega : 5 ≤ (J6.filter (R.Adj q.1)).card).trans (hdq q)
      have h2 := hdj_Q3 j; have h3 := hcl (some q) j hnot; omega
    -- Cascade 2: `r1` fills `J6` (`4 + 3 = 7`)!
    have hr1_J6 : 4 ≤ (J6.filter (R.Adj r1)).card := by
      have hEq : J6.filter (R.Adj r1) = N1.erase j_drop := by ext y; simp only [J6, N1, mem_filter, mem_erase]; tauto
      rw [hEq]; exact hN1_4
    have hr1_full : ∀ (q : Q5) (j : J6), q.1 = r1 → K (some q) j := fun q j hqr1 => by
      by_contra hnot
      have h1 := (hqr1 ▸ hr1_J6).trans (hdq q)
      have h2 := hQ3c.symm.le.trans (hdj_of_sub Q3 j ((erase_subset _ _).trans (erase_subset _ _)) fun x hx => hQ3_full x j hx)
      have h3 := hcl (some q) j hnot; omega
    -- Cascade 3: `r2` fills `J6` (`3 + 4 = 7`)!
    have hr2_J6 : 3 ≤ (J6.filter (R.Adj r2)).card := by
      have hEq : J6.filter (R.Adj r2) = N2.erase j_drop := by ext y; simp only [J6, N2, mem_filter, mem_erase]; tauto
      rw [hEq]; exact hN2_3
    have hall : ∀ (q : Q5) (j : J6), K (some q) j := fun q j => by
      by_cases e1 : q.1 = r1
      · exact hr1_full q j e1
      · by_cases e2 : q.1 = r2
        · by_contra hnot
          have h1 := (e2 ▸ hr2_J6).trans (hdq q)
          have h4 : (insert r1 Q3).card = 4 := by
            rw [card_insert_of_notMem (fun hm => (mem_erase.mp (erase_subset _ _ hm)).1 rfl), hQ3c]
          have h2 := h4.symm.le.trans (hdj_of_sub (insert r1 Q3) j
            (insert_subset hr1 ((erase_subset _ _).trans (erase_subset _ _)))
            fun x hx => (mem_insert.mp hx).elim (hr1_full x j) (hQ3_full x j))
          have h3 := hcl (some q) j hnot; omega
        · exact hQ3_full q j (mem_erase.mpr ⟨e2, mem_erase.mpr ⟨e1, q.2⟩⟩)
    exact hnoK (oh_one_dummy_complete_has_cycle (by decide) hQ5 hJ6c hj1_6 hj2_6 hj12 hall
      (hsub none ⟨j1, hj1_6⟩ (Or.inl rfl)) (hsub none ⟨j2, hj2_6⟩ (Or.inr rfl)))
  · -- Case 2: No `j_drop ∈ F` works -> `|N1| = 4`, `|N2| = 3`, `F ⊆ N1 ∪ N2`! Build the 10-path directly!
    push Not at hex_drop
    have hN1_eq4 : N1.card = 4 := by
      by_contra hne
      have h5 : 5 ≤ N1.card := by omega
      have hF_diff : 0 < (F \ N2).card := by
        have hsd := card_sdiff_add_card_inter F N2
        by_cases hN2_3' : N2.card = 3
        · have hle : (F ∩ N2).card ≤ 3 := (card_le_card inter_subset_right).trans (by omega)
          omega
        · obtain ⟨x, hxF⟩ := card_pos.mp (by omega : 0 < F.card)
          have h1 := oh_card_erase_ge N1 x; have h2 := oh_card_erase_ge N2 x
          have h3 := hex_drop x hxF (by omega); omega
      obtain ⟨x, hx⟩ := card_pos.mp hF_diff
      have h1 := oh_card_erase_ge N1 x
      have h2 : (N2.erase x).card = N2.card := by rw [erase_eq_of_notMem (mem_sdiff.mp hx).2]
      have h3 := hex_drop x (mem_sdiff.mp hx).1 (by omega); omega
    have hN2_eq3 : N2.card = 3 := by
      by_contra hne
      have h4 : 4 ≤ N2.card := by omega
      have hF_diff : 0 < (F \ N1).card := by
        have hsd := card_sdiff_add_card_inter F N1
        have hle : (F ∩ N1).card ≤ 4 := (card_le_card inter_subset_right).trans (by omega)
        omega
      obtain ⟨x, hx⟩ := card_pos.mp hF_diff
      have h1 : (N1.erase x).card = N1.card := by rw [erase_eq_of_notMem (mem_sdiff.mp hx).2]
      have h2 := oh_card_erase_ge N2 x
      have h3 := hex_drop x (mem_sdiff.mp hx).1 (by omega); omega
    have hF_sub_un : F ⊆ N1 ∪ N2 := fun x hxF => by
      by_contra hnot; rw [mem_union, not_or] at hnot
      have h1 : (N1.erase x).card = 4 := by rw [erase_eq_of_notMem hnot.1, hN1_eq4]
      have h2 : (N2.erase x).card = 3 := by rw [erase_eq_of_notMem hnot.2, hN2_eq3]
      have h3 := hex_drop x hxF (by omega); omega
    -- Extract the single possible bad pair `(qC, j_hole)` in `Q3 × J` (`qA, qB ∈ Q3` are FULL red on `J`)!
    have hex_Q3_decomp : ∃ qA ∈ Q3, ∃ qB ∈ Q3, ∃ qC ∈ Q3, ∃ j_hole : V,
        qA ≠ qB ∧ qA ≠ qC ∧ qB ≠ qC ∧
        (∀ x ∈ J, R.Adj qA x) ∧ (∀ x ∈ J, R.Adj qB x) ∧ (∀ x ∈ J, x ≠ j_hole → R.Adj qC x) := by
      have hex_qC : ∃ qC ∈ Q3, ∃ j_hole : V, ∀ q ∈ Q3, ∀ x ∈ J, ¬ R.Adj q x → q = qC ∧ x = j_hole := by
        by_cases h0 : ((Q3 ×ˢ J).filter fun e => ¬ R.Adj e.1 e.2).card = 0
        · obtain ⟨qC, hqC⟩ := card_pos.mp (by omega : 0 < Q3.card)
          exact ⟨qC, hqC, j1, fun q hq x hx hn => by
            have hm : (q, x) ∈ (Q3 ×ˢ J).filter fun e => ¬ R.Adj e.1 e.2 := mem_filter.mpr ⟨mem_product.mpr ⟨hq, hx⟩, hn⟩
            rw [card_eq_zero.mp h0] at hm; exact (notMem_empty _ hm).elim⟩
        · obtain ⟨e, heEq⟩ := card_eq_one.mp (by omega : ((Q3 ×ˢ J).filter fun e => ¬ R.Adj e.1 e.2).card = 1)
          have he := heEq.symm ▸ mem_singleton_self e
          refine ⟨e.1, (mem_product.mp (mem_filter.mp he).1).1, e.2, fun q hq x hx hn => ?_⟩
          have hm : (q, x) ∈ (Q3 ×ˢ J).filter fun e => ¬ R.Adj e.1 e.2 := mem_filter.mpr ⟨mem_product.mpr ⟨hq, hx⟩, hn⟩
          rw [heEq, mem_singleton] at hm; exact Prod.mk.inj hm
      obtain ⟨qC, hqC, j_hole, hhole⟩ := hex_qC
      have hrem2 : (Q3.erase qC).card = 2 := by rw [card_erase_of_mem hqC, hQ3c]
      obtain ⟨qA, qB, hqAB, hEq2⟩ := card_eq_two.mp hrem2
      have hqAm : qA ∈ Q3.erase qC := hEq2.symm ▸ mem_insert_self _ _
      have hqBm : qB ∈ Q3.erase qC := hEq2.symm ▸ mem_insert_of_mem (mem_singleton_self _)
      refine ⟨qA, erase_subset _ _ hqAm, qB, erase_subset _ _ hqBm, qC, hqC, j_hole, hqAB,
        (mem_erase.mp hqAm).1, (mem_erase.mp hqBm).1,
        fun x hx => by by_contra hn; exact (mem_erase.mp hqAm).1 (hhole qA (erase_subset _ _ hqAm) x hx hn).1,
        fun x hx => by by_contra hn; exact (mem_erase.mp hqBm).1 (hhole qB (erase_subset _ _ hqBm) x hx hn).1,
        fun x hx hne => by by_contra hn; exact hne (hhole qC hqC x hx hn).2⟩
    obtain ⟨qA, hqA3, qB, hqB3, qC, hqC3, j_hole, hqAB, hqAC, hqBC, hfullA, hfullB, hfullC⟩ := hex_Q3_decomp
    have hqA5 : qA ∈ Q5 := erase_subset _ _ (erase_subset _ _ hqA3)
    have hqB5 : qB ∈ Q5 := erase_subset _ _ (erase_subset _ _ hqB3)
    have hqC5 : qC ∈ Q5 := erase_subset _ _ (erase_subset _ _ hqC3)
    have hqAr1 : qA ≠ r1 := (mem_erase.mp (erase_subset _ _ hqA3)).1; have hqAr2 : qA ≠ r2 := (mem_erase.mp hqA3).1
    have hqBr1 : qB ≠ r1 := (mem_erase.mp (erase_subset _ _ hqB3)).1; have hqBr2 : qB ≠ r2 := (mem_erase.mp hqB3).1
    have hqCr1 : qC ≠ r1 := (mem_erase.mp (erase_subset _ _ hqC3)).1; have hqCr2 : qC ≠ r2 := (mem_erase.mp hqC3).1
    -- Lift `oh_mk_ten_path` on `insert j1 (insert j2 J) = J`!
    have hJ_eq : insert j1 (insert j2 J) = J := by rw [insert_eq_of_mem hj2, insert_eq_of_mem hj1]
    have hlift : HasBipPath (fun (q : Q5) (j : ↥(insert j1 (insert j2 J))) => R.Adj q.1 j.1) 5
        ⟨j1, mem_insert_self _ _⟩ ⟨j2, mem_insert_of_mem (mem_insert_self _ _)⟩ →
        HasBipPath (fun (q : Q5) (j : J) => R.Adj q.1 j.1) 5 ⟨j1, hj1⟩ ⟨j2, hj2⟩ := fun hp => by
      obtain ⟨xs, ys, hxs, hys, hy0, hy5, hadj⟩ := hp
      exact ⟨xs, fun i => ⟨(ys i).1, (insert_subset hj1 (insert_subset hj2 Subset.rfl)) (ys i).2⟩, hxs,
        fun a b h => hys (Subtype.ext (Subtype.mk.inj h)),
        Subtype.ext (by dsimp only; rw [hy0]), Subtype.ext (by dsimp only; rw [hy5]), hadj⟩
    let A : Finset V := F ∩ N1
    let B : Finset V := F ∩ N2
    have hAB_un : A ∪ B = F := by
      ext x; simp only [A, B, mem_union, mem_inter]
      exact ⟨fun h => h.elim And.left And.left, fun hx => (mem_union.mp (hF_sub_un hx)).imp (fun h => ⟨hx, h⟩) (fun h => ⟨hx, h⟩)⟩
    have hA_le4 : A.card ≤ 4 := (card_le_card inter_subset_right).trans (by omega)
    have hB_le3 : B.card ≤ 3 := (card_le_card inter_subset_right).trans (by omega)
    have hAB_diff : (A \ B).card + B.card = 5 := by
      have hEq : A \ B = F \ B := by
        ext x; simp only [A, B, mem_sdiff, mem_inter]; constructor
        · rintro ⟨⟨hxF, _⟩, hn⟩; exact ⟨hxF, hn⟩
        · rintro ⟨hxF, hn⟩
          refine ⟨⟨hxF, (mem_union.mp (hF_sub_un hxF)).resolve_right fun h2 => hn ⟨hxF, h2⟩⟩, hn⟩
      rw [hEq]; have hsd := card_sdiff_add_card_eq_card (inter_subset_left : B ⊆ F); change (F \ B).card + B.card = F.card at hsd; omega
    by_cases hB2 : 2 ≤ B.card
    · -- Subcase 2a (`2 <= |B| <= 3`, `|A \ B| = 5 - |B| >= 2`): `[qA, r1, qC, r2, qB]`!
      obtain ⟨y3, hy3E⟩ := card_pos.mp (by have := oh_card_erase_ge B j_hole; omega : 0 < (B.erase j_hole).card)
      have hy3B : y3 ∈ B := erase_subset _ _ hy3E; have hy3h : y3 ≠ j_hole := (mem_erase.mp hy3E).1
      obtain ⟨y4, hy4E⟩ := card_pos.mp (by have := oh_card_erase_ge B y3; omega : 0 < (B.erase y3).card)
      have hy4B : y4 ∈ B := erase_subset _ _ hy4E; have hy43 : y4 ≠ y3 := (mem_erase.mp hy4E).1
      obtain ⟨y2, hy2E⟩ := card_pos.mp (by have := oh_card_erase_ge (A \ B) j_hole; omega : 0 < ((A \ B).erase j_hole).card)
      have hy2AB : y2 ∈ A \ B := erase_subset _ _ hy2E; have hy2h : y2 ≠ j_hole := (mem_erase.mp hy2E).1
      obtain ⟨y1, hy1E⟩ := card_pos.mp (by have := oh_card_erase_ge (A \ B) y2; omega : 0 < ((A \ B).erase y2).card)
      have hy1AB : y1 ∈ A \ B := erase_subset _ _ hy1E; have hy12 : y1 ≠ y2 := (mem_erase.mp hy1E).1
      have hy1A : y1 ∈ A := (mem_sdiff.mp hy1AB).1; have hy2A : y2 ∈ A := (mem_sdiff.mp hy2AB).1
      have hy13 : y1 ≠ y3 := fun e => (mem_sdiff.mp hy1AB).2 (e ▸ hy3B)
      have hy14 : y1 ≠ y4 := fun e => (mem_sdiff.mp hy1AB).2 (e ▸ hy4B)
      have hy23 : y2 ≠ y3 := fun e => (mem_sdiff.mp hy2AB).2 (e ▸ hy3B)
      have hy24 : y2 ≠ y4 := fun e => (mem_sdiff.mp hy2AB).2 (e ▸ hy4B)
      exact hlift (oh_mk_ten_path hj12 hqA5 hr1 hqC5 hr2 hqB5
        hqAr1 hqAC hqAr2 hqAB hqCr1.symm hr12 hqBr1.symm hqCr2 hqBC.symm hqBr2.symm
        (mem_inter.mp hy1A).1 (mem_inter.mp hy2A).1 (mem_inter.mp hy3B).1 (mem_inter.mp hy4B).1
        hy12 hy13 hy14 hy23 hy24 hy43.symm
        ⟨hfullA j1 hj1, hfullA y1 (hFsub (mem_inter.mp hy1A).1)⟩
        ⟨(mem_filter.mp (mem_inter.mp hy1A).2).2, (mem_filter.mp (mem_inter.mp hy2A).2).2⟩
        ⟨hfullC y2 (hFsub (mem_inter.mp hy2A).1) hy2h, hfullC y3 (hFsub (mem_inter.mp hy3B).1) hy3h⟩
        ⟨(mem_filter.mp (mem_inter.mp hy3B).2).2, (mem_filter.mp (mem_inter.mp hy4B).2).2⟩
        ⟨hfullB y4 (hFsub (mem_inter.mp hy4B).1), hfullB j2 hj2⟩)
    · -- Subcase 2b (`|B| = 1`, `|A \ B| = 4`, `j1 ∈ N2`!): `[r2, qA, qC, r1, qB]`!
      have hB1 : B.card = 1 := by
        have hle := card_union_le A B; rw [hAB_un, hFc] at hle; omega
      have hj1N2 : j1 ∈ N2 := by
        by_contra hn
        have hsub : N2 ⊆ insert j2 B := fun x hx => by
          by_cases e2 : x = j2; · exact e2 ▸ mem_insert_self _ _
          have e1 : x ≠ j1 := fun e => hn (e ▸ hx)
          exact mem_insert_of_mem (mem_inter.mpr ⟨mem_erase.mpr ⟨e2, mem_erase.mpr ⟨e1, (mem_filter.mp hx).1⟩⟩, hx⟩)
        have hle := (card_le_card hsub).trans (card_insert_le _ _); omega
      obtain ⟨y1, hy1B⟩ := card_pos.mp (by omega : 0 < B.card)
      obtain ⟨y3, hy3E⟩ := card_pos.mp (by have := oh_card_erase_ge (A \ B) j_hole; omega : 0 < ((A \ B).erase j_hole).card)
      have hy3AB : y3 ∈ A \ B := erase_subset _ _ hy3E; have hy3h : y3 ≠ j_hole := (mem_erase.mp hy3E).1
      obtain ⟨y4, hy4E⟩ := card_pos.mp (by have := oh_card_erase_ge (A \ B) y3; omega : 0 < ((A \ B).erase y3).card)
      have hy4AB : y4 ∈ A \ B := erase_subset _ _ hy4E; have hy43 : y4 ≠ y3 := (mem_erase.mp hy4E).1
      obtain ⟨y2, hy2E⟩ := card_pos.mp (by
        have h1 := oh_card_erase_ge (A \ B) y3; have h2 := oh_card_erase_ge ((A \ B).erase y3) y4
        have h3 := oh_card_erase_ge (((A \ B).erase y3).erase y4) j_hole; omega :
        0 < ((((A \ B).erase y3).erase y4).erase j_hole).card)
      have hy2h : y2 ≠ j_hole := (mem_erase.mp hy2E).1
      have hy24 : y2 ≠ y4 := (mem_erase.mp (erase_subset _ _ hy2E)).1
      have hy23 : y2 ≠ y3 := (mem_erase.mp (erase_subset _ _ (erase_subset _ _ hy2E))).1
      have hy2AB : y2 ∈ A \ B := erase_subset _ _ (erase_subset _ _ (erase_subset _ _ hy2E))
      have hy12 : y1 ≠ y2 := fun e => (mem_sdiff.mp hy2AB).2 (e ▸ hy1B)
      have hy13 : y1 ≠ y3 := fun e => (mem_sdiff.mp hy3AB).2 (e ▸ hy1B)
      have hy14 : y1 ≠ y4 := fun e => (mem_sdiff.mp hy4AB).2 (e ▸ hy1B)
      have hy2A := (mem_sdiff.mp hy2AB).1; have hy3A := (mem_sdiff.mp hy3AB).1; have hy4A := (mem_sdiff.mp hy4AB).1
      exact hlift (oh_mk_ten_path hj12 hr2 hqA5 hqC5 hr1 hqB5
        hqAr2.symm hqCr2.symm hr12.symm hqBr2.symm hqAC hqAr1 hqAB hqCr1 hqBC.symm hqBr1.symm
        (mem_inter.mp hy1B).1 (mem_inter.mp hy2A).1 (mem_inter.mp hy3A).1 (mem_inter.mp hy4A).1
        hy12 hy13 hy14 hy23 hy24 hy43.symm
        ⟨(mem_filter.mp hj1N2).2, (mem_filter.mp (mem_inter.mp hy1B).2).2⟩
        ⟨hfullA y1 (hFsub (mem_inter.mp hy1B).1), hfullA y2 (hFsub (mem_inter.mp hy2A).1)⟩
        ⟨hfullC y2 (hFsub (mem_inter.mp hy2A).1) hy2h, hfullC y3 (hFsub (mem_inter.mp hy3A).1) hy3h⟩
        ⟨(mem_filter.mp (mem_inter.mp hy3A).2).2, (mem_filter.mp (mem_inter.mp hy4A).2).2⟩
        ⟨hfullB y4 (hFsub (mem_inter.mp hy4A).1), hfullB j2 hj2⟩)

/-- **§6.5 Seven in `D` with `u` and `r(u) >= 2`:**
    Direct `7 + 4 + 1` argument gives blue 10-paths between all pairs in `L`, then `seven_by_seven_deg1_green_c12`! -/
private lemma oh_case_7_with_u_ge2 {R B G : SimpleGraph V}
    (hcov : ∀ u v : V, u ≠ v → R.Adj u v ∨ B.Adj u v ∨ G.Adj u v)
    {Rows Y D L : Finset V} {f0 z u q3 : V}
    (hdisj : Disjoint Rows Y)
    (anc : OneHoleAnchor R B Rows Y f0 z)
    (hD7 : D.card = 7) (hL7 : L.card = 7)
    (hDsub : D ⊆ Y) (hLsub : L ⊆ Y) (hDL : Disjoint D L) (huD : u ∈ D)
    (hcross_all : ∀ r ∈ Rows, ∀ y ∈ Y, ¬ R.Adj r y → ¬ B.Adj r y → r = f0 ∧ y = z)
    (hq3 : q3 ∈ anc.Q)
    (hQord : ∀ q ∈ anc.Q, q ≠ q3 → ((D.erase u).filter fun h => ¬ B.Adj q h).card ≤ 1)
    (hq3m : ((D.erase u).filter fun h => ¬ B.Adj q3 h).card ≤ 2)
    (hu_r2 : 2 ≤ (anc.P.filter (R.Adj u)).card)
    (hu_b1 : (anc.Q.filter (B.Adj u)).card ≤ 1)
    (hR_out : ∀ l ∈ L, (D.filter (R.Adj l)).card ≤ 1)
    (hL_r1 : ∀ l ∈ L, (anc.P.filter (R.Adj l)).card ≤ 1)
    (hA_rel : anc.A.erase u = D.erase u ∨ ∃ a_out ∈ anc.A, anc.A.erase a_out = D.erase u ∧
      (anc.P.filter (R.Adj a_out)).card = 1)
    (hnoR : ¬ (cycleGraph 12 ⊑ R)) (hnoB : ¬ (cycleGraph 12 ⊑ B)) :
    cycleGraph 12 ⊑ G := by
  let P := anc.P; let Q := anc.Q; let H := D.erase u
  have hP : P.card = 5 := anc.hPc; have hQ : Q.card = 4 := anc.hQc
  have hH6 : H.card = 6 := by rw [card_erase_of_mem huD, hD7]
  have hHsub : H ⊆ Y := (erase_subset _ _).trans hDsub
  have huY : u ∈ Y := hDsub huD; have huL : u ∉ L := Finset.disjoint_left.mp hDL huD
  have hPH : Disjoint P H := Disjoint.mono anc.hPsub hHsub hdisj
  have hPL : Disjoint P L := Disjoint.mono anc.hPsub hLsub hdisj
  have hQH : Disjoint Q H := Disjoint.mono anc.hQsub hHsub hdisj
  have hQL : Disjoint Q L := Disjoint.mono anc.hQsub hLsub hdisj
  have hHL : Disjoint H L := Disjoint.mono_left (erase_subset _ _) hDL
  have hu_r2' : 2 ≤ (P.filter (R.Adj u)).card := hu_r2
  have hu_b1' : (Q.filter (B.Adj u)).card ≤ 1 := hu_b1
  have hL_r1' : ∀ l ∈ L, (P.filter (R.Adj l)).card ≤ 1 := hL_r1
  have hL_blue_ord : ∀ l ∈ L, l ≠ z → 4 ≤ (P.filter (B.Adj l)).card := fun l hl hlz => by
    have hsub : P.filter (fun p => ¬ R.Adj l p) ⊆ P.filter (B.Adj l) := fun p hp =>
      mem_filter.mpr ⟨(mem_filter.mp hp).1, by
        by_contra hnB; exact hlz (hcross_all p (anc.hPsub (mem_filter.mp hp).1) l (hLsub hl)
          (fun h => (mem_filter.mp hp).2 h.symm) (fun h => hnB h.symm)).2⟩
    have hpart := Finset.card_filter_add_card_filter_not (s := P) (p := R.Adj l)
    have := card_le_card hsub; have := hL_r1' l hl; omega
  have hL_blue_all : ∀ l ∈ L, 3 ≤ (P.filter (B.Adj l)).card := fun l hl => by
    have hm2 : (P.filter fun p => ¬ B.Adj l p).card ≤ 2 := by
      have hsub : P.filter (fun p => ¬ B.Adj l p) ⊆ insert f0 (P.filter (R.Adj l)) := fun p hp => by
        by_cases hR : R.Adj l p
        · exact mem_insert_of_mem (mem_filter.mpr ⟨(mem_filter.mp hp).1, hR⟩)
        · exact (hcross_all p (anc.hPsub (mem_filter.mp hp).1) l (hLsub hl) (fun h => hR h.symm)
            (fun h => (mem_filter.mp hp).2 h.symm)).1 ▸ mem_insert_self _ _
      exact (card_le_card hsub).trans ((card_insert_le _ _).trans (by have := hL_r1' l hl; omega))
    have hpart := Finset.card_filter_add_card_filter_not (s := P) (p := B.Adj l); omega
  have hQL_nd : ∀ q1 ∈ Q, ∀ q2 ∈ Q, q1 ≠ q2 → ∀ l1 ∈ L, ∀ l2 ∈ L, l1 ≠ l2 → ¬ (B.Adj q1 l1 ∧ B.Adj q2 l2) :=
    fun q1 hq1 q2 hq2 hq12 l1 hl1 l2 hl2 hl12 ⟨h1, h2⟩ =>
      oh_blue_edges_QL_star hP hQ (by omega) (by omega) anc.hPQ hPH hPL hQH hQL hHL hq3 hQord hq3m
        hL_blue_ord hL_blue_all hnoB hq1 hq2 hq12 hl1 hl2 hl12 h1 h2
  have hnoQred_le1 : (L.filter fun l => ∀ q ∈ Q, ¬ R.Adj q l).card ≤ 1 := by
    by_contra hgt1
    obtain ⟨l1, hl1F, l2, hl2F, hl12⟩ := one_lt_card.mp (by omega : 1 < (L.filter fun l => ∀ q ∈ Q, ¬ R.Adj q l).card)
    have hl1 := (mem_filter.mp hl1F).1; have hl2 := (mem_filter.mp hl2F).1
    have hB3 : ∀ l ∈ L, (∀ q ∈ Q, ¬ R.Adj q l) → 3 ≤ (Q.filter (B.Adj l)).card := fun l hl hnr => by
      have hm1 : (Q.filter fun q => ¬ B.Adj l q).card ≤ 1 := by
        have hsub : Q.filter (fun q => ¬ B.Adj l q) ⊆ {f0} := fun q hq => by
          rw [mem_singleton]; exact (hcross_all q (anc.hQsub (mem_filter.mp hq).1) l (hLsub hl)
            (hnr q (mem_filter.mp hq).1) (fun h => (mem_filter.mp hq).2 h.symm)).1
        exact (card_le_card hsub).trans (by simp)
      have hpart := Finset.card_filter_add_card_filter_not (s := Q) (p := B.Adj l); omega
    obtain ⟨q1, hq1F⟩ := card_pos.mp (by have := hB3 l1 hl1 (mem_filter.mp hl1F).2; omega : 0 < (Q.filter (B.Adj l1)).card)
    obtain ⟨q2, hq2E⟩ := card_pos.mp (by have := oh_card_erase_ge (Q.filter (B.Adj l2)) q1; have := hB3 l2 hl2 (mem_filter.mp hl2F).2; omega :
      0 < ((Q.filter (B.Adj l2)).erase q1).card)
    exact hQL_nd q1 (mem_filter.mp hq1F).1 q2 (mem_filter.mp (erase_subset _ _ hq2E)).1 (mem_erase.mp hq2E).1.symm
      l1 hl1 l2 hl2 hl12 ⟨(mem_filter.mp hq1F).2.symm, (mem_filter.mp (erase_subset _ _ hq2E)).2.symm⟩
  have hu_Q2 : 2 ≤ (Q.filter (R.Adj u)).card := by
    have hm2 : (Q.filter fun q => ¬ R.Adj u q).card ≤ 2 := by
      have hsub : Q.filter (fun q => ¬ R.Adj u q) ⊆ insert f0 (Q.filter (B.Adj u)) := fun q hq => by
        by_cases hB : B.Adj u q
        · exact mem_insert_of_mem (mem_filter.mpr ⟨(mem_filter.mp hq).1, hB⟩)
        · exact (hcross_all q (anc.hQsub (mem_filter.mp hq).1) u huY (fun h => (mem_filter.mp hq).2 h.symm)
            (fun h => hB h.symm)).1 ▸ mem_insert_self _ _
      exact (card_le_card hsub).trans ((card_insert_le _ _).trans (by omega))
    have hpart := Finset.card_filter_add_card_filter_not (s := Q) (p := R.Adj u); omega
  have hsix_H : ∀ {p1 p2 : V}, p1 ∈ P → p2 ∈ P → p1 ≠ p2 →
      ∃ (rs : Fin 4 → V) (ys : Fin 3 → V),
        Function.Injective rs ∧ Function.Injective ys ∧
        (∀ i, rs i ∈ P) ∧ (∀ j, ys j ∈ Y) ∧ (∀ j, ys j ≠ u) ∧ (∀ j, ys j ∉ L) ∧
        rs 0 = p1 ∧ rs 3 = p2 ∧
        ∀ j : Fin 3, R.Adj (rs ⟨j.val, by omega⟩) (ys j) ∧ R.Adj (rs ⟨j.val + 1, by omega⟩) (ys j) := fun {p1 p2} hp1 hp2 hp12 => by
    rcases hA_rel with hAH | ⟨a_out, ha_out, hA'eq, hlow⟩
    · have hAH' : anc.A.erase u = H := hAH
      obtain ⟨rs, ys, hrs, hys, hrP, hyA, h0, h3, hadj⟩ := anc.hsix (a_excl := u) hp1 hp2 hp12
      exact ⟨rs, ys, hrs, hys, hrP, fun j => hHsub (hAH' ▸ hyA j),
        fun j => (mem_erase.mp (hyA j)).1, fun j => Finset.disjoint_left.mp hHL (hAH' ▸ hyA j), h0, h3, hadj⟩
    · have hA'eq' : anc.A.erase a_out = H := hA'eq
      obtain ⟨⟨p5, hp5P, hfull5, hp5_3⟩, _⟩ := anc.hlow_unique a_out ha_out (Or.inl hlow)
      have hA'6 : 6 ≤ (anc.A.erase a_out).card := by rw [card_erase_of_mem ha_out, anc.hAc]
      obtain ⟨rs, ys, hrs, hys, hrP, hyE, h0, h3, hadj⟩ :=
        oh_six_path_of_four_full_one_deg3 hP hA'6 hp5P hfull5 hp5_3 (a_excl := u) hp1 hp2 hp12
      exact ⟨rs, ys, hrs, hys, hrP, fun j => hHsub (hA'eq' ▸ erase_subset _ _ (hyE j)),
        fun j => (mem_erase.mp (hyE j)).1, fun j => Finset.disjoint_left.mp hHL (hA'eq' ▸ erase_subset _ _ (hyE j)), h0, h3, hadj⟩
  -- Every `p ∈ P` misses `<= 2` of `L` in blue!
  have hP_missB2 : ∀ p ∈ P, (L.filter fun l => ¬ B.Adj p l).card ≤ 2 := fun p hp => by
    have hsub : L.filter (fun l => ¬ B.Adj p l) ⊆ insert z (L.filter fun l => ∀ q ∈ Q, ¬ R.Adj q l) := fun l hl => by
      by_cases hR : R.Adj p l
      · refine mem_insert_of_mem (mem_filter.mpr ⟨(mem_filter.mp hl).1, fun q hq hRql => ?_⟩)
        obtain ⟨p', hp'E⟩ := card_pos.mp (by have := oh_card_erase_ge (P.filter (R.Adj u)) p; omega : 0 < ((P.filter (R.Adj u)).erase p).card)
        have hp'P := (mem_filter.mp (erase_subset _ _ hp'E)).1
        have hRp'u := (mem_filter.mp (erase_subset _ _ hp'E)).2.symm
        exact oh_red_7_4_1_c12 hQ (by omega) anc.hPQ anc.hPQ_eq hdisj hLsub huY huL hcross_all hQL_nd hu_Q2
          hp hp'P hRp'u (hsix_H hp hp'P (mem_erase.mp hp'E).1.symm) (mem_filter.mp hl).1 hR ⟨q, hq, hRql⟩ hnoR
      · exact (hcross_all p (anc.hPsub hp) l (hLsub (mem_filter.mp hl).1) hR (mem_filter.mp hl).2).2 ▸ mem_insert_self _ _
    exact (card_le_card hsub).trans ((card_insert_le _ _).trans (by omega))
  -- Hence every `d ∈ D` has `<= 1` blue link to `L`!
  have hD_B1 : ∀ d ∈ D, (L.filter (B.Adj d)).card ≤ 1 := fun d hd => by
    by_contra hgt1
    obtain ⟨l1, hl1F, l2, hl2F, hl12⟩ := one_lt_card.mp (by omega : 1 < (L.filter (B.Adj d)).card)
    have hl1 := (mem_filter.mp hl1F).1; have hl2 := (mem_filter.mp hl2F).1
    obtain ⟨l_out, hl_outE⟩ := card_pos.mp (by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hl12.symm, hl2⟩), card_erase_of_mem hl1, hL7]; omega :
      0 < ((L.erase l1).erase l2).card)
    let L6 : Finset V := L.erase l_out
    have hL6c : L6.card = 6 := by rw [card_erase_of_mem (erase_subset _ _ (erase_subset _ _ hl_outE)), hL7]
    have hl1_6 : l1 ∈ L6 := mem_erase.mpr ⟨(mem_erase.mp (erase_subset _ _ hl_outE)).1.symm, hl1⟩
    have hl2_6 : l2 ∈ L6 := mem_erase.mpr ⟨(mem_erase.mp hl_outE).1.symm, hl2⟩
    have hP_L6_3 : ∀ p ∈ P, 3 ≤ (L6.filter (B.Adj p)).card := fun p hp => by
      have hm2 : (L6.filter fun l => ¬ B.Adj p l).card ≤ 2 :=
        (card_le_card (filter_subset_filter _ (erase_subset _ _))).trans (hP_missB2 p hp)
      have hpart := Finset.card_filter_add_card_filter_not (s := L6) (p := B.Adj p); omega
    exact hnoB (bipPath5_with_apex_c12 hl1_6 hl2_6 (Disjoint.mono_right (erase_subset _ _) hPL)
      (Finset.disjoint_right.mp (Disjoint.mono_left anc.hPsub hdisj) (hDsub hd))
      (fun hm => Finset.disjoint_left.mp hDL hd (erase_subset _ _ hm))
      (oh_blue_ten_path_on_L6 hP hL6c hP_L6_3
        (fun l hl hlz => hL_blue_ord l (erase_subset _ _ hl) hlz)
        (fun hz => hL_blue_all z (erase_subset _ _ hz)) hl1_6 hl2_6 hl12)
      (mem_filter.mp hl1F).2 (mem_filter.mp hl2F).2)
  exact seven_by_seven_deg1_green_c12 hD7 hL7 hDL
    (fun d hd l hl => hcov d l (fun e => Finset.disjoint_left.mp hDL hd (e ▸ hl))) hR_out hD_B1

/-- **§6.5 Seven in `D` with `u` and `r(u) = 1, b(u) <= 1`:**
    Here `H = D.erase u` (`|H| = 6`) is full red to `P` and full blue to `Q`, and `u` is full red to `Q`
    with sole `P`-red neighbor `p0`. -/
private lemma oh_case_7_with_u_eq1 {R B G : SimpleGraph V}
    (hRB : Disjoint R B) (hRG : Disjoint R G) (hBG : Disjoint B G)
    (hcov : ∀ u v : V, u ≠ v → R.Adj u v ∨ B.Adj u v ∨ G.Adj u v)
    {Rows Y P Q D L : Finset V} {f0 z u p0 : V}
    (hP : P.card = 5) (hQ : Q.card = 4) (hD7 : D.card = 7) (hL7 : L.card = 7)
    (hPQ : Disjoint P Q) (hPQ_eq : P ∪ Q = Rows)
    (hDL : Disjoint D L) (hDL_eq : D ∪ L = Y) (hdisj : Disjoint Rows Y)
    (huD : u ∈ D) (huz : u ≠ z) (hp0P : p0 ∈ P)
    (hcross_all : ∀ r ∈ Rows, ∀ y ∈ Y, ¬ R.Adj r y → ¬ B.Adj r y → r = f0 ∧ y = z)
    (hH_fullR : ∀ p ∈ P, ∀ h ∈ D.erase u, R.Adj p h)
    (hH_fullB : ∀ q ∈ Q, ∀ h ∈ D.erase u, B.Adj q h)
    (hu_fullRQ : ∀ q ∈ Q, R.Adj q u)
    (hu_P1 : P.filter (R.Adj u) = {p0})
    (hR_out : ∀ l ∈ L, (D.filter (R.Adj l)).card ≤ 1)
    (hL_r1 : ∀ l ∈ L, (P.filter (R.Adj l)).card ≤ 1)
    (hnoR : ¬ (cycleGraph 12 ⊑ R)) (hnoB : ¬ (cycleGraph 12 ⊑ B)) :
    cycleGraph 12 ⊑ G := by
  let H : Finset V := D.erase u
  have hH6 : H.card = 6 := by rw [card_erase_of_mem huD, hD7]
  have hPsub : P ⊆ Rows := hPQ_eq ▸ subset_union_left
  have hQsub : Q ⊆ Rows := hPQ_eq ▸ subset_union_right
  have hDsub : D ⊆ Y := hDL_eq ▸ subset_union_left
  have hLsub : L ⊆ Y := hDL_eq ▸ subset_union_right
  have hHsub : H ⊆ Y := (erase_subset _ _).trans hDsub
  have huY : u ∈ Y := hDsub huD; have huL : u ∉ L := Finset.disjoint_left.mp hDL huD
  have hPH : Disjoint P H := Disjoint.mono hPsub hHsub hdisj
  have hPL : Disjoint P L := Disjoint.mono hPsub hLsub hdisj
  have hQH : Disjoint Q H := Disjoint.mono hQsub hHsub hdisj
  have hQL : Disjoint Q L := Disjoint.mono hQsub hLsub hdisj
  have hHL : Disjoint H L := Disjoint.mono_left (erase_subset _ _) hDL
  have hRp0u : R.Adj p0 u := (mem_filter.mp (hu_P1.symm ▸ mem_singleton_self p0)).2.symm
  let P4 : Finset V := P.erase p0
  have hP4c : P4.card = 4 := by rw [card_erase_of_mem hp0P, hP]
  have hu_P4_B : ∀ p ∈ P4, B.Adj p u := fun p hp => by
    have hnr : ¬ R.Adj p u := fun hR =>
      (mem_erase.mp hp).1 (mem_singleton.mp (hu_P1 ▸ mem_filter.mpr ⟨erase_subset _ _ hp, hR.symm⟩))
    by_contra hnB; exact huz (hcross_all p (hPsub (erase_subset _ _ hp)) u huY hnr hnB).2
  -- Blue degrees of `L` into `P`!
  have hL_blue_ord : ∀ l ∈ L, l ≠ z → 4 ≤ (P.filter (B.Adj l)).card := fun l hl hlz => by
    have hsub : P.filter (fun p => ¬ R.Adj l p) ⊆ P.filter (B.Adj l) := fun p hp =>
      mem_filter.mpr ⟨(mem_filter.mp hp).1, by
        by_contra hnB; exact hlz (hcross_all p (hPsub (mem_filter.mp hp).1) l (hLsub hl)
          (fun h => (mem_filter.mp hp).2 h.symm) (fun h => hnB h.symm)).2⟩
    have hpart := Finset.card_filter_add_card_filter_not (s := P) (p := R.Adj l)
    have := card_le_card hsub; have := hL_r1 l hl; omega
  have hL_blue_all : ∀ l ∈ L, 3 ≤ (P.filter (B.Adj l)).card := fun l hl => by
    have hm2 : (P.filter fun p => ¬ B.Adj l p).card ≤ 2 := by
      have hsub : P.filter (fun p => ¬ B.Adj l p) ⊆ insert f0 (P.filter (R.Adj l)) := fun p hp => by
        by_cases hR : R.Adj l p
        · exact mem_insert_of_mem (mem_filter.mpr ⟨(mem_filter.mp hp).1, hR⟩)
        · exact (hcross_all p (hPsub (mem_filter.mp hp).1) l (hLsub hl) (fun h => hR h.symm)
            (fun h => (mem_filter.mp hp).2 h.symm)).1 ▸ mem_insert_self _ _
      exact (card_le_card hsub).trans ((card_insert_le _ _).trans (by have := hL_r1 l hl; omega))
    have hpart := Finset.card_filter_add_card_filter_not (s := P) (p := B.Adj l); omega
  -- `Q × L` has no two disjoint blue edges!
  obtain ⟨q_any, hq_anyQ⟩ := card_pos.mp (by omega : 0 < Q.card)
  have hQL_nd : ∀ q1 ∈ Q, ∀ q2 ∈ Q, q1 ≠ q2 → ∀ l1 ∈ L, ∀ l2 ∈ L, l1 ≠ l2 → ¬ (B.Adj q1 l1 ∧ B.Adj q2 l2) :=
    fun q1 hq1 q2 hq2 hq12 l1 hl1 l2 hl2 hl12 ⟨h1, h2⟩ =>
      oh_blue_edges_QL_star hP hQ (by omega) (by omega) hPQ hPH hPL hQH hQL hHL hq_anyQ
        (fun q hq _ => by rw [card_eq_zero.mpr (filter_eq_empty_iff.mpr fun h hh hn => hn (hH_fullB q hq h hh))]; omega)
        (by rw [card_eq_zero.mpr (filter_eq_empty_iff.mpr fun h hh hn => hn (hH_fullB q_any hq_anyQ h hh))]; omega)
        hL_blue_ord hL_blue_all hnoB hq1 hq2 hq12 hl1 hl2 hl12 h1 h2
  -- At most one `l ∈ L` has no red `Q`-neighbor!
  have hnoQred_le1 : (L.filter fun l => ∀ q ∈ Q, ¬ R.Adj q l).card ≤ 1 := by
    by_contra hgt1
    obtain ⟨l1, hl1F, l2, hl2F, hl12⟩ := one_lt_card.mp (by omega : 1 < (L.filter fun l => ∀ q ∈ Q, ¬ R.Adj q l).card)
    have hl1 := (mem_filter.mp hl1F).1; have hl2 := (mem_filter.mp hl2F).1
    have hB3 : ∀ l ∈ L, (∀ q ∈ Q, ¬ R.Adj q l) → 3 ≤ (Q.filter (B.Adj l)).card := fun l hl hnr => by
      have hm1 : (Q.filter fun q => ¬ B.Adj l q).card ≤ 1 := by
        have hsub : Q.filter (fun q => ¬ B.Adj l q) ⊆ {f0} := fun q hq => by
          rw [mem_singleton]; exact (hcross_all q (hQsub (mem_filter.mp hq).1) l (hLsub hl)
            (hnr q (mem_filter.mp hq).1) (fun h => (mem_filter.mp hq).2 h.symm)).1
        exact (card_le_card hsub).trans (by simp)
      have hpart := Finset.card_filter_add_card_filter_not (s := Q) (p := B.Adj l); omega
    obtain ⟨q1, hq1F⟩ := card_pos.mp (by have := hB3 l1 hl1 (mem_filter.mp hl1F).2; omega : 0 < (Q.filter (B.Adj l1)).card)
    obtain ⟨q2, hq2E⟩ := card_pos.mp (by have := oh_card_erase_ge (Q.filter (B.Adj l2)) q1; have := hB3 l2 hl2 (mem_filter.mp hl2F).2; omega :
      0 < ((Q.filter (B.Adj l2)).erase q1).card)
    exact hQL_nd q1 (mem_filter.mp hq1F).1 q2 (mem_filter.mp (erase_subset _ _ hq2E)).1 (mem_erase.mp hq2E).1.symm
      l1 hl1 l2 hl2 hl12 ⟨(mem_filter.mp hq1F).2.symm, (mem_filter.mp (erase_subset _ _ hq2E)).2.symm⟩
  -- For EVERY `p ∈ P4` and `l ∈ L`: if `R.Adj p l`, then `l` has NO red `Q`-neighbor (by `oh_red_7_4_1_c12`)!
  have hP4_noR_if_Qred : ∀ p ∈ P4, ∀ l ∈ L, (∃ q ∈ Q, R.Adj q l) → ¬ R.Adj p l := fun p hp l hl hlQ1 hRpl => by
    have hP_H_6 : ∃ (rs : Fin 4 → V) (ys : Fin 3 → V),
        Function.Injective rs ∧ Function.Injective ys ∧
        (∀ i, rs i ∈ P) ∧ (∀ j, ys j ∈ Y) ∧ (∀ j, ys j ≠ u) ∧ (∀ j, ys j ∉ L) ∧
        rs 0 = p ∧ rs 3 = p0 ∧
        ∀ j : Fin 3, R.Adj (rs ⟨j.val, by omega⟩) (ys j) ∧ R.Adj (rs ⟨j.val + 1, by omega⟩) (ys j) := by
      have hH6' : (D.erase u).card = 6 := hH6
      obtain ⟨rs, ys, hrs, hys, hrP, hyH, h0, h3, hadj⟩ :=
        oh_six_path_of_four_full_one_deg3 hP (by omega : 6 ≤ (D.erase u).card) hp0P (fun r hr _ h hh => hH_fullR r hr h hh)
          (by rw [filter_true_of_mem fun h hh => hH_fullR p0 hp0P h hh, hH6']; omega)
          (a_excl := u) (erase_subset _ _ hp) hp0P (mem_erase.mp hp).1
      exact ⟨rs, ys, hrs, hys, hrP, fun j => hHsub (erase_subset _ _ (hyH j)),
        fun j => (mem_erase.mp (hyH j)).1, fun j => Finset.disjoint_left.mp hHL (erase_subset _ _ (hyH j)), h0, h3, hadj⟩
    have hu_Q2 : 2 ≤ (Q.filter (R.Adj u)).card := by
      rw [filter_true_of_mem fun q hq => (hu_fullRQ q hq).symm, hQ]; omega
    exact oh_red_7_4_1_c12 hQ (by omega) hPQ hPQ_eq hdisj hLsub huY huL hcross_all hQL_nd hu_Q2
      (erase_subset _ _ hp) hp0P hRp0u hP_H_6 hl hRpl hlQ1 hnoR
  -- Hence `P4 × L` has AT MOST 2 non-blue incidences total (`<= 1` red + `<= 1` hole)!
  have hP4_L_om2 : ((P4 ×ˢ L).filter fun e => ¬ B.Adj e.1 e.2).card ≤ 2 := by
    have hR_le1 : ((P4 ×ˢ L).filter fun e => R.Adj e.1 e.2).card ≤ 1 := by
      by_contra hgt1
      obtain ⟨e1, he1F, e2, he2F, he12⟩ := one_lt_card.mp (by omega : 1 < ((P4 ×ˢ L).filter fun e => R.Adj e.1 e.2).card)
      have he1P4 := (mem_product.mp (mem_filter.mp he1F).1).1; have he1L := (mem_product.mp (mem_filter.mp he1F).1).2
      have he2P4 := (mem_product.mp (mem_filter.mp he2F).1).1; have he2L := (mem_product.mp (mem_filter.mp he2F).1).2
      have hnr1 : ∀ q ∈ Q, ¬ R.Adj q e1.2 := fun q hq hR => hP4_noR_if_Qred e1.1 he1P4 e1.2 he1L ⟨q, hq, hR⟩ (mem_filter.mp he1F).2
      have hnr2 : ∀ q ∈ Q, ¬ R.Adj q e2.2 := fun q hq hR => hP4_noR_if_Qred e2.1 he2P4 e2.2 he2L ⟨q, hq, hR⟩ (mem_filter.mp he2F).2
      have hEq2 : e1.2 = e2.2 := by
        by_contra hne
        have hsub2 : ({e1.2, e2.2} : Finset V) ⊆ L.filter fun l => ∀ q ∈ Q, ¬ R.Adj q l :=
          insert_subset (mem_filter.mpr ⟨he1L, hnr1⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨he2L, hnr2⟩))
        have hle := card_le_card hsub2; rw [card_pair hne] at hle; omega
      have hne1 : e1.1 ≠ e2.1 := fun h1 => he12 (Prod.ext h1 hEq2)
      have hsub2 : ({e1.1, e2.1} : Finset V) ⊆ P.filter (R.Adj e1.2) :=
        insert_subset (mem_filter.mpr ⟨erase_subset _ _ he1P4, (mem_filter.mp he1F).2.symm⟩)
          (singleton_subset_iff.mpr (mem_filter.mpr ⟨erase_subset _ _ he2P4, hEq2 ▸ (mem_filter.mp he2F).2.symm⟩))
      have hle := card_le_card hsub2; rw [card_pair hne1] at hle; have := hL_r1 e1.2 he1L; omega
    have hsub : (P4 ×ˢ L).filter (fun e => ¬ B.Adj e.1 e.2) ⊆ insert (f0, z) ((P4 ×ˢ L).filter fun e => R.Adj e.1 e.2) := fun e he => by
      by_cases hR : R.Adj e.1 e.2
      · exact mem_insert_of_mem (mem_filter.mpr ⟨(mem_filter.mp he).1, hR⟩)
      · have hfz := hcross_all e.1 (hPsub (erase_subset _ _ (mem_product.mp (mem_filter.mp he).1).1))
          e.2 (hLsub (mem_product.mp (mem_filter.mp he).1).2) hR (mem_filter.mp he).2
        have hEq : e = (f0, z) := Prod.ext hfz.1 hfz.2
        rw [hEq]; exact mem_insert_self _ _
    exact (card_le_card hsub).trans ((card_insert_le _ _).trans (by omega))
  -- Branch A: All pairs `l1 ≠ l2 ∈ L` have a blue 10-path via SOME 5-subset `P5 ⊆ Rows` -> `seven_by_seven_deg1_green_c12`!
  by_cases hall_Bpath : ∀ l1 (hl1 : l1 ∈ L) l2 (hl2 : l2 ∈ L), l1 ≠ l2 →
      ∃ P5 : Finset V, P5 ⊆ Rows ∧ HasBipPath (fun (p : P5) (l : L) => B.Adj p.1 l.1) 5 ⟨l1, hl1⟩ ⟨l2, hl2⟩
  · have hD_B1 : ∀ d ∈ D, (L.filter (B.Adj d)).card ≤ 1 := fun d hd => by
      by_contra hgt1
      obtain ⟨l1, hl1F, l2, hl2F, hl12⟩ := one_lt_card.mp (by omega : 1 < (L.filter (B.Adj d)).card)
      obtain ⟨P5, hP5s, hp⟩ := hall_Bpath l1 (mem_filter.mp hl1F).1 l2 (mem_filter.mp hl2F).1 hl12
      exact hnoB (bipPath5_with_apex_c12 (mem_filter.mp hl1F).1 (mem_filter.mp hl2F).1
        (Disjoint.mono hP5s hLsub hdisj) (Finset.disjoint_right.mp (Disjoint.mono_left hP5s hdisj) (hDsub hd))
        (Finset.disjoint_left.mp hDL hd) hp (mem_filter.mp hl1F).2 (mem_filter.mp hl2F).2)
    exact seven_by_seven_deg1_green_c12 hD7 hL7 hDL
      (fun d hd l hl => hcov d l (fun e => Finset.disjoint_left.mp hDL hd (e ▸ hl))) hR_out hD_B1
  -- Branch B: Fix a failing pair `b1 ≠ b2 ∈ L`!
  push Not at hall_Bpath
  obtain ⟨b1, hb1L, b2, hb2L, hb12, hno_Bpath⟩ := hall_Bpath
  -- Helper: lift `HasBipPath` on `L6 ⊆ L` to `L`!
  have hno_Bpath_L6 : ∀ (P5 L6 : Finset V), P5 ⊆ Rows → L6 ⊆ L →
      ∀ (hb1 : b1 ∈ L6) (hb2 : b2 ∈ L6),
      ¬ HasBipPath (fun (p : P5) (l : L6) => B.Adj p.1 l.1) 5 ⟨b1, hb1⟩ ⟨b2, hb2⟩ := fun P5 L6 hP5s hL6s hb1 hb2 hp => by
    obtain ⟨xs, ys, hxs, hys, hy0, hy5, hadj⟩ := hp
    exact hno_Bpath P5 hP5s ⟨xs, fun i => ⟨(ys i).1, hL6s (ys i).2⟩, hxs,
      fun a b h => hys (Subtype.ext (Subtype.mk.inj h)),
      Subtype.ext (by dsimp only; rw [hy0]), Subtype.ext (by dsimp only; rw [hy5]), hadj⟩
  -- Hence `p0` sees `>= 3` of `L` in `R`!
  have hp0_R3_L : 3 ≤ (L.filter (R.Adj p0)).card := by
    obtain ⟨l_out, hl_outE⟩ := card_pos.mp (by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hb12.symm, hb2L⟩), card_erase_of_mem hb1L, hL7]; omega :
      0 < ((L.erase b1).erase b2).card)
    let L6 : Finset V := L.erase l_out
    have hL6c : L6.card = 6 := by rw [card_erase_of_mem (erase_subset _ _ (erase_subset _ _ hl_outE)), hL7]
    have hb1_6 : b1 ∈ L6 := mem_erase.mpr ⟨(mem_erase.mp (erase_subset _ _ hl_outE)).1.symm, hb1L⟩
    have hb2_6 : b2 ∈ L6 := mem_erase.mpr ⟨(mem_erase.mp hl_outE).1.symm, hb2L⟩
    have hp0_B2 : (L6.filter (B.Adj p0)).card ≤ 2 := by
      by_contra hge3
      refine hno_Bpath_L6 P L6 hPsub (erase_subset _ _) hb1_6 hb2_6
        (oh_blue_ten_path_on_L6 hP hL6c (fun p hp => ?_)
          (fun l hl hlz => hL_blue_ord l (erase_subset _ _ hl) hlz)
          (fun hz => hL_blue_all z (erase_subset _ _ hz)) hb1_6 hb2_6 hb12)
      by_cases e : p = p0
      · rw [e]; omega
      · have hm2 : (L6.filter fun l => ¬ B.Adj p l).card ≤ 2 :=
          (card_le_card_of_injOn (fun l => (p, l))
            (fun l hl => mem_filter.mpr ⟨mem_product.mpr ⟨mem_erase.mpr ⟨e, hp⟩, erase_subset _ _ (mem_filter.mp hl).1⟩, (mem_filter.mp hl).2⟩)
            (fun _ _ _ _ h => (Prod.mk.inj h).2)).trans hP4_L_om2
        have hpart := Finset.card_filter_add_card_filter_not (s := L6) (p := B.Adj p); omega
    have hsub : L6.filter (fun l => ¬ B.Adj p0 l) ⊆ insert z (L.filter (R.Adj p0)) := fun l hl => by
      by_cases hR : R.Adj p0 l
      · exact mem_insert_of_mem (mem_filter.mpr ⟨erase_subset _ _ (mem_filter.mp hl).1, hR⟩)
      · exact (hcross_all p0 (hPsub hp0P) l (hLsub (erase_subset _ _ (mem_filter.mp hl).1)) hR (mem_filter.mp hl).2).2 ▸ mem_insert_self _ _
    have hpart := Finset.card_filter_add_card_filter_not (s := L6) (p := B.Adj p0)
    have hle := (card_le_card hsub).trans (card_insert_le _ _); omega
  -- AND NO `q ∈ Q` has `>= 4` blue neighbors in `L` (by `oh_blue_ten_path_swap_q`)!
  have hQ_B3_L : ∀ q ∈ Q, (L.filter (B.Adj q)).card ≤ 3 := fun q hq => by
    by_contra hge4
    -- Pick `l_out ∈ (L.erase b1).erase b2` so `L6 := L.erase l_out` retains `>= 4` blue neighbors of `q`!
    have hex_out : ∃ l_out ∈ (L.erase b1).erase b2, 4 ≤ ((L.erase l_out).filter (B.Adj q)).card := by
      by_cases h5 : 5 ≤ (L.filter (B.Adj q)).card
      · obtain ⟨l_out, hl_outE⟩ := card_pos.mp (by
          rw [card_erase_of_mem (mem_erase.mpr ⟨hb12.symm, hb2L⟩), card_erase_of_mem hb1L, hL7]; omega :
          0 < ((L.erase b1).erase b2).card)
        refine ⟨l_out, hl_outE, ?_⟩
        have hEq : (L.erase l_out).filter (B.Adj q) = (L.filter (B.Adj q)).erase l_out := by ext l; simp only [mem_filter, mem_erase]; tauto
        rw [hEq]; have := oh_card_erase_ge (L.filter (B.Adj q)) l_out; omega
      · -- `|(L.filter (B.Adj q))| = 4`, so `L \ L.filter (B.Adj q)` has size 3 -> pick one avoiding `{b1, b2}`!
        have hnotB3 : 1 ≤ (((L.filter fun l => ¬ B.Adj q l).erase b1).erase b2).card := by
          have hpart := Finset.card_filter_add_card_filter_not (s := L) (p := B.Adj q)
          have h1 := oh_card_erase_ge (L.filter fun l => ¬ B.Adj q l) b1
          have h2 := oh_card_erase_ge ((L.filter fun l => ¬ B.Adj q l).erase b1) b2; omega
        obtain ⟨l_out, hl_outE⟩ := card_pos.mp (by omega : 0 < (((L.filter fun l => ¬ B.Adj q l).erase b1).erase b2).card)
        have hne2 := (mem_erase.mp hl_outE).1; have hne1 := (mem_erase.mp (erase_subset _ _ hl_outE)).1
        have hlF := mem_filter.mp (erase_subset _ _ (erase_subset _ _ hl_outE))
        refine ⟨l_out, mem_erase.mpr ⟨hne2, mem_erase.mpr ⟨hne1, hlF.1⟩⟩, ?_⟩
        have hsub : L.filter (B.Adj q) ⊆ (L.erase l_out).filter (B.Adj q) := fun l hl =>
          mem_filter.mpr ⟨mem_erase.mpr ⟨fun e => hlF.2 (e ▸ (mem_filter.mp hl).2), (mem_filter.mp hl).1⟩, (mem_filter.mp hl).2⟩
        have := card_le_card hsub; omega
    obtain ⟨l_out, hl_outE, hq_L6_4⟩ := hex_out
    let L6 : Finset V := L.erase l_out
    have hL6c : L6.card = 6 := by rw [card_erase_of_mem (erase_subset _ _ (erase_subset _ _ hl_outE)), hL7]
    have hb1_6 : b1 ∈ L6 := mem_erase.mpr ⟨(mem_erase.mp (erase_subset _ _ hl_outE)).1.symm, hb1L⟩
    have hb2_6 : b2 ∈ L6 := mem_erase.mpr ⟨(mem_erase.mp hl_outE).1.symm, hb2L⟩
    have hP4_L6_om3 : ((P4 ×ˢ L6).filter fun e => ¬ B.Adj e.1 e.2).card ≤ 3 :=
      (card_le_card fun e he => mem_filter.mpr ⟨mem_product.mpr ⟨(mem_product.mp (mem_filter.mp he).1).1,
        erase_subset _ _ (mem_product.mp (mem_filter.mp he).1).2⟩, (mem_filter.mp he).2⟩).trans (by omega)
    have hL_P4_ord : ∀ l ∈ L6, l ≠ z → 3 ≤ (P4.filter (B.Adj l)).card := fun l hl hlz => by
      have h1 := oh_card_erase_ge (P.filter (B.Adj l)) p0; have h2 := hL_blue_ord l (erase_subset _ _ hl) hlz
      have hsub : (P.filter (B.Adj l)).erase p0 ⊆ P4.filter (B.Adj l) := fun p hp =>
        mem_filter.mpr ⟨mem_erase.mpr ⟨(mem_erase.mp hp).1, (mem_filter.mp (erase_subset _ _ hp)).1⟩, (mem_filter.mp (erase_subset _ _ hp)).2⟩
      have := card_le_card hsub; omega
    have hL_P4_z : z ∈ L6 → 2 ≤ (P4.filter (B.Adj z)).card := fun hz => by
      have h1 := oh_card_erase_ge (P.filter (B.Adj z)) p0; have h2 := hL_blue_all z (erase_subset _ _ hz)
      have hsub : (P.filter (B.Adj z)).erase p0 ⊆ P4.filter (B.Adj z) := fun p hp =>
        mem_filter.mpr ⟨mem_erase.mpr ⟨(mem_erase.mp hp).1, (mem_filter.mp (erase_subset _ _ hp)).1⟩, (mem_filter.mp (erase_subset _ _ hp)).2⟩
      have := card_le_card hsub; omega
    exact hno_Bpath_L6 (insert q P4) L6 (insert_subset (hQsub hq) ((erase_subset _ _).trans hPsub))
      (erase_subset _ _) hb1_6 hb2_6
      (oh_blue_ten_path_swap_q hP4c (fun hm => Finset.disjoint_left.mp hPQ (erase_subset _ _ hm) hq) hL6c
        hP4_L6_om3 hL_P4_ord hL_P4_z hq_L6_4 hb1_6 hb2_6 hb12)
  -- Now choose `l_drop ∈ L`, set `J := insert u (L.erase l_drop)` (`|J| = 7`), `Q5 := insert p0 Q` (`|Q5| = 5`),
  -- and find `r1 ≠ r2 ∈ Q5` with `4 <= deg_R(r1, J)`, `3 <= deg_R(r2, J)`, `Q3` missing `<= 1` on `J`, and `P4 × J` full blue except `<= 1` hole!
  let Q5 : Finset V := insert p0 Q
  have hp0Q : p0 ∉ Q := Finset.disjoint_left.mp hPQ hp0P
  have hQ5c : Q5.card = 5 := by rw [card_insert_of_notMem hp0Q, hQ]
  have hQ5P4 : Disjoint Q5 P4 := disjoint_insert_left.mpr ⟨notMem_erase p0 P, Disjoint.mono_right (erase_subset _ _) hPQ.symm⟩
  have hQ5sub : Q5 ⊆ Rows := insert_subset (hPsub hp0P) hQsub
  have hP4sub : P4 ⊆ Rows := (erase_subset _ _).trans hPsub
  let LU : Finset V := insert u L
  have hLUc : LU.card = 8 := by rw [card_insert_of_notMem huL, hL7]
  have hp0_LU4 : 4 ≤ (LU.filter (R.Adj p0)).card := by
    have hEq : LU.filter (R.Adj p0) = insert u (L.filter (R.Adj p0)) := by
      ext x; simp only [LU, mem_filter, mem_insert]
      exact ⟨fun ⟨hx, hR⟩ => hx.elim Or.inl (fun hl => Or.inr ⟨hl, hR⟩),
             fun h => h.elim (fun e => ⟨Or.inl e, e ▸ hRp0u⟩) (fun ⟨hl, hR⟩ => ⟨Or.inr hl, hR⟩)⟩
    rw [hEq, card_insert_of_notMem (fun hm => huL (mem_filter.mp hm).1)]; omega
  have hex_J : ∃ l_drop ∈ L, ∃ r1 ∈ Q5, ∃ r2 ∈ Q5, r1 ≠ r2 ∧
      ((((Q5.erase r1).erase r2) ×ˢ (LU.erase l_drop)).filter fun e => ¬ R.Adj e.1 e.2).card ≤ 1 ∧
      4 ≤ ((LU.erase l_drop).filter (R.Adj r1)).card ∧
      3 ≤ ((LU.erase l_drop).filter (R.Adj r2)).card ∧
      (∀ p ∈ P4, ∀ j ∈ LU.erase l_drop, ¬ R.Adj p j) := by
    -- Helper when `l_drop ∈ L` satisfies `∀ l ∈ L.erase l_drop, ∀ q ∈ Q, ¬ B.Adj q l` (Empty / Label-star)!
    have hcase_label : ∀ l_drop ∈ L, (∀ l ∈ L, l ≠ l_drop → ∀ q ∈ Q, ¬ B.Adj q l) →
        ∃ l_d ∈ L, ∃ r1 ∈ Q5, ∃ r2 ∈ Q5, r1 ≠ r2 ∧
          ((((Q5.erase r1).erase r2) ×ˢ (LU.erase l_d)).filter fun e => ¬ R.Adj e.1 e.2).card ≤ 1 ∧
          4 ≤ ((LU.erase l_d).filter (R.Adj r1)).card ∧
          3 ≤ ((LU.erase l_d).filter (R.Adj r2)).card ∧
          (∀ p ∈ P4, ∀ j ∈ LU.erase l_d, ¬ R.Adj p j) := fun l_drop hld hnoB_QL => by
      let J := LU.erase l_drop
      have hJeq : J = insert u (L.erase l_drop) := by
        ext x; simp only [J, LU, mem_erase, mem_insert]
        exact ⟨fun ⟨hne, hx⟩ => hx.elim Or.inl (fun hl => Or.inr ⟨hne, hl⟩),
               fun h => h.elim (fun e => ⟨fun e' => huL (e ▸ e' ▸ hld), Or.inl e⟩) (fun ⟨hne, hl⟩ => ⟨hne, Or.inr hl⟩)⟩
      refine ⟨l_drop, hld, q_any, mem_insert_of_mem hq_anyQ, p0, mem_insert_self _ _, fun e => hp0Q (e ▸ hq_anyQ), ?_, ?_, ?_, ?_⟩
      · -- `(Q5.erase q_any).erase p0 ⊆ Q` has ZERO blue edges to `J`, so `<= 1` non-red pair!
        have hsub : (((Q5.erase q_any).erase p0) ×ˢ J).filter (fun e => ¬ R.Adj e.1 e.2) ⊆ {(f0, z)} := fun e he => by
          have heQ : e.1 ∈ Q := (mem_insert.mp (erase_subset _ _ (erase_subset _ _ (mem_product.mp (mem_filter.mp he).1).1))).resolve_left
            (mem_erase.mp (mem_product.mp (mem_filter.mp he).1).1).1
          have heJ := (mem_product.mp (mem_filter.mp he).1).2
          have hnoB_e : ¬ B.Adj e.1 e.2 := by
            rw [hJeq] at heJ; rcases mem_insert.mp heJ with heq | hl
            · rw [heq]; exact SimpleGraph.disjoint_left.mp hRB e.1 u (hu_fullRQ e.1 heQ)
            · exact hnoB_QL e.2 (erase_subset _ _ hl) (mem_erase.mp hl).1 e.1 heQ
          have hfz := hcross_all e.1 (hQsub heQ) e.2 (insert_subset huY hLsub (erase_subset _ _ heJ)) (mem_filter.mp he).2 hnoB_e
          rw [mem_singleton]; exact Prod.ext hfz.1 hfz.2
        exact (card_le_card hsub).trans (by simp)
      · -- `q_any ∈ Q` has `<= 1` non-red pair on `J` (`|J| = 7`), so `>= 6 >= 4` red!
        have hJc : J.card = 7 := by rw [card_erase_of_mem (mem_insert_of_mem hld), hLUc]
        have hm1 : (J.filter fun j => ¬ R.Adj q_any j).card ≤ 1 := by
          have hsub : J.filter (fun j => ¬ R.Adj q_any j) ⊆ {z} := fun j hj => by
            have hjJ := (mem_filter.mp hj).1
            have hnoB_j : ¬ B.Adj q_any j := by
              rw [hJeq] at hjJ; rcases mem_insert.mp hjJ with heq | hl
              · rw [heq]; exact SimpleGraph.disjoint_left.mp hRB q_any u (hu_fullRQ q_any hq_anyQ)
              · exact hnoB_QL j (erase_subset _ _ hl) (mem_erase.mp hl).1 q_any hq_anyQ
            rw [mem_singleton]
            exact (hcross_all q_any (hQsub hq_anyQ) j (insert_subset huY hLsub (erase_subset _ _ hjJ)) (mem_filter.mp hj).2 hnoB_j).2
          exact (card_le_card hsub).trans (by simp)
        have hpart := Finset.card_filter_add_card_filter_not (s := J) (p := R.Adj q_any)
        change 4 ≤ (J.filter (R.Adj q_any)).card; omega
      · -- `p0` has `>= 4` in `LU`, so `>= 3` in `J`!
        have hEq : J.filter (R.Adj p0) = (LU.filter (R.Adj p0)).erase l_drop := by ext x; simp only [J, mem_filter, mem_erase]; tauto
        rw [hEq]; have := oh_card_erase_ge (LU.filter (R.Adj p0)) l_drop; omega
      · -- `P4 × J` has ZERO red edges!
        intro p hp j hj hRpj
        change j ∈ J at hj; rw [hJeq] at hj; rcases mem_insert.mp hj with heq | hl
        · rw [heq] at hRpj; exact SimpleGraph.disjoint_left.mp hRB p u hRpj (hu_P4_B p hp)
        · -- Every `j ∈ L.erase l_drop` has `>= 3 >= 1` red `Q`-neighbors -> `hP4_noR_if_Qred`!
          have hQred1 : ∃ q ∈ Q, R.Adj q j := by
            have hm1 : (Q.filter fun q => ¬ R.Adj q j).card ≤ 1 := by
              have hsub : Q.filter (fun q => ¬ R.Adj q j) ⊆ {f0} := fun q hq => by
                rw [mem_singleton]; exact (hcross_all q (hQsub (mem_filter.mp hq).1) j (hLsub (erase_subset _ _ hl))
                  (mem_filter.mp hq).2 (hnoB_QL j (erase_subset _ _ hl) (mem_erase.mp hl).1 q (mem_filter.mp hq).1)).1
              exact (card_le_card hsub).trans (by simp)
            have hpart := Finset.card_filter_add_card_filter_not (s := Q) (p := fun q => R.Adj q j)
            obtain ⟨q, hqF⟩ := card_pos.mp (by omega : 0 < (Q.filter fun q => R.Adj q j).card)
            exact ⟨q, (mem_filter.mp hqF).1, (mem_filter.mp hqF).2⟩
          exact hP4_noR_if_Qred p hp j (erase_subset _ _ hl) hQred1 hRpj
    rcases oh_bip_no_two_disj_is_star hQL_nd with hem | ⟨q0, hq0Q, hstarQ⟩ | ⟨lStar, hlStarL, hstarL⟩
    · obtain ⟨l0, hl0⟩ := card_pos.mp (by omega : 0 < L.card)
      exact hcase_label l0 hl0 fun l hl _ q hq => hem q hq l hl
    · -- Row-centred blue star at `q0 ∈ Q`: `q0` has `>= 4` red in `LU` (`<= 3` blue + `<= 1` hole in `L`, plus `u`)!
      have hq0_LU4 : 4 ≤ (LU.filter (R.Adj q0)).card := by
        have hm4 : (L.filter fun l => ¬ R.Adj q0 l).card ≤ 4 := by
          have hsub : L.filter (fun l => ¬ R.Adj q0 l) ⊆ insert z (L.filter (B.Adj q0)) := fun l hl => by
            by_cases hB : B.Adj q0 l
            · exact mem_insert_of_mem (mem_filter.mpr ⟨(mem_filter.mp hl).1, hB⟩)
            · exact (hcross_all q0 (hQsub hq0Q) l (hLsub (mem_filter.mp hl).1) (mem_filter.mp hl).2 hB).2 ▸ mem_insert_self _ _
          exact (card_le_card hsub).trans ((card_insert_le _ _).trans (by have := hQ_B3_L q0 hq0Q; omega))
        have hpart := Finset.card_filter_add_card_filter_not (s := L) (p := R.Adj q0)
        have hEq : LU.filter (R.Adj q0) = insert u (L.filter (R.Adj q0)) := by
          ext x; simp only [LU, mem_filter, mem_insert]
          exact ⟨fun ⟨hx, hR⟩ => hx.elim Or.inl (fun hl => Or.inr ⟨hl, hR⟩),
                 fun h => h.elim (fun e => ⟨Or.inl e, e ▸ hu_fullRQ q0 hq0Q⟩) (fun ⟨hl, hR⟩ => ⟨Or.inr hl, hR⟩)⟩
        rw [hEq, card_insert_of_notMem (fun hm => huL (mem_filter.mp hm).1)]; omega
      -- Choose `l_drop ∈ L` keeping `p0` at `>= 4` (if `|LU.filter (R.Adj p0)| >= 5` any `l_drop`, else pick `l_drop ∈ L \ N_R(p0)`)!
      have hex_drop : ∃ l_drop ∈ L, 4 ≤ ((LU.erase l_drop).filter (R.Adj p0)).card := by
        by_cases h5 : 5 ≤ (LU.filter (R.Adj p0)).card
        · obtain ⟨l0, hl0⟩ := card_pos.mp (by omega : 0 < L.card)
          refine ⟨l0, hl0, ?_⟩
          have hEq : (LU.erase l0).filter (R.Adj p0) = (LU.filter (R.Adj p0)).erase l0 := by ext x; simp only [mem_filter, mem_erase]; tauto
          rw [hEq]; have := oh_card_erase_ge (LU.filter (R.Adj p0)) l0; omega
        · -- `|(L.filter (R.Adj p0))| = 3`, so `L.filter (¬ R.Adj p0)` has size `4 > 0`!
          have hpart := Finset.card_filter_add_card_filter_not (s := L) (p := R.Adj p0)
          have h3le : (L.filter (R.Adj p0)).card ≤ 3 := by
            have hsub : insert u (L.filter (R.Adj p0)) ⊆ LU.filter (R.Adj p0) :=
              insert_subset (mem_filter.mpr ⟨mem_insert_self _ _, hRp0u⟩)
                fun l hl => mem_filter.mpr ⟨mem_insert_of_mem (mem_filter.mp hl).1, (mem_filter.mp hl).2⟩
            have hle := card_le_card hsub; rw [card_insert_of_notMem (fun hm => huL (mem_filter.mp hm).1)] at hle; omega
          obtain ⟨l0, hl0F⟩ := card_pos.mp (by omega : 0 < (L.filter fun l => ¬ R.Adj p0 l).card)
          refine ⟨l0, (mem_filter.mp hl0F).1, ?_⟩
          have hsub : LU.filter (R.Adj p0) ⊆ (LU.erase l0).filter (R.Adj p0) := fun x hx =>
            mem_filter.mpr ⟨mem_erase.mpr ⟨fun e => (mem_filter.mp hl0F).2 (e ▸ (mem_filter.mp hx).2), (mem_filter.mp hx).1⟩, (mem_filter.mp hx).2⟩
          exact hp0_LU4.trans (card_le_card hsub)
      obtain ⟨l_drop, hld, hp0_J4⟩ := hex_drop
      refine ⟨l_drop, hld, p0, mem_insert_self _ _, q0, mem_insert_of_mem hq0Q, fun e => hp0Q (e ▸ hq0Q), ?_, hp0_J4, ?_, ?_⟩
      · have hsub : (((Q5.erase p0).erase q0) ×ˢ (LU.erase l_drop)).filter (fun e => ¬ R.Adj e.1 e.2) ⊆ {(f0, z)} := fun e he => by
          have he1 := (mem_product.mp (mem_filter.mp he).1).1; have he2 := (mem_product.mp (mem_filter.mp he).1).2
          have heQ : e.1 ∈ Q := (mem_insert.mp (erase_subset _ _ (erase_subset _ _ he1))).resolve_left (mem_erase.mp (erase_subset _ _ he1)).1
          have heq0 : e.1 ≠ q0 := (mem_erase.mp he1).1
          have hnoB_e : ¬ B.Adj e.1 e.2 := by
            rcases mem_insert.mp (erase_subset _ _ he2) with heq | hl
            · rw [heq]; exact SimpleGraph.disjoint_left.mp hRB e.1 u (hu_fullRQ e.1 heQ)
            · exact hstarQ e.1 heQ heq0 e.2 hl
          have hfz := hcross_all e.1 (hQsub heQ) e.2 (insert_subset huY hLsub (erase_subset _ _ he2)) (mem_filter.mp he).2 hnoB_e
          rw [mem_singleton]; exact Prod.ext hfz.1 hfz.2
        exact (card_le_card hsub).trans (by simp)
      · have hEq : (LU.erase l_drop).filter (R.Adj q0) = (LU.filter (R.Adj q0)).erase l_drop := by ext x; simp only [mem_filter, mem_erase]; tauto
        rw [hEq]; have := oh_card_erase_ge (LU.filter (R.Adj q0)) l_drop; omega
      · intro p hp j hj hRpj
        rcases mem_insert.mp (erase_subset _ _ hj) with heq | hl
        · rw [heq] at hRpj; exact SimpleGraph.disjoint_left.mp hRB p u hRpj (hu_P4_B p hp)
        · have hQred1 : ∃ q ∈ Q, R.Adj q j := by
            have hQ3c : (Q.erase q0).card = 3 := by rw [card_erase_of_mem hq0Q, hQ]
            have hm1 : ((Q.erase q0).filter fun q => ¬ R.Adj q j).card ≤ 1 := by
              have hsub : (Q.erase q0).filter (fun q => ¬ R.Adj q j) ⊆ {f0} := fun q hq => by
                rw [mem_singleton]; exact (hcross_all q (hQsub (erase_subset _ _ (mem_filter.mp hq).1)) j (hLsub hl)
                  (mem_filter.mp hq).2 (hstarQ q (erase_subset _ _ (mem_filter.mp hq).1) (mem_erase.mp (mem_filter.mp hq).1).1 j hl)).1
              exact (card_le_card hsub).trans (by simp)
            have hpart := Finset.card_filter_add_card_filter_not (s := Q.erase q0) (p := fun q => R.Adj q j)
            obtain ⟨q, hqF⟩ := card_pos.mp (by omega : 0 < ((Q.erase q0).filter fun q => R.Adj q j).card)
            exact ⟨q, erase_subset _ _ (mem_filter.mp hqF).1, (mem_filter.mp hqF).2⟩
          exact hP4_noR_if_Qred p hp j hl hQred1 hRpj
    · exact hcase_label lStar hlStarL hstarL
  obtain ⟨l_drop, hldL, r1, hr1Q5, r2, hr2Q5, hr12, hQ3_om1, hr1_J4, hr2_J3, hP4_noR_J⟩ := hex_J
  let J : Finset V := LU.erase l_drop
  have hJc : J.card = 7 := by rw [card_erase_of_mem (mem_insert_of_mem hldL), hLUc]
  have hJsub : J ⊆ Y := (erase_subset _ _).trans (insert_subset huY hLsub)
  have hJH : Disjoint J H := Finset.disjoint_left.mpr fun j hj hjH => by
    rcases mem_insert.mp (erase_subset _ _ hj) with rfl | hl
    · exact (mem_erase.mp hjH).1 rfl
    · exact Finset.disjoint_left.mp hHL hjH hl
  have hld_J : l_drop ∉ J := notMem_erase _ _
  have hld_H : l_drop ∉ H := Finset.disjoint_right.mp hHL hldL
  have hld_P4 : l_drop ∉ P4 := Finset.disjoint_right.mp (Disjoint.mono_left hP4sub hdisj) (hLsub hldL)
  -- Step 6: Every `x ∈ insert l_drop H` has `(J.filter (R.Adj x)).card <= 1` (by `oh_red_ten_path_3full_deg4_deg3`)!
  have hR_out_J : ∀ x ∈ insert l_drop H, (J.filter (R.Adj x)).card ≤ 1 := fun x hx => by
    by_contra hgt1
    obtain ⟨j1, hj1F, j2, hj2F, hj12⟩ := one_lt_card.mp (by omega : 1 < (J.filter (R.Adj x)).card)
    have hxY : x ∈ Y := (mem_insert.mp hx).elim (fun e => e ▸ hLsub hldL) (fun h => hHsub h)
    have hxJ : x ∉ J := (mem_insert.mp hx).elim (fun e => e ▸ hld_J) (fun h => Finset.disjoint_right.mp hJH h)
    exact hnoR (bipPath5_with_apex_c12 (mem_filter.mp hj1F).1 (mem_filter.mp hj2F).1
      (Disjoint.mono hQ5sub hJsub hdisj) (Finset.disjoint_right.mp (Disjoint.mono_left hQ5sub hdisj) hxY) hxJ
      (oh_red_ten_path_3full_deg4_deg3 hQ5c hJc hr1Q5 hr2Q5 hr12 hQ3_om1 hr1_J4 hr2_J3
        (mem_filter.mp hj1F).1 (mem_filter.mp hj2F).1 hj12)
      (mem_filter.mp hj1F).2 (mem_filter.mp hj2F).2)
  -- AND every `j ∈ J` has `(H.filter (R.Adj j)).card <= 1` (since `H` is FULL red to `P`!)!
  have hR_J_to_H : ∀ j ∈ J, (H.filter (R.Adj j)).card ≤ 1 := fun j hj => by
    by_contra hgt1
    obtain ⟨h1, hh1F, h2, hh2F, hh12⟩ := one_lt_card.mp (by omega : 1 < (H.filter (R.Adj j)).card)
    have hp_H' := bipPath_of_deg_ge_m_and_2 (R := R.Adj) (m := 5) (by decide) hP hH6
      (fun p hp => by rw [filter_true_of_mem fun h hh => hH_fullR p hp h hh, hH6]; omega)
      (fun h hh => by rw [filter_true_of_mem fun p hp => hH_fullR p hp h hh, hP]; omega)
      (mem_filter.mp hh1F).1 (mem_filter.mp hh2F).1 hh12
    exact hnoR (bipPath5_with_apex_c12 (mem_filter.mp hh1F).1 (mem_filter.mp hh2F).1 hPH
      (Finset.disjoint_right.mp (Disjoint.mono_left hPsub hdisj) (hJsub hj)) (Finset.disjoint_left.mp hJH hj)
      hp_H' (mem_filter.mp hh1F).2 (mem_filter.mp hh2F).2)
  -- `(P4, J)` is a blue quartet missing `<= 1` edge total!
  obtain ⟨p4_any, hp4_any⟩ := card_pos.mp (by omega : 0 < P4.card)
  have hP4_miss1 : ∀ p ∈ P4, (J.filter fun j => ¬ B.Adj p j).card ≤ 1 := fun p hp => by
    have hsub : J.filter (fun j => ¬ B.Adj p j) ⊆ {z} := fun j hj => by
      rw [mem_singleton]; exact (hcross_all p (hP4sub hp) j (hJsub (mem_filter.mp hj).1)
        (hP4_noR_J p hp j (mem_filter.mp hj).1) (mem_filter.mp hj).2).2
    exact (card_le_card hsub).trans (by simp)
  have hJ_degP4 : ∀ j ∈ J, 2 ≤ (P4.filter (B.Adj j)).card := fun j hj => by
    have hm1 : (P4.filter fun p => ¬ B.Adj j p).card ≤ 1 := by
      have hsub : P4.filter (fun p => ¬ B.Adj j p) ⊆ {f0} := fun p hp => by
        rw [mem_singleton]; exact (hcross_all p (hP4sub (mem_filter.mp hp).1) j (hJsub hj)
          (hP4_noR_J p (mem_filter.mp hp).1 j hj) (fun h => (mem_filter.mp hp).2 h.symm)).1
      exact (card_le_card hsub).trans (by simp)
    have hpart := Finset.card_filter_add_card_filter_not (s := P4) (p := B.Adj j); omega
  -- Blue links `J × H` have no two disjoint edges (`oh_blue_cross_no_two_disjoint` since `Q` is full blue on `H`)!
  have hJH_nd : ∀ j1 ∈ J, ∀ j2 ∈ J, j1 ≠ j2 → ∀ h1 ∈ H, ∀ h2 ∈ H, h1 ≠ h2 → ¬ (B.Adj j1 h1 ∧ B.Adj j2 h2) :=
    fun j1 hj1 j2 hj2 hj12 h1 hh1 h2 hh2 hh12 ⟨hB1, hB2⟩ =>
      oh_blue_cross_no_two_disjoint hP4c (by omega) (Disjoint.mono hP4sub hJsub hdisj) hJH
        (Disjoint.mono hP4sub hHsub hdisj) hp4_any (fun p hp _ => hP4_miss1 p hp)
        ((hP4_miss1 p4_any hp4_any).trans (by omega)) hJ_degP4
        (fun x1 hx1 x2 hx2 _ => ⟨q_any, Finset.disjoint_right.mp (Disjoint.mono_left (erase_subset _ _) hPQ) hq_anyQ,
          Finset.disjoint_left.mp (Disjoint.mono hQsub hJsub hdisj) hq_anyQ,
          Finset.disjoint_left.mp hQH hq_anyQ, hH_fullB q_any hq_anyQ x1 hx1, hH_fullB q_any hq_anyQ x2 hx2⟩)
        hnoB hj1 hj2 hj12 hh1 hh2 hh12 hB1 hB2
  -- Helper for Empty / `J`-centred blue star: drop `j0 ∈ J`, close `6 × 6` green on `J.erase j0 × H` (`5 + 5 = 10 >= 7`)!
  have hclose_no_H_star : ∀ j0 ∈ J, (∀ j ∈ J, j ≠ j0 → ∀ h ∈ H, ¬ B.Adj j h) → cycleGraph 12 ⊑ G := fun j0 hj0 hnoB_JH => by
    let J' : Finset V := J.erase j0
    have hJ'c : J'.card = 6 := by rw [card_erase_of_mem hj0, hJc]
    have hJ'H : Disjoint J' H := Disjoint.mono_left (erase_subset _ _) hJH
    by_contra hnoG
    have hno6 : ¬ HasBipCycle (fun (j : J') (h : H) => G.Adj j.1 h.1) 6 := fun hc =>
      hnoG (bip_cycle_to_cycleGraph (by decide) hJ'H hc)
    have hcardJ' : Fintype.card J' = 6 := by rw [Fintype.card_coe, hJ'c]
    have hcardH : Fintype.card H = 6 := by rw [Fintype.card_coe, hH6]
    obtain ⟨K, hsub, hnoK, hcl⟩ := exists_maximal_bip_no_cycle (by decide) hcardJ' hcardH
      (fun (j : J') (h : H) => G.Adj j.1 h.1) hno6
    exact hnoK (bip_ham_complete (by decide) hcardJ' hcardH fun j h => by
      by_contra hnot
      have hmj1 : (univ.filter fun h' : H => ¬ K j h').card ≤ 1 :=
        (card_le_card_of_injOn Subtype.val
          (fun h' hh' => mem_filter.mpr ⟨h'.2, by
            rcases hcov j.1 h'.1 (fun e => Finset.disjoint_left.mp hJ'H j.2 (e ▸ h'.2)) with hR | hB | hG
            · exact hR
            · exact (hnoB_JH j.1 (erase_subset _ _ j.2) (mem_erase.mp j.2).1 h'.1 h'.2 hB).elim
            · exact ((mem_filter.mp hh').2 (hsub j h' hG)).elim⟩)
          (fun _ _ _ _ e => Subtype.ext e)).trans (hR_J_to_H j.1 (erase_subset _ _ j.2))
      have hmh1 : (univ.filter fun j' : J' => ¬ K j' h).card ≤ 1 :=
        (card_le_card_of_injOn Subtype.val
          (fun j' hj' => mem_filter.mpr ⟨erase_subset _ _ j'.2, by
            rcases hcov j'.1 h.1 (fun e => Finset.disjoint_left.mp hJ'H j'.2 (e ▸ h.2)) with hR | hB | hG
            · exact hR.symm
            · exact (hnoB_JH j'.1 (erase_subset _ _ j'.2) (mem_erase.mp j'.2).1 h.1 h.2 hB).elim
            · exact ((mem_filter.mp hj').2 (hsub j' h hG)).elim⟩)
          (fun _ _ _ _ e => Subtype.ext e)).trans (hR_out_J h.1 (mem_insert_of_mem h.2))
      have h1 := Finset.card_filter_add_card_filter_not (s := (univ : Finset H)) (p := K j)
      have h2 := Finset.card_filter_add_card_filter_not (s := (univ : Finset J')) (p := fun j' => K j' h)
      rw [card_univ, hcardH] at h1; rw [card_univ, hcardJ'] at h2
      have h3 := hcl j h hnot; omega)
  rcases oh_bip_no_two_disj_is_star hJH_nd with hem | ⟨j0, hj0J, hstarJ⟩ | ⟨h0, hh0H, hstarH⟩
  · obtain ⟨j0, hj0⟩ := card_pos.mp (by omega : 0 < J.card)
    exact hclose_no_H_star j0 hj0 fun j hj _ h hh => hem j hj h hh
  · exact hclose_no_H_star j0 hj0J hstarJ
  · by_cases hB_le1 : crossEdges B J H ≤ 1
    · exact seven_label_closure_one_blue hJc hH6 hJH
        (fun j hj h hh => hcov j h (fun e => Finset.disjoint_left.mp hJH hj (e ▸ hh)))
        (fun h hh => hR_out_J h (mem_insert_of_mem hh)) hB_le1
    · have hh0_deg2 : 2 ≤ (J.filter (B.Adj h0)).card := by
        by_contra hlt2
        have hle1 : crossEdges B J H ≤ 1 := by
          rw [crossEdges_comm, crossEdges_eq_sum_degIn, ← add_sum_erase H _ hh0H]
          have hrem : ∑ h ∈ H.erase h0, degIn B J h = 0 :=
            sum_eq_zero fun h hh => card_eq_zero.mpr (filter_eq_empty_iff.mpr fun j hj hBhj =>
              hstarH h (erase_subset _ _ hh) (mem_erase.mp hh).1 j hj hBhj.symm)
          rw [hrem, add_zero]; change (J.filter (B.Adj h0)).card ≤ 1; omega
        omega
      -- Every `q ∈ Q5` has `<= 2` blue neighbors in `J` (`oh_blue_two_outside_deg2` against `h0` on `(P4, J)`)!
      have hQ5_B2 : ∀ q ∈ Q5, (J.filter (B.Adj q)).card ≤ 2 := fun q hq => by
        by_contra hgt2
        have h2 := (oh_blue_two_outside_deg2 hP4c (by omega) (Disjoint.mono hP4sub hJsub hdisj) hp4_any
          (fun p hp _ => hP4_miss1 p hp) ((hP4_miss1 p4_any hp4_any).trans (by omega)) hJ_degP4 hnoB
          (fun (e : q = h0) => Finset.disjoint_left.mp (Disjoint.mono hQ5sub hHsub hdisj) hq (e ▸ hh0H))
          (Finset.disjoint_left.mp hQ5P4 hq) (Finset.disjoint_left.mp (Disjoint.mono hQ5sub hJsub hdisj) hq)
          (Finset.disjoint_right.mp (Disjoint.mono hP4sub hHsub hdisj) hh0H) (Finset.disjoint_right.mp hJH hh0H)
          (by omega) hh0_deg2).2
        omega
      -- Hence every `q ∈ Q5` with `q ≠ f0` sees `>= 5` of `J` in `R`, and every `q ∈ Q5` sees `>= 4`!
      have hQ5_R_ge4 : ∀ q ∈ Q5, 4 ≤ (J.filter (R.Adj q)).card := fun q hq => by
        have hm3 : (J.filter fun j => ¬ R.Adj q j).card ≤ 3 := by
          have hsub : J.filter (fun j => ¬ R.Adj q j) ⊆ insert z (J.filter (B.Adj q)) := fun j hj => by
            by_cases hB : B.Adj q j
            · exact mem_insert_of_mem (mem_filter.mpr ⟨(mem_filter.mp hj).1, hB⟩)
            · exact (hcross_all q (hQ5sub hq) j (hJsub (mem_filter.mp hj).1) (mem_filter.mp hj).2 hB).2 ▸ mem_insert_self _ _
          exact (card_le_card hsub).trans ((card_insert_le _ _).trans (by have := hQ5_B2 q hq; omega))
        have hpart := Finset.card_filter_add_card_filter_not (s := J) (p := R.Adj q); omega
      have hQ5_R_ge5 : ∀ q ∈ Q5, q ≠ f0 → 5 ≤ (J.filter (R.Adj q)).card := fun q hq hqf0 => by
        have hm2 : (J.filter fun j => ¬ R.Adj q j).card ≤ 2 :=
          (card_le_card fun j hj => mem_filter.mpr ⟨(mem_filter.mp hj).1, by
            by_contra hnB; exact hqf0 (hcross_all q (hQ5sub hq) j (hJsub (mem_filter.mp hj).1) (mem_filter.mp hj).2 hnB).1⟩).trans (hQ5_B2 q hq)
        have hpart := Finset.card_filter_add_card_filter_not (s := J) (p := R.Adj q); omega
      -- And every `q ∈ (Q5.erase r1).erase r2` sees `>= 6` of `J` in `R`, every `j ∈ J` sees `>= 2` of `Q5` in `R`!
      have hQ3_R6 : ∀ q ∈ Q5, q ≠ r1 → q ≠ r2 → 6 ≤ (J.filter (R.Adj q)).card := fun q hq h1 h2 => by
        have hm1 : (J.filter fun j => ¬ R.Adj q j).card ≤ 1 :=
          (card_le_card_of_injOn (fun j => (q, j))
            (fun j hj => mem_filter.mpr ⟨mem_product.mpr ⟨mem_erase.mpr ⟨h2, mem_erase.mpr ⟨h1, hq⟩⟩, (mem_filter.mp hj).1⟩, (mem_filter.mp hj).2⟩)
            (fun _ _ _ _ h => (Prod.mk.inj h).2)).trans hQ3_om1
        have hpart := Finset.card_filter_add_card_filter_not (s := J) (p := R.Adj q); omega
      have hJ_degQ5 : ∀ j ∈ J, 2 ≤ (Q5.filter (R.Adj j)).card := fun j hj => by
        let Q3 := (Q5.erase r1).erase r2
        have hQ3c : Q3.card = 3 := by rw [card_erase_of_mem (mem_erase.mpr ⟨hr12.symm, hr2Q5⟩), card_erase_of_mem hr1Q5, hQ5c]
        have hm1 : (Q3.filter fun q => ¬ R.Adj j q).card ≤ 1 :=
          (card_le_card_of_injOn (s := Q3.filter fun q => ¬ R.Adj j q) (fun q => (q, j))
            (fun q hq => mem_filter.mpr ⟨mem_product.mpr ⟨(mem_filter.mp hq).1, hj⟩, fun h => (mem_filter.mp hq).2 h.symm⟩)
            (fun _ _ _ _ h => (Prod.mk.inj h).1)).trans hQ3_om1
        have hpart := Finset.card_filter_add_card_filter_not (s := Q3) (p := R.Adj j)
        exact (by omega : 2 ≤ (Q3.filter (R.Adj j)).card).trans (card_le_card (filter_subset_filter _ ((erase_subset _ _).trans (erase_subset _ _))))
      -- Order `{r1, r2}` so the `≠ f0` one is first -> `oh_red_internal_le_1_of_3_reg_deg5_deg4` gives `edgeCountIn R J <= 1`!
      have hR_int_J : edgeCountIn R J ≤ 1 := by
        by_cases e1 : r1 = f0
        · exact oh_red_internal_le_1_of_3_reg_deg5_deg4 hQ5c hJc (Disjoint.mono hQ5sub hJsub hdisj) hJ_degQ5 hnoR
            hr2Q5 hr1Q5 hr12.symm (fun q hq h2 h1 => hQ3_R6 q hq h1 h2)
            (hQ5_R_ge5 r2 hr2Q5 (fun e2 => hr12 (e1.trans e2.symm))) (hQ5_R_ge4 r1 hr1Q5)
        · exact oh_red_internal_le_1_of_3_reg_deg5_deg4 hQ5c hJc (Disjoint.mono hQ5sub hJsub hdisj) hJ_degQ5 hnoR
            hr1Q5 hr2Q5 hr12 hQ3_R6 (hQ5_R_ge5 r1 hr1Q5 e1) (hQ5_R_ge4 r2 hr2Q5)
      exact oh_seven_label_closure_star_in_B hRB hRG hBG hP4c hJc hH6
        (Disjoint.mono hP4sub hJsub hdisj) (Disjoint.mono hP4sub hHsub hdisj) hJH hld_P4 hld_J hld_H hp4_any
        (fun p hp _ => hP4_miss1 p hp) ((hP4_miss1 p4_any hp4_any).trans (by omega)) hJ_degP4
        (fun x _ y _ hxy => hcov x y hxy)
        (fun j hj v hv => hcov j v (fun e => by
          rcases mem_insert.mp hv with rfl | hvH
          · exact hld_J (e ▸ hj)
          · exact Finset.disjoint_left.mp hJH hj (e ▸ hvH)))
        hR_int_J hR_out_J hh0H hh0_deg2 (fun h hh hne j hj hB => hstarH h hh hne j hj hB.symm) hnoB

/-- **§6.5 Zero-Contact Split Closure:**
    Closes `ZeroContactSplit R B Rows Y f0 z` when `¬ C_12 ⊑ R` and `¬ C_12 ⊑ B`, producing `cycleGraph 12 ⊑ G`! -/
private lemma oh_case_zero_contact_split {R B G : SimpleGraph V}
    (hcov : ∀ u v : V, u ≠ v → R.Adj u v ∨ B.Adj u v ∨ G.Adj u v)
    {Rows Y : Finset V} {f0 z : V}
    (hdisj : Disjoint Rows Y) (hzY : z ∈ Y)
    (hcross_all : ∀ r ∈ Rows, ∀ y ∈ Y, ¬ R.Adj r y → ¬ B.Adj r y → r = f0 ∧ y = z)
    (zc : ZeroContactSplit R B Rows Y f0 z)
    (hnoR : ¬ (cycleGraph 12 ⊑ R)) (hnoB : ¬ (cycleGraph 12 ⊑ B)) :
    cycleGraph 12 ⊑ G := by
  have hP1s : zc.P1 ⊆ Rows := fun p hp => zc.hRows_eq ▸ mem_insert_of_mem (mem_union_left _ hp)
  have hP2s : zc.P2 ⊆ Rows := fun q hq => zc.hRows_eq ▸ mem_insert_of_mem (mem_union_right _ hq)
  have hw0R : zc.w0 ∈ Rows := (Finset.ext_iff.mp zc.hRows_eq zc.w0).mp (mem_insert_self _ _)
  have hE1s : zc.E1 ⊆ Y := fun x hx => erase_subset _ _ (zc.hY13_eq ▸ mem_insert_of_mem (mem_union_left _ hx))
  have hE2s : zc.E2 ⊆ Y := fun x hx => erase_subset _ _ (zc.hY13_eq ▸ mem_insert_of_mem (mem_union_right _ hx))
  have he0Y : zc.e0 ∈ Y := erase_subset _ _ (zc.hY13_eq ▸ mem_insert_self _ _)
  have hzE1 : z ∉ zc.E1 := fun hm => (mem_erase.mp (zc.hY13_eq ▸ mem_insert_of_mem (mem_union_left _ hm))).1 rfl
  have hzE2 : z ∉ zc.E2 := fun hm => (mem_erase.mp (zc.hY13_eq ▸ mem_insert_of_mem (mem_union_right _ hm))).1 rfl
  have hze0 : z ≠ zc.e0 := fun e => (mem_erase.mp (zc.hY13_eq ▸ mem_insert_self _ _)).1 e.symm
  -- Step 1: `z` cannot meet BOTH `P1` and `P2` in `R` (`split_bridge_cycle`)!
  have hno_both : ∀ p1 ∈ zc.P1, ∀ p2 ∈ zc.P2, ¬ (R.Adj z p1 ∧ R.Adj z p2) := fun p1 hp1 p2 hp2 ⟨h1, h2⟩ => by
    obtain ⟨S1, hS1s, hS1c⟩ := exists_subset_card_eq (by have := zc.hw_E1; omega : 3 ≤ (zc.E1.filter (R.Adj zc.w0)).card)
    obtain ⟨S2, hS2s, hS2c⟩ := exists_subset_card_eq (by have := zc.hw_E2; omega : 2 ≤ (zc.E2.filter (R.Adj zc.w0)).card)
    have hS1E : S1 ⊆ zc.E1 := hS1s.trans (filter_subset _ _)
    have hS2E : S2 ⊆ zc.E2 := hS2s.trans (filter_subset _ _)
    exact hnoR (split_bridge_cycle zc.hP1c zc.hP2c zc.hP12 zc.hw1 zc.hw2 (zc.hE12.mono hS1E hS2E)
      (by omega) (by omega) (by omega)
      (zc.hRows_eq.symm ▸ Disjoint.mono_right (insert_subset hzY (union_subset (hS1E.trans hE1s) (hS2E.trans hE2s))) hdisj)
      (fun hm => hzE1 (hS1E hm)) (fun hm => hzE2 (hS2E hm))
      (fun s hs r hr => (mem_insert.mp hr).elim (fun e => e ▸ (mem_filter.mp (hS1s hs)).2.symm) (fun hp => zc.hE1_R s (hS1E hs) r hp))
      (fun s hs r hr => (mem_insert.mp hr).elim (fun e => e ▸ (mem_filter.mp (hS2s hs)).2.symm) (fun hp => zc.hE2_R s (hS2E hs) r hp))
      hp1 hp2 h1 h2)
  -- Helper for Step 3: `z` meets `W1` in `R` (so `z` does NOT meet `W2` in `R`)!
  have hwing : ∀ (W1 W2 F1 F2 : Finset V),
      W1 ⊆ Rows → W2 ⊆ Rows → W1.card = 4 → W2.card = 4 → Disjoint W1 W2 → zc.w0 ∉ W1 → zc.w0 ∉ W2 →
      F1 ⊆ Y → F2 ⊆ Y → F1.card = 6 → F2.card = 6 → Disjoint F1 F2 →
      z ∉ F1 → z ∉ F2 → zc.e0 ∉ F1 → zc.e0 ∉ F2 →
      (∀ x ∈ F1, ∀ p ∈ W1, R.Adj x p) → (∀ x ∈ F1, ∀ q ∈ W2, B.Adj x q) →
      (∀ x ∈ F2, ∀ q ∈ W2, R.Adj x q) → (∀ x ∈ F2, ∀ p ∈ W1, B.Adj x p) →
      (∀ p ∈ W1, B.Adj zc.e0 p) →
      4 ≤ (F1.filter (R.Adj zc.w0)).card → 4 ≤ (F2.filter (R.Adj zc.w0)).card →
      (∃ p ∈ W1, R.Adj z p) → (∀ q ∈ W2, ¬ R.Adj z q) →
      cycleGraph 12 ⊑ G := by
    intro W1 W2 F1 F2 hW1s hW2s hW1c hW2c hW12 hww1 hww2 hF1s hF2s hF1c hF2c hF12
      hzF1 hzF2 heF1 heF2 hF1R hF1B hF2R hF2B heB1 hwF1 hwF2 ⟨pz, hpzW1, hRzpz⟩ hz_noW2
    let J : Finset V := insert z F1
    let Kset : Finset V := insert zc.e0 F2
    have hJc : J.card = 7 := by rw [card_insert_of_notMem hzF1, hF1c]
    have hKc : Kset.card = 7 := by rw [card_insert_of_notMem heF2, hF2c]
    have hJsub : J ⊆ Y := insert_subset hzY hF1s
    have hKsub : Kset ⊆ Y := insert_subset he0Y hF2s
    have hJK : Disjoint J Kset :=
      disjoint_insert_left.mpr ⟨fun hm => (mem_insert.mp hm).elim hze0 hzF2,
        disjoint_insert_right.mpr ⟨heF1, hF12⟩⟩
    -- Red 10-path on `J` via `insert zc.w0 W1` -> every `k ∈ Kset` has `(J.filter (R.Adj k)).card <= 1`!
    let P1' : Finset V := insert zc.w0 W1
    have hP1'c : P1'.card = 5 := by rw [card_insert_of_notMem hww1, hW1c]
    have hR_out_J : ∀ k ∈ Kset, (J.filter (R.Adj k)).card ≤ 1 := fun k hk => by
      by_contra hgt1
      obtain ⟨j1, hj1F, j2, hj2F, hj12⟩ := one_lt_card.mp (by omega : 1 < (J.filter (R.Adj k)).card)
      have hj1J := (mem_filter.mp hj1F).1; have hj2J := (mem_filter.mp hj2F).1
      -- Pick distinct `r1 ≠ r2 ∈ W1` with `R.Adj r1 j1` and `R.Adj r2 j2`!
      have hex_reps : ∃ r1 ∈ W1, ∃ r2 ∈ W1, r1 ≠ r2 ∧ R.Adj r1 j1 ∧ R.Adj r2 j2 := by
        obtain ⟨r_alt, hr_altE⟩ := card_pos.mp (by rw [card_erase_of_mem hpzW1, hW1c]; omega : 0 < (W1.erase pz).card)
        have hr_altW := erase_subset _ _ hr_altE; have hr_alt_ne : r_alt ≠ pz := (mem_erase.mp hr_altE).1
        rcases mem_insert.mp hj1J with rfl | hj1F1
        · have hj2F1 := (mem_insert.mp hj2J).resolve_left hj12.symm
          exact ⟨pz, hpzW1, r_alt, hr_altW, hr_alt_ne.symm, hRzpz.symm, (hF1R j2 hj2F1 r_alt hr_altW).symm⟩
        · rcases mem_insert.mp hj2J with rfl | hj2F1
          · exact ⟨r_alt, hr_altW, pz, hpzW1, hr_alt_ne, (hF1R j1 hj1F1 r_alt hr_altW).symm, hRzpz.symm⟩
          · exact ⟨pz, hpzW1, r_alt, hr_altW, hr_alt_ne.symm, (hF1R j1 hj1F1 pz hpzW1).symm, (hF1R j2 hj2F1 r_alt hr_altW).symm⟩
      obtain ⟨r1, hr1W, r2, hr2W, hr12, hRr1, hRr2⟩ := hex_reps
      have hten := oh_ten_path_of_four_full_one_deg3 hP1'c (by omega : 6 ≤ F1.card) (mem_insert_self _ _)
        (fun p hp hne x hx => (hF1R x hx p ((mem_insert.mp hp).resolve_left hne)).symm)
        (by omega) hj12 (mem_insert_of_mem hr1W) (mem_insert_of_mem hr2W) hr12 hRr1 hRr2
      have hins_sub : insert j1 (insert j2 F1) ⊆ J := insert_subset hj1J (insert_subset hj2J (subset_insert _ _))
      exact hnoR (bipPath5_with_apex_c12 (mem_insert_self _ _) (mem_insert_of_mem (mem_insert_self _ _))
        (Disjoint.mono (insert_subset hw0R hW1s) (hins_sub.trans hJsub) hdisj)
        (Finset.disjoint_right.mp (Disjoint.mono_left (insert_subset hw0R hW1s) hdisj) (hKsub hk))
        (fun hm => Finset.disjoint_right.mp hJK hk (hins_sub hm))
        hten (mem_filter.mp hj1F).2 (mem_filter.mp hj2F).2)
    -- Red 10-path on `F2` via `insert zc.w0 W2` -> every `j ∈ J` has `(F2.filter (R.Adj j)).card <= 1`!
    let P2' : Finset V := insert zc.w0 W2
    have hP2'c : P2'.card = 5 := by rw [card_insert_of_notMem hww2, hW2c]
    have hR_J_to_F2 : ∀ j ∈ J, (F2.filter (R.Adj j)).card ≤ 1 := fun j hj => by
      by_contra hgt1
      obtain ⟨x1, hx1F, x2, hx2F, hx12⟩ := one_lt_card.mp (by omega : 1 < (F2.filter (R.Adj j)).card)
      obtain ⟨q1, hq1W, q2, hq2W, hq12⟩ := one_lt_card.mp (by omega : 1 < W2.card)
      have hten := oh_ten_path_of_four_full_one_deg3 hP2'c (by omega : 6 ≤ F2.card) (mem_insert_self _ _)
        (fun p hp hne x hx => (hF2R x hx p ((mem_insert.mp hp).resolve_left hne)).symm)
        (by omega) hx12 (mem_insert_of_mem hq1W) (mem_insert_of_mem hq2W) hq12
        (hF2R x1 (mem_filter.mp hx1F).1 q1 hq1W).symm (hF2R x2 (mem_filter.mp hx2F).1 q2 hq2W).symm
      have hins_sub : insert x1 (insert x2 F2) ⊆ F2 := insert_subset (mem_filter.mp hx1F).1 (insert_subset (mem_filter.mp hx2F).1 Subset.rfl)
      exact hnoR (bipPath5_with_apex_c12 (mem_insert_self _ _) (mem_insert_of_mem (mem_insert_self _ _))
        (Disjoint.mono (insert_subset hw0R hW2s) (hins_sub.trans hF2s) hdisj)
        (Finset.disjoint_right.mp (Disjoint.mono_left (insert_subset hw0R hW2s) hdisj) (hJsub hj))
        (fun hm => Finset.disjoint_left.mp hJK hj (mem_insert_of_mem (hins_sub hm)))
        hten (mem_filter.mp hx1F).2 (mem_filter.mp hx2F).2)
    -- `(W2, J)` is a blue quartet missing `<= 1` edge total, and `W1` is full blue on `Kset` -> blue star `J × Kset`!
    obtain ⟨w2_any, hw2_any⟩ := card_pos.mp (by omega : 0 < W2.card)
    obtain ⟨w1_any, hw1_any⟩ := card_pos.mp (by omega : 0 < W1.card)
    have hW2_miss1 : ∀ q ∈ W2, (J.filter fun j => ¬ B.Adj q j).card ≤ 1 := fun q hq => by
      have hsub : J.filter (fun j => ¬ B.Adj q j) ⊆ {z} := fun j hj => by
        rw [mem_singleton]; rcases mem_insert.mp (mem_filter.mp hj).1 with rfl | hjF1
        · rfl
        · exact ((mem_filter.mp hj).2 (hF1B j hjF1 q hq).symm).elim
      exact (card_le_card hsub).trans (by simp)
    have hJ_degW2 : ∀ j ∈ J, 2 ≤ (W2.filter (B.Adj j)).card := fun j hj => by
      have hm1 : (W2.filter fun q => ¬ B.Adj j q).card ≤ 1 := by
        have hsub : W2.filter (fun q => ¬ B.Adj j q) ⊆ {f0} := fun q hq => by
          rw [mem_singleton]; rcases mem_insert.mp hj with hjeq | hjF1
          · exact (hcross_all q (hW2s (mem_filter.mp hq).1) z hzY (fun h => hz_noW2 q (mem_filter.mp hq).1 h.symm)
              (fun h => (mem_filter.mp hq).2 (hjeq.symm ▸ h.symm))).1
          · exact ((mem_filter.mp hq).2 (hF1B j hjF1 q (mem_filter.mp hq).1)).elim
        exact (card_le_card hsub).trans (by simp)
      have hpart := Finset.card_filter_add_card_filter_not (s := W2) (p := B.Adj j); omega
    have hJK_nd : ∀ j1 ∈ J, ∀ j2 ∈ J, j1 ≠ j2 → ∀ k1 ∈ Kset, ∀ k2 ∈ Kset, k1 ≠ k2 → ¬ (B.Adj j1 k1 ∧ B.Adj j2 k2) :=
      fun j1 hj1 j2 hj2 hj12 k1 hk1 k2 hk2 hk12 ⟨hB1, hB2⟩ =>
        oh_blue_cross_no_two_disjoint hW2c (by omega) (Disjoint.mono hW2s hJsub hdisj) hJK
          (Disjoint.mono hW2s hKsub hdisj) hw2_any (fun q hq _ => hW2_miss1 q hq)
          ((hW2_miss1 w2_any hw2_any).trans (by omega)) hJ_degW2
          (fun k1 hk1 k2 hk2 _ => ⟨w1_any, Finset.disjoint_left.mp hW12 hw1_any,
            Finset.disjoint_left.mp (Disjoint.mono hW1s hJsub hdisj) hw1_any,
            Finset.disjoint_left.mp (Disjoint.mono hW1s hKsub hdisj) hw1_any,
            ((mem_insert.mp hk1).elim (fun e => e ▸ heB1 w1_any hw1_any) (fun h => hF2B k1 h w1_any hw1_any)).symm,
            ((mem_insert.mp hk2).elim (fun e => e ▸ heB1 w1_any hw1_any) (fun h => hF2B k2 h w1_any hw1_any)).symm⟩)
          hnoB hj1 hj2 hj12 hk1 hk2 hk12 hB1 hB2
    rcases oh_bip_no_two_disj_is_star hJK_nd with hem | ⟨j0, hj0J, hstarJ⟩ | ⟨k0, hk0K, hstarK⟩
    · exact seven_by_seven_deg1_green_c12 hJc hKc hJK
        (fun j hj k hk => hcov j k (fun e => Finset.disjoint_left.mp hJK hj (e ▸ hk))) hR_out_J
        (fun j hj => by rw [card_eq_zero.mpr (filter_eq_empty_iff.mpr fun k hk => hem j hj k hk)]; omega)
    · -- Star centred at `j0 ∈ J`: delete `j0` and `e0` -> `6 × 6` green closure on `J.erase j0 × F2` (`5 + 5 = 10 >= 7`)!
      let J' : Finset V := J.erase j0
      have hJ'c : J'.card = 6 := by rw [card_erase_of_mem hj0J, hJc]
      have hJ'F2 : Disjoint J' F2 := Disjoint.mono (erase_subset _ _) (subset_insert _ _) hJK
      by_contra hnoG
      have hno6 : ¬ HasBipCycle (fun (j : J') (x : F2) => G.Adj j.1 x.1) 6 := fun hc =>
        hnoG (bip_cycle_to_cycleGraph (by decide) hJ'F2 hc)
      have hcardJ' : Fintype.card J' = 6 := by rw [Fintype.card_coe, hJ'c]
      have hcardF2 : Fintype.card F2 = 6 := by rw [Fintype.card_coe, hF2c]
      obtain ⟨K, hsub, hnoK, hcl⟩ := exists_maximal_bip_no_cycle (by decide) hcardJ' hcardF2
        (fun (j : J') (x : F2) => G.Adj j.1 x.1) hno6
      exact hnoK (bip_ham_complete (by decide) hcardJ' hcardF2 fun j x => by
        by_contra hnot
        have hmj1 : (univ.filter fun x' : F2 => ¬ K j x').card ≤ 1 :=
          (card_le_card_of_injOn Subtype.val
            (fun x' hx' => mem_filter.mpr ⟨x'.2, by
              rcases hcov j.1 x'.1 (fun e => Finset.disjoint_left.mp hJ'F2 j.2 (e ▸ x'.2)) with hR | hB | hG
              · exact hR
              · exact (hstarJ j.1 (erase_subset _ _ j.2) (mem_erase.mp j.2).1 x'.1 (mem_insert_of_mem x'.2) hB).elim
              · exact ((mem_filter.mp hx').2 (hsub j x' hG)).elim⟩)
            (fun _ _ _ _ e => Subtype.ext e)).trans (hR_J_to_F2 j.1 (erase_subset _ _ j.2))
        have hmx1 : (univ.filter fun j' : J' => ¬ K j' x).card ≤ 1 :=
          (card_le_card_of_injOn Subtype.val
            (fun j' hj' => mem_filter.mpr ⟨erase_subset _ _ j'.2, by
              rcases hcov j'.1 x.1 (fun e => Finset.disjoint_left.mp hJ'F2 j'.2 (e ▸ x.2)) with hR | hB | hG
              · exact hR.symm
              · exact (hstarJ j'.1 (erase_subset _ _ j'.2) (mem_erase.mp j'.2).1 x.1 (mem_insert_of_mem x.2) hB).elim
              · exact ((mem_filter.mp hj').2 (hsub j' x hG)).elim⟩)
            (fun _ _ _ _ e => Subtype.ext e)).trans (hR_out_J x.1 (mem_insert_of_mem x.2))
        have h1 := Finset.card_filter_add_card_filter_not (s := (univ : Finset F2)) (p := K j)
        have h2 := Finset.card_filter_add_card_filter_not (s := (univ : Finset J')) (p := fun j' => K j' x)
        rw [card_univ, hcardF2] at h1; rw [card_univ, hcardJ'] at h2
        have h3 := hcl j x hnot; omega)
    · -- Star centred at `k0 ∈ Kset`: every `j ∈ J` has `<= 1` blue link to `Kset` -> `seven_by_seven_deg1_green_c12`!
      exact seven_by_seven_deg1_green_c12 hJc hKc hJK
        (fun j hj k hk => hcov j k (fun e => Finset.disjoint_left.mp hJK hj (e ▸ hk))) hR_out_J
        (fun j hj => (card_le_card fun k hk => by
          rw [mem_singleton]; by_contra hne; exact hstarK k (mem_filter.mp hk).1 hne j hj (mem_filter.mp hk).2).trans (by simp))
  -- Dispatch on whether `z` meets `P1` or `P2` in `R`!
  by_cases hz1 : ∃ p ∈ zc.P1, R.Adj z p
  · obtain ⟨p1, hp1, h1⟩ := hz1
    exact hwing zc.P1 zc.P2 zc.E1 zc.E2 hP1s hP2s zc.hP1c zc.hP2c zc.hP12 zc.hw1 zc.hw2
      hE1s hE2s zc.hE1c zc.hE2c zc.hE12 hzE1 hzE2 zc.he1 zc.he2 zc.hE1_R zc.hE1_B zc.hE2_R zc.hE2_B
      zc.he_B1 zc.hw_E1 zc.hw_E2 ⟨p1, hp1, h1⟩ fun q hq h2 => hno_both p1 hp1 q hq ⟨h1, h2⟩
  · by_cases hz2 : ∃ q ∈ zc.P2, R.Adj z q
    · obtain ⟨q2, hq2, h2⟩ := hz2
      exact hwing zc.P2 zc.P1 zc.E2 zc.E1 hP2s hP1s zc.hP2c zc.hP1c zc.hP12.symm zc.hw2 zc.hw1
        hE2s hE1s zc.hE2c zc.hE1c zc.hE12.symm hzE2 hzE1 zc.he2 zc.he1 zc.hE2_R zc.hE2_B zc.hE1_R zc.hE1_B
        zc.he_B2 zc.hw_E2 zc.hw_E1 ⟨q2, hq2, h2⟩ fun p hp h1 => hno_both p hp q2 hq2 ⟨h1, h2⟩
    · -- `z` meets NEITHER `P1` nor `P2` in `R`: two internally disjoint blue 6-paths between `z` and `e0` -> blue `C_12`!
      push Not at hz1 hz2
      exfalso
      have hz_B_P1 : 3 ≤ (zc.P1.filter (B.Adj z)).card := by
        have hm1 : (zc.P1.filter fun p => ¬ B.Adj z p).card ≤ 1 := by
          have hsub : zc.P1.filter (fun p => ¬ B.Adj z p) ⊆ {f0} := fun p hp => by
            rw [mem_singleton]; exact (hcross_all p (hP1s (mem_filter.mp hp).1) z hzY
              (fun h => hz1 p (mem_filter.mp hp).1 h.symm) (fun h => (mem_filter.mp hp).2 h.symm)).1
          exact (card_le_card hsub).trans (by simp)
        have hpart := Finset.card_filter_add_card_filter_not (s := zc.P1) (p := B.Adj z); have := zc.hP1c; omega
      have hz_B_P2 : 3 ≤ (zc.P2.filter (B.Adj z)).card := by
        have hm1 : (zc.P2.filter fun q => ¬ B.Adj z q).card ≤ 1 := by
          have hsub : zc.P2.filter (fun q => ¬ B.Adj z q) ⊆ {f0} := fun q hq => by
            rw [mem_singleton]; exact (hcross_all q (hP2s (mem_filter.mp hq).1) z hzY
              (fun h => hz2 q (mem_filter.mp hq).1 h.symm) (fun h => (mem_filter.mp hq).2 h.symm)).1
          exact (card_le_card hsub).trans (by simp)
        have hpart := Finset.card_filter_add_card_filter_not (s := zc.P2) (p := B.Adj z); have := zc.hP2c; omega
      obtain ⟨p1, hp1F⟩ := card_pos.mp (by omega : 0 < (zc.P1.filter (B.Adj z)).card)
      have hp1 : p1 ∈ zc.P1 := (mem_filter.mp hp1F).1; have hBzp1 : B.Adj z p1 := (mem_filter.mp hp1F).2
      obtain ⟨p2, hp2E, p3, hp3E, hp23⟩ := one_lt_card.mp (by rw [card_erase_of_mem hp1, zc.hP1c]; omega : 1 < (zc.P1.erase p1).card)
      have hp2 : p2 ∈ zc.P1 := erase_subset _ _ hp2E; have hp21 : p2 ≠ p1 := (mem_erase.mp hp2E).1
      have hp3 : p3 ∈ zc.P1 := erase_subset _ _ hp3E; have hp31 : p3 ≠ p1 := (mem_erase.mp hp3E).1
      obtain ⟨q1, hq1F⟩ := card_pos.mp (by omega : 0 < (zc.P2.filter (B.Adj z)).card)
      have hq1 : q1 ∈ zc.P2 := (mem_filter.mp hq1F).1; have hBzq1 : B.Adj z q1 := (mem_filter.mp hq1F).2
      obtain ⟨q2, hq2E, q3, hq3E, hq23⟩ := one_lt_card.mp (by rw [card_erase_of_mem hq1, zc.hP2c]; omega : 1 < (zc.P2.erase q1).card)
      have hq2 : q2 ∈ zc.P2 := erase_subset _ _ hq2E; have hq21 : q2 ≠ q1 := (mem_erase.mp hq2E).1
      have hq3 : q3 ∈ zc.P2 := erase_subset _ _ hq3E; have hq31 : q3 ≠ q1 := (mem_erase.mp hq3E).1
      obtain ⟨e2a, he2a, e2b, he2b, he2ab⟩ := one_lt_card.mp (by have := zc.hE2c; omega : 1 < zc.E2.card)
      obtain ⟨e1a, he1a, e1b, he1b, he1ab⟩ := one_lt_card.mp (by have := zc.hE1c; omega : 1 < zc.E1.card)
      -- Assemble blue 12-cycle `[z, p1, e2a, p2, e2b, p3, zc.e0, q3, e1b, q2, e1a, q1]`!
      let cyc : List V := [z, p1, e2a, p2, e2b, p3, zc.e0, q3, e1b, q2, e1a, q1]
      have hRY : ∀ a b, a ∈ Rows → b ∈ Y → a ≠ b := fun a b ha hb e => Finset.disjoint_left.mp hdisj ha (e ▸ hb)
      have hP12' : ∀ a b, a ∈ zc.P1 → b ∈ zc.P2 → a ≠ b := fun a b ha hb e => Finset.disjoint_left.mp zc.hP12 ha (e ▸ hb)
      have hE12' : ∀ a b, a ∈ zc.E1 → b ∈ zc.E2 → a ≠ b := fun a b ha hb e => Finset.disjoint_left.mp zc.hE12 ha (e ▸ hb)
      have hnd : cyc.Nodup := by
        simp only [cyc, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
        refine ⟨⟨(hRY p1 z (hP1s hp1) hzY).symm, fun e => hzE2 (e ▸ he2a), (hRY p2 z (hP1s hp2) hzY).symm,
          fun e => hzE2 (e ▸ he2b), (hRY p3 z (hP1s hp3) hzY).symm, hze0, (hRY q3 z (hP2s hq3) hzY).symm,
          fun e => hzE1 (e ▸ he1b), (hRY q2 z (hP2s hq2) hzY).symm, fun e => hzE1 (e ▸ he1a), (hRY q1 z (hP2s hq1) hzY).symm⟩,
          ⟨hRY p1 e2a (hP1s hp1) (hE2s he2a), hp21.symm, hRY p1 e2b (hP1s hp1) (hE2s he2b), hp31.symm,
          hRY p1 zc.e0 (hP1s hp1) he0Y, hP12' p1 q3 hp1 hq3, hRY p1 e1b (hP1s hp1) (hE1s he1b),
          hP12' p1 q2 hp1 hq2, hRY p1 e1a (hP1s hp1) (hE1s he1a), hP12' p1 q1 hp1 hq1⟩,
          ⟨(hRY p2 e2a (hP1s hp2) (hE2s he2a)).symm, he2ab, (hRY p3 e2a (hP1s hp3) (hE2s he2a)).symm,
          fun e => zc.he2 (e ▸ he2a), (hRY q3 e2a (hP2s hq3) (hE2s he2a)).symm, (hE12' e1b e2a he1b he2a).symm,
          (hRY q2 e2a (hP2s hq2) (hE2s he2a)).symm, (hE12' e1a e2a he1a he2a).symm, (hRY q1 e2a (hP2s hq1) (hE2s he2a)).symm⟩,
          ⟨hRY p2 e2b (hP1s hp2) (hE2s he2b), hp23, hRY p2 zc.e0 (hP1s hp2) he0Y, hP12' p2 q3 hp2 hq3,
          hRY p2 e1b (hP1s hp2) (hE1s he1b), hP12' p2 q2 hp2 hq2, hRY p2 e1a (hP1s hp2) (hE1s he1a), hP12' p2 q1 hp2 hq1⟩,
          ⟨(hRY p3 e2b (hP1s hp3) (hE2s he2b)).symm, fun e => zc.he2 (e ▸ he2b), (hRY q3 e2b (hP2s hq3) (hE2s he2b)).symm,
          (hE12' e1b e2b he1b he2b).symm, (hRY q2 e2b (hP2s hq2) (hE2s he2b)).symm, (hE12' e1a e2b he1a he2b).symm,
          (hRY q1 e2b (hP2s hq1) (hE2s he2b)).symm⟩,
          ⟨hRY p3 zc.e0 (hP1s hp3) he0Y, hP12' p3 q3 hp3 hq3, hRY p3 e1b (hP1s hp3) (hE1s he1b),
          hP12' p3 q2 hp3 hq2, hRY p3 e1a (hP1s hp3) (hE1s he1a), hP12' p3 q1 hp3 hq1⟩,
          ⟨(hRY q3 zc.e0 (hP2s hq3) he0Y).symm, fun e => zc.he1 (e ▸ he1b), (hRY q2 zc.e0 (hP2s hq2) he0Y).symm,
          fun e => zc.he1 (e ▸ he1a), (hRY q1 zc.e0 (hP2s hq1) he0Y).symm⟩,
          ⟨hRY q3 e1b (hP2s hq3) (hE1s he1b), hq23.symm, hRY q3 e1a (hP2s hq3) (hE1s he1a), hq31⟩,
          ⟨(hRY q2 e1b (hP2s hq2) (hE1s he1b)).symm, he1ab.symm, (hRY q1 e1b (hP2s hq1) (hE1s he1b)).symm⟩,
          ⟨hRY q2 e1a (hP2s hq2) (hE1s he1a), hq21⟩,
          (hRY q1 e1a (hP2s hq1) (hE1s he1a)).symm⟩
      have hlen : cyc.length = 12 := rfl
      apply hnoB
      refine (cycle_copy_iff_mod (L := 12) (by decide) B).mpr ⟨fun i => cyc.get ⟨i.val, by omega⟩, ?_, ?_⟩
      · intro i j hEq; exact Fin.ext (congrArg Fin.val ((List.nodup_iff_injective_get.mp hnd) hEq))
      · intro i; fin_cases i
        · exact hBzp1
        · exact (zc.hE2_B e2a he2a p1 hp1).symm
        · exact zc.hE2_B e2a he2a p2 hp2
        · exact (zc.hE2_B e2b he2b p2 hp2).symm
        · exact zc.hE2_B e2b he2b p3 hp3
        · exact (zc.he_B1 p3 hp3).symm
        · exact zc.he_B2 q3 hq3
        · exact (zc.hE1_B e1b he1b q3 hq3).symm
        · exact zc.hE1_B e1b he1b q2 hq2
        · exact (zc.hE1_B e1a he1a q2 hq2).symm
        · exact zc.hE1_B e1a he1a q1 hq1
        · exact hBzq1.symm

end SmallExceptions

/-! ## Section 6: Master Dispatch and Main Theorem `host_NineRowOneHole` -/

section MasterDispatch

variable {V : Type*} [DecidableEq V]

/-- Dispatch any `OneHoleAnchor R B Rows Y f0 z` to `cycleGraph 12 ⊑ G` assuming `¬ C_12 ⊑ R, ¬ C_12 ⊑ B`. -/
private lemma host_NineRowOneHole_of_anchor {R B G : SimpleGraph V}
    (hRB : Disjoint R B) (hRG : Disjoint R G) (hBG : Disjoint B G)
    (hcov : ∀ u v : V, u ≠ v → R.Adj u v ∨ B.Adj u v ∨ G.Adj u v)
    {Rows Y : Finset V} (hRows : Rows.card = 9) (hY : Y.card = 14) (hdisj : Disjoint Rows Y)
    {f0 z : V} (hzY : z ∈ Y)
    (hcross_all : ∀ r ∈ Rows, ∀ y ∈ Y, ¬ R.Adj r y → ¬ B.Adj r y → r = f0 ∧ y = z)
    (hG : edgeCountIn G Y ≤ 56)
    (anc : OneHoleAnchor R B Rows Y f0 z)
    (hnoR : ¬ (cycleGraph 12 ⊑ R)) (hnoB : ¬ (cycleGraph 12 ⊑ B)) :
    cycleGraph 12 ⊑ G := by
  let P := anc.P; let Q := anc.Q; let A := anc.A
  have hP : P.card = 5 := anc.hPc; have hQ : Q.card = 4 := anc.hQc; have hAc : A.card = 7 := anc.hAc
  have hAdeg1 : ∀ a ∈ A, 1 ≤ (P.filter (R.Adj a)).card := anc.hAdeg1
  have hlow_unique : ∀ a ∈ A, (P.filter (R.Adj a)).card = 1 ∨ (Q.filter (B.Adj a)).card ≤ 1 →
      (∃ p5 ∈ P, (∀ p ∈ P, p ≠ p5 → ∀ x ∈ A.erase a, R.Adj p x) ∧
        3 ≤ ((A.erase a).filter (R.Adj p5)).card) ∧
      (∀ x ∈ A.erase a, 4 ≤ (P.filter (R.Adj x)).card ∧ 3 ≤ (Q.filter (B.Adj x)).card) := anc.hlow_unique
  have hAsubY : A ⊆ Y := anc.hAsub.trans (erase_subset _ _)
  have hcross13 : ∀ r ∈ Rows, ∀ y ∈ Y.erase z, R.Adj r y ∨ B.Adj r y := fun r hr y hy => by
    by_cases hR : R.Adj r y; · exact Or.inl hR
    right; by_contra hnB; exact (mem_erase.mp hy).1 (hcross_all r hr y (erase_subset _ _ hy) hR hnB).2
  let R2 : Finset V := Y.filter fun y => 2 ≤ (P.filter (R.Adj y)).card
  let H_full : Finset V := Y.filter fun y => 2 ≤ (P.filter (R.Adj y)).card ∧ 2 ≤ (Q.filter (B.Adj y)).card
  let H_int : Finset V := (Y.erase z).filter fun y => 2 ≤ (P.filter (R.Adj y)).card ∧ 2 ≤ (Q.filter (B.Adj y)).card
  have hH_sub_R2 : H_full ⊆ R2 := fun y hy => mem_filter.mpr ⟨(mem_filter.mp hy).1, (mem_filter.mp hy).2.1⟩
  have hHint_sub_Hfull : H_int ⊆ H_full := fun y hy => mem_filter.mpr ⟨erase_subset _ _ (mem_filter.mp hy).1, (mem_filter.mp hy).2⟩
  -- 1. Every `x ∉ P ∪ insert u (insert v A)` with red edges to `u ≠ v ∈ R2` closes red `C_12`!
  --    In particular: every `q ∈ Q` sees `<= 1` of `R2` in `R`!
  have hQ_R_le1 : ∀ q ∈ Q, (R2.filter (R.Adj q)).card ≤ 1 := fun q hq => by
    by_contra hgt1
    obtain ⟨u, huF, v, hvF, huv⟩ := one_lt_card.mp (by omega : 1 < (R2.filter (R.Adj q)).card)
    have huR2 := (mem_filter.mp huF).1; have hvR2 := (mem_filter.mp hvF).1
    obtain ⟨p1, hp1F⟩ := card_pos.mp (by have := (mem_filter.mp huR2).2; omega : 0 < (P.filter (R.Adj u)).card)
    obtain ⟨p2, hp2E⟩ := card_pos.mp (by have := oh_card_erase_ge (P.filter (R.Adj v)) p1; have := (mem_filter.mp hvR2).2; omega :
      0 < ((P.filter (R.Adj v)).erase p1).card)
    have hten := anc.hten (mem_filter.mp huR2).1 (mem_filter.mp hvR2).1 huv
      (mem_filter.mp hp1F).1 (mem_filter.mp (erase_subset _ _ hp2E)).1 (mem_erase.mp hp2E).1.symm
      (mem_filter.mp hp1F).2.symm (mem_filter.mp (erase_subset _ _ hp2E)).2.symm
    exact hnoR (bipPath5_with_apex_c12 (mem_insert_self _ _) (mem_insert_of_mem (mem_insert_self _ _))
      (Disjoint.mono anc.hPsub (insert_subset (mem_filter.mp huR2).1 (insert_subset (mem_filter.mp hvR2).1 hAsubY)) hdisj)
      (Finset.disjoint_right.mp anc.hPQ hq)
      (Finset.disjoint_left.mp (Disjoint.mono anc.hQsub (insert_subset (mem_filter.mp huR2).1 (insert_subset (mem_filter.mp hvR2).1 hAsubY)) hdisj) hq)
      hten (mem_filter.mp huF).2 (mem_filter.mp hvF).2)
  -- Pick designated `q3 ∈ Q` (equal to `f0` if `f0 ∈ Q`, else arbitrary)!
  have hex_q3 : ∃ q3 ∈ Q, ∀ q ∈ Q, q ≠ q3 → q ≠ f0 := by
    by_cases hfQ : f0 ∈ Q
    · exact ⟨f0, hfQ, fun q _ hne => hne⟩
    · obtain ⟨q3, hq3⟩ := card_pos.mp (by omega : 0 < Q.card)
      exact ⟨q3, hq3, fun q hq _ e => hfQ (e ▸ hq)⟩
  obtain ⟨q3, hq3Q, hq3_ne_f0⟩ := hex_q3
  have hQ_miss_ord : ∀ (S : Finset V), S ⊆ R2 → ∀ q ∈ Q, q ≠ q3 → (S.filter fun y => ¬ B.Adj q y).card ≤ 1 := fun S hSR2 q hq hne => by
    have hsub : S.filter (fun y => ¬ B.Adj q y) ⊆ R2.filter (R.Adj q) := fun y hy =>
      mem_filter.mpr ⟨hSR2 (mem_filter.mp hy).1, by
        by_contra hnR; exact hq3_ne_f0 q hq hne (hcross_all q (anc.hQsub hq) y (filter_subset _ _ (hSR2 (mem_filter.mp hy).1)) hnR (mem_filter.mp hy).2).1⟩
    exact (card_le_card hsub).trans (hQ_R_le1 q hq)
  have hQ_miss_q3 : ∀ (S : Finset V), S ⊆ R2 → (S.filter fun y => ¬ B.Adj q3 y).card ≤ 2 := fun S hSR2 => by
    have hsub : S.filter (fun y => ¬ B.Adj q3 y) ⊆ insert z (R2.filter (R.Adj q3)) := fun y hy => by
      by_cases hR : R.Adj q3 y
      · exact mem_insert_of_mem (mem_filter.mpr ⟨hSR2 (mem_filter.mp hy).1, hR⟩)
      · exact (hcross_all q3 (anc.hQsub hq3Q) y (filter_subset _ _ (hSR2 (mem_filter.mp hy).1)) hR (mem_filter.mp hy).2).2 ▸ mem_insert_self _ _
    exact (card_le_card hsub).trans ((card_insert_le _ _).trans (by have := hQ_R_le1 q3 hq3Q; omega))
  -- 2. At most ONE vertex in `R2 \ H_full`!
  have hR2_diff_le1 : (R2 \ H_full).card ≤ 1 := by
    by_contra hgt1
    obtain ⟨u1, hu1D, u2, hu2D, hu12⟩ := one_lt_card.mp (by omega : 1 < (R2 \ H_full).card)
    have hmiss3 : ∀ u ∈ R2 \ H_full, 3 ≤ (Q.filter fun q => ¬ B.Adj q u).card := fun u hu => by
      have huR2 := (mem_sdiff.mp hu).1; have hnot := (mem_sdiff.mp hu).2
      have hb1 : (Q.filter (B.Adj u)).card ≤ 1 := by
        by_contra hge2; exact hnot (mem_filter.mpr ⟨(mem_filter.mp huR2).1, (mem_filter.mp huR2).2, by omega⟩)
      have hsym : (Q.filter fun q => B.Adj q u) = Q.filter (B.Adj u) := by ext q; simp only [mem_filter]; exact ⟨fun ⟨hq, h⟩ => ⟨hq, h.symm⟩, fun ⟨hq, h⟩ => ⟨hq, h.symm⟩⟩
      have hpart := Finset.card_filter_add_card_filter_not (s := Q) (p := fun q => B.Adj q u); rw [hsym] at hpart; omega
    -- At least 6 non-blue pairs in `Q × {u1, u2}`, at most 1 hole -> `>= 5` red pairs across 4 rows -> some `q ∈ Q` sees both!
    let E_R := (Q ×ˢ ({u1, u2} : Finset V)).filter fun e => R.Adj e.1 e.2
    have hER5 : 5 ≤ E_R.card := by
      let E_nB := (Q ×ˢ ({u1, u2} : Finset V)).filter fun e => ¬ B.Adj e.1 e.2
      have hEnB6 : 6 ≤ E_nB.card := by
        have hprod : E_nB.card = ∑ u ∈ ({u1, u2} : Finset V), (Q.filter fun q => ¬ B.Adj q u).card := by
          rw [card_filter, Finset.sum_product_right]; exact sum_congr rfl fun u _ => (card_filter _ _).symm
        rw [hprod, sum_pair hu12]; have := hmiss3 u1 hu1D; have := hmiss3 u2 hu2D; omega
      have hsub : E_nB ⊆ insert (f0, z) E_R := fun e he => by
        by_cases hR : R.Adj e.1 e.2
        · exact mem_insert_of_mem (mem_filter.mpr ⟨(mem_filter.mp he).1, hR⟩)
        · have he2 : e.2 ∈ Y := by
            have hm := (mem_product.mp (mem_filter.mp he).1).2; simp only [mem_insert, mem_singleton] at hm
            rcases hm with h | h <;> [exact h ▸ (mem_filter.mp (mem_sdiff.mp hu1D).1).1; exact h ▸ (mem_filter.mp (mem_sdiff.mp hu2D).1).1]
          have hfz := hcross_all e.1 (anc.hQsub (mem_product.mp (mem_filter.mp he).1).1) e.2 he2 hR (mem_filter.mp he).2
          have hEq : e = (f0, z) := Prod.ext hfz.1 hfz.2
          rw [hEq]; exact mem_insert_self _ _
      have hle := (card_le_card hsub).trans (card_insert_le _ _); omega
    have hprod_R : E_R.card = ∑ q ∈ Q, (({u1, u2} : Finset V).filter (R.Adj q)).card := by
      rw [card_filter, Finset.sum_product]; exact sum_congr rfl fun q _ => (card_filter _ _).symm
    have hle4 : E_R.card ≤ 4 := by
      rw [hprod_R]
      calc ∑ q ∈ Q, (({u1, u2} : Finset V).filter (R.Adj q)).card
          ≤ ∑ q ∈ Q, (R2.filter (R.Adj q)).card := sum_le_sum fun q _ => card_le_card (filter_subset_filter _
            (insert_subset (mem_sdiff.mp hu1D).1 (singleton_subset_iff.mpr (mem_sdiff.mp hu2D).1)))
        _ ≤ ∑ _q ∈ Q, 1 := sum_le_sum fun q hq => hQ_R_le1 q hq
        _ = 4 := by rw [sum_const, smul_eq_mul, mul_one, hQ]
    omega
  -- 3. Outside red bound on any `S ⊆ R2` whenever `x ∈ Y \ S` is either `∉ A` or low (`r = 1 ∨ b <= 1`)!
  have hR_out_R2 : ∀ (S : Finset V), S ⊆ R2 → ∀ x ∈ Y \ S,
      (x ∉ A ∨ (P.filter (R.Adj x)).card = 1 ∨ (Q.filter (B.Adj x)).card ≤ 1) →
      (S.filter (R.Adj x)).card ≤ 1 := fun S hSR2 x hx hok => by
    by_contra hgt1
    obtain ⟨y1, hy1F, y2, hy2F, hy12⟩ := one_lt_card.mp (by omega : 1 < (S.filter (R.Adj x)).card)
    have hy1R := hSR2 (mem_filter.mp hy1F).1; have hy2R := hSR2 (mem_filter.mp hy2F).1
    obtain ⟨p1, hp1F⟩ := card_pos.mp (by have := (mem_filter.mp hy1R).2; omega : 0 < (P.filter (R.Adj y1)).card)
    obtain ⟨p2, hp2E⟩ := card_pos.mp (by have := oh_card_erase_ge (P.filter (R.Adj y2)) p1; have := (mem_filter.mp hy2R).2; omega :
      0 < ((P.filter (R.Adj y2)).erase p1).card)
    have hp1P := (mem_filter.mp hp1F).1; have hRp1 := (mem_filter.mp hp1F).2.symm
    have hp2P := (mem_filter.mp (erase_subset _ _ hp2E)).1; have hRp2 := (mem_filter.mp (erase_subset _ _ hp2E)).2.symm
    have hp12 := (mem_erase.mp hp2E).1.symm
    have hx_ne1 : x ≠ y1 := fun e => (mem_sdiff.mp hx).2 (e ▸ (mem_filter.mp hy1F).1)
    have hx_ne2 : x ≠ y2 := fun e => (mem_sdiff.mp hx).2 (e ▸ (mem_filter.mp hy2F).1)
    rcases hok with hxnotA | hlow
    · have hten := anc.hten (mem_filter.mp hy1R).1 (mem_filter.mp hy2R).1 hy12 hp1P hp2P hp12 hRp1 hRp2
      exact hnoR (bipPath5_with_apex_c12 (mem_insert_self _ _) (mem_insert_of_mem (mem_insert_self _ _))
        (Disjoint.mono anc.hPsub (insert_subset (mem_filter.mp hy1R).1 (insert_subset (mem_filter.mp hy2R).1 hAsubY)) hdisj)
        (Finset.disjoint_right.mp (Disjoint.mono_left anc.hPsub hdisj) (mem_sdiff.mp hx).1)
        (fun hm => by rcases mem_insert.mp hm with h1 | hm'; exact hx_ne1 h1; rcases mem_insert.mp hm' with h2 | hmA; exact hx_ne2 h2; exact hxnotA hmA)
        hten (mem_filter.mp hy1F).2 (mem_filter.mp hy2F).2)
    · by_cases hxA : x ∈ A
      · obtain ⟨⟨p5, hp5P, hfull5, hp5_3⟩, _⟩ := anc.hlow_unique x hxA hlow
        have hA'6 : 6 ≤ (A.erase x).card := by rw [card_erase_of_mem hxA, anc.hAc]
        have hten := oh_ten_path_of_four_full_one_deg3 hP hA'6 hp5P hfull5 hp5_3 hy12 hp1P hp2P hp12 hRp1 hRp2
        exact hnoR (bipPath5_with_apex_c12 (mem_insert_self _ _) (mem_insert_of_mem (mem_insert_self _ _))
          (Disjoint.mono anc.hPsub (insert_subset (mem_filter.mp hy1R).1 (insert_subset (mem_filter.mp hy2R).1 ((erase_subset _ _).trans hAsubY))) hdisj)
          (Finset.disjoint_right.mp (Disjoint.mono_left anc.hPsub hdisj) (mem_sdiff.mp hx).1)
          (fun hm => by rcases mem_insert.mp hm with h1 | hm'; exact hx_ne1 h1; rcases mem_insert.mp hm' with h2 | hmA; exact hx_ne2 h2; exact (mem_erase.mp hmA).1 rfl)
          hten (mem_filter.mp hy1F).2 (mem_filter.mp hy2F).2)
      · have hten := anc.hten (mem_filter.mp hy1R).1 (mem_filter.mp hy2R).1 hy12 hp1P hp2P hp12 hRp1 hRp2
        exact hnoR (bipPath5_with_apex_c12 (mem_insert_self _ _) (mem_insert_of_mem (mem_insert_self _ _))
          (Disjoint.mono anc.hPsub (insert_subset (mem_filter.mp hy1R).1 (insert_subset (mem_filter.mp hy2R).1 hAsubY)) hdisj)
          (Finset.disjoint_right.mp (Disjoint.mono_left anc.hPsub hdisj) (mem_sdiff.mp hx).1)
          (fun hm => by rcases mem_insert.mp hm with h1 | hm'; exact hx_ne1 h1; rcases mem_insert.mp hm' with h2 | hmA; exact hx_ne2 h2; exact hxA hmA)
          hten (mem_filter.mp hy1F).2 (mem_filter.mp hy2F).2)
  -- 4. Rule out `9 <= H_int.card` (`oh_large_intact_ge9`)!
  by_cases hH9 : 9 ≤ H_int.card
  · exact (oh_large_intact_ge9 hRB hRG hBG hcov hRows hY hdisj hzY hcross13 hG hnoR hnoB anc hH9).elim
  -- 5. Rule out `8 <= H_full.card` (`oh_large_eq8`)!
  have hshare_intact_low : ∀ (T_lowR : Finset V), (∀ x ∈ T_lowR, x ∈ Y.erase z ∧ (P.filter (R.Adj x)).card ≤ 1) →
      ∀ x1 ∈ T_lowR, ∀ x2 ∈ T_lowR, x1 ≠ x2 → ∃ p ∈ P, B.Adj p x1 ∧ B.Adj p x2 := fun T_lowR hspec x1 hx1 x2 hx2 _ => by
    have hb4 : ∀ x ∈ T_lowR, 4 ≤ (P.filter (B.Adj x)).card := fun x hx => by
      have hpart := Finset.card_filter_add_card_filter_not (s := P) (p := R.Adj x)
      have hsub : P.filter (fun p => ¬ R.Adj x p) ⊆ P.filter (B.Adj x) := fun p hp =>
        mem_filter.mpr ⟨(mem_filter.mp hp).1, ((hcross13 p (anc.hPsub (mem_filter.mp hp).1) x (hspec x hx).1).resolve_left (fun h => (mem_filter.mp hp).2 h.symm)).symm⟩
      have := card_le_card hsub; have := (hspec x hx).2; omega
    have h1 := hb4 x1 hx1; have h2 := hb4 x2 hx2
    have hinter : 0 < (P.filter (B.Adj x1) ∩ P.filter (B.Adj x2)).card := by
      have hu := card_union_add_card_inter (P.filter (B.Adj x1)) (P.filter (B.Adj x2))
      have hle : (P.filter (B.Adj x1) ∪ P.filter (B.Adj x2)).card ≤ P.card :=
        card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
      omega
    obtain ⟨p, hp⟩ := card_pos.mp hinter
    exact ⟨p, (mem_filter.mp (mem_inter.mp hp).1).1, (mem_filter.mp (mem_inter.mp hp).1).2.symm, (mem_filter.mp (mem_inter.mp hp).2).2.symm⟩
  by_cases hH8 : 8 ≤ H_full.card
  · by_cases hHint8 : H_int.card = 8
    · let T_lowR : Finset V := ((Y \ H_int).erase z).filter fun x => (P.filter (R.Adj x)).card ≤ 1
      have hTexc2 : ((Y \ H_int) \ T_lowR).card ≤ 2 := by
        have hsub : (Y \ H_int) \ T_lowR ⊆ insert z (R2 \ H_full) := fun x hx => by
          have hxT := (mem_sdiff.mp hx).1; have hnot := (mem_sdiff.mp hx).2
          by_cases e : x = z; · exact e ▸ mem_insert_self _ _
          have hr2 : 2 ≤ (P.filter (R.Adj x)).card := by
            by_contra hle1; exact hnot (mem_filter.mpr ⟨mem_erase.mpr ⟨e, hxT⟩, by omega⟩)
          refine mem_insert_of_mem (mem_sdiff.mpr ⟨mem_filter.mpr ⟨(mem_sdiff.mp hxT).1, hr2⟩, fun hm => ?_⟩)
          exact (mem_sdiff.mp hxT).2 (mem_filter.mpr ⟨mem_erase.mpr ⟨e, (mem_sdiff.mp hxT).1⟩, (mem_filter.mp hm).2⟩)
        exact (card_le_card hsub).trans ((card_insert_le _ _).trans (by omega))
      exact oh_large_eq8 hRB hRG hBG hcov hRows hY hdisj hP hQ anc.hPQ anc.hPQ_eq
        ((filter_subset _ _).trans (erase_subset _ _)) hHint8
        (fun p hp h hh => hcross_all p (anc.hPsub hp) h (erase_subset _ _ (mem_filter.mp hh).1))
        hq3Q (hQ_miss_ord H_int (hHint_sub_Hfull.trans hH_sub_R2)) (hQ_miss_q3 H_int (hHint_sub_Hfull.trans hH_sub_R2))
        (fun h hh => (mem_filter.mp hh).2.2) (fun h hh => (mem_filter.mp hh).2.1)
        (fun x hx => hR_out_R2 H_int (hHint_sub_Hfull.trans hH_sub_R2) x hx (by
          by_cases hxA : x ∈ A
          · right; have hx13 := anc.hAsub hxA; have h1 := hAdeg1 x hxA
            by_contra hnot; push Not at hnot
            exact (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨hx13, by omega, by omega⟩)
          · exact Or.inl hxA))
        ((filter_subset _ _).trans (erase_subset _ _)) hTexc2
        (hshare_intact_low T_lowR fun x hx => ⟨mem_erase.mpr ⟨(mem_erase.mp (mem_filter.mp hx).1).1, (mem_sdiff.mp (erase_subset _ _ (mem_filter.mp hx).1)).1⟩, (mem_filter.mp hx).2⟩)
        hnoR hnoB
    · -- `H_int.card <= 7` and `8 <= H_full.card` -> `H_full.card = 8` and `z ∈ H_full`!
      have hHfull8 : H_full.card = 8 := by
        have hsub : H_full.erase z ⊆ H_int := fun y hy =>
          mem_filter.mpr ⟨mem_erase.mpr ⟨(mem_erase.mp hy).1, (mem_filter.mp (erase_subset _ _ hy)).1⟩, (mem_filter.mp (erase_subset _ _ hy)).2⟩
        have h1 := oh_card_erase_ge H_full z; have h2 := card_le_card hsub; omega
      have hzHf : z ∈ H_full := by
        by_contra hnz
        have hsub : H_full ⊆ H_int := fun y hy =>
          mem_filter.mpr ⟨mem_erase.mpr ⟨fun e => hnz (e ▸ hy), (mem_filter.mp hy).1⟩, (mem_filter.mp hy).2⟩
        have := card_le_card hsub; omega
      let T_lowR : Finset V := (Y \ H_full).filter fun x => (P.filter (R.Adj x)).card ≤ 1
      have hTexc2 : ((Y \ H_full) \ T_lowR).card ≤ 2 := by
        have hsub : (Y \ H_full) \ T_lowR ⊆ R2 \ H_full := fun x hx => by
          have hxT := (mem_sdiff.mp hx).1; have hnot := (mem_sdiff.mp hx).2
          have hr2 : 2 ≤ (P.filter (R.Adj x)).card := by by_contra hle1; exact hnot (mem_filter.mpr ⟨hxT, by omega⟩)
          exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨(mem_sdiff.mp hxT).1, hr2⟩, (mem_sdiff.mp hxT).2⟩
        exact (card_le_card hsub).trans (by omega)
      exact oh_large_eq8 hRB hRG hBG hcov hRows hY hdisj hP hQ anc.hPQ anc.hPQ_eq
        (filter_subset _ _) hHfull8
        (fun p hp h hh => hcross_all p (anc.hPsub hp) h (mem_filter.mp hh).1)
        hq3Q (hQ_miss_ord H_full hH_sub_R2) (hQ_miss_q3 H_full hH_sub_R2)
        (fun h hh => (mem_filter.mp hh).2.2) (fun h hh => (mem_filter.mp hh).2.1)
        (fun x hx => hR_out_R2 H_full hH_sub_R2 x hx (by
          by_cases hxA : x ∈ A
          · right; have h1 := hAdeg1 x hxA
            by_contra hnot; push Not at hnot
            exact (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨hAsubY hxA, by omega, by omega⟩)
          · exact Or.inl hxA))
        (filter_subset _ _) hTexc2
        (hshare_intact_low T_lowR fun x hx => ⟨mem_erase.mpr ⟨fun e => (mem_sdiff.mp (mem_filter.mp hx).1).2 (e ▸ hzHf), (mem_sdiff.mp (mem_filter.mp hx).1).1⟩, (mem_filter.mp hx).2⟩)
        hnoR hnoB
  -- 6. Now `H_full.card <= 7` and `6 <= R2.card <= 8`!
  have hR2_le8 : R2.card ≤ 8 := by have := card_sdiff_add_card_eq_card hH_sub_R2; omega
  have hA_diff_R2_le1 : (A \ R2).card ≤ 1 := by
    by_contra hgt1
    obtain ⟨a1, ha1D, a2, ha2D, ha12⟩ := one_lt_card.mp (by omega : 1 < (A \ R2).card)
    have ha1A := (mem_sdiff.mp ha1D).1; have ha2A := (mem_sdiff.mp ha2D).1
    have hr1 : (P.filter (R.Adj a1)).card = 1 := by
      have h1 := hAdeg1 a1 ha1A
      by_contra hne; exact (mem_sdiff.mp ha1D).2 (mem_filter.mpr ⟨hAsubY ha1A, by omega⟩)
    obtain ⟨_, hall4⟩ := hlow_unique a1 ha1A (Or.inl hr1)
    have h4 := (hall4 a2 (mem_erase.mpr ⟨ha12.symm, ha2A⟩)).1
    exact (mem_sdiff.mp ha2D).2 (mem_filter.mpr ⟨hAsubY ha2A, by omega⟩)
  have hR2_ge6 : 6 ≤ R2.card := by
    have hsd := card_sdiff_add_card_inter A R2
    have hle := card_le_card (inter_subset_right : A ∩ R2 ⊆ R2)
    omega
  -- Dispatch on `R2.card ∈ {8, 7, 6}`!
  by_cases hR2_8 : R2.card = 8
  · -- Case 1: `|R2| = 8` -> `|H_full| = 7`, `R2 \ H_full = {u}` -> `oh_case_8_with_u`!
    have hHf7 : H_full.card = 7 := by have := card_sdiff_add_card_eq_card hH_sub_R2; omega
    have hdiff1 : (R2 \ H_full).card = 1 := by have := card_sdiff_add_card_eq_card hH_sub_R2; omega
    obtain ⟨u, huEq⟩ := card_eq_one.mp hdiff1
    have huD : u ∈ R2 \ H_full := huEq.symm ▸ mem_singleton_self u
    have huR2 := (mem_sdiff.mp huD).1; have huHf := (mem_sdiff.mp huD).2
    let L : Finset V := Y \ R2
    have hL6 : L.card = 6 := by have := card_sdiff_add_card_eq_card (filter_subset _ _ : R2 ⊆ Y); change L.card + R2.card = Y.card at this; omega
    have hA_rel : A = H_full ∨ ∃ a_out ∈ A, A.erase a_out ⊆ H_full ∧
        ((P.filter (R.Adj a_out)).card = 1 ∨ (Q.filter (B.Adj a_out)).card ≤ 1) := by
      by_cases hsub : A ⊆ H_full
      · exact Or.inl (eq_of_subset_of_card_le hsub (by rw [hAc, hHf7]))
      · rw [subset_iff] at hsub; push Not at hsub; obtain ⟨a_out, haA, hanot⟩ := hsub
        have hlow : (P.filter (R.Adj a_out)).card = 1 ∨ (Q.filter (B.Adj a_out)).card ≤ 1 := by
          have h1 := hAdeg1 a_out haA
          by_contra hnot; push Not at hnot; exact hanot (mem_filter.mpr ⟨hAsubY haA, by omega, by omega⟩)
        obtain ⟨_, hall4⟩ := hlow_unique a_out haA hlow
        exact Or.inr ⟨a_out, haA, fun x hx => mem_filter.mpr ⟨hAsubY (erase_subset _ _ hx), by have := hall4 x hx; omega, by have := hall4 x hx; omega⟩, hlow⟩
    exact oh_case_8_with_u hRB hRG hBG hcov hdisj anc hHf7 hL6 (filter_subset _ _) sdiff_subset (mem_filter.mp huR2).1
      (Disjoint.mono_left hH_sub_R2 disjoint_sdiff_self_right) huHf (fun hm => (mem_sdiff.mp hm).2 huR2)
      hcross_all hq3Q (hQ_miss_ord H_full hH_sub_R2) (hQ_miss_q3 H_full hH_sub_R2)
      (fun h hh => (mem_filter.mp hh).2.2) (fun h hh => (mem_filter.mp hh).2.1)
      (mem_filter.mp huR2).2
      (by change (Q.filter (B.Adj u)).card ≤ 1; by_contra hge2; exact huHf (mem_filter.mpr ⟨(mem_filter.mp huR2).1, (mem_filter.mp huR2).2, by omega⟩))
      (fun v hv => hR_out_R2 H_full hH_sub_R2 v (by
        rcases mem_insert.mp hv with rfl | hvL
        · exact mem_sdiff.mpr ⟨(mem_filter.mp huR2).1, huHf⟩
        · exact mem_sdiff.mpr ⟨(mem_sdiff.mp hvL).1, fun hm => (mem_sdiff.mp hvL).2 (hH_sub_R2 hm)⟩) (by
        by_cases hvA : v ∈ A
        · right; have h1 := hAdeg1 v hvA
          by_contra hnot; push Not at hnot
          have hm : v ∈ H_full := mem_filter.mpr ⟨hAsubY hvA, by omega, by omega⟩
          rcases mem_insert.mp hv with rfl | hvL
          · exact huHf hm
          · exact (mem_sdiff.mp hvL).2 (hH_sub_R2 hm)
        · exact Or.inl hvA))
      (fun l hl => by change (P.filter (R.Adj l)).card ≤ 1; by_contra hge2; exact (mem_sdiff.mp hl).2 (mem_filter.mpr ⟨(mem_sdiff.mp hl).1, by omega⟩))
      hA_rel hnoR hnoB
  · by_cases hR2_7 : R2.card = 7
    · let L : Finset V := Y \ R2
      have hL7 : L.card = 7 := by have := card_sdiff_add_card_eq_card (filter_subset _ _ : R2 ⊆ Y); change L.card + R2.card = Y.card at this; omega
      have hR_out_R2' : ∀ l ∈ L, (R2.filter (R.Adj l)).card ≤ 1 := fun l hl =>
        hR_out_R2 R2 Subset.rfl l hl (by
          by_cases hlA : l ∈ A
          · right; left; have h1 := hAdeg1 l hlA
            by_contra hne; exact (mem_sdiff.mp hl).2 (mem_filter.mpr ⟨hAsubY hlA, by omega⟩)
          · exact Or.inl hlA)
      have hL_r1 : ∀ l ∈ L, (P.filter (R.Adj l)).card ≤ 1 := fun l hl => by
        by_contra hge2; exact (mem_sdiff.mp hl).2 (mem_filter.mpr ⟨(mem_sdiff.mp hl).1, by omega⟩)
      by_cases hHf7 : H_full.card = 7
      · -- Case 2: `|R2| = 7`, `|H_full| = 7` (`R2 = H_full`) -> `oh_case_7x7_no_u`!
        have hEq : H_full = R2 := eq_of_subset_of_card_le hH_sub_R2 (by omega)
        exact oh_case_7x7_no_u hcov hP hQ hR2_7 hL7 anc.hPQ anc.hPQ_eq disjoint_sdiff_self_right
          (union_sdiff_of_subset (filter_subset _ _)) hdisj hcross_all hq3Q
          (hQ_miss_ord R2 Subset.rfl) (hQ_miss_q3 R2 Subset.rfl)
          (fun d hd => (mem_filter.mp (hEq.symm ▸ hd)).2.2) hR_out_R2' hL_r1 hnoR hnoB
      · -- Case 3: `|R2| = 7`, `|H_full| = 6`, `R2 \ H_full = {u}` -> `oh_case_7_with_u_ge2`!
        have hHf6 : H_full.card = 6 := by have := card_sdiff_add_card_eq_card hH_sub_R2; omega
        have hdiff1 : (R2 \ H_full).card = 1 := by have := card_sdiff_add_card_eq_card hH_sub_R2; omega
        obtain ⟨u, huEq⟩ := card_eq_one.mp hdiff1
        have huD : u ∈ R2 \ H_full := huEq.symm ▸ mem_singleton_self u
        have huR2 := (mem_sdiff.mp huD).1; have huHf := (mem_sdiff.mp huD).2
        have hEqH : R2.erase u = H_full := by
          apply eq_of_subset_of_card_le
          · intro x hx; by_contra hnot
            have hm : x ∈ R2 \ H_full := mem_sdiff.mpr ⟨erase_subset _ _ hx, hnot⟩
            rw [huEq, mem_singleton] at hm; exact (mem_erase.mp hx).1 hm
          · rw [card_erase_of_mem huR2, hR2_7, hHf6]
        have hA_rel : A.erase u = R2.erase u ∨ ∃ a_out ∈ A, A.erase a_out = R2.erase u ∧ (P.filter (R.Adj a_out)).card = 1 := by
          by_cases hsub : A ⊆ R2
          · exact Or.inl (congrArg (fun S => S.erase u) (eq_of_subset_of_card_le hsub (by rw [hAc, hR2_7])))
          · rw [subset_iff] at hsub; push Not at hsub; obtain ⟨a_out, haA, hanot⟩ := hsub
            have hr1 : (P.filter (R.Adj a_out)).card = 1 := by
              have h1 := hAdeg1 a_out haA; by_contra hne; exact hanot (mem_filter.mpr ⟨hAsubY haA, by omega⟩)
            obtain ⟨_, hall4⟩ := hlow_unique a_out haA (Or.inl hr1)
            have hA'sub : A.erase a_out ⊆ H_full := fun x hx =>
              mem_filter.mpr ⟨hAsubY (erase_subset _ _ hx), by have := hall4 x hx; omega, by have := hall4 x hx; omega⟩
            have hA'eq : A.erase a_out = H_full := eq_of_subset_of_card_le hA'sub (by rw [card_erase_of_mem haA, hAc, hHf6])
            exact Or.inr ⟨a_out, haA, hA'eq.trans hEqH.symm, hr1⟩
        exact oh_case_7_with_u_ge2 hcov hdisj anc hR2_7 hL7 (filter_subset _ _) sdiff_subset
          disjoint_sdiff_self_right huR2 hcross_all hq3Q
          (hQ_miss_ord (R2.erase u) (erase_subset _ _)) (hQ_miss_q3 (R2.erase u) (erase_subset _ _))
          (mem_filter.mp huR2).2
          (by change (Q.filter (B.Adj u)).card ≤ 1; by_contra hge2; exact huHf (mem_filter.mpr ⟨(mem_filter.mp huR2).1, (mem_filter.mp huR2).2, by omega⟩))
          hR_out_R2' hL_r1 hA_rel hnoR hnoB
    · -- Case 4: `|R2| = 6`: unique `u ∈ A` with `r(u) = 1` and `A.erase u = R2`!
      have hR2_6 : R2.card = 6 := by omega
      have hA_diff1 : (A \ R2).card = 1 := by
        have hsd := card_sdiff_add_card_inter A R2
        have hle := card_le_card (inter_subset_right : A ∩ R2 ⊆ R2)
        omega
      obtain ⟨u, huEq⟩ := card_eq_one.mp hA_diff1
      have huD : u ∈ A \ R2 := huEq.symm ▸ mem_singleton_self u
      have huA := (mem_sdiff.mp huD).1; have huR2 := (mem_sdiff.mp huD).2
      have hur1 : (P.filter (R.Adj u)).card = 1 := by
        have h1 := hAdeg1 u huA; by_contra hne; exact huR2 (mem_filter.mpr ⟨hAsubY huA, by omega⟩)
      obtain ⟨_, hall4⟩ := hlow_unique u huA (Or.inl hur1)
      have hA'_eq_R2 : A.erase u = R2 := by
        apply eq_of_subset_of_card_le
        · intro x hx; exact mem_filter.mpr ⟨hAsubY (erase_subset _ _ hx), by have := hall4 x hx; omega⟩
        · rw [card_erase_of_mem huA, hAc, hR2_6]
      let L : Finset V := Y \ A
      have hL7 : L.card = 7 := by have := card_sdiff_add_card_eq_card hAsubY; change L.card + A.card = Y.card at this; omega
      have hL_r1 : ∀ l ∈ L, (P.filter (R.Adj l)).card ≤ 1 := fun l hl => by
        by_contra hge2
        have hm : l ∈ R2 := mem_filter.mpr ⟨(mem_sdiff.mp hl).1, by omega⟩
        exact (mem_sdiff.mp hl).2 (erase_subset _ _ (hA'_eq_R2.symm ▸ hm))
      -- Helper: any `x ∈ Rows ∪ L` outside `P ∪ A` sees `<= 1` of `A` in `R`!
      have hR_out_A : ∀ x : V, x ∉ P → x ∉ A → (A.filter (R.Adj x)).card ≤ 1 := fun x hxP hxA => by
        by_contra hgt1
        obtain ⟨y1, hy1F, y2, hy2F, hy12⟩ := one_lt_card.mp (by omega : 1 < (A.filter (R.Adj x)).card)
        have hy1A := (mem_filter.mp hy1F).1; have hy2A := (mem_filter.mp hy2F).1
        -- Pick distinct `p1 ≠ p2 ∈ P` with `R.Adj p1 y1` and `R.Adj p2 y2` (at least one of `y1, y2` is `≠ u`, hence has `r >= 4`)!
        have hex_reps : ∃ p1 ∈ P, ∃ p2 ∈ P, p1 ≠ p2 ∧ R.Adj p1 y1 ∧ R.Adj p2 y2 := by
          by_cases e1 : y1 = u
          · obtain ⟨p1, hp1F⟩ := card_pos.mp (by have := hAdeg1 y1 hy1A; omega : 0 < (P.filter (R.Adj y1)).card)
            have hr2 : 4 ≤ (P.filter (R.Adj y2)).card := (hall4 y2 (mem_erase.mpr ⟨fun e => hy12 (e1.trans e.symm), hy2A⟩)).1
            obtain ⟨p2, hp2E⟩ := card_pos.mp (by have := oh_card_erase_ge (P.filter (R.Adj y2)) p1; omega : 0 < ((P.filter (R.Adj y2)).erase p1).card)
            exact ⟨p1, (mem_filter.mp hp1F).1, p2, (mem_filter.mp (erase_subset _ _ hp2E)).1, (mem_erase.mp hp2E).1.symm,
              (mem_filter.mp hp1F).2.symm, (mem_filter.mp (erase_subset _ _ hp2E)).2.symm⟩
          · obtain ⟨p2, hp2F⟩ := card_pos.mp (by have := hAdeg1 y2 hy2A; omega : 0 < (P.filter (R.Adj y2)).card)
            have hr1 : 4 ≤ (P.filter (R.Adj y1)).card := (hall4 y1 (mem_erase.mpr ⟨e1, hy1A⟩)).1
            obtain ⟨p1, hp1E⟩ := card_pos.mp (by have := oh_card_erase_ge (P.filter (R.Adj y1)) p2; omega : 0 < ((P.filter (R.Adj y1)).erase p2).card)
            exact ⟨p1, (mem_filter.mp (erase_subset _ _ hp1E)).1, p2, (mem_filter.mp hp2F).1, (mem_erase.mp hp1E).1,
              (mem_filter.mp (erase_subset _ _ hp1E)).2.symm, (mem_filter.mp hp2F).2.symm⟩
        obtain ⟨p1, hp1P, p2, hp2P, hp12, hRp1, hRp2⟩ := hex_reps
        have hten := anc.hten (hAsubY hy1A) (hAsubY hy2A) hy12 hp1P hp2P hp12 hRp1 hRp2
        have hEqA : insert y1 (insert y2 A) = A := by rw [insert_eq_of_mem hy2A, insert_eq_of_mem hy1A]
        exact hnoR (bipPath5_with_apex_c12 (mem_insert_self _ _) (mem_insert_of_mem (mem_insert_self _ _))
          (Disjoint.mono anc.hPsub (hEqA.symm ▸ hAsubY) hdisj) hxP (hEqA.symm ▸ hxA)
          hten (mem_filter.mp hy1F).2 (mem_filter.mp hy2F).2)
      by_cases hub2 : 2 ≤ (Q.filter (B.Adj u)).card
      · -- Subcase 4a: `2 <= b(u)` -> `oh_case_7x7_no_u` on `(A, L)`!
        have hQA_miss1 : ∀ q ∈ Q, (A.filter fun a => ¬ B.Adj q a).card ≤ 1 := fun q hq => by
          have hsub : A.filter (fun a => ¬ B.Adj q a) ⊆ A.filter (R.Adj q) := fun a ha =>
            mem_filter.mpr ⟨(mem_filter.mp ha).1, (hcross13 q (anc.hQsub hq) a (anc.hAsub (mem_filter.mp ha).1)).resolve_right (mem_filter.mp ha).2⟩
          exact (card_le_card hsub).trans (hR_out_A q (Finset.disjoint_right.mp anc.hPQ hq)
            (Finset.disjoint_left.mp (Disjoint.mono anc.hQsub hAsubY hdisj) hq))
        exact oh_case_7x7_no_u hcov hP hQ hAc hL7 anc.hPQ anc.hPQ_eq disjoint_sdiff_self_right
          (union_sdiff_of_subset hAsubY) hdisj hcross_all hq3Q (fun q hq _ => hQA_miss1 q hq)
          ((hQA_miss1 q3 hq3Q).trans (by omega))
          (fun a ha => by
            by_cases e : a = u; · exact e ▸ hub2
            have := (hall4 a (mem_erase.mpr ⟨e, ha⟩)).2; omega)
          (fun l hl => hR_out_A l (Finset.disjoint_right.mp (Disjoint.mono_left anc.hPsub hdisj) (mem_sdiff.mp hl).1) (mem_sdiff.mp hl).2)
          hL_r1 hnoR hnoB
      · -- Subcase 4b: `b(u) <= 1` -> `anc.hboth_low` + `oh_case_7_with_u_eq1`!
        obtain ⟨hH_fullR, hH_fullB, hu_fullRQ⟩ := anc.hboth_low u huA hur1 (by change (Q.filter (B.Adj u)).card ≤ 1; omega)
        obtain ⟨p0, hp0Eq⟩ := card_eq_one.mp hur1
        have hp0P : p0 ∈ P := (mem_filter.mp (hp0Eq.symm ▸ mem_singleton_self p0)).1
        exact oh_case_7_with_u_eq1 hRB hRG hBG hcov hP hQ anc.hAc hL7 anc.hPQ anc.hPQ_eq disjoint_sdiff_self_right
          (union_sdiff_of_subset hAsubY) hdisj huA (mem_erase.mp (anc.hAsub huA)).1 hp0P hcross_all
          hH_fullR hH_fullB hu_fullRQ hp0Eq
          (fun l hl => hR_out_A l (Finset.disjoint_right.mp (Disjoint.mono_left anc.hPsub hdisj) (mem_sdiff.mp hl).1) (mem_sdiff.mp hl).2)
          hL_r1 hnoR hnoB

/-- Internal classical-scoped version of `host_NineRowOneHole`. -/
private lemma host_NineRowOneHole_aux {R B G : SimpleGraph V}
    (hcov : ∀ u v : V, u ≠ v → R.Adj u v ∨ B.Adj u v ∨ G.Adj u v)
    (hRB : Disjoint R B)
    {Rows Y : Finset V} (hRows : Rows.card = 9) (hY : Y.card = 14) (hdisj : Disjoint Rows Y)
    (hholes : ((Rows ×ˢ Y).filter fun p => ¬ R.Adj p.1 p.2 ∧ ¬ B.Adj p.1 p.2).card ≤ 1)
    (hG : edgeCountIn G Y ≤ 56) :
    cycleGraph 12 ⊑ R ∨ cycleGraph 12 ⊑ B ∨ cycleGraph 12 ⊑ G := by
  by_cases hR : cycleGraph 12 ⊑ R
  · exact Or.inl hR
  by_cases hB : cycleGraph 12 ⊑ B
  · exact Or.inr (Or.inl hB)
  right; right
  -- Restrict `G` to `G' := G \ (R ⊔ B)` so `(R, B, G')` are pairwise disjoint!
  let G' : SimpleGraph V := G \ (R ⊔ B)
  have hG'le : G' ≤ G := sdiff_le
  have hRG' : Disjoint R G' := SimpleGraph.disjoint_left.mpr fun _ _ hR hG' => hG'.2 (Or.inl hR)
  have hBG' : Disjoint B G' := SimpleGraph.disjoint_left.mpr fun _ _ hB hG' => hG'.2 (Or.inr hB)
  have hcov' : ∀ u v : V, u ≠ v → R.Adj u v ∨ B.Adj u v ∨ G'.Adj u v := fun u v huv => by
    by_cases hr : R.Adj u v; · exact Or.inl hr
    by_cases hb : B.Adj u v; · exact Or.inr (Or.inl hb)
    exact Or.inr (Or.inr ⟨(hcov u v huv).resolve_left hr |>.resolve_left hb, fun h => h.elim hr hb⟩)
  have hG'56 : edgeCountIn G' Y ≤ 56 := by
    have hle : orderedEdgesIn G' Y ≤ orderedEdgesIn G Y :=
      card_le_card fun e he => mem_filter.mpr ⟨(mem_filter.mp he).1, hG'le (mem_filter.mp he).2⟩
    have h1 := two_mul_edgeCountIn G' Y; have h2 := two_mul_edgeCountIn G Y; omega
  have hliftG : cycleGraph 12 ⊑ G' → cycleGraph 12 ⊑ G := fun h => by
    obtain ⟨v, hinj, hadj⟩ := (cycle_copy_iff_mod (by decide) G').mp h
    exact (cycle_copy_iff_mod (by decide) G).mpr ⟨v, hinj, fun i => hG'le (hadj i)⟩
  obtain ⟨f0, hf0, z, hzY, hcross_all⟩ := oh_exists_fault (card_pos.mp (by omega)) (card_pos.mp (by omega)) hholes
  have hcross13 : ∀ r ∈ Rows, ∀ y ∈ Y.erase z, R.Adj r y ∨ B.Adj r y := fun r hr y hy => by
    by_cases hR' : R.Adj r y; · exact Or.inl hR'
    right; by_contra hb; exact (mem_erase.mp hy).1 (hcross_all r hr y (erase_subset _ _ hy) hR' hb).2
  apply hliftG
  rcases oh_construct_anchor hRB hRows hY hdisj hf0 hzY hcross13 hR hB with hanc | hanc | hzc | hzc
  · obtain ⟨anc⟩ := hanc
    exact host_NineRowOneHole_of_anchor hRB hRG' hBG' hcov' hRows hY hdisj hzY hcross_all (by convert hG'56) anc hR hB
  · obtain ⟨anc⟩ := hanc
    exact host_NineRowOneHole_of_anchor hRB.symm hBG' hRG' (fun u v huv => by
      rcases hcov' u v huv with h1 | h2 | h3; exact Or.inr (Or.inl h1); exact Or.inl h2; exact Or.inr (Or.inr h3))
      hRows hY hdisj hzY (fun r hr y hy hnb hnr => hcross_all r hr y hy hnr hnb) (by convert hG'56) anc hB hR
  · obtain ⟨zc⟩ := hzc
    exact oh_case_zero_contact_split hcov' hdisj hzY hcross_all zc hR hB
  · obtain ⟨zc⟩ := hzc
    exact oh_case_zero_contact_split (fun u v huv => by
      rcases hcov' u v huv with h1 | h2 | h3; exact Or.inr (Or.inl h1); exact Or.inl h2; exact Or.inr (Or.inr h3))
      hdisj hzY (fun r hr y hy hnb hnr => hcross_all r hr y hy hnr hnb) zc hB hR

end MasterDispatch

end

/-- **Nine-Row One-Hole Host Theorem (Section 6):**
    Given disjoint `Rows` (`|Rows| = 9`) and `Y` (`|Y| = 14`), `Disjoint R B`, every pair covered by
    `R ∪ B ∪ G`, at most one `(R ∪ B)`-hole in `Rows × Y`, and `edgeCountIn G Y ≤ 56` (`≥ 35` nongreen
    pairs in `Y`), one of `R`, `B`, or `G` contains `cycleGraph 12`. -/
theorem host_NineRowOneHole {V : Type*} [Fintype V] [DecidableEq V]
    {R B G : SimpleGraph V} [DecidableRel R.Adj] [DecidableRel B.Adj] [DecidableRel G.Adj]
    (hcov : ∀ u v : V, u ≠ v → R.Adj u v ∨ B.Adj u v ∨ G.Adj u v)
    (hRB : Disjoint R B)
    {Rows Y : Finset V} (hRows : Rows.card = 9) (hY : Y.card = 14) (hdisj : Disjoint Rows Y)
    (hholes : ((Rows ×ˢ Y).filter fun p => ¬ R.Adj p.1 p.2 ∧ ¬ B.Adj p.1 p.2).card ≤ 1)
    (hG : edgeCountIn G Y ≤ 56) :
    cycleGraph 12 ⊑ R ∨ cycleGraph 12 ⊑ B ∨ cycleGraph 12 ⊑ G := by
  classical
  refine host_NineRowOneHole_aux hcov hRB hRows hY hdisj ?_ ?_
  · convert hholes
  · convert hG

end C1
