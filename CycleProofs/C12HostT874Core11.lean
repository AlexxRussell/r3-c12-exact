module

public import CycleProofs.C12HostT874PortsK8

@[expose] public section

/-!
# Section 10.5.1 Eleven-Core Elimination for `T(8, 7, 4)`

Formalizes `C1.t874_no_core11`: in a short central block `H` of `T(8, 7, 4)`, the degree-4
deletion core `P` of the saturated supergraph `G` cannot have size `11`.
-/

namespace C1

open Finset SimpleGraph
open T874ShortCtx (withBags)

noncomputable section
open scoped Classical

variable {V : Type*}

/-! ## Helper: Cycle Prefix-Exchange on an 11-Core Cycle -/

/-- Rotate an 11-cycle `C` by offset `r`. -/
private lemma core11_cycle_rotate [DecidableEq V] {G : SimpleGraph V} {H : Finset V} {C : Fin 11 → V}
    (hinj : Function.Injective C) (hCmem : ∀ i, C i ∈ H)
    (hCadj : ∀ i : Fin 11, G.Adj (C i) (C ⟨(i.val + 1) % 11, Nat.mod_lt _ (by decide)⟩))
    (r : ℕ) :
    let C' : Fin 11 → V := fun i => C ⟨(r + i.val) % 11, Nat.mod_lt _ (by decide)⟩
    Function.Injective C' ∧ (∀ i, C' i ∈ H) ∧
      (∀ i : Fin 11, G.Adj (C' i) (C' ⟨(i.val + 1) % 11, Nat.mod_lt _ (by decide)⟩)) ∧
      univ.image C' = univ.image C := by
  intro C'
  have hmod : ∀ a b : ℕ, a < 11 → b < 11 → (r + a) % 11 = (r + b) % 11 → a = b := fun a b ha hb h => by
    have h1 : ((r % 11) + a) % 11 = ((r % 11) + b) % 11 := by simpa [Nat.add_mod] using h
    have hr : r % 11 < 11 := Nat.mod_lt _ (by decide)
    omega
  refine ⟨fun i j hEq => Fin.ext (hmod i.val j.val i.isLt j.isLt (congrArg Fin.val (hinj hEq))),
    fun i => hCmem _, fun i => ?_, ?_⟩
  · have hstep := hCadj ⟨(r + i.val) % 11, Nat.mod_lt _ (by decide)⟩
    have hEq : ((r + i.val) % 11 + 1) % 11 = (r + (i.val + 1) % 11) % 11 := by omega
    convert hstep using 2 <;>
      exact Fin.ext hEq.symm
  · ext z
    simp only [mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨_, rfl⟩
    · rintro ⟨j, rfl⟩
      refine ⟨⟨(j.val + 11 - r % 11) % 11, Nat.mod_lt _ (by decide)⟩, ?_⟩
      dsimp only [C']; congr 1; apply Fin.ext; dsimp only
      have hj := j.isLt; have hr := Nat.mod_lt r (by decide : 0 < 11); omega

/-- Reverse an 11-cycle `C` (`i ↦ (11 - i) % 11`), preserving `0`. -/
private lemma core11_cycle_reverse [DecidableEq V] {G : SimpleGraph V} {H : Finset V} {C : Fin 11 → V}
    (hinj : Function.Injective C) (hCmem : ∀ i, C i ∈ H)
    (hCadj : ∀ i : Fin 11, G.Adj (C i) (C ⟨(i.val + 1) % 11, Nat.mod_lt _ (by decide)⟩)) :
    let C' : Fin 11 → V := fun i => C ⟨(11 - i.val) % 11, Nat.mod_lt _ (by decide)⟩
    Function.Injective C' ∧ (∀ i, C' i ∈ H) ∧
      (∀ i : Fin 11, G.Adj (C' i) (C' ⟨(i.val + 1) % 11, Nat.mod_lt _ (by decide)⟩)) ∧
      univ.image C' = univ.image C := by
  intro C'
  have hinj' : Function.Injective C' := fun i j hEq => by
    have hv := congrArg Fin.val (hinj hEq); dsimp only at hv
    have hi := i.isLt; have hj := j.isLt; exact Fin.ext (by omega)
  refine ⟨hinj', fun i => hCmem _, fun i => ?_, ?_⟩
  · have hnext : ((11 - (i.val + 1) % 11) % 11 + 1) % 11 = (11 - i.val) % 11 := by
      have hi := i.isLt; omega
    have hstep := (hCadj ⟨(11 - (i.val + 1) % 11) % 11, Nat.mod_lt _ (by decide)⟩).symm
    convert hstep using 2 <;>
      exact Fin.ext hnext.symm
  · ext z
    simp only [mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨_, rfl⟩
    · rintro ⟨j, rfl⟩
      refine ⟨⟨(11 - j.val) % 11, Nat.mod_lt _ (by decide)⟩, ?_⟩
      dsimp only [C']; congr 1; apply Fin.ext; dsimp only; have hj := j.isLt; omega

/-- Any cycle of length `≥ 11` in `H` containing an exterior vertex `x ∉ P` contradicts `hshortG`
    or `t874_core_in_longest_cycle`. -/
private lemma core11_contra_of_cycle_with_ext [DecidableEq V]
    {R B G : SimpleGraph V} [DecidableRel R.Adj] [DecidableRel B.Adj] [DecidableRel G.Adj]
    {A1 A2 A3 H P : Finset V} {Small : V → Finset V}
    (ctx : T874ShortCtx R B G A1 A2 A3 H Small)
    (hdel4 : IsDegDeletion G H P 4) (hPmin : ∀ v ∈ P, 5 ≤ degIn G P v) (hP11 : P.card = 11)
    {L : ℕ} (hL11 : 11 ≤ L) {D : Fin L → V}
    (hDinj : Function.Injective D) (hDmem : ∀ i, D i ∈ H)
    (hDadj : ∀ i : Fin L, G.Adj (D i) (D ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩))
    {x : V} (hxNP : x ∉ P) (hxD : x ∈ univ.image D) :
    False := by
  by_cases hL12 : 12 ≤ L
  · exact ctx.hshortG L hL12 ⟨D, hDinj, hDmem, hDadj⟩
  · have hLeq : L = 11 := by omega
    subst hLeq
    have hPsub := t874_core_in_longest_cycle ctx hdel4 hPmin (by decide) (by decide)
      hDinj hDmem hDadj (fun L' hL' => ctx.hshortG L' (by omega))
    have hcard : (univ.image D).card = 11 := by rw [card_image_of_injective _ hDinj, card_univ, Fintype.card_fin]
    have hEq : P = univ.image D := eq_of_subset_of_card_le hPsub (by omega)
    exact hxNP (hEq ▸ hxD)

/-- **Prefix-Exchange Forbidden Chord (`core11_no_prefix_link`):**
    On an 11-cycle `C` spanning `P`, if `x ∈ H \ P` sees `C 0` and `C d` (`1 ≤ d ≤ 10`),
    then no edge `G.Adj (C i) (C (d + j))` exists with `1 ≤ i < d`, `1 ≤ j`, `d + j < 11`,
    and `i + j ≤ 3`. -/
private lemma core11_no_prefix_link [DecidableEq V]
    {R B G : SimpleGraph V} [DecidableRel R.Adj] [DecidableRel B.Adj] [DecidableRel G.Adj]
    {A1 A2 A3 H P : Finset V} {Small : V → Finset V}
    (ctx : T874ShortCtx R B G A1 A2 A3 H Small)
    (hdel4 : IsDegDeletion G H P 4) (hPmin : ∀ v ∈ P, 5 ≤ degIn G P v) (hP11 : P.card = 11)
    {C : Fin 11 → V} (hCinj : Function.Injective C) (hCmem : ∀ i, C i ∈ H)
    (hCadj : ∀ i : Fin 11, G.Adj (C i) (C ⟨(i.val + 1) % 11, Nat.mod_lt _ (by decide)⟩))
    (hCimg : univ.image C = P)
    {x : V} (hxH : x ∈ H) (hxNP : x ∉ P)
    {d i j : ℕ} (hd1 : 1 ≤ d) (hd10 : d ≤ 10)
    (hi1 : 1 ≤ i) (hid : i < d) (hj1 : 1 ≤ j) (hdj : d + j < 11) (hij : i + j ≤ 3)
    (hx0 : G.Adj x (C ⟨0, by decide⟩)) (hxd : G.Adj x (C ⟨d, by omega⟩))
    (hlink : G.Adj (C ⟨i, by omega⟩) (C ⟨d + j, hdj⟩)) :
    False := by
  set L := 14 - i - j with hLdef
  set m := 13 - (d + j) with hmdef
  have hLlo : 11 ≤ L := by omega
  have hm_ge3 : 3 ≤ m := by omega
  have hm_ltL : m < L := by omega
  let D : Fin L → V := fun k =>
    if h0 : k.val = 0 then x
    else if h1 : k.val = 1 then C ⟨0, by decide⟩
    else if h2 : k.val < m then C ⟨12 - k.val, by omega⟩
    else C ⟨k.val - m + i, by have := k.isLt; omega⟩
  have hD_idx : ∀ k : Fin L, k.val ≠ 0 → ∃ r : Fin 11, D k = C r ∧
      (k.val = 1 → r.val = 0) ∧
      (2 ≤ k.val → k.val < m → r.val = 12 - k.val) ∧
      (m ≤ k.val → r.val = k.val - m + i) := by
    intro k hk0
    dsimp only [D]
    rw [dite_eq_right hk0]
    split_ifs with h1 h2
    · exact ⟨⟨0, by decide⟩, rfl, fun _ => rfl, fun h _ => by omega, fun h => by omega⟩
    · exact ⟨⟨12 - k.val, by omega⟩, rfl, fun h => by omega, fun _ _ => rfl, fun h => by omega⟩
    · exact ⟨⟨k.val - m + i, by have := k.isLt; omega⟩, rfl, fun h => by omega, fun _ h => by omega, fun _ => rfl⟩
  have hDinj : Function.Injective D := by
    intro a b hEq
    by_cases ha0 : a.val = 0 <;> by_cases hb0 : b.val = 0
    · exact Fin.ext (ha0.trans hb0.symm)
    · exfalso
      obtain ⟨r, hr, _, _, _⟩ := hD_idx b hb0
      have ha_eq : D a = x := by dsimp only [D]; rw [dite_eq_left ha0]
      have hxC : x = C r := ha_eq.symm.trans (hEq.trans hr)
      exact hxNP (hCimg ▸ hxC ▸ mem_image_of_mem C (mem_univ r))
    · exfalso
      obtain ⟨r, hr, _, _, _⟩ := hD_idx a ha0
      have hb_eq : D b = x := by dsimp only [D]; rw [dite_eq_left hb0]
      have hxC : x = C r := hb_eq.symm.trans (hEq.symm.trans hr)
      exact hxNP (hCimg ▸ hxC ▸ mem_image_of_mem C (mem_univ r))
    · obtain ⟨ra, hra, ha1, ha2, ha3⟩ := hD_idx a ha0
      obtain ⟨rb, hrb, hb1, hb2, hb3⟩ := hD_idx b hb0
      have hrv : ra.val = rb.val := congrArg Fin.val (hCinj (hra.symm.trans (hEq.trans hrb)))
      have haL := a.isLt; have hbL := b.isLt
      by_cases ca1 : a.val = 1 <;> by_cases cb1 : b.val = 1
      · exact Fin.ext (ca1.trans cb1.symm)
      · have h1 := ha1 ca1
        by_cases cb2 : b.val < m
        · have := hb2 (by omega) cb2; omega
        · have := hb3 (by omega); omega
      · have h1 := hb1 cb1
        by_cases ca2 : a.val < m
        · have := ha2 (by omega) ca2; omega
        · have := ha3 (by omega); omega
      · by_cases ca2 : a.val < m <;> by_cases cb2 : b.val < m
        · have := ha2 (by omega) ca2; have := hb2 (by omega) cb2; exact Fin.ext (by omega)
        · have := ha2 (by omega) ca2; have := hb3 (by omega); omega
        · have := ha3 (by omega); have := hb2 (by omega) cb2; omega
        · have := ha3 (by omega); have := hb3 (by omega); exact Fin.ext (by omega)
  have hDmem : ∀ k : Fin L, D k ∈ H := fun k => by
    by_cases hk0 : k.val = 0
    · dsimp only [D]; rw [dite_eq_left hk0]; exact hxH
    · obtain ⟨r, hr, _, _, _⟩ := hD_idx k hk0; rw [hr]; exact hCmem r
  have hDadj : ∀ k : Fin L, G.Adj (D k) (D ⟨(k.val + 1) % L, Nat.mod_lt _ (by omega)⟩) := by
    intro k
    have hkL := k.isLt
    let kn : Fin L := ⟨(k.val + 1) % L, Nat.mod_lt _ (by omega)⟩
    change G.Adj (D k) (D kn)
    by_cases hk0 : k.val = 0
    · have hkn : kn.val = 1 := by dsimp only [kn]; rw [hk0]; exact Nat.mod_eq_of_lt (by omega)
      have h1 : D k = x := by dsimp only [D]; rw [dite_eq_left hk0]
      have h2 : D kn = C ⟨0, by decide⟩ := by dsimp only [D]; rw [dite_eq_right (by omega), dite_eq_left hkn]
      rw [h1, h2]; exact hx0
    · by_cases hk1 : k.val = 1
      · have hkn : kn.val = 2 := by dsimp only [kn]; rw [hk1]; exact Nat.mod_eq_of_lt (by omega)
        have h1 : D k = C ⟨0, by decide⟩ := by dsimp only [D]; rw [dite_eq_right hk0, dite_eq_left hk1]
        obtain ⟨r, hr, _, h2', _⟩ := hD_idx kn (by omega)
        have hrv : r.val = 10 := by have := h2' (by omega) (by omega); omega
        have hrEq : r = ⟨10, by decide⟩ := Fin.ext hrv
        rw [h1, hr, hrEq]; exact (hCadj ⟨10, by decide⟩).symm
      · by_cases hlast : k.val + 1 = L
        · have hkn : kn.val = 0 := by dsimp only [kn]; rw [hlast, Nat.mod_self]
          obtain ⟨r, hr, _, _, h3'⟩ := hD_idx k hk0
          have hrv : r.val = d := by have := h3' (by omega); omega
          have hrEq : r = ⟨d, by omega⟩ := Fin.ext hrv
          have h2 : D kn = x := by dsimp only [D]; rw [dite_eq_left hkn]
          rw [hr, hrEq, h2]; exact hxd.symm
        · have hkn : kn.val = k.val + 1 := by dsimp only [kn]; exact Nat.mod_eq_of_lt (by omega)
          by_cases hlt1 : k.val + 1 < m
          · obtain ⟨r1, hr1, _, h2a, _⟩ := hD_idx k hk0
            obtain ⟨r2, hr2, _, h2b, _⟩ := hD_idx kn (by omega)
            rw [hr1, hr2]
            have hv1 := h2a (by omega) (by omega)
            have hv2 := h2b (by omega) (by omega)
            have hstep := (hCadj r2).symm
            convert hstep using 2 <;> (apply Fin.ext; dsimp only; omega)
          · by_cases hkm : k.val < m
            · obtain ⟨r1, hr1, _, h2a, _⟩ := hD_idx k hk0
              obtain ⟨r2, hr2, _, _, h3b⟩ := hD_idx kn (by omega)
              rw [hr1, hr2]
              have hv1 : r1.val = d + j := by have := h2a (by omega) hkm; omega
              have hv2 : r2.val = i := by have := h3b (by omega); omega
              rw [show r1 = ⟨d + j, hdj⟩ from Fin.ext hv1, show r2 = ⟨i, by omega⟩ from Fin.ext hv2]
              exact hlink.symm
            · obtain ⟨r1, hr1, _, _, h3a⟩ := hD_idx k hk0
              obtain ⟨r2, hr2, _, _, h3b⟩ := hD_idx kn (by omega)
              rw [hr1, hr2]
              have hv1 := h3a (by omega)
              have hv2 := h3b (by omega)
              have hstep := hCadj r1
              convert hstep using 2 <;> (apply Fin.ext; dsimp only; omega)
  have hxD : x ∈ univ.image D := mem_image.mpr ⟨⟨0, by omega⟩, mem_univ _, by dsimp only [D]; rfl⟩
  exact core11_contra_of_cycle_with_ext ctx hdel4 hPmin hP11 hLlo hDinj hDmem hDadj hxNP hxD

/-- Rotated forward prefix-exchange forbidden chord on `C'`. -/
private lemma core11_forb_fwd [DecidableEq V]
    {R B G : SimpleGraph V} [DecidableRel R.Adj] [DecidableRel B.Adj] [DecidableRel G.Adj]
    {A1 A2 A3 H P : Finset V} {Small : V → Finset V}
    (ctx : T874ShortCtx R B G A1 A2 A3 H Small)
    (hdel4 : IsDegDeletion G H P 4) (hPmin : ∀ v ∈ P, 5 ≤ degIn G P v) (hP11 : P.card = 11)
    {C' : Fin 11 → V} (hRinj : Function.Injective C') (hRmem : ∀ i, C' i ∈ H)
    (hRadj : ∀ i : Fin 11, G.Adj (C' i) (C' ⟨(i.val + 1) % 11, Nat.mod_lt _ (by decide)⟩))
    (hC'img : univ.image C' = P)
    {x : V} (hxH : x ∈ H) (hxNP : x ∉ P)
    (p q u v : Fin 11) (hxp : G.Adj x (C' p)) (hxq : G.Adj x (C' q)) (hpq : p ≠ q)
    (hiu : 1 ≤ cycFwd 11 p u) (hiq : cycFwd 11 p u < cycFwd 11 p q)
    (hjv : 1 ≤ cycFwd 11 q v) (hjp : cycFwd 11 q v < cycFwd 11 q p)
    (hsum : cycFwd 11 p u + cycFwd 11 q v ≤ 3) : ¬ G.Adj (C' u) (C' v) := by
  intro huv
  obtain ⟨h1inj, h1mem, h1adj, h1img⟩ := core11_cycle_rotate hRinj hRmem hRadj p.val
  let C1 : Fin 11 → V := fun k => C' ⟨(p.val + k.val) % 11, Nat.mod_lt _ (by decide)⟩
  have hadd := cycFwd_add_rev hpq
  have hpos_d := cycFwd_pos_and_lt hpq
  have hd0 : C1 ⟨0, by decide⟩ = C' p := by dsimp only [C1]; congr 1; apply Fin.ext; simp [Nat.mod_eq_of_lt p.isLt]
  have hdd : C1 ⟨cycFwd 11 p q, hpos_d.2⟩ = C' q := by
    dsimp only [C1]; congr 1; apply Fin.ext; exact cycFwd_step p q
  have hdi : C1 ⟨cycFwd 11 p u, by omega⟩ = C' u := by
    dsimp only [C1]; congr 1; apply Fin.ext; exact cycFwd_step p u
  have hdj : C1 ⟨cycFwd 11 p q + cycFwd 11 q v, by omega⟩ = C' v := by
    dsimp only [C1]; congr 1; apply Fin.ext
    have h1 := cycFwd_step p q; have h2 := cycFwd_step q v
    dsimp only; rw [← Nat.add_assoc, Nat.add_mod, h1, Nat.add_mod_mod, h2]
  exact core11_no_prefix_link ctx hdel4 hPmin hP11 (C := C1) h1inj h1mem h1adj (h1img.trans hC'img)
    hxH hxNP (by omega) (by omega) hiu hiq hjv (by omega) hsum
    (hd0.symm ▸ hxp) (hdd.symm ▸ hxq) (hdi.symm ▸ hdj.symm ▸ huv)

/-- Reversed-and-rotated prefix-exchange forbidden chord on `C'`. -/
private lemma core11_forb_rev [DecidableEq V]
    {R B G : SimpleGraph V} [DecidableRel R.Adj] [DecidableRel B.Adj] [DecidableRel G.Adj]
    {A1 A2 A3 H P : Finset V} {Small : V → Finset V}
    (ctx : T874ShortCtx R B G A1 A2 A3 H Small)
    (hdel4 : IsDegDeletion G H P 4) (hPmin : ∀ v ∈ P, 5 ≤ degIn G P v) (hP11 : P.card = 11)
    {C' : Fin 11 → V} (hRinj : Function.Injective C') (hRmem : ∀ i, C' i ∈ H)
    (hRadj : ∀ i : Fin 11, G.Adj (C' i) (C' ⟨(i.val + 1) % 11, Nat.mod_lt _ (by decide)⟩))
    (hC'img : univ.image C' = P)
    {x : V} (hxH : x ∈ H) (hxNP : x ∉ P)
    (p q u v : Fin 11) (hxp : G.Adj x (C' p)) (hxq : G.Adj x (C' q)) (hpq : p ≠ q)
    (hiu : 1 ≤ cycFwd 11 u p) (hiq : cycFwd 11 u p < cycFwd 11 q p)
    (hjv : 1 ≤ cycFwd 11 v q) (hjp : cycFwd 11 v q < cycFwd 11 p q)
    (hsum : cycFwd 11 u p + cycFwd 11 v q ≤ 3) : ¬ G.Adj (C' u) (C' v) := by
  intro huv
  obtain ⟨hVinj, hVmem, hVadj, hVimg⟩ := core11_cycle_reverse hRinj hRmem hRadj
  let Cv : Fin 11 → V := fun k => C' ⟨(11 - k.val) % 11, Nat.mod_lt _ (by decide)⟩
  let revIdx : Fin 11 → Fin 11 := fun k => ⟨(11 - k.val) % 11, Nat.mod_lt _ (by decide)⟩
  have hrev_val : ∀ k : Fin 11, Cv (revIdx k) = C' k := fun k => by
    dsimp only [Cv, revIdx]; congr 1; apply Fin.ext; dsimp only; have hk := k.isLt; omega
  have hrev_fwd : ∀ a b : Fin 11, cycFwd 11 (revIdx a) (revIdx b) = cycFwd 11 b a := fun a b => by
    dsimp only [revIdx, cycFwd]; have ha := a.isLt; have hb := b.isLt; omega
  have hpq' : revIdx p ≠ revIdx q := fun h => hpq (by
    have hv := congrArg Fin.val h; dsimp only [revIdx] at hv
    have hp := p.isLt; have hq := q.isLt; exact Fin.ext (by omega))
  exact core11_forb_fwd ctx hdel4 hPmin hP11 (C' := Cv) hVinj hVmem hVadj (hVimg.trans hC'img) hxH hxNP
    (revIdx p) (revIdx q) (revIdx u) (revIdx v)
    (by rw [hrev_val]; exact hxp) (by rw [hrev_val]; exact hxq) hpq'
    (by rw [hrev_fwd]; exact hiu) (by rw [hrev_fwd, hrev_fwd]; exact hiq)
    (by rw [hrev_fwd]; exact hjv) (by rw [hrev_fwd, hrev_fwd]; exact hjp)
    (by rw [hrev_fwd, hrev_fwd]; exact hsum)
    (by rw [hrev_val, hrev_val]; exact huv)

/-! ## Step 1: Exterior Vertex Sees at Most 2 Core Vertices -/

/-- Any two contacts of `x ∈ H \ P` on the 11-cycle `C` have cyclic distance `≥ 3`. -/
private lemma core11_ext_contacts_dist_ge3 [DecidableEq V]
    {R B G : SimpleGraph V} [DecidableRel R.Adj] [DecidableRel B.Adj] [DecidableRel G.Adj]
    {A1 A2 A3 H P : Finset V} {Small : V → Finset V}
    (ctx : T874ShortCtx R B G A1 A2 A3 H Small)
    (hdel4 : IsDegDeletion G H P 4) (hPmin : ∀ v ∈ P, 5 ≤ degIn G P v) (hP11 : P.card = 11)
    {C : Fin 11 → V} (hCinj : Function.Injective C) (hCmem : ∀ i, C i ∈ H)
    (hCadj : ∀ i : Fin 11, G.Adj (C i) (C ⟨(i.val + 1) % 11, Nat.mod_lt _ (by decide)⟩))
    (hCimg : univ.image C = P)
    {x : V} (hxH : x ∈ H) (hxNP : x ∉ P)
    {a b : Fin 11} (hab : a ≠ b) (hxa : G.Adj x (C a)) (hxb : G.Adj x (C b)) :
    3 ≤ cycDist 11 a b := by
  by_contra hlt
  have h1 : 1 ≤ cycDist 11 a b := cycDist_pos_of_ne hab
  have hcases : cycFwd 11 a b = 1 ∨ cycFwd 11 b a = 1 ∨ cycFwd 11 a b = 2 ∨ cycFwd 11 b a = 2 := by
    unfold cycDist at hlt h1; omega
  have hno_gap1 : ∀ (u v : Fin 11), cycFwd 11 u v = 1 → G.Adj x (C u) → G.Adj x (C v) → False := by
    intro u v hf hxu hxv
    obtain ⟨hRinj, hRmem, hRadj, hRimg⟩ := core11_cycle_rotate hCinj hCmem hCadj u.val
    let C' : Fin 11 → V := fun i => C ⟨(u.val + i.val) % 11, Nat.mod_lt _ (by decide)⟩
    have hxNC' : ∀ r : Fin 11, x ≠ C' r := fun r h => hxNP (by
      rw [← hCimg, ← hRimg, h]; exact mem_image_of_mem C' (mem_univ r))
    have h0 : C' ⟨0, by decide⟩ = C u := by dsimp only [C']; congr 1; apply Fin.ext; simp [Nat.mod_eq_of_lt u.isLt]
    have h1' : C' ⟨1, by decide⟩ = C v := by
      dsimp only [C']; congr 1; apply Fin.ext; have := cycFwd_step u v; rw [hf] at this; exact this
    let D : Fin 12 → V := fun k =>
      if h0' : k.val = 0 then C' ⟨0, by decide⟩
      else if h1'' : k.val = 1 then x
      else C' ⟨k.val - 1, by have := k.isLt; omega⟩
    have hDinj : Function.Injective D := by
      intro i j hEq
      have hiL := i.isLt; have hjL := j.isLt
      by_cases hi1 : i.val = 1 <;> by_cases hj1 : j.val = 1
      · exact Fin.ext (hi1.trans hj1.symm)
      · exfalso
        have hdi : D i = x := by dsimp only [D]; rw [dite_eq_right (by omega), dite_eq_left hi1]
        have hdj : ∃ r : Fin 11, D j = C' r := by
          dsimp only [D]; by_cases hj0 : j.val = 0
          · rw [dite_eq_left hj0]; exact ⟨_, rfl⟩
          · rw [dite_eq_right hj0, dite_eq_right hj1]; exact ⟨_, rfl⟩
        obtain ⟨r, hr⟩ := hdj; exact hxNC' r (hdi.symm.trans (hEq.trans hr))
      · exfalso
        have hdj : D j = x := by dsimp only [D]; rw [dite_eq_right (by omega), dite_eq_left hj1]
        have hdi : ∃ r : Fin 11, D i = C' r := by
          dsimp only [D]; by_cases hi0 : i.val = 0
          · rw [dite_eq_left hi0]; exact ⟨_, rfl⟩
          · rw [dite_eq_right hi0, dite_eq_right hi1]; exact ⟨_, rfl⟩
        obtain ⟨r, hr⟩ := hdi; exact hxNC' r (hdj.symm.trans (hEq.symm.trans hr))
      · have hidx : ∀ k : Fin 12, k.val ≠ 1 → ∃ r : Fin 11, D k = C' r ∧
            (k.val = 0 → r.val = 0) ∧ (2 ≤ k.val → r.val = k.val - 1) := fun k hk1 => by
          dsimp only [D]; by_cases hk0 : k.val = 0
          · rw [dite_eq_left hk0]; exact ⟨⟨0, by decide⟩, rfl, fun _ => rfl, fun h => by omega⟩
          · rw [dite_eq_right hk0, dite_eq_right hk1]; exact ⟨⟨k.val - 1, by have := k.isLt; omega⟩, rfl, fun h => by omega, fun _ => rfl⟩
        obtain ⟨ri, hri, hi0, hi2⟩ := hidx i hi1
        obtain ⟨rj, hrj, hj0, hj2⟩ := hidx j hj1
        have hrv : ri.val = rj.val := congrArg Fin.val (hRinj (hri.symm.trans (hEq.trans hrj)))
        by_cases ci : i.val = 0 <;> by_cases cj : j.val = 0
        · exact Fin.ext (ci.trans cj.symm)
        · have := hi0 ci; have := hj2 (by omega); omega
        · have := hj0 cj; have := hi2 (by omega); omega
        · have := hi2 (by omega); have := hj2 (by omega); exact Fin.ext (by omega)
    have hDmem : ∀ k : Fin 12, D k ∈ H := fun k => by
      dsimp only [D]; split_ifs; exact hRmem _; exact hxH; exact hRmem _
    have hDadj : ∀ k : Fin 12, G.Adj (D k) (D ⟨(k.val + 1) % 12, Nat.mod_lt _ (by decide)⟩) := by
      intro k; have hkL := k.isLt
      let kn : Fin 12 := ⟨(k.val + 1) % 12, Nat.mod_lt _ (by decide)⟩
      change G.Adj (D k) (D kn)
      by_cases hk0 : k.val = 0
      · have hkn : kn.val = 1 := by dsimp only [kn]; rw [hk0]
        have h1a : D k = C u := by dsimp only [D]; rw [dite_eq_left hk0, h0]
        have h2a : D kn = x := by dsimp only [D]; rw [dite_eq_right (by omega), dite_eq_left hkn]
        rw [h1a, h2a]; exact hxu.symm
      · by_cases hk1 : k.val = 1
        · have hkn : kn.val = 2 := by dsimp only [kn]; rw [hk1]
          have h1a : D k = x := by dsimp only [D]; rw [dite_eq_right hk0, dite_eq_left hk1]
          have h2a : D kn = C v := by
            dsimp only [D]; rw [dite_eq_right (by omega), dite_eq_right (by omega), ← h1']
            congr 1; apply Fin.ext; dsimp only; omega
          rw [h1a, h2a]; exact hxv
        · by_cases hk11 : k.val = 11
          · have hkn : kn.val = 0 := by dsimp only [kn]; rw [hk11]
            have h1a : D k = C' ⟨10, by decide⟩ := by
              dsimp only [D]; rw [dite_eq_right hk0, dite_eq_right hk1]; congr 1; apply Fin.ext; dsimp only; omega
            have h2a : D kn = C' ⟨0, by decide⟩ := by dsimp only [D]; rw [dite_eq_left hkn]
            rw [h1a, h2a]; exact hRadj ⟨10, by decide⟩
          · have hkn : kn.val = k.val + 1 := by dsimp only [kn]; exact Nat.mod_eq_of_lt (by omega)
            have h1a : D k = C' ⟨k.val - 1, by omega⟩ := by dsimp only [D]; rw [dite_eq_right hk0, dite_eq_right hk1]
            have h2a : D kn = C' ⟨k.val, by omega⟩ := by
              dsimp only [D]; rw [dite_eq_right (by omega), dite_eq_right (by omega)]; congr 1; apply Fin.ext; dsimp only; omega
            rw [h1a, h2a]
            have hstep := hRadj ⟨k.val - 1, by omega⟩
            convert hstep using 2 <;> (apply Fin.ext; dsimp only; omega)
    exact ctx.hshortG 12 le_rfl ⟨D, hDinj, hDmem, hDadj⟩
  have hno_gap2 : ∀ (u v : Fin 11), cycFwd 11 u v = 2 → G.Adj x (C u) → G.Adj x (C v) → False := by
    intro u v hf hxu hxv
    obtain ⟨hRinj, hRmem, hRadj, hRimg⟩ := core11_cycle_rotate hCinj hCmem hCadj u.val
    let C' : Fin 11 → V := fun i => C ⟨(u.val + i.val) % 11, Nat.mod_lt _ (by decide)⟩
    have hxNC' : ∀ r : Fin 11, x ≠ C' r := fun r h => hxNP (by
      rw [← hCimg, ← hRimg, h]; exact mem_image_of_mem C' (mem_univ r))
    have h0 : C' ⟨0, by decide⟩ = C u := by dsimp only [C']; congr 1; apply Fin.ext; simp [Nat.mod_eq_of_lt u.isLt]
    have h2' : C' ⟨2, by decide⟩ = C v := by
      dsimp only [C']; congr 1; apply Fin.ext; have := cycFwd_step u v; rw [hf] at this; exact this
    let D : Fin 11 → V := fun k => if k.val = 1 then x else C' k
    have hDinj : Function.Injective D := by
      intro i j hEq
      by_cases hi1 : i.val = 1 <;> by_cases hj1 : j.val = 1
      · exact Fin.ext (hi1.trans hj1.symm)
      · dsimp only [D] at hEq; rw [ite_eq_left hi1, ite_eq_right hj1] at hEq; exact (hxNC' j hEq).elim
      · dsimp only [D] at hEq; rw [ite_eq_right hi1, ite_eq_left hj1] at hEq; exact (hxNC' i hEq.symm).elim
      · dsimp only [D] at hEq; rw [ite_eq_right hi1, ite_eq_right hj1] at hEq; exact hRinj hEq
    have hDmem : ∀ k : Fin 11, D k ∈ H := fun k => by dsimp only [D]; split_ifs; exact hxH; exact hRmem _
    have hDadj : ∀ k : Fin 11, G.Adj (D k) (D ⟨(k.val + 1) % 11, Nat.mod_lt _ (by decide)⟩) := by
      intro k; have hkL := k.isLt
      let kn : Fin 11 := ⟨(k.val + 1) % 11, Nat.mod_lt _ (by decide)⟩
      change G.Adj (D k) (D kn)
      by_cases hk0 : k.val = 0
      · have hkn : kn.val = 1 := by dsimp only [kn]; rw [hk0]
        have h1a : D k = C u := by
          dsimp only [D]; rw [ite_eq_right (by omega), ← h0]; congr 1; exact Fin.ext hk0
        have h2a : D kn = x := by dsimp only [D]; rw [ite_eq_left hkn]
        rw [h1a, h2a]; exact hxu.symm
      · by_cases hk1 : k.val = 1
        · have hkn : kn.val = 2 := by dsimp only [kn]; rw [hk1]
          have h1a : D k = x := by dsimp only [D]; rw [ite_eq_left hk1]
          have h2a : D kn = C v := by
            dsimp only [D]; rw [ite_eq_right (by omega), ← h2']; congr 1; exact Fin.ext hkn
          rw [h1a, h2a]; exact hxv
        · have hkn1 : kn.val ≠ 1 := by dsimp only [kn]; omega
          have h1a : D k = C' k := by dsimp only [D]; rw [ite_eq_right hk1]
          have h2a : D kn = C' kn := by dsimp only [D]; rw [ite_eq_right hkn1]
          rw [h1a, h2a]; exact hRadj k
    have hxD : x ∈ univ.image D := mem_image.mpr ⟨⟨1, by decide⟩, mem_univ _, by simp [D]⟩
    exact core11_contra_of_cycle_with_ext ctx hdel4 hPmin hP11 le_rfl hDinj hDmem hDadj hxNP hxD
  rcases hcases with h | h | h | h
  · exact hno_gap1 a b h hxa hxb
  · exact hno_gap1 b a h hxb hxa
  · exact hno_gap2 a b h hxa hxb
  · exact hno_gap2 b a h hxb hxa

/-- Helper: pattern `(3, 3, 5)` on an 11-core cycle with exterior contacts `0, 3, 6` gives a 12-cycle. -/
private lemma core11_no_pattern_335 [DecidableEq V]
    {R B G : SimpleGraph V} [DecidableRel R.Adj] [DecidableRel B.Adj] [DecidableRel G.Adj]
    {A1 A2 A3 H P : Finset V} {Small : V → Finset V}
    (ctx : T874ShortCtx R B G A1 A2 A3 H Small)
    (hPmin : ∀ v ∈ P, 5 ≤ degIn G P v)
    {C' : Fin 11 → V} (hRinj : Function.Injective C') (hRmem : ∀ i, C' i ∈ H)
    (hRadj : ∀ i : Fin 11, G.Adj (C' i) (C' ⟨(i.val + 1) % 11, Nat.mod_lt _ (by decide)⟩))
    (hC'img : univ.image C' = P)
    {x : V} (hxH : x ∈ H) (hxNP : x ∉ P)
    (hx0 : G.Adj x (C' ⟨0, by decide⟩)) (hx3 : G.Adj x (C' ⟨3, by decide⟩)) (_hx6 : G.Adj x (C' ⟨6, by decide⟩))
    (h1n4 : ¬ G.Adj (C' ⟨1, by decide⟩) (C' ⟨4, by decide⟩))
    (h1n5 : ¬ G.Adj (C' ⟨1, by decide⟩) (C' ⟨5, by decide⟩))
    (h1n7 : ¬ G.Adj (C' ⟨1, by decide⟩) (C' ⟨7, by decide⟩))
    (h1n8 : ¬ G.Adj (C' ⟨1, by decide⟩) (C' ⟨8, by decide⟩))
    (h1n10 : ¬ G.Adj (C' ⟨1, by decide⟩) (C' ⟨10, by decide⟩))
    (h2n4 : ¬ G.Adj (C' ⟨2, by decide⟩) (C' ⟨4, by decide⟩))
    (h2n5 : ¬ G.Adj (C' ⟨2, by decide⟩) (C' ⟨5, by decide⟩))
    (h2n7 : ¬ G.Adj (C' ⟨2, by decide⟩) (C' ⟨7, by decide⟩))
    (h2n9 : ¬ G.Adj (C' ⟨2, by decide⟩) (C' ⟨9, by decide⟩))
    (h2n10 : ¬ G.Adj (C' ⟨2, by decide⟩) (C' ⟨10, by decide⟩)) :
    False := by
  have h1_9 : G.Adj (C' ⟨1, by decide⟩) (C' ⟨9, by decide⟩) := by
    by_contra h1n9
    have hsub : P.filter (G.Adj (C' ⟨1, by decide⟩)) ⊆
        ({⟨0, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨6, by decide⟩} : Finset (Fin 11)).image C' := by
      intro z hz; obtain ⟨hzP, hadj⟩ := mem_filter.mp hz
      obtain ⟨⟨kv, hkv⟩, _, rfl⟩ := mem_image.mp (hC'img.symm ▸ hzP)
      interval_cases kv
      · exact mem_image_of_mem C' (by simp)
      · exact (G.loopless.irrefl _ hadj).elim
      · exact mem_image_of_mem C' (by simp)
      · exact mem_image_of_mem C' (by simp)
      · exact (h1n4 hadj).elim
      · exact (h1n5 hadj).elim
      · exact mem_image_of_mem C' (by simp)
      · exact (h1n7 hadj).elim
      · exact (h1n8 hadj).elim
      · exact (h1n9 hadj).elim
      · exact (h1n10 hadj).elim
    have hle : degIn G P (C' ⟨1, by decide⟩) ≤ 4 :=
      (card_le_card hsub).trans (card_image_le.trans (by decide))
    have h5 := hPmin (C' ⟨1, by decide⟩) (hC'img ▸ mem_image_of_mem C' (mem_univ _))
    omega
  have h2_8 : G.Adj (C' ⟨2, by decide⟩) (C' ⟨8, by decide⟩) := by
    by_contra h2n8
    have hsub : P.filter (G.Adj (C' ⟨2, by decide⟩)) ⊆
        ({⟨0, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩, ⟨6, by decide⟩} : Finset (Fin 11)).image C' := by
      intro z hz; obtain ⟨hzP, hadj⟩ := mem_filter.mp hz
      obtain ⟨⟨kv, hkv⟩, _, rfl⟩ := mem_image.mp (hC'img.symm ▸ hzP)
      interval_cases kv
      · exact mem_image_of_mem C' (by simp)
      · exact mem_image_of_mem C' (by simp)
      · exact (G.loopless.irrefl _ hadj).elim
      · exact mem_image_of_mem C' (by simp)
      · exact (h2n4 hadj).elim
      · exact (h2n5 hadj).elim
      · exact mem_image_of_mem C' (by simp)
      · exact (h2n7 hadj).elim
      · exact (h2n8 hadj).elim
      · exact (h2n9 hadj).elim
      · exact (h2n10 hadj).elim
    have hle : degIn G P (C' ⟨2, by decide⟩) ≤ 4 :=
      (card_le_card hsub).trans (card_image_le.trans (by decide))
    have h5 := hPmin (C' ⟨2, by decide⟩) (hC'img ▸ mem_image_of_mem C' (mem_univ _))
    omega
  -- Explicit 12-cycle: `[x, C' 0, C' 10, C' 9, C' 1, C' 2, C' 8, C' 7, C' 6, C' 5, C' 4, C' 3]`!
  let perm : Fin 11 → Fin 11 := fun i =>
    match i.val with
    | 0 => ⟨0, by decide⟩ | 1 => ⟨10, by decide⟩ | 2 => ⟨9, by decide⟩
    | 3 => ⟨1, by decide⟩ | 4 => ⟨2, by decide⟩  | 5 => ⟨8, by decide⟩
    | 6 => ⟨7, by decide⟩ | 7 => ⟨6, by decide⟩  | 8 => ⟨5, by decide⟩
    | 9 => ⟨4, by decide⟩ | _ => ⟨3, by decide⟩
  have hperm_inj : Function.Injective perm := by decide
  let D : Fin 12 → V := fun k => if h : k.val = 0 then x else C' (perm ⟨k.val - 1, by omega⟩)
  have hDinj : Function.Injective D := by
    intro i j hEq
    have hxNC' : ∀ q : Fin 11, x ≠ C' q := fun q h => hxNP (hC'img ▸ h ▸ mem_image_of_mem C' (mem_univ q))
    by_cases hi0 : i.val = 0 <;> by_cases hj0 : j.val = 0
    · exact Fin.ext (hi0.trans hj0.symm)
    · dsimp only [D] at hEq; rw [dite_eq_left hi0, dite_eq_right hj0] at hEq; exact (hxNC' _ hEq).elim
    · dsimp only [D] at hEq; rw [dite_eq_right hi0, dite_eq_left hj0] at hEq; exact (hxNC' _ hEq.symm).elim
    · dsimp only [D] at hEq; rw [dite_eq_right hi0, dite_eq_right hj0] at hEq
      have h1 := congrArg Fin.val (hperm_inj (hRinj hEq)); dsimp only at h1; exact Fin.ext (by omega)
  have hDmem : ∀ k : Fin 12, D k ∈ H := fun k => by dsimp only [D]; split_ifs; exact hxH; exact hRmem _
  have hDadj : ∀ k : Fin 12, G.Adj (D k) (D ⟨(k.val + 1) % 12, Nat.mod_lt _ (by decide)⟩) := by
    intro ⟨kv, hkv⟩
    interval_cases kv
    · simp only [D, perm, ↓reduceDIte]; exact hx0
    · simp only [D, perm]; exact (hRadj ⟨10, by decide⟩).symm
    · simp only [D, perm]; exact (hRadj ⟨9, by decide⟩).symm
    · simp only [D, perm]; exact h1_9.symm
    · simp only [D, perm]; exact hRadj ⟨1, by decide⟩
    · simp only [D, perm]; exact h2_8
    · simp only [D, perm]; exact (hRadj ⟨7, by decide⟩).symm
    · simp only [D, perm]; exact (hRadj ⟨6, by decide⟩).symm
    · simp only [D, perm]; exact (hRadj ⟨5, by decide⟩).symm
    · simp only [D, perm]; exact (hRadj ⟨4, by decide⟩).symm
    · simp only [D, perm]; exact (hRadj ⟨3, by decide⟩).symm
    · simp only [D, perm, ↓reduceDIte]; exact hx3.symm
  exact ctx.hshortG 12 le_rfl ⟨D, hDinj, hDmem, hDadj⟩

/-- Every exterior vertex `x ∈ H \ P` has at most `2` neighbors in `P`. -/
private lemma core11_ext_deg_le_two [DecidableEq V]
    {R B G : SimpleGraph V} [DecidableRel R.Adj] [DecidableRel B.Adj] [DecidableRel G.Adj]
    {A1 A2 A3 H P : Finset V} {Small : V → Finset V}
    (ctx : T874ShortCtx R B G A1 A2 A3 H Small)
    (hdel4 : IsDegDeletion G H P 4) (hPmin : ∀ v ∈ P, 5 ≤ degIn G P v) (hP11 : P.card = 11)
    {C : Fin 11 → V} (hCinj : Function.Injective C) (hCmem : ∀ i, C i ∈ H)
    (hCadj : ∀ i : Fin 11, G.Adj (C i) (C ⟨(i.val + 1) % 11, Nat.mod_lt _ (by decide)⟩))
    (hCimg : univ.image C = P)
    {x : V} (hxH : x ∈ H) (hxNP : x ∉ P) :
    degIn G P x ≤ 2 := by
  by_contra hgt
  let M : Finset (Fin 11) := univ.filter fun i => G.Adj x (C i)
  have hMcard : 3 ≤ M.card := by
    have hEq : P.filter (G.Adj x) = M.image C := by
      ext z; simp only [M, mem_filter, mem_image, mem_univ, true_and]
      constructor
      · intro ⟨hzP, hadj⟩; obtain ⟨i, _, rfl⟩ := mem_image.mp (hCimg.symm ▸ hzP); exact ⟨i, hadj, rfl⟩
      · rintro ⟨i, hadj, rfl⟩; exact ⟨hCimg ▸ mem_image_of_mem C (mem_univ i), hadj⟩
    unfold degIn at hgt; rw [hEq, card_image_of_injective _ hCinj] at hgt; omega
  have hMdist : ∀ i ∈ M, ∀ j ∈ M, i ≠ j → 3 ≤ cycDist 11 i j := fun i hi j hj hij =>
    core11_ext_contacts_dist_ge3 ctx hdel4 hPmin hP11 hCinj hCmem hCadj hCimg hxH hxNP hij
      (mem_filter.mp hi).2 (mem_filter.mp hj).2
  obtain ⟨u1, hu1⟩ := card_pos.mp (by omega : 0 < M.card)
  obtain ⟨u2, hu2⟩ := card_pos.mp (by rw [card_erase_of_mem hu1]; omega : 0 < (M.erase u1).card)
  obtain ⟨u3, hu3⟩ := card_pos.mp (by
    rw [card_erase_of_mem hu2, card_erase_of_mem hu1]; omega : 0 < ((M.erase u1).erase u2).card)
  have hu2M := (mem_erase.mp hu2).2; have hu12 : u1 ≠ u2 := (mem_erase.mp hu2).1.symm
  have hu3M := (mem_erase.mp (mem_erase.mp hu3).2).2
  have hu13 : u1 ≠ u3 := (mem_erase.mp (mem_erase.mp hu3).2).1.symm
  have hu23 : u2 ≠ u3 := (mem_erase.mp hu3).1.symm
  have hsort3 : ∃ a b c' : Fin 11, a ∈ M ∧ b ∈ M ∧ c' ∈ M ∧ a.val < b.val ∧ b.val < c'.val := by
    have hlt_or : ∀ p q : Fin 11, p ≠ q → p.val < q.val ∨ q.val < p.val := fun p q h => by
      have : p.val ≠ q.val := fun hv => h (Fin.ext hv); omega
    rcases hlt_or u1 u2 hu12 with h12 | h21 <;> rcases hlt_or u1 u3 hu13 with h13 | h31 <;>
      rcases hlt_or u2 u3 hu23 with h23 | h32
    · exact ⟨u1, u2, u3, hu1, hu2M, hu3M, h12, h23⟩
    · exact ⟨u1, u3, u2, hu1, hu3M, hu2M, h13, h32⟩
    · omega
    · exact ⟨u3, u1, u2, hu3M, hu1, hu2M, h31, h12⟩
    · exact ⟨u2, u1, u3, hu2M, hu1, hu3M, h21, h13⟩
    · omega
    · exact ⟨u2, u3, u1, hu2M, hu3M, hu1, h23, h31⟩
    · exact ⟨u3, u2, u1, hu3M, hu2M, hu1, h32, h21⟩
  obtain ⟨a, b, c', haM, hbM, hcM, hab, hbc⟩ := hsort3
  have hg1 : 3 ≤ b.val - a.val := by
    have := hMdist a haM b hbM (fun h => by omega)
    unfold cycDist at this; rw [cycFwd_eq_sub_of_le (by omega)] at this; omega
  have hg2 : 3 ≤ c'.val - b.val := by
    have := hMdist b hbM c' hcM (fun h => by omega)
    unfold cycDist at this; rw [cycFwd_eq_sub_of_le (by omega)] at this; omega
  have hg3 : 3 ≤ 11 + a.val - c'.val := by
    have := hMdist c' hcM a haM (fun h => by omega)
    unfold cycDist at this; rw [cycFwd_eq_of_gt (by omega)] at this; omega
  -- Gaps `(g1, g2, g3) ≥ 3` summing to `11` are a permutation of `(3, 3, 5)` or `(3, 4, 4)`.
  -- Rotating to the start of the first `3`-gap yields contacts `(0, 3, 6)` or `(0, 3, 7)`!
  have hrot_case : ∃ r : ℕ,
      let C' : Fin 11 → V := fun i => C ⟨(r + i.val) % 11, Nat.mod_lt _ (by decide)⟩
      G.Adj x (C' ⟨0, by decide⟩) ∧ G.Adj x (C' ⟨3, by decide⟩) ∧
        (G.Adj x (C' ⟨7, by decide⟩) ∨ G.Adj x (C' ⟨6, by decide⟩)) := by
    have hga := (mem_filter.mp haM).2
    have hgb := (mem_filter.mp hbM).2
    have hgc := (mem_filter.mp hcM).2
    have haL := a.isLt; have hbL := b.isLt; have hcL := c'.isLt
    by_cases h12 : b.val - a.val = 3 ∧ c'.val - b.val = 3
    · exact ⟨a.val, by simpa [Nat.mod_eq_of_lt haL] using hga,
        by convert hgb using 2 <;> (apply Fin.ext; dsimp only; omega),
        Or.inr (by convert hgc using 2 <;> (apply Fin.ext; dsimp only; omega))⟩
    · by_cases h23 : c'.val - b.val = 3 ∧ 11 + a.val - c'.val = 3
      · exact ⟨b.val, by simpa [Nat.mod_eq_of_lt hbL] using hgb,
          by convert hgc using 2 <;> (apply Fin.ext; dsimp only; omega),
          Or.inr (by convert hga using 2 <;> (apply Fin.ext; dsimp only; omega))⟩
      · by_cases h31 : 11 + a.val - c'.val = 3 ∧ b.val - a.val = 3
        · exact ⟨c'.val, by simpa [Nat.mod_eq_of_lt hcL] using hgc,
            by convert hga using 2 <;> (apply Fin.ext; dsimp only; omega),
            Or.inr (by convert hgb using 2 <;> (apply Fin.ext; dsimp only; omega))⟩
        · -- Unique 3-gap, the other two are both `4`!
          by_cases h1 : b.val - a.val = 3
          · exact ⟨a.val, by simpa [Nat.mod_eq_of_lt haL] using hga,
              by convert hgb using 2 <;> (apply Fin.ext; dsimp only; omega),
              Or.inl (by convert hgc using 2 <;> (apply Fin.ext; dsimp only; omega))⟩
          · by_cases h2 : c'.val - b.val = 3
            · exact ⟨b.val, by simpa [Nat.mod_eq_of_lt hbL] using hgb,
                by convert hgc using 2 <;> (apply Fin.ext; dsimp only; omega),
                Or.inl (by convert hga using 2 <;> (apply Fin.ext; dsimp only; omega))⟩
            · exact ⟨c'.val, by simpa [Nat.mod_eq_of_lt hcL] using hgc,
                by convert hga using 2 <;> (apply Fin.ext; dsimp only; omega),
                Or.inl (by convert hgb using 2 <;> (apply Fin.ext; dsimp only; omega))⟩
  obtain ⟨r, hx0, hx3, hx67⟩ := hrot_case
  obtain ⟨hRinj, hRmem, hRadj, hRimg⟩ := core11_cycle_rotate hCinj hCmem hCadj r
  let C' : Fin 11 → V := fun i => C ⟨(r + i.val) % 11, Nat.mod_lt _ (by decide)⟩
  have hC'img : univ.image C' = P := hRimg.trans hCimg
  have hforb_fwd := core11_forb_fwd ctx hdel4 hPmin hP11 hRinj hRmem hRadj hC'img hxH hxNP
  have hforb_rev := core11_forb_rev ctx hdel4 hPmin hP11 hRinj hRmem hRadj hC'img hxH hxNP
  rcases hx67 with hx7 | hx6
  · have hn4 := hforb_fwd ⟨0, by decide⟩ ⟨3, by decide⟩ ⟨1, by decide⟩ ⟨4, by decide⟩ hx0 hx3 (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
    have hn5 := hforb_fwd ⟨0, by decide⟩ ⟨3, by decide⟩ ⟨1, by decide⟩ ⟨5, by decide⟩ hx0 hx3 (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
    have hn6 := hforb_rev ⟨3, by decide⟩ ⟨7, by decide⟩ ⟨1, by decide⟩ ⟨6, by decide⟩ hx3 hx7 (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
    have hn8 := hforb_fwd ⟨0, by decide⟩ ⟨7, by decide⟩ ⟨1, by decide⟩ ⟨8, by decide⟩ hx0 hx7 (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
    have hn9 := hforb_fwd ⟨0, by decide⟩ ⟨7, by decide⟩ ⟨1, by decide⟩ ⟨9, by decide⟩ hx0 hx7 (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
    have hn10 := hforb_rev ⟨3, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨10, by decide⟩ hx3 hx0 (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
    have hsub : P.filter (G.Adj (C' ⟨1, by decide⟩)) ⊆
        ({⟨0, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨7, by decide⟩} : Finset (Fin 11)).image C' := by
      intro z hz; obtain ⟨hzP, hadj⟩ := mem_filter.mp hz
      obtain ⟨⟨kv, hkv⟩, _, rfl⟩ := mem_image.mp (hC'img.symm ▸ hzP)
      interval_cases kv
      · exact mem_image_of_mem C' (by simp)
      · exact (G.loopless.irrefl _ hadj).elim
      · exact mem_image_of_mem C' (by simp)
      · exact mem_image_of_mem C' (by simp)
      · exact (hn4 hadj).elim
      · exact (hn5 hadj).elim
      · exact (hn6 hadj).elim
      · exact mem_image_of_mem C' (by simp)
      · exact (hn8 hadj).elim
      · exact (hn9 hadj).elim
      · exact (hn10 hadj).elim
    have hle : degIn G P (C' ⟨1, by decide⟩) ≤ 4 :=
      (card_le_card hsub).trans (card_image_le.trans (by decide))
    have h5 := hPmin (C' ⟨1, by decide⟩) (hC'img ▸ mem_image_of_mem C' (mem_univ _))
    omega
  · exact core11_no_pattern_335 ctx hPmin hRinj hRmem hRadj hC'img hxH hxNP hx0 hx3 hx6
      (hforb_fwd ⟨0, by decide⟩ ⟨3, by decide⟩ ⟨1, by decide⟩ ⟨4, by decide⟩ hx0 hx3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (hforb_fwd ⟨0, by decide⟩ ⟨3, by decide⟩ ⟨1, by decide⟩ ⟨5, by decide⟩ hx0 hx3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (hforb_fwd ⟨0, by decide⟩ ⟨6, by decide⟩ ⟨1, by decide⟩ ⟨7, by decide⟩ hx0 hx6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (hforb_fwd ⟨0, by decide⟩ ⟨6, by decide⟩ ⟨1, by decide⟩ ⟨8, by decide⟩ hx0 hx6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (hforb_rev ⟨3, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨10, by decide⟩ hx3 hx0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (hforb_rev ⟨3, by decide⟩ ⟨6, by decide⟩ ⟨2, by decide⟩ ⟨4, by decide⟩ hx3 hx6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (hforb_rev ⟨3, by decide⟩ ⟨6, by decide⟩ ⟨2, by decide⟩ ⟨5, by decide⟩ hx3 hx6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (hforb_fwd ⟨0, by decide⟩ ⟨6, by decide⟩ ⟨2, by decide⟩ ⟨7, by decide⟩ hx0 hx6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (hforb_rev ⟨3, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨9, by decide⟩ hx3 hx0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (hforb_rev ⟨3, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨10, by decide⟩ hx3 hx0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))

/-! ## Step 2: No `C`-Ear with `≥ 3` Internal Vertices -/

/-- No `C`-ear (simple path in `H \ P` of length `≥ 3` between distinct vertices of `P`) exists. -/
private lemma core11_no_three_int_ear [DecidableEq V]
    {R B G : SimpleGraph V} [DecidableRel R.Adj] [DecidableRel B.Adj] [DecidableRel G.Adj]
    {A1 A2 A3 H P : Finset V} {Small : V → Finset V}
    (ctx : T874ShortCtx R B G A1 A2 A3 H Small)
    (hdel4 : IsDegDeletion G H P 4) (hPmin : ∀ v ∈ P, 5 ≤ degIn G P v) (hP11 : P.card = 11)
    {C : Fin 11 → V} (hCinj : Function.Injective C) (hCmem : ∀ i, C i ∈ H)
    (hCadj : ∀ i : Fin 11, G.Adj (C i) (C ⟨(i.val + 1) % 11, Nat.mod_lt _ (by decide)⟩))
    (hCimg : univ.image C = P)
    {L : List V} (hLsp : IsSimplePath G L) (hLsub : ∀ z ∈ L, z ∈ H \ P) (hL3 : 3 ≤ L.length)
    (hLne : L ≠ []) {w1 w2 : V} (hw1 : w1 ∈ P) (hw2 : w2 ∈ P) (hw12 : w1 ≠ w2)
    (h1adj : G.Adj w1 (L.head hLne)) (h2adj : G.Adj w2 (L.getLast hLne)) :
    False := by
  obtain ⟨i1, _, rfl⟩ := mem_image.mp (hCimg.symm ▸ hw1)
  obtain ⟨i2, _, rfl⟩ := mem_image.mp (hCimg.symm ▸ hw2)
  have hi12 : i1 ≠ i2 := fun h => hw12 (congrArg C h)
  let P1 := C i1 :: (L ++ [C i2])
  have hnotC : ∀ z ∈ L, ∀ r : Fin 11, z ≠ C r := fun z hz r h =>
    (mem_sdiff.mp (hLsub z hz)).2 (hCimg ▸ h ▸ mem_image_of_mem C (mem_univ r))
  have hP1nd : P1.Nodup := by
    refine List.nodup_cons.mpr ⟨?_, List.nodup_append.mpr ⟨hLsp.1, List.nodup_singleton _, fun a ha b hb hEq => by
      subst hEq; rw [List.mem_singleton.mp hb] at ha; exact hnotC _ ha i2 rfl⟩⟩
    intro hmem
    rcases List.mem_append.mp hmem with hL | h2
    · exact hnotC _ hL i1 rfl
    · exact hw12 (List.mem_singleton.mp h2)
  have hP1ch : P1.IsChain G.Adj := by
    have hL2 : (L ++ [C i2]).IsChain G.Adj := by
      rw [List.isChain_append]
      refine ⟨hLsp.2, List.isChain_singleton _, fun a ha b hb => ?_⟩
      rw [List.getLast?_eq_some_getLast hLne] at ha; cases ha
      simp at hb; subst hb; exact h2adj.symm
    refine List.isChain_cons.mpr ⟨fun y hy => ?_, hL2⟩
    rw [List.head?_append, List.head?_eq_some_head hLne, Option.some_or] at hy; cases hy
    exact h1adj
  have hP1mem : ∀ z ∈ P1, z ∈ H := fun z hz => by
    simp only [P1, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | hL | rfl
    · exact hCmem i1
    · exact (mem_sdiff.mp (hLsub z hL)).1
    · exact hCmem i2
  have hP1ne : P1 ≠ [] := List.cons_ne_nil _ _
  have hP1hd : P1.head hP1ne = C i1 := rfl
  have hP1last : P1.getLast hP1ne = C i2 := by simp [P1]
  have hP1len_eq : P1.length = L.length + 2 := by simp [P1]
  have hP1int : ∀ k : Fin P1.length, 0 < k.val → k.val + 1 < P1.length → ∀ r : Fin 11, P1[k] ≠ C r := by
    rintro ⟨kv, hkv⟩ hk0 hkl r
    dsimp only at hk0 hkl
    cases kv with
    | zero => omega
    | succ m =>
      have hmlt : m < L.length := by rw [hP1len_eq] at hkl; omega
      change (C i1 :: (L ++ [C i2]))[m + 1] ≠ C r
      rw [List.getElem_cons_succ, List.getElem_append_left hmlt]
      exact hnotC _ (List.getElem_mem hmlt) r
  have hmax : ∀ M, 11 < M → ¬ HasCycleIn G H M := fun M hM => ctx.hshortG M (by omega)
  have hear := ear_length_le_cycDist (by decide) hCinj hCmem hCadj hmax hi12
    ⟨hP1nd, hP1ch⟩ hP1mem (by omega) hP1ne hP1hd hP1last hP1int
  have h2d := two_mul_cycDist_le i1 i2
  have hstrict : P1.length - 1 < cycDist 11 i1 i2 := by
    by_contra hge
    have heq_d : P1.length - 1 = cycDist 11 i1 i2 := by omega
    have hadd := cycFwd_add_rev hi12
    have hlong : ∃ A : List V, IsSimplePath G A ∧ (∀ z ∈ A, z ∈ H) ∧
        A.length = 11 - cycDist 11 i1 i2 + 1 ∧
        (∃ hA : A ≠ [], A.head hA = C i1 ∧ A.getLast hA = C i2) ∧
        ∀ z ∈ A, z ∈ P := by
      by_cases hle : cycFwd 11 i1 i2 ≤ cycFwd 11 i2 i1
      · obtain ⟨hAsp, hAmem, hAlen, ⟨hAne, hAhd, hAlast⟩, _⟩ :=
          cycle_arc_simplePath (by decide) hCinj hCmem hCadj hi12.symm
        let A := ((List.range (cycFwd 11 i2 i1 + 1)).map
          (fun k => C ⟨(i2.val + k) % 11, Nat.mod_lt _ (by decide)⟩)).reverse
        have hAne' : A ≠ [] := List.reverse_ne_nil_iff.mpr hAne
        refine ⟨A, hAsp.reverse, fun z hz => hAmem z (List.mem_reverse.mp hz), ?_,
          ⟨hAne', by rw [List.head_reverse, hAlast], by rw [List.getLast_reverse, hAhd]⟩, fun z hz => ?_⟩
        · dsimp only [A]; rw [List.length_reverse, hAlen]; unfold cycDist; omega
        · obtain ⟨k, _, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hz)
          exact hCimg ▸ mem_image_of_mem C (mem_univ _)
      · obtain ⟨hAsp, hAmem, hAlen, ⟨hAne, hAhd, hAlast⟩, _⟩ :=
          cycle_arc_simplePath (by decide) hCinj hCmem hCadj hi12
        let A := (List.range (cycFwd 11 i1 i2 + 1)).map
          (fun k => C ⟨(i1.val + k) % 11, Nat.mod_lt _ (by decide)⟩)
        refine ⟨A, hAsp, hAmem, ?_, ⟨hAne, hAhd, hAlast⟩, fun z hz => ?_⟩
        · rw [hAlen]; unfold cycDist; omega
        · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hz
          exact hCimg ▸ mem_image_of_mem C (mem_univ _)
    obtain ⟨A, hAsp, hAmem, hAlen, ⟨hAne, hAhd, hAlast⟩, hAsubP⟩ := hlong
    have hdisj : ∀ z ∈ P1, z ∈ A → z = P1.head hP1ne ∨ z = P1.getLast hP1ne := by
      intro z hz1 hzA
      simp only [P1, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hz1
      rcases hz1 with rfl | hL | rfl
      · exact Or.inl rfl
      · exact ((mem_sdiff.mp (hLsub z hL)).2 (hAsubP z hzA)).elim
      · exact Or.inr hP1last.symm
    obtain ⟨D, hDinj, hDmem, hDadj, hDimg⟩ := close_two_paths_to_cycle ⟨hP1nd, hP1ch⟩ hAsp
      hP1mem hAmem (by omega) (by omega) (by omega) hP1ne hAne (hP1hd.trans hAhd.symm) (hP1last.trans hAlast.symm) hdisj
    have hLh_in : L.head hLne ∈ univ.image D := by
      rw [hDimg]; exact mem_union_left _ (List.mem_toFinset.mpr (by simp [P1, List.head_mem hLne]))
    exact core11_contra_of_cycle_with_ext ctx hdel4 hPmin hP11 (by omega) hDinj hDmem hDadj
      (mem_sdiff.mp (hLsub _ (List.head_mem hLne))).2 hLh_in
  have hP1_5 : P1.length = 5 := by omega
  have hdist5 : cycDist 11 i1 i2 = 5 := by omega
  have hadd := cycFwd_add_rev hi12
  have hf1_ge5 : 5 ≤ cycFwd 11 i1 i2 := by have := cycDist_le_cycFwd i1 i2; omega
  have hf2_ge5 : 5 ≤ cycFwd 11 i2 i1 := by have := cycDist_le_cycFwd i2 i1; rw [cycDist_symm] at this; omega
  have harcs : ∃ P2 P3 : List V,
      IsSimplePath G P2 ∧ IsSimplePath G P3 ∧
      (∀ z ∈ P2, z ∈ P) ∧ (∀ z ∈ P3, z ∈ P) ∧
      P2.length = 6 ∧ P3.length = 7 ∧
      (∃ h2 : P2 ≠ [], P2.head h2 = C i1 ∧ P2.getLast h2 = C i2) ∧
      (∃ h3 : P3 ≠ [], P3.head h3 = C i1 ∧ P3.getLast h3 = C i2) ∧
      (∀ z ∈ P2, z ∈ P3 → z = C i1 ∨ z = C i2) := by
    obtain ⟨hA1sp, _, hA1len, ⟨hA1ne, hA1hd, hA1last⟩, _⟩ :=
      cycle_arc_simplePath (by decide) hCinj hCmem hCadj hi12
    obtain ⟨hA2sp, _, hA2len, ⟨hA2ne, hA2hd, hA2last⟩, _⟩ :=
      cycle_arc_simplePath (by decide) hCinj hCmem hCadj hi12.symm
    let A1 := (List.range (cycFwd 11 i1 i2 + 1)).map
      (fun k => C ⟨(i1.val + k) % 11, Nat.mod_lt _ (by decide)⟩)
    let A2 := ((List.range (cycFwd 11 i2 i1 + 1)).map
      (fun k => C ⟨(i2.val + k) % 11, Nat.mod_lt _ (by decide)⟩)).reverse
    have hA2ne' : A2 ≠ [] := List.reverse_ne_nil_iff.mpr hA2ne
    have hA1P : ∀ z ∈ A1, z ∈ P := fun z hz => by
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp hz; exact hCimg ▸ mem_image_of_mem C (mem_univ _)
    have hA2P : ∀ z ∈ A2, z ∈ P := fun z hz => by
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hz); exact hCimg ▸ mem_image_of_mem C (mem_univ _)
    have hdisjA : ∀ z ∈ A1, z ∈ A2 → z = C i1 ∨ z = C i2 := by
      intro z hz1 hz2
      obtain ⟨k1, hk1, rfl⟩ := List.mem_map.mp hz1
      obtain ⟨k2, hk2, hEq⟩ := List.mem_map.mp (List.mem_reverse.mp hz2)
      rw [List.mem_range] at hk1 hk2
      have hv := congrArg Fin.val (hCinj hEq); dsimp only at hv
      have hs1 := cycFwd_step i1 i2
      have hi1l := i1.isLt; have hi2l := i2.isLt
      by_cases h0 : k1 = 0
      · left; subst h0; congr 1; apply Fin.ext; simp [Nat.mod_eq_of_lt hi1l]
      · by_cases htop : k1 = cycFwd 11 i1 i2
        · right; subst htop; congr 1; apply Fin.ext; exact hs1
        · exfalso
          by_cases hle : i1.val ≤ i2.val
          · have hf1 := cycFwd_eq_sub_of_le hle
            have hf2 := cycFwd_eq_of_gt (by have : i1.val ≠ i2.val := fun h => hi12 (Fin.ext h); omega : i1.val < i2.val)
            omega
          · have hf1 := cycFwd_eq_of_gt (by omega : i2.val < i1.val)
            have hf2 := cycFwd_eq_sub_of_le (by omega : i2.val ≤ i1.val)
            omega
    by_cases hf5 : cycFwd 11 i1 i2 = 5
    · exact ⟨A1, A2, hA1sp, hA2sp.reverse, hA1P, hA2P, by rw [hA1len, hf5],
        by dsimp only [A2]; rw [List.length_reverse, hA2len]; omega,
        ⟨hA1ne, hA1hd, hA1last⟩, ⟨hA2ne', by rw [List.head_reverse, hA2last], by rw [List.getLast_reverse, hA2hd]⟩,
        hdisjA⟩
    · have hf6 : cycFwd 11 i1 i2 = 6 := by omega
      exact ⟨A2, A1, hA2sp.reverse, hA1sp, hA2P, hA1P,
        by dsimp only [A2]; rw [List.length_reverse, hA2len]; omega, by rw [hA1len, hf6],
        ⟨hA2ne', by rw [List.head_reverse, hA2last], by rw [List.getLast_reverse, hA2hd]⟩,
        ⟨hA1ne, hA1hd, hA1last⟩, fun z h2 h1 => hdisjA z h1 h2⟩
  obtain ⟨P2, P3, hP2sp, hP3sp, hP2P, hP3P, hP2len, hP3len, ⟨hP2ne, hP2hd, hP2last⟩, ⟨hP3ne, hP3hd, hP3last⟩, hd23⟩ := harcs
  have hP2mem : ∀ z ∈ P2, z ∈ H := fun z hz => hdel4.1 (hP2P z hz)
  have hP3mem : ∀ z ∈ P3, z ∈ H := fun z hz => hdel4.1 (hP3P z hz)
  have hd12 : ∀ z ∈ P1, z ∈ P2 → z = C i1 ∨ z = C i2 := fun z hz1 hz2 => by
    simp only [P1, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hz1
    rcases hz1 with rfl | hL | rfl
    · exact Or.inl rfl
    · exact ((mem_sdiff.mp (hLsub z hL)).2 (hP2P z hz2)).elim
    · exact Or.inr rfl
  have hd13 : ∀ z ∈ P1, z ∈ P3 → z = C i1 ∨ z = C i2 := fun z hz1 hz3 => by
    simp only [P1, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hz1
    rcases hz1 with rfl | hL | rfl
    · exact Or.inl rfl
    · exact ((mem_sdiff.mp (hLsub z hL)).2 (hP3P z hz3)).elim
    · exact Or.inr rfl
  let I1 := (P1.toFinset.erase (C i1)).erase (C i2)
  let I2 := (P2.toFinset.erase (C i1)).erase (C i2)
  let I3 := (P3.toFinset.erase (C i1)).erase (C i2)
  have hI_card : ∀ (A : List V) (hA : A.Nodup) (hne : A ≠ []),
      A.head hne = C i1 → A.getLast hne = C i2 →
      ((A.toFinset.erase (C i1)).erase (C i2)).card = A.length - 2 := fun A hA hne hhd hlast => by
    have h1 : C i1 ∈ A.toFinset := List.mem_toFinset.mpr (hhd ▸ List.head_mem hne)
    have h2 : C i2 ∈ A.toFinset.erase (C i1) :=
      mem_erase.mpr ⟨hw12.symm, List.mem_toFinset.mpr (hlast ▸ List.getLast_mem hne)⟩
    rw [card_erase_of_mem h2, card_erase_of_mem h1, List.toFinset_card_of_nodup hA]; omega
  have hI1c : I1.card = 3 := by rw [hI_card P1 hP1nd hP1ne hP1hd hP1last, hP1_5]
  have hI2c : I2.card = 4 := by rw [hI_card P2 hP2sp.1 hP2ne hP2hd hP2last, hP2len]
  have hI3c : I3.card = 5 := by rw [hI_card P3 hP3sp.1 hP3ne hP3hd hP3last, hP3len]
  have hI_sub : ∀ (A : List V), (∀ z ∈ A, z ∈ H) →
      (A.toFinset.erase (C i1)).erase (C i2) ⊆ (H.erase (C i1)).erase (C i2) := fun A hAm z hz => by
    obtain ⟨hz2, hz1'⟩ := mem_erase.mp hz
    obtain ⟨hz1, hzA⟩ := mem_erase.mp hz1'
    exact mem_erase.mpr ⟨hz2, mem_erase.mpr ⟨hz1, hAm z (List.mem_toFinset.mp hzA)⟩⟩
  have hI_disj : ∀ (A B : List V), (∀ z ∈ A, z ∈ B → z = C i1 ∨ z = C i2) →
      Disjoint ((A.toFinset.erase (C i1)).erase (C i2)) ((B.toFinset.erase (C i1)).erase (C i2)) := fun A B hd => by
    rw [Finset.disjoint_left]; intro z hzA hzB
    obtain ⟨hz2, hz1'⟩ := mem_erase.mp hzA; obtain ⟨hz1, hzAm⟩ := mem_erase.mp hz1'
    obtain ⟨_, hzB1'⟩ := mem_erase.mp hzB; obtain ⟨_, hzBm⟩ := mem_erase.mp hzB1'
    rcases hd z (List.mem_toFinset.mp hzAm) (List.mem_toFinset.mp hzBm) with h | h
    · exact hz1 h
    · exact hz2 h
  have hI1_notP : ∀ z ∈ I1, z ∉ P := fun z hz => by
    obtain ⟨hz2, hz1'⟩ := mem_erase.mp hz; obtain ⟨hz1, hzP1⟩ := mem_erase.mp hz1'
    have hzP1' := List.mem_toFinset.mp hzP1
    simp only [P1, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hzP1'
    rcases hzP1' with rfl | hL | rfl
    · exact (hz1 rfl).elim
    · exact (mem_sdiff.mp (hLsub z hL)).2
    · exact (hz2 rfl).elim
  refine contra_of_three_separated_paths ctx (hCmem i1) (hCmem i2) hw12 (I1 := I1) (I2 := I2) (I3 := I3)
    (hI_sub P1 hP1mem) (hI_sub P2 hP2mem) (hI_sub P3 hP3mem)
    (hI_disj P1 P2 hd12) (hI_disj P1 P3 hd13) (hI_disj P2 P3 hd23)
    (Or.inl ⟨by omega, by omega, by omega⟩) ?_
  intro Q hQsp hQmem hQlen hQne hQint hpair
  have hQnuv : ∀ z ∈ Q, z ≠ C i1 ∧ z ≠ C i2 := fun z hz =>
    ⟨(mem_erase.mp (mem_erase.mp (hQmem z hz)).2).1, (mem_erase.mp (hQmem z hz)).1⟩
  have hQintP : ∀ k : Fin Q.length, 0 < k.val → k.val + 1 < Q.length →
      Q[k] ∉ P1 ∧ Q[k] ∉ P2 ∧ Q[k] ∉ P3 := fun k hk0 hkl => by
    have ⟨hn1, hn2, hn3⟩ := hQint k hk0 hkl
    have ⟨hu, hv⟩ := hQnuv Q[k] (List.getElem_mem k.isLt)
    exact ⟨fun h => hn1 (mem_erase.mpr ⟨hv, mem_erase.mpr ⟨hu, List.mem_toFinset.mpr h⟩⟩),
      fun h => hn2 (mem_erase.mpr ⟨hv, mem_erase.mpr ⟨hu, List.mem_toFinset.mpr h⟩⟩),
      fun h => hn3 (mem_erase.mpr ⟨hv, mem_erase.mpr ⟨hu, List.mem_toFinset.mpr h⟩⟩)⟩
  rcases hpair with ⟨h1, h2⟩ | ⟨h1, h3⟩ | ⟨h2, h3⟩
  · obtain ⟨M, D, hMlen, hDinj, hDmem, hDadj, _, _, _⟩ :=
      three_paths_crossing_cycle hw12 ⟨hP1nd, hP1ch⟩ hP2sp hP3sp hP1mem hP2mem hP3mem
        (by omega) (by omega) (by omega) hP1ne hP2ne hP3ne ⟨hP1hd, hP1last⟩ ⟨hP2hd, hP2last⟩ ⟨hP3hd, hP3last⟩
        hd12 hd13 hd23 hQsp hQmem hQlen hQne
        (List.mem_toFinset.mp (mem_erase.mp (mem_erase.mp h1).2).2)
        (List.mem_toFinset.mp (mem_erase.mp (mem_erase.mp h2).2).2) hQintP
    exact ctx.hshortG M (by omega) ⟨D, hDinj, hDmem, hDadj⟩
  · obtain ⟨M, D, hMlen, hDinj, hDmem, hDadj, _, hQhdD, _⟩ :=
      three_paths_crossing_cycle hw12 ⟨hP1nd, hP1ch⟩ hP3sp hP2sp hP1mem hP3mem hP2mem
        (by omega) (by omega) (by omega) hP1ne hP3ne hP2ne ⟨hP1hd, hP1last⟩ ⟨hP3hd, hP3last⟩ ⟨hP2hd, hP2last⟩
        hd13 hd12 (fun z h3' h2' => hd23 z h2' h3') hQsp hQmem hQlen hQne
        (List.mem_toFinset.mp (mem_erase.mp (mem_erase.mp h1).2).2)
        (List.mem_toFinset.mp (mem_erase.mp (mem_erase.mp h3).2).2)
        (fun k hk0 hkl => let ⟨a, b, c⟩ := hQintP k hk0 hkl; ⟨a, c, b⟩)
    exact core11_contra_of_cycle_with_ext ctx hdel4 hPmin hP11 (by omega) hDinj hDmem hDadj
      (hI1_notP _ h1) hQhdD
  · obtain ⟨M, D, hMlen, hDinj, hDmem, hDadj, hP1D, _, _⟩ :=
      three_paths_crossing_cycle hw12 hP2sp hP3sp ⟨hP1nd, hP1ch⟩ hP2mem hP3mem hP1mem
        (by omega) (by omega) (by omega) hP2ne hP3ne hP1ne ⟨hP2hd, hP2last⟩ ⟨hP3hd, hP3last⟩ ⟨hP1hd, hP1last⟩
        hd23 (fun z h2' h1' => hd12 z h1' h2') (fun z h3' h1' => hd13 z h1' h3') hQsp hQmem hQlen hQne
        (List.mem_toFinset.mp (mem_erase.mp (mem_erase.mp h2).2).2)
        (List.mem_toFinset.mp (mem_erase.mp (mem_erase.mp h3).2).2)
        (fun k hk0 hkl => let ⟨a, b, c⟩ := hQintP k hk0 hkl; ⟨b, c, a⟩)
    have hLh_P1 : L.head hLne ∈ P1 := by simp [P1, List.head_mem hLne]
    exact core11_contra_of_cycle_with_ext ctx hdel4 hPmin hP11 (by omega) hDinj hDmem hDadj
      (mem_sdiff.mp (hLsub _ (List.head_mem hLne))).2 (hP1D _ hLh_P1)

/-! ## Step 3: Exterior Red-Edge Bound (`38 ≤ edgeCountIn R P`) and Spanning Path -/

/-- Exterior actual red edges off an 11-core satisfy `≤ 5 * (H.card - 11) / 2`, so `38 ≤ edgeCountIn R P`. -/
private lemma core11_red_edges_ge38 [DecidableEq V]
    {R B G : SimpleGraph V} [DecidableRel R.Adj] [DecidableRel B.Adj] [DecidableRel G.Adj]
    {A1 A2 A3 H P : Finset V} {Small : V → Finset V}
    (ctx : T874ShortCtx R B G A1 A2 A3 H Small)
    (hdel4 : IsDegDeletion G H P 4) (hP11 : P.card = 11)
    (hdeg2 : ∀ x ∈ H \ P, degIn G P x ≤ 2)
    (hno3ear : ∀ J ∈ componentsIn G (H \ P),
      ∀ L : List V, IsSimplePath G L → (∀ x ∈ L, x ∈ J) → 3 ≤ L.length →
      ∀ hne : L ≠ [], ∀ w1 ∈ P, ∀ w2 ∈ P, G.Adj w1 (L.head hne) → G.Adj w2 (L.getLast hne) → w1 = w2) :
    38 ≤ edgeCountIn R P := by
  have hcomp_bound : ∀ J ∈ componentsIn G (H \ P),
      2 * (edgeCountIn R J + crossEdges R P J) ≤ 5 * J.card := by
    intro J hJ
    rcases port_component_classification ctx.h2cG hdel4.1 (by omega) hJ (hno3ear J hJ) with
      h1 | h2 | ⟨h3, ctr, hctrJ, w0, _, _, hstar_ind, hstar_port⟩
    · obtain ⟨v, rfl⟩ := card_eq_one.mp h1
      have hE0 : edgeCountIn R ({v} : Finset V) = 0 := by
        rw [edgeCountIn_eq_zero_iff]; intro a ha b hb hadj
        rw [mem_singleton.mp ha, mem_singleton.mp hb] at hadj; exact R.loopless.irrefl _ hadj
      have hcr : crossEdges R P {v} = degIn R P v := by rw [crossEdges_comm, crossEdges_eq_sum_degIn, sum_singleton]
      have hd := (degIn_mono_graph ctx.hRG P v).trans (hdeg2 v (componentsIn_subset hJ (mem_singleton_self v)))
      rw [hE0, hcr, card_singleton]; omega
    · obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp h2
      have hE1 : edgeCountIn R ({a, b} : Finset V) ≤ 1 := by
        have h2m := two_mul_edgeCountIn_eq_sum_degIn R ({a, b} : Finset V)
        rw [sum_pair hab] at h2m
        have hda : degIn R ({a, b} : Finset V) a ≤ 1 := by
          have hsub : ({a, b} : Finset V).filter (R.Adj a) ⊆ {b} := fun z hz => by
            rcases mem_insert.mp (mem_filter.mp hz).1 with rfl | hzb
            · exact (R.loopless.irrefl _ (mem_filter.mp hz).2).elim
            · exact hzb
          exact (card_le_card hsub).trans (by simp)
        have hdb : degIn R ({a, b} : Finset V) b ≤ 1 := by
          have hsub : ({a, b} : Finset V).filter (R.Adj b) ⊆ {a} := fun z hz => by
            rcases mem_insert.mp (mem_filter.mp hz).1 with rfl | hzb
            · exact mem_singleton_self _
            · rw [mem_singleton.mp hzb] at hz; exact (R.loopless.irrefl _ (mem_filter.mp hz).2).elim
          exact (card_le_card hsub).trans (by simp)
        omega
      have hcr : crossEdges R P ({a, b} : Finset V) = degIn R P a + degIn R P b := by
        rw [crossEdges_comm, crossEdges_eq_sum_degIn, sum_pair hab]
      have hda := (degIn_mono_graph ctx.hRG P a).trans (hdeg2 a (componentsIn_subset hJ (mem_insert_self _ _)))
      have hdb := (degIn_mono_graph ctx.hRG P b).trans
        (hdeg2 b (componentsIn_subset hJ (mem_insert_of_mem (mem_singleton_self _))))
      rw [hcr, card_pair hab]; omega
    · have hEJ : edgeCountIn R J ≤ (J.erase ctr).card := by
        have hsp := edgeCountIn_erase R hctrJ
        have h0 : edgeCountIn R (J.erase ctr) = 0 := by
          rw [edgeCountIn_eq_zero_iff]; intro a ha b hb hadj; exact hstar_ind a ha b hb (ctx.hRG hadj)
        have hd : degIn R J ctr ≤ (J.erase ctr).card :=
          card_le_card fun y hy => mem_erase.mpr ⟨(mem_filter.mp hy).2.ne.symm, (mem_filter.mp hy).1⟩
        omega
      have hcrJ : crossEdges R P J = degIn R P ctr + ∑ u ∈ J.erase ctr, degIn R P u := by
        rw [crossEdges_comm, crossEdges_eq_sum_degIn, ← add_sum_erase _ _ hctrJ]
      have hctr2 := (degIn_mono_graph ctx.hRG P ctr).trans (hdeg2 ctr (componentsIn_subset hJ hctrJ))
      have hsum_leaf : ∑ u ∈ J.erase ctr, degIn R P u ≤ (J.erase ctr).card := by
        calc ∑ u ∈ J.erase ctr, degIn R P u ≤ ∑ _u ∈ J.erase ctr, 1 := sum_le_sum fun u hu => by
              have hsub : P.filter (R.Adj u) ⊆ {w0} := fun w hw =>
                mem_singleton.mpr ((hstar_port u hu w (mem_filter.mp hw).1).mp (ctx.hRG (mem_filter.mp hw).2))
              exact (card_le_card hsub).trans (by simp)
          _ = (J.erase ctr).card := by simp
      have her := card_erase_of_mem hctrJ
      omega
  have hE_sum : edgeCountIn R (H \ P) = ∑ J ∈ componentsIn G (H \ P), edgeCountIn R J := by
    have h2m : 2 * edgeCountIn R (H \ P) = ∑ J ∈ componentsIn G (H \ P), 2 * edgeCountIn R J := by
      rw [two_mul_edgeCountIn_eq_sum_degIn]
      rw [show (∑ u ∈ H \ P, degIn R (H \ P) u) = ∑ u ∈ (componentsIn G (H \ P)).biUnion id, degIn R (H \ P) u by
        rw [componentsIn_biUnion]]
      rw [sum_biUnion (componentsIn_pairwiseDisjoint G (H \ P))]
      refine sum_congr rfl fun J hJ => ?_
      dsimp only [id]; rw [two_mul_edgeCountIn_eq_sum_degIn]
      refine sum_congr rfl fun v hv => ?_
      unfold degIn; congr 1; ext w; simp only [mem_filter]
      exact ⟨fun ⟨hw, hadj⟩ => ⟨componentsIn_no_edge_out hJ hv hw (ctx.hRG hadj), hadj⟩,
        fun ⟨hwJ, hadj⟩ => ⟨componentsIn_subset hJ hwJ, hadj⟩⟩
    rw [← mul_sum] at h2m; omega
  have hcr_sum : crossEdges R P (H \ P) = ∑ J ∈ componentsIn G (H \ P), crossEdges R P J := by
    rw [crossEdges_comm, crossEdges_eq_sum_degIn]
    rw [show (∑ u ∈ H \ P, degIn R P u) = ∑ u ∈ (componentsIn G (H \ P)).biUnion id, degIn R P u by
      rw [componentsIn_biUnion]]
    rw [sum_biUnion (componentsIn_pairwiseDisjoint G (H \ P))]
    refine sum_congr rfl fun J _ => ?_
    dsimp only [id]; rw [crossEdges_comm, crossEdges_eq_sum_degIn]
  have h2le : 2 * (edgeCountIn R (H \ P) + crossEdges R P (H \ P)) ≤ 5 * (H \ P).card := by
    rw [hE_sum, hcr_sum, ← sum_add_distrib, mul_sum, ← componentsIn_card_sum G (H \ P), mul_sum]
    exact sum_le_sum hcomp_bound
  rw [card_sdiff_of_subset hdel4.1, hP11] at h2le
  have hHsplit : edgeCountIn R H = edgeCountIn R P + edgeCountIn R (H \ P) + crossEdges R P (H \ P) := by
    conv_lhs => rw [← union_sdiff_of_subset hdel4.1]
    exact edgeCountIn_union_disjoint R disjoint_sdiff
  have hfl := ctx.hfloor
  have harith := (cert_t874_ten_core_arith ctx.hHlo ctx.hHhi).1
  omega

/-- Pure finite arithmetic on 3-part decompositions of `11` with tripartite capacity `≥ 38`. -/
private lemma core11_parts_arith {p1 p2 p3 : ℕ} (hsum : p1 + p2 + p3 = 11)
    (hcap : 38 ≤ p1 * p2 + p1 * p3 + p2 * p3) :
    p1 ≤ 5 ∧ p2 ≤ 5 ∧ p3 ≤ 5 ∧ p1 * p2 + p1 * p3 + p2 * p3 ≤ 40 ∧
    (p1 * p2 + p1 * p3 + p2 * p3 = 39 →
      (p1 = 5 ∧ p2 = 3 ∧ p3 = 3) ∨ (p1 = 3 ∧ p2 = 5 ∧ p3 = 3) ∨ (p1 = 3 ∧ p2 = 3 ∧ p3 = 5)) ∧
    (p1 * p2 + p1 * p3 + p2 * p3 = 40 → p1 ≤ 4 ∧ p2 ≤ 4 ∧ p3 ≤ 4) := by
  have hp1 : p1 ≤ 11 := by omega
  have hp2 : p2 ≤ 11 := by omega
  have hp3 : p3 = 11 - p1 - p2 := by omega
  subst hp3
  interval_cases p1 <;> interval_cases p2 <;> simp_all

/-- If `P ⊆ A1 ∪ A2 ∪ A3` has `P.card = 11` and `38 ≤ edgeCountIn R P` (`R ≤ G`), then at most
    ONE vertex of `P` has `degIn G P v ≤ 5`. -/
private lemma core11_at_most_one_deg5 [DecidableEq V]
    {R G : SimpleGraph V} [DecidableRel R.Adj] [DecidableRel G.Adj]
    {A1 A2 A3 P : Finset V}
    (h12 : Disjoint A1 A2) (h13 : Disjoint A1 A3) (h23 : Disjoint A2 A3)
    (hPsub : P ⊆ A1 ∪ A2 ∪ A3) (hP11 : P.card = 11)
    (hno1 : ∀ u ∈ A1, ∀ v ∈ A1, ¬ R.Adj u v)
    (hno2 : ∀ u ∈ A2, ∀ v ∈ A2, ¬ R.Adj u v)
    (hno3 : ∀ u ∈ A3, ∀ v ∈ A3, ¬ R.Adj u v)
    (hRG : R ≤ G) (hE38 : 38 ≤ edgeCountIn R P) :
    ∀ u ∈ P, ∀ v ∈ P, degIn G P u ≤ 5 → degIn G P v ≤ 5 → u = v := by
  intro u hu v hv hdu hdv
  by_contra huv
  set p1 := (P ∩ A1).card
  set p2 := (P ∩ A2).card
  set p3 := (P ∩ A3).card
  have hsum_p : p1 + p2 + p3 = 11 := by have := tripartite_inter_sum h12 h13 h23 hPsub; omega
  have hcap_le := tripartite_edgeCountIn_le h12 h13 h23 hPsub hno1 hno2 hno3
  set cap := p1 * p2 + p1 * p3 + p2 * p3
  have hcap38 : 38 ≤ cap := by omega
  obtain ⟨hp1_5, hp2_5, hp3_5, hcap_le40, hcap39_sh, hcap40_sh⟩ := core11_parts_arith hsum_p hcap38
  let partOf (z : V) : Finset V := if z ∈ A1 then P ∩ A1 else if z ∈ A2 then P ∩ A2 else P ∩ A3
  have hpart_mem : ∀ z ∈ P, z ∈ partOf z := fun z hz => by
    dsimp only [partOf]
    rcases mem_union.mp (hPsub hz) with h12' | h3
    · rcases mem_union.mp h12' with h1 | h2
      · rw [ite_eq_left h1]; exact mem_inter.mpr ⟨hz, h1⟩
      · have hn1 : z ∉ A1 := fun h => Finset.disjoint_left.mp h12 h h2
        rw [ite_eq_right hn1, ite_eq_left h2]; exact mem_inter.mpr ⟨hz, h2⟩
    · have hn1 : z ∉ A1 := fun h => Finset.disjoint_left.mp h13 h h3
      have hn2 : z ∉ A2 := fun h => Finset.disjoint_left.mp h23 h h3
      rw [ite_eq_right hn1, ite_eq_right hn2]; exact mem_inter.mpr ⟨hz, h3⟩
  have hpart_noR : ∀ z ∈ P, ∀ w ∈ partOf z, ¬ R.Adj z w := fun z hz w hw => by
    dsimp only [partOf] at hw
    rcases mem_union.mp (hPsub hz) with h12' | h3
    · rcases mem_union.mp h12' with h1 | h2
      · rw [ite_eq_left h1] at hw; exact hno1 z h1 w (mem_inter.mp hw).2
      · have hn1 : z ∉ A1 := fun h => Finset.disjoint_left.mp h12 h h2
        rw [ite_eq_right hn1, ite_eq_left h2] at hw; exact hno2 z h2 w (mem_inter.mp hw).2
    · have hn1 : z ∉ A1 := fun h => Finset.disjoint_left.mp h13 h h3
      have hn2 : z ∉ A2 := fun h => Finset.disjoint_left.mp h23 h h3
      rw [ite_eq_right hn1, ite_eq_right hn2] at hw; exact hno3 z h3 w (mem_inter.mp hw).2
  have hpart_sub : ∀ z ∈ P, partOf z ⊆ P := fun z _ => by
    dsimp only [partOf]; split_ifs <;> exact inter_subset_left
  let missSet (z : V) : Finset V := (P \ partOf z).filter fun w => ¬ R.Adj z w
  have hmiss_card : ∀ z ∈ P, (missSet z).card = 11 - (partOf z).card - degIn R P z := fun z hz => by
    have hpart_eq : (P \ partOf z) = P.filter (R.Adj z) ∪ missSet z := by
      ext w; simp only [missSet, mem_union, mem_filter, mem_sdiff]
      constructor
      · intro hw; by_cases hadj : R.Adj z w; exact Or.inl ⟨hw.1, hadj⟩; exact Or.inr ⟨hw, hadj⟩
      · rintro (⟨hwP, hadj⟩ | ⟨hw, _⟩); exact ⟨hwP, fun h => hpart_noR z hz w h hadj⟩; exact hw
    have hdisj : Disjoint (P.filter (R.Adj z)) (missSet z) := Finset.disjoint_left.mpr fun w h1 h2 =>
      (mem_filter.mp h2).2 (mem_filter.mp h1).2
    have hc := congrArg Finset.card hpart_eq
    rw [card_sdiff_of_subset (hpart_sub z hz), hP11, card_union_of_disjoint hdisj] at hc
    unfold degIn; omega
  let hostPairs : Finset (V × V) := (P ×ˢ P).filter fun q =>
    (q.1 ∈ A1 ∧ q.2 ∈ A2) ∨ (q.1 ∈ A2 ∧ q.2 ∈ A1) ∨
    (q.1 ∈ A1 ∧ q.2 ∈ A3) ∨ (q.1 ∈ A3 ∧ q.2 ∈ A1) ∨
    (q.1 ∈ A2 ∧ q.2 ∈ A3) ∨ (q.1 ∈ A3 ∧ q.2 ∈ A2)
  have hhost_card : hostPairs.card = 2 * cap := by
    let P1 := P ∩ A1; let P2 := P ∩ A2; let P3 := P ∩ A3
    have hEq : hostPairs = (P1 ×ˢ P2 ∪ P2 ×ˢ P1) ∪ ((P1 ×ˢ P3 ∪ P3 ×ˢ P1) ∪ (P2 ×ˢ P3 ∪ P3 ×ˢ P2)) := by
      ext ⟨a, b⟩
      simp only [hostPairs, P1, P2, P3, mem_filter, mem_product, mem_union, mem_inter]
      constructor
      · rintro ⟨⟨ha, hb⟩, h⟩
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl (Or.inl ⟨⟨ha, h1⟩, ⟨hb, h2⟩⟩)
        · exact Or.inl (Or.inr ⟨⟨ha, h1⟩, ⟨hb, h2⟩⟩)
        · exact Or.inr (Or.inl (Or.inl ⟨⟨ha, h1⟩, ⟨hb, h2⟩⟩))
        · exact Or.inr (Or.inl (Or.inr ⟨⟨ha, h1⟩, ⟨hb, h2⟩⟩))
        · exact Or.inr (Or.inr (Or.inl ⟨⟨ha, h1⟩, ⟨hb, h2⟩⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨⟨ha, h1⟩, ⟨hb, h2⟩⟩))
      · rintro ((⟨⟨ha, h1⟩, ⟨hb, h2⟩⟩ | ⟨⟨ha, h1⟩, ⟨hb, h2⟩⟩) |
          ((⟨⟨ha, h1⟩, ⟨hb, h2⟩⟩ | ⟨⟨ha, h1⟩, ⟨hb, h2⟩⟩) |
           (⟨⟨ha, h1⟩, ⟨hb, h2⟩⟩ | ⟨⟨ha, h1⟩, ⟨hb, h2⟩⟩)))
        · exact ⟨⟨ha, hb⟩, Or.inl ⟨h1, h2⟩⟩
        · exact ⟨⟨ha, hb⟩, Or.inr (Or.inl ⟨h1, h2⟩)⟩
        · exact ⟨⟨ha, hb⟩, Or.inr (Or.inr (Or.inl ⟨h1, h2⟩))⟩
        · exact ⟨⟨ha, hb⟩, Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2⟩)))⟩
        · exact ⟨⟨ha, hb⟩, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2⟩))))⟩
        · exact ⟨⟨ha, hb⟩, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, h2⟩))))⟩
    have hd12 : Disjoint P1 P2 := h12.mono inter_subset_right inter_subset_right
    have hd13 : Disjoint P1 P3 := h13.mono inter_subset_right inter_subset_right
    have hd23 : Disjoint P2 P3 := h23.mono inter_subset_right inter_subset_right
    have hpd : ∀ (X1 Y1 X2 Y2 : Finset V), (Disjoint X1 X2 ∨ Disjoint Y1 Y2) → Disjoint (X1 ×ˢ Y1) (X2 ×ˢ Y2) :=
      fun X1 Y1 X2 Y2 h => Finset.disjoint_left.mpr fun p h1 h2 => by
        rcases h with hx | hy
        · exact Finset.disjoint_left.mp hx (mem_product.mp h1).1 (mem_product.mp h2).1
        · exact Finset.disjoint_left.mp hy (mem_product.mp h1).2 (mem_product.mp h2).2
    rw [hEq, card_union_of_disjoint, card_union_of_disjoint, card_union_of_disjoint,
        card_union_of_disjoint, card_union_of_disjoint]
    · simp only [card_product, P1, P2, P3, cap]; ring
    · exact hpd _ _ _ _ (Or.inl hd23)
    · exact hpd _ _ _ _ (Or.inl hd13)
    · exact disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨hpd _ _ _ _ (Or.inl hd12), hpd _ _ _ _ (Or.inl hd13)⟩,
        disjoint_union_right.mpr ⟨hpd _ _ _ _ (Or.inr hd13), hpd _ _ _ _ (Or.inr hd12)⟩⟩
    · exact hpd _ _ _ _ (Or.inl hd12)
    · exact disjoint_union_left.mpr
        ⟨disjoint_union_right.mpr ⟨disjoint_union_right.mpr ⟨hpd _ _ _ _ (Or.inr hd23), hpd _ _ _ _ (Or.inl hd13)⟩,
          disjoint_union_right.mpr ⟨hpd _ _ _ _ (Or.inl hd12), hpd _ _ _ _ (Or.inl hd13)⟩⟩,
         disjoint_union_right.mpr ⟨disjoint_union_right.mpr ⟨hpd _ _ _ _ (Or.inl hd12.symm), hpd _ _ _ _ (Or.inl hd23)⟩,
          disjoint_union_right.mpr ⟨hpd _ _ _ _ (Or.inr hd13), hpd _ _ _ _ (Or.inl hd23)⟩⟩⟩
  let missPairs : Finset (V × V) := hostPairs.filter fun q => ¬ R.Adj q.1 q.2
  have hmissPairs_card : missPairs.card = 2 * (cap - edgeCountIn R P) := by
    have hRsub : ((P ×ˢ P).filter fun q => R.Adj q.1 q.2) ⊆ hostPairs := fun ⟨a, b⟩ h => by
      obtain ⟨hpr, hadj⟩ := mem_filter.mp h
      obtain ⟨ha, hb⟩ := mem_product.mp hpr
      refine mem_filter.mpr ⟨hpr, ?_⟩
      rcases mem_union.mp (hPsub ha) with h12a | h3a <;> rcases mem_union.mp (hPsub hb) with h12b | h3b
      · rcases mem_union.mp h12a with ha1 | ha2 <;> rcases mem_union.mp h12b with hb1 | hb2
        · exact (hno1 a ha1 b hb1 hadj).elim
        · exact Or.inl ⟨ha1, hb2⟩
        · exact Or.inr (Or.inl ⟨ha2, hb1⟩)
        · exact (hno2 a ha2 b hb2 hadj).elim
      · rcases mem_union.mp h12a with ha1 | ha2
        · exact Or.inr (Or.inr (Or.inl ⟨ha1, h3b⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ha2, h3b⟩))))
      · rcases mem_union.mp h12b with hb1 | hb2
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h3a, hb1⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h3a, hb2⟩))))
      · exact (hno3 a h3a b h3b hadj).elim
    have hEq : hostPairs = ((P ×ˢ P).filter fun q => R.Adj q.1 q.2) ∪ missPairs := by
      ext q; simp only [missPairs, mem_union, mem_filter]
      constructor
      · intro hq; by_cases hR : R.Adj q.1 q.2
        · exact Or.inl ⟨(mem_filter.mp hq).1, hR⟩
        · exact Or.inr ⟨hq, hR⟩
      · rintro (h | h); exact hRsub (mem_filter.mpr h); exact h.1
    have hdisj : Disjoint ((P ×ˢ P).filter fun q => R.Adj q.1 q.2) missPairs :=
      Finset.disjoint_left.mpr fun q h1 h2 => (mem_filter.mp h2).2 (mem_filter.mp h1).2
    have hc := congrArg Finset.card hEq
    rw [hhost_card, card_union_of_disjoint hdisj] at hc
    have h2e := two_mul_edgeCountIn R P
    change 2 * edgeCountIn R P = ((P ×ˢ P).filter fun q => R.Adj q.1 q.2).card at h2e
    omega
  have hmiss_in_pairs : ∀ z ∈ P, ∀ w ∈ missSet z, (z, w) ∈ missPairs ∧ (w, z) ∈ missPairs := by
    intro z hz w hw
    obtain ⟨hws, hnadj⟩ := mem_filter.mp hw
    obtain ⟨hwP, hwNp⟩ := mem_sdiff.mp hws
    have hdiff : (z ∈ A1 ∧ w ∈ A2) ∨ (z ∈ A2 ∧ w ∈ A1) ∨ (z ∈ A1 ∧ w ∈ A3) ∨
        (z ∈ A3 ∧ w ∈ A1) ∨ (z ∈ A2 ∧ w ∈ A3) ∨ (z ∈ A3 ∧ w ∈ A2) := by
      dsimp only [partOf] at hwNp
      rcases mem_union.mp (hPsub hz) with h12z | h3z <;> rcases mem_union.mp (hPsub hwP) with h12w | h3w
      · rcases mem_union.mp h12z with hz1 | hz2 <;> rcases mem_union.mp h12w with hw1 | hw2
        · rw [ite_eq_left hz1] at hwNp; exact (hwNp (mem_inter.mpr ⟨hwP, hw1⟩)).elim
        · exact Or.inl ⟨hz1, hw2⟩
        · exact Or.inr (Or.inl ⟨hz2, hw1⟩)
        · have hn1 : z ∉ A1 := fun h => Finset.disjoint_left.mp h12 h hz2
          rw [ite_eq_right hn1, ite_eq_left hz2] at hwNp; exact (hwNp (mem_inter.mpr ⟨hwP, hw2⟩)).elim
      · rcases mem_union.mp h12z with hz1 | hz2
        · exact Or.inr (Or.inr (Or.inl ⟨hz1, h3w⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hz2, h3w⟩))))
      · rcases mem_union.mp h12w with hw1 | hw2
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h3z, hw1⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h3z, hw2⟩))))
      · have hn1 : z ∉ A1 := fun h => Finset.disjoint_left.mp h13 h h3z
        have hn2 : z ∉ A2 := fun h => Finset.disjoint_left.mp h23 h h3z
        rw [ite_eq_right hn1, ite_eq_right hn2] at hwNp; exact (hwNp (mem_inter.mpr ⟨hwP, h3w⟩)).elim
    refine ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hz, hwP⟩, hdiff⟩, hnadj⟩,
      mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hwP, hz⟩, ?_⟩, fun h => hnadj h.symm⟩⟩
    rcases hdiff with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr (Or.inl ⟨h2, h1⟩)
    · exact Or.inl ⟨h2, h1⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, h1⟩)))
    · exact Or.inr (Or.inr (Or.inl ⟨h2, h1⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h2, h1⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, h1⟩))))
  let Su := (missSet u).image (fun w => (u, w)) ∪ (missSet u).image (fun w => (w, u))
  let Sv := ((missSet v).erase u).image (fun w => (v, w)) ∪ ((missSet v).erase u).image (fun w => (w, v))
  have hSu_sub : Su ⊆ missPairs := union_subset
    (fun q hq => by obtain ⟨w, hw, rfl⟩ := mem_image.mp hq; exact (hmiss_in_pairs u hu w hw).1)
    (fun q hq => by obtain ⟨w, hw, rfl⟩ := mem_image.mp hq; exact (hmiss_in_pairs u hu w hw).2)
  have hSv_sub : Sv ⊆ missPairs := union_subset
    (fun q hq => by obtain ⟨w, hw, rfl⟩ := mem_image.mp hq; exact (hmiss_in_pairs v hv w (erase_subset _ _ hw)).1)
    (fun q hq => by obtain ⟨w, hw, rfl⟩ := mem_image.mp hq; exact (hmiss_in_pairs v hv w (erase_subset _ _ hw)).2)
  have hSu_card : Su.card = 2 * (missSet u).card := by
    have hd : Disjoint ((missSet u).image fun w => (u, w)) ((missSet u).image fun w => (w, u)) := by
      rw [Finset.disjoint_left]; intro q h1 h2
      obtain ⟨w1, hw1, rfl⟩ := mem_image.mp h1; obtain ⟨w2, _, hEq⟩ := mem_image.mp h2
      have : w1 = u := (Prod.mk.inj hEq).2.symm
      exact (mem_sdiff.mp (mem_filter.mp hw1).1).2 (this ▸ hpart_mem u hu)
    rw [card_union_of_disjoint hd, card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
      card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)]; omega
  have hSv_card : Sv.card = 2 * ((missSet v).erase u).card := by
    have hd : Disjoint (((missSet v).erase u).image fun w => (v, w)) (((missSet v).erase u).image fun w => (w, v)) := by
      rw [Finset.disjoint_left]; intro q h1 h2
      obtain ⟨w1, hw1, rfl⟩ := mem_image.mp h1; obtain ⟨w2, _, hEq⟩ := mem_image.mp h2
      have : w1 = v := (Prod.mk.inj hEq).2.symm
      exact (mem_sdiff.mp (mem_filter.mp (erase_subset _ _ hw1)).1).2 (this ▸ hpart_mem v hv)
    rw [card_union_of_disjoint hd, card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
      card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)]; omega
  have hSuSv_disj : Disjoint Su Sv := by
    rw [Finset.disjoint_left]; intro q h1 h2
    rcases mem_union.mp h1 with h1a | h1b <;> rcases mem_union.mp h2 with h2a | h2b
    · obtain ⟨w1, _, rfl⟩ := mem_image.mp h1a; obtain ⟨w2, _, hEq⟩ := mem_image.mp h2a
      exact huv (Prod.mk.inj hEq).1.symm
    · obtain ⟨w1, _, rfl⟩ := mem_image.mp h1a; obtain ⟨w2, hw2, hEq⟩ := mem_image.mp h2b
      exact (mem_erase.mp hw2).1 (Prod.mk.inj hEq).1
    · obtain ⟨w1, _, rfl⟩ := mem_image.mp h1b; obtain ⟨w2, hw2, hEq⟩ := mem_image.mp h2a
      exact (mem_erase.mp hw2).1 (Prod.mk.inj hEq).2
    · obtain ⟨w1, _, rfl⟩ := mem_image.mp h1b; obtain ⟨w2, _, hEq⟩ := mem_image.mp h2b
      exact huv (Prod.mk.inj hEq).2.symm
  have htot_le : (missSet u).card + ((missSet v).erase u).card ≤ cap - 38 := by
    have hc := card_le_card (union_subset hSu_sub hSv_sub)
    rw [card_union_of_disjoint hSuSv_disj, hSu_card, hSv_card, hmissPairs_card] at hc; omega
  have hduR : degIn R P u ≤ 5 := (degIn_mono_graph hRG P u).trans hdu
  have hdvR : degIn R P v ≤ 5 := (degIn_mono_graph hRG P v).trans hdv
  have hmu : 6 - (partOf u).card ≤ (missSet u).card := by rw [hmiss_card u hu]; omega
  have hmv : 6 - (partOf v).card ≤ (missSet v).card := by rw [hmiss_card v hv]; omega
  have her : (missSet v).card - 1 ≤ ((missSet v).erase u).card := by
    by_cases hmem : u ∈ missSet v
    · rw [card_erase_of_mem hmem]
    · rw [erase_eq_of_notMem hmem]; omega
  have hp_card_le5 : (partOf u).card ≤ 5 ∧ (partOf v).card ≤ 5 := by
    constructor <;> (dsimp only [partOf]; split_ifs <;> omega)
  by_cases hcap38' : cap = 38
  · omega
  · by_cases hcap39 : cap = 39
    · rcases hcap39_sh hcap39 with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · have hpart_eq : ∀ z ∈ P, (partOf z).card = 5 → partOf z = P ∩ A1 := fun z _ hz5 => by
          dsimp only [partOf] at hz5 ⊢; split_ifs at hz5 ⊢; rfl; omega; omega
        have hpart_cases : ∀ z ∈ P, (partOf z).card = 5 ∨ (partOf z).card = 3 := fun z _ => by
          dsimp only [partOf]; split_ifs <;> omega
        have hu5 : (partOf u).card = 5 := by rcases hpart_cases u hu with h | h; exact h; omega
        have hv5 : (partOf v).card = 5 := by rcases hpart_cases v hv with h | h; exact h; omega
        have hsame : partOf u = partOf v := (hpart_eq u hu hu5).trans (hpart_eq v hv hv5).symm
        have huNmv : u ∉ missSet v := fun hm => (mem_sdiff.mp (mem_filter.mp hm).1).2 (hsame ▸ hpart_mem u hu)
        rw [erase_eq_of_notMem huNmv] at htot_le; omega
      · have hpart_eq : ∀ z ∈ P, (partOf z).card = 5 → partOf z = P ∩ A2 := fun z _ hz5 => by
          dsimp only [partOf] at hz5 ⊢; split_ifs at hz5 ⊢; omega; rfl; omega
        have hpart_cases : ∀ z ∈ P, (partOf z).card = 5 ∨ (partOf z).card = 3 := fun z _ => by
          dsimp only [partOf]; split_ifs <;> omega
        have hu5 : (partOf u).card = 5 := by rcases hpart_cases u hu with h | h; exact h; omega
        have hv5 : (partOf v).card = 5 := by rcases hpart_cases v hv with h | h; exact h; omega
        have hsame : partOf u = partOf v := (hpart_eq u hu hu5).trans (hpart_eq v hv hv5).symm
        have huNmv : u ∉ missSet v := fun hm => (mem_sdiff.mp (mem_filter.mp hm).1).2 (hsame ▸ hpart_mem u hu)
        rw [erase_eq_of_notMem huNmv] at htot_le; omega
      · have hpart_eq : ∀ z ∈ P, (partOf z).card = 5 → partOf z = P ∩ A3 := fun z _ hz5 => by
          dsimp only [partOf] at hz5 ⊢; split_ifs at hz5 ⊢; omega; omega; rfl
        have hpart_cases : ∀ z ∈ P, (partOf z).card = 5 ∨ (partOf z).card = 3 := fun z _ => by
          dsimp only [partOf]; split_ifs <;> omega
        have hu5 : (partOf u).card = 5 := by rcases hpart_cases u hu with h | h; exact h; omega
        have hv5 : (partOf v).card = 5 := by rcases hpart_cases v hv with h | h; exact h; omega
        have hsame : partOf u = partOf v := (hpart_eq u hu hu5).trans (hpart_eq v hv hv5).symm
        have huNmv : u ∉ missSet v := fun hm => (mem_sdiff.mp (mem_filter.mp hm).1).2 (hsame ▸ hpart_mem u hu)
        rw [erase_eq_of_notMem huNmv] at htot_le; omega
    · obtain ⟨h1, h2, h3⟩ := hcap40_sh (by omega)
      have hle4 : (partOf u).card ≤ 4 ∧ (partOf v).card ≤ 4 := by
        constructor <;> (dsimp only [partOf]; split_ifs <;> omega)
      omega

/-- Using `exists_maximal_no_ham_path`, if `P.card = 11`, every `z ∈ P` has `degIn G P z ≥ 5`,
    and at most one `z ∈ P` has `degIn G P z ≤ 5`, then every pair `a ≠ b ∈ P` admits a spanning
    path `HasPathIn G P 10 a b`. -/
private lemma core11_has_spanning_path [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {P : Finset V} (hP11 : P.card = 11) (hPmin : ∀ z ∈ P, 5 ≤ degIn G P z)
    (huniq5 : ∀ u ∈ P, ∀ v ∈ P, degIn G P u ≤ 5 → degIn G P v ≤ 5 → u = v)
    {a b : V} (ha : a ∈ P) (hb : b ∈ P) (hab : a ≠ b) :
    HasPathIn G P 10 a b := by
  let GP : SimpleGraph ↥P := G.induce (P : Set V)
  have hcard : Fintype.card ↥P = 11 := by rw [Fintype.card_coe, hP11]
  have hdeg_eq : ∀ x : ↥P, degIn GP univ x = degIn G P x.1 := fun x => by
    unfold degIn
    have hEq : (P.filter (G.Adj x.1)) = (univ.filter (GP.Adj x)).image Subtype.val := by
      ext z; simp only [mem_filter, mem_image, mem_univ, true_and, Subtype.exists]
      exact ⟨fun ⟨hzP, hadj⟩ => ⟨z, hzP, hadj, rfl⟩, fun ⟨w, hwP, hadj, hEq⟩ => hEq ▸ ⟨hwP, hadj⟩⟩
    rw [hEq, card_image_of_injective _ Subtype.val_injective]
  by_contra hno
  have hnoP : ¬ HasPathIn GP univ (11 - 1) ⟨a, ha⟩ ⟨b, hb⟩ := by
    intro ⟨f, hfinj, _, hf0, hf10, hfadj⟩
    refine hno ⟨fun i => (f i).1, fun i j hEq => hfinj (Subtype.ext hEq), fun i => (f i).2,
      congrArg Subtype.val hf0, congrArg Subtype.val hf10, hfadj⟩
  obtain ⟨K, hGK, hnoK, hcl⟩ := exists_maximal_no_ham_path (n := 11) (by decide) hcard GP
    (fun h => hab (congrArg Subtype.val h)) hnoP
  have hKdeg : ∀ x : ↥P, degIn G P x.1 ≤ degIn K univ x := fun x => by
    rw [← hdeg_eq x]; exact degIn_mono_graph hGK univ x
  have hKcl_hi : ∀ x y : ↥P, x ≠ y → 6 ≤ degIn G P x.1 → 6 ≤ degIn G P y.1 → K.Adj x y := by
    intro x y hxy hx6 hy6
    by_contra hnadj
    have := hcl x y hxy hnadj; have := hKdeg x; have := hKdeg y; omega
  have hhi_deg9 : ∀ x : ↥P, 6 ≤ degIn G P x.1 → 9 ≤ degIn K univ x := by
    intro x hx6
    let Low := (univ : Finset ↥P).filter fun y => degIn G P y.1 ≤ 5
    have hLow_le1 : Low.card ≤ 1 := by
      by_contra hgt
      obtain ⟨u, hu⟩ := card_pos.mp (by omega : 0 < Low.card)
      obtain ⟨v, hv⟩ := card_pos.mp (by rw [card_erase_of_mem hu]; omega : 0 < (Low.erase u).card)
      have huv : u ≠ v := (mem_erase.mp hv).1.symm
      exact huv (Subtype.ext (huniq5 u.1 u.2 v.1 v.2 (mem_filter.mp hu).2 (mem_filter.mp (mem_erase.mp hv).2).2))
    have hsub : ((univ : Finset ↥P).erase x) \ Low ⊆ univ.filter (K.Adj x) := fun y hy => by
      obtain ⟨hyer, hyNL⟩ := mem_sdiff.mp hy
      obtain ⟨hyx, _⟩ := mem_erase.mp hyer
      have hy6 : 6 ≤ degIn G P y.1 := by
        by_contra hlt; exact hyNL (mem_filter.mpr ⟨mem_univ y, by omega⟩)
      exact mem_filter.mpr ⟨mem_univ y, hKcl_hi x y hyx.symm hx6 hy6⟩
    have hc1 := card_le_card hsub
    have hc2 := card_sdiff_add_card_inter ((univ : Finset ↥P).erase x) Low
    have hc3 := card_le_card (inter_subset_right (s₁ := (univ : Finset ↥P).erase x) (s₂ := Low))
    rw [card_erase_of_mem (mem_univ x), card_univ, hcard] at hc2
    unfold degIn; omega
  have hKcomp : ∀ x y : ↥P, x ≠ y → K.Adj x y := by
    intro x y hxy
    by_cases hx6 : 6 ≤ degIn G P x.1
    · by_cases hy6 : 6 ≤ degIn G P y.1
      · exact hKcl_hi x y hxy hx6 hy6
      · by_contra hnadj
        have := hcl x y hxy hnadj; have := hhi_deg9 x hx6; have := hKdeg y; have := hPmin y.1 y.2; omega
    · have hy6 : 6 ≤ degIn G P y.1 := by
        by_contra hy5; exact hxy (Subtype.ext (huniq5 x.1 x.2 y.1 y.2 (by omega) (by omega)))
      by_contra hnadj
      have := hcl x y hxy hnadj; have := hhi_deg9 y hy6; have := hKdeg x; have := hPmin x.1 x.2; omega
  let mid : Finset ↥P := ((univ : Finset ↥P).erase ⟨a, ha⟩).erase ⟨b, hb⟩
  have hmid9 : mid.card = 9 := by
    have hba : (⟨b, hb⟩ : ↥P) ∈ (univ : Finset ↥P).erase ⟨a, ha⟩ :=
      mem_erase.mpr ⟨fun h => hab (congrArg Subtype.val h).symm, mem_univ _⟩
    rw [card_erase_of_mem hba, card_erase_of_mem (mem_univ _), card_univ, hcard]
  have hmlen : mid.toList.length = 9 := by rw [Finset.length_toList, hmid9]
  let f : Fin 11 → ↥P := fun i =>
    if h0 : i.val = 0 then ⟨a, ha⟩
    else if h10 : i.val = 10 then ⟨b, hb⟩
    else mid.toList[i.val - 1]'(by have := i.isLt; omega)
  have hfinj : Function.Injective f := by
    intro i j hEq
    have hmem_mid : ∀ k : ℕ, (hk : k < mid.toList.length) →
        mid.toList[k]'hk ≠ ⟨a, ha⟩ ∧ mid.toList[k]'hk ≠ ⟨b, hb⟩ := fun k hk => by
      have hm := Finset.mem_toList.mp (List.getElem_mem hk)
      exact ⟨(mem_erase.mp (mem_erase.mp hm).2).1, (mem_erase.mp hm).1⟩
    dsimp only [f] at hEq
    by_cases hi0 : i.val = 0 <;> by_cases hj0 : j.val = 0
    · exact Fin.ext (hi0.trans hj0.symm)
    · rw [dite_eq_left hi0, dite_eq_right hj0] at hEq
      by_cases hj10 : j.val = 10
      · rw [dite_eq_left hj10] at hEq; exact (hab (congrArg Subtype.val hEq)).elim
      · rw [dite_eq_right hj10] at hEq; exact ((hmem_mid _ _).1 hEq.symm).elim
    · rw [dite_eq_right hi0, dite_eq_left hj0] at hEq
      by_cases hi10 : i.val = 10
      · rw [dite_eq_left hi10] at hEq; exact (hab (congrArg Subtype.val hEq).symm).elim
      · rw [dite_eq_right hi10] at hEq; exact ((hmem_mid _ _).1 hEq).elim
    · rw [dite_eq_right hi0, dite_eq_right hj0] at hEq
      by_cases hi10 : i.val = 10 <;> by_cases hj10 : j.val = 10
      · exact Fin.ext (hi10.trans hj10.symm)
      · rw [dite_eq_left hi10, dite_eq_right hj10] at hEq; exact ((hmem_mid _ _).2 hEq.symm).elim
      · rw [dite_eq_right hi10, dite_eq_left hj10] at hEq; exact ((hmem_mid _ _).2 hEq).elim
      · rw [dite_eq_right hi10, dite_eq_right hj10] at hEq
        have hnd := List.nodup_iff_injective_getElem.mp (Finset.nodup_toList mid)
        have hv := congrArg Fin.val (hnd (a₁ := ⟨i.val - 1, by have := i.isLt; omega⟩)
          (a₂ := ⟨j.val - 1, by have := j.isLt; omega⟩) hEq)
        dsimp only at hv; exact Fin.ext (by omega)
  exact hnoK ⟨f, hfinj, fun _ => mem_univ _, rfl, rfl, fun i => hKcomp _ _ (fun h => by
    have := congrArg Fin.val (hfinj h); dsimp only at this; omega)⟩

/-! ## Main Theorem: Section 10.5.1 Eleven-Core Elimination -/

/-- **Section 10.5.1 Eleven-Core Elimination (`t874_no_core11`):**
    The degree-4 deletion core `P` of `G` in `H` cannot have size `11`. -/
theorem t874_no_core11 [DecidableEq V]
    {R B G : SimpleGraph V} [DecidableRel R.Adj] [DecidableRel B.Adj] [DecidableRel G.Adj]
    {A1 A2 A3 H P : Finset V} {Small : V → Finset V}
    (ctx : T874ShortCtx R B G A1 A2 A3 H Small)
    (hdel4 : IsDegDeletion G H P 4) (hPmin : ∀ v ∈ P, 5 ≤ degIn G P v)
    (hP11 : P.card = 11) :
    False := by
  obtain ⟨c, hc3, hc11, ⟨C, hCinj, hCmem, hCadj⟩, hmax⟩ := exists_longest_cycle ctx.h2cG ctx.hshortG
  have hPsubC := t874_core_in_longest_cycle ctx hdel4 hPmin hc3 hc11 hCinj hCmem hCadj hmax
  have hc_card : (univ.image C).card = c := by rw [card_image_of_injective _ hCinj, card_univ, Fintype.card_fin]
  have hc_ge11 : 11 ≤ c := by have := card_le_card hPsubC; omega
  have hc11_eq : c = 11 := by omega
  subst hc11_eq
  have hCimg : univ.image C = P := (eq_of_subset_of_card_le hPsubC (by omega)).symm
  have hdeg2 : ∀ x ∈ H \ P, degIn G P x ≤ 2 := fun x hx =>
    core11_ext_deg_le_two ctx hdel4 hPmin hP11 hCinj hCmem hCadj hCimg (mem_sdiff.mp hx).1 (mem_sdiff.mp hx).2
  have hno3ear : ∀ J ∈ componentsIn G (H \ P),
      ∀ L : List V, IsSimplePath G L → (∀ x ∈ L, x ∈ J) → 3 ≤ L.length →
      ∀ hne : L ≠ [], ∀ w1 ∈ P, ∀ w2 ∈ P, G.Adj w1 (L.head hne) → G.Adj w2 (L.getLast hne) → w1 = w2 := by
    intro J hJ L hLsp hLsub hL3 hLne w1 hw1 w2 hw2 h1 h2
    by_contra hw12
    exact core11_no_three_int_ear ctx hdel4 hPmin hP11 hCinj hCmem hCadj hCimg
      hLsp (fun z hz => componentsIn_subset hJ (hLsub z hz)) hL3 hLne hw1 hw2 hw12 h1 h2
  have hE38 := core11_red_edges_ge38 ctx hdel4 hP11 hdeg2 hno3ear
  have huniq5 := core11_at_most_one_deg5 ctx.hT.1 ctx.hT.2.1 ctx.hT.2.2.1
    (hdel4.1.trans ctx.hHsub) hP11 ctx.hnoR1 ctx.hnoR2 ctx.hnoR3 ctx.hRG hE38
  have hWne : (H \ P).Nonempty := card_pos.mp (by rw [card_sdiff_of_subset hdel4.1, hP11]; have := ctx.hHlo; omega)
  obtain ⟨v0, hv0⟩ := hWne
  let J := compIn G (H \ P) v0
  have hJ : J ∈ componentsIn G (H \ P) := mem_image.mpr ⟨v0, hv0, rfl⟩
  obtain ⟨u, huP, v, hvP, huv, ⟨x1, hx1J, hux1⟩, ⟨x2, hx2J, hvx2⟩⟩ :=
    comp_has_two_ports ctx.h2cG hdel4.1 (by omega) hJ
  obtain ⟨Lext, hLext_sp, hLext_sub, hLext_ne, hLext_hd, hLext_last⟩ := exists_simplePath_in_comp hJ hx1J hx2J
  let Ear := u :: (Lext ++ [v])
  have hLext_NP : ∀ z ∈ Lext, z ∉ P := fun z hz => (mem_sdiff.mp (componentsIn_subset hJ (hLext_sub z hz))).2
  have hEar_nd : Ear.Nodup := by
    refine List.nodup_cons.mpr ⟨?_, List.nodup_append.mpr ⟨hLext_sp.1, List.nodup_singleton _, fun a ha b hb hEq => by
      subst hEq; exact hLext_NP _ ha (List.mem_singleton.mp hb ▸ hvP)⟩⟩
    intro hmem
    rcases List.mem_append.mp hmem with hL | h2
    · exact hLext_NP _ hL huP
    · exact huv (List.mem_singleton.mp h2)
  have hEar_ch : Ear.IsChain G.Adj := by
    have h2 : (Lext ++ [v]).IsChain G.Adj := by
      rw [List.isChain_append]
      refine ⟨hLext_sp.2, List.isChain_singleton _, fun a ha b hb => ?_⟩
      rw [List.getLast?_eq_some_getLast hLext_ne] at ha; cases ha
      simp at hb; subst hb; rw [hLext_last]; exact hvx2.symm
    refine List.isChain_cons.mpr ⟨fun y hy => ?_, h2⟩
    rw [List.head?_append, List.head?_eq_some_head hLext_ne, Option.some_or] at hy; cases hy
    rw [hLext_hd]; exact hux1
  have hEar_mem : ∀ z ∈ Ear, z ∈ H := fun z hz => by
    simp only [Ear, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | hL | rfl
    · exact hdel4.1 huP
    · exact (mem_sdiff.mp (componentsIn_subset hJ (hLext_sub z hL))).1
    · exact hdel4.1 hvP
  have hEar_ne : Ear ≠ [] := List.cons_ne_nil _ _
  have hEar_len : 3 ≤ Ear.length := by simp [Ear]; exact List.length_pos_iff.mpr hLext_ne
  have hspan := core11_has_spanning_path hP11 hPmin huniq5 huP hvP huv
  obtain ⟨Lcore, hLc_sp, hLc_subP, hLc_len, hLc_ne, hLc_hd, hLc_last⟩ := hspan.to_isSimplePath
  have hdisj_EC : ∀ z ∈ Lcore, z ∈ Ear → z = Lcore.head hLc_ne ∨ z = Lcore.getLast hLc_ne := by
    intro z hzC hzE
    simp only [Ear, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hzE
    rcases hzE with rfl | hL | rfl
    · exact Or.inl hLc_hd.symm
    · exact (hLext_NP z hL (hLc_subP z hzC)).elim
    · exact Or.inr hLc_last.symm
  obtain ⟨D, hDinj, hDmem, hDadj, _⟩ := close_two_paths_to_cycle hLc_sp ⟨hEar_nd, hEar_ch⟩
    (fun z hz => hdel4.1 (hLc_subP z hz)) hEar_mem (by omega) (by omega) (by omega)
    hLc_ne hEar_ne hLc_hd (hLc_last.trans (by simp [Ear])) hdisj_EC
  exact ctx.hshortG (Lcore.length + Ear.length - 2) (by omega) ⟨D, hDinj, hDmem, hDadj⟩

end

end C1
