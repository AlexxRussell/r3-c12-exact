module

public import CycleProofs.C1HostH1

@[expose] public section

/-!
# C1CriticalSquare: Complete Classification of `C_{2k}`-Free 2-Colourings of `K_{2k-1, 2k-1}`

Formalizes `AUGMENT_PROOF.md` §A (Preliminary Fact + Lemma A) combined with Proposition 2
(`C1HostH1.prop2_square_monochromatic_rect`) for ALL `k ≥ 3` with zero computer search:
1. `bip_hamiltonian_or_low_deg`: A non-Hamiltonian balanced bipartite graph of side `k ≥ 2`
   whose right side has minimum degree `≥ k - 1` has a left vertex of degree `≤ 1`.
2. `critical_square_of_red_rect` (Lemma A): Any `C_{2k}`-free 2-colouring of `K_{2k-1, 2k-1}`
   (`k ≥ 3`) containing a red `K_{k, k-1}` has four monochromatic `K_{k-1, k-1}` rectangles
   `A₁ ⊔ A₂ ⊔ {x}`, `B₁ ⊔ B₂ ⊔ {y}` (`AᵢBᵢ` red, `AᵢB_{3-i}` blue), and up to swapping sides
   and colours satisfies `xBᵢ` all red, `xy` blue, and `y(A₁ ∪ A₂)` blue with at most one exception.
3. `critical_square_classification` (Unconditional All-`k ≥ 3` Theorem): Combines Proposition 2
   with Lemma A to classify EVERY `C_{2k}`-free 2-colouring of `K_{2k-1, 2k-1}` for all `k ≥ 3`
   (including both the four-rectangle decomposition and the exact two-hub normal form + converse).
-/

open SimpleGraph Finset

namespace C1

/-! ## Preliminary Fact: Non-Hamiltonian Balanced Bipartite Degree Bound -/

section PreliminaryFact

variable {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

omit [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] in
/-- Helper: given a spanning alternating path `u 0, v 0, u 1, ..., u (k-1), v (k-1)` in `H`
    with `u 0 = a0`, `v (k-1) = b0`, and an index `i` with `H a0 (v i)` and `H (u i) b0`,
    reversing the prefix `0..i` produces `HasBipCycle H k`. -/
private lemma cycle_of_spanning_path_cross {k : ℕ} (hk : 2 ≤ k)
    {H : A → B → Prop} (u : Fin k → A) (v : Fin k → B)
    (hu : Function.Injective u) (hv : Function.Injective v)
    (hL : ∀ r : Fin k, H (u r) (v r))
    (hR : ∀ r : Fin (k - 1), H (u ⟨r.val + 1, by omega⟩) (v ⟨r.val, by omega⟩))
    (i : Fin k) (hi0 : 0 < i.val) (hik : i.val < k - 1)
    (hA : H (u ⟨0, by omega⟩) (v i))
    (hB : H (u i) (v ⟨k - 1, by omega⟩)) :
    HasBipCycle H k := by
  let revU : Fin k → Fin k := fun r => if h : r.val ≤ i.val then ⟨i.val - r.val, by omega⟩ else r
  let revV : Fin k → Fin k := fun r => if h : r.val < i.val then ⟨i.val - 1 - r.val, by omega⟩ else r
  have hrevU_invol : ∀ r : Fin k, revU (revU r) = r := by
    intro r; apply Fin.ext; dsimp only [revU]
    by_cases h : r.val ≤ i.val
    · rw [dite_eq_left h]; dsimp only; rw [dite_eq_left (by omega : i.val - r.val ≤ i.val)]; dsimp only; omega
    · rw [dite_eq_right h, dite_eq_right h]
  have hrevV_invol : ∀ r : Fin k, revV (revV r) = r := by
    intro r; apply Fin.ext; dsimp only [revV]
    by_cases h : r.val < i.val
    · rw [dite_eq_left h]; dsimp only; rw [dite_eq_left (by omega : i.val - 1 - r.val < i.val)]; dsimp only; omega
    · rw [dite_eq_right h, dite_eq_right h]
  refine ⟨fun r => u (revU r), fun r => v (revV r),
    hu.comp (Function.LeftInverse.injective hrevU_invol),
    hv.comp (Function.LeftInverse.injective hrevV_invol), ?_⟩
  intro r
  dsimp only [revU, revV]
  by_cases h1 : r.val < i.val
  · rw [dite_eq_left (by omega : r.val ≤ i.val), dite_eq_left h1]
    have hnext : (r.val + 1) % k = r.val + 1 := Nat.mod_eq_of_lt (by omega)
    rw [dite_eq_left (by rw [hnext]; omega)]
    have hidx1 : (⟨i.val - r.val, by omega⟩ : Fin k) = ⟨(⟨i.val - 1 - r.val, by omega⟩ : Fin (k - 1)).val + 1, by omega⟩ :=
      Fin.ext (by dsimp only; omega)
    have hidx2 : (⟨i.val - (r.val + 1) % k, by omega⟩ : Fin k) = ⟨(⟨i.val - 1 - r.val, by omega⟩ : Fin (k - 1)).val, by omega⟩ :=
      Fin.ext (by dsimp only; rw [hnext]; omega)
    rw [hidx1, hidx2]
    exact ⟨hR ⟨i.val - 1 - r.val, by omega⟩, hL ⟨i.val - 1 - r.val, by omega⟩⟩
  · by_cases h2 : r.val = i.val
    · rw [dite_eq_left (by omega : r.val ≤ i.val), dite_eq_right h1]
      have hnext : (r.val + 1) % k = r.val + 1 := Nat.mod_eq_of_lt (by omega)
      rw [dite_eq_right (by rw [hnext]; omega)]
      have h0 : (⟨i.val - r.val, by omega⟩ : Fin k) = ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega)
      have hri : r = i := Fin.ext h2
      have hrnext : (⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) =
          ⟨(⟨i.val, by omega⟩ : Fin (k - 1)).val + 1, by omega⟩ :=
        Fin.ext (by dsimp only; rw [Nat.mod_eq_of_lt (by omega)])
      rw [h0, hri, hrnext]
      exact ⟨hA, hR ⟨i.val, by omega⟩⟩
    · by_cases h3 : r.val < k - 1
      · rw [dite_eq_right (by omega : ¬ (r.val ≤ i.val)), dite_eq_right h1]
        have hnext : (r.val + 1) % k = r.val + 1 := Nat.mod_eq_of_lt (by omega)
        rw [dite_eq_right (by rw [hnext]; omega)]
        have hrnext : (⟨(r.val + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) =
            ⟨(⟨r.val, h3⟩ : Fin (k - 1)).val + 1, by omega⟩ := Fin.ext (by dsimp only; rw [hnext])
        rw [hrnext]
        exact ⟨hL r, hR ⟨r.val, h3⟩⟩
      · rw [dite_eq_right (by omega : ¬ (r.val ≤ i.val)), dite_eq_right h1]
        have hwrap : (r.val + 1) % k = 0 := by rw [show r.val + 1 = k by omega, Nat.mod_self]
        rw [dite_eq_left (by rw [hwrap]; omega)]
        have hrlast : r = ⟨k - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
        have hxi : (⟨i.val - (r.val + 1) % k, by omega⟩ : Fin k) = i := Fin.ext (by dsimp only; rw [hwrap]; omega)
        rw [hxi, hrlast]
        exact ⟨hL ⟨k - 1, by omega⟩, hB⟩

/-- Helper: adding a single missing edge `(a0, b0)` to a bipartite graph `H` on `k × k` (`k ≥ 2`)
    with `deg_H(a0) + deg_H(b0) ≥ k + 1` preserves `¬ HasBipCycle H k`. -/
private lemma add_edge_preserves_no_cycle {k : ℕ} (hk : 2 ≤ k)
    (hcardA : Fintype.card A = k) (hcardB : Fintype.card B = k)
    {H : A → B → Prop} [DecidableRel H]
    (hno : ¬ HasBipCycle H k)
    (a0 : A) (b0 : B) (hnot : ¬ H a0 b0)
    (hsum : k + 1 ≤ (univ.filter (H a0)).card + (univ.filter fun a => H a b0).card) :
    ¬ HasBipCycle (fun a b => H a b ∨ (a = a0 ∧ b = b0)) k := by
  intro ⟨xs, ys, hxs, hys, hadj⟩
  have hxs_surj : Function.Surjective xs :=
    (Finite.injective_iff_surjective_of_equiv (Fintype.equivOfCardEq (by rw [Fintype.card_fin, hcardA]))).mp hxs
  have hys_surj : Function.Surjective ys :=
    (Finite.injective_iff_surjective_of_equiv (Fintype.equivOfCardEq (by rw [Fintype.card_fin, hcardB]))).mp hys
  -- If neither `(xs r, ys r)` nor `(xs ((r+1)%k), ys r)` ever equals `(a0, b0)`, we already have `HasBipCycle H k`!
  by_cases huses : (∃ q : Fin k, xs q = a0 ∧ ys q = b0) ∨
      (∃ q : Fin k, xs ⟨(q.val + 1) % k, Nat.mod_lt _ (by omega)⟩ = a0 ∧ ys q = b0)
  · -- Extract a spanning alternating path `u, v : Fin k` in `H` with `u 0 = a0` and `v (k-1) = b0`!
    have hpath : ∃ (u : Fin k → A) (v : Fin k → B),
        Function.Injective u ∧ Function.Injective v ∧
        u ⟨0, by omega⟩ = a0 ∧ v ⟨k - 1, by omega⟩ = b0 ∧
        (∀ r : Fin k, H (u r) (v r)) ∧
        (∀ r : Fin (k - 1), H (u ⟨r.val + 1, by omega⟩) (v ⟨r.val, by omega⟩)) := by
      rcases huses with ⟨q, hxq, hyq⟩ | ⟨q, hxq, hyq⟩
      · -- Case 1: `(xs q, ys q) = (a0, b0)`, shift and reverse!
        let u : Fin k → A := fun r => xs ⟨(q.val + k - r.val) % k, Nat.mod_lt _ (by omega)⟩
        let v : Fin k → B := fun r => ys ⟨(q.val + k - 1 - r.val) % k, Nat.mod_lt _ (by omega)⟩
        have hu_inj : Function.Injective u := by
          intro r1 r2 hEq
          have h1 := congrArg Fin.val (hxs hEq); dsimp only at h1
          have hr1 := r1.isLt; have hr2 := r2.isLt; have hq := q.isLt
          apply Fin.ext
          by_cases c1 : q.val + k - r1.val < k <;> by_cases c2 : q.val + k - r2.val < k
          · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_of_lt c2] at h1; omega
          · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h1; omega
          · rw [Nat.mod_eq_of_lt c2, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h1; omega
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
                Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h1; omega
        have hv_inj : Function.Injective v := by
          intro r1 r2 hEq
          have h1 := congrArg Fin.val (hys hEq); dsimp only at h1
          have hr1 := r1.isLt; have hr2 := r2.isLt; have hq := q.isLt
          apply Fin.ext
          by_cases c1 : q.val + k - 1 - r1.val < k <;> by_cases c2 : q.val + k - 1 - r2.val < k
          · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_of_lt c2] at h1; omega
          · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h1; omega
          · rw [Nat.mod_eq_of_lt c2, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h1; omega
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
                Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h1; omega
        have hu0 : u ⟨0, by omega⟩ = a0 := by
          dsimp only [u]; convert hxq using 2; apply Fin.ext; dsimp only
          rw [Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt q.isLt]
        have hvk : v ⟨k - 1, by omega⟩ = b0 := by
          dsimp only [v]; convert hyq using 2; apply Fin.ext; dsimp only
          rw [show q.val + k - 1 - (k - 1) = q.val by omega, Nat.mod_eq_of_lt q.isLt]
        refine ⟨u, v, hu_inj, hv_inj, hu0, hvk, ?_, ?_⟩
        · intro r
          have hstep : (⟨(((q.val + k - 1 - r.val) % k) + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) =
              ⟨(q.val + k - r.val) % k, Nat.mod_lt _ (by omega)⟩ := by
            apply Fin.ext; dsimp only
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            congr 1; omega
          have hedge := (hadj ⟨(q.val + k - 1 - r.val) % k, Nat.mod_lt _ (by omega)⟩).2
          rw [hstep] at hedge
          rcases hedge with hH | ⟨ha, hb⟩
          · exact hH
          · exfalso
            have hr0 : r = ⟨0, by omega⟩ := hu_inj (ha.trans hu0.symm)
            have hrk : r = ⟨k - 1, by omega⟩ := hv_inj (hb.trans hvk.symm)
            have := congrArg Fin.val (hr0.symm.trans hrk); dsimp only at this; omega
        · intro r
          have hidx : (⟨(q.val + k - (r.val + 1)) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) =
              ⟨(q.val + k - 1 - r.val) % k, Nat.mod_lt _ (by omega)⟩ := by
            apply Fin.ext; dsimp only; congr 1; omega
          have hedge := (hadj ⟨(q.val + k - 1 - r.val) % k, Nat.mod_lt _ (by omega)⟩).1
          dsimp only [u, v]
          rw [hidx]
          rcases hedge with hH | ⟨_, hb⟩
          · exact hH
          · exfalso
            have hrk : (⟨r.val, by omega⟩ : Fin k) = ⟨k - 1, by omega⟩ := hv_inj (hb.trans hvk.symm)
            have := congrArg Fin.val hrk; dsimp only at this; omega
      · -- Case 2: `(xs ((q + 1) % k), ys q) = (a0, b0)`, simple cyclic shift by `q + 1`!
        let u : Fin k → A := fun r => xs ⟨(q.val + 1 + r.val) % k, Nat.mod_lt _ (by omega)⟩
        let v : Fin k → B := fun r => ys ⟨(q.val + 1 + r.val) % k, Nat.mod_lt _ (by omega)⟩
        have hshift_inj : ∀ (r1 r2 : Fin k), (q.val + 1 + r1.val) % k = (q.val + 1 + r2.val) % k → r1 = r2 := by
          intro r1 r2 h1
          have hr1 := r1.isLt; have hr2 := r2.isLt; have hq := q.isLt
          set s := (q.val + 1) % k
          have hmod : (s + r1.val) % k = (s + r2.val) % k :=
            calc (s + r1.val) % k
                = (q.val + 1 + r1.val) % k := by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
              _ = (q.val + 1 + r2.val) % k := h1
              _ = (s + r2.val) % k := by symm; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have hq1 : s < k := Nat.mod_lt _ (by omega)
          apply Fin.ext
          by_cases c1 : s + r1.val < k <;> by_cases c2 : s + r2.val < k
          · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_of_lt c2] at hmod; omega
          · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hmod; omega
          · rw [Nat.mod_eq_of_lt c2, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hmod; omega
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
                Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hmod; omega
        have hu_inj : Function.Injective u := fun r1 r2 h => hshift_inj r1 r2 (congrArg Fin.val (hxs h))
        have hv_inj : Function.Injective v := fun r1 r2 h => hshift_inj r1 r2 (congrArg Fin.val (hys h))
        have hu0 : u ⟨0, by omega⟩ = a0 := by dsimp only [u]; simpa using hxq
        have hvk : v ⟨k - 1, by omega⟩ = b0 := by
          dsimp only [v]; convert hyq using 2; apply Fin.ext; dsimp only
          rw [show q.val + 1 + (k - 1) = q.val + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt q.isLt]
        refine ⟨u, v, hu_inj, hv_inj, hu0, hvk, ?_, ?_⟩
        · intro r
          rcases (hadj ⟨(q.val + 1 + r.val) % k, Nat.mod_lt _ (by omega)⟩).1 with hH | ⟨ha, hb⟩
          · exact hH
          · exfalso
            have hr0 : r = ⟨0, by omega⟩ := hu_inj (ha.trans hu0.symm)
            have hrk : r = ⟨k - 1, by omega⟩ := hv_inj (hb.trans hvk.symm)
            have := congrArg Fin.val (hr0.symm.trans hrk); dsimp only at this; omega
        · intro r
          have hstep : (⟨(((q.val + 1 + r.val) % k) + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) =
              ⟨(q.val + 1 + (r.val + 1)) % k, Nat.mod_lt _ (by omega)⟩ := by
            apply Fin.ext; dsimp only
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1
          have hedge := (hadj ⟨(q.val + 1 + r.val) % k, Nat.mod_lt _ (by omega)⟩).2
          rw [hstep] at hedge
          rcases hedge with hH | ⟨_, hb⟩
          · exact hH
          · exfalso
            have hrk : (⟨r.val, by omega⟩ : Fin k) = ⟨k - 1, by omega⟩ := hv_inj (hb.trans hvk.symm)
            have := congrArg Fin.val hrk; dsimp only at this; omega
    obtain ⟨u, v, hu, hv, hu0, hvk, hL, hR⟩ := hpath
    -- Pigeonhole `SA = {i | H a0 (v i)}` and `SB = {i | H (u i) b0}` inside `Fin k`!
    let SA := (univ : Finset (Fin k)).filter fun i => H a0 (v i)
    let SB := (univ : Finset (Fin k)).filter fun i => H (u i) b0
    have hSA_card : SA.card = (univ.filter (H a0)).card := by
      have hv_surj : Function.Surjective v :=
        (Finite.injective_iff_surjective_of_equiv (Fintype.equivOfCardEq (by rw [Fintype.card_fin, hcardB]))).mp hv
      refine card_bij (fun i _ => v i) ?_ ?_ ?_
      · intro i hi; exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩
      · intro i1 _ i2 _ h; exact hv h
      · intro b hb; obtain ⟨i, rfl⟩ := hv_surj b; exact ⟨i, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hb).2⟩, rfl⟩
    have hSB_card : SB.card = (univ.filter fun a => H a b0).card := by
      have hu_surj : Function.Surjective u :=
        (Finite.injective_iff_surjective_of_equiv (Fintype.equivOfCardEq (by rw [Fintype.card_fin, hcardA]))).mp hu
      refine card_bij (fun i _ => u i) ?_ ?_ ?_
      · intro i hi; exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩
      · intro i1 _ i2 _ h; exact hu h
      · intro a ha; obtain ⟨i, rfl⟩ := hu_surj a; exact ⟨i, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ha).2⟩, rfl⟩
    have hinter : (SA ∩ SB).Nonempty := by
      rw [← card_pos]
      have hcu := card_union_add_card_inter SA SB
      have hun : (SA ∪ SB).card ≤ k := by
        calc (SA ∪ SB).card ≤ (univ : Finset (Fin k)).card := card_le_univ _
          _ = k := by rw [card_univ, Fintype.card_fin]
      omega
    obtain ⟨i, hi⟩ := hinter
    have hAi : H a0 (v i) := (mem_filter.mp (mem_inter.mp hi).1).2
    have hBi : H (u i) b0 := (mem_filter.mp (mem_inter.mp hi).2).2
    have hi0 : 0 < i.val := by
      by_contra h0
      have hEq : i = ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hEq, hu0] at hBi; exact hnot hBi
    have hik : i.val < k - 1 := by
      by_contra hk1
      have hEq : i = ⟨k - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hEq, hvk] at hAi; exact hnot hAi
    exact hno (cycle_of_spanning_path_cross hk u v hu hv hL hR i hi0 hik (hu0.symm ▸ hAi) (hvk.symm ▸ hBi))
  · push Not at huses
    apply hno
    refine ⟨xs, ys, hxs, hys, fun i => ?_⟩
    constructor
    · rcases (hadj i).1 with hH | ⟨ha, hb⟩
      · exact hH
      · exact (huses.1 i ha hb).elim
    · rcases (hadj i).2 with hH | ⟨ha, hb⟩
      · exact hH
      · exact (huses.2 i ha hb).elim

/-- **Preliminary Fact (`AUGMENT_PROOF.md` §A):**
    A non-Hamiltonian balanced bipartite graph on `k × k` (`k ≥ 2`) where every right vertex has
    degree `≥ k - 1` must have a left vertex of degree `≤ 1`! -/
theorem bip_hamiltonian_or_low_deg {k : ℕ} (hk : 2 ≤ k)
    (hcardA : Fintype.card A = k) (hcardB : Fintype.card B = k)
    (H : A → B → Prop) [DecidableRel H]
    (hno : ¬ HasBipCycle H k)
    (hdegB : ∀ b : B, k - 1 ≤ (univ.filter fun a => H a b).card) :
    ∃ a : A, (univ.filter (H a)).card ≤ 1 := by
  by_contra hall
  push Not at hall
  -- Induct on the number of missing pairs `m = #{(a, b) | ¬ H a b}`.
  have hind : ∀ (m : ℕ) (G : A → B → Prop) [DecidableRel G],
      ((univ ×ˢ univ : Finset (A × B)).filter fun p => ¬ G p.1 p.2).card = m →
      (∀ a : A, 2 ≤ (univ.filter (G a)).card) →
      (∀ b : B, k - 1 ≤ (univ.filter fun a => G a b).card) →
      HasBipCycle G k := by
    intro m
    induction m with
    | zero =>
      intro G _ hm _ _
      have hallG : ∀ a b, G a b := by
        intro a b
        by_contra hnot
        have hpos : 0 < ((univ ×ˢ univ : Finset (A × B)).filter fun p => ¬ G p.1 p.2).card :=
          card_pos.mpr ⟨(a, b), mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩, hnot⟩⟩
        omega
      let eA : Fin k ≃ A := (Fintype.equivFinOfCardEq hcardA).symm
      let eB : Fin k ≃ B := (Fintype.equivFinOfCardEq hcardB).symm
      exact ⟨eA, eB, eA.injective, eB.injective, fun i => ⟨hallG _ _, hallG _ _⟩⟩
    | succ m ih =>
      intro G _ hm hA hB
      by_contra hnoG
      have hnon : ((univ ×ˢ univ : Finset (A × B)).filter fun p => ¬ G p.1 p.2).Nonempty :=
        card_pos.mp (by omega)
      obtain ⟨⟨a0, b0⟩, hp⟩ := hnon
      have hnot : ¬ G a0 b0 := (mem_filter.mp hp).2
      let G' : A → B → Prop := fun a b => G a b ∨ (a = a0 ∧ b = b0)
      have hsum : k + 1 ≤ (univ.filter (G a0)).card + (univ.filter fun a => G a b0).card := by
        have h1 := hA a0; have h2 := hB b0; omega
      have hnoG' : ¬ HasBipCycle G' k :=
        add_edge_preserves_no_cycle hk hcardA hcardB hnoG a0 b0 hnot hsum
      have hm' : ((univ ×ˢ univ : Finset (A × B)).filter fun p => ¬ G' p.1 p.2).card = m := by
        have hEq : ((univ ×ˢ univ : Finset (A × B)).filter fun p => ¬ G' p.1 p.2) =
            ((univ ×ˢ univ : Finset (A × B)).filter fun p => ¬ G p.1 p.2).erase (a0, b0) := by
          ext ⟨a, b⟩
          simp only [mem_filter, mem_product, mem_univ, true_and, mem_erase, ne_eq, Prod.mk.injEq, G']
          tauto
        rw [hEq, card_erase_of_mem hp, hm]; omega
      have hA' : ∀ a : A, 2 ≤ (univ.filter (G' a)).card := fun a =>
        (hA a).trans (card_le_card fun b hb => mem_filter.mpr ⟨mem_univ _, Or.inl (mem_filter.mp hb).2⟩)
      have hB' : ∀ b : B, k - 1 ≤ (univ.filter fun a => G' a b).card := fun b =>
        (hB b).trans (card_le_card fun a ha => mem_filter.mpr ⟨mem_univ _, Or.inl (mem_filter.mp ha).2⟩)
      exact hnoG' (ih G' hm' hA' hB')
  exact hno (hind _ H rfl (fun a => by have := hall a; omega) hdegB)

end PreliminaryFact

/-! ## Lemma A: Critical `K_{2k-1, 2k-1}` Classification (`AUGMENT_PROOF.md` §A) -/

section CriticalSquare

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

omit [Fintype α] [Fintype β] in
/-- Gap-ordering cycle lemma (`AUGMENT_PROOF.md` line 18):
    Given `U ⊆ α` (`|U| = m`), `D ⊆ β` (`|D| = k = m + 1`), `t ∉ U`, where `U × D` is all BLUE
    except at most ONE red edge `(u*, y)` (`y ∈ D`), if `t` has two distinct blue neighbours
    `d0 ≠ d1 ∈ D` AND either (a) there is no red defect in `U × D`, or (b) `y ∈ {d0, d1}`, or
    (c) `3 ≤ m`, then there is a BLUE `C_{2k}`! -/
private lemma gap_blue_cycle {k : ℕ} (hk : 3 ≤ k)
    {R : α → β → Prop}
    (U : Finset α) (D : Finset β) (t : α) (y : β)
    (hU : U.card = k - 1) (hD : D.card = k) (ht : t ∉ U) (hyD : y ∈ D)
    (hUD_blue : ∀ u ∈ U, ∀ d ∈ D, d ≠ y → ¬ R u d)
    (hU_atmost1 : ∀ u1 ∈ U, ∀ u2 ∈ U, R u1 y → R u2 y → u1 = u2)
    (d0 d1 : β) (hd0 : d0 ∈ D) (hd1 : d1 ∈ D) (hne : d0 ≠ d1)
    (hBt0 : ¬ R t d0) (hBt1 : ¬ R t d1)
    (hcond : (∀ u ∈ U, ¬ R u y) ∨ y = d0 ∨ y = d1 ∨ 4 ≤ k) :
    HasBipCycle (fun a b => ¬ R a b) k := by
  classical
  let m := k - 1
  -- Build enumerations `fU : Fin m → α` of `U` and `gD : Fin k → β` of `D` with `gD 0 = d0`, `gD m = d1`,
  -- such that for every `r : Fin m`, `¬ R (fU r) (gD r)` and `¬ R (fU r) (gD (r + 1))`!
  have hbuild : ∃ (fU : Fin m → α) (gD : Fin k → β),
      Function.Injective fU ∧ Function.Injective gD ∧
      (∀ r, fU r ∈ U) ∧ (∀ r, gD r ∈ D) ∧
      gD ⟨0, by omega⟩ = d0 ∧ gD ⟨m, by omega⟩ = d1 ∧
      (∀ r : Fin m, ¬ R (fU r) (gD ⟨r.val, by omega⟩) ∧ ¬ R (fU r) (gD ⟨r.val + 1, by omega⟩)) := by
    by_cases hdef : ∃ u0 ∈ U, R u0 y
    · obtain ⟨u0, hu0U, hRu0y⟩ := hdef
      have hother_blue : ∀ u ∈ U, u ≠ u0 → ∀ d ∈ D, ¬ R u d := by
        intro u hu hne_u d hd hRud
        by_cases hdy : d = y
        · exact hne_u (hU_atmost1 u hu u0 hu0U (hdy ▸ hRud) hRu0y)
        · exact hUD_blue u hu d hd hdy hRud
      rcases hcond with hall | rfl | rfl | hk4
      · exact (hall u0 hu0U hRu0y).elim
      · -- `y = d0`: put `gD 0 = y`, `gD m = d1`, and put `u0` at `fU (m - 1)` (touches `gD (m-1)` and `gD m`, neither is `gD 0 = y`!).
        obtain ⟨gD, hgD_inj, hgD_mem, hgD0, hgDm⟩ := finset_enum_ends D hD (by omega) y d1 hyD hd1 hne
        obtain ⟨f0, hf0_inj, hf0_mem, hf0_0⟩ := finset_enum_head U hU (by omega) u0 hu0U
        let fU : Fin m → α := fun r => f0 ⟨(m - 1) - r.val, by omega⟩
        have hfU_inj : Function.Injective fU := fun a b h => by
          have h1 := congrArg Fin.val (hf0_inj h); dsimp only at h1; exact Fin.ext (by omega)
        refine ⟨fU, gD, hfU_inj, hgD_inj, fun r => hf0_mem _, hgD_mem, hgD0, hgDm, fun r => ?_⟩
        by_cases hlast : r.val = m - 1
        · have hne1 : gD ⟨r.val, by omega⟩ ≠ y := fun h => by
            have := congrArg Fin.val (hgD_inj (h.trans hgD0.symm)); dsimp only at this; omega
          have hne2 : gD ⟨r.val + 1, by omega⟩ ≠ y := fun h => by
            have := congrArg Fin.val (hgD_inj (h.trans hgD0.symm)); dsimp only at this; omega
          exact ⟨hUD_blue _ (hf0_mem _) _ (hgD_mem _) hne1, hUD_blue _ (hf0_mem _) _ (hgD_mem _) hne2⟩
        · have hne_u0 : fU r ≠ u0 := fun h => by
            have := congrArg Fin.val (hf0_inj (h.trans hf0_0.symm)); dsimp only at this; omega
          exact ⟨hother_blue _ (hf0_mem _) hne_u0 _ (hgD_mem _),
            hother_blue _ (hf0_mem _) hne_u0 _ (hgD_mem _)⟩
      · -- `y = d1`: put `gD 0 = d0`, `gD m = y`, and put `u0` at `fU 0` (touches `gD 0` and `gD 1`, neither is `gD m = y`!).
        obtain ⟨gD, hgD_inj, hgD_mem, hgD0, hgDm⟩ := finset_enum_ends D hD (by omega) d0 y hd0 hyD hne
        obtain ⟨fU, hfU_inj, hfU_mem, hfU0⟩ := finset_enum_head U hU (by omega) u0 hu0U
        refine ⟨fU, gD, hfU_inj, hgD_inj, hfU_mem, hgD_mem, hgD0, hgDm, fun r => ?_⟩
        by_cases h0 : r.val = 0
        · have hne1 : gD ⟨r.val, by omega⟩ ≠ y := fun h => by
            have := congrArg Fin.val (hgD_inj (h.trans hgDm.symm)); dsimp only at this; omega
          have hne2 : gD ⟨r.val + 1, by omega⟩ ≠ y := fun h => by
            have := congrArg Fin.val (hgD_inj (h.trans hgDm.symm)); dsimp only at this; omega
          exact ⟨hUD_blue _ (hfU_mem _) _ (hgD_mem _) hne1, hUD_blue _ (hfU_mem _) _ (hgD_mem _) hne2⟩
        · have hne_u0 : fU r ≠ u0 := fun h => by
            have := congrArg Fin.val (hfU_inj (h.trans hfU0.symm)); dsimp only at this; omega
          exact ⟨hother_blue _ (hfU_mem _) hne_u0 _ (hgD_mem _),
            hother_blue _ (hfU_mem _) hne_u0 _ (hgD_mem _)⟩
      · -- `4 ≤ k` (`3 ≤ m`): if `y = d0` or `y = d1` handle as above; else place `gD 0 = d0`, `gD 1 = y`, `gD m = d1`, and `fU (m-1) = u0`!
        by_cases hyd0 : y = d0
        · subst hyd0
          obtain ⟨gD, hgD_inj, hgD_mem, hgD0, hgDm⟩ := finset_enum_ends D hD (by omega) y d1 hyD hd1 hne
          obtain ⟨f0, hf0_inj, hf0_mem, hf0_0⟩ := finset_enum_head U hU (by omega) u0 hu0U
          let fU : Fin m → α := fun r => f0 ⟨(m - 1) - r.val, by omega⟩
          have hfU_inj : Function.Injective fU := fun a b h => by
            have h1 := congrArg Fin.val (hf0_inj h); dsimp only at h1; exact Fin.ext (by omega)
          refine ⟨fU, gD, hfU_inj, hgD_inj, fun r => hf0_mem _, hgD_mem, hgD0, hgDm, fun r => ?_⟩
          by_cases hlast : r.val = m - 1
          · have hne1 : gD ⟨r.val, by omega⟩ ≠ y := fun h => by
              have := congrArg Fin.val (hgD_inj (h.trans hgD0.symm)); dsimp only at this; omega
            have hne2 : gD ⟨r.val + 1, by omega⟩ ≠ y := fun h => by
              have := congrArg Fin.val (hgD_inj (h.trans hgD0.symm)); dsimp only at this; omega
            exact ⟨hUD_blue _ (hf0_mem _) _ (hgD_mem _) hne1, hUD_blue _ (hf0_mem _) _ (hgD_mem _) hne2⟩
          · have hne_u0 : fU r ≠ u0 := fun h => by
              have := congrArg Fin.val (hf0_inj (h.trans hf0_0.symm)); dsimp only at this; omega
            exact ⟨hother_blue _ (hf0_mem _) hne_u0 _ (hgD_mem _),
              hother_blue _ (hf0_mem _) hne_u0 _ (hgD_mem _)⟩
        · by_cases hyd1 : y = d1
          · subst hyd1
            obtain ⟨gD, hgD_inj, hgD_mem, hgD0, hgDm⟩ := finset_enum_ends D hD (by omega) d0 y hd0 hyD hne
            obtain ⟨fU, hfU_inj, hfU_mem, hfU0⟩ := finset_enum_head U hU (by omega) u0 hu0U
            refine ⟨fU, gD, hfU_inj, hgD_inj, hfU_mem, hgD_mem, hgD0, hgDm, fun r => ?_⟩
            by_cases h0 : r.val = 0
            · have hne1 : gD ⟨r.val, by omega⟩ ≠ y := fun h => by
                have := congrArg Fin.val (hgD_inj (h.trans hgDm.symm)); dsimp only at this; omega
              have hne2 : gD ⟨r.val + 1, by omega⟩ ≠ y := fun h => by
                have := congrArg Fin.val (hgD_inj (h.trans hgDm.symm)); dsimp only at this; omega
              exact ⟨hUD_blue _ (hfU_mem _) _ (hgD_mem _) hne1, hUD_blue _ (hfU_mem _) _ (hgD_mem _) hne2⟩
            · have hne_u0 : fU r ≠ u0 := fun h => by
                have := congrArg Fin.val (hfU_inj (h.trans hfU0.symm)); dsimp only at this; omega
              exact ⟨hother_blue _ (hfU_mem _) hne_u0 _ (hgD_mem _),
                hother_blue _ (hfU_mem _) hne_u0 _ (hgD_mem _)⟩
          · -- `y ∉ {d0, d1}` and `m ≥ 3`: enumerate `D \ {d0, d1}` with `y` at position `0` (so `gD 1 = y`), and put `u0` at `fU (m - 1)`!
            have hd1' : d1 ∈ D.erase d0 := mem_erase.mpr ⟨hne.symm, hd1⟩
            have hy' : y ∈ (D.erase d0).erase d1 := mem_erase.mpr ⟨hyd1, mem_erase.mpr ⟨hyd0, hyD⟩⟩
            have hrem_card : ((D.erase d0).erase d1).card = k - 2 := by
              rw [card_erase_of_mem hd1', card_erase_of_mem hd0, hD]; omega
            obtain ⟨gMid, hgMid_inj, hgMid_mem, hgMid0⟩ := finset_enum_head ((D.erase d0).erase d1) hrem_card (by omega) y hy'
            let gD : Fin k → β := fun r =>
              if h0 : r.val = 0 then d0
              else if hL : r.val = m then d1
              else gMid ⟨r.val - 1, by omega⟩
            have hgD_inj : Function.Injective gD := by
              intro a b hab; dsimp only [gD] at hab
              split_ifs at hab
              all_goals first
                | exact Fin.ext (by omega)
                | exact (hne hab).elim
                | exact (hne hab.symm).elim
                | exact ((mem_erase.mp (mem_of_mem_erase (hgMid_mem _))).1 hab.symm).elim
                | exact ((mem_erase.mp (mem_of_mem_erase (hgMid_mem _))).1 hab).elim
                | exact ((mem_erase.mp (hgMid_mem _)).1 hab.symm).elim
                | exact ((mem_erase.mp (hgMid_mem _)).1 hab).elim
                | (have h1 := congrArg Fin.val (hgMid_inj hab); dsimp only at h1; exact Fin.ext (by omega))
            have hgD_mem : ∀ r, gD r ∈ D := by
              intro r; dsimp only [gD]; split_ifs
              · exact hd0
              · exact hd1
              · exact mem_of_mem_erase (mem_of_mem_erase (hgMid_mem _))
            have hgD0 : gD ⟨0, by omega⟩ = d0 := by dsimp only [gD]; rw [dite_eq_left rfl]
            have hgDm : gD ⟨m, by omega⟩ = d1 := by dsimp only [gD]; rw [dite_eq_right (by omega), dite_eq_left rfl]
            have hgD1 : gD ⟨1, by omega⟩ = y := by
              dsimp only [gD]; rw [dite_eq_right (by omega), dite_eq_right (by omega)]; exact hgMid0
            obtain ⟨f0, hf0_inj, hf0_mem, hf0_0⟩ := finset_enum_head U hU (by omega) u0 hu0U
            let fU : Fin m → α := fun r => f0 ⟨(m - 1) - r.val, by omega⟩
            have hfU_inj : Function.Injective fU := fun a b h => by
              have h1 := congrArg Fin.val (hf0_inj h); dsimp only at h1; exact Fin.ext (by omega)
            refine ⟨fU, gD, hfU_inj, hgD_inj, fun r => hf0_mem _, hgD_mem, hgD0, hgDm, fun r => ?_⟩
            by_cases hlast : r.val = m - 1
            · have hne1 : gD ⟨r.val, by omega⟩ ≠ y := fun h => by
                have := congrArg Fin.val (hgD_inj (h.trans hgD1.symm)); dsimp only at this; omega
              have hne2 : gD ⟨r.val + 1, by omega⟩ ≠ y := fun h => by
                have := congrArg Fin.val (hgD_inj (h.trans hgD1.symm)); dsimp only at this; omega
              exact ⟨hUD_blue _ (hf0_mem _) _ (hgD_mem _) hne1, hUD_blue _ (hf0_mem _) _ (hgD_mem _) hne2⟩
            · have hne_u0 : fU r ≠ u0 := fun h => by
                have := congrArg Fin.val (hf0_inj (h.trans hf0_0.symm)); dsimp only at this; omega
              exact ⟨hother_blue _ (hf0_mem _) hne_u0 _ (hgD_mem _),
                hother_blue _ (hf0_mem _) hne_u0 _ (hgD_mem _)⟩
    · -- No red defect: ALL of `U × D` is blue!
      push Not at hdef
      obtain ⟨fU, hfU_inj, hfU_mem⟩ := finset_enum U hU
      obtain ⟨gD, hgD_inj, hgD_mem, hgD0, hgDm⟩ := finset_enum_ends D hD (by omega) d0 d1 hd0 hd1 hne
      refine ⟨fU, gD, hfU_inj, hgD_inj, hfU_mem, hgD_mem, hgD0, hgDm, fun r => ?_⟩
      have hall_blue : ∀ u ∈ U, ∀ d ∈ D, ¬ R u d := fun u hu d hd => by
        by_cases hdy : d = y
        · exact hdy ▸ hdef u hu
        · exact hUD_blue u hu d hd hdy
      exact ⟨hall_blue _ (hfU_mem _) _ (hgD_mem _), hall_blue _ (hfU_mem _) _ (hgD_mem _)⟩
  obtain ⟨fU, gD, hfU_inj, hgD_inj, hfU_mem, _, hgD0, hgDm, hgap⟩ := hbuild
  let xs : Fin k → α := fun i => if h0 : i.val = 0 then t else fU ⟨i.val - 1, by omega⟩
  refine ⟨xs, gD, ?_, hgD_inj, ?_⟩
  · intro a b hab; dsimp only [xs] at hab
    split_ifs at hab with ha hb hb
    · exact Fin.ext (by omega)
    · exact (ht (hab ▸ hfU_mem _)).elim
    · exact (ht (hab.symm ▸ hfU_mem _)).elim
    · have h1 := congrArg Fin.val (hfU_inj hab); dsimp only at h1; exact Fin.ext (by omega)
  · intro i
    dsimp only [xs]
    by_cases h0 : i.val = 0
    · rw [dite_eq_left h0]
      have h1 : (i.val + 1) % k = 1 := by rw [h0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
      rw [dite_eq_right (by omega)]
      have hi0 : i = ⟨0, by omega⟩ := Fin.ext h0
      have hsub0 : (⟨(i.val + 1) % k - 1, by omega⟩ : Fin m) = ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hsub0, hi0, hgD0]
      exact ⟨hBt0, by simpa [hgD0] using (hgap ⟨0, by omega⟩).1⟩
    · by_cases hlast : i.val < m
      · rw [dite_eq_right h0]
        have hnext : (i.val + 1) % k = i.val + 1 := Nat.mod_eq_of_lt (by omega)
        rw [dite_eq_right (by omega)]
        have h1 := (hgap ⟨i.val - 1, by omega⟩).2
        have h2 := (hgap ⟨i.val, by omega⟩).1
        have hidx1 : (⟨(⟨i.val - 1, by omega⟩ : Fin m).val + 1, by omega⟩ : Fin k) = i := Fin.ext (by dsimp only; omega)
        have hidx2 : (⟨(⟨i.val, by omega⟩ : Fin m).val, by omega⟩ : Fin k) = i := Fin.ext rfl
        have hsub : (⟨(i.val + 1) % k - 1, by omega⟩ : Fin m) = ⟨i.val, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [hidx1] at h1; rw [hidx2] at h2; rw [hsub]
        exact ⟨h1, h2⟩
      · rw [dite_eq_right h0]
        have hwrap : (i.val + 1) % k = 0 := by rw [show i.val + 1 = k by omega, Nat.mod_self]
        rw [dite_eq_left hwrap]
        have him : i = ⟨m, by omega⟩ := Fin.ext (by dsimp only; omega)
        have hsubm : (⟨i.val - 1, by omega⟩ : Fin m) = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
        have h1 := (hgap ⟨m - 1, by omega⟩).2
        have hidx1 : (⟨(⟨m - 1, by omega⟩ : Fin m).val + 1, by omega⟩ : Fin k) = ⟨m, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        have hgDi : gD i = d1 := by rw [him, hgDm]
        rw [hidx1, hgDm] at h1; rw [hsubm, hgDi]
        exact ⟨h1, hBt1⟩

omit [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] in
/-- Helper: explicit 3-row, 3-column bipartite 6-cycle constructor for the `k = 3` (`m = 2`) check
    in `AUGMENT_PROOF.md` line 20! -/
private lemma bip_cycle_three {P : α → β → Prop}
    (a0 a1 a2 : α) (b0 b1 b2 : β)
    (ha01 : a0 ≠ a1) (ha02 : a0 ≠ a2) (ha12 : a1 ≠ a2)
    (hb01 : b0 ≠ b1) (hb02 : b0 ≠ b2) (hb12 : b1 ≠ b2)
    (e00 : P a0 b0) (e10 : P a1 b0) (e11 : P a1 b1) (e21 : P a2 b1) (e22 : P a2 b2) (e02 : P a0 b2) :
    HasBipCycle P 3 := by
  let xs : Fin 3 → α := fun i => match i with | ⟨0, _⟩ => a0 | ⟨1, _⟩ => a1 | ⟨2, _⟩ => a2
  let ys : Fin 3 → β := fun i => match i with | ⟨0, _⟩ => b0 | ⟨1, _⟩ => b1 | ⟨2, _⟩ => b2
  refine ⟨xs, ys, ?_, ?_, ?_⟩
  · intro i j h; fin_cases i <;> fin_cases j <;> simp only [xs] at h ⊢
    all_goals
      first
      | rfl
      | exact (ha01 h).elim
      | exact (ha02 h).elim
      | exact (ha12 h).elim
      | exact (ha01 h.symm).elim
      | exact (ha02 h.symm).elim
      | exact (ha12 h.symm).elim
  · intro i j h; fin_cases i <;> fin_cases j <;> simp only [ys] at h ⊢
    all_goals
      first
      | rfl
      | exact (hb01 h).elim
      | exact (hb02 h).elim
      | exact (hb12 h).elim
      | exact (hb01 h.symm).elim
      | exact (hb02 h.symm).elim
      | exact (hb12 h.symm).elim
  · intro i; fin_cases i <;> simp only [xs, ys]
    · exact ⟨e00, e10⟩
    · exact ⟨e11, e21⟩
    · exact ⟨e22, e02⟩

/-- **Lemma A (`AUGMENT_PROOF.md` §A, Oriented Red Rectangle Version):**
    Given a `C_{2k}`-free 2-colouring `R : α → β → Prop` on `K_{2k-1, 2k-1}` (`k ≥ 3`) with a
    red `K_{k, k-1}` (`U0 × V`), we obtain BOTH:
    1. A balanced 4-rectangle decomposition `A₁ ⊔ A₂ ⊔ {x} = univ`, `B₁ ⊔ B₂ ⊔ {y} = univ`
       (`|Aᵢ| = |Bᵢ| = k - 1`) with `AᵢBᵢ` all RED and `AᵢB_{3-i}` all BLUE; AND
    2. The exact two-hub critical square normal form (either as given with `x(B₁ ∪ B₂)` red, `xy`
       blue, `y(A₁ ∪ A₂)` blue with `≤ 1` exception, OR in the colour-and-side dual with `y(A₁ ∪ A₂)`
       all blue, `xy` red, and `x(B₁ ∪ B₂)` red with `≤ 1` exception)! -/
theorem lemmaA_of_red_rect {k : ℕ} (hk : 3 ≤ k)
    (hcardA : Fintype.card α = 2 * k - 1) (hcardB : Fintype.card β = 2 * k - 1)
    (R : α → β → Prop) [DecidableRel R]
    (hnoR : ¬ HasBipCycle R k)
    (hnoB : ¬ HasBipCycle (fun a b => ¬ R a b) k)
    (U0 : Finset α) (V : Finset β)
    (hU0 : U0.card = k) (hV : V.card = k - 1)
    (hrect : ∀ a ∈ U0, ∀ b ∈ V, R a b) :
    ∃ (A1 A2 : Finset α) (x : α) (B1 B2 : Finset β) (y : β),
      A1.card = k - 1 ∧ A2.card = k - 1 ∧ Disjoint A1 A2 ∧ x ∉ A1 ∧ x ∉ A2 ∧
      insert x (A1 ∪ A2) = univ ∧
      B1.card = k - 1 ∧ B2.card = k - 1 ∧ Disjoint B1 B2 ∧ y ∉ B1 ∧ y ∉ B2 ∧
      insert y (B1 ∪ B2) = univ ∧
      (∀ a ∈ A1, ∀ b ∈ B1, R a b) ∧ (∀ a ∈ A2, ∀ b ∈ B2, R a b) ∧
      (∀ a ∈ A1, ∀ b ∈ B2, ¬ R a b) ∧ (∀ a ∈ A2, ∀ b ∈ B1, ¬ R a b) ∧
      (((∀ b ∈ B1 ∪ B2, R x b) ∧ ¬ R x y ∧ ((A1 ∪ A2).filter fun a => R a y).card ≤ 1) ∨
       ((∀ a ∈ A1 ∪ A2, ¬ R a y) ∧ R x y ∧ ((B1 ∪ B2).filter fun b => ¬ R x b).card ≤ 1)) := by
  classical
  let m := k - 1
  let T : Finset α := univ \ U0
  let D : Finset β := univ \ V
  have hT_card : T.card = m := by rw [card_sdiff_of_subset (subset_univ _), card_univ, hcardA, hU0]; omega
  have hD_card : D.card = k := by rw [card_sdiff_of_subset (subset_univ _), card_univ, hcardB, hV]; omega
  -- Step 1 (`AUGMENT_PROOF.md` line 16): every `d ∈ D` has `≤ 1` RED neighbour in `U0`, hence `≥ k - 1` BLUE neighbours!
  have hD_red_le1 : ∀ d ∈ D, (U0.filter fun a => R a d).card ≤ 1 := fun d hd =>
    complete_rect_extra_label_deg_le_one (by omega) U0 V (by omega) hV hrect hnoR d (mem_sdiff.mp hd).2
  -- Apply Preliminary Fact in BLUE on `U0 × D` (`k × k`) to select `x ∈ U0` with `≤ 1` BLUE neighbour in `D`!
  let Hblue : {a // a ∈ U0} → {d // d ∈ D} → Prop := fun a d => ¬ R a.val d.val
  have hnoHblue : ¬ HasBipCycle Hblue k := fun h =>
    hnoB (h.map Subtype.val Subtype.val Subtype.val_injective Subtype.val_injective (fun _ _ h => h))
  have hdegD_blue : ∀ d : {d // d ∈ D}, k - 1 ≤ (univ.filter fun a : {a // a ∈ U0} => Hblue a d).card := by
    intro d
    have h1 := hD_red_le1 d.val d.property
    have hsum := card_filter_add_not U0 (fun a => R a d.val)
    have heq : (univ.filter fun a : {a // a ∈ U0} => Hblue a d).card =
        (U0.filter fun a => ¬ R a d.val).card := by
      refine card_bij (fun a _ => a.val) ?_ ?_ ?_
      · intro a ha; exact mem_filter.mpr ⟨a.property, (mem_filter.mp ha).2⟩
      · intro a1 _ a2 _ h; exact Subtype.ext h
      · intro a ha; exact ⟨⟨a, (mem_filter.mp ha).1⟩, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ha).2⟩, rfl⟩
    omega
  obtain ⟨⟨x, hxU0⟩, hx_blue_le1'⟩ :=
    bip_hamiltonian_or_low_deg (by omega) (by rw [Fintype.card_coe, hU0]) (by rw [Fintype.card_coe, hD_card])
      Hblue hnoHblue hdegD_blue
  have hx_blue_le1 : (D.filter fun d => ¬ R x d).card ≤ 1 := by
    have heq : (D.filter fun d => ¬ R x d).card = (univ.filter (Hblue ⟨x, hxU0⟩)).card := by
      refine card_bij (fun d hd => ⟨d, (mem_filter.mp hd).1⟩) ?_ ?_ ?_
      · intro d hd; exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hd).2⟩
      · intro d1 _ d2 _ h; exact congrArg Subtype.val h
      · intro d hd; exact ⟨d.val, mem_filter.mpr ⟨d.property, (mem_filter.mp hd).2⟩, rfl⟩
    omega
  -- Choose `y ∈ D` to be the unique blue neighbour of `x` in `D` if one exists, else any element of `D`.
  have hy_ex : ∃ y ∈ D, ∀ d ∈ D, d ≠ y → R x d := by
    by_cases hnon : (D.filter fun d => ¬ R x d).Nonempty
    · obtain ⟨y, hy⟩ := hnon
      refine ⟨y, (mem_filter.mp hy).1, fun d hd hne => ?_⟩
      by_contra hblue
      have h2 : 2 ≤ (D.filter fun d => ¬ R x d).card :=
        one_lt_card.mpr ⟨y, hy, d, mem_filter.mpr ⟨hd, hblue⟩, hne.symm⟩
      omega
    · rw [not_nonempty_iff_eq_empty] at hnon
      obtain ⟨y, hy⟩ := card_pos.mp (by omega : 0 < D.card)
      refine ⟨y, hy, fun d hd _ => ?_⟩
      by_contra hblue
      have hmem : d ∈ D.filter fun d => ¬ R x d := mem_filter.mpr ⟨hd, hblue⟩
      rw [hnon] at hmem; exact notMem_empty _ hmem
  obtain ⟨y, hyD, hxW_red⟩ := hy_ex
  let U : Finset α := U0.erase x
  let W : Finset β := D.erase y
  have hU_card : U.card = m := by rw [card_erase_of_mem hxU0, hU0]
  have hW_card : W.card = m := by rw [card_erase_of_mem hyD, hD_card]
  -- Every `w ∈ W` has `R x w`, so by `hD_red_le1`, `U × W` is 100% BLUE!
  have hUW_blue : ∀ u ∈ U, ∀ d ∈ D, d ≠ y → ¬ R u d := by
    intro u hu d hd hne hRud
    have hRxd : R x d := hxW_red d hd hne
    have hne_ux : u ≠ x := (mem_erase.mp hu).1
    have h2 : 2 ≤ (U0.filter fun a => R a d).card :=
      one_lt_card.mpr ⟨u, mem_filter.mpr ⟨mem_of_mem_erase hu, hRud⟩,
        x, mem_filter.mpr ⟨hxU0, hRxd⟩, hne_ux⟩
    have := hD_red_le1 d hd; omega
  have hU_atmost1_y : ∀ u1 ∈ U, ∀ u2 ∈ U, R u1 y → R u2 y → u1 = u2 := by
    intro u1 hu1 u2 hu2 h1 h2
    by_contra hne
    have hcard2 : 2 ≤ (U0.filter fun a => R a y).card :=
      one_lt_card.mpr ⟨u1, mem_filter.mpr ⟨mem_of_mem_erase hu1, h1⟩,
        u2, mem_filter.mpr ⟨mem_of_mem_erase hu2, h2⟩, hne⟩
    have := hD_red_le1 y hyD; omega
  -- Also if there IS a red defect `R u y` (`u ∈ U`), then `¬ R x y` (blue!).
  have hdef_implies_xy_blue : ∀ u ∈ U, R u y → ¬ R x y := by
    intro u hu hRuy hRxy
    have hne_ux : u ≠ x := (mem_erase.mp hu).1
    have h2 : 2 ≤ (U0.filter fun a => R a y).card :=
      one_lt_card.mpr ⟨u, mem_filter.mpr ⟨mem_of_mem_erase hu, hRuy⟩,
        x, mem_filter.mpr ⟨hxU0, hRxy⟩, hne_ux⟩
    have := hD_red_le1 y hyD; omega
  -- Step 2 (`AUGMENT_PROOF.md` lines 18 & 20): EVERY `t ∈ T` has AT MOST ONE blue neighbour in `D`!
  have hT_blue_le1 : ∀ t ∈ T, (D.filter fun d => ¬ R t d).card ≤ 1 := by
    intro t ht
    by_contra hgt
    have ht_notU : t ∉ U := fun h => (mem_sdiff.mp ht).2 (mem_of_mem_erase h)
    have h2 : 1 < (D.filter fun d => ¬ R t d).card := by omega
    obtain ⟨d0, hd0, d1, hd1, hne_d⟩ := one_lt_card.mp h2
    have hd0D : d0 ∈ D := (mem_filter.mp hd0).1
    have hd1D : d1 ∈ D := (mem_filter.mp hd1).1
    have hBt0 : ¬ R t d0 := (mem_filter.mp hd0).2
    have hBt1 : ¬ R t d1 := (mem_filter.mp hd1).2
    -- Only case not immediately killed by `gap_blue_cycle`: `k = 3`, defect `R u y` present, `t` red to `y` and blue to both of `W`!
    by_cases hfast : (∀ u ∈ U, ¬ R u y) ∨ y = d0 ∨ y = d1 ∨ 4 ≤ k
    · exact hnoB (gap_blue_cycle hk U D t y hU_card hD_card ht_notU hyD hUW_blue hU_atmost1_y
        d0 d1 hd0D hd1D hne_d hBt0 hBt1 hfast)
    · -- Now `k = 3` (`m = 2`), `R t y` holds (else swap `d0 := y`!), and there is a defect `u ∈ U` with `R u y`!
      push Not at hfast
      obtain ⟨⟨u, huU, hRuy⟩, hy_ne0, hy_ne1, hklt⟩ := hfast
      have hk3 : k = 3 := by omega
      have hBxy : ¬ R x y := hdef_implies_xy_blue u huU hRuy
      have hRty : R t y := by
        by_contra hBty
        exact hnoB (gap_blue_cycle hk U D t y hU_card hD_card ht_notU hyD hUW_blue hU_atmost1_y
          y d0 hyD hd0D hy_ne0 hBty hBt0 (Or.inr (Or.inl rfl)))
      -- Enumerate the exact 2-element sets `V = {v, v'}`, `U = {u, u'}`, `T = {t, t'}`!
      have hV2 : V.card = 2 := by omega
      have hU2 : U.card = 2 := by omega
      have hT2 : T.card = 2 := by omega
      obtain ⟨v, hvV, v', hv'V, hne_v⟩ := one_lt_card.mp (by omega : 1 < V.card)
      obtain ⟨u', hu'U⟩ := card_pos.mp (by rw [card_erase_of_mem huU, hU2]; omega : 0 < (U.erase u).card)
      have hne_u : u' ≠ u := (mem_erase.mp hu'U).1
      have hu'U' : u' ∈ U := mem_of_mem_erase hu'U
      have hBu'y : ¬ R u' y := fun h => hne_u (hU_atmost1_y u' hu'U' u huU h hRuy)
      obtain ⟨t', ht'T⟩ := card_pos.mp (by rw [card_erase_of_mem ht, hT2]; omega : 0 < (T.erase t).card)
      have hne_t : t' ≠ t := (mem_erase.mp ht'T).1
      have ht'T' : t' ∈ T := mem_of_mem_erase ht'T
      -- Pairwise distinctness of rows `{t, t', x, u, u'}` and columns `{v, v', d0, d1, y}`:
      have ht_ne_x : t ≠ x := fun h => (mem_sdiff.mp ht).2 (h ▸ hxU0)
      have ht_ne_u : t ≠ u := fun h => (mem_sdiff.mp ht).2 (h ▸ mem_of_mem_erase huU)
      have ht_ne_u' : t ≠ u' := fun h => (mem_sdiff.mp ht).2 (h ▸ mem_of_mem_erase hu'U')
      have ht'_ne_x : t' ≠ x := fun h => (mem_sdiff.mp ht'T').2 (h ▸ hxU0)
      have ht'_ne_u : t' ≠ u := fun h => (mem_sdiff.mp ht'T').2 (h ▸ mem_of_mem_erase huU)
      have ht'_ne_u' : t' ≠ u' := fun h => (mem_sdiff.mp ht'T').2 (h ▸ mem_of_mem_erase hu'U')
      have hu_ne_x : u ≠ x := (mem_erase.mp huU).1
      have hv_ne_y : v ≠ y := fun h => (mem_sdiff.mp hyD).2 (h ▸ hvV)
      have hv'_ne_y : v' ≠ y := fun h => (mem_sdiff.mp hyD).2 (h ▸ hv'V)
      have hv_ne_d0 : v ≠ d0 := fun h => (mem_sdiff.mp hd0D).2 (h ▸ hvV)
      have hv'_ne_d0 : v' ≠ d0 := fun h => (mem_sdiff.mp hd0D).2 (h ▸ hv'V)
      have hv_ne_d1 : v ≠ d1 := fun h => (mem_sdiff.mp hd1D).2 (h ▸ hvV)
      have hv'_ne_d1 : v' ≠ d1 := fun h => (mem_sdiff.mp hd1D).2 (h ▸ hv'V)
      -- Claim 1: `t'` is BLUE to `v` (if `R t' v`, then `t'` can't see `y`, `d0`, or `d1` in red, giving `t' D` all blue!).
      have hBt'v : ¬ R t' v := by
        intro hRt'v
        have hBt'y : ¬ R t' y := fun hRt'y => hnoR (hk3 ▸ bip_cycle_three t' x u v v' y
          ht'_ne_x ht'_ne_u hu_ne_x.symm hne_v hv_ne_y hv'_ne_y
          hRt'v (hrect x hxU0 v hvV) (hrect x hxU0 v' hv'V) (hrect u (mem_of_mem_erase huU) v' hv'V) hRuy hRt'y)
        have hBt'd0 : ¬ R t' d0 := fun hRt'd0 => hnoR (hk3 ▸ bip_cycle_three t' u x v v' d0
          ht'_ne_u ht'_ne_x hu_ne_x hne_v hv_ne_d0 hv'_ne_d0
          hRt'v (hrect u (mem_of_mem_erase huU) v hvV) (hrect u (mem_of_mem_erase huU) v' hv'V)
          (hrect x hxU0 v' hv'V) (hxW_red d0 hd0D hy_ne0.symm) hRt'd0)
        exact hnoB (gap_blue_cycle hk U D t' y hU_card hD_card
          (fun h => (mem_sdiff.mp ht'T').2 (mem_of_mem_erase h)) hyD hUW_blue hU_atmost1_y
          y d0 hyD hd0D hy_ne0 hBt'y hBt'd0 (Or.inr (Or.inl rfl)))
      -- Claim 2: `t` is BLUE to `v` (`R t v` closes `t, v, x, v', u, y, t` in RED!).
      have hBtv : ¬ R t v := fun hRtv => hnoR (hk3 ▸ bip_cycle_three t x u v v' y
        ht_ne_x ht_ne_u hu_ne_x.symm hne_v hv_ne_y hv'_ne_y
        hRtv (hrect x hxU0 v hvV) (hrect x hxU0 v' hv'V) (hrect u (mem_of_mem_erase huU) v' hv'V) hRuy hRty)
      -- Claim 3: `t' d0` is RED (else blue `t', v, t, d1, u, d0, t'`).
      have hRt'd0 : R t' d0 := by
        by_contra hBt'd0
        exact hnoB (hk3 ▸ bip_cycle_three t' t u v d1 d0
          hne_t ht'_ne_u ht_ne_u hv_ne_d1 hv_ne_d0 hne_d.symm
          hBt'v hBtv hBt1 (hUW_blue u huU d1 hd1D hy_ne1.symm) (hUW_blue u huU d0 hd0D hy_ne0.symm) hBt'd0)
      -- Claim 4: `t' y` is RED (else blue `t', v, t, d0, u', y, t'`).
      have hRt'y : R t' y := by
        by_contra hBt'y
        exact hnoB (hk3 ▸ bip_cycle_three t' t u' v d0 y
          hne_t ht'_ne_u' ht_ne_u' hv_ne_d0 hv_ne_y hy_ne0.symm
          hBt'v hBtv hBt0 (hUW_blue u' hu'U' d0 hd0D hy_ne0.symm) hBu'y hBt'y)
      -- Final contradiction: RED 6-cycle `t', d0, x, v, u, y, t'`!
      exact hnoR (hk3 ▸ bip_cycle_three t' x u d0 v y
        ht'_ne_x ht'_ne_u hu_ne_x.symm hv_ne_d0.symm hy_ne0.symm hv_ne_y
        hRt'd0 (hxW_red d0 hd0D hy_ne0.symm) (hrect x hxU0 v hvV)
        (hrect u (mem_of_mem_erase huU) v hvV) hRuy hRt'y)
  -- Step 3 (`AUGMENT_PROOF.md` line 22): Every `t ∈ T` sees at least `m - 1 ≥ 1` RED neighbours in `W`,
  -- and `T × V` is 100% BLUE!
  have hT_red_in_W : ∀ t ∈ T, ∃ w ∈ W, R t w := by
    intro t ht
    have h1 := hT_blue_le1 t ht
    have hW_blue : (W.filter fun w => ¬ R t w).card ≤ 1 :=
      (card_le_card (filter_subset_filter _ (erase_subset y D))).trans h1
    have hsum := card_filter_add_not W (fun w => R t w)
    obtain ⟨w, hw⟩ := card_pos.mp (by omega : 0 < (W.filter fun w => R t w).card)
    exact ⟨w, (mem_filter.mp hw).1, (mem_filter.mp hw).2⟩
  have hTV_blue : ∀ t ∈ T, ∀ v ∈ V, ¬ R t v := by
    intro t ht v hv hRtv
    obtain ⟨w, hwW, hRtw⟩ := hT_red_in_W t ht
    have hwD : w ∈ D := mem_of_mem_erase hwW
    have hw_ne_y : w ≠ y := (mem_erase.mp hwW).1
    have hRxw : R x w := hxW_red w hwD hw_ne_y
    -- Close RED `C_{2k}`: `t, w, x, v_1, u_1, ..., u_{m-1}, v, t`!
    obtain ⟨Usub, hUsub_sub, hUsub_card⟩ := exists_subset_card_eq (by omega : m - 1 ≤ U.card)
    obtain ⟨fU, hfU_inj, hfU_mem⟩ := finset_enum Usub hUsub_card
    obtain ⟨gV, hgV_inj, hgV_mem⟩ := finset_enum (V.erase v) (by rw [card_erase_of_mem hv, hV])
    let xs : Fin k → α := fun i =>
      if h0 : i.val = 0 then t else if h1 : i.val = 1 then x else fU ⟨i.val - 2, by omega⟩
    let ys : Fin k → β := fun i =>
      if h0 : i.val = 0 then w else if hlt : i.val < k - 1 then gV ⟨i.val - 1, by omega⟩ else v
    have ht_ne_x : t ≠ x := fun h => (mem_sdiff.mp ht).2 (h ▸ hxU0)
    have ht_notU : ∀ r, fU r ≠ t := fun r h => (mem_sdiff.mp ht).2 (h ▸ mem_of_mem_erase (hUsub_sub (hfU_mem r)))
    have hx_notU : ∀ r, fU r ≠ x := fun r h => (mem_erase.mp (hUsub_sub (hfU_mem r))).1 h
    have hw_notV : w ∉ V := (mem_sdiff.mp hwD).2
    apply hnoR
    refine ⟨xs, ys, ?_, ?_, ?_⟩
    · intro a b hab; dsimp only [xs] at hab; split_ifs at hab
      all_goals first
        | exact Fin.ext (by omega)
        | exact (ht_ne_x hab).elim
        | exact (ht_ne_x hab.symm).elim
        | exact (ht_notU _ hab.symm).elim
        | exact (ht_notU _ hab).elim
        | exact (hx_notU _ hab.symm).elim
        | exact (hx_notU _ hab).elim
        | (have h1 := congrArg Fin.val (hfU_inj hab); dsimp only at h1; exact Fin.ext (by omega))
    · intro a b hab; dsimp only [ys] at hab; split_ifs at hab
      all_goals first
        | exact Fin.ext (by omega)
        | exact (hw_notV (hab ▸ mem_of_mem_erase (hgV_mem _))).elim
        | exact (hw_notV (hab.symm ▸ mem_of_mem_erase (hgV_mem _))).elim
        | exact (hw_notV (hab ▸ hv)).elim
        | exact (hw_notV (hab.symm ▸ hv)).elim
        | exact ((mem_erase.mp (hgV_mem _)).1 hab).elim
        | exact ((mem_erase.mp (hgV_mem _)).1 hab.symm).elim
        | (have h1 := congrArg Fin.val (hgV_inj hab); dsimp only at h1; exact Fin.ext (by omega))
    · intro i
      by_cases h0 : i.val = 0
      · dsimp only [xs, ys]; rw [dite_eq_left h0, dite_eq_left h0]
        have h1 : (i.val + 1) % k = 1 := by rw [h0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
        rw [dite_eq_right (by omega), dite_eq_left (by omega)]
        exact ⟨hRtw, hRxw⟩
      · by_cases hlt : i.val < k - 1
        · have hVmem : gV ⟨i.val - 1, by omega⟩ ∈ V := mem_of_mem_erase (hgV_mem _)
          have hys_i : ys i = gV ⟨i.val - 1, by omega⟩ := by dsimp only [ys]; rw [dite_eq_right h0, dite_eq_left hlt]
          have hxs_in_U0 : ∀ r : Fin k, r.val ≠ 0 → xs r ∈ U0 := by
            intro r hr; dsimp only [xs]; rw [dite_eq_right hr]; split_ifs
            · exact hxU0
            · exact mem_of_mem_erase (hUsub_sub (hfU_mem _))
          have hnext : (i.val + 1) % k = i.val + 1 := Nat.mod_eq_of_lt (by omega)
          rw [hys_i]
          exact ⟨hrect _ (hxs_in_U0 i h0) _ hVmem,
            hrect _ (hxs_in_U0 ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩ (by dsimp only; omega)) _ hVmem⟩
        · dsimp only [xs, ys]
          rw [dite_eq_right h0, dite_eq_right (by omega : ¬ (i.val = 1)), dite_eq_right h0, dite_eq_right hlt]
          have hwrap : (i.val + 1) % k = 0 := by rw [show i.val + 1 = k by omega, Nat.mod_self]
          rw [dite_eq_left hwrap]
          exact ⟨hrect _ (mem_of_mem_erase (hUsub_sub (hfU_mem _))) v hv, hRtv⟩
  -- Step 4: Split on whether there is a red defect `(u0, y)` in `U × {y}` (`AUGMENT_PROOF.md` lines 22 & 24)!
  by_cases hdef : ∃ u0 ∈ U, R u0 y
  · -- Branch 1: defect `u0 ∈ U` with `R u0 y` (and hence `¬ R x y`!).
    obtain ⟨u0, hu0U, hRu0y⟩ := hdef
    have hBxy : ¬ R x y := hdef_implies_xy_blue u0 hu0U hRu0y
    -- Every `t ∈ T` has `¬ R t y` (blue!), hence `T × W` is 100% RED!
    have hTy_blue : ∀ t ∈ T, ¬ R t y := by
      intro t ht hRty
      obtain ⟨w, hwW, hRtw⟩ := hT_red_in_W t ht
      have hwD : w ∈ D := mem_of_mem_erase hwW
      have hw_ne_y : w ≠ y := (mem_erase.mp hwW).1
      have hRxw : R x w := hxW_red w hwD hw_ne_y
      -- Close RED `C_{2k}`: `t, w, x, (m-1 of V) & (m-2 of U\{u0}), u0, y, t`!
      obtain ⟨Urem, hUrem_sub, hUrem_card⟩ :=
        exists_subset_card_eq (s := U.erase u0) (n := m - 2) (by rw [card_erase_of_mem hu0U, hU_card]; omega)
      obtain ⟨fU, hfU_inj, hfU_mem⟩ := finset_enum Urem hUrem_card
      obtain ⟨Vsub, hVsub_sub, hVsub_card⟩ := exists_subset_card_eq (by omega : m - 1 ≤ V.card)
      obtain ⟨gV, hgV_inj, hgV_mem⟩ := finset_enum Vsub hVsub_card
      let xs : Fin k → α := fun i =>
        if h0 : i.val = 0 then t
        else if h1 : i.val = 1 then x
        else if hlt : i.val < k - 1 then fU ⟨i.val - 2, by omega⟩
        else u0
      let ys : Fin k → β := fun i =>
        if h0 : i.val = 0 then w
        else if hlt : i.val < k - 1 then gV ⟨i.val - 1, by omega⟩
        else y
      have ht_ne_x : t ≠ x := fun h => (mem_sdiff.mp ht).2 (h ▸ hxU0)
      have ht_ne_u0 : t ≠ u0 := fun h => (mem_sdiff.mp ht).2 (h ▸ mem_of_mem_erase hu0U)
      have hu0_ne_x : u0 ≠ x := (mem_erase.mp hu0U).1
      have hUrem_ne_t : ∀ r, fU r ≠ t := fun r h => (mem_sdiff.mp ht).2 (h ▸ mem_of_mem_erase (mem_of_mem_erase (hUrem_sub (hfU_mem r))))
      have hUrem_ne_x : ∀ r, fU r ≠ x := fun r h => (mem_erase.mp (mem_of_mem_erase (hUrem_sub (hfU_mem r)))).1 h
      have hUrem_ne_u0 : ∀ r, fU r ≠ u0 := fun r h => (mem_erase.mp (hUrem_sub (hfU_mem r))).1 h
      have hw_notV : w ∉ V := (mem_sdiff.mp hwD).2
      have hy_notV : y ∉ V := (mem_sdiff.mp hyD).2
      apply hnoR
      refine ⟨xs, ys, ?_, ?_, ?_⟩
      · intro a b hab; dsimp only [xs] at hab; split_ifs at hab
        all_goals first
          | exact Fin.ext (by omega)
          | exact (ht_ne_x hab).elim | exact (ht_ne_x hab.symm).elim
          | exact (ht_ne_u0 hab).elim | exact (ht_ne_u0 hab.symm).elim
          | exact (hu0_ne_x hab).elim | exact (hu0_ne_x hab.symm).elim
          | exact (hUrem_ne_t _ hab).elim | exact (hUrem_ne_t _ hab.symm).elim
          | exact (hUrem_ne_x _ hab).elim | exact (hUrem_ne_x _ hab.symm).elim
          | exact (hUrem_ne_u0 _ hab).elim | exact (hUrem_ne_u0 _ hab.symm).elim
          | (have h1 := congrArg Fin.val (hfU_inj hab); dsimp only at h1; exact Fin.ext (by omega))
      · intro a b hab; dsimp only [ys] at hab; split_ifs at hab
        all_goals first
          | exact Fin.ext (by omega)
          | exact (hw_ne_y hab).elim | exact (hw_ne_y hab.symm).elim
          | exact (hw_notV (hab ▸ hVsub_sub (hgV_mem _))).elim
          | exact (hw_notV (hab.symm ▸ hVsub_sub (hgV_mem _))).elim
          | exact (hy_notV (hab ▸ hVsub_sub (hgV_mem _))).elim
          | exact (hy_notV (hab.symm ▸ hVsub_sub (hgV_mem _))).elim
          | (have h1 := congrArg Fin.val (hgV_inj hab); dsimp only at h1; exact Fin.ext (by omega))
      · intro i
        by_cases h0 : i.val = 0
        · dsimp only [xs, ys]; rw [dite_eq_left h0, dite_eq_left h0]
          have h1 : (i.val + 1) % k = 1 := by rw [h0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
          rw [dite_eq_right (by omega), dite_eq_left (by omega)]
          exact ⟨hRtw, hRxw⟩
        · by_cases hlt : i.val < k - 1
          · have hVmem : gV ⟨i.val - 1, by omega⟩ ∈ V := hVsub_sub (hgV_mem _)
            have hys_i : ys i = gV ⟨i.val - 1, by omega⟩ := by dsimp only [ys]; rw [dite_eq_right h0, dite_eq_left hlt]
            have hxs_in_U0 : ∀ r : Fin k, r.val ≠ 0 → xs r ∈ U0 := by
              intro r hr; dsimp only [xs]; rw [dite_eq_right hr]; split_ifs
              · exact hxU0
              · exact mem_of_mem_erase (mem_of_mem_erase (hUrem_sub (hfU_mem _)))
              · exact mem_of_mem_erase hu0U
            have hnext : (i.val + 1) % k = i.val + 1 := Nat.mod_eq_of_lt (by omega)
            rw [hys_i]
            exact ⟨hrect _ (hxs_in_U0 i h0) _ hVmem,
              hrect _ (hxs_in_U0 ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩ (by dsimp only; omega)) _ hVmem⟩
          · dsimp only [xs, ys]
            rw [dite_eq_right h0, dite_eq_right (by omega : ¬ (i.val = 1)), dite_eq_right hlt, dite_eq_right h0, dite_eq_right hlt]
            have hwrap : (i.val + 1) % k = 0 := by rw [show i.val + 1 = k by omega, Nat.mod_self]
            rw [dite_eq_left hwrap]
            exact ⟨hRu0y, hRty⟩
    have hTW_red : ∀ t ∈ T, ∀ w ∈ W, R t w := by
      intro t ht w hw
      by_contra hBtw
      have hne_wy : w ≠ y := (mem_erase.mp hw).1
      have h2 : 2 ≤ (D.filter fun d => ¬ R t d).card :=
        one_lt_card.mpr ⟨w, mem_filter.mpr ⟨mem_of_mem_erase hw, hBtw⟩,
          y, mem_filter.mpr ⟨hyD, hTy_blue t ht⟩, hne_wy⟩
      have := hT_blue_le1 t ht; omega
    -- Assemble exact Lemma A output (Branch 1, NO swap needed!).
    have hUT_disj : Disjoint U T := Disjoint.mono_left (erase_subset x U0) disjoint_sdiff_self_right
    have hVW_disj : Disjoint V W := Disjoint.mono_right (erase_subset y D) disjoint_sdiff_self_right
    have hUT_cov : insert x (U ∪ T) = univ := by
      ext a; simp only [mem_insert, mem_union, mem_erase, mem_sdiff, mem_univ, true_and, iff_true, U, T]
      by_cases h1 : a = x
      · exact Or.inl h1
      · by_cases h2 : a ∈ U0
        · exact Or.inr (Or.inl ⟨h1, h2⟩)
        · exact Or.inr (Or.inr h2)
    have hVW_cov : insert y (V ∪ W) = univ := by
      ext b; simp only [mem_insert, mem_union, mem_erase, mem_sdiff, mem_univ, true_and, iff_true, W, D]
      by_cases h1 : b = y
      · exact Or.inl h1
      · by_cases h2 : b ∈ V
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr ⟨h1, h2⟩)
    refine ⟨U, T, x, V, W, y, hU_card, hT_card, hUT_disj, notMem_erase x U0,
      fun h => (mem_sdiff.mp h).2 hxU0, hUT_cov,
      hV, hW_card, hVW_disj, (mem_sdiff.mp hyD).2, notMem_erase y D, hVW_cov,
      fun a ha b hb => hrect a (mem_of_mem_erase ha) b hb,
      hTW_red,
      fun a ha b hb => hUW_blue a ha b (mem_of_mem_erase hb) (mem_erase.mp hb).1,
      hTV_blue,
      Or.inl ⟨?_, hBxy, ?_⟩⟩
    · intro b hb; rcases mem_union.mp hb with hbV | hbW
      · exact hrect x hxU0 b hbV
      · exact hxW_red b (mem_of_mem_erase hbW) (mem_erase.mp hbW).1
    · have hsub : ((U ∪ T).filter fun a => R a y) ⊆ {u0} := by
        intro a ha
        obtain ⟨haUT, hRay⟩ := mem_filter.mp ha
        rcases mem_union.mp haUT with haU | haT
        · exact mem_singleton.mpr (hU_atmost1_y a haU u0 hu0U hRay hRu0y)
        · exact (hTy_blue a haT hRay).elim
      calc ((U ∪ T).filter fun a => R a y).card ≤ ({u0} : Finset α).card := card_le_card hsub
        _ = 1 := card_singleton u0
  · -- Branch 2: NO red defect in `U × {y}`, so `U × D` is 100% BLUE (`AUGMENT_PROOF.md` line 24)!
    push Not at hdef
    have hUD_all_blue : ∀ u ∈ U, ∀ d ∈ D, ¬ R u d := fun u hu d hd => by
      by_cases hdy : d = y
      · exact hdy ▸ hdef u hu
      · exact hUW_blue u hu d hd hdy
    -- Claim 2a: No two disjoint blue edges `(t1, d1)` and `(t2, d2)` from `T` to `D`!
    have hno_disj_blue : ∀ t1 ∈ T, ∀ t2 ∈ T, ∀ d1 ∈ D, ∀ d2 ∈ D,
        t1 ≠ t2 → d1 ≠ d2 → ¬ R t1 d1 → ¬ R t2 d2 → False := by
      intro t1 ht1 t2 ht2 d1 hd1 d2 hd2 hne_t hne_d hB1 hB2
      obtain ⟨u, huU⟩ := card_pos.mp (by omega : 0 < U.card)
      obtain ⟨fT, hfT_inj, hfT_mem, hfT0, hfTlast⟩ :=
        finset_enum_ends T hT_card (by omega) t1 t2 ht1 ht2 hne_t
      obtain ⟨Vsub, hVsub_sub, hVsub_card⟩ := exists_subset_card_eq (by omega : m - 1 ≤ V.card)
      obtain ⟨gV, hgV_inj, hgV_mem⟩ := finset_enum Vsub hVsub_card
      let xs : Fin k → α := fun i => if h0 : i.val = 0 then u else fT ⟨i.val - 1, by omega⟩
      let ys : Fin k → β := fun i =>
        if h0 : i.val = 0 then d1 else if hlt : i.val < k - 1 then gV ⟨i.val - 1, by omega⟩ else d2
      have hu_notT : u ∉ T := fun h => (mem_sdiff.mp h).2 (mem_of_mem_erase huU)
      have hd1_notV : d1 ∉ V := (mem_sdiff.mp hd1).2
      have hd2_notV : d2 ∉ V := (mem_sdiff.mp hd2).2
      apply hnoB
      refine ⟨xs, ys, ?_, ?_, ?_⟩
      · intro a b hab; dsimp only [xs] at hab; split_ifs at hab
        all_goals first
          | exact Fin.ext (by omega)
          | exact (hu_notT (hab ▸ hfT_mem _)).elim
          | exact (hu_notT (hab.symm ▸ hfT_mem _)).elim
          | (have h1 := congrArg Fin.val (hfT_inj hab); dsimp only at h1; exact Fin.ext (by omega))
      · intro a b hab; dsimp only [ys] at hab; split_ifs at hab
        all_goals first
          | exact Fin.ext (by omega)
          | exact (hne_d hab).elim | exact (hne_d hab.symm).elim
          | exact (hd1_notV (hab ▸ hVsub_sub (hgV_mem _))).elim
          | exact (hd1_notV (hab.symm ▸ hVsub_sub (hgV_mem _))).elim
          | exact (hd2_notV (hab ▸ hVsub_sub (hgV_mem _))).elim
          | exact (hd2_notV (hab.symm ▸ hVsub_sub (hgV_mem _))).elim
          | (have h1 := congrArg Fin.val (hgV_inj hab); dsimp only at h1; exact Fin.ext (by omega))
      · intro i; dsimp only [xs, ys]
        by_cases h0 : i.val = 0
        · rw [dite_eq_left h0, dite_eq_left h0]
          have h1 : (i.val + 1) % k = 1 := by rw [h0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
          rw [dite_eq_right (by omega)]
          have hsub0 : (⟨(i.val + 1) % k - 1, by omega⟩ : Fin m) = ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [hsub0, hfT0]
          exact ⟨hUD_all_blue u huU d1 hd1, hB1⟩
        · by_cases hlt : i.val < k - 1
          · rw [dite_eq_right h0, dite_eq_right h0, dite_eq_left hlt]
            have hnext : (i.val + 1) % k = i.val + 1 := Nat.mod_eq_of_lt (by omega)
            rw [dite_eq_right (by omega)]
            exact ⟨hTV_blue _ (hfT_mem _) _ (hVsub_sub (hgV_mem _)),
              hTV_blue _ (hfT_mem _) _ (hVsub_sub (hgV_mem _))⟩
          · rw [dite_eq_right h0, dite_eq_right h0, dite_eq_right hlt]
            have hwrap : (i.val + 1) % k = 0 := by rw [show i.val + 1 = k by omega, Nat.mod_self]
            rw [dite_eq_left hwrap]
            have hsublast : (⟨i.val - 1, by omega⟩ : Fin m) = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
            rw [hsublast, hfTlast]
            exact ⟨hB2, hUD_all_blue u huU d2 hd2⟩
    -- Claim 2b: Apply Preliminary Fact in RED on `(T ∪ {x}) × D` (`k × k`, transposed) to get a column `z ∈ D`
    -- with RED degree `≤ 1` in `T ∪ {x}`!
    let Tx : Finset α := insert x T
    have hx_notT : x ∉ T := fun h => (mem_sdiff.mp h).2 hxU0
    have hTx_card : Tx.card = k := by rw [card_insert_of_notMem hx_notT, hT_card]; omega
    let HredT : {d // d ∈ D} → {a // a ∈ Tx} → Prop := fun d a => R a.val d.val
    have hnoHredT : ¬ HasBipCycle HredT k := fun h =>
      hnoR (HasBipCycle.symm (h.map Subtype.val Subtype.val Subtype.val_injective Subtype.val_injective (fun _ _ h => h)))
    have hdegTx_red : ∀ a : {a // a ∈ Tx}, k - 1 ≤ (univ.filter fun d : {d // d ∈ D} => HredT d a).card := by
      intro a
      have hbl1 : (D.filter fun d => ¬ R a.val d).card ≤ 1 := by
        rcases mem_insert.mp a.property with hax | haT
        · rw [hax]; exact hx_blue_le1
        · exact hT_blue_le1 a.val haT
      have hsum := card_filter_add_not D (fun d => R a.val d)
      have heq : (univ.filter fun d : {d // d ∈ D} => HredT d a).card =
          (D.filter fun d => R a.val d).card := by
        refine card_bij (fun d _ => d.val) ?_ ?_ ?_
        · intro d hd; exact mem_filter.mpr ⟨d.property, (mem_filter.mp hd).2⟩
        · intro d1 _ d2 _ h; exact Subtype.ext h
        · intro d hd; exact ⟨⟨d, (mem_filter.mp hd).1⟩, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hd).2⟩, rfl⟩
      omega
    obtain ⟨⟨z, hzD⟩, hz_red_le1'⟩ :=
      bip_hamiltonian_or_low_deg (by omega) (by rw [Fintype.card_coe, hD_card]) (by rw [Fintype.card_coe, hTx_card])
        HredT hnoHredT hdegTx_red
    have hz_red_le1 : (Tx.filter fun a => R a z).card ≤ 1 := by
      have heq : (Tx.filter fun a => R a z).card = (univ.filter (HredT ⟨z, hzD⟩)).card := by
        refine card_bij (fun a ha => ⟨a, (mem_filter.mp ha).1⟩) ?_ ?_ ?_
        · intro a ha; exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ha).2⟩
        · intro a1 _ a2 _ h; exact congrArg Subtype.val h
        · intro a ha; exact ⟨a.val, mem_filter.mpr ⟨a.property, (mem_filter.mp ha).2⟩, rfl⟩
      omega
    -- Some `t0 ∈ T` sees `z` in blue!
    have hex_t0 : ∃ t0 ∈ T, ¬ R t0 z := by
      have hT_red_z : (T.filter fun a => R a z).card ≤ 1 :=
        (card_le_card (filter_subset_filter _ (subset_insert x T))).trans hz_red_le1
      have hsum := card_filter_add_not T (fun a => R a z)
      obtain ⟨t0, ht0⟩ := card_pos.mp (by omega : 0 < (T.filter fun a => ¬ R a z).card)
      exact ⟨t0, (mem_filter.mp ht0).1, (mem_filter.mp ht0).2⟩
    obtain ⟨t0, ht0T, hBt0z⟩ := hex_t0
    -- Therefore EVERY `t ∈ T` is RED to every `w ∈ W' := D.erase z`!
    let W' : Finset β := D.erase z
    have hW'_card : W'.card = m := by rw [card_erase_of_mem hzD, hD_card]
    have hTW'_red : ∀ t ∈ T, ∀ w ∈ W', R t w := by
      intro t ht w hw
      by_contra hBtw
      have hwD : w ∈ D := mem_of_mem_erase hw
      have hne_wz : w ≠ z := (mem_erase.mp hw).1
      by_cases hteq : t = t0
      · subst hteq
        have h2 : 2 ≤ (D.filter fun d => ¬ R t d).card :=
          one_lt_card.mpr ⟨w, mem_filter.mpr ⟨hwD, hBtw⟩, z, mem_filter.mpr ⟨hzD, hBt0z⟩, hne_wz⟩
        have := hT_blue_le1 t ht; omega
      · exact hno_disj_blue t ht t0 ht0T w hwD z hzD hteq hne_wz hBtw hBt0z
    -- Common set identities for `A1 = U, A2 = T, x` and `B1 = V, B2 = W', y = z`:
    have hUT_disj : Disjoint U T := Disjoint.mono_left (erase_subset x U0) disjoint_sdiff_self_right
    have hVW'_disj : Disjoint V W' := Disjoint.mono_right (erase_subset z D) disjoint_sdiff_self_right
    have hUT_cov : insert x (U ∪ T) = univ := by
      ext a; simp only [mem_insert, mem_union, mem_erase, mem_sdiff, mem_univ, true_and, iff_true, U, T]
      by_cases h1 : a = x
      · exact Or.inl h1
      · by_cases h2 : a ∈ U0
        · exact Or.inr (Or.inl ⟨h1, h2⟩)
        · exact Or.inr (Or.inr h2)
    have hVW'_cov : insert z (V ∪ W') = univ := by
      ext b; simp only [mem_insert, mem_union, mem_erase, mem_sdiff, mem_univ, true_and, iff_true, W', D]
      by_cases h1 : b = z
      · exact Or.inl h1
      · by_cases h2 : b ∈ V
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr ⟨h1, h2⟩)
    refine ⟨U, T, x, V, W', z, hU_card, hT_card, hUT_disj, notMem_erase x U0,
      fun h => (mem_sdiff.mp h).2 hxU0, hUT_cov,
      hV, hW'_card, hVW'_disj, (mem_sdiff.mp hzD).2, notMem_erase z D, hVW'_cov,
      fun a ha b hb => hrect a (mem_of_mem_erase ha) b hb,
      hTW'_red,
      fun a ha b hb => hUD_all_blue a ha b (mem_of_mem_erase hb),
      hTV_blue, ?_⟩
    by_cases hRxz : R x z
    · -- Subcase 2b (`R x z` RED): `z` is 100% BLUE to `U ∪ T`, and `x` has `≤ 1` BLUE edge in `V ∪ W'`!
      right
      refine ⟨?_, hRxz, ?_⟩
      · intro a ha
        rcases mem_union.mp ha with haU | haT
        · exact hUD_all_blue a haU z hzD
        · intro hRaz
          have hne_ax : a ≠ x := fun h => hx_notT (h ▸ haT)
          have h2 : 2 ≤ (Tx.filter fun u => R u z).card :=
            one_lt_card.mpr ⟨a, mem_filter.mpr ⟨mem_insert_of_mem haT, hRaz⟩,
              x, mem_filter.mpr ⟨mem_insert_self x T, hRxz⟩, hne_ax⟩
          omega
      · have hsub : ((V ∪ W').filter fun b => ¬ R x b) ⊆ D.filter fun d => ¬ R x d := by
          intro b hb
          obtain ⟨hbVW, hBxb⟩ := mem_filter.mp hb
          rcases mem_union.mp hbVW with hbV | hbW'
          · exact (hBxb (hrect x hxU0 b hbV)).elim
          · exact mem_filter.mpr ⟨mem_of_mem_erase hbW', hBxb⟩
        exact (card_le_card hsub).trans hx_blue_le1
    · -- Subcase 2a (`¬ R x z` BLUE): `x` is 100% RED to `V ∪ W'`, and `z` has `≤ 1` RED edge in `U ∪ T`!
      left
      refine ⟨?_, hRxz, ?_⟩
      · intro b hb
        rcases mem_union.mp hb with hbV | hbW'
        · exact hrect x hxU0 b hbV
        · by_contra hBxb
          have hne_bz : b ≠ z := (mem_erase.mp hbW').1
          have h2 : 2 ≤ (D.filter fun d => ¬ R x d).card :=
            one_lt_card.mpr ⟨b, mem_filter.mpr ⟨mem_of_mem_erase hbW', hBxb⟩,
              z, mem_filter.mpr ⟨hzD, hRxz⟩, hne_bz⟩
          omega
      · have hsub : ((U ∪ T).filter fun a => R a z) ⊆ Tx.filter fun a => R a z := by
          intro a ha
          obtain ⟨haUT, hRaz⟩ := mem_filter.mp ha
          rcases mem_union.mp haUT with haU | haT
          · exact (hUD_all_blue a haU z hzD hRaz).elim
          · exact mem_filter.mpr ⟨mem_insert_of_mem haT, hRaz⟩
        exact (card_le_card hsub).trans hz_red_le1

/-- **Unconditional All-`k ≥ 3` Four-Rectangle & Critical-Square Theorem (`Prop 2 + Lemma A`):**
    In EVERY `C_{2k}`-free 2-colouring `R : α → β → Prop` of `K_{2k-1, 2k-1}` (`k ≥ 3`),
    there ALWAYS exist disjoint `(k - 1)`-sets `A₁, A₂ ⊆ α` (`A₁ ⊔ A₂ ⊔ {x} = univ`) and
    `B₁, B₂ ⊆ β` (`B₁ ⊔ B₂ ⊔ {y} = univ`) such that `A₁B₁, A₂B₂` are monochromatic in one colour
    and `A₁B₂, A₂B₁` are monochromatic in the other colour (plus the exact two-hub normal form)! -/
theorem critical_square_unconditional {k : ℕ} (hk : 3 ≤ k)
    (hcardA : Fintype.card α = 2 * k - 1) (hcardB : Fintype.card β = 2 * k - 1)
    (R : α → β → Prop) [DecidableRel R]
    (hnoR : ¬ HasBipCycle R k)
    (hnoB : ¬ HasBipCycle (fun a b => ¬ R a b) k) :
    ∃ (A1 A2 : Finset α) (x : α) (B1 B2 : Finset β) (y : β),
      A1.card = k - 1 ∧ A2.card = k - 1 ∧ Disjoint A1 A2 ∧ x ∉ A1 ∧ x ∉ A2 ∧
      insert x (A1 ∪ A2) = univ ∧
      B1.card = k - 1 ∧ B2.card = k - 1 ∧ Disjoint B1 B2 ∧ y ∉ B1 ∧ y ∉ B2 ∧
      insert y (B1 ∪ B2) = univ ∧
      (∀ a ∈ A1, ∀ b ∈ B1, R a b) ∧ (∀ a ∈ A2, ∀ b ∈ B2, R a b) ∧
      (∀ a ∈ A1, ∀ b ∈ B2, ¬ R a b) ∧ (∀ a ∈ A2, ∀ b ∈ B1, ¬ R a b) ∧
      (((∀ b ∈ B1 ∪ B2, R x b) ∧ ¬ R x y ∧ ((A1 ∪ A2).filter fun a => R a y).card ≤ 1) ∨
       ((∀ a ∈ A1 ∪ A2, ¬ R a y) ∧ R x y ∧ ((B1 ∪ B2).filter fun b => ¬ R x b).card ≤ 1) ∨
       ((∀ b ∈ B1 ∪ B2, ¬ R x b) ∧ R x y ∧ ((A1 ∪ A2).filter fun a => ¬ R a y).card ≤ 1) ∨
       ((∀ a ∈ A1 ∪ A2, R a y) ∧ ¬ R x y ∧ ((B1 ∪ B2).filter fun b => R x b).card ≤ 1)) := by
  obtain ⟨col, U0, V, hU0, hV, hrect⟩ :=
    prop2_square_monochromatic_rect hk (by omega) hcardB R hnoR hnoB
  cases col
  · -- Blue `K_{k, k-1}` (`¬ R`): apply `lemmaA_of_red_rect` to `¬ R` and swap `B1, B2`!
    have hnoNNR : ¬ HasBipCycle (fun a b => ¬ ¬ R a b) k :=
      fun h => hnoR (h.mono fun _ _ hnn => not_not.mp hnn)
    obtain ⟨A1, A2, x, B1, B2, y, hA1, hA2, hAd, hx1, hx2, hAc,
      hB1, hB2, hBd, hy1, hy2, hBc, h11, h22, h12, h21, hhub⟩ :=
      lemmaA_of_red_rect hk hcardA hcardB (fun a b => ¬ R a b) hnoB hnoNNR U0 V hU0 hV hrect
    -- Swap `B1` and `B2` so `A1 B1` and `A2 B2` are RED (`R`), and `A1 B2` and `A2 B1` are BLUE (`¬ R`)!
    refine ⟨A1, A2, x, B2, B1, y, hA1, hA2, hAd, hx1, hx2, hAc,
      hB2, hB1, hBd.symm, hy2, hy1, by rwa [union_comm],
      fun a ha b hb => not_not.mp (h12 a ha b hb),
      fun a ha b hb => not_not.mp (h21 a ha b hb),
      h11, h22, ?_⟩
    rcases hhub with ⟨hxb, hxy, hydeg⟩ | ⟨hya, hxy, hxdeg⟩
    · right; right; left
      refine ⟨fun b hb => hxb b (by rwa [union_comm] at hb), not_not.mp hxy, hydeg⟩
    · right; right; right
      refine ⟨fun a ha => not_not.mp (hya a ha), hxy, ?_⟩
      have heq : ((B2 ∪ B1).filter fun b => R x b) = ((B1 ∪ B2).filter fun b => ¬ ¬ R x b) := by
        ext b; simp [union_comm]
      rw [heq]; exact hxdeg
  · -- Red `K_{k, k-1}` (`R`): directly from `lemmaA_of_red_rect`!
    obtain ⟨A1, A2, x, B1, B2, y, hA1, hA2, hAd, hx1, hx2, hAc,
      hB1, hB2, hBd, hy1, hy2, hBc, h11, h22, h12, h21, hhub⟩ :=
      lemmaA_of_red_rect hk hcardA hcardB R hnoR hnoB U0 V hU0 hV hrect
    refine ⟨A1, A2, x, B1, B2, y, hA1, hA2, hAd, hx1, hx2, hAc,
      hB1, hB2, hBd, hy1, hy2, hBc, h11, h22, h12, h21, ?_⟩
    rcases hhub with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)

/-- **Converse of Lemma A (`AUGMENT_PROOF.md` line 12):**
    Every two-hub colouring of the Lemma A normal form (even with one exceptional red edge `u* y`!)
    avoids `C_{2k}` in BOTH red and blue for all `k ≥ 2`! -/
theorem critical_square_avoids {k : ℕ} (hk : 2 ≤ k)
    (R : α → β → Prop) [DecidableRel R]
    (A1 A2 : Finset α) (x : α) (B1 B2 : Finset β) (y : β)
    (hA1 : A1.card = k - 1) (hA2 : A2.card = k - 1) (hAd : Disjoint A1 A2)
    (hx1 : x ∉ A1) (hx2 : x ∉ A2) (hAc : insert x (A1 ∪ A2) = univ)
    (hB1 : B1.card = k - 1) (hB2 : B2.card = k - 1) (hBd : Disjoint B1 B2)
    (hy1 : y ∉ B1) (hy2 : y ∉ B2) (hBc : insert y (B1 ∪ B2) = univ)
    (h11 : ∀ a ∈ A1, ∀ b ∈ B1, R a b) (h22 : ∀ a ∈ A2, ∀ b ∈ B2, R a b)
    (h12 : ∀ a ∈ A1, ∀ b ∈ B2, ¬ R a b) (h21 : ∀ a ∈ A2, ∀ b ∈ B1, ¬ R a b)
    (hxB : ∀ b ∈ B1 ∪ B2, R x b) (hxy : ¬ R x y)
    (hy_deg : ((A1 ∪ A2).filter fun a => R a y).card ≤ 1) :
    ¬ HasBipCycle R k ∧ ¬ HasBipCycle (fun a b => ¬ R a b) k := by
  classical
  -- Build bipartite `SimpleGraph (α ⊕ β)` for red (`G_R`) and blue (`G_B`) and apply `no_cycle_of_one_hub`!
  let GR : SimpleGraph (α ⊕ β) :=
    { Adj := fun u v => match u, v with
        | Sum.inl a, Sum.inr b => R a b
        | Sum.inr b, Sum.inl a => R a b
        | _, _ => False
      symm := ⟨by rintro (a | b) (a' | b') h <;> exact h⟩
      loopless := ⟨by rintro (a | b) h <;> exact h⟩ }
  let GB : SimpleGraph (α ⊕ β) :=
    { Adj := fun u v => match u, v with
        | Sum.inl a, Sum.inr b => ¬ R a b
        | Sum.inr b, Sum.inl a => ¬ R a b
        | _, _ => False
      symm := ⟨by rintro (a | b) (a' | b') h <;> exact h⟩
      loopless := ⟨by rintro (a | b) h <;> exact h⟩ }
  constructor
  · -- Red: `y` has red degree `≤ 1` (`¬ R x y` and at most one red edge into `A1 ∪ A2`),
    -- so `Sum.inr y` cannot lie on any red `C_{2k}`! Deleting `Sum.inl x` leaves `A1 ⊕ B1` and `A2 ⊕ B2` (size `2k - 2`)!
    intro hcyc
    have hcopy : cycleGraph (2 * k) ⊑ GR :=
      hcyc.to_cycleGraph hk Sum.inl Sum.inr Sum.inl_injective Sum.inr_injective (fun _ _ h => by cases h) (fun _ _ h => h)
    obtain ⟨v, hv_inj, hv_adj⟩ := (cycle_copy_iff_mod (by omega) GR).mp hcopy
    have hy_not : ∀ p : Fin (2 * k), v p ≠ Sum.inr y := by
      intro p hp
      let pNext : Fin (2 * k) := ⟨(p.val + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩
      let pPrev : Fin (2 * k) := ⟨(p.val + (2 * k - 1)) % (2 * k), Nat.mod_lt _ (by omega)⟩
      have h1 : GR.Adj (Sum.inr y) (v pNext) := hp ▸ hv_adj p
      have h2 : GR.Adj (Sum.inr y) (v pPrev) := by
        have hpr := hv_adj pPrev
        have hstep : (⟨(pPrev.val + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩ : Fin (2 * k)) = p := by
          apply Fin.ext; dsimp only [pPrev]
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
              show p.val + (2 * k - 1) + 1 = p.val + 2 * k by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt p.isLt]
        rw [hstep, hp] at hpr; exact hpr.symm
      have hne_idx : pNext ≠ pPrev := by
        intro h; have hv := congrArg Fin.val h; dsimp only [pNext, pPrev] at hv
        have hpLt := p.isLt
        by_cases h0 : p.val = 0
        · rw [h0, Nat.zero_add, Nat.zero_add, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
        · by_cases htop : p.val = 2 * k - 1
          · rw [htop, show 2 * k - 1 + 1 = 2 * k by omega, Nat.mod_self,
                show 2 * k - 1 + (2 * k - 1) = 2 * k + (2 * k - 2) by omega,
                Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hv; omega
          · rw [Nat.mod_eq_of_lt (by omega),
                show p.val + (2 * k - 1) = 2 * k + (p.val - 1) by omega,
                Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hv; omega
      have hne_v : v pNext ≠ v pPrev := fun h => hne_idx (hv_inj h)
      cases hv1 : v pNext with
      | inr b => rw [hv1] at h1; exact h1
      | inl a1 => cases hv2 : v pPrev with
        | inr b => rw [hv2] at h2; exact h2
        | inl a2 =>
          rw [hv1] at h1; rw [hv2] at h2
          have hne_a : a1 ≠ a2 := fun h => hne_v (by rw [hv1, hv2, h])
          have ha1 : a1 ∈ A1 ∪ A2 := by
            have hmem : a1 ∈ insert x (A1 ∪ A2) := by rw [hAc]; exact mem_univ _
            rcases mem_insert.mp hmem with rfl | h'
            · exact (hxy h1).elim
            · exact h'
          have ha2 : a2 ∈ A1 ∪ A2 := by
            have hmem : a2 ∈ insert x (A1 ∪ A2) := by rw [hAc]; exact mem_univ _
            rcases mem_insert.mp hmem with rfl | h'
            · exact (hxy h2).elim
            · exact h'
          have hcard2 : 2 ≤ ((A1 ∪ A2).filter fun a => R a y).card :=
            one_lt_card.mpr ⟨a1, mem_filter.mpr ⟨ha1, h1⟩, a2, mem_filter.mpr ⟨ha2, h2⟩, hne_a⟩
          omega
    let G' : SimpleGraph {u : α ⊕ β // u ≠ Sum.inr y} := GR.comap Subtype.val
    have hcopy' : cycleGraph (2 * k) ⊑ G' :=
      (cycle_copy_iff_mod (by omega) G').mpr
        ⟨fun p => ⟨v p, hy_not p⟩, fun p q h => hv_inj (congrArg Subtype.val h), fun p => hv_adj p⟩
    let h' : {u : α ⊕ β // u ≠ Sum.inr y} := ⟨Sum.inl x, by intro h; cases h⟩
    let P1 : Finset {u : α ⊕ β // u ≠ Sum.inr y} := univ.filter fun u => match u.val with | Sum.inl a => a ∈ A1 | Sum.inr b => b ∈ B1
    let P2 : Finset {u : α ⊕ β // u ≠ Sum.inr y} := univ.filter fun u => match u.val with | Sum.inl a => a ∈ A2 | Sum.inr b => b ∈ B2
    have hP1_le : P1.card ≤ 2 * k - 2 := by
      have hle : P1.card ≤ (A1.disjSum B1).card :=
        card_le_card_of_injOn Subtype.val (by
          rintro ⟨a | b, _⟩ hu
          · exact mem_disjSum.mpr (Or.inl ⟨a, (mem_filter.mp hu).2, rfl⟩)
          · exact mem_disjSum.mpr (Or.inr ⟨b, (mem_filter.mp hu).2, rfl⟩))
          (fun _ _ _ _ h => Subtype.ext h)
      rw [card_disjSum, hA1, hB1] at hle; omega
    have hP2_le : P2.card ≤ 2 * k - 2 := by
      have hle : P2.card ≤ (A2.disjSum B2).card :=
        card_le_card_of_injOn Subtype.val (by
          rintro ⟨a | b, _⟩ hu
          · exact mem_disjSum.mpr (Or.inl ⟨a, (mem_filter.mp hu).2, rfl⟩)
          · exact mem_disjSum.mpr (Or.inr ⟨b, (mem_filter.mp hu).2, rfl⟩))
          (fun _ _ _ _ h => Subtype.ext h)
      rw [card_disjSum, hA2, hB2] at hle; omega
    refine no_cycle_of_one_hub (by omega) h' P1 P2 hP1_le hP2_le ?_ ?_ ?_ hcopy'
    · rintro ⟨a | b, hne_y⟩ hne_x
      · have hmem : a ∈ insert x (A1 ∪ A2) := by rw [hAc]; exact mem_univ _
        rcases mem_insert.mp hmem with rfl | h12'
        · exact (hne_x (Subtype.ext rfl)).elim
        · rcases mem_union.mp h12' with h1 | h2
          · exact Or.inl (mem_filter.mpr ⟨mem_univ _, h1⟩)
          · exact Or.inr (mem_filter.mpr ⟨mem_univ _, h2⟩)
      · have hmem : b ∈ insert y (B1 ∪ B2) := by rw [hBc]; exact mem_univ _
        rcases mem_insert.mp hmem with rfl | h12'
        · exact (hne_y rfl).elim
        · rcases mem_union.mp h12' with h1 | h2
          · exact Or.inl (mem_filter.mpr ⟨mem_univ _, h1⟩)
          · exact Or.inr (mem_filter.mpr ⟨mem_univ _, h2⟩)
    · rintro ⟨a | b, _⟩ hu ⟨a' | b', _⟩ hw hadj
      · exact hadj
      · exact h12 a (mem_filter.mp hu).2 b' (mem_filter.mp hw).2 hadj
      · exact h21 a' (mem_filter.mp hw).2 b (mem_filter.mp hu).2 hadj
      · exact hadj
    · rw [Finset.disjoint_left]
      rintro ⟨a | b, _⟩ h1 h2
      · exact Finset.disjoint_left.mp hAd (mem_filter.mp h1).2 (mem_filter.mp h2).2
      · exact Finset.disjoint_left.mp hBd (mem_filter.mp h1).2 (mem_filter.mp h2).2
  · -- Blue: `x` has blue degree `1` (ONLY `y`, since `x(B1 ∪ B2)` is all red!),
    -- so `Sum.inl x` cannot lie on any blue `C_{2k}`! Deleting `Sum.inr y` leaves `A1 ⊕ B2` and `A2 ⊕ B1` (size `2k - 2`)!
    intro hcyc
    have hcopy : cycleGraph (2 * k) ⊑ GB :=
      hcyc.to_cycleGraph hk Sum.inl Sum.inr Sum.inl_injective Sum.inr_injective (fun _ _ h => by cases h) (fun _ _ h => h)
    obtain ⟨v, hv_inj, hv_adj⟩ := (cycle_copy_iff_mod (by omega) GB).mp hcopy
    have hx_not : ∀ p : Fin (2 * k), v p ≠ Sum.inl x := by
      intro p hp
      let pNext : Fin (2 * k) := ⟨(p.val + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩
      let pPrev : Fin (2 * k) := ⟨(p.val + (2 * k - 1)) % (2 * k), Nat.mod_lt _ (by omega)⟩
      have h1 : GB.Adj (Sum.inl x) (v pNext) := hp ▸ hv_adj p
      have h2 : GB.Adj (Sum.inl x) (v pPrev) := by
        have hpr := hv_adj pPrev
        have hstep : (⟨(pPrev.val + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩ : Fin (2 * k)) = p := by
          apply Fin.ext; dsimp only [pPrev]
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
              show p.val + (2 * k - 1) + 1 = p.val + 2 * k by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt p.isLt]
        rw [hstep, hp] at hpr; exact hpr.symm
      have hEq_y : ∀ w, GB.Adj (Sum.inl x) w → w = Sum.inr y := by
        rintro (a | b) hw
        · exact hw.elim
        · have hmem : b ∈ insert y (B1 ∪ B2) := by rw [hBc]; exact mem_univ _
          rcases mem_insert.mp hmem with rfl | hb12
          · rfl
          · exact (hw (hxB b hb12)).elim
      have hne_idx : pNext ≠ pPrev := by
        intro h; have hv := congrArg Fin.val h; dsimp only [pNext, pPrev] at hv
        have hpLt := p.isLt
        by_cases h0 : p.val = 0
        · rw [h0, Nat.zero_add, Nat.zero_add, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
        · by_cases htop : p.val = 2 * k - 1
          · rw [htop, show 2 * k - 1 + 1 = 2 * k by omega, Nat.mod_self,
                show 2 * k - 1 + (2 * k - 1) = 2 * k + (2 * k - 2) by omega,
                Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hv; omega
          · rw [Nat.mod_eq_of_lt (by omega),
                show p.val + (2 * k - 1) = 2 * k + (p.val - 1) by omega,
                Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hv; omega
      exact hne_idx (hv_inj ((hEq_y _ h1).trans (hEq_y _ h2).symm))
    let G' : SimpleGraph {u : α ⊕ β // u ≠ Sum.inl x} := GB.comap Subtype.val
    have hcopy' : cycleGraph (2 * k) ⊑ G' :=
      (cycle_copy_iff_mod (by omega) G').mpr
        ⟨fun p => ⟨v p, hx_not p⟩, fun p q h => hv_inj (congrArg Subtype.val h), fun p => hv_adj p⟩
    let h' : {u : α ⊕ β // u ≠ Sum.inl x} := ⟨Sum.inr y, by intro h; cases h⟩
    let Q1 : Finset {u : α ⊕ β // u ≠ Sum.inl x} := univ.filter fun u => match u.val with | Sum.inl a => a ∈ A1 | Sum.inr b => b ∈ B2
    let Q2 : Finset {u : α ⊕ β // u ≠ Sum.inl x} := univ.filter fun u => match u.val with | Sum.inl a => a ∈ A2 | Sum.inr b => b ∈ B1
    have hQ1_le : Q1.card ≤ 2 * k - 2 := by
      have hle : Q1.card ≤ (A1.disjSum B2).card :=
        card_le_card_of_injOn Subtype.val (by
          rintro ⟨a | b, _⟩ hu
          · exact mem_disjSum.mpr (Or.inl ⟨a, (mem_filter.mp hu).2, rfl⟩)
          · exact mem_disjSum.mpr (Or.inr ⟨b, (mem_filter.mp hu).2, rfl⟩))
          (fun _ _ _ _ h => Subtype.ext h)
      rw [card_disjSum, hA1, hB2] at hle; omega
    have hQ2_le : Q2.card ≤ 2 * k - 2 := by
      have hle : Q2.card ≤ (A2.disjSum B1).card :=
        card_le_card_of_injOn Subtype.val (by
          rintro ⟨a | b, _⟩ hu
          · exact mem_disjSum.mpr (Or.inl ⟨a, (mem_filter.mp hu).2, rfl⟩)
          · exact mem_disjSum.mpr (Or.inr ⟨b, (mem_filter.mp hu).2, rfl⟩))
          (fun _ _ _ _ h => Subtype.ext h)
      rw [card_disjSum, hA2, hB1] at hle; omega
    refine no_cycle_of_one_hub (by omega) h' Q1 Q2 hQ1_le hQ2_le ?_ ?_ ?_ hcopy'
    · rintro ⟨a | b, hne_x⟩ hne_y
      · have hmem : a ∈ insert x (A1 ∪ A2) := by rw [hAc]; exact mem_univ _
        rcases mem_insert.mp hmem with rfl | h12'
        · exact (hne_x rfl).elim
        · rcases mem_union.mp h12' with h1 | h2
          · exact Or.inl (mem_filter.mpr ⟨mem_univ _, h1⟩)
          · exact Or.inr (mem_filter.mpr ⟨mem_univ _, h2⟩)
      · have hmem : b ∈ insert y (B1 ∪ B2) := by rw [hBc]; exact mem_univ _
        rcases mem_insert.mp hmem with rfl | h12'
        · exact (hne_y (Subtype.ext rfl)).elim
        · rcases mem_union.mp h12' with h1 | h2
          · exact Or.inr (mem_filter.mpr ⟨mem_univ _, h1⟩)
          · exact Or.inl (mem_filter.mpr ⟨mem_univ _, h2⟩)
    · rintro ⟨a | b, _⟩ hu ⟨a' | b', _⟩ hw hadj
      · exact hadj
      · exact hadj (h11 a (mem_filter.mp hu).2 b' (mem_filter.mp hw).2)
      · exact hadj (h22 a' (mem_filter.mp hw).2 b (mem_filter.mp hu).2)
      · exact hadj
    · rw [Finset.disjoint_left]
      rintro ⟨a | b, _⟩ h1 h2
      · exact Finset.disjoint_left.mp hAd (mem_filter.mp h1).2 (mem_filter.mp h2).2
      · exact Finset.disjoint_left.mp hBd (mem_filter.mp h2).2 (mem_filter.mp h1).2

end CriticalSquare

end C1
