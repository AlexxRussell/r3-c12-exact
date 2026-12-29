module

public import CycleProofs.C1CriticalSquare
public import Mathlib.Combinatorics.Hall.Finite

@[expose] public section

/-!
# C1L4Tools: Elementary Bipartite Closure, Hall SDR, and Cycle-Gluing Primitives

Provides the shared elementary toolkit from `ALLK_HOSTS_COMPLETE.md` §1 for Milestone L4:
1. `hall_sdr`: Hall's Distinct Representatives Theorem for finite indexed families of Finsets.
2. `exists_maximal_bip_no_cycle` & closure corollaries (`bip_ham_complete`,
   `bip_ham_of_all_ge_k_sub_2`, `bip_ham_one_defect_B`, `bip_ham_one_defect_A`,
   `bip_ham_two_defects_B_k5`, `bip_ham_k4_three_deg3`).
3. Clean bipartite cycle-gluing builders (`HasBipCycle.of_subset`,
   `bip_cycle_of_two_odd_paths`, `bip_cycle_of_two_even_paths`,
   `bip_cycle_of_kmm_plus_two_hubs`, `bip_cycle_of_km_m_plus_one_hub`).
-/

open SimpleGraph Finset

namespace C1

noncomputable section
open scoped Classical

/-! ## Section 1: Hall's System of Distinct Representatives -/

section HallSDR

/-- **Hall's Marriage Theorem (`ALLK_HOSTS_COMPLETE.md` §1):**
    A family `t : ι → Finset β` over a finite index type `ι` admits an injective system of
    distinct representatives whenever every subset `s : Finset ι` satisfies `s.card ≤ (s.biUnion t).card`. -/
theorem hall_sdr {ι β : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq β]
    (t : ι → Finset β) (h : ∀ s : Finset ι, s.card ≤ (s.biUnion t).card) :
    ∃ f : ι → β, Function.Injective f ∧ ∀ i : ι, f i ∈ t i :=
  (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp h

end HallSDR

/-! ## Section 2: Bipartite Bondy-Chvatal Closure on `k × k` -/

section BipClosure

variable {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

omit [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] in
private lemma cycle_of_spanning_path_cross_l4 {k : ℕ} (hk : 2 ≤ k)
    {H : A → B → Prop} (u : Fin k → A) (v : Fin k → B)
    (hu : Function.Injective u) (hv : Function.Injective v)
    (hL : ∀ r : Fin k, H (u r) (v r))
    (hR : ∀ r : Fin (k - 1), H (u ⟨r.val + 1, by omega⟩) (v ⟨r.val, by omega⟩))
    (i : Fin k) (hi0 : 0 < i.val) (hik : i.val < k - 1)
    (hA : H (u ⟨0, by omega⟩) (v i))
    (hB : H (u i) (v ⟨k - 1, by omega⟩)) :
    HasBipCycle H k := by
  let revU : Fin k → Fin k := fun r => if r.val ≤ i.val then ⟨i.val - r.val, by omega⟩ else r
  let revV : Fin k → Fin k := fun r => if r.val < i.val then ⟨i.val - 1 - r.val, by omega⟩ else r
  have hrevU_invol : ∀ r : Fin k, revU (revU r) = r := by
    intro r; apply Fin.ext; dsimp only [revU]
    by_cases h : r.val ≤ i.val
    · rw [ite_eq_left h]; dsimp only; rw [ite_eq_left (by omega : i.val - r.val ≤ i.val)]; dsimp only; omega
    · rw [ite_eq_right h, ite_eq_right h]
  have hrevV_invol : ∀ r : Fin k, revV (revV r) = r := by
    intro r; apply Fin.ext; dsimp only [revV]
    by_cases h : r.val < i.val
    · rw [ite_eq_left h]; dsimp only; rw [ite_eq_left (by omega : i.val - 1 - r.val < i.val)]; dsimp only; omega
    · rw [ite_eq_right h, ite_eq_right h]
  refine ⟨fun r => u (revU r), fun r => v (revV r),
    hu.comp (Function.LeftInverse.injective hrevU_invol),
    hv.comp (Function.LeftInverse.injective hrevV_invol), ?_⟩
  intro r
  dsimp only [revU, revV]
  by_cases h1 : r.val < i.val
  · rw [ite_eq_left (by omega : r.val ≤ i.val), ite_eq_left h1]
    have hnext : (r.val + 1) % k = r.val + 1 := Nat.mod_eq_of_lt (by omega)
    rw [ite_eq_left (by rw [hnext]; omega)]
    have hidx1 : (⟨i.val - r.val, by omega⟩ : Fin k) =
        ⟨(⟨i.val - 1 - r.val, by omega⟩ : Fin (k - 1)).val + 1, by omega⟩ :=
      Fin.ext (by dsimp only; omega)
    have hidx2 : (⟨i.val - (r.val + 1) % k, by omega⟩ : Fin k) =
        ⟨(⟨i.val - 1 - r.val, by omega⟩ : Fin (k - 1)).val, by omega⟩ :=
      Fin.ext (by dsimp only; rw [hnext]; omega)
    rw [hidx1, hidx2]
    exact ⟨hR ⟨i.val - 1 - r.val, by omega⟩, hL ⟨i.val - 1 - r.val, by omega⟩⟩
  · by_cases h2 : r.val = i.val
    · rw [ite_eq_left (by omega : r.val ≤ i.val), ite_eq_right h1]
      have hnext : (r.val + 1) % k = r.val + 1 := Nat.mod_eq_of_lt (by omega)
      rw [ite_eq_right (by rw [hnext]; omega)]
      have h0 : (⟨i.val - r.val, by omega⟩ : Fin k) = ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega)
      have hri : r = i := Fin.ext h2
      have hrnext : (⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) =
          ⟨(⟨i.val, by omega⟩ : Fin (k - 1)).val + 1, by omega⟩ :=
        Fin.ext (by dsimp only; rw [Nat.mod_eq_of_lt (by omega)])
      rw [h0, hri, hrnext]
      exact ⟨hA, hR ⟨i.val, by omega⟩⟩
    · by_cases h3 : r.val < k - 1
      · rw [ite_eq_right (by omega : ¬ (r.val ≤ i.val)), ite_eq_right h1]
        have hnext : (r.val + 1) % k = r.val + 1 := Nat.mod_eq_of_lt (by omega)
        rw [ite_eq_right (by rw [hnext]; omega)]
        have hrnext : (⟨(r.val + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) =
            ⟨(⟨r.val, h3⟩ : Fin (k - 1)).val + 1, by omega⟩ :=
          Fin.ext (by dsimp only; rw [hnext])
        rw [hrnext]
        exact ⟨hL r, hR ⟨r.val, h3⟩⟩
      · rw [ite_eq_right (by omega : ¬ (r.val ≤ i.val)), ite_eq_right h1]
        have hwrap : (r.val + 1) % k = 0 := by rw [show r.val + 1 = k by omega, Nat.mod_self]
        rw [ite_eq_left (by rw [hwrap]; omega)]
        have hrlast : r = ⟨k - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
        have hxi : (⟨i.val - (r.val + 1) % k, by omega⟩ : Fin k) = i :=
          Fin.ext (by dsimp only; rw [hwrap]; omega)
        rw [hxi, hrlast]
        exact ⟨hL ⟨k - 1, by omega⟩, hB⟩

/-- Adding a single missing edge `(a0, b0)` to a balanced bipartite graph on `k × k` (`k ≥ 2`)
    with `deg_H(a0) + deg_H(b0) ≥ k + 1` preserves `¬ HasBipCycle H k`. -/
theorem bip_add_edge_no_cycle {k : ℕ} (hk : 2 ≤ k)
    (hcardA : Fintype.card A = k) (hcardB : Fintype.card B = k)
    {H : A → B → Prop} (hno : ¬ HasBipCycle H k)
    (a0 : A) (b0 : B) (hnot : ¬ H a0 b0)
    (hsum : k + 1 ≤ (univ.filter (H a0)).card + (univ.filter fun a => H a b0).card) :
    ¬ HasBipCycle (fun a b => H a b ∨ (a = a0 ∧ b = b0)) k := by
  intro ⟨xs, ys, hxs, hys, hadj⟩
  by_cases huses : (∃ q : Fin k, xs q = a0 ∧ ys q = b0) ∨
      (∃ q : Fin k, xs ⟨(q.val + 1) % k, Nat.mod_lt _ (by omega)⟩ = a0 ∧ ys q = b0)
  · have hpath : ∃ (u : Fin k → A) (v : Fin k → B),
        Function.Injective u ∧ Function.Injective v ∧
        u ⟨0, by omega⟩ = a0 ∧ v ⟨k - 1, by omega⟩ = b0 ∧
        (∀ r : Fin k, H (u r) (v r)) ∧
        (∀ r : Fin (k - 1), H (u ⟨r.val + 1, by omega⟩) (v ⟨r.val, by omega⟩)) := by
      rcases huses with ⟨q, hxq, hyq⟩ | ⟨q, hxq, hyq⟩
      · let u : Fin k → A := fun r => xs ⟨(q.val + k - r.val) % k, Nat.mod_lt _ (by omega)⟩
        let v : Fin k → B := fun r => ys ⟨(q.val + k - 1 - r.val) % k, Nat.mod_lt _ (by omega)⟩
        have hrev_inj : ∀ (c : ℕ) (r1 r2 : Fin k), (c + k - r1.val) % k = (c + k - r2.val) % k → r1 = r2 := by
          intro c r1 r2 h1
          have hr1 := r1.isLt; have hr2 := r2.isLt
          have hadd : (c + k - r1.val + r1.val) % k = (c + k - r2.val + r2.val) % k := by
            rw [show c + k - r1.val + r1.val = c + k by omega,
                show c + k - r2.val + r2.val = c + k by omega]
          have h2 : ((c + k - r1.val) % k + r1.val) % k = ((c + k - r1.val) % k + r2.val) % k := by
            calc ((c + k - r1.val) % k + r1.val) % k
                = (c + k - r1.val + r1.val) % k := by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
              _ = (c + k - r2.val + r2.val) % k := hadd
              _ = ((c + k - r2.val) % k + r2.val) % k := by
                    symm; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
              _ = ((c + k - r1.val) % k + r2.val) % k := by rw [h1]
          set s := (c + k - r1.val) % k
          have hs : s < k := Nat.mod_lt _ (by omega)
          apply Fin.ext
          by_cases c1 : s + r1.val < k <;> by_cases c2 : s + r2.val < k
          · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_of_lt c2] at h2; omega
          · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h2; omega
          · rw [Nat.mod_eq_of_lt c2, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h2; omega
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
                Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h2; omega
        have hu_inj : Function.Injective u := fun r1 r2 h => hrev_inj q.val r1 r2 (congrArg Fin.val (hxs h))
        have hv_inj : Function.Injective v := fun r1 r2 h => by
          have h1 := congrArg Fin.val (hys h); dsimp only [v] at h1
          have h2 : ((q.val + k - 1) + k - r1.val) % k = ((q.val + k - 1) + k - r2.val) % k := by
            have e1 : (q.val + k - 1) + k - r1.val = (q.val + k - 1 - r1.val) + k := by omega
            have e2 : (q.val + k - 1) + k - r2.val = (q.val + k - 1 - r2.val) + k := by omega
            rw [e1, e2, Nat.add_mod_right, Nat.add_mod_right]; exact h1
          exact hrev_inj (q.val + k - 1) r1 r2 h2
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
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
                show q.val + k - 1 - r.val + 1 = q.val + k - r.val by omega]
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
      · let u : Fin k → A := fun r => xs ⟨(q.val + 1 + r.val) % k, Nat.mod_lt _ (by omega)⟩
        let v : Fin k → B := fun r => ys ⟨(q.val + 1 + r.val) % k, Nat.mod_lt _ (by omega)⟩
        have hshift_inj : ∀ (r1 r2 : Fin k), (q.val + 1 + r1.val) % k = (q.val + 1 + r2.val) % k → r1 = r2 := by
          intro r1 r2 h1
          have hr1 := r1.isLt; have hr2 := r2.isLt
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
    exact hno (cycle_of_spanning_path_cross_l4 hk u v hu hv hL hR i hi0 hik (hu0.symm ▸ hAi) (hvk.symm ▸ hBi))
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

/-- **Bondy-Chvatal Bipartite Closure (`ALLK_HOSTS_COMPLETE.md` §1):**
    Every `C_{2k}`-free balanced bipartite graph `H` on `k × k` (`k ≥ 2`) extends to a
    `C_{2k}`-free supergraph `H'` where every missing edge `(a, b)` has `deg_{H'}(a) + deg_{H'}(b) ≤ k`! -/
theorem exists_maximal_bip_no_cycle {k : ℕ} (hk : 2 ≤ k)
    (hcardA : Fintype.card A = k) (hcardB : Fintype.card B = k)
    (H : A → B → Prop) (hno : ¬ HasBipCycle H k) :
    ∃ H' : A → B → Prop,
      (∀ a b, H a b → H' a b) ∧
      ¬ HasBipCycle H' k ∧
      ∀ a b, ¬ H' a b → (univ.filter (H' a)).card + (univ.filter fun x => H' x b).card ≤ k := by
  suffices h : ∀ m : ℕ, ∀ G : A → B → Prop,
      ((univ ×ˢ univ : Finset (A × B)).filter fun p => ¬ G p.1 p.2).card = m →
      ¬ HasBipCycle G k →
      ∃ H' : A → B → Prop,
        (∀ a b, G a b → H' a b) ∧ ¬ HasBipCycle H' k ∧
        ∀ a b, ¬ H' a b → (univ.filter (H' a)).card + (univ.filter fun x => H' x b).card ≤ k from
    h _ H rfl hno
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro G hm hnoG
    by_cases hex : ∃ a0 b0, ¬ G a0 b0 ∧
        k + 1 ≤ (univ.filter (G a0)).card + (univ.filter fun a => G a b0).card
    · obtain ⟨a0, b0, hnot, hsum⟩ := hex
      let G' : A → B → Prop := fun a b => G a b ∨ (a = a0 ∧ b = b0)
      have hnoG' : ¬ HasBipCycle G' k := bip_add_edge_no_cycle hk hcardA hcardB hnoG a0 b0 hnot hsum
      have hlt : ((univ ×ˢ univ : Finset (A × B)).filter fun p => ¬ G' p.1 p.2).card < m := by
        rw [← hm]
        refine Finset.card_lt_card ?_
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨(a0, b0), mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩, hnot⟩,
            fun h => (mem_filter.mp h).2 (Or.inr ⟨rfl, rfl⟩)⟩
        · intro p hp
          exact mem_filter.mpr ⟨(mem_filter.mp hp).1, fun hG => (mem_filter.mp hp).2 (Or.inl hG)⟩
      obtain ⟨H', hsub, hnoH', hcl⟩ := ih _ hlt G' (by congr 1; ext p; simp) hnoG'
      exact ⟨H', fun a b hab => hsub a b (Or.inl hab), hnoH', hcl⟩
    · push Not at hex
      exact ⟨G, fun _ _ h => h, hnoG, fun a b hnot => by have := hex a b hnot; omega⟩

omit [DecidableEq A] [DecidableEq B] in
theorem bip_ham_complete {k : ℕ} (_hk : 2 ≤ k)
    (hcardA : Fintype.card A = k) (hcardB : Fintype.card B = k)
    {H : A → B → Prop} (hall : ∀ a b, H a b) : HasBipCycle H k := by
  let eA : Fin k ≃ A := (Fintype.equivFinOfCardEq hcardA).symm
  let eB : Fin k ≃ B := (Fintype.equivFinOfCardEq hcardB).symm
  exact ⟨eA, eB, eA.injective, eB.injective, fun i => ⟨hall _ _, hall _ _⟩⟩

omit [Fintype A] [DecidableEq A] [DecidableEq B] in
private lemma deg_mono_A {H H' : A → B → Prop} (hsub : ∀ a b, H a b → H' a b) (a : A) :
    (univ.filter (H a)).card ≤ (univ.filter (H' a)).card :=
  card_le_card fun b hb => mem_filter.mpr ⟨mem_univ _, hsub a b (mem_filter.mp hb).2⟩

omit [DecidableEq A] [Fintype B] [DecidableEq B] in
private lemma deg_mono_B {H H' : A → B → Prop} (hsub : ∀ a b, H a b → H' a b) (b : B) :
    (univ.filter fun a => H a b).card ≤ (univ.filter fun a => H' a b).card :=
  card_le_card fun a ha => mem_filter.mpr ⟨mem_univ _, hsub a b (mem_filter.mp ha).2⟩

/-- For `k ≥ 5`, every balanced `k × k` bipartite graph with all degrees `≥ k - 2` has `C_{2k}`. -/
theorem bip_ham_of_all_ge_k_sub_2 {k : ℕ} (hk : 5 ≤ k)
    (hcardA : Fintype.card A = k) (hcardB : Fintype.card B = k)
    {H : A → B → Prop}
    (hA : ∀ a : A, k - 2 ≤ (univ.filter (H a)).card)
    (hB : ∀ b : B, k - 2 ≤ (univ.filter fun a => H a b).card) :
    HasBipCycle H k := by
  by_contra hno
  obtain ⟨H', hsub, hno', hcl⟩ := exists_maximal_bip_no_cycle (by omega) hcardA hcardB H hno
  apply hno'
  refine bip_ham_complete (by omega) hcardA hcardB fun a b => ?_
  by_contra hnot
  have h1 := (hA a).trans (deg_mono_A hsub a)
  have h2 := (hB b).trans (deg_mono_B hsub b)
  have h3 := hcl a b hnot
  omega

/-- For `k ≥ 3`, if every `a ∈ A` has degree `≥ 2`, every `b ≠ b0` has degree `≥ k - 1`,
    and `b0` has degree `≥ 2`, then `H` has `C_{2k}`! -/
theorem bip_ham_one_defect_B {k : ℕ} (hk : 3 ≤ k)
    (hcardA : Fintype.card A = k) (hcardB : Fintype.card B = k)
    {H : A → B → Prop}
    (hA : ∀ a : A, 2 ≤ (univ.filter (H a)).card)
    (b0 : B) (hb0 : 2 ≤ (univ.filter fun a => H a b0).card)
    (hB : ∀ b : B, b ≠ b0 → k - 1 ≤ (univ.filter fun a => H a b).card) :
    HasBipCycle H k := by
  by_contra hno
  obtain ⟨H', hsub, hno', hcl⟩ := exists_maximal_bip_no_cycle (by omega) hcardA hcardB H hno
  have hfill1 : ∀ a : A, ∀ b : B, b ≠ b0 → H' a b := by
    intro a b hne
    by_contra hnot
    have h1 := (hA a).trans (deg_mono_A hsub a)
    have h2 := (hB b hne).trans (deg_mono_B hsub b)
    have h3 := hcl a b hnot
    omega
  have hA' : ∀ a : A, k - 1 ≤ (univ.filter (H' a)).card := by
    intro a
    have hsub_er : (univ.erase b0) ⊆ univ.filter (H' a) := fun b hb =>
      mem_filter.mpr ⟨mem_univ _, hfill1 a b (mem_erase.mp hb).1⟩
    calc k - 1 = (univ.erase b0).card := by rw [card_erase_of_mem (mem_univ b0), card_univ, hcardB]
      _ ≤ (univ.filter (H' a)).card := card_le_card hsub_er
  apply hno'
  refine bip_ham_complete (by omega) hcardA hcardB fun a b => ?_
  by_cases hbb0 : b = b0
  · subst hbb0
    by_contra hnot
    have h1 := hA' a
    have h2 := hb0.trans (deg_mono_B hsub b)
    have h3 := hcl a b hnot
    omega
  · exact hfill1 a b hbb0

/-- Symmetric version of `bip_ham_one_defect_B` with the single low-degree vertex in `A`. -/
theorem bip_ham_one_defect_A {k : ℕ} (hk : 3 ≤ k)
    (hcardA : Fintype.card A = k) (hcardB : Fintype.card B = k)
    {H : A → B → Prop}
    (hB : ∀ b : B, 2 ≤ (univ.filter fun a => H a b).card)
    (a0 : A) (ha0 : 2 ≤ (univ.filter (H a0)).card)
    (hA : ∀ a : A, a ≠ a0 → k - 1 ≤ (univ.filter (H a)).card) :
    HasBipCycle H k :=
  HasBipCycle.symm (bip_ham_one_defect_B hk hcardB hcardA hB a0 ha0 hA)

/-- For `k ≥ 5`, if every `a ∈ A` has degree `≥ 2`, at most two `b1, b2 ∈ B` have degree `< k - 1`,
    and both `b1, b2` have degree `≥ k - 2`, then `H` has `C_{2k}`! -/
theorem bip_ham_two_defects_B_k5 {k : ℕ} (hk : 5 ≤ k)
    (hcardA : Fintype.card A = k) (hcardB : Fintype.card B = k)
    {H : A → B → Prop}
    (hA : ∀ a : A, 2 ≤ (univ.filter (H a)).card)
    (b1 b2 : B)
    (hb1 : k - 2 ≤ (univ.filter fun a => H a b1).card)
    (hb2 : k - 2 ≤ (univ.filter fun a => H a b2).card)
    (hB : ∀ b : B, b ≠ b1 → b ≠ b2 → k - 1 ≤ (univ.filter fun a => H a b).card) :
    HasBipCycle H k := by
  by_contra hno
  obtain ⟨H', hsub, hno', hcl⟩ := exists_maximal_bip_no_cycle (by omega) hcardA hcardB H hno
  have hfill1 : ∀ a : A, ∀ b : B, b ≠ b1 → b ≠ b2 → H' a b := by
    intro a b h1 h2
    by_contra hnot
    have ha := (hA a).trans (deg_mono_A hsub a)
    have hb := (hB b h1 h2).trans (deg_mono_B hsub b)
    have hc := hcl a b hnot
    omega
  have hA' : ∀ a : A, k - 2 ≤ (univ.filter (H' a)).card := by
    intro a
    have hsub_s : (univ \ ({b1, b2} : Finset B)) ⊆ univ.filter (H' a) := fun b hb => by
      have hnot := (mem_sdiff.mp hb).2
      simp only [mem_insert, mem_singleton, not_or] at hnot
      exact mem_filter.mpr ⟨mem_univ _, hfill1 a b hnot.1 hnot.2⟩
    have hcard_pair : ({b1, b2} : Finset B).card ≤ 2 := by
      have := card_insert_le b1 ({b2} : Finset B); simp at this; omega
    calc k - 2 ≤ (univ : Finset B).card - ({b1, b2} : Finset B).card := by rw [card_univ, hcardB]; omega
      _ = (univ \ ({b1, b2} : Finset B)).card := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (subset_univ _)]
      _ ≤ (univ.filter (H' a)).card := card_le_card hsub_s
  apply hno'
  refine bip_ham_complete (by omega) hcardA hcardB fun a b => ?_
  by_cases h1 : b = b1
  · subst h1; by_contra hnot
    have ha := hA' a; have hb := hb1.trans (deg_mono_B hsub b); have hc := hcl a b hnot; omega
  · by_cases h2 : b = b2
    · subst h2; by_contra hnot
      have ha := hA' a; have hb := hb2.trans (deg_mono_B hsub b); have hc := hcl a b hnot; omega
    · exact hfill1 a b h1 h2

/-- For `k = 4`, if all vertices have degree `≥ 2` and at least three vertices of `B` have
    degree `≥ 3`, then `H` has `C_8`! -/
theorem bip_ham_k4_three_deg3
    (hcardA : Fintype.card A = 4) (hcardB : Fintype.card B = 4)
    {H : A → B → Prop}
    (hA : ∀ a : A, 2 ≤ (univ.filter (H a)).card)
    (hB : ∀ b : B, 2 ≤ (univ.filter fun a => H a b).card)
    (b0 : B) (hB3 : ∀ b : B, b ≠ b0 → 3 ≤ (univ.filter fun a => H a b).card) :
    HasBipCycle H 4 :=
  bip_ham_one_defect_B (by omega) hcardA hcardB hA b0 (hB b0) hB3

end BipClosure

/-! ## Section 3: Bipartite Cycle-Gluing Builders -/

section CycleGluing

variable {α β : Type*}

/-- Lift a bipartite `2k`-cycle on subsets `S ⊆ α`, `T ⊆ β` to the ambient relation `R`. -/
theorem HasBipCycle.of_subset {R : α → β → Prop} {k : ℕ} {S : Finset α} {T : Finset β}
    (h : HasBipCycle (fun (a : S) (b : T) => R a.1 b.1) k) : HasBipCycle R k :=
  h.map Subtype.val Subtype.val Subtype.val_injective Subtype.val_injective (fun _ _ hr => hr)

/-- Glue two internally disjoint odd-length paths between `x : α` and `z : β` of lengths
    `2 * t1 + 1` and `2 * t2 + 1` (`t1 + t2 + 1 = k`) into `HasBipCycle R k`!
    Path 1: `z, a1 0, b1 0, ..., a1 (t1-1), b1 (t1-1), x`.
    Path 2: `z, a2 0, b2 0, ..., a2 (t2-1), b2 (t2-1), x`. -/
theorem bip_cycle_of_two_odd_paths {R : α → β → Prop} {k t1 t2 : ℕ}
    (ht1 : 1 ≤ t1) (ht2 : 1 ≤ t2) (hsum : t1 + t2 + 1 = k)
    (x : α) (z : β)
    (a1 : Fin t1 → α) (b1 : Fin t1 → β)
    (a2 : Fin t2 → α) (b2 : Fin t2 → β)
    (ha1_inj : Function.Injective a1) (hb1_inj : Function.Injective b1)
    (ha2_inj : Function.Injective a2) (hb2_inj : Function.Injective b2)
    (hx1 : ∀ i, a1 i ≠ x) (hx2 : ∀ i, a2 i ≠ x)
    (hz1 : ∀ i, b1 i ≠ z) (hz2 : ∀ i, b2 i ≠ z)
    (ha_disj : ∀ i j, a1 i ≠ a2 j) (hb_disj : ∀ i j, b1 i ≠ b2 j)
    -- Path 1 edges:
    (h1_z : R (a1 ⟨0, by omega⟩) z)
    (h1_ab : ∀ i : Fin t1, R (a1 i) (b1 i))
    (h1_ba : ∀ i : Fin (t1 - 1), R (a1 ⟨i.val + 1, by omega⟩) (b1 ⟨i.val, by omega⟩))
    (h1_x : R x (b1 ⟨t1 - 1, by omega⟩))
    -- Path 2 edges:
    (h2_z : R (a2 ⟨0, by omega⟩) z)
    (h2_ab : ∀ i : Fin t2, R (a2 i) (b2 i))
    (h2_ba : ∀ i : Fin (t2 - 1), R (a2 ⟨i.val + 1, by omega⟩) (b2 ⟨i.val, by omega⟩))
    (h2_x : R x (b2 ⟨t2 - 1, by omega⟩)) :
    HasBipCycle R k := by
  -- Traverse: `a1 0, b1 0, ..., a1 (t1-1), b1 (t1-1), x, b2 (t2-1), a2 (t2-1), ..., b2 0, a2 0, z, a1 0`!
  let xs : Fin k → α := fun r =>
    if h1 : r.val < t1 then a1 ⟨r.val, h1⟩
    else if h2 : r.val = t1 then x
    else a2 ⟨k - 1 - r.val, by have := r.isLt; omega⟩
  let ys : Fin k → β := fun r =>
    if h1 : r.val < t1 then b1 ⟨r.val, h1⟩
    else if h2 : r.val < t1 + t2 then b2 ⟨t1 + t2 - 1 - r.val, by have := r.isLt; omega⟩
    else z
  refine ⟨xs, ys, ?_, ?_, ?_⟩
  · intro r1 r2 hEq
    dsimp only [xs] at hEq
    split_ifs at hEq with c1 c2 c3 c4 c5 c6
    · have h := congrArg Fin.val (ha1_inj hEq); dsimp only at h; exact Fin.ext h
    · exact (hx1 _ hEq).elim
    · exact (ha_disj _ _ hEq).elim
    · exact (hx1 _ hEq.symm).elim
    · exact Fin.ext (by omega)
    · exact (hx2 _ hEq.symm).elim
    · exact (ha_disj _ _ hEq.symm).elim
    · exact (hx2 _ hEq).elim
    · have := congrArg Fin.val (ha2_inj hEq); dsimp only at this; exact Fin.ext (by omega)
  · intro r1 r2 hEq
    dsimp only [ys] at hEq
    split_ifs at hEq with c1 c2 c3 c4 c5 c6
    · have h := congrArg Fin.val (hb1_inj hEq); dsimp only at h; exact Fin.ext h
    · exact (hb_disj _ _ hEq).elim
    · exact (hz1 _ hEq).elim
    · exact (hb_disj _ _ hEq.symm).elim
    · have := congrArg Fin.val (hb2_inj hEq); dsimp only at this; exact Fin.ext (by omega)
    · exact (hz2 _ hEq).elim
    · exact (hz1 _ hEq.symm).elim
    · exact (hz2 _ hEq.symm).elim
    · exact Fin.ext (by omega)
  · intro r
    dsimp only [xs, ys]
    by_cases hr1 : r.val < t1
    · rw [dite_eq_left hr1, dite_eq_left hr1]
      have hnext : (r.val + 1) % k = r.val + 1 := Nat.mod_eq_of_lt (by omega)
      refine ⟨h1_ab ⟨r.val, hr1⟩, ?_⟩
      by_cases hlast1 : r.val + 1 < t1
      · rw [dite_eq_left (by rw [hnext]; exact hlast1)]
        convert h1_ba ⟨r.val, by omega⟩ using 2
        exact Fin.ext (by dsimp only; exact hnext)
      · rw [dite_eq_right (by rw [hnext]; omega), dite_eq_left (by rw [hnext]; omega)]
        convert h1_x using 2
        exact Fin.ext (by dsimp only; omega)
    · by_cases hr2 : r.val = t1
      · rw [dite_eq_right hr1, dite_eq_left hr2, dite_eq_right hr1, dite_eq_left (by omega : r.val < t1 + t2)]
        have hnext : (r.val + 1) % k = r.val + 1 := Nat.mod_eq_of_lt (by omega)
        rw [dite_eq_right (by rw [hnext]; omega), dite_eq_right (by rw [hnext]; omega)]
        refine ⟨?_, ?_⟩
        · convert h2_x using 2; exact Fin.ext (by dsimp only; omega)
        · convert h2_ab ⟨t2 - 1, by omega⟩ using 2 <;> exact Fin.ext (by dsimp only; omega)
      · by_cases hr3 : r.val < t1 + t2
        · rw [dite_eq_right hr1, dite_eq_right hr2, dite_eq_right hr1, dite_eq_left hr3]
          have hnext : (r.val + 1) % k = r.val + 1 := Nat.mod_eq_of_lt (by omega)
          rw [dite_eq_right (by rw [hnext]; omega), dite_eq_right (by rw [hnext]; omega)]
          refine ⟨?_, ?_⟩
          · convert h2_ba ⟨t1 + t2 - 1 - r.val, by omega⟩ using 2
            exact Fin.ext (by dsimp only; omega)
          · convert h2_ab ⟨t1 + t2 - 1 - r.val, by omega⟩ using 2
            exact Fin.ext (by dsimp only; rw [hnext]; omega)
        · -- `r.val = k - 1`: `xs r = a2 0`, `ys r = z`, `xs ((r+1)%k) = xs 0 = a1 0`!
          have hrk : r.val = k - 1 := by omega
          have hwrap : (r.val + 1) % k = 0 := by rw [show r.val + 1 = k by omega, Nat.mod_self]
          rw [dite_eq_right hr1, dite_eq_right hr2, dite_eq_right hr1, dite_eq_right hr3, dite_eq_left (by rw [hwrap]; omega)]
          refine ⟨?_, ?_⟩
          · convert h2_z using 2; exact Fin.ext (by dsimp only; omega)
          · convert h1_z using 2; exact Fin.ext (by dsimp only; exact hwrap)

/-- Glue two internally disjoint even-length paths between distinct `u1, u2 : α` of lengths
    `2 * s1` and `2 * s2` (`s1 ≥ 1, s2 ≥ 1, s1 + s2 = k`) into `HasBipCycle R k`!
    Path 1: `u1, b1 0, a1 0, b1 1, ..., a1 (s1-2), b1 (s1-1), u2`.
    Path 2: `u2, b2 0, a2 0, b2 1, ..., a2 (s2-2), b2 (s2-1), u1`. -/
theorem bip_cycle_of_two_even_paths {R : α → β → Prop} {k s1 s2 : ℕ}
    (hs1 : 1 ≤ s1) (hs2 : 1 ≤ s2) (hsum : s1 + s2 = k)
    (u1 u2 : α) (hu12 : u1 ≠ u2)
    (a1 : Fin (s1 - 1) → α) (b1 : Fin s1 → β)
    (a2 : Fin (s2 - 1) → α) (b2 : Fin s2 → β)
    (ha1_inj : Function.Injective a1) (hb1_inj : Function.Injective b1)
    (ha2_inj : Function.Injective a2) (hb2_inj : Function.Injective b2)
    (hu1_a1 : ∀ i, a1 i ≠ u1) (hu2_a1 : ∀ i, a1 i ≠ u2)
    (hu1_a2 : ∀ i, a2 i ≠ u1) (hu2_a2 : ∀ i, a2 i ≠ u2)
    (ha_disj : ∀ i j, a1 i ≠ a2 j) (hb_disj : ∀ i j, b1 i ≠ b2 j)
    -- Path 1 edges:
    (h1_start : R u1 (b1 ⟨0, by omega⟩))
    (h1_ba : ∀ i : Fin (s1 - 1), R (a1 i) (b1 ⟨i.val, by omega⟩))
    (h1_ab : ∀ i : Fin (s1 - 1), R (a1 i) (b1 ⟨i.val + 1, by omega⟩))
    (h1_end : R u2 (b1 ⟨s1 - 1, by omega⟩))
    -- Path 2 edges:
    (h2_start : R u2 (b2 ⟨0, by omega⟩))
    (h2_ba : ∀ i : Fin (s2 - 1), R (a2 i) (b2 ⟨i.val, by omega⟩))
    (h2_ab : ∀ i : Fin (s2 - 1), R (a2 i) (b2 ⟨i.val + 1, by omega⟩))
    (h2_end : R u1 (b2 ⟨s2 - 1, by omega⟩)) :
    HasBipCycle R k := by
  let xs : Fin k → α := fun r =>
    if h0 : r.val = 0 then u1
    else if h1 : r.val < s1 then a1 ⟨r.val - 1, by have := r.isLt; omega⟩
    else if h2 : r.val = s1 then u2
    else a2 ⟨r.val - s1 - 1, by have := r.isLt; omega⟩
  let ys : Fin k → β := fun r =>
    if h1 : r.val < s1 then b1 ⟨r.val, h1⟩
    else b2 ⟨r.val - s1, by have := r.isLt; omega⟩
  refine ⟨xs, ys, ?_, ?_, ?_⟩
  · intro r1 r2 hEq
    dsimp only [xs] at hEq
    split_ifs at hEq with c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12
    · exact Fin.ext (by omega)
    · exact (hu1_a1 _ hEq.symm).elim
    · exact (hu12 hEq).elim
    · exact (hu1_a2 _ hEq.symm).elim
    · exact (hu1_a1 _ hEq).elim
    · have := congrArg Fin.val (ha1_inj hEq); dsimp only at this; exact Fin.ext (by omega)
    · exact (hu2_a1 _ hEq).elim
    · exact (ha_disj _ _ hEq).elim
    · exact (hu12 hEq.symm).elim
    · exact (hu2_a1 _ hEq.symm).elim
    · exact Fin.ext (by omega)
    · exact (hu2_a2 _ hEq.symm).elim
    · exact (hu1_a2 _ hEq).elim
    · exact (ha_disj _ _ hEq.symm).elim
    · exact (hu2_a2 _ hEq).elim
    · have := congrArg Fin.val (ha2_inj hEq); dsimp only at this; exact Fin.ext (by omega)
  · intro r1 r2 hEq
    dsimp only [ys] at hEq
    split_ifs at hEq with c1 c2 c3
    · have h := congrArg Fin.val (hb1_inj hEq); dsimp only at h; exact Fin.ext h
    · exact (hb_disj _ _ hEq).elim
    · exact (hb_disj _ _ hEq.symm).elim
    · have := congrArg Fin.val (hb2_inj hEq); dsimp only at this; exact Fin.ext (by omega)
  · intro r
    dsimp only [xs, ys]
    by_cases hr0 : r.val = 0
    · rw [dite_eq_left hr0, dite_eq_left (by omega : r.val < s1)]
      have hnext : (r.val + 1) % k = 1 := by rw [hr0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
      rw [dite_eq_right (by rw [hnext]; omega)]
      refine ⟨by convert h1_start using 2; exact Fin.ext (by dsimp only; omega), ?_⟩
      by_cases hs1_1 : 1 < s1
      · rw [dite_eq_left (by rw [hnext]; exact hs1_1)]
        convert h1_ba ⟨0, by omega⟩ using 2 <;> exact Fin.ext (by dsimp only; omega)
      · rw [dite_eq_right (by rw [hnext]; omega), dite_eq_left (by rw [hnext]; omega)]
        convert h1_end using 2; exact Fin.ext (by dsimp only; omega)
    · by_cases hr1 : r.val < s1
      · rw [dite_eq_right hr0, dite_eq_left hr1, dite_eq_left hr1]
        have hnext : (r.val + 1) % k = r.val + 1 := Nat.mod_eq_of_lt (by omega)
        rw [dite_eq_right (by rw [hnext]; omega)]
        refine ⟨by convert h1_ab ⟨r.val - 1, by omega⟩ using 2; exact Fin.ext (by dsimp only; omega), ?_⟩
        by_cases hlast1 : r.val + 1 < s1
        · rw [dite_eq_left (by rw [hnext]; exact hlast1)]
          convert h1_ba ⟨r.val, by omega⟩ using 2; exact Fin.ext (by dsimp only; rw [hnext]; omega)
        · rw [dite_eq_right (by rw [hnext]; omega), dite_eq_left (by rw [hnext]; omega)]
          convert h1_end using 2; exact Fin.ext (by dsimp only; omega)
      · by_cases hrs1 : r.val = s1
        · rw [dite_eq_right hr0, dite_eq_right hr1, dite_eq_left hrs1, dite_eq_right hr1]
          refine ⟨by convert h2_start using 2; exact Fin.ext (by dsimp only; omega), ?_⟩
          by_cases hs2_1 : 1 < s2
          · have hnext : (r.val + 1) % k = s1 + 1 := by rw [hrs1, Nat.mod_eq_of_lt (by omega)]
            rw [dite_eq_right (by rw [hnext]; omega), dite_eq_right (by rw [hnext]; omega), dite_eq_right (by rw [hnext]; omega)]
            convert h2_ba ⟨0, by omega⟩ using 2 <;> exact Fin.ext (by dsimp only; omega)
          · have hwrap : (r.val + 1) % k = 0 := by rw [show r.val + 1 = k by omega, Nat.mod_self]
            rw [dite_eq_left hwrap]
            convert h2_end using 2; exact Fin.ext (by dsimp only; omega)
        · rw [dite_eq_right hr0, dite_eq_right hr1, dite_eq_right hrs1, dite_eq_right hr1]
          refine ⟨by convert h2_ab ⟨r.val - s1 - 1, by omega⟩ using 2; exact Fin.ext (by dsimp only; omega), ?_⟩
          by_cases hlast2 : r.val + 1 < k
          · have hnext : (r.val + 1) % k = r.val + 1 := Nat.mod_eq_of_lt hlast2
            rw [dite_eq_right (by rw [hnext]; omega), dite_eq_right (by rw [hnext]; omega), dite_eq_right (by rw [hnext]; omega)]
            convert h2_ba ⟨r.val - s1, by omega⟩ using 2; exact Fin.ext (by dsimp only; rw [hnext]; omega)
          · have hwrap : (r.val + 1) % k = 0 := by rw [show r.val + 1 = k by omega, Nat.mod_self]
            rw [dite_eq_left hwrap]
            convert h2_end using 2; exact Fin.ext (by dsimp only; omega)

/-- **Hub-Complete-Rectangle Builder (`ALLK_HOSTS_COMPLETE.md` §3.1):**
    If `A0 : Finset α`, `B0 : Finset β` satisfy `|A0| = k - 1`, `|B0| = k - 1`, `x ∉ A0`, `z ∉ B0`,
    `(insert x A0) × B0` is full in `R`, and `z` has two distinct `R`-neighbours in `A0`,
    then `HasBipCycle R k` (`k ≥ 3`)! -/
theorem bip_cycle_of_km_m_plus_one_hub [DecidableEq α] [DecidableEq β]
    {R : α → β → Prop} {k : ℕ} (hk : 3 ≤ k)
    {A0 : Finset α} {B0 : Finset β} (hA0 : A0.card = k - 1) (hB0 : B0.card = k - 1)
    {x : α} {z : β} (hx : x ∉ A0) (hz : z ∉ B0)
    (hfull : ∀ a ∈ insert x A0, ∀ b ∈ B0, R a b)
    {a1 a2 : α} (ha1 : a1 ∈ A0) (ha2 : a2 ∈ A0) (ha12 : a1 ≠ a2)
    (hz1 : R a1 z) (hz2 : R a2 z) :
    HasBipCycle R k := by
  let S : Finset α := insert x A0
  let T : Finset β := insert z B0
  have hScard : Fintype.card S = k := by
    rw [Fintype.card_coe, card_insert_of_notMem hx, hA0]; omega
  have hTcard : Fintype.card T = k := by
    rw [Fintype.card_coe, card_insert_of_notMem hz, hB0]; omega
  refine HasBipCycle.of_subset (S := S) (T := T) ?_
  let z' : T := ⟨z, mem_insert_self z B0⟩
  apply bip_ham_one_defect_B hk hScard hTcard
  · intro a
    have hsub : B0.attach.image (fun b => (⟨b.1, mem_insert_of_mem b.2⟩ : T)) ⊆
        univ.filter (fun b : T => R a.1 b.1) := by
      intro b hb
      obtain ⟨b0, _, rfl⟩ := mem_image.mp hb
      exact mem_filter.mpr ⟨mem_univ _, hfull a.1 a.2 b0.1 b0.2⟩
    have hcard_im : (B0.attach.image (fun b => (⟨b.1, mem_insert_of_mem b.2⟩ : T))).card = k - 1 := by
      rw [card_image_of_injective (f := fun b : B0 => (⟨b.1, mem_insert_of_mem b.2⟩ : T)) _
          (fun _ _ h => Subtype.ext (congrArg (Subtype.val : T → β) h)),
          card_attach, hB0]
    exact (by omega : 2 ≤ k - 1).trans (hcard_im ▸ card_le_card hsub)
  · -- `z'` has at least 2 neighbours (`a1, a2`) in `S`!
    let a1' : S := ⟨a1, mem_insert_of_mem ha1⟩
    let a2' : S := ⟨a2, mem_insert_of_mem ha2⟩
    have hne' : a1' ≠ a2' := fun h => ha12 (congrArg Subtype.val h)
    have hsub2 : ({a1', a2'} : Finset S) ⊆ univ.filter (fun a : S => R a.1 z'.1) := by
      intro a ha; simp only [mem_insert, mem_singleton] at ha
      rcases ha with rfl | rfl
      · exact mem_filter.mpr ⟨mem_univ _, hz1⟩
      · exact mem_filter.mpr ⟨mem_univ _, hz2⟩
    calc 2 = ({a1', a2'} : Finset S).card := (card_pair hne').symm
      _ ≤ _ := card_le_card hsub2
  · intro b hbz
    have hbB0 : b.1 ∈ B0 := by
      rcases mem_insert.mp b.2 with h | h
      · exact (hbz (Subtype.ext h)).elim
      · exact h
    have hall : (univ.filter fun a : S => R a.1 b.1) = univ :=
      Finset.eq_univ_iff_forall.mpr fun a => mem_filter.mpr ⟨mem_univ _, hfull a.1 a.2 b.1 hbB0⟩
    rw [hall, card_univ, hScard]; omega

/-- **Two-Hub Complete `K_{m, m}` Builder (`ALLK_HOSTS_COMPLETE.md` §3.1):**
    If `A0 : Finset α`, `B0 : Finset β` (`|A0| = |B0| = k - 1`, `k ≥ 3`), `z ∉ A0`, `y ∉ B0`,
    `A0 × B0` is full in `R`, `z` has two distinct `R`-neighbours in `B0`, and `y` has two
    distinct `R`-neighbours in `A0`, then `HasBipCycle R k`! -/
theorem bip_cycle_of_kmm_plus_two_hubs [DecidableEq α] [DecidableEq β]
    {R : α → β → Prop} {k : ℕ} (hk : 3 ≤ k)
    {A0 : Finset α} {B0 : Finset β} (hA0 : A0.card = k - 1) (hB0 : B0.card = k - 1)
    {z : α} {y : β} (hz : z ∉ A0) (hy : y ∉ B0)
    (hfull : ∀ a ∈ A0, ∀ b ∈ B0, R a b)
    {b1 b2 : β} (hb1 : b1 ∈ B0) (hb2 : b2 ∈ B0) (hb12 : b1 ≠ b2) (hz1 : R z b1) (hz2 : R z b2)
    {a1 a2 : α} (ha1 : a1 ∈ A0) (ha2 : a2 ∈ A0) (ha12 : a1 ≠ a2) (hy1 : R a1 y) (hy2 : R a2 y) :
    HasBipCycle R k := by
  let S : Finset α := insert z A0
  let T : Finset β := insert y B0
  have hScard : Fintype.card S = k := by
    rw [Fintype.card_coe, card_insert_of_notMem hz, hA0]; omega
  have hTcard : Fintype.card T = k := by
    rw [Fintype.card_coe, card_insert_of_notMem hy, hB0]; omega
  refine HasBipCycle.of_subset (S := S) (T := T) ?_
  let y' : T := ⟨y, mem_insert_self y B0⟩
  apply bip_ham_one_defect_B hk hScard hTcard
  · intro a
    rcases mem_insert.mp a.2 with ha | haA0
    · -- `a.1 = z`: has `{b1, b2}` in `T`!
      let b1' : T := ⟨b1, mem_insert_of_mem hb1⟩
      let b2' : T := ⟨b2, mem_insert_of_mem hb2⟩
      have hne' : b1' ≠ b2' := fun h => hb12 (congrArg Subtype.val h)
      have hsub2 : ({b1', b2'} : Finset T) ⊆ univ.filter (fun b : T => R a.1 b.1) := by
        intro b hb; simp only [mem_insert, mem_singleton] at hb
        rcases hb with rfl | rfl
        · exact mem_filter.mpr ⟨mem_univ _, ha.symm ▸ hz1⟩
        · exact mem_filter.mpr ⟨mem_univ _, ha.symm ▸ hz2⟩
      calc 2 = ({b1', b2'} : Finset T).card := (card_pair hne').symm
        _ ≤ _ := card_le_card hsub2
    · -- `a.1 ∈ A0`: sees all `k - 1 ≥ 2` elements of `B0`!
      have hsub : B0.attach.image (fun b => (⟨b.1, mem_insert_of_mem b.2⟩ : T)) ⊆
          univ.filter (fun b : T => R a.1 b.1) := by
        intro b hb; obtain ⟨b0, _, rfl⟩ := mem_image.mp hb
        exact mem_filter.mpr ⟨mem_univ _, hfull a.1 haA0 b0.1 b0.2⟩
      have hcard_im : (B0.attach.image (fun b => (⟨b.1, mem_insert_of_mem b.2⟩ : T))).card = k - 1 := by
        rw [card_image_of_injective (f := fun b : B0 => (⟨b.1, mem_insert_of_mem b.2⟩ : T)) _
            (fun _ _ h => Subtype.ext (congrArg (Subtype.val : T → β) h)),
            card_attach, hB0]
      exact (by omega : 2 ≤ k - 1).trans (hcard_im ▸ card_le_card hsub)
  · let a1' : S := ⟨a1, mem_insert_of_mem ha1⟩
    let a2' : S := ⟨a2, mem_insert_of_mem ha2⟩
    have hne' : a1' ≠ a2' := fun h => ha12 (congrArg Subtype.val h)
    have hsub2 : ({a1', a2'} : Finset S) ⊆ univ.filter (fun a : S => R a.1 y'.1) := by
      intro a ha; simp only [mem_insert, mem_singleton] at ha
      rcases ha with rfl | rfl
      · exact mem_filter.mpr ⟨mem_univ _, hy1⟩
      · exact mem_filter.mpr ⟨mem_univ _, hy2⟩
    calc 2 = ({a1', a2'} : Finset S).card := (card_pair hne').symm
      _ ≤ _ := card_le_card hsub2
  · intro b hby
    have hbB0 : b.1 ∈ B0 := by
      rcases mem_insert.mp b.2 with h | h
      · exact (hby (Subtype.ext h)).elim
      · exact h
    have hsub : A0.attach.image (fun a => (⟨a.1, mem_insert_of_mem a.2⟩ : S)) ⊆
        univ.filter (fun a : S => R a.1 b.1) := by
      intro a ha; obtain ⟨a0, _, rfl⟩ := mem_image.mp ha
      exact mem_filter.mpr ⟨mem_univ _, hfull a0.1 a0.2 b.1 hbB0⟩
    have hcard_im : (A0.attach.image (fun a => (⟨a.1, mem_insert_of_mem a.2⟩ : S))).card = k - 1 := by
      rw [card_image_of_injective (f := fun a : A0 => (⟨a.1, mem_insert_of_mem a.2⟩ : S)) _
          (fun _ _ h => Subtype.ext (congrArg (Subtype.val : S → α) h)),
          card_attach, hA0]
    exact hcard_im ▸ card_le_card hsub

end CycleGluing

end
end C1
