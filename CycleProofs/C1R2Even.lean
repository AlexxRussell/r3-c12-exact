module

public import CycleProofs.C1FLS
public import CycleProofs.C1Lower

@[expose] public section

/-!
# C1R2Even: Exact 2-Colour Even-Cycle Ramsey Theorem `R_2(C_{2k}, C_{2k}) = 3k - 1` (`k ≥ 3`)
and Universal Independence Cap `α(G_i) ≤ 3k - 2`

Self-contained proof of Rosta (1973) / Faudree–Schelp (1974):
1. Shortening any shortest monochromatic cycle of length `L ≥ 2k` on `3k - 1` vertices (`k ≥ 3`)
   down to exact length `2k`:
   - `L ≥ 2k + 2`: every step-2 and step-3 chord lies in the opposite colour, giving the explicit
     `2k`-cycle `0, 2, …, 2k - 2, 2k + 1, 2k - 1, …, 3, 0`.
   - `L = 2k + 1`: step-2 chords form a complementary `(2k+1)`-cycle on the same vertices; an
     exterior vertex `w` cannot avoid step-3 pairs in both cycles (`|S| + |T| ≤ k + k < 2k + 1`).
2. Lower bound on `3k - 2` vertices: `K_{2k-1} ⊔ K_{k-1}` vs `K_{2k-1, k-1}`.
3. Exact equality `SimpleGraph.graphRamsey (cycleGraph (2 * k)) (cycleGraph (2 * k)) = 3 * k - 1`,
   specializations `R_2(C_{10}, C_{10}) = 14`, `R_2(C_{12}, C_{12}) = 17`, and the universal
   independence cap `α(c_i) ≤ 3k - 2` for every `C_{2k}`-free 3-colouring of `K_N`.
-/

open SimpleGraph Finset

namespace C1

section Shortening

variable {W : Type} [Fintype W] [DecidableEq W]

omit [Fintype W] [DecidableEq W] in
/-- Bypassing `t` consecutive vertices (`t ∈ {1, 2}`) via a chord produces a cycle of length `L - t`. -/
private lemma chord_shortcut_cycle {G : SimpleGraph W} {L t : ℕ} (ht : 1 ≤ t) (hLt : t + 3 ≤ L)
    (f : Fin L → W) (hinj : Function.Injective f)
    (hadj : ∀ i : Fin L, G.Adj (f i) (f ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩))
    (i : Fin L)
    (hchord : G.Adj (f i) (f ⟨(i.val + t + 1) % L, Nat.mod_lt _ (by omega)⟩)) :
    cycleGraph (L - t) ⊑ G := by
  let m := L - t
  have hm : 3 ≤ m := by unfold m; omega
  let idx : Fin m → Fin L := fun j =>
    ⟨(i.val + t + 1 + j.val) % L, Nat.mod_lt _ (by omega)⟩
  have hidx_inj : Function.Injective idx := by
    intro a b hab
    have hval := congrArg Fin.val hab
    dsimp [idx] at hval
    have ha : a.val < L := by omega
    have hb : b.val < L := by omega
    -- Rewrite `(base + x) % L` by reducing `base := (i.val + t + 1) % L` first.
    let base := (i.val + t + 1) % L
    have hbase : base < L := Nat.mod_lt _ (by omega)
    have hmod (x : ℕ) (hx : x < L) :
        (i.val + t + 1 + x) % L = if base + x < L then base + x else base + x - L := by
      rw [Nat.add_mod, show (i.val + t + 1) % L = base from rfl, Nat.mod_eq_of_lt hx]
      split_ifs with hlt
      · exact Nat.mod_eq_of_lt hlt
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hmod a.val ha, hmod b.val hb] at hval
    split_ifs at hval <;> exact Fin.ext (by omega)
  refine (cycle_copy_iff_mod hm G).mpr ⟨f ∘ idx, hinj.comp hidx_inj, ?_⟩
  intro j
  let j' : Fin m := ⟨(j.val + 1) % m, Nat.mod_lt _ (by omega)⟩
  change G.Adj (f (idx j)) (f (idx j'))
  by_cases hlast : j.val + 1 < m
  · have hj' : j'.val = j.val + 1 := Nat.mod_eq_of_lt hlast
    have hstep := hadj (idx j)
    have heq : (⟨((idx j).val + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = idx j' := by
      apply Fin.ext
      dsimp [idx]
      rw [hj', Nat.mod_add_mod, Nat.add_assoc]
    rwa [heq] at hstep
  · have hjtop : j.val = m - 1 := by omega
    have hj'0 : j'.val = 0 := by
      dsimp [j']
      rw [show j.val + 1 = m by omega, Nat.mod_self]
    have h1 : idx j = i := by
      apply Fin.ext
      dsimp [idx]
      rw [show i.val + t + 1 + j.val = i.val + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
    have h2 : idx j' = ⟨(i.val + t + 1) % L, Nat.mod_lt _ (by omega)⟩ := by
      apply Fin.ext
      dsimp [idx]
      rw [hj'0, add_zero]
    rw [h1, h2]
    exact hchord

omit [Fintype W] [DecidableEq W] in
/-- Explicit blue `2k`-cycle `0, 2, …, 2k - 2, 2k + 1, 2k - 1, …, 3, 0` when all step-2 and
    step-3 chords of an `L`-cycle (`L ≥ 2k + 2`) lie in `H`. -/
private lemma even_cycle_of_step2_step3 {H : SimpleGraph W} {k L : ℕ}
    (hk : 2 ≤ k) (hL : 2 * k + 2 ≤ L)
    (f : Fin L → W) (hinj : Function.Injective f)
    (hstep2 : ∀ i : Fin L, H.Adj (f i) (f ⟨(i.val + 2) % L, Nat.mod_lt _ (by omega)⟩))
    (hstep3 : ∀ i : Fin L, H.Adj (f i) (f ⟨(i.val + 3) % L, Nat.mod_lt _ (by omega)⟩)) :
    cycleGraph (2 * k) ⊑ H := by
  let idxVal : Fin (2 * k) → ℕ := fun j =>
    if j.val < k then 2 * j.val else 4 * k + 1 - 2 * j.val
  have hidxVal_lt : ∀ j : Fin (2 * k), idxVal j < L := by
    intro j; dsimp [idxVal]; split_ifs <;> omega
  let idx : Fin (2 * k) → Fin L := fun j => ⟨idxVal j, hidxVal_lt j⟩
  have hidx_inj : Function.Injective idx := by
    intro a b hab
    have hval : idxVal a = idxVal b := congrArg Fin.val hab
    dsimp [idxVal] at hval
    split_ifs at hval <;> exact Fin.ext (by omega)
  refine (cycle_copy_iff_mod (by omega) H).mpr ⟨f ∘ idx, hinj.comp hidx_inj, ?_⟩
  intro j
  let j' : Fin (2 * k) := ⟨(j.val + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩
  change H.Adj (f (idx j)) (f (idx j'))
  by_cases hj1 : j.val + 1 < k
  · have hj' : j'.val = j.val + 1 := Nat.mod_eq_of_lt (by omega)
    have ha : idx j = ⟨2 * j.val, by omega⟩ := by
      apply Fin.ext; dsimp [idx, idxVal]; rw [ite_eq_left (by omega)]
    have hb : idx j' = ⟨(2 * j.val + 2) % L, Nat.mod_lt _ (by omega)⟩ := by
      apply Fin.ext
      dsimp [idx, idxVal]
      rw [ite_eq_left (by omega : j'.val < k), hj', Nat.mod_eq_of_lt (by omega)]
      omega
    rw [ha, hb]
    exact hstep2 ⟨2 * j.val, by omega⟩
  · by_cases hj2 : j.val < k
    · -- Transition `j = k - 1` (`2k - 2`) to `j' = k` (`2k + 1`): step +3.
      have hj' : j'.val = k := by
        dsimp [j']
        rw [show j.val + 1 = k by omega, Nat.mod_eq_of_lt (by omega)]
      have ha : idx j = ⟨2 * k - 2, by omega⟩ := by
        apply Fin.ext; dsimp [idx, idxVal]; rw [ite_eq_left hj2]; omega
      have hb : idx j' = ⟨((2 * k - 2) + 3) % L, Nat.mod_lt _ (by omega)⟩ := by
        apply Fin.ext
        dsimp [idx, idxVal]
        rw [ite_eq_right (by omega : ¬ j'.val < k), hj', Nat.mod_eq_of_lt (by omega)]
        omega
      rw [ha, hb]
      exact hstep3 ⟨2 * k - 2, by omega⟩
    · by_cases hj3 : j.val + 1 < 2 * k
      · -- Odd descending leg: `4k + 1 - 2j` to `4k - 1 - 2j` (step -2).
        have hj' : j'.val = j.val + 1 := Nat.mod_eq_of_lt hj3
        have ha : idx j = ⟨((4 * k + 1 - 2 * j'.val) + 2) % L, Nat.mod_lt _ (by omega)⟩ := by
          apply Fin.ext
          dsimp [idx, idxVal]
          rw [ite_eq_right hj2, hj', Nat.mod_eq_of_lt (by omega)]
          omega
        have hb : idx j' = ⟨4 * k + 1 - 2 * j'.val, by omega⟩ := by
          apply Fin.ext; dsimp [idx, idxVal]; rw [ite_eq_right (by omega : ¬ j'.val < k)]
        rw [ha, hb]
        exact (hstep2 ⟨4 * k + 1 - 2 * j'.val, by omega⟩).symm
      · -- Closing edge `j = 2k - 1` (`3`) to `j' = 0` (`0`): step -3.
        have hjtop : j.val = 2 * k - 1 := by omega
        have hj'0 : j'.val = 0 := by
          dsimp [j']; rw [show j.val + 1 = 2 * k by omega, Nat.mod_self]
        have ha : idx j = ⟨(0 + 3) % L, Nat.mod_lt _ (by omega)⟩ := by
          apply Fin.ext
          dsimp [idx, idxVal]
          rw [ite_eq_right hj2, hjtop, Nat.mod_eq_of_lt (by omega)]
          omega
        have hb : idx j' = ⟨0, by omega⟩ := by
          apply Fin.ext; dsimp [idx, idxVal]; rw [ite_eq_left (by omega : j'.val < k), hj'0]
        rw [ha, hb]
        exact (hstep3 ⟨0, by omega⟩).symm

omit [Fintype W] [DecidableEq W] in
/-- An exterior vertex `w` off a `(2k+1)`-cycle in `H` has at most `k` `H`-neighbours on the cycle
    whenever `H` avoids `C_{2k}` (`k ≥ 2`). -/
private lemma exterior_deg_le_k {H : SimpleGraph W} [DecidableRel H.Adj] {k : ℕ} (hk : 2 ≤ k)
    (hno : ¬ (cycleGraph (2 * k) ⊑ H))
    (g : Fin (2 * k + 1) → W) (hinj : Function.Injective g)
    (hadj : ∀ i : Fin (2 * k + 1),
      H.Adj (g i) (g ⟨(i.val + 1) % (2 * k + 1), Nat.mod_lt _ (by omega)⟩))
    (w : W) (hw : ∀ i : Fin (2 * k + 1), g i ≠ w) :
    (univ.filter fun i : Fin (2 * k + 1) => H.Adj w (g i)).card ≤ k := by
  let S := univ.filter fun i : Fin (2 * k + 1) => H.Adj w (g i)
  let shift3 : Fin (2 * k + 1) → Fin (2 * k + 1) :=
    fun i => ⟨(i.val + 3) % (2 * k + 1), Nat.mod_lt _ (by omega)⟩
  have hshift_inj : Function.Injective shift3 := by
    intro a b hab
    have hval := congrArg Fin.val hab
    dsimp [shift3] at hval
    have hmod (x : Fin (2 * k + 1)) :
        (x.val + 3) % (2 * k + 1) =
          if x.val + 3 < 2 * k + 1 then x.val + 3 else x.val + 3 - (2 * k + 1) := by
      split_ifs with hlt
      · exact Nat.mod_eq_of_lt hlt
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hmod a, hmod b] at hval
    split_ifs at hval <;> exact Fin.ext (by omega)
  have hdisj : Disjoint S (S.image shift3) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    obtain ⟨i, hiS, rfl⟩ := mem_image.mp hj2
    have hwi : H.Adj w (g i) := (mem_filter.mp hiS).2
    have hwj : H.Adj w (g (shift3 i)) := (mem_filter.mp hj1).2
    -- Build explicit `2k`-cycle: `w, g(i+3), g(i+4), …, g(i+2k+1) = g(i)`.
    apply hno
    refine (cycle_copy_iff_mod (by omega) H).mpr ?_
    let v : Fin (2 * k) → W := fun t =>
      if t.val = 0 then w
      else g ⟨(i.val + 2 + t.val) % (2 * k + 1), Nat.mod_lt _ (by omega)⟩
    refine ⟨v, ?_, ?_⟩
    · intro a b hab
      dsimp [v] at hab
      split_ifs at hab with ha hb hb
      · exact Fin.ext (by omega)
      · exact (hw _ hab.symm).elim
      · exact (hw _ hab).elim
      · have hidx := congrArg Fin.val (hinj hab)
        dsimp at hidx
        let base := (i.val + 2) % (2 * k + 1)
        have hbase : base < 2 * k + 1 := Nat.mod_lt _ (by omega)
        have hmod (x : ℕ) (hx : x < 2 * k + 1) :
            (i.val + 2 + x) % (2 * k + 1) =
              if base + x < 2 * k + 1 then base + x else base + x - (2 * k + 1) := by
          rw [Nat.add_mod, show (i.val + 2) % (2 * k + 1) = base from rfl, Nat.mod_eq_of_lt hx]
          split_ifs with hlt
          · exact Nat.mod_eq_of_lt hlt
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hmod a.val (by omega), hmod b.val (by omega)] at hidx
        split_ifs at hidx <;> exact Fin.ext (by omega)
    · intro t
      let t' : Fin (2 * k) := ⟨(t.val + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩
      change H.Adj (v t) (v t')
      by_cases ht0 : t.val = 0
      · have ht'1 : t'.val = 1 := by dsimp [t']; rw [ht0, Nat.mod_eq_of_lt (by omega)]
        dsimp [v]
        rw [ite_eq_left ht0, ite_eq_right (by omega : ¬ t'.val = 0)]
        have heq : (⟨(i.val + 2 + t'.val) % (2 * k + 1), Nat.mod_lt _ (by omega)⟩ : Fin (2 * k + 1)) =
            shift3 i := by apply Fin.ext; dsimp [shift3]; rw [ht'1]
        rw [heq]; exact hwj
      · by_cases htlast : t.val + 1 < 2 * k
        · have ht' : t'.val = t.val + 1 := Nat.mod_eq_of_lt htlast
          dsimp [v]
          rw [ite_eq_right ht0, ite_eq_right (by omega : ¬ t'.val = 0)]
          let p : Fin (2 * k + 1) := ⟨(i.val + 2 + t.val) % (2 * k + 1), Nat.mod_lt _ (by omega)⟩
          have heq : (⟨(i.val + 2 + t'.val) % (2 * k + 1), Nat.mod_lt _ (by omega)⟩ : Fin (2 * k + 1)) =
              ⟨(p.val + 1) % (2 * k + 1), Nat.mod_lt _ (by omega)⟩ := by
            apply Fin.ext; dsimp only [p]; rw [ht', Nat.mod_add_mod]; congr 1
          rw [heq]; exact hadj p
        · have httop : t.val = 2 * k - 1 := by omega
          have ht'0 : t'.val = 0 := by
            dsimp [t']; rw [show t.val + 1 = 2 * k by omega, Nat.mod_self]
          dsimp [v]
          rw [ite_eq_right ht0, ite_eq_left ht'0]
          have heq : (⟨(i.val + 2 + t.val) % (2 * k + 1), Nat.mod_lt _ (by omega)⟩ : Fin (2 * k + 1)) = i := by
            apply Fin.ext
            dsimp only
            rw [show i.val + 2 + t.val = i.val + (2 * k + 1) by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
          rw [heq]; exact hwi.symm
  have hle : (S ∪ S.image shift3).card ≤ 2 * k + 1 := by
    calc (S ∪ S.image shift3).card ≤ (univ : Finset (Fin (2 * k + 1))).card := card_le_card (subset_univ _)
      _ = 2 * k + 1 := by rw [card_univ, Fintype.card_fin]
  rw [card_union_of_disjoint hdisj, card_image_of_injective _ hshift_inj] at hle
  change S.card ≤ k
  omega

/-- Eliminates a monochromatic `(2k + 1)`-cycle when `|W| ≥ 2k + 2` (`k ≥ 3`). -/
private lemma even_cycle_of_2k1 {B : SimpleGraph W} {k : ℕ} (hk : 3 ≤ k)
    (hcard : 2 * k + 2 ≤ Fintype.card W)
    (h2k1 : cycleGraph (2 * k + 1) ⊑ B) :
    cycleGraph (2 * k) ⊑ B ∨ cycleGraph (2 * k) ⊑ Bᶜ := by
  classical
  by_contra hno
  have hnoB : ¬ (cycleGraph (2 * k) ⊑ B) := fun h => hno (Or.inl h)
  have hnoC : ¬ (cycleGraph (2 * k) ⊑ Bᶜ) := fun h => hno (Or.inr h)
  obtain ⟨f, hinj, hadj⟩ := (cycle_copy_iff_mod (by omega) B).mp h2k1
  -- Every step-2 chord of `f` lies in `Bᶜ`.
  have hstep2 : ∀ i : Fin (2 * k + 1),
      Bᶜ.Adj (f i) (f ⟨(i.val + 2) % (2 * k + 1), Nat.mod_lt _ (by omega)⟩) := by
    intro i
    let j : Fin (2 * k + 1) := ⟨(i.val + 2) % (2 * k + 1), Nat.mod_lt _ (by omega)⟩
    have hne_ij : i ≠ j := by
      intro heq
      have hval := congrArg Fin.val heq
      dsimp [j] at hval
      by_cases hlt : i.val + 2 < 2 * k + 1
      · rw [Nat.mod_eq_of_lt hlt] at hval; omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hval; omega
    refine (compl_adj ..).mpr ⟨fun h => hne_ij (hinj h), fun hB => hnoB ?_⟩
    exact chord_shortcut_cycle (t := 1) le_rfl (by omega) f hinj hadj i hB
  -- The bijection `dbl(j) = 2j mod (2k + 1)` turns step-2 chords into a `Bᶜ`-cycle of length `2k + 1`.
  let dbl : Fin (2 * k + 1) → Fin (2 * k + 1) :=
    fun j => ⟨(2 * j.val) % (2 * k + 1), Nat.mod_lt _ (by omega)⟩
  have hdbl_inj : Function.Injective dbl := by
    intro a b hab
    have hval := congrArg Fin.val hab
    dsimp [dbl] at hval
    have hmod (x : Fin (2 * k + 1)) :
        (2 * x.val) % (2 * k + 1) =
          if 2 * x.val < 2 * k + 1 then 2 * x.val else 2 * x.val - (2 * k + 1) := by
      split_ifs with hlt
      · exact Nat.mod_eq_of_lt hlt
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hmod a, hmod b] at hval
    split_ifs at hval <;> exact Fin.ext (by omega)
  let u : Fin (2 * k + 1) → W := f ∘ dbl
  have hu_inj : Function.Injective u := hinj.comp hdbl_inj
  have hu_adj : ∀ j : Fin (2 * k + 1),
      Bᶜ.Adj (u j) (u ⟨(j.val + 1) % (2 * k + 1), Nat.mod_lt _ (by omega)⟩) := by
    intro j
    have heq : dbl ⟨(j.val + 1) % (2 * k + 1), Nat.mod_lt _ (by omega)⟩ =
        ⟨((dbl j).val + 2) % (2 * k + 1), Nat.mod_lt _ (by omega)⟩ := by
      apply Fin.ext
      dsimp [dbl]
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mod_add_mod]
      congr 1
    dsimp [u]
    rw [heq]
    exact hstep2 (dbl j)
  -- Pick a vertex `w` outside `univ.image f`.
  have hex_w : ∃ w : W, w ∉ univ.image f := by
    by_contra! hall
    have hsub : (univ : Finset W) ⊆ univ.image f := fun w _ => hall w
    have hle := card_le_card hsub
    rw [card_univ, card_image_of_injective _ hinj, card_univ, Fintype.card_fin] at hle
    omega
  obtain ⟨w, hw_not⟩ := hex_w
  have hwf : ∀ i : Fin (2 * k + 1), f i ≠ w := fun i h => hw_not (mem_image.mpr ⟨i, mem_univ _, h⟩)
  have hwu : ∀ j : Fin (2 * k + 1), u j ≠ w := fun j => hwf (dbl j)
  have hSB := exterior_deg_le_k (by omega) hnoB f hinj hadj w hwf
  have hSC := exterior_deg_le_k (by omega) hnoC u hu_inj hu_adj w hwu
  -- Since `dbl` is a bijection on `Fin (2k + 1)`, `|S_B| + |S_C| = 2k + 1`.
  have hmap : (univ.filter fun j : Fin (2 * k + 1) => Bᶜ.Adj w (u j)).card =
      (univ.filter fun i : Fin (2 * k + 1) => Bᶜ.Adj w (f i)).card := by
    refine card_bij (fun j _ => dbl j) ?_ ?_ ?_
    · intro j hj; exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2⟩
    · intro a _ b _ h; exact hdbl_inj h
    · intro i hi
      have hsurj : Function.Surjective dbl := Finite.injective_iff_surjective.mp hdbl_inj
      obtain ⟨j, rfl⟩ := hsurj i
      exact ⟨j, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩, rfl⟩
  have hcompl_eq : (univ.filter fun i : Fin (2 * k + 1) => Bᶜ.Adj w (f i)) =
      univ.filter fun i : Fin (2 * k + 1) => ¬ B.Adj w (f i) := by
    ext i
    simp only [mem_filter, mem_univ, true_and, compl_adj]
    exact ⟨And.right, fun h => ⟨(hwf i).symm, h⟩⟩
  have hsum := card_filter_add_card_filter_not (s := (univ : Finset (Fin (2 * k + 1))))
    (fun i => B.Adj w (f i))
  rw [card_univ, Fintype.card_fin] at hsum
  rw [hmap, hcompl_eq] at hSC
  omega

/-- **Rosta (1973) / Faudree–Schelp (1974) Upper Bound:**
    Every 2-colouring of `K_{3k - 1}` (`k ≥ 3`) contains a monochromatic `C_{2k}`. -/
theorem r2_even_upper {k : ℕ} (hk : 3 ≤ k) (B : SimpleGraph W)
    (hn : Fintype.card W = 3 * k - 1) :
    cycleGraph (2 * k) ⊑ B ∨ cycleGraph (2 * k) ⊑ Bᶜ := by
  classical
  have hex : ∃ l : ℕ, 2 * k ≤ l ∧ (cycleGraph l ⊑ B ∨ cycleGraph l ⊑ Bᶜ) :=
    FLS.fls_even_long_cycle k hk B hn
  set L := Nat.find hex
  obtain ⟨hL_ge, hL_cyc⟩ : 2 * k ≤ L ∧ (cycleGraph L ⊑ B ∨ cycleGraph L ⊑ Bᶜ) := Nat.find_spec hex
  have hL_min : ∀ l : ℕ, 2 * k ≤ l → l < L → ¬ (cycleGraph l ⊑ B ∨ cycleGraph l ⊑ Bᶜ) :=
    fun l hl hlt => fun h => Nat.find_min hex hlt ⟨hl, h⟩
  by_cases h0 : L = 2 * k
  · rwa [h0] at hL_cyc
  by_cases h1 : L = 2 * k + 1
  · rw [h1] at hL_cyc
    rcases hL_cyc with hB | hC
    · exact even_cycle_of_2k1 hk (by omega) hB
    · simpa [compl_compl, or_comm] using even_cycle_of_2k1 hk (by omega) hC
  have hL2 : 2 * k + 2 ≤ L := by omega
  have handle_one : ∀ G : SimpleGraph W,
      (∀ l : ℕ, 2 * k ≤ l → l < L → ¬ (cycleGraph l ⊑ G)) →
      cycleGraph L ⊑ G → cycleGraph (2 * k) ⊑ Gᶜ := by
    intro G hmin hGL
    obtain ⟨f, hinj, hadj⟩ := (cycle_copy_iff_mod (by omega) G).mp hGL
    apply even_cycle_of_step2_step3 (by omega) hL2 f hinj
    · intro i
      let j : Fin L := ⟨(i.val + 2) % L, Nat.mod_lt _ (by omega)⟩
      have hne : i ≠ j := by
        intro heq; have hv := congrArg Fin.val heq; dsimp [j] at hv
        by_cases hlt : i.val + 2 < L
        · rw [Nat.mod_eq_of_lt hlt] at hv; omega
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
      refine (compl_adj ..).mpr ⟨fun h => hne (hinj h), fun hG => ?_⟩
      exact hmin (L - 1) (by omega) (by omega)
        (chord_shortcut_cycle (t := 1) le_rfl (by omega) f hinj hadj i hG)
    · intro i
      let j : Fin L := ⟨(i.val + 3) % L, Nat.mod_lt _ (by omega)⟩
      have hne : i ≠ j := by
        intro heq; have hv := congrArg Fin.val heq; dsimp [j] at hv
        by_cases hlt : i.val + 3 < L
        · rw [Nat.mod_eq_of_lt hlt] at hv; omega
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
      refine (compl_adj ..).mpr ⟨fun h => hne (hinj h), fun hG => ?_⟩
      exact hmin (L - 2) (by omega) (by omega)
        (chord_shortcut_cycle (t := 2) (by decide) (by omega) f hinj hadj i hG)
  rcases hL_cyc with hB | hC
  · exact Or.inr (handle_one B (fun l hl hlt h => hL_min l hl hlt (Or.inl h)) hB)
  · have hres := handle_one Bᶜ (fun l hl hlt h => hL_min l hl hlt (Or.inr h)) hC
    rw [compl_compl] at hres
    exact Or.inl hres

end Shortening

section ExactR2AndAlpha

/-- Standard 2-colour witness on `3k - 2` vertices: `K_{2k-1} ⊔ K_{k-1}` vs `K_{2k-1, k-1}`. -/
def r2Witness (k : ℕ) : SimpleGraph (Fin (3 * k - 2)) where
  Adj u v := u ≠ v ∧ ((u.val < 2 * k - 1) ↔ (v.val < 2 * k - 1))
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- `r2Witness k` avoids `C_{2k}` (every component has size at most `2k - 1`) and its complement
    avoids `C_{2k}` (bipartite with smaller side of size `k - 1`). -/
theorem r2_even_lower_witness (k : ℕ) (hk : 2 ≤ k) :
    ¬ (cycleGraph (2 * k) ⊑ r2Witness k) ∧ ¬ (cycleGraph (2 * k) ⊑ (r2Witness k)ᶜ) := by
  constructor
  · intro hcopy
    obtain ⟨v, hinj, hadj⟩ := (cycle_copy_iff_mod (by omega) _).mp hcopy
    let idx : ℕ → Fin (2 * k) := fun r => ⟨r % (2 * k), Nat.mod_lt _ (by omega)⟩
    have hsame : ∀ r : ℕ, (v (idx r)).val < 2 * k - 1 ↔ (v (idx 0)).val < 2 * k - 1 := by
      intro r
      induction r with
      | zero => exact Iff.rfl
      | succ r ih =>
        have hstep := hadj (idx r)
        have heq : (⟨((idx r).val + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩ : Fin (2 * k)) =
            idx (r + 1) := by apply Fin.ext; simp [idx, Nat.add_mod]
        rw [heq] at hstep
        exact hstep.2.symm.trans ih
    have hall : ∀ i : Fin (2 * k), (v i).val < 2 * k - 1 ↔ (v (idx 0)).val < 2 * k - 1 := by
      intro i
      have hi : idx i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
      rw [← hi]; exact hsame i.val
    by_cases hside : (v (idx 0)).val < 2 * k - 1
    · have hsub : (univ.image v).image Fin.val ⊆ range (2 * k - 1) := by
        intro n hn
        obtain ⟨w, hw, rfl⟩ := mem_image.mp hn
        obtain ⟨i, _, rfl⟩ := mem_image.mp hw
        exact mem_range.mpr ((hall i).mpr hside)
      have hc := card_le_card hsub
      rw [card_image_of_injective _ Fin.val_injective, card_image_of_injective _ hinj,
        card_univ, Fintype.card_fin, card_range] at hc
      omega
    · have hsub : (univ.image v).image Fin.val ⊆ Ico (2 * k - 1) (3 * k - 2) := by
        intro n hn
        obtain ⟨w, hw, rfl⟩ := mem_image.mp hn
        obtain ⟨i, _, rfl⟩ := mem_image.mp hw
        have hge : ¬ (v i).val < 2 * k - 1 := fun h => hside ((hall i).mp h)
        exact mem_Ico.mpr ⟨by omega, (v i).isLt⟩
      have hc := card_le_card hsub
      rw [card_image_of_injective _ Fin.val_injective, card_image_of_injective _ hinj,
        card_univ, Fintype.card_fin, Nat.card_Ico] at hc
      omega
  · intro hcopy
    obtain ⟨v, hinj, hadj⟩ := (cycle_copy_iff_mod (by omega) _).mp hcopy
    let side : Fin (3 * k - 2) → Bool := fun x => decide (x.val < 2 * k - 1)
    let idx : ℕ → Fin (2 * k) := fun r => ⟨r % (2 * k), Nat.mod_lt _ (by omega)⟩
    have hflip : ∀ r : ℕ, side (v (idx (r + 1))) = !(side (v (idx r))) := by
      intro r
      have hstep := hadj (idx r)
      have heq : (⟨((idx r).val + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩ : Fin (2 * k)) =
          idx (r + 1) := by apply Fin.ext; simp [idx, Nat.add_mod]
      rw [heq, compl_adj] at hstep
      obtain ⟨hne, hnot⟩ := hstep
      have hne_side : side (v (idx r)) ≠ side (v (idx (r + 1))) := by
        intro he
        apply hnot
        exact ⟨hne, decide_eq_decide.mp he⟩
      cases h1 : side (v (idx r)) <;> cases h2 : side (v (idx (r + 1))) <;> simp_all
    have hind : ∀ r : ℕ, side (v (idx r)) =
        if r % 2 = 0 then side (v (idx 0)) else !(side (v (idx 0))) := by
      intro r
      induction r with
      | zero => simp
      | succ r ih =>
        rw [hflip r, ih]
        by_cases hp : r % 2 = 0
        · have hp' : (r + 1) % 2 ≠ 0 := by omega
          simp [hp, hp']
        · have hp' : (r + 1) % 2 = 0 := by omega
          simp [hp, hp']
    -- Exactly `k` vertices of the cycle land on the `false` side (`≥ 2k - 1`), which has size `k - 1`.
    let oddFlag : ℕ := if side (v (idx 0)) = false then 0 else 1
    have hof : oddFlag ≤ 1 := by dsimp [oddFlag]; split_ifs <;> omega
    let g : Fin k → Fin (3 * k - 2) := fun j => v (idx (2 * j.val + oddFlag))
    have hg_inj : Function.Injective g := by
      intro a b hab
      have hidx := congrArg Fin.val (hinj hab)
      dsimp [g, idx] at hidx
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hidx
      exact Fin.ext (by omega)
    have hg_false : ∀ j : Fin k, side (g j) = false := by
      intro j
      dsimp [g]
      rw [hind (2 * j.val + oddFlag)]
      dsimp [oddFlag]
      by_cases h0 : side (v (idx 0)) = false
      · simp [h0]
      · have h0t : side (v (idx 0)) = true := Bool.eq_true_of_not_eq_false h0
        simp [h0t]
    have hsub : (univ.image g).image Fin.val ⊆ Ico (2 * k - 1) (3 * k - 2) := by
      intro n hn
      obtain ⟨w, hw, rfl⟩ := mem_image.mp hn
      obtain ⟨j, _, rfl⟩ := mem_image.mp hw
      have hf := hg_false j
      dsimp [side] at hf
      have hge : ¬ (g j).val < 2 * k - 1 := of_decide_eq_false hf
      exact mem_Ico.mpr ⟨by omega, (g j).isLt⟩
    have hc := card_le_card hsub
    rw [card_image_of_injective _ Fin.val_injective, card_image_of_injective _ hg_inj,
      card_univ, Fintype.card_fin, Nat.card_Ico] at hc
    omega

/-- **Exact 2-Colour Even-Cycle Ramsey Theorem (`Rosta 1973 / Faudree–Schelp 1974`):**
    `R_2(C_{2k}, C_{2k}) = 3k - 1` for every `k ≥ 3`. -/
theorem r2_even_eq (k : ℕ) (hk : 3 ≤ k) :
    SimpleGraph.graphRamsey (cycleGraph (2 * k)) (cycleGraph (2 * k)) = 3 * k - 1 := by
  unfold SimpleGraph.graphRamsey
  have hmem : 3 * k - 1 ∈ {n : ℕ | ∀ C : SimpleGraph (Fin n),
      cycleGraph (2 * k) ⊑ C ∨ cycleGraph (2 * k) ⊑ Cᶜ} :=
    fun C => r2_even_upper hk C (Fintype.card_fin _)
  refine le_antisymm (Nat.sInf_le hmem) (le_csInf ⟨3 * k - 1, hmem⟩ ?_)
  intro n hn
  by_contra hlt
  obtain ⟨hno1, hno2⟩ := r2_even_lower_witness k (by omega)
  let emb : Fin n ↪ Fin (3 * k - 2) := Fin.castLEEmb (by omega)
  let C : SimpleGraph (Fin n) := (r2Witness k).comap emb
  rcases hn C with hc1 | hc2
  · obtain ⟨φ⟩ := hc1
    exact hno1 ⟨⟨⟨fun i => emb (φ i), fun h => φ.toHom.map_rel h⟩, emb.injective.comp φ.injective⟩⟩
  · obtain ⟨φ⟩ := hc2
    apply hno2
    refine ⟨⟨⟨fun i => emb (φ i), ?_⟩, emb.injective.comp φ.injective⟩⟩
    intro a b hab
    have hcadj := φ.toHom.map_rel hab
    rw [compl_adj] at hcadj ⊢
    exact ⟨fun h => hcadj.1 (emb.injective h), hcadj.2⟩

theorem r2_c6_eq_8 : SimpleGraph.graphRamsey (cycleGraph 6) (cycleGraph 6) = 8 :=
  r2_even_eq 3 (by decide)

theorem r2_c8_eq_11 : SimpleGraph.graphRamsey (cycleGraph 8) (cycleGraph 8) = 11 :=
  r2_even_eq 4 (by decide)

theorem r2_c10_eq_14 : SimpleGraph.graphRamsey (cycleGraph 10) (cycleGraph 10) = 14 :=
  r2_even_eq 5 (by decide)

theorem r2_c12_eq_17 : SimpleGraph.graphRamsey (cycleGraph 12) (cycleGraph 12) = 17 :=
  r2_even_eq 6 (by decide)

/-- **Universal Independence Cap (`α(c_i) ≤ 3k - 2`):**
    In any `C_{2k}`-free 3-edge-colouring of `K_N` (`k ≥ 3`), every independent set of any colour
    class has cardinality at most `3k - 2`. -/
theorem alpha_le_of_r3_even_free {N k : ℕ} (hk : 3 ≤ k)
    (c : Fin 3 → SimpleGraph (Fin N))
    (hcol : (⊤ : SimpleGraph (Fin N)).IsEdgeColouring c)
    (hfree : ∀ i : Fin 3, ¬ (cycleGraph (2 * k) ⊑ c i))
    (i : Fin 3) (I : Finset (Fin N))
    (hind : ∀ u ∈ I, ∀ v ∈ I, ¬ (c i).Adj u v) :
    I.card ≤ 3 * k - 2 := by
  by_contra! hge
  obtain ⟨S, hSI, hScard⟩ := exists_subset_card_eq (show 3 * k - 1 ≤ I.card by omega)
  let j1 : Fin 3 := ⟨(i.val + 1) % 3, Nat.mod_lt _ (by decide)⟩
  let j2 : Fin 3 := ⟨(i.val + 2) % 3, Nat.mod_lt _ (by decide)⟩
  have hcov_S : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → (c j1).Adj u v ∨ (c j2).Adj u v := by
    intro u hu v hv hne
    have htop : (⊤ : SimpleGraph (Fin N)).Adj u v := hne
    rw [hcol.1, iSup_adj] at htop
    obtain ⟨m, hm⟩ := htop
    have hmi : m ≠ i := fun h => hind u (hSI hu) v (hSI hv) (h ▸ hm)
    have hmj : m = j1 ∨ m = j2 := by
      fin_cases i <;> fin_cases m <;> simp_all [j1, j2]
    rcases hmj with rfl | rfl
    · exact Or.inl hm
    · exact Or.inr hm
  let B : SimpleGraph S := (c j1).comap Subtype.val
  rcases r2_even_upper hk B (by rw [Fintype.card_coe]; exact hScard) with hB | hC
  · obtain ⟨φ⟩ := hB
    apply hfree j1
    exact ⟨⟨⟨fun t => (φ t).val, fun h => φ.toHom.map_rel h⟩,
      Subtype.val_injective.comp φ.injective⟩⟩
  · obtain ⟨φ⟩ := hC
    apply hfree j2
    refine ⟨⟨⟨fun t => (φ t).val, ?_⟩, Subtype.val_injective.comp φ.injective⟩⟩
    intro a b hab
    have hc' := φ.toHom.map_rel hab
    rw [compl_adj] at hc'
    have hne : (φ a).val ≠ (φ b).val := fun h => hc'.1 (Subtype.ext h)
    exact (hcov_S _ (φ a).prop _ (φ b).prop hne).resolve_left hc'.2

end ExactR2AndAlpha

end C1
